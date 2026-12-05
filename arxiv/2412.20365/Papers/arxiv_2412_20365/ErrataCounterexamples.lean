module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20365.Defs
public import Papers.arxiv_2412_20365.DiscreteFriction
public import Papers.arxiv_2412_20365.StochTraj

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2412_20365.Regularizers

/-!
# Case-1 Disproofs and Standing-Hypothesis Non-Vacuity Witnesses

This module proves four Case-1 disproofs under standard Lean axioms together with
standing-hypothesis non-vacuity witnesses for Kyriakos Lotidis, Angeliki Giannou, Panayotis
Mertikopoulos, and Nicholas Bambos, *Accelerated regularized learning in finite N-person games*
(`arXiv:2412.20365v1`):

1. `not_prop_ftxl_vanishing_friction_literal`: refutes the literal exact asymptotic
   $\|x_T - x^*\|_\infty \sim \exp(C - \gamma^2 T^2 / (2(\gamma r + 1)))$ for discrete `(FTXL)`
   with vanishing friction $r / n$ (`singlePlayerGapGame`, $\gamma = 1$, $r = 1$).
2. `not_prop_ftxl_const_friction_pos_const`: refutes the claim that the constant $C$ in the
   non-vanishing friction asymptotic $\|x_T - x^*\|_\infty \sim \exp(C - (\gamma / r) T)$ is
   always strictly positive, in local-neighborhood strength for every $\delta > 0$.
3. `gameTwoPlayerBool`, `isStrictMixedNashEquilibrium_gameTwoPlayerBool`,
   `nonvacuity_realizationFtxl`, and `not_thm_FTXL_pure_literal_on_conv_event`: constructs a
   2-player 2-action game with strict Nash equilibrium `fun _ ↦ .single true` where, for every
   $\gamma > 0$, every neighborhood $U \in \mathcal{N}(x^*)$, and every deterministic pair
   $C \in \mathbb{R}$, $c > 0$, a positive-measure subset of $\{x_n \to x^*\}$ violates the literal
   exponential bound at a finite horizon $T \ge 1$.
4. `banditSchedule`, `nonvacuity_banditFtxl`, and `not_thm_FTXL_bandit_literal_on_conv_event`:
   refutes the literal deterministic-constant exponential bound on $\{x_n \to x^*\}$ under bandit
   `(IWE)` feedback with exploration schedule $\varepsilon_n = \frac{1}{2} n^{-1/4}$ on
   `singlePlayerGapGame`, again on a positive-measure subset of the convergence event.
-/

namespace Papers.arxiv_2412_20365

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

public section

/-! ## Shared Private Helpers -/

section Helpers

private lemma profileDist_unit_bool_single_true (x : Unit → Convexity.StdSimplex ℝ Bool) :
    profileDist x (fun _ ↦ Convexity.StdSimplex.single true) = (x ()).weights false := by
  have hge : (x ()).weights false ≤
      profileDist x (fun _ ↦ Convexity.StdSimplex.single true) := by
    have h := abs_weights_sub_le_profileDist x (fun _ ↦ Convexity.StdSimplex.single true) () false
    simpa [abs_of_nonneg ((x ()).weights_nonneg false)] using h
  have hle : profileDist x (fun _ ↦ Convexity.StdSimplex.single true) ≤ (x ()).weights false := by
    rw [profileDist_pure_le_iff _ _ ((x ()).weights_nonneg false)]
    intro i
    have hi : i = () := Subsingleton.elim i ()
    subst hi
    have htot : (x ()).weights true + (x ()).weights false = 1 := by
      simpa [Fintype.sum_bool] using (x ()).total_of_fintype
    linarith
  exact le_antisymm hle hge

private lemma logitSimplex_bool_weights_false (y : Bool → ℝ) :
    (logitSimplex y).weights false =
      Real.exp (y false - y true) / (1 + Real.exp (y false - y true)) := by
  rw [weights_logitSimplex, PaperLib.InformationTheory.softmax_def, Fintype.sum_bool]
  have hpos : 0 < Real.exp (y true) := Real.exp_pos _
  rw [Real.exp_sub]
  field_simp [hpos.ne']

private lemma profileDist_logitProfile_unit_single_true (y : Unit → Bool → ℝ) :
    profileDist (logitProfile y) (fun _ ↦ Convexity.StdSimplex.single true) =
      Real.exp (y () false - y () true) / (1 + Real.exp (y () false - y () true)) := by
  rw [profileDist_unit_bool_single_true, logitProfile_apply, logitSimplex_bool_weights_false]

private lemma exists_logitProfile_mem_nhds {ι : Type*} [Finite ι]
    {U : Set (ι → Convexity.StdSimplex ℝ Bool)}
    (hU : U ∈ 𝓝 (fun _ : ι ↦ Convexity.StdSimplex.single (R := ℝ) true)) :
    ∃ y₀ : ι → Bool → ℝ, logitProfile y₀ ∈ U := by
  have := Fintype.ofFinite ι
  obtain ⟨δ, hδ, hball⟩ := exists_profileDist_lt_of_mem_nhds hU
  let y₀ : ι → Bool → ℝ := fun _ b ↦ if b then 0 else -(1 + |Real.log (δ / 2)|)
  refine ⟨y₀, hball (logitProfile y₀) ?_⟩
  have hle : profileDist (logitProfile y₀) (fun _ ↦ Convexity.StdSimplex.single true) ≤ δ / 2 := by
    rw [profileDist_pure_le_iff _ _ (half_pos hδ).le]
    intro i
    rw [logitProfile_apply]
    refine (one_sub_weights_logitSimplex_le (y₀ i) true).trans ?_
    have hfilt : Finset.univ.filter (· ≠ true) = ({false} : Finset Bool) := by decide
    rw [hfilt, Finset.sum_singleton]
    have harg : y₀ i false - y₀ i true ≤ Real.log (δ / 2) := by
      simp only [y₀, Bool.false_eq_true, ↓reduceIte, sub_zero]
      linarith [neg_abs_le (Real.log (δ / 2))]
    exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (half_pos hδ))
  exact lt_of_le_of_lt hle (half_lt_self hδ)

private lemma exists_nat_quad_sub_rpow_lt (N₀ : ℕ) {a b p C B : ℝ}
    (ha : 0 < a) (hp : p < 2) :
    ∃ N : ℕ, max 1 N₀ ≤ N ∧
      C - a * (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1)) +
        b * ((N + 1 : ℕ) : ℝ) ^ p < B := by
  have h2mp : 0 < 2 - p := sub_pos.mpr hp
  have hrpow : Tendsto (fun t : ℝ ↦ |b| * t ^ (-(2 - p))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |b|)).mul (tendsto_rpow_neg_atTop h2mp)
  have hev : ∀ᶠ t : ℝ in atTop, |b| * t ^ (-(2 - p)) < a / 4 :=
    hrpow (Iio_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  let R₀ : ℝ := max (max R 2) ((C - B) / (a / 4) + 1)
  let N : ℕ := max (max 1 N₀) (Nat.ceil R₀)
  refine ⟨N, le_max_left _ _, ?_⟩
  let t : ℝ := ((N + 1 : ℕ) : ℝ)
  have hR₀_le : R₀ ≤ t := by
    have h1 : R₀ ≤ (Nat.ceil R₀ : ℝ) := Nat.le_ceil R₀
    have h2 : (Nat.ceil R₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (max 1 N₀) _
    have h3 : (N : ℝ) ≤ t := by simp only [t, Nat.cast_add, Nat.cast_one]; linarith
    exact h1.trans (h2.trans h3)
  have htR : R ≤ t := ((le_max_left R 2).trans (le_max_left _ _)).trans hR₀_le
  have ht2 : 2 ≤ t := ((le_max_right R 2).trans (le_max_left _ _)).trans hR₀_le
  have htpos : 0 < t := by linarith
  have ht_quad : t ^ 2 / 2 ≤ t * (t - 1) := by nlinarith
  have hbp_le : b * t ^ p ≤ (a / 4) * t ^ 2 := by
    have h1 : b * t ^ p ≤ |b| * t ^ p :=
      mul_le_mul_of_nonneg_right (le_abs_self b) (Real.rpow_nonneg htpos.le p)
    have h2 : t ^ p = t ^ (-(2 - p)) * t ^ 2 := by
      rw [← Real.rpow_two t, ← Real.rpow_add htpos]
      congr 1
      ring
    have h3 : |b| * t ^ (-(2 - p)) < a / 4 := hR t htR
    calc b * t ^ p ≤ |b| * t ^ p := h1
      _ = (|b| * t ^ (-(2 - p))) * t ^ 2 := by rw [h2]; ring
      _ ≤ (a / 4) * t ^ 2 := mul_le_mul_of_nonneg_right h3.le (sq_nonneg t)
  have hCB : (C - B) / (a / 4) < t := by
    have h1 : (C - B) / (a / 4) + 1 ≤ R₀ := le_max_right _ _
    linarith
  have hCB_mul : C - B < (a / 4) * t := by
    have ha4 : 0 < a / 4 := by positivity
    exact (div_lt_iff₀ ha4).mp hCB |> fun h ↦ by linarith
  have ht_le_sq : t ≤ t ^ 2 := by nlinarith
  have hmul : (a / 4) * t ≤ (a / 4) * t ^ 2 :=
    mul_le_mul_of_nonneg_left ht_le_sq (by positivity)
  have ha_quad : a * (t ^ 2 / 2) ≤ a * (t * (t - 1)) :=
    mul_le_mul_of_nonneg_left ht_quad ha.le
  dsimp only [t] at ha_quad hbp_le hCB_mul hmul
  linarith

private lemma measureReal_inter_eq_mul_of_condExp_eq_const
    {Ω : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {S A : Set Ω}
    (hS : MeasurableSet[m] S) (hA : MeasurableSet A) {f : Ω → ℝ} {c : ℝ}
    (hce : μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] f)
    (hfc : ∀ ω ∈ S, f ω = c) :
    μ.real (S ∩ A) = μ.real S * c := by
  have hS_meas : MeasurableSet S := hm S hS
  have hint : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have h1 : ∫ ω in S, (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω ∂μ =
      ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    setIntegral_condExp hm hint hS
  have h2 : ∫ ω in S, (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω ∂μ = ∫ ω in S, f ω ∂μ :=
    setIntegral_congr_ae hS_meas (hce.mono fun ω hω _ ↦ hω)
  have h3 : ∫ ω in S, f ω ∂μ = ∫ _ in S, c ∂μ :=
    setIntegral_congr_fun hS_meas hfc
  have h4 : ∫ _ in S, c ∂μ = μ.real S * c := by
    rw [setIntegral_const, smul_eq_mul]
  have h5 : ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (S ∩ A) := by
    rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  linarith

end Helpers

/-! ## 1. Vanishing-Friction Literal Asymptotic Disproof -/

section VanishingFrictionCounterexample

private noncomputable def vanishingWitnessRec :
    ℕ → (Unit → Bool → ℝ) × (Unit → Bool → ℝ)
  | 0 => (0, 0)
  | 1 => (0, 0)
  | n + 2 =>
      let st := vanishingWitnessRec (n + 1)
      let p' : Unit → Bool → ℝ :=
        (1 - (1 : ℝ) * 1 / ((n + 1 : ℕ) : ℝ)) • st.2 +
          (1 : ℝ) • (fun _ b ↦ if b then (1 : ℝ) else 0)
      (st.1 + (1 : ℝ) • p', p')

/-- Disproof of the literal exact asymptotic
`profileDist (x T) x* ~ exp (C - γ^2 T^2 / (2(γ r + 1)))` for discrete-time `(FTXL)` with
vanishing friction `r / n` on `singlePlayerGapGame`: for `γ = 1`, `r = 1`, `y 1 = 0`, the ratio
converges to `0` for every `C : ℝ`, refuting convergence to `1`. -/
theorem not_prop_ftxl_vanishing_friction_literal :
    ∃ (y p : ℕ → Unit → Bool → ℝ) (x : ℕ → Unit → Convexity.StdSimplex ℝ Bool),
      IsDiscreteFtxlFrictionRec (fun _ ↦ negEntropyKernel) 1 1
        (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x ∧
      (∀ n ≥ 1, x n = logitProfile (y n)) ∧
      (∀ C : ℝ, Tendsto (fun T : ℕ ↦
        profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) /
          Real.exp (C - (1 : ℝ) ^ 2 * (T : ℝ) ^ 2 / (2 * ((1 : ℝ) * 1 + 1))))
        atTop (𝓝 0)) ∧
      (∀ C : ℝ, ¬ Tendsto (fun T : ℕ ↦
        profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) /
          Real.exp (C - (1 : ℝ) ^ 2 * (T : ℝ) ^ 2 / (2 * ((1 : ℝ) * 1 + 1))))
        atTop (𝓝 1)) := by
  let y : ℕ → Unit → Bool → ℝ := fun n ↦ (vanishingWitnessRec n).1
  let p : ℕ → Unit → Bool → ℝ := fun n ↦ (vanishingWitnessRec n).2
  let x : ℕ → Unit → Convexity.StdSimplex ℝ Bool := fun n ↦ logitProfile (y n)
  have hRec : IsDiscreteFtxlFrictionRec (fun _ ↦ negEntropyKernel) 1 1
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x := by
    rw [isDiscreteFtxlFrictionRec_iff]
    refine ⟨rfl, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n _ ↦ ?_⟩
    · cases n with
      | zero => omega
      | succ k =>
        ext i b
        simp only [p, vanishingWitnessRec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          payoffVector_singlePlayerGapGame]
    · cases n with
      | zero => omega
      | succ k => rfl
    · exact (mirrorProfile_negEntropyKernel_eq_logitProfile (y n)).symm
  have hscore : ∀ T : ℕ, 1 ≤ T →
      y T () false - y T () true = 1 / 2 - (T : ℝ) / 4 - (T : ℝ) ^ 2 / 4 := by
    intro T hT
    have h := vanishingFriction_scoreDiff_eq (γ := 1) (r := 1) zero_lt_one zero_le_one hRec hT
    have hsum : ∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, (1 - (1 : ℝ) * 1 / (l : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      refine Finset.prod_eq_zero (i := 1) (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Ico.mp hm).1⟩) ?_
      norm_num
    have hy1 : y 1 () false - y 1 () true = 0 := by simp [y, vanishingWitnessRec]
    rw [h, hsum, hy1]
    ring
  have htend0 : ∀ C : ℝ, Tendsto (fun T : ℕ ↦
      profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) /
        Real.exp (C - (1 : ℝ) ^ 2 * (T : ℝ) ^ 2 / (2 * ((1 : ℝ) * 1 + 1))))
      atTop (𝓝 0) := by
    intro C
    have hlin : Tendsto (fun T : ℕ ↦ (1 / 2 : ℝ) - C - (T : ℝ) / 4) atTop atBot := by
      have h1 : Tendsto (fun T : ℕ ↦ (1 / 4 : ℝ) * (T : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
      have h2 := tendsto_const_nhds (x := (1 / 2 : ℝ) - C) |>.add_atBot
        (Filter.tendsto_neg_atTop_atBot.comp h1)
      exact h2.congr fun T ↦ by dsimp only [Function.comp_def]; ring
    have hexp0 : Tendsto (fun T : ℕ ↦ Real.exp ((1 / 2 : ℝ) - C - (T : ℝ) / 4)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
    · exact Filter.Eventually.of_forall fun T ↦
        div_nonneg (profileDist_nonneg _ _) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop 1] with T hT
      dsimp only [x]
      rw [profileDist_logitProfile_unit_single_true]
      have hle1 : Real.exp (y T () false - y T () true) /
          (1 + Real.exp (y T () false - y T () true)) ≤ Real.exp (y T () false - y T () true) :=
        div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (y T () false - y T () true)])
      have hle2 : Real.exp (y T () false - y T () true) /
          (1 + Real.exp (y T () false - y T () true)) /
          Real.exp (C - (1 : ℝ) ^ 2 * (T : ℝ) ^ 2 / (2 * ((1 : ℝ) * 1 + 1))) ≤
          Real.exp (y T () false - y T () true) /
          Real.exp (C - (1 : ℝ) ^ 2 * (T : ℝ) ^ 2 / (2 * ((1 : ℝ) * 1 + 1))) :=
        div_le_div_of_nonneg_right hle1 (Real.exp_pos _).le
      refine hle2.trans_eq ?_
      rw [← Real.exp_sub, hscore T hT]
      congr 1
      ring
  refine ⟨y, p, x, hRec, fun _ _ ↦ rfl, htend0, fun C h1 ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (htend0 C) h1
  norm_num at h01

end VanishingFrictionCounterexample

/-! ## 2. Non-Vanishing Friction Positive-Constant Disproof -/

section ConstFrictionCounterexample

private noncomputable def constFrictionWitnessRec (y₀ : Unit → Bool → ℝ) :
    ℕ → (Unit → Bool → ℝ) × (Unit → Bool → ℝ)
  | 0 => (y₀, 0)
  | 1 => (y₀, 0)
  | n + 2 =>
      let st := constFrictionWitnessRec y₀ (n + 1)
      let p' : Unit → Bool → ℝ :=
        (1 - (1 / 2 : ℝ) * 1) • st.2 +
          (1 / 2 : ℝ) • (fun _ b ↦ if b then (1 : ℝ) else 0)
      (st.1 + (1 / 2 : ℝ) • p', p')

/-- Disproof in local-neighborhood strength of the claim that the constant `C` in the constant
friction asymptotic `profileDist (x T) x* ~ exp (C - (γ / r) * T)` is always strictly positive:
for every `δ > 0`, there is a discrete `(FTXL)` trajectory with `γ = 1 / 2`, `r = 1`, and
`profileDist (x 1) x* < δ` whose exact asymptotic constant is strictly negative, so convergence to
`1` fails for every `C > 0`. -/
theorem not_prop_ftxl_const_friction_pos_const :
    ∀ δ > 0, ∃ (y p : ℕ → Unit → Bool → ℝ) (x : ℕ → Unit → Convexity.StdSimplex ℝ Bool),
      profileDist (x 1) (fun _ ↦ Convexity.StdSimplex.single true) < δ ∧
      IsDiscreteFtxlConstFrictionRec (fun _ ↦ negEntropyKernel) (1 / 2) 1
        (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x ∧
      (∀ n ≥ 1, x n = logitProfile (y n)) ∧
      ∀ C : ℝ, 0 < C → ¬ Tendsto (fun T : ℕ ↦
        profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) /
          Real.exp (C - ((1 / 2 : ℝ) / 1) * (T : ℝ)))
        atTop (𝓝 1) := by
  intro δ hδ
  let y₀ : Unit → Bool → ℝ := fun _ b ↦ if b then 0 else -(4 + |Real.log (δ / 2)|)
  let y : ℕ → Unit → Bool → ℝ := fun n ↦ (constFrictionWitnessRec y₀ n).1
  let p : ℕ → Unit → Bool → ℝ := fun n ↦ (constFrictionWitnessRec y₀ n).2
  let x : ℕ → Unit → Convexity.StdSimplex ℝ Bool := fun n ↦ logitProfile (y n)
  have hRec : IsDiscreteFtxlConstFrictionRec (fun _ ↦ negEntropyKernel) (1 / 2) 1
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x := by
    rw [isDiscreteFtxlConstFrictionRec_iff]
    refine ⟨rfl, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n _ ↦ ?_⟩
    · cases n with
      | zero => omega
      | succ k =>
        ext i b
        simp only [p, constFrictionWitnessRec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          payoffVector_singlePlayerGapGame]
    · cases n with
      | zero => omega
      | succ k => rfl
    · exact (mirrorProfile_negEntropyKernel_eq_logitProfile (y n)).symm
  have hx1 : profileDist (x 1) (fun _ ↦ Convexity.StdSimplex.single true) < δ := by
    dsimp only [x]
    rw [profileDist_logitProfile_unit_single_true]
    have hle1 : Real.exp (y 1 () false - y 1 () true) /
        (1 + Real.exp (y 1 () false - y 1 () true)) ≤ Real.exp (y 1 () false - y 1 () true) :=
      div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (y 1 () false - y 1 () true)])
    have harg : y 1 () false - y 1 () true ≤ Real.log (δ / 2) := by
      simp only [y, constFrictionWitnessRec, y₀, Bool.false_eq_true, ↓reduceIte, sub_zero]
      linarith [neg_abs_le (Real.log (δ / 2))]
    have hle2 : Real.exp (y 1 () false - y 1 () true) ≤ δ / 2 :=
      (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (half_pos hδ))
    linarith
  refine ⟨y, p, x, hx1, hRec, fun _ _ ↦ rfl, fun C hC h1 ↦ ?_⟩
  let C₀ : ℝ := (y 1 () false - y 1 () true) + (1 / 2 : ℝ) / 1 + (1 - (1 / 2 : ℝ) * 1) / 1 ^ 2
  have hC₀_neg : C₀ < 0 := by
    have hdiff : y 1 () false - y 1 () true = -(4 + |Real.log (δ / 2)|) := by
      simp [y, constFrictionWitnessRec, y₀]
    have habs : 0 ≤ |Real.log (δ / 2)| := abs_nonneg _
    dsimp only [C₀]
    rw [hdiff]
    linarith
  have hrep : Tendsto (fun T : ℕ ↦
      profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) /
        Real.exp (C₀ - ((1 / 2 : ℝ) / 1) * (T : ℝ)))
      atTop (𝓝 1) :=
    prop_ftxl_const_friction_repaired (γ := 1 / 2) (r := 1)
      (by norm_num) zero_lt_one (by norm_num) hRec (fun _ _ ↦ rfl)
  have hscaled : Tendsto (fun T : ℕ ↦
      profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) /
        Real.exp (C - ((1 / 2 : ℝ) / 1) * (T : ℝ)))
      atTop (𝓝 (Real.exp (C₀ - C))) := by
    have hmul := hrep.mul (tendsto_const_nhds (x := Real.exp (C₀ - C)))
    rw [one_mul] at hmul
    refine hmul.congr fun T ↦ ?_
    rw [div_mul_eq_mul_div]
    simp only [Real.exp_sub]
    field_simp [(Real.exp_pos C₀).ne', (Real.exp_pos C).ne',
      (Real.exp_pos (((1 / 2 : ℝ) / 1) * (T : ℝ))).ne']
  have heq1 : Real.exp (C₀ - C) = 1 := tendsto_nhds_unique hscaled h1
  have hlt1 : Real.exp (C₀ - C) < 1 := by
    simpa [Real.exp_zero] using Real.exp_lt_exp.mpr (by linarith : C₀ - C < 0)
  linarith

end ConstFrictionCounterexample

/-! ## 3. Realization-Based Feedback Counterexample and Non-Vacuity -/

section RealizationCounterexample

/-- Two-player two-action game with strict Nash equilibrium `(true, true)`, payoff gap `1`, and a
high off-equilibrium lure (`10`) for player `false` whenever player `true` plays `false`. -/
def gameTwoPlayerBool : Bool → (Bool → Bool) → ℝ
  | true, a => if a true then 1 else 0
  | false, a => if a true then (if a false then 1 else 0) else (if a false then 0 else 10)

/-- Definitional formula for `gameTwoPlayerBool`. -/
theorem gameTwoPlayerBool_def :
    gameTwoPlayerBool = fun i a ↦
      match i with
      | true => if a true then (1 : ℝ) else 0
      | false => if a true then (if a false then 1 else 0) else (if a false then 0 else 10) :=
  by funext i a; cases i <;> rfl

/-- Evaluation of `gameTwoPlayerBool` for player `true`. -/
@[simp, grind =]
theorem gameTwoPlayerBool_true (a : Bool → Bool) :
    gameTwoPlayerBool true a = if a true then 1 else 0 :=
  by rfl

/-- Evaluation of `gameTwoPlayerBool` for player `false`. -/
@[simp, grind =]
theorem gameTwoPlayerBool_false (a : Bool → Bool) :
    gameTwoPlayerBool false a =
      if a true then (if a false then 1 else 0) else (if a false then 0 else 10) :=
  by rfl

private lemma mixedPayoff_gameTwoPlayerBool_update (i : Bool)
    (τ : Convexity.StdSimplex ℝ Bool) :
    GameTheory.mixedPayoff gameTwoPlayerBool i
      (Function.update (fun _ : Bool ↦ Convexity.StdSimplex.single (R := ℝ) true) i τ) =
      τ.weights true := by
  rw [GameTheory.mixedPayoff_apply]
  let e : (Bool → Bool) ≃ Bool × Bool :=
    { toFun := fun a ↦ (a true, a false)
      invFun := fun p b ↦ if b then p.1 else p.2
      left_inv := fun a ↦ by ext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _
    (fun p : Bool × Bool ↦
      (∏ j : Bool,
        (Function.update (fun _ : Bool ↦ Convexity.StdSimplex.single (R := ℝ) true) i τ j).weights
          (if j then p.1 else p.2)) *
        gameTwoPlayerBool i (fun b ↦ if b then p.1 else p.2))
    (fun a ↦ by
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        cases j <;> rfl
      · congr 1
        ext b
        cases b <;> rfl)]
  cases i <;> simp [Fintype.sum_prod_type]

/-- The pure profile `(true, true)` is a strict mixed Nash equilibrium of `gameTwoPlayerBool`. -/
theorem isStrictMixedNashEquilibrium_gameTwoPlayerBool :
    IsStrictMixedNashEquilibrium gameTwoPlayerBool
      (fun _ : Bool ↦ Convexity.StdSimplex.single true) := by
  rw [isStrictMixedNashEquilibrium_iff]
  intro i τ hτ
  rw [mixedPayoff_gameTwoPlayerBool_update i τ, GameTheory.mixedPayoff_single]
  have heq : gameTwoPlayerBool i (fun _ ↦ true) = 1 := by cases i <;> simp
  rw [heq]
  by_contra hge
  have hle : τ.weights true ≤ 1 := τ.weights_apply_le_one true
  have heq1 : τ.weights true = 1 := le_antisymm hle (not_lt.mp hge)
  have htot : τ.weights true + τ.weights false = 1 := by
    simpa [Fintype.sum_bool] using τ.total_of_fintype
  have heq0 : τ.weights false = 0 := by linarith
  apply hτ
  ext b
  cases b <;> simp [heq1, heq0]

/-- Standing-hypothesis non-vacuity for `IsRealizationFtxl` on `gameTwoPlayerBool` and
`realizationTrajMeasure`. -/
theorem nonvacuity_realizationFtxl (γ : ℝ) (y₀ : Bool → Bool → ℝ) :
    @IsProbabilityMeasure (ℕ → Bool → Bool) (trajMeasSpace (fun _ : Bool ↦ Bool))
      (realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀) ∧
    @IsRealizationFtxl Bool _ _ (fun _ : Bool ↦ Bool) _ _
      (ℕ → Bool → Bool) (trajMeasSpace (fun _ : Bool ↦ Bool))
      gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
      (realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀)
      (trajFiltration (fun _ : Bool ↦ Bool))
      (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀)
      (realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀)
      (realizationX gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀)
      trajAction :=
  ⟨isProbabilityMeasure_realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀,
    isRealizationFtxl_traj gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀⟩

private lemma realTwo_playerTrue_diff (γ : ℝ) (y₀ : Bool → Bool → ℝ)
    (ω : ℕ → Bool → Bool) {n : ℕ} (hn : 1 ≤ n) :
    realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω true false -
        realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω true true =
      -γ * ((n : ℝ) - 1) ∧
    realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω true false -
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω true true =
      (y₀ true false - y₀ true true) - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hReal := isRealizationFtxl_traj gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  obtain ⟨hy1, -, -, -, hrec_all⟩ := (isRealizationFtxl_iff ..).mp hReal
  obtain ⟨hp1, hp_rec, hy_rec, -⟩ := (isDiscreteFtxlRec_iff ..).mp (hrec_all ω)
  induction n, hn using Nat.le_induction with
  | base =>
    simp [hp1, hy1 ω]
  | succ k hk ih =>
    have hp_step := hp_rec k hk
    have hy_step := hy_rec k hk
    have hpf := congrArg (fun f ↦ f true false) hp_step
    have hpt := congrArg (fun f ↦ f true true) hp_step
    have hyf := congrArg (fun f ↦ f true false) hy_step
    have hyt := congrArg (fun f ↦ f true true) hy_step
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, purePayoffVector_apply,
      gameTwoPlayerBool_true, Function.update_self, Bool.false_eq_true, ↓reduceIte] at hpf hpt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyf hyt
    push_cast
    have hpd :
        realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω true false -
          realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω true true =
          -γ * (((k : ℝ) + 1) - 1) := by
      linarith [ih.1, hpf, hpt]
    have hysub :
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω true false -
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω true true =
        (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ k ω true false -
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ k ω true true) +
          γ * (realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω
              true false -
            realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω
              true true) := by
      linarith [hyf, hyt]
    refine ⟨hpd, ?_⟩
    rw [hysub, ih.2, hpd]
    ring

private lemma realTwo_playerFalse_prefix (γ : ℝ) (y₀ : Bool → Bool → ℝ)
    (ω : ℕ → Bool → Bool) {N : ℕ}
    (hpref : ∀ k ∈ Finset.Icc 1 N, trajAction k ω true = false) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ N + 1) :
    realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω false false -
        realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω false true =
      10 * γ * ((n : ℝ) - 1) ∧
    realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω false false -
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω false true =
      (y₀ false false - y₀ false true) + 5 * γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) := by
  have hReal := isRealizationFtxl_traj gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  obtain ⟨hy1, -, -, -, hrec_all⟩ := (isRealizationFtxl_iff ..).mp hReal
  obtain ⟨hp1, hp_rec, hy_rec, -⟩ := (isDiscreteFtxlRec_iff ..).mp (hrec_all ω)
  induction n, hn1 using Nat.le_induction with
  | base =>
    simp [hp1, hy1 ω]
  | succ k hk ih =>
    have ih' := ih (by omega)
    have hact : trajAction k ω true = false := hpref k (Finset.mem_Icc.mpr ⟨hk, by omega⟩)
    have hp_step := hp_rec k hk
    have hy_step := hy_rec k hk
    have hpf := congrArg (fun f ↦ f false false) hp_step
    have hpt := congrArg (fun f ↦ f false true) hp_step
    have hyf := congrArg (fun f ↦ f false false) hy_step
    have hyt := congrArg (fun f ↦ f false true) hy_step
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, purePayoffVector_apply,
      gameTwoPlayerBool_false, Function.update_of_ne (by decide : (true : Bool) ≠ false),
      Function.update_self, hact, Bool.false_eq_true, ↓reduceIte] at hpf hpt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyf hyt
    push_cast
    have hpd :
        realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω false false -
          realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω false true =
          10 * γ * (((k : ℝ) + 1) - 1) := by
      linarith [ih'.1, hpf, hpt]
    have hysub :
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω false false -
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω false true =
        (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ k ω false false -
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ k ω false true) +
          γ * (realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω
              false false -
            realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (k + 1) ω
              false true) := by
      linarith [hyf, hyt]
    refine ⟨hpd, ?_⟩
    rw [hysub, ih'.2, hpd]
    ring

private lemma realTwo_playerFalse_tail (γ : ℝ) (y₀ : Bool → Bool → ℝ)
    (ω : ℕ → Bool → Bool) (M : ℕ)
    (htail : ∀ k ≥ M + 1, trajAction k ω true = true) (j : ℕ) :
    realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1 + j) ω false false -
        realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1 + j) ω false true =
      (realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false false -
        realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false true) -
        γ * (j : ℝ) ∧
    realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1 + j) ω false false -
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1 + j) ω false true =
      (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false false -
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false true) +
        γ * (realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false false -
          realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false true) *
          (j : ℝ) -
        γ ^ 2 * (j : ℝ) * ((j : ℝ) + 1) / 2 := by
  have hReal := isRealizationFtxl_traj gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  obtain ⟨-, -, -, -, hrec_all⟩ := (isRealizationFtxl_iff ..).mp hReal
  obtain ⟨-, hp_rec, hy_rec, -⟩ := (isDiscreteFtxlRec_iff ..).mp (hrec_all ω)
  induction j with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ M + 1 + k := by omega
    have hact : trajAction (M + 1 + k) ω true = true := htail (M + 1 + k) (by omega)
    have hp_step := hp_rec (M + 1 + k) hk1
    have hy_step := hy_rec (M + 1 + k) hk1
    have hpf := congrArg (fun f ↦ f false false) hp_step
    have hpt := congrArg (fun f ↦ f false true) hp_step
    have hyf := congrArg (fun f ↦ f false false) hy_step
    have hyt := congrArg (fun f ↦ f false true) hy_step
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, purePayoffVector_apply,
      gameTwoPlayerBool_false, Function.update_of_ne (by decide : (true : Bool) ≠ false),
      Function.update_self, hact, Bool.false_eq_true, ↓reduceIte] at hpf hpt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyf hyt
    have hidx : M + 1 + (k + 1) = (M + 1 + k) + 1 := by omega
    rw [hidx]
    push_cast
    have hpd :
        realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1 + k + 1) ω false false -
          realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1 + k + 1) ω false true =
          (realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1) ω false false -
          realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1) ω false true) - γ * ((k : ℝ) + 1) := by
      linarith [ih.1, hpf, hpt]
    have hysub :
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1 + k + 1) ω false false -
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1 + k + 1) ω false true =
        (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1 + k) ω false false -
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
            (M + 1 + k) ω false true) +
          γ * (realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
              (M + 1 + k + 1) ω false false -
            realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
              (M + 1 + k + 1) ω false true) := by
      linarith [hyf, hyt]
    refine ⟨hpd, ?_⟩
    rw [hysub, ih.2, hpd]
    ring

private lemma realTwo_condExp_playerTrue_false (γ : ℝ) (y₀ : Bool → Bool → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    let : MeasurableSpace (ℕ → Bool → Bool) := trajMeasSpace (fun _ : Bool ↦ Bool)
    let μ := realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
    let qn : ℝ :=
      Real.exp ((y₀ true false - y₀ true true) - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2) /
        (1 + Real.exp ((y₀ true false - y₀ true true) - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2))
    μ[{ω | trajAction n ω true = false}.indicator (fun _ ↦ (1 : ℝ)) |
      trajFiltration (fun _ : Bool ↦ Bool) n] =ᵐ[μ] fun _ ↦ qn := by
  let : MeasurableSpace (ℕ → Bool → Bool) := trajMeasSpace (fun _ : Bool ↦ Bool)
  have : IsProbabilityMeasure
      (realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀) :=
    isProbabilityMeasure_realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  let μ := realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  let ℱ := trajFiltration (fun _ : Bool ↦ Bool)
  let x := realizationX gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  let b₁ : Bool → Bool := fun j ↦ if j then false else true
  let b₂ : Bool → Bool := fun _ ↦ false
  let A₁ : Set (ℕ → Bool → Bool) := {ω | trajAction n ω = b₁}
  let A₂ : Set (ℕ → Bool → Bool) := {ω | trajAction n ω = b₂}
  have hReal := isRealizationFtxl_traj gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  obtain ⟨-, -, hmeas, hce, -⟩ := (isRealizationFtxl_iff ..).mp hReal
  have hunion : {ω : ℕ → Bool → Bool | trajAction n ω true = false} = A₁ ∪ A₂ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, A₁, A₂]
    constructor
    · intro h
      cases hf : trajAction n ω false
      · right; ext j; cases j <;> simp [b₂, h, hf]
      · left; ext j; cases j <;> simp [b₁, h, hf]
    · rintro (h | h)
      · rw [h]; simp [b₁]
      · rw [h]
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have h12 : b₁ false = b₂ false := by rw [← h1, h2]
    simp [b₁, b₂] at h12
  have hind : {ω : ℕ → Bool → Bool | trajAction n ω true = false}.indicator (fun _ ↦ (1 : ℝ)) =
      A₁.indicator (fun _ ↦ (1 : ℝ)) + A₂.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [hunion]
    ext ω
    simp [Set.indicator_union_of_disjoint hdisj]
  have hint1 : Integrable (A₁.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (n + 1) _ (hmeas n hn b₁))
  have hint2 : Integrable (A₂.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (n + 1) _ (hmeas n hn b₂))
  have hadd : μ[{ω | trajAction n ω true = false}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
      μ[A₁.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] + μ[A₂.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] := by
    rw [hind]
    exact condExp_add hint1 hint2 (ℱ n)
  have hsum := hadd.trans ((hce n hn b₁).add (hce n hn b₂))
  refine hsum.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Fintype.prod_bool, b₁, b₂, ↓reduceIte, Bool.false_eq_true]
  have htot : (x n ω false).weights true + (x n ω false).weights false = 1 := by
    simpa [Fintype.sum_bool] using (x n ω false).total_of_fintype
  have hfac : (x n ω true).weights false * (x n ω false).weights true +
      (x n ω true).weights false * (x n ω false).weights false = (x n ω true).weights false := by
    rw [← mul_add, htot, mul_one]
  rw [hfac]
  have hxm :
      x n ω =
        logitProfile (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω) := by
    dsimp only [x]
    rw [realizationX_apply, mirrorProfile_negEntropyKernel_eq_logitProfile]
  rw [hxm, logitProfile_apply, logitSimplex_bool_weights_false,
    (realTwo_playerTrue_diff γ y₀ ω hn).2]

/-- Disproof of the literal deterministic-constant exponential convergence bound on the
convergence event `{x_n → x*}` under realization-based feedback: on `gameTwoPlayerBool`, for every
`γ > 0` and every neighborhood `U ∈ 𝓝 xStar`, there exists `y₀` with `logitProfile y₀ ∈ U` such
that for every deterministic `C : ℝ` and `c > 0`, the set of trajectories converging to `xStar`
that violate the exponential bound at some finite horizon `T ≥ 1` has strictly positive probability
(and is in particular nonempty). -/
theorem not_thm_FTXL_pure_literal_on_conv_event
    {γ : ℝ} (hγ : 0 < γ)
    {U : Set (Bool → Convexity.StdSimplex ℝ Bool)}
    (hU : U ∈ 𝓝 (fun _ : Bool ↦ Convexity.StdSimplex.single (R := ℝ) true)) :
    ∃ y₀ : Bool → Bool → ℝ,
      logitProfile y₀ ∈ U ∧
      ∀ (C : ℝ) {c : ℝ}, 0 < c →
        let : MeasurableSpace (ℕ → Bool → Bool) := trajMeasSpace (fun _ : Bool ↦ Bool)
        let μ := realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
        let x := realizationX gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
        let xStar : Bool → Convexity.StdSimplex ℝ Bool :=
          fun _ ↦ Convexity.StdSimplex.single true
        (0 < μ.real {ω | Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) ∧
          ∃ T : ℕ, 1 ≤ T ∧
            Real.exp (C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
              (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3)) <
            profileDist (x T ω) xStar}) ∧
        (∃ ω, Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) ∧
          ∃ T : ℕ, 1 ≤ T ∧
            Real.exp (C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
              (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3)) <
            profileDist (x T ω) xStar) := by
  obtain ⟨y₀, hy₀U⟩ := exists_logitProfile_mem_nhds hU
  refine ⟨y₀, hy₀U, fun C {c} hc ↦ ?_⟩
  let : MeasurableSpace (ℕ → Bool → Bool) := trajMeasSpace (fun _ : Bool ↦ Bool)
  have : IsProbabilityMeasure
      (realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀) :=
    isProbabilityMeasure_realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  let μ := realizationTrajMeasure gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  let ℱ := trajFiltration (fun _ : Bool ↦ Bool)
  let x := realizationX gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  let xStar : Bool → Convexity.StdSimplex ℝ Bool := fun _ ↦ Convexity.StdSimplex.single true
  let z₀ : ℝ := y₀ true false - y₀ true true
  let q : ℕ → ℝ := fun n ↦
    Real.exp (z₀ - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2) /
      (1 + Real.exp (z₀ - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2))
  have hq_pos : ∀ n, 0 < q n := fun n ↦ by dsimp only [q]; positivity
  have hq_le_exp : ∀ n, q n ≤ Real.exp (z₀ - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2) := fun n ↦
    div_le_self (Real.exp_pos _).le
      (by linarith [Real.exp_pos (z₀ - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2)])
  have hReal := isRealizationFtxl_traj gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
  obtain ⟨-, -, hmeas_act, -, -⟩ := (isRealizationFtxl_iff ..).mp hReal
  have hA_meas : ∀ n ≥ 1,
      MeasurableSet[ℱ (n + 1)] {ω : ℕ → Bool → Bool | trajAction n ω true = false} := by
    intro n hn
    have hunion : {ω : ℕ → Bool → Bool | trajAction n ω true = false} =
        {ω | trajAction n ω = fun j ↦ if j then false else true} ∪
        {ω | trajAction n ω = fun _ ↦ false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        cases hf : trajAction n ω false
        · right; ext j; cases j <;> simp [h, hf]
        · left; ext j; cases j <;> simp [h, hf]
      · rintro (h | h)
        · rw [h]; simp
        · rw [h]
    rw [hunion]
    exact (hmeas_act n hn _).union (hmeas_act n hn _)
  have hstep : ∀ {n : ℕ} (_ : 1 ≤ n) {S : Set (ℕ → Bool → Bool)}, MeasurableSet[ℱ n] S →
      μ.real (S ∩ {ω | trajAction n ω true = false}) = μ.real S * q n := by
    intro n hn S hS
    exact measureReal_inter_eq_mul_of_condExp_eq_const (ℱ.le n) hS
      (ℱ.le (n + 1) _ (hA_meas n hn))
      (realTwo_condExp_playerTrue_false γ y₀ hn) (fun _ _ ↦ rfl)
  let N₀ : ℕ := Nat.ceil (|y₀ false false - y₀ false true| / (5 * γ ^ 2) + 1)
  obtain ⟨N, hN_ge, hN_exp⟩ := exists_nat_quad_sub_rpow_lt N₀
    (a := c * γ ^ 2 / 2) (b := (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3))
    (p := (5 : ℝ) / 3) (C := C) (B := Real.log (1 / 2))
    (by positivity) (by norm_num)
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN_ge
  let Cset : ℕ → Set (ℕ → Bool → Bool) :=
    fun m ↦ {ω | ∀ k ∈ Finset.Icc 1 m, trajAction k ω true = false}
  have hC_meas_pos : ∀ m : ℕ, MeasurableSet[ℱ (m + 1)] (Cset m) ∧ 0 < μ.real (Cset m) := by
    intro m
    induction m with
    | zero =>
      have h0 : Cset 0 = Set.univ := by ext ω; simp [Cset]; omega
      rw [h0]
      exact ⟨MeasurableSet.univ, by simp [μ]⟩
    | succ k ih =>
      have hrec : Cset (k + 1) = Cset k ∩ {ω | trajAction (k + 1) ω true = false} := by
        ext ω
        simp only [Cset, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
        constructor
        · intro h
          exact ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, h (k + 1) ⟨by omega, le_rfl⟩⟩
        · rintro ⟨h1, h2⟩ j ⟨hj1, hj2⟩
          rcases lt_or_eq_of_le hj2 with hlt | rfl
          · exact h1 j ⟨hj1, by omega⟩
          · exact h2
      rw [hrec]
      have hmeas' : MeasurableSet[ℱ (k + 1 + 1)]
          (Cset k ∩ {ω | trajAction (k + 1) ω true = false}) :=
        (ℱ.mono (Nat.le_succ (k + 1)) _ ih.1).inter (hA_meas (k + 1) (by omega))
      have hval : μ.real (Cset k ∩ {ω | trajAction (k + 1) ω true = false}) =
          μ.real (Cset k) * q (k + 1) :=
        hstep (by omega) ih.1
      exact ⟨hmeas', by rw [hval]; exact mul_pos ih.2 (hq_pos (k + 1))⟩
  let M : ℕ := max N (max (Nat.ceil (2 / γ ^ 2)) (Nat.ceil (z₀ + 2)))
  have hNM : N ≤ M := le_max_left _ _
  have hMγ : 2 / γ ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right N _))
  have hMz : z₀ + 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right N _))
  have hq_tail : ∀ k : ℕ,
      q (M + 1 + k) ≤ Real.exp (z₀ - ((M + 1 : ℕ) : ℝ)) * (Real.exp (-1)) ^ k := by
    intro k
    refine (hq_le_exp (M + 1 + k)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 ≤ γ ^ 2 * (M : ℝ) / 2 := by
      have hmul : 2 ≤ γ ^ 2 * (M : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hMγ
        linarith
      linarith
    have h2 : ((M + 1 + k : ℕ) : ℝ) ≤
        γ ^ 2 * ((M + 1 + k : ℕ) : ℝ) * (((M + 1 + k : ℕ) : ℝ) - 1) / 2 := by
      have hm_le : (M : ℝ) ≤ ((M + 1 + k : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hnn : 0 ≤ γ ^ 2 * ((M + 1 + k : ℕ) : ℝ) / 2 := by positivity
      calc ((M + 1 + k : ℕ) : ℝ)
          = 1 * ((M + 1 + k : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ (γ ^ 2 * (M : ℝ) / 2) * ((M + 1 + k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (γ ^ 2 * ((M + 1 + k : ℕ) : ℝ) / 2) * (M : ℝ) := by ring
        _ ≤ (γ ^ 2 * ((M + 1 + k : ℕ) : ℝ) / 2) * (((M + 1 + k : ℕ) : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hm_le hnn
        _ = γ ^ 2 * ((M + 1 + k : ℕ) : ℝ) * (((M + 1 + k : ℕ) : ℝ) - 1) / 2 := by ring
    push_cast at h2 ⊢
    linarith
  have hexp_neg1_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have htsum_lt : ∑' k : ℕ, q (M + 1 + k) < 1 / 2 := by
    have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-1 : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)
    have hsum_q : Summable (fun k : ℕ ↦ q (M + 1 + k)) :=
      Summable.of_nonneg_of_le (fun k ↦ (hq_pos _).le) hq_tail (hgeom.mul_left _)
    have hle : ∑' k : ℕ, q (M + 1 + k) ≤
        Real.exp (z₀ - ((M + 1 : ℕ) : ℝ)) * (1 - Real.exp (-1 : ℝ))⁻¹ := by
      have h1 := hsum_q.tsum_le_tsum hq_tail (hgeom.mul_left _)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)] at h1
      exact h1
    have hinv_pos : 0 < 1 - Real.exp (-1 : ℝ) := by linarith
    have hinv_lt : (1 - Real.exp (-1 : ℝ))⁻¹ < 2 := by
      rw [inv_lt_comm₀ hinv_pos (by norm_num)]
      linarith
    have hexp_le : Real.exp (z₀ - ((M + 1 : ℕ) : ℝ)) ≤ Real.exp (-2 : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith
    have hexp2_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
      have hsq : Real.exp (-2 : ℝ) = (Real.exp (-1 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos (-1 : ℝ)]
    have hprod : Real.exp (z₀ - ((M + 1 : ℕ) : ℝ)) * (1 - Real.exp (-1 : ℝ))⁻¹ < (1 / 4) * 2 :=
      mul_lt_mul'' (lt_of_le_of_lt hexp_le hexp2_lt) hinv_lt
        (Real.exp_pos _).le (inv_pos.mpr hinv_pos).le
    linarith
  let Bad : Set (ℕ → Bool → Bool) := ⋃ k : ℕ, {ω | trajAction (M + 1 + k) ω true = false}
  let E₀ : Set (ℕ → Bool → Bool) := Cset N \ Bad
  have hE₀_pos : 0 < μ.real E₀ := by
    have hsub : Cset N ⊆ E₀ ∪ (Cset N ∩ Bad) := by
      intro ω hω
      by_cases hb : ω ∈ Bad
      · exact Or.inr ⟨hω, hb⟩
      · exact Or.inl ⟨hω, hb⟩
    have hunion_le : μ.real (Cset N) ≤ μ.real E₀ + μ.real (Cset N ∩ Bad) := by
      have h1 : μ (Cset N) ≤ μ E₀ + μ (Cset N ∩ Bad) :=
        (measure_mono hsub).trans (measure_union_le E₀ (Cset N ∩ Bad))
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
      simpa only [measureReal_def,
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] using h2
    have hterm : ∀ k : ℕ,
        μ.real (Cset N ∩ {ω | trajAction (M + 1 + k) ω true = false}) =
          μ.real (Cset N) * q (M + 1 + k) := fun k ↦
      hstep (by omega) (ℱ.mono (by omega : N + 1 ≤ M + 1 + k) _ (hC_meas_pos N).1)
    have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-1 : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)
    have hsum_q : Summable (fun k : ℕ ↦ q (M + 1 + k)) :=
      Summable.of_nonneg_of_le (fun k ↦ (hq_pos _).le) hq_tail (hgeom.mul_left _)
    have hsum_term : Summable (fun k : ℕ ↦
        μ.real (Cset N ∩ {ω | trajAction (M + 1 + k) ω true = false})) := by
      simp_rw [hterm]
      exact hsum_q.mul_left _
    have hbad_le : μ.real (Cset N ∩ Bad) ≤ μ.real (Cset N) * ∑' k : ℕ, q (M + 1 + k) := by
      have h1 : μ (Cset N ∩ Bad) ≤
          ∑' k : ℕ, μ (Cset N ∩ {ω | trajAction (M + 1 + k) ω true = false}) := by
        simpa only [Bad, Set.inter_iUnion] using
          measure_iUnion_le (μ := μ) fun k : ℕ ↦
            Cset N ∩ {ω | trajAction (M + 1 + k) ω true = false}
      have h2 : ∑' k : ℕ, μ (Cset N ∩ {ω | trajAction (M + 1 + k) ω true = false}) =
          ENNReal.ofReal (∑' k : ℕ,
            μ.real (Cset N ∩ {ω | trajAction (M + 1 + k) ω true = false})) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_term]
        congr 1
        ext k
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rw [h2] at h1
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h3
      simp_rw [hterm, tsum_mul_left] at h3
      exact h3
    have hbad_lt : μ.real (Cset N ∩ Bad) < μ.real (Cset N) * (1 / 2) :=
      lt_of_le_of_lt hbad_le (mul_lt_mul_of_pos_left htsum_lt (hC_meas_pos N).2)
    linarith [(hC_meas_pos N).2]
  let Target : Set (ℕ → Bool → Bool) :=
    {ω | Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) ∧
      ∃ T : ℕ, 1 ≤ T ∧
        Real.exp (C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
          (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3)) <
        profileDist (x T ω) xStar}
  have hE₀_sub : E₀ ⊆ Target := by
    intro ω ⟨hωC, hωBad⟩
    have htail : ∀ k ≥ M + 1, trajAction k ω true = true := by
      intro k hk
      cases hval : trajAction k ω true
      · exfalso
        apply hωBad
        exact Set.mem_iUnion.mpr ⟨k - (M + 1), by
          have heq : M + 1 + (k - (M + 1)) = k := by omega
          simpa [heq] using hval⟩
      · rfl
    have hconv : Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) := by
      have hfun : (fun n ↦ x n ω) = fun n ↦ mirrorProfile (fun _ ↦ negEntropyKernel)
          (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω) := by
        ext n
        dsimp only [x]
        rw [realizationX_apply]
      rw [hfun]
      refine tendsto_mirrorProfile_pure (fun _ ↦ negEntropyKernel)
        (fun n ↦ realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω)
        (fun _ ↦ true) fun i β hβ ↦ ?_
      have hβf : β = false := by cases β <;> simp_all
      subst hβf
      cases i with
      | true =>
        have heq :
            (fun n ↦ realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω
                true false -
              realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ n ω
                true true) =ᶠ[atTop]
            (fun n : ℕ ↦ z₀ - γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) / 2) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          exact (realTwo_playerTrue_diff γ y₀ ω hn).2
        refine Tendsto.congr' heq.symm ?_
        have hlin : Tendsto (fun n : ℕ ↦ (γ ^ 2 / 2) * (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
        have hbot : Tendsto (fun n : ℕ ↦ z₀ - (γ ^ 2 / 2) * (n : ℝ)) atTop atBot := by
          simpa [sub_eq_add_neg] using
            tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hlin)
        refine tendsto_atBot_mono' atTop ?_ hbot
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hquad : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith [hn2]
        have hmul : γ ^ 2 * (n : ℝ) ≤ γ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) := by
          nlinarith [hquad, sq_nonneg γ]
        linarith
      | false =>
        rw [← tendsto_add_atTop_iff_nat (M + 1)]
        let Y₀ :=
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false false -
          realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false true
        let P₀ :=
          realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false false -
          realizationP gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (M + 1) ω false true
        have heq : (fun j ↦
            realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
              (j + (M + 1)) ω false false -
            realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
              (j + (M + 1)) ω false true) =
            fun j : ℕ ↦ Y₀ + γ * P₀ * (j : ℝ) - γ ^ 2 * (j : ℝ) * ((j : ℝ) + 1) / 2 := by
          ext j
          rw [Nat.add_comm j (M + 1)]
          exact (realTwo_playerFalse_tail γ y₀ ω M htail j).2
        rw [heq]
        have hbot :
            Tendsto (fun j : ℕ ↦ (Y₀ + P₀ ^ 2 / 2) - (γ ^ 2 / 4) * (j : ℝ)) atTop atBot := by
          have hlin : Tendsto (fun j : ℕ ↦ (γ ^ 2 / 4) * (j : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
          simpa [sub_eq_add_neg] using
            tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hlin)
        refine tendsto_atBot_mono' atTop ?_ hbot
        filter_upwards [eventually_ge_atTop 1] with j _
        have hident :
            (Y₀ + P₀ ^ 2 / 2 - γ ^ 2 / 4 * (j : ℝ)) -
              (Y₀ + γ * P₀ * (j : ℝ) - γ ^ 2 * (j : ℝ) * ((j : ℝ) + 1) / 2) =
              (γ * (j : ℝ) - P₀) ^ 2 / 2 + γ ^ 2 * (j : ℝ) / 4 := by ring
        have hdiff_nn : 0 ≤ (γ * (j : ℝ) - P₀) ^ 2 / 2 + γ ^ 2 * (j : ℝ) / 4 := by positivity
        linarith
    refine ⟨hconv, N + 1, Nat.succ_pos N, ?_⟩
    have hdiff_eq := (realTwo_playerFalse_prefix γ y₀ ω hωC (by omega : 1 ≤ N + 1) le_rfl).2
    have hdiff_pos : 0 < realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω
        false false -
        realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω false true := by
      rw [hdiff_eq]
      have hN₀ : |y₀ false false - y₀ false true| / (5 * γ ^ 2) + 1 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 N₀).trans hN_ge)
      have hmul : |y₀ false false - y₀ false true| < 5 * γ ^ 2 * (N : ℝ) := by
        have hpos5 : 0 < 5 * γ ^ 2 := by positivity
        have hlt : |y₀ false false - y₀ false true| / (5 * γ ^ 2) < (N : ℝ) := by linarith
        exact (div_lt_iff₀ hpos5).mp hlt |> fun h ↦ by linarith
      have hNN : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) := by
        have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        push_cast
        nlinarith
      have h5 : 5 * γ ^ 2 * (N : ℝ) ≤
          5 * γ ^ 2 * ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ 5 * γ ^ 2)
        linarith
      linarith [neg_abs_le (y₀ false false - y₀ false true)]
    have hdist_gt : (1 / 2 : ℝ) < profileDist (x (N + 1) ω) xStar := by
      have hge := abs_weights_sub_le_profileDist (x (N + 1) ω) xStar false false
      have hxm : x (N + 1) ω = logitProfile
          (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω) := by
        dsimp only [x]
        rw [realizationX_apply, mirrorProfile_negEntropyKernel_eq_logitProfile]
      rw [hxm] at hge
      have hwf : (logitProfile
          (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω) false).weights
          false =
          Real.exp
            (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω false false -
              realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω false true) /
          (1 + Real.exp
            (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
                (N + 1) ω false false -
              realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
                (N + 1) ω false true)) := by
        rw [logitProfile_apply, logitSimplex_bool_weights_false]
      have hhalf : (1 / 2 : ℝ) < Real.exp
          (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω false false -
            realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω false true) /
          (1 + Real.exp
            (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
                (N + 1) ω false false -
              realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
                (N + 1) ω false true)) := by
        have hexp1 : 1 < Real.exp _ := Real.one_lt_exp_iff.mpr hdiff_pos
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hxst : (xStar false).weights false = 0 := by simp [xStar]
      have hwnn : 0 ≤ (logitProfile
          (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀ (N + 1) ω)
          false).weights false :=
        (logitProfile (realizationY gameTwoPlayerBool (fun _ ↦ negEntropyKernel) γ y₀
          (N + 1) ω) false).weights_nonneg false
      rw [hxst, sub_zero, abs_of_nonneg hwnn, hwf] at hge
      rw [← hxm] at hge
      linarith
    have hexp_lt : Real.exp (C - c * γ ^ 2 * (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2) +
        (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * ((N + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 3)) < 1 / 2 := by
      have harg : C - c * γ ^ 2 * (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2) +
          (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * ((N + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 3) <
          Real.log (1 / 2) := by
        linarith
      exact (Real.exp_lt_exp.mpr harg).trans_eq (Real.exp_log (by norm_num))
    exact hexp_lt.trans hdist_gt
  have hTarget_pos : 0 < μ.real Target := lt_of_lt_of_le hE₀_pos (measureReal_mono hE₀_sub)
  have hTarget_ne : Target.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hTarget_pos
    exact lt_irrefl 0 hTarget_pos
  exact ⟨hTarget_pos, hTarget_ne⟩

end RealizationCounterexample

/-! ## 4. Bandit-Feedback Counterexample and Non-Vacuity -/

section BanditCounterexample

/-- Explicit-exploration schedule $\varepsilon_n = \frac{1}{2} n^{-1/4}$ with exponent
$\ell_\varepsilon = 1 / 4 \in (0, 1 / 2)$. -/
noncomputable def banditSchedule (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))

/-- Definitional formula for `banditSchedule`. -/
theorem banditSchedule_def :
    banditSchedule = fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  by rfl

/-- Pointwise evaluation formula for `banditSchedule`. -/
@[simp, grind =]
theorem banditSchedule_apply (n : ℕ) :
    banditSchedule n = (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  by rfl

/-- Positivity of `banditSchedule n` for `n ≥ 1`. -/
theorem banditSchedule_pos {n : ℕ} (hn : 1 ≤ n) : 0 < banditSchedule n := by
  rw [banditSchedule_apply]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hn' _)

/-- Upper bound `banditSchedule n ≤ 1` for `n ≥ 1`. -/
theorem banditSchedule_le_one {n : ℕ} (hn : 1 ≤ n) : banditSchedule n ≤ 1 := by
  rw [banditSchedule_apply]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  linarith

/-- Standing-hypothesis non-vacuity for `IsBanditFtxl` on `singlePlayerGapGame` and
`banditTrajMeasure` with exploration schedule `banditSchedule`. -/
theorem nonvacuity_banditFtxl (γ : ℝ) (y₀ : Unit → Bool → ℝ) :
    @IsProbabilityMeasure (ℕ → Unit → Bool) (trajMeasSpace (fun _ : Unit ↦ Bool))
      (banditTrajMeasure singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
        banditSchedule (fun _ hn ↦ banditSchedule_pos hn)
        (fun _ hn ↦ banditSchedule_le_one hn) y₀) ∧
    @IsBanditFtxl Unit _ (fun _ : Unit ↦ Bool) _ _ _
      singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀
      (ℕ → Unit → Bool) (trajMeasSpace (fun _ : Unit ↦ Bool))
      (banditTrajMeasure singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
        banditSchedule (fun _ hn ↦ banditSchedule_pos hn)
        (fun _ hn ↦ banditSchedule_le_one hn) y₀)
      (trajFiltration (fun _ : Unit ↦ Bool))
      (banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀)
      (banditP singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀)
      (banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀)
      trajAction :=
  ⟨isProbabilityMeasure_banditTrajMeasure singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
      banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀,
    isBanditFtxl_traj singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
      banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀⟩

private lemma banditSingle_iwe_false (ε : ℝ) (x : Unit → Convexity.StdSimplex ℝ Bool)
    (a : Unit → Bool) :
    banditIweSignal singlePlayerGapGame ε x a () false = 0 := by
  rw [banditIweSignal_apply]
  split_ifs with h
  · simp [singlePlayerGapGame_apply, h]
  · rfl

private lemma banditSingle_iwe_true_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x : Unit → Convexity.StdSimplex ℝ Bool) (a : Unit → Bool) :
    0 ≤ banditIweSignal singlePlayerGapGame ε x a () true := by
  rw [banditIweSignal_apply]
  split_ifs with h
  · simp only [singlePlayerGapGame_apply, h, ↓reduceIte]
    exact div_nonneg zero_le_one (banditMixWeight_pos hε0 hε1 (x ()) true).le
  · exact le_rfl

private lemma banditSingle_iwe_true_ge_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x : Unit → Convexity.StdSimplex ℝ Bool) {a : Unit → Bool} (ha : a () = true) :
    1 ≤ banditIweSignal singlePlayerGapGame ε x a () true := by
  rw [banditIweSignal_apply, singlePlayerGapGame_apply]
  simp only [ha, ↓reduceIte]
  have hpos := banditMixWeight_pos hε0 hε1 (x ()) true
  have hsum : banditMixWeight ε (x ()) true + banditMixWeight ε (x ()) false = 1 := by
    simpa [Fintype.sum_bool] using sum_banditMixWeight ε (x ())
  have hle1 : banditMixWeight ε (x ()) true ≤ 1 := by
    linarith [banditMixWeight_pos hε0 hε1 (x ()) false]
  exact (one_le_div hpos).mpr hle1

private lemma banditSingle_prefix_eq (γ : ℝ) (y₀ : Unit → Bool → ℝ) (ω : ℕ → Unit → Bool)
    {N : ℕ} (hpref : ∀ k ∈ Finset.Icc 1 N, trajAction k ω () = false) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ N + 1) :
    banditP singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω = 0 ∧
    banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω = y₀ := by
  have hB := isBanditFtxl_traj singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
    banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀
  obtain ⟨hy1, -, -, -, hrec_all⟩ := (isBanditFtxl_iff ..).mp hB
  obtain ⟨hp1, hp_rec, hy_rec, -⟩ := (isDiscreteFtxlRec_iff ..).mp (hrec_all ω)
  induction n, hn1 using Nat.le_induction with
  | base => exact ⟨hp1, hy1 ω⟩
  | succ k hk ih =>
    have ih' := ih (by omega)
    have hact : trajAction k ω () = false := hpref k (Finset.mem_Icc.mpr ⟨hk, by omega⟩)
    have hsig : banditIweSignal singlePlayerGapGame (banditSchedule k)
        (banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ k ω)
        (trajAction k ω) = 0 := by
      ext i b
      have hi : i = () := Subsingleton.elim i ()
      subst hi
      cases b
      · exact banditSingle_iwe_false _ _ _
      · rw [banditIweSignal_apply, hact]
        simp
    have hp' :
        banditP singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ (k + 1) ω =
          0 := by
      rw [hp_rec k hk, ih'.1, hsig]
      simp
    have hy' :
        banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ (k + 1) ω =
          y₀ := by
      rw [hy_rec k hk, ih'.2, hp']
      simp
    exact ⟨hp', hy'⟩

private lemma banditSingle_false_const (γ : ℝ) (y₀ : Unit → Bool → ℝ) (ω : ℕ → Unit → Bool)
    {n : ℕ} (hn : 1 ≤ n) :
    banditP singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω () false = 0 ∧
    banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω () false =
      y₀ () false := by
  have hB := isBanditFtxl_traj singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
    banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀
  obtain ⟨hy1, -, -, -, hrec_all⟩ := (isBanditFtxl_iff ..).mp hB
  obtain ⟨hp1, hp_rec, hy_rec, -⟩ := (isDiscreteFtxlRec_iff ..).mp (hrec_all ω)
  induction n, hn using Nat.le_induction with
  | base => simp [hp1, hy1 ω]
  | succ k hk ih =>
    have hp_step := congrArg (fun f ↦ f () false) (hp_rec k hk)
    have hy_step := congrArg (fun f ↦ f () false) (hy_rec k hk)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, banditSingle_iwe_false, ih.1,
      mul_zero, add_zero] at hp_step
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih.2, hp_step, mul_zero,
      add_zero] at hy_step
    exact ⟨hp_step, hy_step⟩

private lemma banditSingle_tendsto_of_hit {γ : ℝ} (hγ : 0 < γ) (y₀ : Unit → Bool → ℝ)
    (ω : ℕ → Unit → Bool) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hhit : trajAction k₀ ω () = true) :
    Tendsto (fun n ↦ banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω)
      atTop (𝓝 (fun _ : Unit ↦ Convexity.StdSimplex.single true)) := by
  have hB := isBanditFtxl_traj singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
    banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀
  obtain ⟨-, -, -, -, hrec_all⟩ := (isBanditFtxl_iff ..).mp hB
  obtain ⟨hp1, hp_rec, hy_rec, -⟩ := (isDiscreteFtxlRec_iff ..).mp (hrec_all ω)
  have hp_nonneg : ∀ n ≥ 1,
      0 ≤ banditP singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀
        n ω () true := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [hp1]
    | succ k hk ih =>
      have hp_step := congrArg (fun f ↦ f () true) (hp_rec k hk)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp_step
      have hnn := banditSingle_iwe_true_nonneg (banditSchedule_pos hk) (banditSchedule_le_one hk)
        (banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ k ω)
        (trajAction k ω)
      linarith [mul_nonneg hγ.le hnn]
  have hp_ge_γ : ∀ n ≥ k₀ + 1,
      γ ≤ banditP singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀
        n ω () true := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hp_step := congrArg (fun f ↦ f () true) (hp_rec k₀ hk₀)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp_step
      have h1 := banditSingle_iwe_true_ge_one (banditSchedule_pos hk₀) (banditSchedule_le_one hk₀)
        (banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ k₀ ω) hhit
      have hnn := hp_nonneg k₀ hk₀
      nlinarith
    | succ k hk ih =>
      have hp_step := congrArg (fun f ↦ f () true) (hp_rec k (by omega))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp_step
      have hnn := banditSingle_iwe_true_nonneg (banditSchedule_pos (by omega : 1 ≤ k))
        (banditSchedule_le_one (by omega : 1 ≤ k))
        (banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ k ω)
        (trajAction k ω)
      linarith [mul_nonneg hγ.le hnn]
  have hy_lin : ∀ j : ℕ,
      banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ k₀ ω () true +
          γ ^ 2 * (j : ℝ) ≤
        banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀
          (k₀ + j) ω () true := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      have hidx : k₀ + (m + 1) = (k₀ + m) + 1 := by omega
      rw [hidx]
      have hy_step := congrArg (fun f ↦ f () true) (hy_rec (k₀ + m) (by omega))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy_step
      have hp_m := hp_ge_γ ((k₀ + m) + 1) (by omega)
      push_cast
      nlinarith
  have hfun :
      (fun n ↦
        banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω) =
      fun n ↦ mirrorProfile (fun _ ↦ negEntropyKernel)
        (banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω) :=
    funext fun n ↦ banditX_apply _ _ _ _ _ n ω
  rw [hfun]
  refine tendsto_mirrorProfile_pure (fun _ ↦ negEntropyKernel)
    (fun n ↦ banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ n ω)
    (fun _ ↦ true) fun i β hβ ↦ ?_
  have hi : i = () := Subsingleton.elim i ()
  subst hi
  have hβf : β = false := by cases β <;> simp_all
  subst hβf
  rw [← tendsto_add_atTop_iff_nat k₀]
  have hbot : Tendsto (fun j : ℕ ↦
      (y₀ () false -
        banditY singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀ k₀ ω () true) -
        γ ^ 2 * (j : ℝ)) atTop atBot := by
    have hlin : Tendsto (fun j : ℕ ↦ γ ^ 2 * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hγ)
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hlin)
  refine tendsto_atBot_mono' atTop ?_ hbot
  filter_upwards [eventually_ge_atTop 0] with j _
  rw [Nat.add_comm j k₀]
  have hfc := (banditSingle_false_const γ y₀ ω (by omega : 1 ≤ k₀ + j)).2
  linarith [hy_lin j]

/-- Disproof of the literal deterministic-constant exponential convergence bound on the
convergence event `{x_n → x*}` under bandit `(IWE)` feedback with exploration schedule
`banditSchedule`: on `singlePlayerGapGame`, for every `γ > 0` and every neighborhood
`U ∈ 𝓝 xStar`, there exists `y₀` with `logitProfile y₀ ∈ U` such that for every deterministic
`C : ℝ` and `c > 0`, the set of trajectories converging to `xStar` that violate the exponential
bound at some finite horizon `T ≥ 1` has strictly positive probability (and is nonempty). -/
theorem not_thm_FTXL_bandit_literal_on_conv_event
    {γ : ℝ} (hγ : 0 < γ)
    {U : Set (Unit → Convexity.StdSimplex ℝ Bool)}
    (hU : U ∈ 𝓝 (fun _ : Unit ↦ Convexity.StdSimplex.single (R := ℝ) true)) :
    ∃ y₀ : Unit → Bool → ℝ,
      logitProfile y₀ ∈ U ∧
      ∀ (C : ℝ) {c : ℝ}, 0 < c →
        let : MeasurableSpace (ℕ → Unit → Bool) := trajMeasSpace (fun _ : Unit ↦ Bool)
        let μ := banditTrajMeasure singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
          banditSchedule (fun _ hn ↦ banditSchedule_pos hn)
          (fun _ hn ↦ banditSchedule_le_one hn) y₀
        let x := banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀
        let xStar : Unit → Convexity.StdSimplex ℝ Bool :=
          fun _ ↦ Convexity.StdSimplex.single true
        (0 < μ.real {ω | Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) ∧
          ∃ T : ℕ, 1 ≤ T ∧
            Real.exp (C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
              (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5) * (T : ℝ) ^ ((9 : ℝ) / 5)) <
            profileDist (x T ω) xStar}) ∧
        (∃ ω, Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) ∧
          ∃ T : ℕ, 1 ≤ T ∧
            Real.exp (C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
              (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5) * (T : ℝ) ^ ((9 : ℝ) / 5)) <
            profileDist (x T ω) xStar) := by
  obtain ⟨y₀, hy₀U⟩ := exists_logitProfile_mem_nhds hU
  refine ⟨y₀, hy₀U, fun C {c} hc ↦ ?_⟩
  let : MeasurableSpace (ℕ → Unit → Bool) := trajMeasSpace (fun _ : Unit ↦ Bool)
  have : IsProbabilityMeasure
      (banditTrajMeasure singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
        banditSchedule (fun _ hn ↦ banditSchedule_pos hn)
        (fun _ hn ↦ banditSchedule_le_one hn) y₀) :=
    isProbabilityMeasure_banditTrajMeasure singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
      banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀
  let μ := banditTrajMeasure singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
    banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀
  let ℱ := trajFiltration (fun _ : Unit ↦ Bool)
  let x := banditX singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ banditSchedule y₀
  let xStar : Unit → Convexity.StdSimplex ℝ Bool := fun _ ↦ Convexity.StdSimplex.single true
  have hB := isBanditFtxl_traj singlePlayerGapGame (fun _ ↦ negEntropyKernel) γ
    banditSchedule (fun _ hn ↦ banditSchedule_pos hn) (fun _ hn ↦ banditSchedule_le_one hn) y₀
  obtain ⟨-, -, hmeas_act, hce_act, -⟩ := (isBanditFtxl_iff ..).mp hB
  have hd₀_pos : 0 < profileDist (logitProfile y₀) xStar := by
    rw [profileDist_logitProfile_unit_single_true]
    positivity
  obtain ⟨N, hN_ge, hN_exp⟩ := exists_nat_quad_sub_rpow_lt 1
    (a := c * γ ^ 2 / 2) (b := (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5))
    (p := (9 : ℝ) / 5) (C := C) (B := Real.log (profileDist (logitProfile y₀) xStar))
    (by positivity) (by norm_num)
  let bFalse : Unit → Bool := fun _ ↦ false
  let bTrue : Unit → Bool := fun _ ↦ true
  let Bset : ℕ → Set (ℕ → Unit → Bool) :=
    fun m ↦ {ω | ∀ k ∈ Finset.Icc 1 m, trajAction k ω () = false}
  have hB_meas_pos : ∀ m : ℕ, MeasurableSet[ℱ (m + 1)] (Bset m) ∧ 0 < μ.real (Bset m) := by
    intro m
    induction m with
    | zero =>
      have h0 : Bset 0 = Set.univ := by ext ω; simp [Bset]; omega
      rw [h0]
      exact ⟨MeasurableSet.univ, by simp [μ]⟩
    | succ k ih =>
      have hrec : Bset (k + 1) = Bset k ∩ {ω | trajAction (k + 1) ω = bFalse} := by
        ext ω
        simp only [Bset, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
        constructor
        · intro h
          refine ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, ?_⟩
          ext i
          have hi : i = () := Subsingleton.elim i ()
          subst hi
          exact h (k + 1) ⟨by omega, le_rfl⟩
        · rintro ⟨h1, h2⟩ j ⟨hj1, hj2⟩
          rcases lt_or_eq_of_le hj2 with hlt | rfl
          · exact h1 j ⟨hj1, by omega⟩
          · exact congrFun h2 ()
      rw [hrec]
      have hmeas' : MeasurableSet[ℱ (k + 1 + 1)]
          (Bset k ∩ {ω | trajAction (k + 1) ω = bFalse}) :=
        (ℱ.mono (Nat.le_succ (k + 1)) _ ih.1).inter (hmeas_act (k + 1) (by omega) bFalse)
      have hconst : ∀ ω ∈ Bset k,
          (∏ i : Unit, banditMixWeight (banditSchedule (k + 1)) (x (k + 1) ω i) (bFalse i)) =
            banditMixWeight (banditSchedule (k + 1)) (logitProfile y₀ ()) false := by
        intro ω hω
        have hyk := (banditSingle_prefix_eq γ y₀ ω hω (by omega : 1 ≤ k + 1) le_rfl).2
        have hxk : x (k + 1) ω = logitProfile y₀ := by
          dsimp only [x]
          rw [banditX_apply, hyk, mirrorProfile_negEntropyKernel_eq_logitProfile]
        simp [hxk, bFalse]
      have hval := measureReal_inter_eq_mul_of_condExp_eq_const (ℱ.le (k + 1)) ih.1
        (ℱ.le (k + 2) _ (hmeas_act (k + 1) (by omega) bFalse))
        (hce_act (k + 1) (by omega) bFalse) hconst
      have hwpos := banditMixWeight_pos (banditSchedule_pos (by omega : 1 ≤ k + 1))
        (banditSchedule_le_one (by omega : 1 ≤ k + 1)) (logitProfile y₀ ()) false
      exact ⟨hmeas', by rw [hval]; exact mul_pos ih.2 hwpos⟩
  let E₀ : Set (ℕ → Unit → Bool) := Bset N ∩ {ω | trajAction (N + 1) ω = bTrue}
  have hE₀_pos : 0 < μ.real E₀ := by
    have hconst : ∀ ω ∈ Bset N,
        (∏ i : Unit, banditMixWeight (banditSchedule (N + 1)) (x (N + 1) ω i) (bTrue i)) =
          banditMixWeight (banditSchedule (N + 1)) (logitProfile y₀ ()) true := by
      intro ω hω
      have hyN := (banditSingle_prefix_eq γ y₀ ω hω (by omega : 1 ≤ N + 1) le_rfl).2
      have hxN : x (N + 1) ω = logitProfile y₀ := by
        dsimp only [x]
        rw [banditX_apply, hyN, mirrorProfile_negEntropyKernel_eq_logitProfile]
      simp [hxN, bTrue]
    have hval := measureReal_inter_eq_mul_of_condExp_eq_const (ℱ.le (N + 1)) (hB_meas_pos N).1
      (ℱ.le (N + 2) _ (hmeas_act (N + 1) (by omega) bTrue))
      (hce_act (N + 1) (by omega) bTrue) hconst
    have hwpos := banditMixWeight_pos (banditSchedule_pos (by omega : 1 ≤ N + 1))
      (banditSchedule_le_one (by omega : 1 ≤ N + 1)) (logitProfile y₀ ()) true
    rw [hval]
    exact mul_pos (hB_meas_pos N).2 hwpos
  let Target : Set (ℕ → Unit → Bool) :=
    {ω | Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) ∧
      ∃ T : ℕ, 1 ≤ T ∧
        Real.exp (C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
          (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5) * (T : ℝ) ^ ((9 : ℝ) / 5)) <
        profileDist (x T ω) xStar}
  have hE₀_sub : E₀ ⊆ Target := by
    intro ω ⟨hωB, hωHit⟩
    have hhit : trajAction (N + 1) ω () = true := congrFun hωHit ()
    refine ⟨banditSingle_tendsto_of_hit hγ y₀ ω (by omega) hhit, N + 1, Nat.succ_pos N, ?_⟩
    have hyN := (banditSingle_prefix_eq γ y₀ ω hωB (by omega : 1 ≤ N + 1) le_rfl).2
    have hxN : x (N + 1) ω = logitProfile y₀ := by
      dsimp only [x]
      rw [banditX_apply, hyN, mirrorProfile_negEntropyKernel_eq_logitProfile]
    rw [hxN]
    have harg : C - c * γ ^ 2 * (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2) +
        (5 / 9 : ℝ) * c * γ ^ ((9 : ℝ) / 5) * ((N + 1 : ℕ) : ℝ) ^ ((9 : ℝ) / 5) <
        Real.log (profileDist (logitProfile y₀) xStar) := by
      linarith
    exact (Real.exp_lt_exp.mpr harg).trans_eq (Real.exp_log hd₀_pos)
  have hTarget_pos : 0 < μ.real Target := lt_of_lt_of_le hE₀_pos (measureReal_mono hE₀_sub)
  have hTarget_ne : Target.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hTarget_pos
    exact lt_irrefl 0 hTarget_pos
  exact ⟨hTarget_pos, hTarget_ne⟩

end BanditCounterexample

end

end Papers.arxiv_2412_20365
