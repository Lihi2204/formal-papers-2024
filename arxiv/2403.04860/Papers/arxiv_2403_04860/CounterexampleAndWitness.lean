module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v1), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2403_04860.ExtrapolationDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2403_04860.ParameterClasses
import Papers.arxiv_2403_04860.SpecialRegimes
import Papers.arxiv_2403_04860.StochasticNesterov
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Erratum #3 Counterexample and Joint Non-Vacuity Witness (`arxiv-2403.04860`)

Canonical-filtration counterexample to the finite-expectation Fubini–Tonelli claim under
`(K_2)`/`(K_2^+)` in Theorem 4.1(i), together with a nontrivial canonical-filtration joint
non-vacuity witness on `H = ℝ` for all four parameter regimes of Section 5 of Hedy Attouch,
Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated gradient method with
general extrapolation coefficients"* (`arXiv:2403.04860v1`).

## Main declarations

- `Papers.«arxiv-2403.04860».exists_satisfiesK2Plus_not_summable_expectation_norm_sq`:
  canonical-filtration `(SNAG)` counterexample satisfying `(K_1^+)` and `(K_2^+)` where
  `∑ s_i^2 t_i^2 E[‖e_i‖^2]` diverges and `E[f(x_k) - min f]` is not `O(1 / (s_k t_k^2))`.
- `Papers.«arxiv-2403.04860».srag_joint_nonvacuity_witness`: nontrivial canonical-filtration
  joint witness on `H = ℝ` satisfying all four Section 5 corollaries simultaneously.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v1`):
- Canonical filtrations (`snagCanonicalFiltration`, `sragCanonicalFiltration`, lines 815–820, 1135)
  and Theorem 4.1(i) (`\label{thm:SNAG}`, lines 846–854, 981–985):
  `exists_satisfiesK2Plus_not_summable_expectation_norm_sq`.
- Corollaries 5.3, 5.4, and 5.5 (lines 1662–1727): `srag_joint_nonvacuity_witness`.

## Formalization notes

In `main.tex` lines 847–854 and 983–985 (Theorem 3(i)), the paper invokes
Fubini–Tonelli together with `(K_2)` to assert that `∑_{i=1}^∞ s_i^2 t_i^2 E[‖e_i‖^2] < +∞`
(and writes `s_k^2 t_k^2` for `s_k t_k^2` on the LHS of line 983). Condition `(K_2)` (and even
`(K_2^+)`) only bounds the almost-sure pathwise sum of `s_i^2 t_i^2 σ_i^2`, not its expectation,
so both the `ℝ`-valued expectation bound and the `O(1 / (s_k t_k^2))` mean rate can fail unless
`∑ s_i^2 t_i^2 E[‖e_i‖^2] < ∞` is assumed separately. An explicit canonical-filtration
counterexample is constructed in `exists_satisfiesK2Plus_not_summable_expectation_norm_sq`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2403_04860

/-! ### 1. Discrete `ℕ × Bool` measure, quadratic potential, and observation-code helpers -/

section DiscreteHelpers

private def symProdBoolPMF (a : ℕ → ℝ) (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : HasSum (fun n ↦ 2 * a n) 1) : PMF (ℕ × Bool) :=
  ⟨fun x ↦ ENNReal.ofReal (a x.1), by
    rw [CompleteLattice.summable.hasSum_iff, tsum_prod']
    have hpair : ∀ n : ℕ, (∑' _ : Bool, ENNReal.ofReal (a n)) = ENNReal.ofReal (2 * a n) :=
      fun n ↦ by
        rw [tsum_bool, ← ENNReal.ofReal_add (ha_nn n) (ha_nn n), two_mul]
    simp_rw [hpair]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg zero_le_two (ha_nn n)) ha_sum.summable,
      ha_sum.tsum_eq, ENNReal.ofReal_one]⟩

private lemma symProdBoolPMF_measureReal_singleton {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : HasSum (fun n ↦ 2 * a n) 1) (n : ℕ) (b : Bool) :
    (symProdBoolPMF a ha_nn ha_sum).toMeasure.real {(n, b)} = a n := by
  rw [measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (n, b))]
  exact ENNReal.toReal_ofReal (ha_nn n)

private lemma integrable_of_support_fst_eq {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : HasSum (fun n ↦ 2 * a n) 1) {k : ℕ} {g : ℕ × Bool → ℝ}
    (hsupp : ∀ ω, ω.1 ≠ k → g ω = 0) :
    Integrable g (symProdBoolPMF a ha_nn ha_sum).toMeasure := by
  refine (MemLp.of_bound (StronglyMeasurable.of_discrete.aestronglyMeasurable)
    (max |g (k, false)| |g (k, true)|) (ae_of_all _ fun ⟨n, b⟩ ↦ ?_)).integrable one_le_two
  by_cases hn : n = k
  · subst hn
    cases b <;> simp [Real.norm_eq_abs]
  · simp only [hsupp (n, b) hn, norm_zero]
    exact le_max_of_le_left (abs_nonneg _)

private lemma integral_symProdBoolPMF_of_support_fst_eq {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : HasSum (fun n ↦ 2 * a n) 1) {k : ℕ} {g : ℕ × Bool → ℝ}
    (hsupp : ∀ ω, ω.1 ≠ k → g ω = 0) :
    ∫ ω, g ω ∂(symProdBoolPMF a ha_nn ha_sum).toMeasure =
      a k * g (k, false) + a k * g (k, true) := by
  let μ := (symProdBoolPMF a ha_nn ha_sum).toMeasure
  have hint := integrable_of_support_fst_eq ha_nn ha_sum hsupp
  rw [integral_countable hint]
  have hfin :
      (∑' ω : ℕ × Bool, μ.real {ω} • g ω) =
        ∑ ω ∈ ({(k, false), (k, true)} : Finset (ℕ × Bool)), μ.real {ω} • g ω := by
    refine tsum_eq_sum fun ω hω ↦ ?_
    have hne : ω.1 ≠ k := by
      intro hk
      apply hω
      rcases ω with ⟨n, b⟩
      dsimp only at hk
      subst hk
      cases b <;> simp
    simp [hsupp ω hne]
  rw [hfin, Finset.sum_pair (by simp)]
  simp [μ, smul_eq_mul, symProdBoolPMF_measureReal_singleton]

private lemma setIntegral_symProdBoolPMF_eq_zero {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : HasSum (fun n ↦ 2 * a n) 1) {k : ℕ} {g : ℕ × Bool → ℝ}
    (hsupp : ∀ ω, ω.1 ≠ k → g ω = 0) (hsymm : g (k, false) = -g (k, true))
    {s : Set (ℕ × Bool)} (hs : MeasurableSet s)
    (hmem : (k, false) ∈ s ↔ (k, true) ∈ s) :
    ∫ ω in s, g ω ∂(symProdBoolPMF a ha_nn ha_sum).toMeasure = 0 := by
  rw [← integral_indicator hs]
  have hsupp' : ∀ ω, ω.1 ≠ k → s.indicator g ω = 0 := fun ω hω ↦ by
    by_cases h : ω ∈ s <;> simp [h, hsupp ω hω]
  rw [integral_symProdBoolPMF_of_support_fst_eq ha_nn ha_sum hsupp']
  by_cases h : (k, true) ∈ s
  · have hf : (k, false) ∈ s := hmem.mpr h
    simp [h, hf, hsymm]
  · have hf : (k, false) ∉ s := fun hc ↦ h (hmem.mp hc)
    simp [h, hf]

private def obsCode (P : ℕ → Prop) [DecidablePred P] (ω : ℕ × Bool) : ℕ :=
  if P ω.1 then 2 * ω.1 + (if ω.2 then 2 else 1) else 0

private lemma obsCode_eq_zero_iff (P : ℕ → Prop) [DecidablePred P] (ω : ℕ × Bool) :
    obsCode P ω = 0 ↔ ¬ P ω.1 := by
  by_cases hp : P ω.1
  · simp only [obsCode, hp, ↓reduceIte, iff_false, not_true_eq_false]
    cases ω.2 <;> simp
  · simp [obsCode, hp]

private lemma comap_obsCode_le_of_finset {P : ℕ → Prop} [DecidablePred P]
    {mℱ : MeasurableSpace (ℕ × Bool)} (S₀ : Finset ℕ) (hS₀ : ∀ n, P n → n ∈ S₀)
    (hsing : ∀ n, P n → ∀ b : Bool, MeasurableSet[mℱ] ({(n, b)} : Set (ℕ × Bool))) :
    MeasurableSpace.comap (obsCode P) inferInstance ≤ mℱ := by
  rw [← measurable_iff_comap_le]
  refine measurable_to_countable' fun m ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hpre : obsCode P ⁻¹' {0} =
        (⋃ n ∈ S₀, if P n then ({(n, false), (n, true)} : Set (ℕ × Bool)) else ∅)ᶜ := by
      ext ⟨n, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, obsCode_eq_zero_iff, Set.mem_compl_iff,
        Set.mem_iUnion, exists_prop]
      constructor
      · intro hnp ⟨j, _, hj⟩
        split_ifs at hj with hjp
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hj
          rcases hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hnp hjp
        · exact hj
      · intro hall hp
        refine hall ⟨n, hS₀ n hp, ?_⟩
        simp only [hp, ↓reduceIte]
        cases b <;> simp
    rw [hpre]
    refine (MeasurableSet.biUnion (Finset.countable_toSet S₀) fun n _ ↦ ?_).compl
    split_ifs with hp
    · exact (hsing n hp false).union (hsing n hp true)
    · exact MeasurableSet.empty
  · let n := (m - 1) / 2
    let b := decide (m % 2 = 0)
    have hcode : ∀ p : ℕ × Bool, obsCode P p = m ↔ P n ∧ p = (n, b) := by
      intro ⟨n', b'⟩
      constructor
      · intro h
        by_cases hp' : P n'
        · simp only [obsCode, hp', ↓reduceIte] at h
          have hn' : n' = n := by
            dsimp only [n]
            cases b'
            · simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
            · simp only [↓reduceIte] at h; omega
          have hb' : b' = b := by
            dsimp [b]
            cases b'
            · have hm1 : m % 2 = 1 := by simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
              simp [hm1]
            · have hm0' : m % 2 = 0 := by simp only [↓reduceIte] at h; omega
              simp [hm0']
          subst hn'; subst hb'
          exact ⟨hp', rfl⟩
        · simp only [obsCode, hp', ↓reduceIte] at h
          exact absurd h.symm hm0
      · rintro ⟨hp, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        dsimp only [obsCode]
        simp only [hp, ↓reduceIte]
        by_cases hm2 : m % 2 = 0
        · simp only [n, b, hm2, decide_true, ↓reduceIte]; omega
        · simp only [n, b, hm2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    by_cases hpn : P n
    · have hpre : obsCode P ⁻¹' {m} = {(n, b)} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hcode p, hpn, true_and]
      rw [hpre]
      exact hsing n hpn b
    · have hpre : obsCode P ⁻¹' {m} = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hcode p, hpn, false_and,
          Set.mem_empty_iff_false]
      rw [hpre]
      exact MeasurableSet.empty

private lemma condNoiseVar_le_const_ae {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {e : ℕ → Ω → H} (he_sm : ∀ k, StronglyMeasurable (e k))
    {c : ℕ → ℝ} (_hc_nn : ∀ k, 0 ≤ c k) (hc_bd : ∀ k ω, ‖e k ω‖ ≤ c k) (k : ℕ) :
    condNoiseVar ℱ μ e k ≤ᵐ[μ] fun _ ↦ c k ^ 2 := by
  have hmem : MemLp (e k) 2 μ :=
    MemLp.of_bound (he_sm k).aestronglyMeasurable (c k) (ae_of_all _ (hc_bd k))
  have hint_sq : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) μ :=
    hmem.integrable_norm_pow (by norm_num)
  have hmono := condExp_mono (m := ℱ k) hint_sq (integrable_const (c k ^ 2))
    (ae_of_all _ fun ω ↦ pow_le_pow_left₀ (norm_nonneg (e k ω)) (hc_bd k ω) 2)
  rw [condExp_const (ℱ.le k) (c k ^ 2)] at hmono
  rw [condNoiseVar_def]
  exact hmono

private lemma condNoiseStd_le_const_ae {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {e : ℕ → Ω → H} (he_sm : ∀ k, StronglyMeasurable (e k))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_bd : ∀ k ω, ‖e k ω‖ ≤ c k) (k : ℕ) :
    condNoiseStd ℱ μ e k ≤ᵐ[μ] fun _ ↦ c k := by
  filter_upwards [condNoiseVar_le_const_ae ℱ he_sm hc_nn hc_bd k] with ω hω
  rw [condNoiseStd_apply]
  exact (Real.sqrt_le_sqrt hω).trans_eq (Real.sqrt_sq (hc_nn k))

private lemma half_sub_one_sq_eq_half_norm :
    (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2) = fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - 1‖ ^ 2 := by
  ext y
  simp [Real.norm_eq_abs, sq_abs]

private lemma gradient_half_sub_one_sq (x : ℝ) :
    gradient (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2) x = x - 1 := by
  rw [half_sub_one_sq_eq_half_norm, gradient_half_norm_sub_sq]

private lemma isMinOn_half_sub_one_sq_iff (x : ℝ) :
    IsMinOn (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2) Set.univ x ↔ x = 1 := by
  rw [half_sub_one_sq_eq_half_norm, isMinOn_half_norm_sub_sq_iff]

private lemma isConvexLSmoothMin_half_sub_one_sq :
    IsConvexLSmoothMin (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2) (1 : ℝ≥0) := by
  rw [half_sub_one_sq_eq_half_norm]
  exact isConvexLSmoothMin_half_norm_sub_sq (1 : ℝ)

end DiscreteHelpers

/-! ### 2. Erratum #3 canonical-filtration counterexample -/

section ErratumThree

private def erratum3Weight (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / 2 : ℝ) ^ (n + 1)

private lemma erratum3Weight_nonneg (n : ℕ) : 0 ≤ erratum3Weight n := by
  dsimp only [erratum3Weight]
  split_ifs <;> positivity

private lemma erratum3Weight_hasSum : HasSum (fun n ↦ 2 * erratum3Weight n) 1 := by
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) 1 := by
    have h0 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
      simpa only [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using
        hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using h0.mul_left (1 / 2 : ℝ)
  have hsucc : HasSum (fun m : ℕ ↦ 2 * erratum3Weight (m + 1)) 1 := by
    refine hgeom.congr_fun fun m ↦ ?_
    simp only [erratum3Weight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    ring
  have h0 : (∑ i ∈ Finset.range 1, 2 * erratum3Weight i) = 0 := by
    simp [erratum3Weight]
  have hsum := (hasSum_nat_add_iff (f := fun n ↦ 2 * erratum3Weight n) 1).mp hsucc
  rwa [h0, add_zero] at hsum

private lemma erratum3_snagIter_eq (e : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    snagIter (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2) (fun _ ↦ 1) (fun _ ↦ 0) e 0 (k + 1) =
      1 - e k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [Nat.zero_add, snagIter_succ_of_one_le le_rfl, snagExtrap_succ, snagIter_zero, snagIter_one,
      sub_self, smul_zero, add_zero, gradient_half_sub_one_sq]
    simp only [one_smul]
    ring
  | succ n ih =>
    have hstep := snagIter_succ_of_one_le (f := fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2)
      (s := fun _ ↦ 1) (α := fun _ ↦ 0) (e := e) (x₀ := 0) (Nat.le_add_left 1 (n + 1))
    rw [hstep, snagExtrap_succ, zero_smul, add_zero, ih (Nat.le_add_left 1 n),
      gradient_half_sub_one_sq]
    simp only [one_smul]
    ring

/-- **Erratum #3 counterexample (`main.tex` lines 847–854 and 983–985)**: there exist a
probability space, smooth convex objective `f(x) = (1/2)(x - 1)^2` (`L = 1`), constant step size
`s ≡ 1`, extrapolation `α ≡ 0`, canonical `(SNAG)` filtration `ℱ`, and martingale-difference noise
`e` satisfying **all** hypotheses of Theorem 4.1 (`IsConvexLSmoothMin`, `(K_0)`, `(K_1^+)` with
`m = 0`, and strengthened `(K_2^+)` / `(K_2)`), for which:
1. `∑ i, s i ^ 2 * extrapWeight α i ^ 2 * E[‖e i‖^2]` (both unshifted and shifted) diverges;
2. the mean suboptimality `E[f(x_k) - min f]` diverges exponentially (`2 ^ (k - 2)` for `k ≥ 2`)
   and is therefore **not** `O(1 / (s_k * t_k^2))`.

This refutes the claim on `main.tex` lines 983–985 that Fubini–Tonelli plus `(K_2)` yields a
finite variance series, and shows that the mean convergence rate in Theorem 4.1(i) requires the
extra variance-summability assumption `∑ s_i^2 t_i^2 E[‖e_i‖^2] < ∞` explicitly included in
`snag_expectation_le_tsum`. -/
theorem exists_satisfiesK2Plus_not_summable_expectation_norm_sq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : ℝ → ℝ) (L : ℝ≥0) (s α : ℕ → ℝ) (x₀ : Ω → ℝ) (e : ℕ → Ω → ℝ)
      (hx : ∀ k, StronglyMeasurable (fun ω ↦ snagIter f s α (fun n ↦ e n ω) (x₀ ω) k)),
      let ℱ := snagCanonicalFiltration
        (fun k ω ↦ snagIter f s α (fun n ↦ e n ω) (x₀ ω) k) hx
      IsConvexLSmoothMin f L ∧
        (∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) ∧ AntitoneOn s (Set.Ici 1) ∧
        (∀ k ≥ 1, α k ∈ Set.Icc 0 1) ∧
        SatisfiesK0 α ∧ SatisfiesK1Plus 0 α ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        SatisfiesK2Plus ℱ μ s α e ∧ SatisfiesK2 ℱ μ s α e ∧
        ¬ Summable (fun i : ℕ ↦
          s i ^ 2 * extrapWeight α i ^ 2 * ∫ ω, ‖e i ω‖ ^ 2 ∂μ) ∧
        ¬ Summable (fun i : ℕ ↦
          s (i + 1) ^ 2 * extrapWeight α (i + 1) ^ 2 * ∫ ω, ‖e (i + 1) ω‖ ^ 2 ∂μ) ∧
        ¬ ((fun k ↦ ∫ ω, (f (snagIter f s α (fun n ↦ e n ω) (x₀ ω) k) - ⨅ z, f z) ∂μ)
          =O[atTop] (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) := by
  let Ω := ℕ × Bool
  let mΩ : MeasurableSpace Ω := inferInstance
  let p : PMF Ω := symProdBoolPMF erratum3Weight erratum3Weight_nonneg erratum3Weight_hasSum
  let μ : Measure Ω := p.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2
  let L : ℝ≥0 := 1
  let s : ℕ → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun _ ↦ 0
  let x₀ : Ω → ℝ := fun _ ↦ 0
  let e : ℕ → Ω → ℝ := fun k ω ↦
    if k = 0 then 0 else if ω.1 = k then (if ω.2 then (2 : ℝ) ^ k else -((2 : ℝ) ^ k)) else 0
  let x : ℕ → Ω → ℝ := fun k ω ↦ snagIter f s α (fun n ↦ e n ω) (x₀ ω) k
  have hx : ∀ k, StronglyMeasurable (x k) := fun _ ↦ StronglyMeasurable.of_discrete
  let ℱ := snagCanonicalFiltration x hx
  have hf : IsConvexLSmoothMin f L := isConvexLSmoothMin_half_sub_one_sq
  have hα_ico : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hk0 : SatisfiesK0 α := satisfiesK0_const hα_ico
  have hk1p : SatisfiesK1Plus 0 α := satisfiesK1Plus_const hα_ico
  have ht_one : ∀ k, extrapWeight α k = 1 := fun k ↦ by
    cases k with
    | zero => simp
    | succ m => simpa [α] using extrapWeight_const_of_one_le hα_ico (Nat.le_add_left 1 m)
  let obs : ℕ → Ω → ℕ := fun k ↦ obsCode (fun n ↦ 1 ≤ n ∧ n < k)
  have hx_eq : ∀ k ≥ 1, ∀ ω, x (k + 1) ω = 1 - e k ω := fun k hk ω ↦ by
    simpa [x, f, s, α, x₀] using erratum3_snagIter_eq (fun n ↦ e n ω) k hk
  have hℱ_eq : ∀ k, ℱ k = MeasurableSpace.comap (obs k) inferInstance := fun k ↦ by
    refine le_antisymm ?_ ?_
    · dsimp only [ℱ]
      rw [snagCanonicalFiltration_apply]
      refine iSup₂_le fun i hi ↦ ?_
      rw [← measurable_iff_comap_le]
      rcases le_or_gt i 1 with hi1 | hi2
      · have hconst : x i = fun _ ↦ 0 := by
          ext ω
          interval_cases i
          · simp [x, x₀]
          · simp [x, x₀]
        rw [hconst]
        exact measurable_const
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hj1 : 1 ≤ j := by omega
        have hjk : j < k := by omega
        let g : ℕ → ℝ := fun m ↦
          if m = obs k (j, true) then 1 - (2 : ℝ) ^ j
          else if m = obs k (j, false) then 1 + (2 : ℝ) ^ j else 1
        have hcomp : x (j + 1) = g ∘ obs k := by
          ext ⟨n, b⟩
          rw [Function.comp_apply, hx_eq j hj1]
          dsimp only [g, e]
          have hj0 : j ≠ 0 := by omega
          by_cases hnj : n = j
          · subst hnj
            have hobs_ne : obs k (n, false) ≠ obs k (n, true) := by
              simp [obs, obsCode, hj1, hjk]
            simp only [hj0, ↓reduceIte]
            cases b
            · simp only [hobs_ne, ↓reduceIte, Bool.false_eq_true]
              ring
            · simp only [↓reduceIte]
          · have h1 : obs k (n, b) ≠ obs k (j, true) := by
              dsimp only [obs, obsCode]; split_ifs <;> omega
            have h2 : obs k (n, b) ≠ obs k (j, false) := by
              dsimp only [obs, obsCode]; split_ifs <;> omega
            simp only [hj0, hnj, ↓reduceIte, sub_zero, h1, h2]
        rw [hcomp]
        exact measurable_from_top.comp (comap_measurable (obs k))
    · refine comap_obsCode_le_of_finset (Finset.range k) (fun n hn ↦ Finset.mem_range.mpr hn.2)
        fun n hn b ↦ ?_
      have hsm_x : StronglyMeasurable[ℱ k] (x (n + 1)) :=
        (stronglyAdapted_snagCanonicalFiltration x hx (n + 1)).mono (ℱ.mono (by omega))
      have hpre : {(n, b)} =
          x (n + 1) ⁻¹' {1 - (if b then (2 : ℝ) ^ n else -((2 : ℝ) ^ n))} := by
        ext ⟨n', b'⟩
        simp only [Set.mem_singleton_iff, Set.mem_preimage, hx_eq n hn.1, sub_right_inj]
        have hn0 : n ≠ 0 := by omega
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        dsimp only [e]
        simp only [hn0, ↓reduceIte]
        constructor
        · intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          simp
        · intro h
          by_cases hnn : n' = n
          · subst hnn
            cases b <;> cases b'
            · rfl
            · simp only [↓reduceIte, Bool.false_eq_true] at h
              linarith
            · simp only [↓reduceIte, Bool.false_eq_true] at h
              linarith
            · rfl
          · cases b
            · simp only [hnn, ↓reduceIte, Bool.false_eq_true] at h
              linarith
            · simp only [hnn, ↓reduceIte] at h
              linarith
      rw [hpre]
      exact (measurableSet_singleton _).preimage hsm_x.measurable
  have he_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k) := fun k ↦ by
    cases k with
    | zero =>
      have h0 : e 0 = fun _ ↦ 0 := funext fun ω ↦ by simp [e]
      rw [h0]
      exact stronglyMeasurable_const
    | succ m =>
      have hsm_x := stronglyAdapted_snagCanonicalFiltration x hx (m + 2)
      have heq : e (m + 1) = fun ω ↦ 1 - x (m + 2) ω := funext fun ω ↦ by
        rw [hx_eq (m + 1) (Nat.le_add_left 1 m)]; ring
      rw [heq]
      exact stronglyMeasurable_const.sub hsm_x
  have he_L2 : ∀ k, MemLp (e k) 2 μ := fun k ↦
    MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ((2 : ℝ) ^ k)
      (ae_of_all _ fun ⟨n, b⟩ ↦ by
        dsimp only [e]
        split_ifs
        · rw [norm_zero]
          positivity
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]
          positivity)
  have he_cond0 : ∀ k, μ[e k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) ((he_L2 k).integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    rw [hℱ_eq k] at hS
    obtain ⟨T, -, rfl⟩ := hS
    simp only [Pi.zero_apply, integral_zero]
    symm
    refine setIntegral_symProdBoolPMF_eq_zero erratum3Weight_nonneg erratum3Weight_hasSum
      (k := k) (fun ⟨n, b⟩ hnk ↦ by simp [e, hnk]) (by dsimp [e]; split_ifs <;> simp)
      ((ℱ.le k) _ (by rw [hℱ_eq k]; exact ⟨T, trivial, rfl⟩)) ?_
    simp only [Set.mem_preimage, obs, obsCode, Nat.lt_irrefl, and_false, ↓reduceIte]
  have hmd : IsMartingaleDiffNoise ℱ μ e := isMartingaleDiffNoise_iff.mpr ⟨he_sm, he_L2, he_cond0⟩
  have hvar_ae : ∀ k ≥ 1, condNoiseVar ℱ μ e k =ᵐ[μ] fun ω ↦
      if 1 ≤ ω.1 ∧ ω.1 < k then 0 else (1 / 2 : ℝ) * (4 : ℝ) ^ k := fun k hk ↦ by
    let g : Ω → ℝ := fun ω ↦ if 1 ≤ ω.1 ∧ ω.1 < k then 0 else (1 / 2 : ℝ) * (4 : ℝ) ^ k
    have hg_sm : StronglyMeasurable[ℱ k] g := by
      have hcomp : g = (fun m ↦ if m = 0 then (1 / 2 : ℝ) * (4 : ℝ) ^ k else 0) ∘ obs k := by
        ext ω
        rw [Function.comp_apply]
        by_cases hω : 1 ≤ ω.1 ∧ ω.1 < k
        · have hobs : obs k ω ≠ 0 := (obsCode_eq_zero_iff _ ω).not.mpr (not_not.mpr hω)
          simp [g, hω, hobs]
        · have hobs : obs k ω = 0 := (obsCode_eq_zero_iff _ ω).mpr hω
          simp [g, hω, hobs]
      rw [hℱ_eq k, hcomp]
      exact (measurable_from_top.comp (comap_measurable (obs k))).stronglyMeasurable
    have hg_int : Integrable g μ :=
      (MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
        ((1 / 2 : ℝ) * (4 : ℝ) ^ k) (ae_of_all _ fun ω ↦ by
          dsimp only [g]
          split_ifs
          · rw [norm_zero]
            positivity
          · rw [Real.norm_of_nonneg (by positivity)])).integrable
        one_le_two
    have hesq_int : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (he_L2 k).integrable_norm_pow (by norm_num)
    rw [condNoiseVar_def]
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hesq_int
      (fun S _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable
    have hS_meas : MeasurableSet S := (ℱ.le k) S hS
    rw [hℱ_eq k] at hS
    obtain ⟨T, -, rfl⟩ := hS
    by_cases h0 : (0 : ℕ) ∈ T
    · let B : Set Ω := {ω | ¬ (1 ≤ ω.1 ∧ ω.1 < k)}
      have hB_meas : MeasurableSet B := MeasurableSet.of_discrete
      have hB_sub : B ⊆ obs k ⁻¹' T := fun ω hω ↦ by
        have hobs0 : obs k ω = 0 := (obsCode_eq_zero_iff (fun n ↦ 1 ≤ n ∧ n < k) ω).mpr hω
        simpa [Set.mem_preimage, hobs0] using h0
      have hB_prob : μ B = ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) := by
        dsimp only [μ]
        rw [PMF.toMeasure_apply _ hB_meas]
        change (∑' x : Ω, B.indicator (fun x : Ω ↦ ENNReal.ofReal (erratum3Weight x.1)) x) = _
        rw [tsum_prod']
        have hrow : ∀ n : ℕ,
            (∑' b : Bool,
              B.indicator (fun x : Ω ↦ ENNReal.ofReal (erratum3Weight x.1)) (n, b)) =
              if k ≤ n then ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) else 0 := fun n ↦ by
          rw [tsum_bool]
          by_cases hkn : k ≤ n
          · have hn1 : 1 ≤ n := hk.trans hkn
            have hn0 : n ≠ 0 := by omega
            have hB_mem : ∀ b : Bool, (n, b) ∈ B := fun _ ↦ by
              change ¬ (1 ≤ n ∧ n < k)
              omega
            simp only [hkn, ↓reduceIte, Set.indicator_of_mem (hB_mem false),
              Set.indicator_of_mem (hB_mem true)]
            rw [← ENNReal.ofReal_add (erratum3Weight_nonneg n) (erratum3Weight_nonneg n)]
            congr 1
            simp only [erratum3Weight, hn0, ↓reduceIte]
            ring
          · simp only [hkn, ↓reduceIte]
            cases n with
            | zero => simp [erratum3Weight]
            | succ m =>
              have hnotB : ∀ b : Bool, (m + 1, b) ∉ B := fun _ ↦ by
                change ¬ ¬ (1 ≤ m + 1 ∧ m + 1 < k)
                exact not_not.mpr ⟨by omega, by omega⟩
              simp [Set.indicator_of_notMem (hnotB false), Set.indicator_of_notMem (hnotB true)]
        rw [show (fun n : ℕ ↦
            ∑' b : Bool, B.indicator (fun x : Ω ↦ ENNReal.ofReal (erratum3Weight x.1)) (n, b)) =
            fun n : ℕ ↦ if k ≤ n then ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) else 0 from funext hrow]
        have htsum := tsum_geometric_inv_two_ge k
        have heq_ite : (fun n : ℕ ↦ if k ≤ n then ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) else 0) =
            fun n : ℕ ↦ ENNReal.ofReal (if k ≤ n then (2 : ℝ)⁻¹ ^ n else 0) :=
          funext fun n ↦ by split_ifs <;> simp
        rw [heq_ite, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity),
          htsum]
        exact Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by
            split_ifs
            · rw [one_div]
            · positivity)
          summable_geometric_two
      have hlhs : ∫ ω in obs k ⁻¹' T, g ω ∂μ = (2 : ℝ) ^ k := by
        have hind :
            (obs k ⁻¹' T).indicator g = B.indicator (fun _ ↦ (1 / 2 : ℝ) * (4 : ℝ) ^ k) := by
          ext ω
          by_cases hBω : ω ∈ B
          · have hTω := hB_sub hBω
            simp only [Set.indicator_of_mem hTω, Set.indicator_of_mem hBω, g]
            have hnot : ¬ (1 ≤ ω.1 ∧ ω.1 < k) := hBω
            simp [hnot]
          · simp only [Set.indicator_of_notMem hBω, g]
            have hyes : 1 ≤ ω.1 ∧ ω.1 < k := by dsimp [B] at hBω; tauto
            by_cases hTω : ω ∈ obs k ⁻¹' T <;> simp [hTω, hyes]
        rw [← integral_indicator hS_meas, hind, integral_indicator hB_meas, setIntegral_const,
          smul_eq_mul, measureReal_def, hB_prob, ENNReal.toReal_ofReal (by positivity)]
        have : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k * ((1 / 2 : ℝ) * (4 : ℝ) ^ k) = (2 : ℝ) ^ k := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) * (2 : ℝ)⁻¹ ^ k) (1 / 2 : ℝ), ← mul_assoc,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, ← mul_pow,
            show (2 : ℝ)⁻¹ * 4 = 2 by norm_num]
        exact this
      have hrhs : ∫ ω in obs k ⁻¹' T, ‖e k ω‖ ^ 2 ∂μ = (2 : ℝ) ^ k := by
        rw [← integral_indicator hS_meas]
        have hsupp : ∀ ω, ω.1 ≠ k → (obs k ⁻¹' T).indicator (fun ω ↦ ‖e k ω‖ ^ 2) ω = 0 :=
          fun ⟨n, b⟩ hnk ↦ by
            by_cases hmem : (n, b) ∈ obs k ⁻¹' T <;> simp [hmem, e, hnk]
        rw [integral_symProdBoolPMF_of_support_fst_eq erratum3Weight_nonneg erratum3Weight_hasSum
          hsupp]
        have hmemk : ∀ b : Bool, (k, b) ∈ obs k ⁻¹' T := fun b ↦ by
          have hobs0 : obs k (k, b) = 0 :=
            (obsCode_eq_zero_iff (fun n ↦ 1 ≤ n ∧ n < k) (k, b)).mpr (by omega)
          simpa [Set.mem_preimage, hobs0] using h0
        have hk0 : k ≠ 0 := by omega
        simp only [Set.indicator_of_mem (hmemk false), Set.indicator_of_mem (hmemk true),
          erratum3Weight, hk0, ↓reduceIte, e, Real.norm_eq_abs, sq_abs, Bool.false_eq_true, neg_sq]
        have h4 : (((2 : ℝ) ^ k) ^ 2) = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rw [h4, ← two_mul,
          show (2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k) =
            (2 * (1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ k * (4 : ℝ) ^ k) by ring,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, ← mul_pow,
          show (1 / 2 : ℝ) * 4 = 2 by norm_num]
      exact hlhs.trans hrhs.symm
    · have hlhs : ∫ ω in obs k ⁻¹' T, g ω ∂μ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
        have hobs : obs k ω ≠ 0 := fun hz ↦ h0 (hz ▸ hω)
        have hyes : 1 ≤ ω.1 ∧ ω.1 < k :=
          not_not.mp ((obsCode_eq_zero_iff _ ω).not.mp hobs)
        simp [g, hyes]
      have hrhs : ∫ ω in obs k ⁻¹' T, ‖e k ω‖ ^ 2 ∂μ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
        have hobs : obs k ω ≠ 0 := fun hz ↦ h0 (hz ▸ hω)
        have hyes : 1 ≤ ω.1 ∧ ω.1 < k :=
          not_not.mp ((obsCode_eq_zero_iff _ ω).not.mp hobs)
        simp [e, show ω.1 ≠ k by omega]
      exact hlhs.trans hrhs.symm
  have hzero_null : μ {ω : Ω | ω.1 = 0} = 0 := by
    dsimp only [μ, p]
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    simp only [tsum_eq_zero_iff, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq]
    intro ⟨n, b⟩ hn
    simp only at hn
    change ENNReal.ofReal (erratum3Weight n) = 0
    simp [erratum3Weight, hn]
  have hae_pos : ∀ᵐ ω ∂μ, 1 ≤ ω.1 := by
    rw [ae_iff]
    convert hzero_null using 2
    ext ⟨n, b⟩
    simp [Nat.one_le_iff_ne_zero]
  have hk2p : SatisfiesK2Plus ℱ μ s α e := by
    refine satisfiesK2Plus_iff.mpr ⟨hmd, isAdaptedLpSummable_one_iff.mpr
      ⟨isAdaptedNonnegSeq_iff.mpr
        ⟨fun k ↦ stronglyMeasurable_const.mul (stronglyAdapted_condNoiseStd ℱ μ e k),
          fun k ↦ ae_of_all _ fun ω ↦ by simp [s, ht_one]⟩, ?_⟩⟩
    filter_upwards [hae_pos, ae_all_iff.mpr fun k ↦ hvar_ae (k + 1) (Nat.le_add_left 1 k)]
      with ω hω1 hvarω
    refine summable_of_ne_finset_zero (s := Finset.range (ω.1 + 1)) fun k hk ↦ ?_
    have hlt : ω.1 < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rcases k with _ | m
    · omega
    · have hv := hvarω m
      have hyes : 1 ≤ ω.1 ∧ ω.1 < m + 1 := ⟨hω1, hlt⟩
      simp only [condNoiseStd_apply, hv, hyes, and_self, ↓reduceIte, Real.sqrt_zero, mul_zero]
  have hnorm_sq_int : ∀ k ≥ 1, ∫ ω, ‖e k ω‖ ^ 2 ∂μ = (2 : ℝ) ^ k := fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    have hsupp : ∀ ω, ω.1 ≠ k → (fun ω ↦ ‖e k ω‖ ^ 2) ω = 0 := fun ⟨n, b⟩ hnk ↦ by
      simp [e, hnk]
    rw [integral_symProdBoolPMF_of_support_fst_eq erratum3Weight_nonneg erratum3Weight_hasSum hsupp]
    simp only [erratum3Weight, hk0, ↓reduceIte, e, Real.norm_eq_abs, sq_abs, Bool.false_eq_true,
      neg_sq]
    have h4 : (((2 : ℝ) ^ k) ^ 2) = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h4, ← two_mul,
      show (2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k) =
        (2 * (1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ k * (4 : ℝ) ^ k) by ring,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, ← mul_pow,
      show (1 / 2 : ℝ) * 4 = 2 by norm_num]
  have hx0_eq : x 0 = x₀ := funext fun ω ↦ snagIter_zero f s α (fun n ↦ e n ω) (x₀ ω)
  have hx0_sm : StronglyMeasurable[ℱ 0] x₀ := by
    rw [← hx0_eq]
    exact stronglyMeasurable_zero_snagCanonicalFiltration x hx
  refine ⟨Ω, mΩ, μ, inferInstance, f, L, s, α, x₀, e, hx, hf,
    fun _ _ ↦ ⟨zero_lt_one, by simp [s, L]⟩, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    hk0, hk1p, hx0_sm, memLp_const (0 : ℝ), hk2p, hk2p.satisfiesK2, ?_, ?_, ?_⟩
  · intro hsum
    have ht0 := hsum.tendsto_atTop_zero
    have hge : ∀ᶠ k : ℕ in atTop,
        (2 : ℝ) ≤ s k ^ 2 * extrapWeight α k ^ 2 * ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [ht_one k, hnorm_sq_int k hk]
      simp only [s, one_pow, one_mul]
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    linarith [ge_of_tendsto ht0 hge]
  · intro hsum
    have ht0 := hsum.tendsto_atTop_zero
    have hge : ∀ k : ℕ, (2 : ℝ) ≤
        s (k + 1) ^ 2 * extrapWeight α (k + 1) ^ 2 * ∫ ω, ‖e (k + 1) ω‖ ^ 2 ∂μ := fun k ↦ by
      rw [ht_one (k + 1), hnorm_sq_int (k + 1) (Nat.le_add_left 1 k)]
      simp only [s, one_pow, one_mul]
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 k)
    linarith [ge_of_tendsto ht0 (Eventually.of_forall hge)]
  · intro hbig
    obtain ⟨C, hC⟩ := hbig.bound
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    have hinf : (⨅ z, f z) = 0 := by
      rw [hf.iInf_eq_of_mem_argmin ((isMinOn_half_sub_one_sq_iff 1).mpr rfl)]
      simp [f]
    have hexp_ge : ∀ k ≥ 1, (2 : ℝ) ^ (k - 1) ≤
        ∫ ω, (f (x (k + 1) ω) - ⨅ z, f z) ∂μ := fun k hk ↦ by
      rw [hinf]
      have heq : (fun ω ↦ f (x (k + 1) ω) - 0) = fun ω ↦ (1 / 2 : ℝ) * ‖e k ω‖ ^ 2 := by
        ext ω
        rw [hx_eq k hk ω]
        simp [f, Real.norm_eq_abs, sq_abs]
      rw [heq, integral_const_mul, hnorm_sq_int k hk]
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        ring
      linarith
    have hbound : ∀ k ≥ max N 1, (2 : ℝ) ^ (k - 1) ≤ C := fun k hk ↦ by
      have h1 := hexp_ge k (le_of_max_le_right hk)
      have h2 := hN (k + 1) (by omega)
      rw [ht_one (k + 1)] at h2
      simp only [s, one_pow, div_one, norm_one, mul_one, Real.norm_eq_abs] at h2
      exact h1.trans (le_trans (le_abs_self _) h2)
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend (C + 1)).exists_forall_of_atTop
    have hle := hbound (max N 1 + m + 1) (by omega)
    have hlt := hm (max N 1 + m) (by omega)
    simp only [Nat.add_sub_cancel] at hle
    linarith

end ErratumThree

/-! ### 3. Joint canonical-filtration non-vacuity witness across Section 5 regimes -/

section JointWitness

private lemma jointWitnessWeight_hasSum :
    HasSum (fun n ↦ 2 * ((1 / 2 : ℝ) ^ (n + 2))) 1 := by
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) 1 := by
    have h0 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
      simpa only [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using
        hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using h0.mul_left (1 / 2 : ℝ)
  refine hgeom.congr_fun fun n ↦ ?_
  ring

private def jointWitnessStep (k : ℕ) : ℝ :=
  1 / 2 + 1 / (2 * ((k : ℝ) + 1))

private lemma jointWitnessStep_mem (k : ℕ) :
    jointWitnessStep k ∈ Set.Ioc 0 (1 / ((1 : ℝ≥0) : ℝ)) := by
  dsimp only [jointWitnessStep]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨by positivity, ?_⟩
  have hdiv : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [NNReal.coe_one, div_one]
  linarith

private lemma jointWitnessStep_anti : Antitone jointWitnessStep := fun m n hmn ↦ by
  dsimp only [jointWitnessStep]
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  gcongr

private lemma jointWitnessStep_iInf_pos : 0 < ⨅ k, jointWitnessStep k :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_ciInf fun k ↦ by
      dsimp only [jointWitnessStep]
      exact le_add_of_nonneg_right (by positivity))

private def obs0Proj (j : ℕ) (m : ℕ) : ℕ :=
  if m = 0 then 0 else if (m - 1) / 2 < j then m else 0

private lemma obs0Proj_obsCode {j k : ℕ} (hjk : j ≤ k) (ω : ℕ × Bool) :
    obs0Proj j (obsCode (fun n ↦ n < k) ω) = obsCode (fun n ↦ n < j) ω := by
  rcases ω with ⟨n, b⟩
  dsimp only [obs0Proj, obsCode]
  cases b <;> by_cases hnj : n < j
  · have hnk : n < k := hnj.trans_le hjk
    simp only [hnj, hnk, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · by_cases hnk : n < k
    · simp only [hnj, hnk, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
    · simp [hnj, hnk]
  · have hnk : n < k := hnj.trans_le hjk
    simp only [hnj, hnk, ↓reduceIte]
    split_ifs <;> omega
  · by_cases hnk : n < k
    · simp only [hnj, hnk, ↓reduceIte]
      split_ifs <;> omega
    · simp [hnj, hnk]

private def jwFun : ℝ → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2

private def jwPMF : PMF (ℕ × Bool) :=
  symProdBoolPMF (fun n ↦ (1 / 2 : ℝ) ^ (n + 2)) (fun _ ↦ by positivity)
    jointWitnessWeight_hasSum

private def jwMeasure : Measure (ℕ × Bool) :=
  jwPMF.toMeasure

private def jwY0 : ℕ × Bool → ℝ :=
  fun _ ↦ 0

private def jwNoise (k : ℕ) : ℕ × Bool → ℝ
  | (n, b) => if n = k then (if b then (1 / 2 : ℝ) ^ k else -((1 / 2 : ℝ) ^ k)) else 0

private def jwW (α : ℕ → ℝ) (k : ℕ) (ω : ℕ × Bool) : ℝ :=
  sragIterW jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) k

private lemma jwY0_sm : StronglyMeasurable jwY0 :=
  stronglyMeasurable_const

private lemma jwW_sm (α : ℕ → ℝ) (k : ℕ) : StronglyMeasurable (jwW α k) :=
  StronglyMeasurable.of_discrete

private def jwFiltration (α : ℕ → ℝ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ × Bool)) :=
  sragCanonicalFiltration jwY0 (jwW α) jwY0_sm (jwW_sm α)

private lemma sragState_factors_obs0 (α : ℕ → ℝ) :
    ∀ k : ℕ, ∃ g : ℕ → ℝ × ℝ, ∀ ω,
      sragState jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) k =
        g (obsCode (fun n ↦ n < k) ω) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ ↦ (0, 0), fun ω ↦ by simp [jwY0]⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    let ge : ℕ → ℝ := fun q ↦
      if q = obsCode (fun n ↦ n < m + 1) (m, true) then (1 / 2 : ℝ) ^ m
      else if q = obsCode (fun n ↦ n < m + 1) (m, false) then -((1 / 2 : ℝ) ^ m) else 0
    have hge : ∀ ω, jwNoise m ω = ge (obsCode (fun n ↦ n < m + 1) ω) := fun ⟨n, b⟩ ↦ by
      by_cases hnm : n = m
      · subst hnm
        dsimp only [ge, jwNoise, obsCode]
        cases b <;> simp
      · have h1 : obsCode (fun n ↦ n < m + 1) (n, b) ≠ obsCode (fun n ↦ n < m + 1) (m, true) := by
          dsimp only [obsCode]; split_ifs <;> omega
        have h2 : obsCode (fun n ↦ n < m + 1) (n, b) ≠
            obsCode (fun n ↦ n < m + 1) (m, false) := by
          dsimp only [obsCode]; split_ifs <;> omega
        dsimp only [ge, jwNoise]
        simp only [hnm, ↓reduceIte, h1, h2]
    refine ⟨fun q ↦
      let y := (g (obs0Proj m q)).1
      let wPrev := (g (obs0Proj m q)).2
      let w := y - jointWitnessStep m * ((y - 1) + ge q)
      (w + α (m + 1) * (w - wPrev), w), fun ω ↦ ?_⟩
    have hs_pair : sragState jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) (m + 1) =
        (sragIterY jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) (m + 1),
          sragIterW jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) m) :=
      Prod.ext (sragIterY_def _ _ _ _ _ _).symm (sragState_succ_snd _ _ _ _ _ _)
    have hw_eq : sragIterW jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) m =
        (sragState jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) m).1 -
          jointWitnessStep m •
            (((sragState jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) m).1 - 1) +
              jwNoise m ω) := by
      rw [sragIterW_def, sragIterY_def,
        show jwFun = fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2 from rfl, gradient_half_sub_one_sq]
    have hy_eq : sragIterY jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) (m + 1) =
        sragIterW jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) m +
          α (m + 1) • (sragIterW jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) m -
            (sragState jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) m).2) := by
      cases m with
      | zero => simpa using sragIterY_one jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω)
      | succ n =>
        rw [sragState_succ_snd]
        exact sragIterY_succ_succ jwFun jointWitnessStep α (fun n ↦ jwNoise n ω) (jwY0 ω) n
    rw [hs_pair, hy_eq, hw_eq, hg ω]
    dsimp only
    rw [obs0Proj_obsCode (Nat.le_add_right m 1) ω, hge ω]
    simp [smul_eq_mul]

private lemma jointWitness_filtration_eq (α : ℕ → ℝ) (k : ℕ) :
    jwFiltration α k = MeasurableSpace.comap (obsCode (fun n ↦ n < k)) inferInstance := by
  have hf : IsConvexLSmoothMin jwFun (1 : ℝ≥0) := isConvexLSmoothMin_half_sub_one_sq
  refine le_antisymm ?_ ?_
  · dsimp only [jwFiltration]
    rw [sragCanonicalFiltration_apply]
    refine iSup₂_le fun i hi ↦ ?_
    rw [← measurable_iff_comap_le]
    cases i with
    | zero =>
      simp only [↓reduceIte]
      exact measurable_const
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      obtain ⟨g, hg⟩ := sragState_factors_obs0 α (m + 1)
      have hcomp :
          jwW α m = (fun q ↦ (g (obs0Proj (m + 1) q)).2) ∘ obsCode (fun n ↦ n < k) := by
        ext ω
        rw [Function.comp_apply, obs0Proj_obsCode hi ω, ← hg ω]
        exact (sragState_succ_snd jwFun jointWitnessStep α (fun n ↦ jwNoise n ω)
          (jwY0 ω) m).symm
      rw [hcomp]
      exact measurable_from_top.comp (comap_measurable (obsCode (fun n ↦ n < k)))
  · refine comap_obsCode_le_of_finset (Finset.range k) (fun n hn ↦ Finset.mem_range.mpr hn)
      fun n hn b ↦ ?_
    have he_sm : StronglyMeasurable[jwFiltration α k] (jwNoise n) :=
      (stronglyMeasurable_noise_sragCanonicalFiltration hf.continuous_gradient
        (fun j ↦ (jointWitnessStep_mem j).1.ne') jwY0_sm (jwW_sm α) n).mono
          ((jwFiltration α).mono (by omega))
    have hpre : {(n, b)} =
        jwNoise n ⁻¹' {if b then (1 / 2 : ℝ) ^ n else -((1 / 2 : ℝ) ^ n)} := by
      ext ⟨n', b'⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      dsimp only [jwNoise]
      constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp
      · intro h
        by_cases hnn : n' = n
        · subst hnn
          cases b <;> cases b'
          · rfl
          · simp only [↓reduceIte, Bool.false_eq_true] at h
            linarith
          · simp only [↓reduceIte, Bool.false_eq_true] at h
            linarith
          · rfl
        · cases b
          · simp only [hnn, ↓reduceIte, Bool.false_eq_true] at h
            linarith
          · simp only [hnn, ↓reduceIte] at h
            linarith
    rw [hpre]
    exact (measurableSet_singleton _).preimage he_sm.measurable

private lemma jointWitness_setup (α : ℕ → ℝ) :
    StronglyMeasurable[jwFiltration α 0] jwY0 ∧
      IsMartingaleDiffNoise (jwFiltration α) jwMeasure jwNoise ∧
      ∀ k, condNoiseStd (jwFiltration α) jwMeasure jwNoise k ≤ᵐ[jwMeasure]
        fun _ ↦ (1 / 2 : ℝ) ^ k := by
  have : IsProbabilityMeasure jwMeasure := PMF.toMeasure.isProbabilityMeasure jwPMF
  have hf : IsConvexLSmoothMin jwFun (1 : ℝ≥0) := isConvexLSmoothMin_half_sub_one_sq
  have he_sm : ∀ k, StronglyMeasurable[jwFiltration α (k + 1)] (jwNoise k) := fun k ↦
    stronglyMeasurable_noise_sragCanonicalFiltration hf.continuous_gradient
      (fun j ↦ (jointWitnessStep_mem j).1.ne') jwY0_sm (jwW_sm α) k
  have he_bd : ∀ k ω, ‖jwNoise k ω‖ ≤ (1 / 2 : ℝ) ^ k := fun k ⟨n, b⟩ ↦ by
    dsimp only [jwNoise]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]
      positivity
  have he_L2 : ∀ k, MemLp (jwNoise k) 2 jwMeasure := fun k ↦
    MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ((1 / 2 : ℝ) ^ k)
      (ae_of_all _ (he_bd k))
  have he_cond0 : ∀ k, jwMeasure[jwNoise k | jwFiltration α k] =ᵐ[jwMeasure] 0 := fun k ↦ by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq ((jwFiltration α).le k)
      ((he_L2 k).integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    have hℱ := jointWitness_filtration_eq α k
    rw [hℱ] at hS
    obtain ⟨T, -, rfl⟩ := hS
    simp only [Pi.zero_apply, integral_zero]
    symm
    refine setIntegral_symProdBoolPMF_eq_zero (fun _ ↦ by positivity) jointWitnessWeight_hasSum
      (k := k) (fun ⟨n, b⟩ hnk ↦ by simp [jwNoise, hnk]) (by simp [jwNoise])
      (((jwFiltration α).le k) _ (by rw [hℱ]; exact ⟨T, trivial, rfl⟩)) ?_
    simp only [Set.mem_preimage, obsCode, Nat.lt_irrefl, ↓reduceIte]
  refine ⟨stronglyMeasurable_zero_sragCanonicalFiltration jwY0 (jwW α) jwY0_sm (jwW_sm α),
    isMartingaleDiffNoise_iff.mpr ⟨he_sm, he_L2, he_cond0⟩,
    fun k ↦ condNoiseStd_le_const_ae (jwFiltration α) (fun _ ↦ StronglyMeasurable.of_discrete)
      (fun _ ↦ by positivity) he_bd k⟩

private lemma jointWitness_isAdaptedLpSummable (α u : ℕ → ℝ) (hu_nn : ∀ k, 0 ≤ u k)
    (hu_sum : Summable fun k ↦ u k * (1 / 2 : ℝ) ^ k) :
    IsAdaptedLpSummable (jwFiltration α) jwMeasure 1
      (fun k ω ↦
        u k * jointWitnessStep k * condNoiseStd (jwFiltration α) jwMeasure jwNoise k ω) := by
  have : IsProbabilityMeasure jwMeasure := PMF.toMeasure.isProbabilityMeasure jwPMF
  have hsetup := jointWitness_setup α
  refine isAdaptedLpSummable_one_iff.mpr ⟨isAdaptedNonnegSeq_iff.mpr
    ⟨fun k ↦ stronglyMeasurable_const.mul
        (stronglyAdapted_condNoiseStd (jwFiltration α) jwMeasure jwNoise k),
      fun k ↦ ae_of_all _ fun ω ↦ mul_nonneg
        (mul_nonneg (hu_nn k) (jointWitnessStep_mem k).1.le)
        (condNoiseStd_nonneg (jwFiltration α) jwMeasure jwNoise k ω)⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr hsetup.2.2] with ω hω
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (hu_nn k) (jointWitnessStep_mem k).1.le)
      (condNoiseStd_nonneg (jwFiltration α) jwMeasure jwNoise k ω))
    (fun k ↦ ?_) hu_sum
  have hs1 : jointWitnessStep k ≤ 1 := (jointWitnessStep_mem k).2.trans_eq (by norm_num)
  calc u k * jointWitnessStep k * condNoiseStd (jwFiltration α) jwMeasure jwNoise k ω
      ≤ u k * 1 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 (hu_nn k)) (hω k)
          (condNoiseStd_nonneg (jwFiltration α) jwMeasure jwNoise k ω)
          (mul_nonneg (hu_nn k) zero_le_one)
    _ = u k * (1 / 2 : ℝ) ^ k := by ring

/-- **Joint intended-domain non-vacuity witness** on `H = ℝ` using the canonical `(SRAG)`
filtration `sragCanonicalFiltration` (`Ω = ℕ × Bool`), strictly decreasing step size
`s_k = 1 / 2 + 1 / (2 * (k + 1))` (`0 < ⨅ k, s_k`), and non-degenerate martingale-difference
noise `e_k` (`e_k(k, true) = (1 / 2) ^ k ≠ 0`). It jointly satisfies **all** hypotheses and
conclusions of `srag_cor_one_sub_div` (all `α > 3`), `srag_cor_div_add` (all `α > 3`),
`srag_cor_one_sub_div_rpow` (all `α > 0`, `r ∈ (0, 1)`), and `srag_cor_const` (all
`α ∈ [0, 1)`). -/
theorem srag_joint_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : ℝ → ℝ) (L : ℝ≥0) (s : ℕ → ℝ) (y₀ : Ω → ℝ) (e : ℕ → Ω → ℝ)
      (hy₀ : StronglyMeasurable y₀),
      IsConvexLSmoothMin f L ∧ (∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) ∧ Antitone s ∧
        0 < ⨅ k, s k ∧ s 1 < s 0 ∧ (∀ k, ∃ ω, e k ω ≠ 0) ∧
        (∀ α : ℝ, 3 < α →
          let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ)
          let w := fun k ω ↦ sragIterW f s α_seq (fun n ↦ e n ω) (y₀ ω) k
          ∃ hw : ∀ k, StronglyMeasurable (w k),
            let ℱ := sragCanonicalFiltration y₀ w hy₀ hw
            StronglyMeasurable[ℱ 0] y₀ ∧ MemLp y₀ 2 μ ∧ IsMartingaleDiffNoise ℱ μ e ∧
              IsAdaptedLpSummable ℱ μ 1
                (fun (k : ℕ) ω ↦ (k : ℝ) * s k * condNoiseStd ℱ μ e k ω) ∧
              (∃ y_inf : Ω → ℝ, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
                ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ ℝ (sragIterY f s α_seq
                  (fun n ↦ e n ω) (y₀ ω) k)) atTop (𝓝 (toWeakSpace ℝ ℝ (y_inf ω))))) ∧
        (∀ α : ℝ, 3 < α →
          let α_seq : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + α)
          let w := fun k ω ↦ sragIterW f s α_seq (fun n ↦ e n ω) (y₀ ω) k
          ∃ hw : ∀ k, StronglyMeasurable (w k),
            let ℱ := sragCanonicalFiltration y₀ w hy₀ hw
            StronglyMeasurable[ℱ 0] y₀ ∧ MemLp y₀ 2 μ ∧ IsMartingaleDiffNoise ℱ μ e ∧
              IsAdaptedLpSummable ℱ μ 1
                (fun (k : ℕ) ω ↦ (k : ℝ) * s k * condNoiseStd ℱ μ e k ω) ∧
              (∃ y_inf : Ω → ℝ, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
                ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ ℝ (sragIterY f s α_seq
                  (fun n ↦ e n ω) (y₀ ω) k)) atTop (𝓝 (toWeakSpace ℝ ℝ (y_inf ω))))) ∧
        (∀ α r : ℝ, 0 < α → r ∈ Set.Ioo 0 1 →
          let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ) ^ r
          let w := fun k ω ↦ sragIterW f s α_seq (fun n ↦ e n ω) (y₀ ω) k
          ∃ hw : ∀ k, StronglyMeasurable (w k),
            let ℱ := sragCanonicalFiltration y₀ w hy₀ hw
            StronglyMeasurable[ℱ 0] y₀ ∧ MemLp y₀ 2 μ ∧ IsMartingaleDiffNoise ℱ μ e ∧
              IsAdaptedLpSummable ℱ μ 1
                (fun (k : ℕ) ω ↦ (k : ℝ) ^ r * s k * condNoiseStd ℱ μ e k ω) ∧
              (∃ y_inf : Ω → ℝ, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
                ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ ℝ (sragIterY f s α_seq
                  (fun n ↦ e n ω) (y₀ ω) k)) atTop (𝓝 (toWeakSpace ℝ ℝ (y_inf ω))))) ∧
        (∀ α : ℝ, α ∈ Set.Ico 0 1 →
          let w := fun k ω ↦ sragIterW f s (fun _ ↦ α) (fun n ↦ e n ω) (y₀ ω) k
          ∃ hw : ∀ k, StronglyMeasurable (w k),
            let ℱ := sragCanonicalFiltration y₀ w hy₀ hw
            StronglyMeasurable[ℱ 0] y₀ ∧ MemLp y₀ 2 μ ∧ IsMartingaleDiffNoise ℱ μ e ∧
              IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ s k * condNoiseStd ℱ μ e k ω) ∧
              (∃ y_inf : Ω → ℝ, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
                ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ ℝ (sragIterY f s (fun _ ↦ α)
                  (fun n ↦ e n ω) (y₀ ω) k)) atTop (𝓝 (toWeakSpace ℝ ℝ (y_inf ω))))) := by
  have : IsProbabilityMeasure jwMeasure := PMF.toMeasure.isProbabilityMeasure jwPMF
  have hf : IsConvexLSmoothMin jwFun (1 : ℝ≥0) := isConvexLSmoothMin_half_sub_one_sq
  have hsum_nat : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2) (by norm_num)
  have hs_dec : jointWitnessStep 1 < jointWitnessStep 0 := by
    dsimp only [jointWitnessStep]; norm_num
  refine ⟨ℕ × Bool, inferInstance, jwMeasure, inferInstance, jwFun, 1, jointWitnessStep, jwY0,
    jwNoise, jwY0_sm, hf, jointWitnessStep_mem, jointWitnessStep_anti, jointWitnessStep_iInf_pos,
    hs_dec, fun k ↦ ⟨(k, true), by simp [jwNoise]⟩, ?_, ?_, ?_, ?_⟩
  · intro α hα
    let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ)
    obtain ⟨hy₀_sm, hmd, -⟩ := jointWitness_setup α_seq
    have hlp := jointWitness_isAdaptedLpSummable α_seq (fun k ↦ (k : ℝ))
      (fun k ↦ Nat.cast_nonneg k) hsum_nat
    have hy₀_L2 : MemLp jwY0 2 jwMeasure := memLp_const (0 : ℝ)
    have hcor := (srag_cor_one_sub_div hf jointWitnessStep_mem jointWitnessStep_anti hα
      hy₀_sm hy₀_L2 hmd hlp).2.2.2.2 jointWitnessStep_iInf_pos
    exact ⟨jwW_sm α_seq, hy₀_sm, hy₀_L2, hmd, hlp, hcor.2.2⟩
  · intro α hα
    let α_seq : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + α)
    obtain ⟨hy₀_sm, hmd, -⟩ := jointWitness_setup α_seq
    have hlp := jointWitness_isAdaptedLpSummable α_seq (fun k ↦ (k : ℝ))
      (fun k ↦ Nat.cast_nonneg k) hsum_nat
    have hy₀_L2 : MemLp jwY0 2 jwMeasure := memLp_const (0 : ℝ)
    have hcor := (srag_cor_div_add hf jointWitnessStep_mem jointWitnessStep_anti hα
      hy₀_sm hy₀_L2 hmd hlp).2.2.2.2 jointWitnessStep_iInf_pos
    exact ⟨jwW_sm α_seq, hy₀_sm, hy₀_L2, hmd, hlp, hcor.2.2⟩
  · intro α r hα hr
    let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ) ^ r
    obtain ⟨hy₀_sm, hmd, -⟩ := jointWitness_setup α_seq
    have hsum_r : Summable fun k : ℕ ↦ (k : ℝ) ^ r * (1 / 2 : ℝ) ^ k :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        rcases k with _ | m
        · simp [Real.zero_rpow hr.1.ne']
        · have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
          have hr_le : ((m + 1 : ℕ) : ℝ) ^ r ≤ ((m + 1 : ℕ) : ℝ) := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 hr.2.le
          exact mul_le_mul_of_nonneg_right hr_le (by positivity)) hsum_nat
    have hlp := jointWitness_isAdaptedLpSummable α_seq (fun k ↦ (k : ℝ) ^ r)
      (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) r) hsum_r
    have hy₀_L2 : MemLp jwY0 2 jwMeasure := memLp_const (0 : ℝ)
    have hcor := (srag_cor_one_sub_div_rpow hf jointWitnessStep_mem jointWitnessStep_anti hα hr
      hy₀_sm hy₀_L2 hmd hlp).2.2.2.2 jointWitnessStep_iInf_pos
    exact ⟨jwW_sm α_seq, hy₀_sm, hy₀_L2, hmd, hlp, hcor.2.2⟩
  · intro α hα
    obtain ⟨hy₀_sm, hmd, -⟩ := jointWitness_setup (fun _ ↦ α)
    have hsum_1 : Summable fun k : ℕ ↦ (1 : ℝ) * (1 / 2 : ℝ) ^ k := by
      simpa only [one_mul] using summable_geometric_two
    have hlp' := jointWitness_isAdaptedLpSummable (fun _ ↦ α) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) hsum_1
    have hlp : IsAdaptedLpSummable (jwFiltration fun _ ↦ α) jwMeasure 1
        (fun k ω ↦ jointWitnessStep k *
          condNoiseStd (jwFiltration fun _ ↦ α) jwMeasure jwNoise k ω) := by
      simpa only [one_mul] using hlp'
    have hy₀_L2 : MemLp jwY0 2 jwMeasure := memLp_const (0 : ℝ)
    have hcor := (srag_cor_const hf jointWitnessStep_mem jointWitnessStep_anti hα
      hy₀_sm hy₀_L2 hmd hlp).2.2 jointWitnessStep_iInf_pos
    exact ⟨jwW_sm (fun _ ↦ α), hy₀_sm, hy₀_L2, hmd, hlp, hcor.2⟩

end JointWitness

end Papers.arxiv_2403_04860
