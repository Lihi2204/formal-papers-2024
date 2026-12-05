module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2410_22908.VarianceAndKL

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ville's Inequality, Cramér Transform, and Categorical KL Deviation

This module proves unconditionally under standard Lean axioms Ville's supermartingale inequality,
sharp Cramér-transform inequalities, and **Lemma E.6** (`lem:kl_deviation_inequality`,
Jonsson et al. 2020) from `arXiv:2410.22908`, Appendix E.2.

## Main definitions

* `cramerTransform`: the Poisson Cramér transform `h(x) = (x + 1) log(x + 1) - x`.
* `empiricalCount`, `empiricalPMF`: empirical counts and empirical `PMF` on `Fin m`.

## Main results

* `ville_inequality_le`, `ville_inequality`: Ville's maximal inequality for nonnegative
  `ℝ≥0∞`-valued supermartingales.
* `cramerTransform_add_sq_div_six_ge`, `exp_sub_one_sub_le_sq_mul`: sharp Bennett-Cramér and
  exponential moment inequalities reused in Bernstein and Empirical Bernstein bounds.
* `kl_deviation_inequality`, `kl_deviation_inequality_fin`: **Lemma E.6**
  (`lem:kl_deviation_inequality`, Jonsson et al. 2020), proved via the Laplace sequential
  predictor supermartingale and Ville's inequality.
-/

public section

namespace Papers.arxiv_2410_22908

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Ville's inequality for `ℝ≥0∞`-valued supermartingales -/

section Ville

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Finite-horizon Ville's inequality for nonnegative `ℝ≥0∞`-valued supermartingales. -/
theorem ville_inequality_le {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ≥0∞}
    (hmeas : ∀ n, Measurable[ℱ n] (M n))
    (hsuper : ∀ n, ∀ s : Set Ω, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, M (n + 1) ω ∂μ ≤ ∫⁻ ω in s, M n ω ∂μ)
    (c : ℝ≥0∞) (N : ℕ) :
    c * μ (⋃ k ≤ N, {ω | c ≤ M k ω}) ≤ ∫⁻ ω, M 0 ω ∂μ := by
  let A : ℕ → Set Ω := fun k ↦ {ω | c ≤ M k ω}
  have hA : ∀ k, MeasurableSet[ℱ k] (A k) := fun k ↦ (hmeas k) measurableSet_Ici
  let U : ℕ → Set Ω := fun n ↦ ⋃ k ≤ n, A k
  have hU : ∀ n, MeasurableSet[ℱ n] (U n) := fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hk ↦ ℱ.mono hk _ (hA k)
  let R : ℕ → Set Ω := fun n ↦ (U n)ᶜ
  have hR : ∀ n, MeasurableSet[ℱ n] (R n) := fun n ↦ (hU n).compl
  let E : ℕ → Set Ω := fun n ↦ match n with
    | 0 => A 0
    | k + 1 => A (k + 1) ∩ R k
  have hE : ∀ n, MeasurableSet[ℱ n] (E n) := by
    intro n
    cases n with
    | zero => exact hA 0
    | succ k => exact (hA (k + 1)).inter (ℱ.mono (Nat.le_succ k) _ (hR k))
  have hU_succ : ∀ n, U (n + 1) = U n ∪ E (n + 1) := by
    intro n
    ext ω
    simp only [U, E, R, Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨k, hk, hω⟩
      rcases Nat.le_succ_iff.mp hk with hle | rfl
      · exact Or.inl ⟨k, hle, hω⟩
      · by_cases hmem : ∃ i, ∃ (_ : i ≤ n), ω ∈ A i
        · exact Or.inl hmem
        · exact Or.inr ⟨hω, hmem⟩
    · rintro (⟨k, hk, hω⟩ | ⟨hω, _⟩)
      · exact ⟨k, Nat.le_succ_of_le hk, hω⟩
      · exact ⟨n + 1, le_rfl, hω⟩
  have hU_disj : ∀ n, Disjoint (U n) (E (n + 1)) := by
    intro n
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact h2.2 h1
  have hR_split : ∀ n, R n = E (n + 1) ∪ R (n + 1) := by
    intro n
    ext ω
    simp only [R, E, hU_succ n, Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hR_disj : ∀ n, Disjoint (E (n + 1)) (R (n + 1)) := by
    intro n
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply h2
    rw [hU_succ n]
    exact Or.inr h1
  have hkey : ∀ n,
      (∑ k ∈ Finset.range (n + 1), ∫⁻ ω in E k, M k ω ∂μ) + ∫⁻ ω in R n, M n ω ∂μ ≤
        ∫⁻ ω, M 0 ω ∂μ := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have hU0 : U 0 = A 0 := by
        ext ω
        simp only [U, Set.mem_iUnion]
        exact ⟨fun ⟨k, hk, h⟩ ↦ by cases Nat.eq_zero_of_le_zero hk; exact h,
          fun h ↦ ⟨0, le_rfl, h⟩⟩
      have hR0 : R 0 = (A 0)ᶜ := by dsimp [R]; rw [hU0]
      have hE0 : E 0 = A 0 := rfl
      rw [hE0, hR0]
      have hA0m : MeasurableSet (A 0) := ℱ.le 0 _ (hA 0)
      rw [← lintegral_union hA0m.compl disjoint_compl_right, Set.union_compl_self,
        Measure.restrict_univ]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hR_m : MeasurableSet (R (k + 1)) := ℱ.le (k + 1) _ (hR (k + 1))
      have hsplit : ∫⁻ ω in E (k + 1), M (k + 1) ω ∂μ + ∫⁻ ω in R (k + 1), M (k + 1) ω ∂μ =
          ∫⁻ ω in R k, M (k + 1) ω ∂μ := by
        rw [← lintegral_union hR_m (hR_disj k), ← hR_split k]
      rw [hsplit]
      exact (add_le_add_right (hsuper k (R k) (hR k)) _).trans ih
  have hmeas_sum : ∀ n, μ (U n) = ∑ k ∈ Finset.range (n + 1), μ (E k) := by
    intro n
    induction n with
    | zero =>
      have hU0 : U 0 = A 0 := by
        ext ω
        simp only [U, Set.mem_iUnion]
        exact ⟨fun ⟨k, hk, h⟩ ↦ by cases Nat.eq_zero_of_le_zero hk; exact h,
          fun h ↦ ⟨0, le_rfl, h⟩⟩
      simp [hU0, E]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, hU_succ k,
        measure_union (hU_disj k) (ℱ.le (k + 1) _ (hE (k + 1)))]
  have hE_sub : ∀ k, E k ⊆ A k := by
    intro k
    cases k with
    | zero => exact Set.Subset.rfl
    | succ _ => exact Set.inter_subset_left
  calc
    c * μ (U N) = c * ∑ k ∈ Finset.range (N + 1), μ (E k) := by rw [hmeas_sum N]
    _ = ∑ k ∈ Finset.range (N + 1), c * μ (E k) := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), ∫⁻ ω in E k, M k ω ∂μ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc
        c * μ (E k) = ∫⁻ _ in E k, c ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in E k, M k ω ∂μ := setLIntegral_mono' (ℱ.le k _ (hE k)) fun ω hω ↦ hE_sub k hω
    _ ≤ (∑ k ∈ Finset.range (N + 1), ∫⁻ ω in E k, M k ω ∂μ) + ∫⁻ ω in R N, M N ω ∂μ :=
      le_self_add
    _ ≤ ∫⁻ ω, M 0 ω ∂μ := hkey N

/-- Anytime Ville's inequality for nonnegative `ℝ≥0∞`-valued supermartingales. -/
theorem ville_inequality {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ≥0∞}
    (hmeas : ∀ n, Measurable[ℱ n] (M n))
    (hsuper : ∀ n, ∀ s : Set Ω, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, M (n + 1) ω ∂μ ≤ ∫⁻ ω in s, M n ω ∂μ)
    (c : ℝ≥0∞) :
    c * μ (⋃ n : ℕ, {ω | c ≤ M n ω}) ≤ ∫⁻ ω, M 0 ω ∂μ := by
  let U : ℕ → Set Ω := fun N ↦ ⋃ k ≤ N, {ω | c ≤ M k ω}
  have hmono : Monotone U := by
    intro m n hmn ω hω
    simp only [U, Set.mem_iUnion] at hω ⊢
    rcases hω with ⟨k, hk, h⟩
    exact ⟨k, hk.trans hmn, h⟩
  have hunion : (⋃ n : ℕ, {ω | c ≤ M n ω}) = ⋃ N : ℕ, U N := by
    ext ω
    simp only [U, Set.mem_iUnion]
    exact ⟨fun ⟨n, h⟩ ↦ ⟨n, n, le_rfl, h⟩, fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩⟩
  rw [hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun N ↦ ville_inequality_le hmeas hsuper c N

end Ville

/-! ### Cramér transform of the unit Poisson distribution -/

section CramerTransform

/-- Cramér transform `h(x) = (x + 1) log(x + 1) - x` of a Poisson(1) distribution
(`arXiv:2410.22908`, Appendix E.2). -/
@[expose] noncomputable def cramerTransform (x : ℝ) : ℝ :=
  (x + 1) * Real.log (x + 1) - x

/-- Formula for the Poisson Cramér transform. -/
theorem cramerTransform_eq (x : ℝ) :
    cramerTransform x = (x + 1) * Real.log (x + 1) - x := rfl

theorem cramerTransform_zero : cramerTransform 0 = 0 := by
  simp [cramerTransform]

theorem hasDerivAt_cramerTransform {x : ℝ} (hx : -1 < x) :
    HasDerivAt cramerTransform (Real.log (x + 1)) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x := by
    simpa [one_div] using h1.log hx1
  have h3 : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log (t + 1) - t)
      (1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1)) - 1) x :=
    (h1.mul h2).sub (hasDerivAt_id x)
  exact h3.congr_deriv (by field_simp [hx1]; ring)

theorem cramerTransform_strictMonoOn : StrictMonoOn cramerTransform (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · refine ContinuousOn.sub ?_ continuousOn_id
    refine ContinuousOn.mul (continuousOn_id.add continuousOn_const) ?_
    exact ContinuousOn.log (continuousOn_id.add continuousOn_const)
      fun x (hx : 0 ≤ x) ↦ by linarith
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hasDerivAt_cramerTransform (by linarith : -1 < x)).deriv]
    exact Real.log_pos (by linarith)

theorem cramerTransform_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cramerTransform x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [cramerTransform_zero]
  · rw [← cramerTransform_zero]
    exact le_of_lt (cramerTransform_strictMonoOn (by simp) hx hpos)

/-- Sharp Bennett-Cramér algebraic inequality: `h(x + x² / 6) ≥ x² / 2` for all `x ≥ 0`. -/
theorem cramerTransform_add_sq_div_six_ge {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 ≤ cramerTransform (x + x ^ 2 / 6) := by
  let D : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 6
  have hD_pos : ∀ t : ℝ, 0 ≤ t → 0 < D t := fun t ht ↦ by dsimp [D]; positivity
  let g : ℝ → ℝ := fun t ↦ cramerTransform (t + t ^ 2 / 6) - t ^ 2 / 2
  let g1 : ℝ → ℝ := fun t ↦ (1 + t / 3) * Real.log (D t) - t
  let g2 : ℝ → ℝ := fun t ↦ (1 / 3) * Real.log (D t) - (t / 3 + t ^ 2 / 18) / D t
  have hD_deriv : ∀ t : ℝ, HasDerivAt D (1 + t / 3) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 6) (t / 3) t := by
      have h := (hasDerivAt_pow 2 t).div_const (6 : ℝ)
      exact h.congr_deriv (by norm_num; ring)
    exact h1.add h2
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g1 t) t := by
    intro t ht
    have hpos : -1 < t + t ^ 2 / 6 := by nlinarith
    have hu : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 6) (1 + t / 3) t := by
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 6) (t / 3) t :=
        ((hasDerivAt_pow 2 t).div_const (6 : ℝ)).congr_deriv (by norm_num; ring)
      exact (hasDerivAt_id t).add h2
    have hc : HasDerivAt (fun s : ℝ ↦ cramerTransform (s + s ^ 2 / 6))
        (Real.log (t + t ^ 2 / 6 + 1) * (1 + t / 3)) t :=
      HasDerivAt.comp t (hasDerivAt_cramerTransform hpos) hu
    have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by norm_num)
    exact (hc.sub hq).congr_deriv (by
      dsimp [g1, D]
      have : t + t ^ 2 / 6 + 1 = 1 + t + t ^ 2 / 6 := by ring
      rw [this]; ring)
  have hg1_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g1 (g2 t) t := by
    intro t ht
    have hDp : D t ≠ 0 := ne_of_gt (hD_pos t ht)
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / 3) (1 / 3) t := by
      simpa using ((hasDerivAt_id t).div_const (3 : ℝ)).const_add 1
    have hlog : HasDerivAt (fun s ↦ Real.log (D s)) ((1 + t / 3) / D t) t :=
      (hD_deriv t).log hDp
    exact ((hlin.mul hlog).sub (hasDerivAt_id t)).congr_deriv (by
      dsimp [g2, D]; field_simp [hDp]; ring)
  have hg2_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt g2 (((t / 3 + t ^ 2 / 18) * (1 + t / 3)) / (D t) ^ 2) t := by
    intro t ht
    have hDp : D t ≠ 0 := ne_of_gt (hD_pos t ht)
    have h1 : HasDerivAt (fun s ↦ (1 / 3) * Real.log (D s))
        ((1 / 3) * ((1 + t / 3) / D t)) t :=
      ((hD_deriv t).log hDp).const_mul (1 / 3)
    have hN : HasDerivAt (fun s : ℝ ↦ s / 3 + s ^ 2 / 18) (1 / 3 + t / 9) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s / 3) (1 / 3) t := (hasDerivAt_id t).div_const 3
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 18) (t / 9) t :=
        ((hasDerivAt_pow 2 t).div_const (18 : ℝ)).congr_deriv (by norm_num; ring)
      exact ha.add hb
    have h2 : HasDerivAt (fun s ↦ (s / 3 + s ^ 2 / 18) / D s)
        (((1 / 3 + t / 9) * D t - (t / 3 + t ^ 2 / 18) * (1 + t / 3)) / (D t) ^ 2) t :=
      hN.div (hD_deriv t) hDp
    exact (h1.sub h2).congr_deriv (by field_simp [hDp]; ring)
  have hg2_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g2 t := by
    intro t ht
    have hmono : MonotoneOn g2 (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun y hy ↦ (hg2_deriv y hy).continuousAt.continuousWithinAt
      · exact fun y hy ↦ (hg2_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := interior_subset hy
        rw [(hg2_deriv y hy0).deriv]
        positivity
    have h0 : g2 0 = 0 := by simp [g2, D]
    rw [← h0]
    exact hmono (by simp) ht ht
  have hg1_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t := by
    intro t ht
    have hmono : MonotoneOn g1 (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun y hy ↦ (hg1_deriv y hy).continuousAt.continuousWithinAt
      · exact fun y hy ↦ (hg1_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := interior_subset hy
        rw [(hg1_deriv y hy0).deriv]
        exact hg2_nonneg y hy0
    have h0 : g1 0 = 0 := by simp [g1, D]
    rw [← h0]
    exact hmono (by simp) ht ht
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt
      · exact fun y hy ↦ (hg_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := interior_subset hy
        rw [(hg_deriv y hy0).deriv]
        exact hg1_nonneg y hy0
    have h0 : g 0 = 0 := by simp [g, cramerTransform_zero]
    rw [← h0]
    exact hmono (by simp) ht ht
  have := hg_nonneg x hx
  dsimp [g] at this
  linarith

/-- Elementary inequality `e^{s x} - 1 - s x ≤ x² (e^s - 1 - s)` for `|x| ≤ 1` and `s ≥ 0`. -/
theorem exp_sub_one_sub_le_sq_mul {s x : ℝ} (hs : 0 ≤ s) (hx : |x| ≤ 1) :
    Real.exp (s * x) - 1 - s * x ≤ x ^ 2 * (Real.exp s - 1 - s) := by
  have hbase : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t - 1 - t := by
    intro t ht
    let f : ℝ → ℝ := fun u ↦ Real.exp u - 1 - u - u ^ 2 / 2
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · intro y _; exact (by fun_prop : DifferentiableAt ℝ f y).differentiableWithinAt
      · intro y hy
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1 - u) (Real.exp y - 1) y :=
          ((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)
        have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) y y :=
          ((hasDerivAt_pow 2 y).div_const (2 : ℝ)).congr_deriv (by norm_num)
        have hd : HasDerivAt f (Real.exp y - 1 - y) y := h1.sub h2
        rw [hd.deriv]
        linarith [Real.add_one_le_exp y]
    have h0 : f 0 = 0 := by simp [f]
    have hle := hmono (by simp) ht ht
    rw [h0] at hle
    dsimp [f] at hle
    linarith
  by_cases hxp : 0 ≤ x
  · have hx1 : x ≤ 1 := (abs_le.mp hx).2
    let f : ℝ → ℝ := fun u ↦ x ^ 2 * (Real.exp u - 1 - u) - (Real.exp (u * x) - 1 - u * x)
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · intro y _; exact (by fun_prop : DifferentiableAt ℝ f y).differentiableWithinAt
      · intro y hy
        have h1 : HasDerivAt (fun u : ℝ ↦ x ^ 2 * (Real.exp u - 1 - u))
            (x ^ 2 * (Real.exp y - 1)) y :=
          (((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)).const_mul (x ^ 2)
        have hl : HasDerivAt (fun u : ℝ ↦ u * x) x y := by
          simpa using (hasDerivAt_id y).mul_const x
        have he : HasDerivAt (fun u : ℝ ↦ Real.exp (u * x)) (Real.exp (y * x) * x) y := hl.exp
        have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * x) - 1 - u * x)
            (Real.exp (y * x) * x - x) y := (he.sub_const 1).sub hl
        have hd : HasDerivAt f (x * (x * (Real.exp y - 1) - (Real.exp (y * x) - 1))) y :=
          (h1.sub h2).congr_deriv (by ring)
        rw [hd.deriv]
        have hconv : Real.exp (y * x) ≤ (1 - x) * Real.exp 0 + x * Real.exp y := by
          have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ y)
            (sub_nonneg.mpr hx1) hxp (by ring)
          simpa [smul_eq_mul, mul_comm] using this
        have hdiff : 0 ≤ x * (Real.exp y - 1) - (Real.exp (y * x) - 1) := by
          simp only [Real.exp_zero, mul_one] at hconv; linarith
        exact mul_nonneg hxp hdiff
    have h0 : f 0 = 0 := by simp [f]
    have hle := hmono (by simp) hs hs
    rw [h0] at hle
    dsimp [f] at hle
    linarith
  · push Not at hxp
    have hneg : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) - 1 + t ≤ t ^ 2 / 2 := by
      intro t ht
      let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) - 1 + u)
      have hmono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · fun_prop
        · intro y _; exact (by fun_prop : DifferentiableAt ℝ f y).differentiableWithinAt
        · intro y hy
          have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) y y :=
            ((hasDerivAt_pow 2 y).div_const (2 : ℝ)).congr_deriv (by norm_num)
          have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-y)) y := by
            have := HasDerivAt.comp y (Real.hasDerivAt_exp (-y)) (hasDerivAt_neg y)
            exact this.congr_deriv (by ring)
          have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) - 1 + u) (-Real.exp (-y) + 1) y :=
            (h2.sub_const 1).add (hasDerivAt_id y)
          have hd : HasDerivAt f (y + Real.exp (-y) - 1) y :=
            (h1.sub h3).congr_deriv (by ring)
          rw [hd.deriv]
          linarith [Real.add_one_le_exp (-y)]
      have h0 : f 0 = 0 := by simp [f]
      have hle := hmono (by simp) ht ht
      rw [h0] at hle
      dsimp [f] at hle
      linarith
    have ht0 : 0 ≤ s * (-x) := mul_nonneg hs (by linarith)
    have h1 := hneg (s * (-x)) ht0
    have h2 := hbase s hs
    have hmul : x ^ 2 * (s ^ 2 / 2) ≤ x ^ 2 * (Real.exp s - 1 - s) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
    have heq : -(s * (-x)) = s * x := by ring
    rw [heq] at h1
    nlinarith

end CramerTransform

/-! ### Lemma E.6: Categorical KL deviation inequality (Jonsson et al., 2020) -/

section KLDeviation

variable {m : ℕ}

/-- Empirical count of category `k : Fin m` among the first `n` samples `X 0, ..., X (n - 1)`. -/
def empiricalCount {Ω : Type*} (X : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) (k : Fin m) : ℕ :=
  ((Finset.range n).filter fun ℓ ↦ X ℓ ω = k).card

theorem sum_empiricalCount {Ω : Type*} (X : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    ∑ k : Fin m, empiricalCount X n ω k = n := by
  classical
  simp only [empiricalCount]
  rw [← Finset.card_biUnion]
  · have hEq : (Finset.univ.biUnion fun k : Fin m ↦
        (Finset.range n).filter fun ℓ ↦ X ℓ ω = k) = Finset.range n := by
      ext ℓ; simp
    rw [hEq, Finset.card_range]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hab (h1.2.symm.trans h2.2)

theorem empiricalCount_succ {Ω : Type*} (X : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) (k : Fin m) :
    empiricalCount X (n + 1) ω k =
      empiricalCount X n ω k + if X n ω = k then 1 else 0 := by
  simp only [empiricalCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

/-- Empirical probability distribution `P̂_n` on `Fin m` from the first `n > 0` samples. -/
noncomputable def empiricalPMF {Ω : Type*} (X : ℕ → Ω → Fin m) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    PMF (Fin m) :=
  ⟨fun k ↦ (empiricalCount X n ω k : ℝ≥0∞) / (n : ℝ≥0∞), by
    have hsum : ∑ k : Fin m, (empiricalCount X n ω k : ℝ≥0∞) / (n : ℝ≥0∞) = 1 := by
      simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum, ← Nat.cast_sum, sum_empiricalCount]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)
    rw [← hsum]
    exact hasSum_fintype _⟩

theorem empiricalPMF_apply {Ω : Type*} (X : ℕ → Ω → Fin m) (n : ℕ) (hn : 0 < n)
    (ω : Ω) (k : Fin m) :
    empiricalPMF X n hn ω k = (empiricalCount X n ω k : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rfl

theorem empiricalPMF_apply_toReal {Ω : Type*} (X : ℕ → Ω → Fin m) (n : ℕ) (hn : 0 < n)
    (ω : Ω) (k : Fin m) :
    (empiricalPMF X n hn ω k).toReal = (empiricalCount X n ω k : ℝ) / (n : ℝ) := by
  rw [empiricalPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private theorem factorial_le_pow_div_exp (d : ℕ) :
    (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
  have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hterm : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (d + 1), (d : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (d : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) hmem
  exact hterm.trans h

private theorem choose_add_le_exp_pow (n d : ℕ) (hd : 0 < d) :
    ((n + d).choose d : ℝ) ≤ (Real.exp 1 * (1 + (n : ℝ) / (d : ℝ))) ^ d := by
  have hdesc : ((n + d).descFactorial d : ℝ) ≤ ((n + d : ℕ) : ℝ) ^ d := by
    exact_mod_cast Nat.descFactorial_le_pow (n + d) d
  have hchoose : ((n + d).choose d : ℝ) =
      ((n + d).descFactorial d : ℝ) / (d.factorial : ℝ) := by
    have hmul : (n + d).choose d * d.factorial = (n + d).descFactorial d := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (n + d) d).symm
    have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [eq_div_iff hfac]
    exact_mod_cast hmul
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  calc
    ((n + d).choose d : ℝ) = ((n + d).descFactorial d : ℝ) / (d.factorial : ℝ) := hchoose
    _ ≤ ((n + d : ℕ) : ℝ) ^ d / (d.factorial : ℝ) := div_le_div_of_nonneg_right hdesc hfac_pos.le
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * (1 + (n : ℝ) / (d : ℝ)) ^ d := by
      rw [Nat.cast_add]
      have h1 : (1 + (n : ℝ) / (d : ℝ)) = ((n : ℝ) + (d : ℝ)) / (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      rw [h1, div_pow]
      field_simp [hd_pos.ne', hfac_pos.ne']
    _ ≤ Real.exp (d : ℝ) * (1 + (n : ℝ) / (d : ℝ)) ^ d :=
      mul_le_mul_of_nonneg_right (factorial_le_pow_div_exp d) (by positivity)
    _ = (Real.exp 1 * (1 + (n : ℝ) / (d : ℝ))) ^ d := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]

/-- Multinomial probability upper bound: `(n! / ∏ c_k!) ∏ (c_k / n)^{c_k} ≤ 1` when `∑ c_k = n`. -/
private theorem multinomial_emp_le_one {m : ℕ} (n : ℕ) (hn : 0 < n) (c : Fin m → ℕ)
    (hsum : ∑ k : Fin m, c k = n) :
    (n.factorial : ℝ) / (∏ k : Fin m, ((c k).factorial : ℝ)) *
      ∏ k : Fin m, ((c k : ℝ) / (n : ℝ)) ^ (c k) ≤ 1 := by
  let S : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun f ↦ ∀ k : Fin m, (Finset.univ.filter fun i ↦ f i = k).card = c k
  have hcard : (S.card : ℝ) * ∏ k : Fin m, ((c k).factorial : ℝ) = (n.factorial : ℝ) := by
    have hnat : S.card * ∏ k : Fin m, (c k).factorial = n.factorial := by
      classical
      have hpart : ∀ n' (c' : Fin m → ℕ), ∑ k, c' k = n' →
          (Finset.univ.filter fun f : Fin n' → Fin m ↦
            ∀ k, (Finset.univ.filter fun i ↦ f i = k).card = c' k).card *
              ∏ k : Fin m, (c' k).factorial = n'.factorial := by
        intro n'
        induction n' with
        | zero =>
          intro c' hs
          have hc0 : ∀ k, c' k = 0 := fun k ↦
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ k)).trans hs.le)
          have hcard1 : (Finset.univ.filter fun f : Fin 0 → Fin m ↦
              ∀ k, (Finset.univ.filter fun i ↦ f i = k).card = c' k).card = 1 := by
            have : (Finset.univ.filter fun f : Fin 0 → Fin m ↦
                ∀ k, (Finset.univ.filter fun i ↦ f i = k).card = c' k) = Finset.univ := by
              ext f; simp [hc0]
            rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              pow_zero]
          rw [hcard1]; simp [hc0]
        | succ r ih =>
          intro c' hs
          let T := Finset.univ.filter fun f : Fin (r + 1) → Fin m ↦
            ∀ k, (Finset.univ.filter fun i ↦ f i = k).card = c' k
          have hT_split : T.card = ∑ j : Fin m, (T.filter fun f ↦ f 0 = j).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext f; simp
            · intro a _ b _ hab
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro f h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hab (h1.2.symm.trans h2.2)
          have hT_j : ∀ j : Fin m,
              (T.filter fun f ↦ f 0 = j).card * ∏ k : Fin m, (c' k).factorial =
                c' j * r.factorial := by
            intro j
            by_cases hj : c' j = 0
            · have hemp : T.filter (fun f ↦ f 0 = j) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro f hf
                simp only [Finset.mem_filter, T] at hf
                have hmem : (0 : Fin (r + 1)) ∈ Finset.univ.filter fun i ↦ f i = j := by
                  simp [hf.2]
                have hpos := Finset.card_pos.mpr ⟨0, hmem⟩
                rw [hf.1.2 j, hj] at hpos
                omega
              simp [hemp, hj]
            · let c'' : Fin m → ℕ := Function.update c' j (c' j - 1)
              have hsum'' : ∑ k : Fin m, c'' k = r := by
                have h1 : ∑ k : Fin m, c'' k + 1 = ∑ k : Fin m, c' k := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                    ← Finset.add_sum_erase _ c' (Finset.mem_univ j)]
                  have heq : ∑ x ∈ Finset.univ.erase j, c'' x =
                      ∑ x ∈ Finset.univ.erase j, c' x :=
                    Finset.sum_congr rfl fun x hx ↦
                      Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
                  have hj_eq : c'' j = c' j - 1 := Function.update_self j (c' j - 1) c'
                  rw [heq, hj_eq]
                  omega
                omega
              have hcard_split : ∀ (f : Fin (r + 1) → Fin m) (k : Fin m),
                  (Finset.univ.filter fun i : Fin (r + 1) ↦ f i = k).card =
                    (if f 0 = k then 1 else 0) +
                      (Finset.univ.filter fun i : Fin r ↦ f i.succ = k).card := by
                intro f k
                rw [Fin.univ_succ, Finset.filter_cons]
                split_ifs with h0
                · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm]
                  rfl
                · rw [Finset.filter_map, Finset.card_map, zero_add]
                  rfl
              have hbij : (T.filter fun f ↦ f 0 = j).card =
                  (Finset.univ.filter fun g : Fin r → Fin m ↦
                    ∀ k, (Finset.univ.filter fun i ↦ g i = k).card = c'' k).card := by
                refine Finset.card_bij (fun f _ ↦ fun i : Fin r ↦ f i.succ) ?_ ?_ ?_
                · intro f hf
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hf ⊢
                  intro k
                  have hsplit := hcard_split f k
                  have hfk := hf.1 k
                  rw [hf.2] at hsplit
                  by_cases hkj : k = j
                  · subst hkj
                    have hj_eq : c'' k = c' k - 1 := Function.update_self k (c' k - 1) c'
                    simp only [↓reduceIte] at hsplit
                    omega
                  · have hne : j ≠ k := Ne.symm hkj
                    have hk_eq : c'' k = c' k := Function.update_of_ne hkj (c' j - 1) c'
                    simp only [hne, ↓reduceIte, zero_add] at hsplit
                    omega
                · intro f₁ hf₁ f₂ hf₂ heq
                  simp only [Finset.mem_filter, T] at hf₁ hf₂
                  funext i
                  refine Fin.cases ?_ ?_ i
                  · exact hf₁.2.trans hf₂.2.symm
                  · intro j'; exact congr_fun heq j'
                · intro g hg
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
                  refine ⟨Fin.cons j g, ?_, by funext i; simp⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Fin.cons_zero]
                  refine ⟨fun k ↦ ?_, trivial⟩
                  have hsplit := hcard_split (Fin.cons j g) k
                  simp only [Fin.cons_zero, Fin.cons_succ] at hsplit
                  by_cases hkj : j = k
                  · subst hkj
                    have hgk := hg j
                    have hj_eq : c'' j = c' j - 1 := Function.update_self j (c' j - 1) c'
                    simp only [↓reduceIte] at hsplit
                    omega
                  · have hgk := hg k
                    have hk_eq : c'' k = c' k := Function.update_of_ne (Ne.symm hkj) (c' j - 1) c'
                    simp only [hkj, ↓reduceIte, zero_add] at hsplit
                    omega
              have hprod : ∏ k : Fin m, (c' k).factorial =
                  c' j * ∏ k : Fin m, (c'' k).factorial := by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase _ (fun k ↦ (c'' k).factorial) (Finset.mem_univ j)]
                have heq : ∏ x ∈ Finset.univ.erase j, (c'' x).factorial =
                    ∏ x ∈ Finset.univ.erase j, (c' x).factorial :=
                  Finset.prod_congr rfl fun x hx ↦ by
                    have hx' : c'' x = c' x := Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
                    rw [hx']
                have hj_eq : c'' j = c' j - 1 := Function.update_self j (c' j - 1) c'
                rw [heq, hj_eq, ← mul_assoc]
                congr 1
                exact (Nat.mul_factorial_pred hj).symm
              rw [hbij, hprod, mul_left_comm, ih c'' hsum'']
          calc
            T.card * ∏ k : Fin m, (c' k).factorial
                = (∑ j : Fin m, (T.filter fun f ↦ f 0 = j).card) *
                    ∏ k : Fin m, (c' k).factorial := by rw [hT_split]
            _ = ∑ j : Fin m, (T.filter fun f ↦ f 0 = j).card *
                    ∏ k : Fin m, (c' k).factorial := Finset.sum_mul _ _ _
            _ = ∑ j : Fin m, c' j * r.factorial := Finset.sum_congr rfl fun j _ ↦ hT_j j
            _ = (∑ j : Fin m, c' j) * r.factorial := (Finset.sum_mul _ _ _).symm
            _ = (r + 1) * r.factorial := by rw [hs]
            _ = (r + 1).factorial := rfl
      exact hpart n c hsum
    exact_mod_cast hnat
  have hprod_pos : (0 : ℝ) < ∏ k : Fin m, ((c k).factorial : ℝ) :=
    Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (c k))
  have hcard_eq : (S.card : ℝ) = (n.factorial : ℝ) / ∏ k : Fin m, ((c k).factorial : ℝ) := by
    rw [eq_div_iff hprod_pos.ne']
    exact hcard
  rw [← hcard_eq]
  have hterm : ∀ f ∈ S,
      ∏ i : Fin n, ((c (f i) : ℝ) / (n : ℝ)) = ∏ k : Fin m, ((c k : ℝ) / (n : ℝ)) ^ (c k) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    calc
      ∏ x ∈ Finset.univ.filter fun x ↦ f x = k, ((c (f x) : ℝ) / (n : ℝ))
          = ∏ _x ∈ Finset.univ.filter fun x ↦ f x = k, ((c k : ℝ) / (n : ℝ)) :=
        Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      _ = ((c k : ℝ) / (n : ℝ)) ^ (Finset.univ.filter fun x ↦ f x = k).card :=
        Finset.prod_const _
      _ = ((c k : ℝ) / (n : ℝ)) ^ (c k) := by rw [hf k]
  calc
    (S.card : ℝ) * ∏ k : Fin m, ((c k : ℝ) / (n : ℝ)) ^ (c k)
        = ∑ f ∈ S, ∏ i : Fin n, ((c (f i) : ℝ) / (n : ℝ)) := by
      have hsc : ∑ _f ∈ S, ∏ k : Fin m, ((c k : ℝ) / (n : ℝ)) ^ (c k) =
          (S.card : ℝ) * ∏ k : Fin m, ((c k : ℝ) / (n : ℝ)) ^ (c k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hsc]
      exact (Finset.sum_congr rfl fun f hf ↦ hterm f hf).symm
    _ ≤ ∑ f : Fin n → Fin m, ∏ i : Fin n, ((c (f i) : ℝ) / (n : ℝ)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    _ = ∏ _i : Fin n, ∑ k : Fin m, ((c k : ℝ) / (n : ℝ)) := by rw [Fintype.prod_sum]
    _ = 1 := by
      have hsum1 : ∑ k : Fin m, ((c k : ℝ) / (n : ℝ)) = 1 := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]
      simp [hsum1]

/-- Laplace sequential predictor supermartingale for i.i.d. categorical variables on `Fin m`. -/
private noncomputable def laplaceMartingale {Ω : Type*} (p : PMF (Fin m))
    (X : ℕ → Ω → Fin m) : ℕ → Ω → ℝ≥0∞
  | 0, _ => 1
  | n + 1, ω =>
    let k := X n ω
    if p k = 0 then 0
    else laplaceMartingale p X n ω *
      (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k))

private theorem laplaceMartingale_closed_form {Ω : Type*} (hm : 0 < m) (p : PMF (Fin m))
    (X : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω)
    (hsupp : ∀ ℓ < n, p (X ℓ ω) ≠ 0) :
    laplaceMartingale p X n ω =
      (((m - 1).factorial : ℝ≥0∞) * ∏ k : Fin m, ((empiricalCount X n ω k).factorial : ℝ≥0∞)) /
        (((n + m - 1).factorial : ℝ≥0∞) * ∏ ℓ ∈ Finset.range n, p (X ℓ ω)) := by
  induction n with
  | zero =>
    simp only [laplaceMartingale, empiricalCount, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, mul_one,
      zero_add, Finset.prod_empty]
    exact (ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (ENNReal.natCast_ne_top _)).symm
  | succ r ih =>
    have hsupp_r : ∀ ℓ < r, p (X ℓ ω) ≠ 0 := fun ℓ hℓ ↦ hsupp ℓ (Nat.lt_succ_of_lt hℓ)
    have hpr : p (X r ω) ≠ 0 := hsupp r (Nat.lt_succ_self r)
    rw [laplaceMartingale, ite_eq_right_iff.mpr (fun h ↦ absurd h hpr), ih hsupp_r]
    have hprod_fac :
        ∏ k : Fin m, ((empiricalCount X (r + 1) ω k).factorial : ℝ≥0∞) =
          ((empiricalCount X r ω (X r ω) + 1 : ℕ) : ℝ≥0∞) *
            ∏ k : Fin m, ((empiricalCount X r ω k).factorial : ℝ≥0∞) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (X r ω)),
        ← Finset.mul_prod_erase _ (fun k ↦ ((empiricalCount X r ω k).factorial : ℝ≥0∞))
          (Finset.mem_univ (X r ω))]
      have herase :
          ∏ k ∈ Finset.univ.erase (X r ω), ((empiricalCount X (r + 1) ω k).factorial : ℝ≥0∞) =
          ∏ k ∈ Finset.univ.erase (X r ω), ((empiricalCount X r ω k).factorial : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hne : X r ω ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
        simp [empiricalCount_succ, hne]
      rw [herase, ← mul_assoc]
      congr 1
      simp only [empiricalCount_succ, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul]
    have hfac_den :
        ((r + 1 + m - 1).factorial : ℝ≥0∞) =
          ((r + m : ℕ) : ℝ≥0∞) * ((r + m - 1).factorial : ℝ≥0∞) := by
      have h1 : r + 1 + m - 1 = (r + m - 1) + 1 := by omega
      have h2 : (r + m - 1) + 1 = r + m := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.cast_mul]
    rw [hprod_fac, hfac_den, Finset.prod_range_succ]
    simp only [ENNReal.div_eq_inv_mul]
    have hinv1 : (((r + m : ℕ) : ℝ≥0∞) * p (X r ω))⁻¹ =
        (((r + m : ℕ) : ℝ≥0∞))⁻¹ * (p (X r ω))⁻¹ :=
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega))) (Or.inl (ENNReal.natCast_ne_top _))
    have hinv2 : (((r + m - 1).factorial : ℝ≥0∞) * ∏ ℓ ∈ Finset.range r, p (X ℓ ω))⁻¹ =
        (((r + m - 1).factorial : ℝ≥0∞))⁻¹ * (∏ ℓ ∈ Finset.range r, p (X ℓ ω))⁻¹ :=
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        (Or.inl (ENNReal.natCast_ne_top _))
    have hinv3 : (((r + m : ℕ) : ℝ≥0∞) * ((r + m - 1).factorial : ℝ≥0∞) *
        ((∏ ℓ ∈ Finset.range r, p (X ℓ ω)) * p (X r ω)))⁻¹ =
        (((r + m : ℕ) : ℝ≥0∞))⁻¹ * (((r + m - 1).factorial : ℝ≥0∞))⁻¹ *
        ((∏ ℓ ∈ Finset.range r, p (X ℓ ω))⁻¹ * (p (X r ω))⁻¹) := by
      have hne1 : ((r + m : ℕ) : ℝ≥0∞) * ((r + m - 1).factorial : ℝ≥0∞) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have htop1 : ((r + m : ℕ) : ℝ≥0∞) * ((r + m - 1).factorial : ℝ≥0∞) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
      rw [ENNReal.mul_inv (Or.inl hne1) (Or.inl htop1),
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inr (p.apply_ne_top _)) (Or.inr hpr)]
    rw [hinv1, hinv2, hinv3]
    ring

private theorem laplaceMartingale_ge_exp_kl {Ω : Type*} (hm : 2 ≤ m) (p : PMF (Fin m))
    (X : ℕ → Ω → Fin m) (n : ℕ) (hn : 0 < n) (ω : Ω)
    (hsupp : ∀ ℓ < n, p (X ℓ ω) ≠ 0) :
    ENNReal.ofReal (Real.exp ((n : ℝ) * pmfKL (empiricalPMF X n hn ω) p -
      ((m : ℝ) - 1) * Real.log (Real.exp 1 * (1 + (n : ℝ) / ((m : ℝ) - 1))))) ≤
      laplaceMartingale p X n ω := by
  have hm0 : 0 < m := by omega
  have hd : 0 < m - 1 := by omega
  have hsupp_pmf : (empiricalPMF X n hn ω).support ⊆ p.support := by
    intro k hk
    rw [PMF.mem_support_iff] at hk ⊢
    have hcnt : 0 < empiricalCount X n ω k := by
      by_contra h0
      push Not at h0
      have h0' : empiricalCount X n ω k = 0 := Nat.eq_zero_of_le_zero h0
      apply hk
      rw [empiricalPMF_apply, h0', Nat.cast_zero, ENNReal.zero_div]
    rcases Finset.card_pos.mp hcnt with ⟨ℓ, hℓ⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hℓ
    rw [← hℓ.2]
    exact hsupp ℓ hℓ.1
  have hkl : (n : ℝ) * pmfKL (empiricalPMF X n hn ω) p =
      ∑ k : Fin m, (empiricalCount X n ω k : ℝ) *
        Real.log (((empiricalCount X n ω k : ℝ) / (n : ℝ)) / (p k).toReal) := by
    rw [pmfKL_eq_sum hsupp_pmf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [empiricalPMF_apply_toReal]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  have hprod_p_pos : 0 < ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal :=
    Finset.prod_pos fun ℓ hℓ ↦
      ENNReal.toReal_pos (hsupp ℓ (Finset.mem_range.mp hℓ)) (p.apply_ne_top _)
  have hprod_p_eq : ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal =
      ∏ k : Fin m, (p k).toReal ^ (empiricalCount X n ω k) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun ℓ ↦ X ℓ ω) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    calc
      ∏ ℓ ∈ (Finset.range n).filter fun ℓ ↦ X ℓ ω = k, (p (X ℓ ω)).toReal
          = ∏ _ℓ ∈ (Finset.range n).filter fun ℓ ↦ X ℓ ω = k, (p k).toReal :=
        Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
      _ = (p k).toReal ^ empiricalCount X n ω k := Finset.prod_const _
  have hexp_kl : Real.exp ((n : ℝ) * pmfKL (empiricalPMF X n hn ω) p) =
      (∏ k : Fin m, ((empiricalCount X n ω k : ℝ) / (n : ℝ)) ^ (empiricalCount X n ω k)) /
        ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal := by
    rw [hkl, Real.exp_sum, hprod_p_eq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hc : empiricalCount X n ω k = 0
    · simp [hc]
    · have hc_pos : (0 : ℝ) < empiricalCount X n ω k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hp_pos : 0 < (p k).toReal := by
        have hk : k ∈ (empiricalPMF X n hn ω).support := by
          rw [PMF.mem_support_iff]
          intro h0
          have hto := empiricalPMF_apply_toReal X n hn ω k
          rw [h0, ENNReal.toReal_zero] at hto
          have : (0 : ℝ) < (empiricalCount X n ω k : ℝ) / (n : ℝ) := div_pos hc_pos hn_pos
          linarith
        exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (hsupp_pmf hk)) (p.apply_ne_top k)
      rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos (div_pos hc_pos hn_pos) hp_pos),
        Real.rpow_natCast, div_pow]
  have hcast_d : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog_pos : 0 < Real.exp 1 * (1 + (n : ℝ) / ((m - 1 : ℕ) : ℝ)) := by positivity
  have hexp_pen : Real.exp (((m : ℝ) - 1) *
      Real.log (Real.exp 1 * (1 + (n : ℝ) / ((m : ℝ) - 1)))) =
      (Real.exp 1 * (1 + (n : ℝ) / ((m - 1 : ℕ) : ℝ))) ^ (m - 1) := by
    rw [hcast_d, mul_comm, Real.exp_mul, Real.exp_log hlog_pos, Real.rpow_natCast]
  have hchoose_le := choose_add_le_exp_pow n (m - 1) hd
  have hmult_le := multinomial_emp_le_one n hn (empiricalCount X n ω) (sum_empiricalCount X n ω)
  have hreal_le :
      Real.exp ((n : ℝ) * pmfKL (empiricalPMF X n hn ω) p -
        ((m : ℝ) - 1) * Real.log (Real.exp 1 * (1 + (n : ℝ) / ((m : ℝ) - 1)))) ≤
      (((m - 1).factorial : ℝ) * ∏ k : Fin m, ((empiricalCount X n ω k).factorial : ℝ)) /
        (((n + m - 1).factorial : ℝ) * ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal) := by
    rw [Real.exp_sub, hexp_kl, hexp_pen]
    have hch_pos : (0 : ℝ) < ((n + (m - 1)).choose (m - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
    have hnum_nn : 0 ≤ ∏ k : Fin m,
        ((empiricalCount X n ω k : ℝ) / (n : ℝ)) ^ (empiricalCount X n ω k) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    have h1 :
        ((∏ k : Fin m, ((empiricalCount X n ω k : ℝ) / (n : ℝ)) ^ (empiricalCount X n ω k)) /
            ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal) /
          (Real.exp 1 * (1 + (n : ℝ) / ((m - 1 : ℕ) : ℝ))) ^ (m - 1) ≤
        ((∏ k : Fin m, ((empiricalCount X n ω k : ℝ) / (n : ℝ)) ^ (empiricalCount X n ω k)) /
            ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal) /
          ((n + (m - 1)).choose (m - 1) : ℝ) :=
      div_le_div_of_nonneg_left (div_nonneg hnum_nn hprod_p_pos.le) hch_pos hchoose_le
    refine h1.trans ?_
    have hch_eq : ((n + (m - 1)).choose (m - 1) : ℝ) *
        ((m - 1).factorial : ℝ) * (n.factorial : ℝ) = ((n + m - 1).factorial : ℝ) := by
      have hsub : n + (m - 1) = n + m - 1 := by omega
      have hnat : (n + (m - 1)).choose (m - 1) * (m - 1).factorial * n.factorial =
          (n + (m - 1)).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m - 1) n)
        simpa [Nat.add_sub_cancel] using this
      rw [← hsub]
      exact_mod_cast hnat
    have hfac_prod_pos : (0 : ℝ) < ∏ k : Fin m, ((empiricalCount X n ω k).factorial : ℝ) :=
      Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_d_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_tot_pos : (0 : ℝ) < ((n + m - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_div, div_le_div_iff₀ (mul_pos hprod_p_pos hch_pos) (mul_pos hfac_tot_pos hprod_p_pos)]
    have hmult' :
        (n.factorial : ℝ) *
          (∏ k : Fin m, ((empiricalCount X n ω k : ℝ) / (n : ℝ)) ^ (empiricalCount X n ω k)) ≤
        ∏ k : Fin m, ((empiricalCount X n ω k).factorial : ℝ) := by
      rwa [div_mul_eq_mul_div, div_le_one hfac_prod_pos] at hmult_le
    have hc_pos : 0 < ((n + (m - 1)).choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) *
        ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hmult' hc_pos.le
    rw [← hch_eq]
    linarith [hscaled]
  rw [laplaceMartingale_closed_form hm0 p X n ω hsupp]
  have hrhs_eq :
      ENNReal.ofReal ((((m - 1).factorial : ℝ) *
          ∏ k : Fin m, ((empiricalCount X n ω k).factorial : ℝ)) /
        (((n + m - 1).factorial : ℝ) * ∏ ℓ ∈ Finset.range n, (p (X ℓ ω)).toReal)) =
      (((m - 1).factorial : ℝ≥0∞) * ∏ k : Fin m, ((empiricalCount X n ω k).factorial : ℝ≥0∞)) /
        (((n + m - 1).factorial : ℝ≥0∞) * ∏ ℓ ∈ Finset.range n, p (X ℓ ω)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
      congr 1
      exact Finset.prod_congr rfl fun _ _ ↦ ENNReal.ofReal_natCast _
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      congr 1
      exact Finset.prod_congr rfl fun ℓ _ ↦ ENNReal.ofReal_toReal (p.apply_ne_top _)
  rw [← hrhs_eq]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- One-step supermartingale inequality for the Laplace sequential predictor given independence
of `X n` from the past `σ`-algebra `𝒢`. -/
private theorem laplaceMartingale_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : 0 < m) (p : PMF (Fin m))
    (X : ℕ → Ω → Fin m) (n : ℕ)
    (hXn_meas : Measurable[mΩ] (X n)) (hlaw : μ.map (X n) = p.toMeasure)
    (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ mΩ)
    (hM_meas : Measurable[𝒢] (laplaceMartingale p X n))
    (hcnt_meas : ∀ k : Fin m, Measurable[𝒢] (fun ω ↦ empiricalCount X n ω k))
    (hind : Indep 𝒢 (MeasurableSpace.comap (X n) inferInstance) μ)
    (s : Set Ω) (hs : MeasurableSet[𝒢] s) :
    ∫⁻ ω in s, laplaceMartingale p X (n + 1) ω ∂μ ≤
      ∫⁻ ω in s, laplaceMartingale p X n ω ∂μ := by
  have hcnt1_meas : ∀ k : Fin m,
      Measurable[𝒢] (fun ω ↦ ((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞)) :=
    fun k ↦ measurable_from_top.comp ((hcnt_meas k).add_const 1)
  have heq : laplaceMartingale p X (n + 1) = fun ω ↦
      ∑ k : Fin m,
        ((if p k = 0 then (0 : ℝ≥0∞) else laplaceMartingale p X n ω *
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k))) *
          ({ω' | X n ω' = k}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
    ext ω
    rw [Finset.sum_eq_single (X n ω)]
    · simp [laplaceMartingale]
    · intro k _ hne
      have : ω ∉ {ω' | X n ω' = k} := fun h ↦ hne h.symm
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep : ∀ k : Fin m,
      ∫⁻ ω in s,
        (if p k = 0 then (0 : ℝ≥0∞) else laplaceMartingale p X n ω *
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k))) *
          ({ω' | X n ω' = k}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ =
      (if p k = 0 then 0 else ∫⁻ ω in s, laplaceMartingale p X n ω *
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k)) ∂μ) *
        p k := by
    intro k
    by_cases hpk : p k = 0
    · simp [hpk]
    · simp only [hpk, ↓reduceIte]
      let f : Ω → ℝ≥0∞ := s.indicator fun ω ↦ laplaceMartingale p X n ω *
        (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k))
      let g : Ω → ℝ≥0∞ := ({ω' | X n ω' = k}).indicator (fun _ ↦ (1 : ℝ≥0∞))
      have hf_meas : Measurable[𝒢] f :=
        Measurable.indicator (hM_meas.mul ((hcnt1_meas k).div_const _)) hs
      have hg_meas : Measurable[MeasurableSpace.comap (X n) inferInstance] g :=
        Measurable.indicator measurable_const ⟨{k}, measurableSet_singleton k, rfl⟩
      have hmul_eq : ∫⁻ ω in s, laplaceMartingale p X n ω *
            (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k)) *
            g ω ∂μ = ∫⁻ ω, f ω * g ω ∂μ := by
        rw [← lintegral_indicator (h𝒢 _ hs)]
        congr 1; ext ω; by_cases hω : ω ∈ s <;> simp [f, hω]
      rw [hmul_eq,
        lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          h𝒢 hXn_meas.comap_le hind hf_meas hg_meas]
      congr 1
      · rw [lintegral_indicator (h𝒢 _ hs)]
      · dsimp [g]
        have hset : {ω' | X n ω' = k} = X n ⁻¹' {k} := rfl
        rw [hset, lintegral_indicator (hXn_meas (measurableSet_singleton k)), setLIntegral_const,
          one_mul, ← Measure.map_apply hXn_meas (measurableSet_singleton k), hlaw,
          PMF.toMeasure_apply_singleton p k (measurableSet_singleton k)]
  have hterm_meas : ∀ k : Fin m, Measurable[mΩ] (fun ω ↦
      (if p k = 0 then (0 : ℝ≥0∞) else laplaceMartingale p X n ω *
        (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k))) *
        ({ω' | X n ω' = k}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
    intro k
    have h1 : Measurable[mΩ] (fun ω ↦ if p k = 0 then (0 : ℝ≥0∞) else laplaceMartingale p X n ω *
        (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k))) := by
      by_cases hpk : p k = 0
      · simp [hpk]
      · simp only [hpk, ↓reduceIte]
        exact (hM_meas.mono h𝒢 le_rfl).mul (((hcnt1_meas k).mono h𝒢 le_rfl).div_const _)
    exact h1.mul (Measurable.indicator measurable_const (hXn_meas (measurableSet_singleton k)))
  rw [heq, lintegral_finsetSum _ (fun k _ ↦ hterm_meas k)]
  calc
    ∑ k : Fin m, ∫⁻ ω in s,
        (if p k = 0 then (0 : ℝ≥0∞) else laplaceMartingale p X n ω *
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k))) *
          ({ω' | X n ω' = k}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ
        = ∑ k : Fin m,
            (if p k = 0 then 0 else ∫⁻ ω in s, laplaceMartingale p X n ω *
              (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) /
                (((n + m : ℕ) : ℝ≥0∞) * p k)) ∂μ) * p k :=
      Finset.sum_congr rfl fun k _ ↦ hstep k
    _ ≤ ∑ k : Fin m, ∫⁻ ω in s, laplaceMartingale p X n ω *
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / ((n + m : ℕ) : ℝ≥0∞)) ∂μ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hpk : p k = 0
      · simp [hpk]
      · simp only [hpk, ↓reduceIte]
        rw [← lintegral_mul_const' _ _ (p.apply_ne_top k)]
        refine le_of_eq (lintegral_congr fun ω ↦ ?_)
        have hcancel : (p k)⁻¹ * p k = 1 := ENNReal.inv_mul_cancel hpk (p.apply_ne_top k)
        have hnm : ((n + m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmulinv : (((n + m : ℕ) : ℝ≥0∞) * p k)⁻¹ =
            (((n + m : ℕ) : ℝ≥0∞))⁻¹ * (p k)⁻¹ :=
          ENNReal.mul_inv (Or.inl hnm) (Or.inl (ENNReal.natCast_ne_top _))
        calc
          laplaceMartingale p X n ω *
              (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / (((n + m : ℕ) : ℝ≥0∞) * p k)) * p k
              = laplaceMartingale p X n ω *
                  (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / ((n + m : ℕ) : ℝ≥0∞)) *
                  ((p k)⁻¹ * p k) := by
                simp only [ENNReal.div_eq_inv_mul, hmulinv]
                ring
          _ = laplaceMartingale p X n ω *
                (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / ((n + m : ℕ) : ℝ≥0∞)) := by
                rw [hcancel, mul_one]
    _ = ∫⁻ ω in s, ∑ k : Fin m, laplaceMartingale p X n ω *
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / ((n + m : ℕ) : ℝ≥0∞)) ∂μ := by
      have hm : ∀ k : Fin m, Measurable[mΩ] (fun ω ↦ laplaceMartingale p X n ω *
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / ((n + m : ℕ) : ℝ≥0∞))) :=
        fun k ↦ (hM_meas.mono h𝒢 le_rfl).mul (((hcnt1_meas k).mono h𝒢 le_rfl).div_const _)
      rw [← lintegral_finsetSum _ fun k _ ↦ hm k]
    _ = ∫⁻ ω in s, laplaceMartingale p X n ω ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      rw [← Finset.mul_sum]
      have hsum1 : ∑ k : Fin m,
          (((empiricalCount X n ω k + 1 : ℕ) : ℝ≥0∞) / ((n + m : ℕ) : ℝ≥0∞)) = 1 := by
        simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum, ← Nat.cast_sum,
          Finset.sum_add_distrib, sum_empiricalCount, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
        exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
      rw [hsum1, mul_one]

private theorem ennreal_le_of_mul_le_one {x δ : ℝ≥0∞} {δr : ℝ} (hδ0 : 0 < δr)
    (hδeq : δ = ENNReal.ofReal δr) (h : ENNReal.ofReal (1 / δr) * x ≤ 1) : x ≤ δ := by
  have hpos : ENNReal.ofReal (1 / δr) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos one_pos hδ0)).ne'
  have hinv : (ENNReal.ofReal (1 / δr))⁻¹ = ENNReal.ofReal δr := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hδ0, inv_inv]
  rw [hδeq]
  calc
    x = (ENNReal.ofReal (1 / δr))⁻¹ * (ENNReal.ofReal (1 / δr) * x) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (1 / δr))⁻¹ * 1 := by gcongr
    _ = ENNReal.ofReal δr := by rw [mul_one, hinv]

/-- **Lemma E.6 (`lem:kl_deviation_inequality`, Jonsson et al. 2020)** — anytime categorical KL
deviation inequality for an i.i.d. sequence on `Fin m`. -/
theorem kl_deviation_inequality {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : 0 < m) (p : PMF (Fin m)) (X : ℕ → Ω → Fin m)
    (hmeasX : ∀ t, Measurable (X t)) (hindep : iIndepFun X μ)
    (hlaw : ∀ t, μ.map (X t) = p.toMeasure) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ {ω | ∃ (n : ℕ) (hn : 0 < n),
      (n : ℝ) * pmfKL (empiricalPMF X n hn ω) p >
        Real.log (1 / δ) + ((m : ℝ) - 1) *
          Real.log (Real.exp 1 * (1 + (n : ℝ) / ((m : ℝ) - 1)))} ≤ ENNReal.ofReal δ := by
  by_cases hm1 : m = 1
  · subst hm1
    have hemp : {ω | ∃ (n : ℕ) (hn : 0 < n),
        (n : ℝ) * pmfKL (empiricalPMF X n hn ω) p >
          Real.log (1 / δ) + (((1 : ℕ) : ℝ) - 1) *
            Real.log (Real.exp 1 * (1 + (n : ℝ) / (((1 : ℕ) : ℝ) - 1)))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro n hn
      have hp_eq : empiricalPMF X n hn ω = p := by
        ext k; fin_cases k
        have h1 := (empiricalPMF X n hn ω).tsum_coe
        have h2 := p.tsum_coe
        simp only [tsum_fintype, Fin.sum_univ_one] at h1 h2
        exact h1.trans h2.symm
      have hkl0 : pmfKL (empiricalPMF X n hn ω) p = 0 := by
        rw [hp_eq, pmfKL_eq_sum Set.Subset.rfl]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases h0 : (p k).toReal = 0
        · simp [h0]
        · rw [div_self h0, Real.log_one, mul_zero]
      rw [hkl0, mul_zero, Nat.cast_one, sub_self, zero_mul, add_zero]
      exact Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    rw [hemp, measure_empty]
    exact bot_le
  · have hm2 : 2 ≤ m := by omega
    let ℱ : Filtration ℕ mΩ :=
      { seq := fun n ↦ ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (X k) inferInstance
        mono' := fun i j hij ↦ iSup_le fun k ↦ iSup_le fun hk ↦
          le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
        le' := fun n ↦ iSup_le fun k ↦ iSup_le fun _ ↦ (hmeasX k).comap_le }
    have hX_meas : ∀ n k, k < n → Measurable[ℱ n] (X k) := fun n k hk ↦
      Measurable.mono (comap_measurable (X k)) (le_iSup₂_of_le k hk le_rfl) le_rfl
    have hcnt_meas : ∀ n k, Measurable[ℱ n] (fun ω ↦ empiricalCount X n ω k) := by
      intro n k
      induction n with
      | zero =>
        simp only [empiricalCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
        exact measurable_const
      | succ r ih =>
        have heq : (fun ω ↦ empiricalCount X (r + 1) ω k) =
            fun ω ↦ empiricalCount X r ω k + if X r ω = k then 1 else 0 := by
          ext ω; exact empiricalCount_succ X r ω k
        rw [heq]
        exact (ih.mono (ℱ.mono (Nat.le_succ r)) le_rfl).add
          (Measurable.ite (hX_meas (r + 1) r (Nat.lt_succ_self r) (measurableSet_singleton k))
            measurable_const measurable_const)
    have hM_meas : ∀ n, Measurable[ℱ n] (laplaceMartingale p X n) := by
      intro n
      induction n with
      | zero => exact measurable_const
      | succ r ih =>
        have heq : laplaceMartingale p X (r + 1) = fun ω ↦
            ∑ k : Fin m, ({ω' | X r ω' = k}).indicator
              (fun ω' ↦ if p k = 0 then 0 else laplaceMartingale p X r ω' *
                (((empiricalCount X r ω' k + 1 : ℕ) : ℝ≥0∞) /
                  (((r + m : ℕ) : ℝ≥0∞) * p k))) ω := by
          ext ω
          rw [Finset.sum_eq_single (X r ω)]
          · simp [laplaceMartingale]
          · intro k _ hne; simp [Set.indicator, hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq]
        refine Finset.measurable_sum _ fun k _ ↦ Measurable.indicator ?_
          (hX_meas (r + 1) r (Nat.lt_succ_self r) (measurableSet_singleton k))
        by_cases hpk : p k = 0
        · simp [hpk]
        · simp only [hpk, ↓reduceIte]
          have hc : Measurable[ℱ (r + 1)] (fun ω ↦ ((empiricalCount X r ω k + 1 : ℕ) : ℝ≥0∞)) :=
            (measurable_from_top.comp ((hcnt_meas r k).add_const 1)).mono
              (ℱ.mono (Nat.le_succ r)) le_rfl
          exact (ih.mono (ℱ.mono (Nat.le_succ r)) le_rfl).mul (hc.div_const _)
    have hM_super : ∀ n, ∀ s : Set Ω, MeasurableSet[ℱ n] s →
        ∫⁻ ω in s, laplaceMartingale p X (n + 1) ω ∂μ ≤
          ∫⁻ ω in s, laplaceMartingale p X n ω ∂μ := by
      intro n s hs
      have hind_n : Indep (ℱ n) (MeasurableSpace.comap (X n) inferInstance) μ := by
        have hdisj : Disjoint {k : ℕ | k < n} {n} := by
          rw [Set.disjoint_singleton_right]; exact lt_irrefl n
        simpa [ℱ, iSup_singleton] using
          indep_iSup_of_disjoint (fun k ↦ (hmeasX k).comap_le) hindep hdisj
      exact laplaceMartingale_step hm p X n (hmeasX n) (hlaw n) (ℱ n) (ℱ.le n) (hM_meas n)
        (hcnt_meas n) hind_n s hs
    have hnull : μ {ω | ∃ ℓ : ℕ, p (X ℓ ω) = 0} = 0 := by
      rw [Set.ofPred_exists]
      refine measure_iUnion_null fun ℓ ↦ ?_
      have hsub : {ω | p (X ℓ ω) = 0} = X ℓ ⁻¹' {k : Fin m | p k = 0} := rfl
      rw [hsub, ← Measure.map_apply (hmeasX ℓ) MeasurableSet.of_discrete, hlaw ℓ,
        PMF.toMeasure_apply_fintype]
      simp only [Set.mem_ofPred_eq, Set.indicator_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by split_ifs with hk <;> simp [hk]
    have hsub :
        {ω | ∃ (n : ℕ) (hn : 0 < n),
          (n : ℝ) * pmfKL (empiricalPMF X n hn ω) p >
            Real.log (1 / δ) + ((m : ℝ) - 1) *
              Real.log (Real.exp 1 * (1 + (n : ℝ) / ((m : ℝ) - 1)))} ⊆
        (⋃ n : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ laplaceMartingale p X n ω}) ∪
          {ω | ∃ ℓ : ℕ, p (X ℓ ω) = 0} := by
      intro ω hω
      by_cases hbad : ∃ ℓ : ℕ, p (X ℓ ω) = 0
      · exact Or.inr hbad
      · left
        push Not at hbad
        rcases hω with ⟨n, hn, hgt⟩
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        refine le_trans ?_ (laplaceMartingale_ge_exp_kl hm2 p X n hn ω (fun ℓ _ ↦ hbad ℓ))
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_log (div_pos one_pos hδ0)]
        exact Real.exp_le_exp.mpr (by linarith)
    have hville := ville_inequality hM_meas hM_super (ENNReal.ofReal (1 / δ))
    have hM0 : ∫⁻ _ω, laplaceMartingale p X 0 _ω ∂μ = 1 := by simp [laplaceMartingale]
    rw [hM0] at hville
    have hprob := ennreal_le_of_mul_le_one hδ0 rfl hville
    calc
      μ _ ≤ μ ((⋃ n : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ laplaceMartingale p X n ω}) ∪
              {ω | ∃ ℓ : ℕ, p (X ℓ ω) = 0}) := measure_mono hsub
      _ ≤ _ + μ {ω | ∃ ℓ : ℕ, p (X ℓ ω) = 0} := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ := by rw [hnull, add_zero]; exact hprob

/-- Finite-horizon version of **Lemma E.6** for a finite family `X : Fin N → Ω → Fin m` of
independent identically distributed draws from `p : PMF (Fin m)`. -/
theorem kl_deviation_inequality_fin {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : 0 < m) (N : ℕ) (p : PMF (Fin m)) (X : Fin N → Ω → Fin m)
    (hmeasX : ∀ t, Measurable (X t)) (hindep : iIndepFun X μ)
    (hlaw : ∀ t, μ.map (X t) = p.toMeasure) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Xext : ℕ → Ω → Fin m := fun t ω ↦
      if ht : t < N then X ⟨t, ht⟩ ω else ⟨0, hm⟩
    μ {ω | ∃ (n : ℕ) (hn : 0 < n) (_ : n ≤ N),
      (n : ℝ) * pmfKL (empiricalPMF Xext n hn ω) p >
        Real.log (1 / δ) + ((m : ℝ) - 1) *
          Real.log (Real.exp 1 * (1 + (n : ℝ) / ((m : ℝ) - 1)))} ≤ ENNReal.ofReal δ := by
  intro Xext
  by_cases hm1 : m = 1
  · subst hm1
    have hemp : {ω | ∃ (n : ℕ) (hn : 0 < n) (_ : n ≤ N),
        (n : ℝ) * pmfKL (empiricalPMF Xext n hn ω) p >
          Real.log (1 / δ) + (((1 : ℕ) : ℝ) - 1) *
            Real.log (Real.exp 1 * (1 + (n : ℝ) / (((1 : ℕ) : ℝ) - 1)))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro n hn _
      have hp_eq : empiricalPMF Xext n hn ω = p := by
        ext k; fin_cases k
        have h1 := (empiricalPMF Xext n hn ω).tsum_coe
        have h2 := p.tsum_coe
        simp only [tsum_fintype, Fin.sum_univ_one] at h1 h2
        exact h1.trans h2.symm
      have hkl0 : pmfKL (empiricalPMF Xext n hn ω) p = 0 := by
        rw [hp_eq, pmfKL_eq_sum Set.Subset.rfl]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases h0 : (p k).toReal = 0
        · simp [h0]
        · rw [div_self h0, Real.log_one, mul_zero]
      rw [hkl0, mul_zero, Nat.cast_one, sub_self, zero_mul, add_zero]
      exact Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    rw [hemp, measure_empty]; exact bot_le
  · have hm2 : 2 ≤ m := by omega
    let ℱ : Filtration ℕ mΩ :=
      { seq := fun n ↦ ⨆ (k : Fin N) (_ : k.1 < n), MeasurableSpace.comap (X k) inferInstance
        mono' := fun i j hij ↦ iSup_le fun k ↦ iSup_le fun hk ↦
          le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
        le' := fun n ↦ iSup_le fun k ↦ iSup_le fun _ ↦ (hmeasX k).comap_le }
    let M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      if n ≤ N then laplaceMartingale p Xext n ω else laplaceMartingale p Xext N ω
    have hXext_meas : ∀ n k, k < n → k < N → Measurable[ℱ n] (Xext k) := by
      intro n k hkn hkN
      have heq : Xext k = X ⟨k, hkN⟩ := by ext ω; simp [Xext, hkN]
      rw [heq]
      exact Measurable.mono (comap_measurable (X ⟨k, hkN⟩))
        (le_iSup₂_of_le ⟨k, hkN⟩ hkn le_rfl) le_rfl
    have hcnt_meas : ∀ n k, n ≤ N → Measurable[ℱ n] (fun ω ↦ empiricalCount Xext n ω k) := by
      intro n k hnN
      induction n with
      | zero =>
        simp only [empiricalCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
        exact measurable_const
      | succ r ih =>
        have heq : (fun ω ↦ empiricalCount Xext (r + 1) ω k) =
            fun ω ↦ empiricalCount Xext r ω k + if Xext r ω = k then 1 else 0 := by
          ext ω; exact empiricalCount_succ Xext r ω k
        rw [heq]
        exact ((ih (Nat.le_of_succ_le hnN)).mono (ℱ.mono (Nat.le_succ r)) le_rfl).add
          (Measurable.ite (hXext_meas (r + 1) r (Nat.lt_succ_self r) hnN
            (measurableSet_singleton k)) measurable_const measurable_const)
    have hL_meas : ∀ n, n ≤ N → Measurable[ℱ n] (laplaceMartingale p Xext n) := by
      intro n hnN
      induction n with
      | zero => exact measurable_const
      | succ r ih =>
        have heq : laplaceMartingale p Xext (r + 1) = fun ω ↦
            ∑ k : Fin m, ({ω' | Xext r ω' = k}).indicator
              (fun ω' ↦ if p k = 0 then 0 else laplaceMartingale p Xext r ω' *
                (((empiricalCount Xext r ω' k + 1 : ℕ) : ℝ≥0∞) /
                  (((r + m : ℕ) : ℝ≥0∞) * p k))) ω := by
          ext ω
          rw [Finset.sum_eq_single (Xext r ω)]
          · simp [laplaceMartingale]
          · intro k _ hne; simp [Set.indicator, hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq]
        refine Finset.measurable_sum _ fun k _ ↦ Measurable.indicator ?_
          (hXext_meas (r + 1) r (Nat.lt_succ_self r) hnN (measurableSet_singleton k))
        by_cases hpk : p k = 0
        · simp [hpk]
        · simp only [hpk, ↓reduceIte]
          have hc : Measurable[ℱ (r + 1)] (fun ω ↦ ((empiricalCount Xext r ω k + 1 : ℕ) : ℝ≥0∞)) :=
            (measurable_from_top.comp ((hcnt_meas r k (Nat.le_of_succ_le hnN)).add_const 1)).mono
              (ℱ.mono (Nat.le_succ r)) le_rfl
          exact ((ih (Nat.le_of_succ_le hnN)).mono (ℱ.mono (Nat.le_succ r)) le_rfl).mul
            (hc.div_const _)
    have hM_meas : ∀ n, Measurable[ℱ n] (M n) := by
      intro n
      by_cases hn : n ≤ N
      · have : M n = laplaceMartingale p Xext n := by ext ω; simp [M, hn]
        rw [this]; exact hL_meas n hn
      · have : M n = laplaceMartingale p Xext N := by ext ω; simp [M, hn]
        rw [this]; exact (hL_meas N le_rfl).mono (ℱ.mono (by omega)) le_rfl
    have hM_super : ∀ n, ∀ s : Set Ω, MeasurableSet[ℱ n] s →
        ∫⁻ ω in s, M (n + 1) ω ∂μ ≤ ∫⁻ ω in s, M n ω ∂μ := by
      intro n s hs
      by_cases hn : n < N
      · have hMn : M n = laplaceMartingale p Xext n := by ext ω; simp [M, hn.le]
        have hMn1 : M (n + 1) = laplaceMartingale p Xext (n + 1) := by ext ω; simp [M, hn]
        rw [hMn, hMn1]
        have hXeq : Xext n = X ⟨n, hn⟩ := by ext ω; simp [Xext, hn]
        have hind_n : Indep (ℱ n) (MeasurableSpace.comap (Xext n) inferInstance) μ := by
          rw [hXeq]
          have hdisj : Disjoint {k : Fin N | k.1 < n} {⟨n, hn⟩} := by
            rw [Set.disjoint_singleton_right]; exact lt_irrefl n
          simpa [ℱ, iSup_singleton] using
            indep_iSup_of_disjoint (fun k ↦ (hmeasX k).comap_le) hindep hdisj
        exact laplaceMartingale_step hm p Xext n (by rw [hXeq]; exact hmeasX ⟨n, hn⟩)
          (by rw [hXeq]; exact hlaw ⟨n, hn⟩) (ℱ n) (ℱ.le n) (hL_meas n hn.le)
          (fun k ↦ hcnt_meas n k hn.le) hind_n s hs
      · have hMn : M n = laplaceMartingale p Xext N := by
          ext ω; by_cases hEq : n = N
          · subst hEq; simp [M]
          · have hnot : ¬ (n ≤ N) := by omega
            simp [M, hnot]
        have hMn1 : M (n + 1) = laplaceMartingale p Xext N := by
          ext ω; have hnot : ¬ (n + 1 ≤ N) := by omega
          simp [M, hnot]
        rw [hMn, hMn1]
    have hnull : μ {ω | ∃ ℓ : Fin N, p (X ℓ ω) = 0} = 0 := by
      rw [Set.ofPred_exists]
      refine measure_iUnion_null fun ℓ ↦ ?_
      have hsub : {ω | p (X ℓ ω) = 0} = X ℓ ⁻¹' {k : Fin m | p k = 0} := rfl
      rw [hsub, ← Measure.map_apply (hmeasX ℓ) MeasurableSet.of_discrete, hlaw ℓ,
        PMF.toMeasure_apply_fintype]
      simp only [Set.mem_ofPred_eq, Set.indicator_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by split_ifs with hk <;> simp [hk]
    have hsub :
        {ω | ∃ (n : ℕ) (hn : 0 < n) (_ : n ≤ N),
          (n : ℝ) * pmfKL (empiricalPMF Xext n hn ω) p >
            Real.log (1 / δ) + ((m : ℝ) - 1) *
              Real.log (Real.exp 1 * (1 + (n : ℝ) / ((m : ℝ) - 1)))} ⊆
        (⋃ n ≤ N, {ω | ENNReal.ofReal (1 / δ) ≤ M n ω}) ∪
          {ω | ∃ ℓ : Fin N, p (X ℓ ω) = 0} := by
      intro ω hω
      by_cases hbad : ∃ ℓ : Fin N, p (X ℓ ω) = 0
      · exact Or.inr hbad
      · left
        push Not at hbad
        rcases hω with ⟨n, hn, hnN, hgt⟩
        refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hnN, ?_⟩⟩
        have hge := laplaceMartingale_ge_exp_kl hm2 p Xext n hn ω (fun ℓ hℓ ↦ by
          have hℓN : ℓ < N := lt_of_lt_of_le hℓ hnN
          simpa [Xext, hℓN] using hbad ⟨ℓ, hℓN⟩)
        have hMeq : M n ω = laplaceMartingale p Xext n ω := by simp [M, hnN]
        change ENNReal.ofReal (1 / δ) ≤ M n ω
        rw [hMeq]
        refine le_trans ?_ hge
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_log (div_pos one_pos hδ0)]
        exact Real.exp_le_exp.mpr (by linarith)
    have hville := ville_inequality_le hM_meas hM_super (ENNReal.ofReal (1 / δ)) N
    have hM0 : ∫⁻ _ω, M 0 _ω ∂μ = 1 := by simp [M, laplaceMartingale]
    rw [hM0] at hville
    have hprob := ennreal_le_of_mul_le_one hδ0 rfl hville
    calc
      μ _ ≤ μ ((⋃ n ≤ N, {ω | ENNReal.ofReal (1 / δ) ≤ M n ω}) ∪
            {ω | ∃ ℓ : Fin N, p (X ℓ ω) = 0}) := measure_mono hsub
      _ ≤ _ + μ {ω | ∃ ℓ : Fin N, p (X ℓ ω) = 0} := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ := by rw [hnull, add_zero]; exact hprob

end KLDeviation

end Papers.arxiv_2410_22908
