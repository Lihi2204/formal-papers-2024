module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.GapAnalysis

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Single-Step Error, Theorem 1 Case 1, and Appendix B Notes (`arXiv:2411.00979`)

Formalizes Lemma 3 (expected single-step error bound), the summed error estimate
`sum_integral_remErr_le`, the auxiliary geometric step-size sums `sum_step_decay_le` and
`sum_step_decay_sharp_le`, Theorem 1 Case 1 (`integral_gmviGap_remAvgX_le` and
`integral_pNorm_sub_remX_sq_le`), Appendix B martingale property and Bregman–martingale bound
(`remMartingaleInc_isMartingaleStep`, `integral_sum_inner_remMartingaleInc_le`), and exact
counterexamples for the `‖u_k‖₂²` Appendix B typo and the general-norm variance step.

## Main declarations

- `integral_remErr_le`, `sum_integral_remErr_le`: Lemma 3 (expected single-step error bound) and
  summed error estimate for possibly random `x`.
- `sum_step_decay_le`, `sum_step_decay_sharp_le`, `integral_gmviGap_remAvgX_le`,
  `integral_pNorm_sub_remX_sq_le`: auxiliary geometric step-size sums (including the sharper
  `10 / (3 * q_j)` bound), Theorem 1 Case 1 (fixed-`x` expected gap bound), and distance-to-
  solution bound under `IsMintyGMVISol`.
- `remMartingaleInc_isMartingaleStep`, `integral_sum_inner_remMartingaleInc_le`: Appendix B
  martingale step regularity and Bregman–martingale bound for `remMartingaleInc`.
- `exists_variance_bregman_l2_counterexample`, `exists_dualNorm_variance_gt_second_moment`:
  exact counterexamples for the `‖u_k‖₂²` typo in Appendix B (`main.tex:981`) and the
  general-norm variance-vs-second-moment proof step in Theorem 1 Case 2 (`main.tex:472, 477`).

## Source correspondence

Read against `main.tex` (`arXiv:2411.00979v1`):

- Lemma 3: `integral_remErr_le`.
- `\eqref{eq:aux-sum}` and Theorem 1 Case 1: `sum_step_decay_le`,
  `sum_step_decay_sharp_le`, `sum_integral_remErr_le`, `integral_gmviGap_remAvgX_le`,
  `integral_pNorm_sub_remX_sq_le`.
- Appendix B: `remMartingaleInc_isMartingaleStep`,
  `integral_sum_inner_remMartingaleInc_le`, `exists_variance_bregman_l2_counterexample`,
  `exists_dualNorm_variance_gt_second_moment`.

## Formalization notes

- Appendix B writes `‖u_k‖₂²` instead of the dual norm squared `qNorm (u_k) ^ 2`
  (`exists_variance_bregman_l2_counterexample`).
- `exists_dualNorm_variance_gt_second_moment` refutes the intermediate variance-vs-second-moment
  proof step `E[‖Z - E[Z]‖_*²] ≤ E[‖Z‖_*²]` at `main.tex:472, 477` for general dual norms (such
  as `(ℓ₁, ℓ_∞)` on `ℝ³`), whereas the statement of Theorem 1 Case 2 itself holds verbatim in
  `MainTheorem.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section FiniteHistoryHelpers

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev HistType (m k : ℕ) := (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin m)

private def histMid {m : ℕ} [NeZero m] (k : ℕ) (J J' : ℕ → Ω → Fin m) (ω : Ω) : HistType m k :=
  (fun i ↦ J i.1 ω, fun i ↦ if i.1 < k then J' i.1 ω else 0)

private def padFin {m : ℕ} [NeZero m] (k : ℕ) (v : Fin (k + 1) → Fin m) (i : ℕ) : Fin m :=
  if h : i < k + 1 then v ⟨i, h⟩ else 0

private noncomputable abbrev padX {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) : E :=
  remXDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l

private noncomputable abbrev padFhat {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) : E :=
  remFhatDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l

private noncomputable abbrev padFtEntry {m : ℕ} [NeZero m] (domG : Set E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) (j : Fin m) : E :=
  remFtildeEntryDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l j

private noncomputable abbrev padFt {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) : E :=
  remFtildeDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l

private lemma remDet_prefix_agree_loc {m : ℕ} (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    {jSeq₁ j'Seq₁ jSeq₂ j'Seq₂ : ℕ → Fin m} (n : ℕ) :
    ((∀ i, 1 ≤ i → i ≤ n → jSeq₁ i = jSeq₂ i) →
      (∀ i, 1 ≤ i → i < n → j'Seq₁ i = j'Seq₂ i) →
      remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n ∧
        remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n ∧
        remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n) ∧
    ((∀ i, 1 ≤ i → i ≤ n → jSeq₁ i = jSeq₂ i) →
      (∀ i, 1 ≤ i → i ≤ n → j'Seq₁ i = j'Seq₂ i) →
      (∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n j) ∧
        (∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n - 1) j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n - 1) j)) := by
  induction n with
  | zero => exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩⟩
  | succ n ih =>
    have hstep : (∀ i, 1 ≤ i → i ≤ n + 1 → jSeq₁ i = jSeq₂ i) →
        (∀ i, 1 ≤ i → i < n + 1 → j'Seq₁ i = j'Seq₂ i) →
        remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
            remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) ∧
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
            remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) ∧
          remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
            remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
      intro hj hj'
      have hx := ih.1 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
      have hft := ih.2 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
      have hft_s : remFtildeDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remFtildeDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n := by
        simp only [remFtildeDet_apply]; exact Finset.sum_congr rfl fun j _ ↦ hft.1 j
      have hfhat : remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        simp only [remFhatDet_succ, hft_s, hj (n + 1) (by omega) le_rfl, hx.1, hft.2]
      have hz : remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        simp only [remZDet_succ, hx.2.2, hfhat]
      exact ⟨by simp only [remXDet_succ, hz], hfhat, hz⟩
    refine ⟨hstep, fun hj hj' ↦ ?_⟩
    have hP := (hstep hj fun i h1 h2 ↦ hj' i h1 (by omega)).1
    have hft := ih.2 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
    exact ⟨fun j ↦ by
        simp only [remFtildeEntryDet_succ, hj' (n + 1) (by omega) le_rfl, hP, hft.1 j],
      fun j ↦ by simpa only [Nat.add_sub_cancel] using hft.1 j⟩

private lemma remX_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l ≤ k) (ω : Ω) :
    remX domG Fcomp g ψ x₀ p a J J' l ω = padX domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l := by
  rw [remX_apply]
  exact ((remDet_prefix_agree_loc domG Fcomp g ψ x₀ p a l).1
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega])
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega, show i < k by omega])).1

private lemma remFhat_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l ≤ k) (ω : Ω) :
    remFhat domG Fcomp g ψ x₀ p a J J' l ω =
      padFhat domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l := by
  rw [remFhat_apply]
  exact ((remDet_prefix_agree_loc domG Fcomp g ψ x₀ p a l).1
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega])
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega, show i < k by omega])).2.1

private lemma remFtildeEntry_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l < k) (j : Fin m) (ω : Ω) :
    remFtildeEntry domG Fcomp g ψ x₀ p a J J' l j ω =
      padFtEntry domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l j := by
  rw [remFtildeEntry_apply]
  exact ((remDet_prefix_agree_loc domG Fcomp g ψ x₀ p a l).2
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega])
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega, show i < k by omega])).1 j

private lemma remFtilde_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l < k) (ω : Ω) :
    remFtilde domG Fcomp g ψ x₀ p a J J' l ω =
      padFt domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l := by
  dsimp only [padFt]
  rw [remFtilde_apply, remFtildeDet_apply, remFtildeDet_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [remFtildeEntry_apply] using
      remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' k hlk j ω

private lemma remX_mem_domG {domG : Set E} {m : ℕ} (Fcomp : Fin m → E → E) {g ψ : E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ domG) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ l, 0 ≤ a l)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (J J' : ℕ → Ω → Fin m) (l : ℕ) (ω : Ω) :
    remX domG Fcomp g ψ x₀ p a J J' l ω ∈ domG := by
  rw [remX_apply]
  exact (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀ (fun r ↦ J r ω) (fun r ↦ J' r ω)
    hex ha_nn l).1

variable [mΩ : MeasurableSpace Ω]

private lemma sum_law_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {J : Ω → Fin m} (hJ_meas : Measurable J) {w : Fin m → ℝ}
    (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = w j) : ∑ j : Fin m, w j = 1 := by
  have hdisj : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (J ⁻¹' {j₁}) (J ⁻¹' {j₂}) := fun j₁ j₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
  have hunion : (⋃ j : Fin m, J ⁻¹' {j}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    exact ⟨J ω, rfl⟩
  have hsum : ∑ j : Fin m, μ.real (J ⁻¹' {j}) = μ.real (⋃ j : Fin m, J ⁻¹' {j}) := by
    rw [Measure.real, measure_iUnion hdisj (fun j ↦ hJ_meas (measurableSet_singleton j)),
      tsum_fintype, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
    rfl
  calc
    ∑ j : Fin m, w j = ∑ j : Fin m, μ.real (J ⁻¹' {j}) :=
      Finset.sum_congr rfl fun j _ ↦ (hJ_law j).symm
    _ = μ.real Set.univ := by rw [hsum, hunion]
    _ = 1 := by simp [Measure.real]

private lemma law_le_one {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {J : Ω → Fin m} (hJ_meas : Measurable J) {w : Fin m → ℝ}
    (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = w j) (j : Fin m) : w j ≤ 1 := by
  have hsum := sum_law_eq_one hJ_meas hJ_law
  have hnn : ∀ j' : Fin m, 0 ≤ w j' := fun j' ↦ by rw [← hJ_law j']; exact ENNReal.toReal_nonneg
  linarith [Finset.single_le_sum (fun j' _ ↦ hnn j') (Finset.mem_univ j)]

private lemma measurable_histMid {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) : Measurable[ℱp k] (histMid k J J') := by
  refine Measurable.prodMk
    ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦
      (hs.measurable_J i.1).mono (ℱp.mono (Nat.le_of_lt_succ i.2)) le_rfl)
    ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦ ?_)
  split_ifs with hik
  · exact ((hs.measurable_J' i.1).mono (ℱ.mono hik) le_rfl).mono (hs.le_plus k) le_rfl
  · exact measurable_const

private lemma sm_histMid {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} {g : Ω → G} (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) :
    StronglyMeasurable[ℱp k] g := by
  rw [funext h]; exact stronglyMeasurable_of_comp_finite (ℱp k) (measurable_histMid hs k) f

private lemma int_of_histMid {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} (g : Ω → G) (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) :
    Integrable g μ := by
  have := hs.isProbabilityMeasure
  rw [funext h]
  exact integrable_of_comp_finite ((measurable_histMid hs k).mono (ℱp.le k) le_rfl) f

private lemma memLp_histMid {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} {g : Ω → G} (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) :
    MemLp g 2 μ := by
  have := hs.isProbabilityMeasure
  rw [funext h]
  exact memLp_of_comp_finite ((measurable_histMid hs k).mono (ℱp.le k) le_rfl) f 2

private lemma int_inner_histMid {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} (g x : Ω → E) (f : HistType m k → E) (h : ∀ ω, g ω = f (histMid k J J' ω))
    (hx : Integrable x μ) : Integrable (fun ω ↦ ⟪g ω, x ω⟫_ℝ) μ := by
  classical
  have := hs.isProbabilityMeasure
  have hsm : StronglyMeasurable g := (sm_histMid hs f h).mono (ℱp.le k)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : HistType m k ↦ ‖f u‖)
  refine (hx.norm.const_mul C).mono' (hsm.aestronglyMeasurable.inner hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, h ω]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun u : HistType m k ↦ ‖f u‖) (Finset.mem_univ _)) (norm_nonneg _))

private lemma int_inner_histMid_sub {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} (g y x : Ω → E) (fg fy : HistType m k → E)
    (hg : ∀ ω, g ω = fg (histMid k J J' ω)) (hy : ∀ ω, y ω = fy (histMid k J J' ω))
    (hx : Integrable x μ) : Integrable (fun ω ↦ ⟪g ω, y ω - x ω⟫_ℝ) μ := by
  have h1 := int_of_histMid hs (fun ω ↦ ⟪g ω, y ω⟫_ℝ) (fun u ↦ ⟪fg u, fy u⟫_ℝ)
    fun ω ↦ by rw [hg ω, hy ω]
  have h2 := int_inner_histMid hs g x fg hg hx
  simpa only [Pi.sub_def, inner_sub_right] using h1.sub h2

end FiniteHistoryHelpers

section Lemma3AndTheorem1Case1

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma preStep_factor {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {i : ℕ} (hi : 1 ≤ i) {G : Type*} (h : E → (Fin m → E) → G) :
    ∃ f : HistType m (i - 1) → G, ∀ ω,
      h (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
        (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω) =
        f (histMid (i - 1) J J' ω) := by
  rcases i with _ | _ | r
  · omega
  · exact ⟨fun _ ↦ h x₀ (fun j ↦ Fcomp j x₀), fun _ ↦ by simp [remX_apply, remFtildeEntry_apply]⟩
  · change ∃ f : HistType m (r + 1) → G, ∀ ω,
      h (remX domG Fcomp g ψ x₀ p a J J' (r + 1) ω)
        (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' r j ω) = f (histMid (r + 1) J J' ω)
    refine ⟨fun u ↦ h (padX domG Fcomp g ψ x₀ p a (r + 1) u (r + 1))
      (fun j ↦ padFtEntry domG Fcomp g ψ x₀ p a (r + 1) u r j), fun ω ↦ ?_⟩
    rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (r + 1) le_rfl ω,
      funext fun j ↦ remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' (r + 1)
        (Nat.lt_succ_self r) j ω]

private lemma remMartingaleInc_factor {m : ℕ} [NeZero m] (domG : Set E) (F : E → E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) {i : ℕ} (hi : 1 ≤ i) :
    ∃ f : HistType m i → E, ∀ ω,
      remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω = f (histMid i J J' ω) := by
  rcases i with _ | _ | r
  · omega
  · exact ⟨fun u ↦ a 0 • remCenteredSample F Fcomp p x₀ (fun j ↦ Fcomp j x₀) (u.1 ⟨1, by omega⟩),
      fun _ ↦ by simp [remMartingaleInc_apply, histMid, remX_apply, remFtildeEntry_apply]⟩
  · refine ⟨fun u ↦ a (r + 1) • remCenteredSample F Fcomp p
        (padX domG Fcomp g ψ x₀ p a (r + 2) u (r + 1))
        (fun j ↦ padFtEntry domG Fcomp g ψ x₀ p a (r + 2) u r j)
        (u.1 ⟨r + 2, Nat.lt_succ_self (r + 2)⟩), fun ω ↦ ?_⟩
    have hx := remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (r + 2) (Nat.le_succ (r + 1)) ω
    have hft := funext fun j ↦ remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' (r + 2)
      (by omega : r < r + 2) j ω
    rw [remMartingaleInc_apply, ite_eq_right_iff.mpr (by omega)]
    simp only [Nat.add_sub_cancel, show r + 2 - 2 = r by omega]
    rw [hx, hft]; rfl

variable [mΩ : MeasurableSpace Ω]

private lemma sm_preStep {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    {i : ℕ} (hi : 1 ≤ i) (h : E → (Fin m → E) → G) :
    StronglyMeasurable[ℱ i] (fun ω ↦
      h (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
        (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω)) := by
  obtain ⟨f, hf⟩ := preStep_factor domG Fcomp g ψ x₀ p a J J' hi h
  exact (sm_histMid hs f hf).mono
    (by have h1 := hs.plus_le (i - 1); rwa [Nat.sub_add_cancel hi] at h1)

private lemma int_preStep {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    {i : ℕ} (hi : 1 ≤ i) (h : E → (Fin m → E) → G) :
    Integrable (fun ω ↦
      h (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
        (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω)) μ := by
  obtain ⟨f, hf⟩ := preStep_factor domG Fcomp g ψ x₀ p a J J' hi h
  exact int_of_histMid hs _ f hf

private lemma int_ft_inner_sub {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (F : E → E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) {x : Ω → E} (hx_int : Integrable x μ) (r : ℕ) :
    Integrable (fun ω ↦ a r *
      ⟪F (remX domG Fcomp g ψ x₀ p a J J' r ω) - remFtilde domG Fcomp g ψ x₀ p a J J' (r - 1) ω,
        remX domG Fcomp g ψ x₀ p a J J' r ω - x ω⟫_ℝ) μ := by
  rcases r with _ | n
  · exact (int_inner_histMid_sub hs
      (fun ω ↦ F (remX domG Fcomp g ψ x₀ p a J J' 0 ω) - remFtilde domG Fcomp g ψ x₀ p a J J' 0 ω)
      (remX domG Fcomp g ψ x₀ p a J J' 0) x
      (fun u : HistType m 1 ↦ F (padX domG Fcomp g ψ x₀ p a 1 u 0) -
        padFt domG Fcomp g ψ x₀ p a 1 u 0)
      (fun u : HistType m 1 ↦ padX domG Fcomp g ψ x₀ p a 1 u 0)
      (fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' 1 (by omega) ω,
        remFtilde_eq_padMid domG Fcomp g ψ x₀ p a J J' 1 (by omega) ω])
      (fun ω ↦ remX_eq_padMid domG Fcomp g ψ x₀ p a J J' 1 (by omega) ω) hx_int).const_mul _
  · exact (int_inner_histMid_sub hs
      (fun ω ↦ F (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
        remFtilde domG Fcomp g ψ x₀ p a J J' n ω)
      (remX domG Fcomp g ψ x₀ p a J J' (n + 1)) x
      (fun u : HistType m (n + 1) ↦ F (padX domG Fcomp g ψ x₀ p a (n + 1) u (n + 1)) -
        padFt domG Fcomp g ψ x₀ p a (n + 1) u n)
      (fun u : HistType m (n + 1) ↦ padX domG Fcomp g ψ x₀ p a (n + 1) u (n + 1))
      (fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω,
        remFtilde_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) (Nat.lt_succ_self n) ω])
      (fun ω ↦ remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω) hx_int).const_mul _

private lemma integral_inner_remMartingaleInc_eq_zero {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} (Fcomp : Fin m → E → E)
    (hsum : IsFiniteSumDecomp domG F Fcomp) {g ψ : E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hp_pos : ∀ j, 0 < p j) {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {i : ℕ} (hi : 1 ≤ i) {y : Ω → E} (hy_meas : StronglyMeasurable[ℱ i] y)
    (hy_int : Integrable y μ) :
    ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, y ω⟫_ℝ ∂μ = 0 := by
  have := hs.isProbabilityMeasure
  have hne : i ≠ 0 := by omega
  let G : Fin m → Ω → ℝ := fun j ω ↦
    a (i - 1) * ⟪remCenteredSample F Fcomp p (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
      (fun r ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) r ω) j, y ω⟫_ℝ
  have hpt : ∀ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, y ω⟫_ℝ = G (J i ω) ω :=
    fun ω ↦ by simp only [G, remMartingaleInc_apply, hne, ↓reduceIte, real_inner_smul_left]
  have hG_meas : ∀ j, StronglyMeasurable[ℱ i] (G j) := fun j ↦
    ((sm_preStep hs domG Fcomp g ψ x₀ a hi
      (fun u ft ↦ remCenteredSample F Fcomp p u ft j)).inner hy_meas).const_mul _
  have hG_int : ∀ j, Integrable (G j) μ := fun j ↦ by
    obtain ⟨f, hf⟩ := preStep_factor domG Fcomp g ψ x₀ p a J J' hi
      (fun u ft ↦ remCenteredSample F Fcomp p u ft j)
    exact (int_inner_histMid hs _ y f hf hy_int).const_mul _
  have hJ_meas : Measurable (J i) := (hs.measurable_J i).mono (ℱp.le i) le_rfl
  have hsum_p : ∑ j : Fin m, p j = 1 := sum_law_eq_one hJ_meas (hs.law_J i)
  rw [funext hpt, integral_real_comp_indep_fin (ℱ.le i) hJ_meas (hs.indep_J i) (hs.law_J i)
    hG_meas hG_int, show ∑ j : Fin m, p j * ∫ ω, G j ω ∂μ = ∫ ω, ∑ j : Fin m, p j * G j ω ∂μ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hG_int j).const_mul (p j)]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
  have h0 : ∑ j : Fin m, p j * G j ω =
      a (i - 1) * ⟪∑ j : Fin m, p j • remCenteredSample F Fcomp p
        (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
        (fun r ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) r ω) j, y ω⟫_ℝ := by
    rw [sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [G]; rw [real_inner_smul_left]; ring
  have hsum0 : ∑ j : Fin m, p j • remCenteredSample F Fcomp p
      (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
      (fun r ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) r ω) j = 0 := by
    have hc : ∑ j : Fin m, p j • remCenteredSample F Fcomp p
          (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
          (fun r ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) r ω) j =
        (∑ j : Fin m, (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
          remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω)) -
        ∑ j : Fin m, p j • (F (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
          ∑ r : Fin m, remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) r ω) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [remCenteredSample_apply, smul_sub, smul_smul, mul_inv_cancel₀ (hp_pos j).ne',
          one_smul]
    rw [hc, ← Finset.sum_smul, hsum_p, one_smul, Finset.sum_sub_distrib,
      ← isFiniteSumDecomp_iff.mp hsum _ (remX_mem_domG Fcomp hx₀ p ha_nn hex J J' (i - 1) ω),
      sub_self]
  change ∑ j : Fin m, p j * G j ω = 0
  rw [h0, hsum0, inner_zero_left, mul_zero]

/-- **Lemma 3 (Expected Single-Step Error Bound)** (`\label{lemma:error-bnd}`,
`main.tex:348–359`) for any `i ≥ 1` and any (possibly random) `x : Ω → E`. -/
theorem integral_remErr_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) {pNorm qNorm g ψ : E → ℝ} {γ : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {x : Ω → E} (hx_int : Integrable x μ) {i : ℕ} (hi : 1 ≤ i) (ha_ne : a i ≠ 0) :
    ∫ ω, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x i ω ∂μ ≤
      ∫ ω, (a i * ⟪F (remX domG Fcomp g ψ x₀ p a J J' i ω) -
            remFtilde domG Fcomp g ψ x₀ p a J J' (i - 1) ω,
          remX domG Fcomp g ψ x₀ p a J J' i ω - x ω⟫_ℝ -
        a (i - 1) * ⟪F (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
            remFtilde domG Fcomp g ψ x₀ p a J J' (i - 2) ω,
          remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω - x ω⟫_ℝ) ∂μ +
      (5 * a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)) *
        ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 (i - 1),
          ((1 - q j / 2) ^ (i - 1 - i') / (p j * q j)) *
            ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
              Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ -
      ((remA a (i - 1) * γ + 1) / 4) *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i ω -
          remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) ^ 2 ∂μ +
      ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, x ω⟫_ℝ ∂μ := by
  have := hs.isProbabilityMeasure
  rcases i with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    have hdenom : 0 < remA a n * γ + 1 := by have := remA_nonneg ha_nn n; nlinarith
    let T1 : Ω → ℝ := fun ω ↦
      a (n + 1) * ⟪F (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
          remFtilde domG Fcomp g ψ x₀ p a J J' n ω,
        remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω - x ω⟫_ℝ -
      a n * ⟪F (remX domG Fcomp g ψ x₀ p a J J' n ω) -
          remFtilde domG Fcomp g ψ x₀ p a J J' (n - 1) ω,
        remX domG Fcomp g ψ x₀ p a J J' n ω - x ω⟫_ℝ
    let T2 : Ω → ℝ := fun ω ↦
      (a n ^ 2 / (p (J (n + 1) ω) ^ 2 * (remA a n * γ + 1))) *
        qNorm (Fcomp (J (n + 1) ω) (remX domG Fcomp g ψ x₀ p a J J' n ω) -
          remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n - 1) (J (n + 1) ω) ω) ^ 2
    let T3 : Ω → ℝ := fun ω ↦ ((remA a n * γ + 1) / 4) *
      pNorm (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω - remX domG Fcomp g ψ x₀ p a J J' n ω) ^ 2
    let T4 : Ω → ℝ := fun ω ↦ ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω,
      remX domG Fcomp g ψ x₀ p a J J' n ω⟫_ℝ
    let T5 : Ω → ℝ := fun ω ↦ ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, x ω⟫_ℝ
    have hpw : ∀ ω, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x (n + 1) ω ≤
        ((T1 ω + T2 ω - T3 ω) - T4 ω) + T5 ω := fun ω ↦ by
      let x1 := remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω
      let x0 := remX domG Fcomp g ψ x₀ p a J J' n ω
      let ft0 := remFtilde domG Fcomp g ψ x₀ p a J J' n ω
      let ftm := remFtilde domG Fcomp g ψ x₀ p a J J' (n - 1) ω
      let j1 := J (n + 1) ω
      let diff := Fcomp j1 x0 - remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n - 1) j1 ω
      have hfhat : a (n + 1) • (F x1 - remFhat domG Fcomp g ψ x₀ p a J J' (n + 1) ω) =
          a (n + 1) • (F x1 - ft0) - (a n / p j1) • diff := by
        rw [remFhat_apply, remFhatDet_succ]
        have hft : remFtildeDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) n = ft0 :=
          (remFtilde_apply ..).symm
        have hsc : a (n + 1) * (a n / (a (n + 1) * p j1)) = a n / p j1 := by
          field_simp [ha_ne, (hp_pos j1).ne']
        have hdiff : Fcomp (J (n + 1) ω) (remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω)
            (fun r ↦ J' r ω) n) - remFtildeEntryDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω)
            (fun r ↦ J' r ω) (n - 1) (J (n + 1) ω) = diff := by
          dsimp only [diff]; rw [← remX_apply, ← remFtildeEntry_apply]
        rw [hft, hdiff, sub_add_eq_sub_sub, smul_sub, smul_smul, hsc]
      have hhy := Optimization.isDualNormPair_inner_le_young hd (half_pos hdenom)
        ((a n / p j1) • diff) (x0 - x1)
      have hq_eq : qNorm ((a n / p j1) • diff) ^ 2 / (2 * ((remA a n * γ + 1) / 2)) = T2 ω := by
        rw [hd.smul_right, mul_pow, sq_abs, div_pow]
        change (a n ^ 2 / p j1 ^ 2 * qNorm diff ^ 2) / (2 * ((remA a n * γ + 1) / 2)) =
          (a n ^ 2 / (p j1 ^ 2 * (remA a n * γ + 1))) * qNorm diff ^ 2
        field_simp [hdenom.ne', (hp_pos j1).ne']
      have hp_eq : ((remA a n * γ + 1) / 2) / 2 * pNorm (x0 - x1) ^ 2 = T3 ω := by
        have hneg : pNorm (x0 - x1) = pNorm (x1 - x0) := by
          rw [show x0 - x1 = -(x1 - x0) by abel, hd.neg_left]
        change ((remA a n * γ + 1) / 2) / 2 * pNorm (x0 - x1) ^ 2 =
          ((remA a n * γ + 1) / 4) * pNorm (x1 - x0) ^ 2
        rw [hneg]; ring
      rw [hq_eq, hp_eq, real_inner_smul_left] at hhy
      have herr_eq : remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x (n + 1) ω =
          a (n + 1) * ⟪F x1 - ft0, x1 - x ω⟫_ℝ - (a n / p j1) * ⟪diff, x0 - x ω⟫_ℝ +
          (a n / p j1) * ⟪diff, x0 - x1⟫_ℝ - 2 * T3 ω := by
        rw [remErr_apply, remErrDet_apply, Nat.add_sub_cancel]
        change a (n + 1) * ⟪F x1 - remFhat domG Fcomp g ψ x₀ p a J J' (n + 1) ω, x1 - x ω⟫_ℝ -
          ((remA a n * γ + 1) / 2) * pNorm (x1 - x0) ^ 2 = _
        rw [← real_inner_smul_left, hfhat, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, show ⟪diff, x1 - x ω⟫_ℝ = ⟪diff, x0 - x ω⟫_ℝ - ⟪diff, x0 - x1⟫_ℝ
            by rw [← inner_sub_right]; congr 1; abel]
        dsimp only [T3]; change _ = _ - 2 * (((remA a n * γ + 1) / 4) * pNorm (x1 - x0) ^ 2); ring
      have hmart : T5 ω - T4 ω =
          a n * ⟪F x0 - ftm, x0 - x ω⟫_ℝ - (a n / p j1) * ⟪diff, x0 - x ω⟫_ℝ := by
        have hm := remMartingaleInc_eq_sub_remFtilde domG F Fcomp g ψ x₀ p a J J'
          (by omega : 1 ≤ n + 1) ω
        simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at hm
        change ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, x ω⟫_ℝ -
          ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, x0⟫_ℝ = _
        rw [← inner_sub_right, hm]
        change ⟪a n • ((p j1)⁻¹ • diff - (F x0 - ftm)), x ω - x0⟫_ℝ = _
        rw [show x ω - x0 = -(x0 - x ω) by abel, inner_neg_right, real_inner_smul_left,
          inner_sub_left, real_inner_smul_left, div_eq_mul_inv]
        ring
      change _ ≤ ((a (n + 1) * ⟪F x1 - ft0, x1 - x ω⟫_ℝ -
        a n * ⟪F x0 - ftm, x0 - x ω⟫_ℝ + T2 ω - T3 ω) - T4 ω) + T5 ω
      linarith
    have hint_err : Integrable
        (fun ω ↦ remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x (n + 1) ω) μ := by
      have h1 := (int_inner_histMid_sub hs
        (fun ω ↦ F (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
          remFhat domG Fcomp g ψ x₀ p a J J' (n + 1) ω)
        (remX domG Fcomp g ψ x₀ p a J J' (n + 1)) x
        (fun u : HistType m (n + 1) ↦ F (padX domG Fcomp g ψ x₀ p a (n + 1) u (n + 1)) -
          padFhat domG Fcomp g ψ x₀ p a (n + 1) u (n + 1))
        (fun u : HistType m (n + 1) ↦ padX domG Fcomp g ψ x₀ p a (n + 1) u (n + 1))
        (fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω,
          remFhat_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω])
        (fun ω ↦ remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω) hx_int).const_mul
        (a (n + 1))
      have h2 := int_of_histMid hs
        (fun ω ↦ ((remA a n * γ + 1) / 2) *
          pNorm (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω -
            remX domG Fcomp g ψ x₀ p a J J' n ω) ^ 2)
        (fun u : HistType m (n + 1) ↦ ((remA a n * γ + 1) / 2) *
          pNorm (padX domG Fcomp g ψ x₀ p a (n + 1) u (n + 1) -
            padX domG Fcomp g ψ x₀ p a (n + 1) u n) ^ 2)
        fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω,
          remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) (Nat.le_succ n) ω]
      simpa only [Pi.sub_def, remErr_apply, remErrDet_apply, Nat.add_sub_cancel] using h1.sub h2
    have hint_T1 : Integrable T1 μ :=
      (int_ft_inner_sub hs domG F Fcomp g ψ x₀ a hx_int (n + 1)).sub
        (int_ft_inner_sub hs domG F Fcomp g ψ x₀ a hx_int n)
    have hint_T2 : Integrable T2 μ := by
      rcases n with _ | r
      · have h0 : T2 = fun _ ↦ 0 := funext fun ω ↦ by
          simp [T2, remX_apply, remFtildeEntry_apply, sub_self, hd.map_zero_right]
        rw [h0]; exact integrable_const 0
      · exact int_of_histMid hs T2 (fun u : HistType m (r + 2) ↦
          (a (r + 1) ^ 2 / (p (u.1 ⟨r + 2, Nat.lt_succ_self (r + 2)⟩) ^ 2 *
            (remA a (r + 1) * γ + 1))) *
          qNorm (Fcomp (u.1 ⟨r + 2, Nat.lt_succ_self (r + 2)⟩)
              (padX domG Fcomp g ψ x₀ p a (r + 2) u (r + 1)) -
            padFtEntry domG Fcomp g ψ x₀ p a (r + 2) u r
              (u.1 ⟨r + 2, Nat.lt_succ_self (r + 2)⟩)) ^ 2) fun ω ↦ by
          change (a (r + 1) ^ 2 / (p (J (r + 2) ω) ^ 2 * (remA a (r + 1) * γ + 1))) *
            qNorm (Fcomp (J (r + 2) ω) (remX domG Fcomp g ψ x₀ p a J J' (r + 1) ω) -
              remFtildeEntry domG Fcomp g ψ x₀ p a J J' r (J (r + 2) ω) ω) ^ 2 = _
          rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (r + 2) (Nat.le_succ (r + 1)) ω,
            remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' (r + 2) (by omega) _ ω]; rfl
    have hint_T3 : Integrable T3 μ := int_of_histMid hs T3
      (fun u : HistType m (n + 1) ↦ ((remA a n * γ + 1) / 4) *
        pNorm (padX domG Fcomp g ψ x₀ p a (n + 1) u (n + 1) -
          padX domG Fcomp g ψ x₀ p a (n + 1) u n) ^ 2)
      fun ω ↦ by dsimp only [T3]; rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω,
        remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) (Nat.le_succ n) ω]
    obtain ⟨fm, hfm⟩ := remMartingaleInc_factor domG F Fcomp g ψ x₀ p a J J'
      (by omega : 1 ≤ n + 1)
    have hint_T4 : Integrable T4 μ := int_of_histMid hs T4
      (fun u : HistType m (n + 1) ↦ ⟪fm u, padX domG Fcomp g ψ x₀ p a (n + 1) u n⟫_ℝ)
      fun ω ↦ by dsimp only [T4]; rw [hfm ω, remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1)
        (Nat.le_succ n) ω]
    have hint_T5 : Integrable T5 μ := int_inner_histMid hs _ x fm hfm hx_int
    have hmono := integral_mono hint_err
      ((((hint_T1.add hint_T2).sub hint_T3).sub hint_T4).add hint_T5) hpw
    have hsplit : ∫ ω, ((T1 + T2 - T3 - T4 + T5) ω) ∂μ =
        ∫ ω, T1 ω ∂μ + ∫ ω, T2 ω ∂μ - ∫ ω, T3 ω ∂μ - ∫ ω, T4 ω ∂μ + ∫ ω, T5 ω ∂μ := by
      have h1 := integral_add (((hint_T1.add hint_T2).sub hint_T3).sub hint_T4) hint_T5
      have h2 := integral_sub ((hint_T1.add hint_T2).sub hint_T3) hint_T4
      have h3 := integral_sub (hint_T1.add hint_T2) hint_T3
      have h4 := integral_add hint_T1 hint_T2
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
    have hT4_zero : ∫ ω, T4 ω ∂μ = 0 :=
      integral_inner_remMartingaleInc_eq_zero hs Fcomp hsum hx₀ hp_pos ha_nn hex
        (by omega : 1 ≤ n + 1)
        ((stronglyMeasurable_remX hs domG Fcomp g ψ x₀ a n).mono (hs.plus_le n))
        ((memLp_remX hs domG Fcomp g ψ x₀ a n 1).integrable le_rfl)
    have hT2_le : ∫ ω, T2 ω ∂μ ≤
        (5 * a n ^ 2 / (remA a n * γ + 1)) *
          ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 n,
            ((1 - q j / 2) ^ (n - i') / (p j * q j)) *
              ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
                Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ := by
      let G2 : Fin m → Ω → ℝ := fun j ω ↦ (a n ^ 2 / (p j ^ 2 * (remA a n * γ + 1))) *
        qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' n ω) -
          remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n - 1) j ω) ^ 2
      have hG2_m : ∀ j, StronglyMeasurable[ℱ (n + 1)] (G2 j) := fun j ↦ by
        simpa only [G2, Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] using
          sm_preStep hs domG Fcomp g ψ x₀ a (by omega : 1 ≤ n + 1)
            (fun u ft ↦ (a n ^ 2 / (p j ^ 2 * (remA a n * γ + 1))) * qNorm (Fcomp j u - ft j) ^ 2)
      have hG2_i : ∀ j, Integrable (G2 j) μ := fun j ↦ by
        simpa only [G2, Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] using
          int_preStep hs domG Fcomp g ψ x₀ a (by omega : 1 ≤ n + 1)
            (fun u ft ↦ (a n ^ 2 / (p j ^ 2 * (remA a n * γ + 1))) * qNorm (Fcomp j u - ft j) ^ 2)
      have hJ_m : Measurable (J (n + 1)) := (hs.measurable_J (n + 1)).mono (ℱp.le (n + 1)) le_rfl
      have hT2_eq : ∫ ω, T2 ω ∂μ = ∑ j : Fin m, (a n ^ 2 / (p j * (remA a n * γ + 1))) *
          ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' n ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n - 1) j ω) ^ 2 ∂μ := by
        change ∫ ω, G2 (J (n + 1) ω) ω ∂μ = _
        rw [integral_real_comp_indep_fin (ℱ.le (n + 1)) hJ_m (hs.indep_J (n + 1))
          (hs.law_J (n + 1)) hG2_m hG2_i]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [G2]; rw [integral_const_mul, ← mul_assoc]
        congr 1; field_simp [(hp_pos j).ne', hdenom.ne']
      rw [hT2_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases n with _ | r
      · simp [remX_apply, remFtildeEntry_apply, sub_self, hd.map_zero_right]
      · have hvar := integral_qNorm_sub_remFtildeEntry_sq_le hs domG Fcomp g ψ x₀ a hd
          (by omega : 1 ≤ r + 1) (hq_pos j)
        have hcoef : 0 ≤ a (r + 1) ^ 2 / (p j * (remA a (r + 1) * γ + 1)) :=
          div_nonneg (sq_nonneg _) (mul_nonneg (hp_pos j).le hdenom.le)
        refine (mul_le_mul_of_nonneg_left hvar hcoef).trans_eq ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        field_simp [(hp_pos j).ne', (hq_pos j).ne', hdenom.ne']
    have hT3_eq : ∫ ω, T3 ω ∂μ = ((remA a n * γ + 1) / 4) *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω -
          remX domG Fcomp g ψ x₀ p a J J' n ω) ^ 2 ∂μ := integral_const_mul _ _
    rw [hsplit, hT4_zero, hT3_eq] at hmono
    simpa only [show n + 1 - 2 = n - 1 by omega] using by linarith

/-- Summed Lemma 3 combined with `\eqref{eq:first-term-bnd}` (`main.tex:440–457`) for any
`k ≥ 1` and possibly random `x : Ω → E`. -/
theorem sum_integral_remErr_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) {pNorm qNorm g ψ : E → ℝ} {γ : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {k : ℕ} (hk : 1 ≤ k) (ha_ne : ∀ i ∈ Finset.Icc 1 k, a i ≠ 0)
    {x : Ω → E} (hx_int : Integrable x μ)
    (hx_pSq : Integrable (fun ω ↦ pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ) :
    ∑ i ∈ Finset.Icc 1 k, ∫ ω, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x i ω ∂μ ≤
      (∑ i ∈ Finset.Icc 1 k, (5 * a i ^ 2 / (remA a i * γ + 1)) *
        ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 i,
          ((1 - q j / 2) ^ (i - i') / (p j * q j)) *
            ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
              Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ) +
      ((remA a k * γ + 1) / 4) *
        ∫ ω, pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ -
      (∑ i ∈ Finset.Icc 1 k, ((remA a (i - 1) * γ + 1) / 4) *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i ω -
          remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) ^ 2 ∂μ) +
      ∑ i ∈ Finset.Icc 1 k,
        ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, x ω⟫_ℝ ∂μ := by
  have := hs.isProbabilityMeasure
  let V : ℕ → ℝ := fun r ↦ (5 * a r ^ 2 / (remA a r * γ + 1)) *
    ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 r,
      ((1 - q j / 2) ^ (r - i') / (p j * q j)) *
        ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ
  let T : ℕ → Ω → ℝ := fun r ω ↦ a r *
    ⟪F (remX domG Fcomp g ψ x₀ p a J J' r ω) - remFtilde domG Fcomp g ψ x₀ p a J J' (r - 1) ω,
      remX domG Fcomp g ψ x₀ p a J J' r ω - x ω⟫_ℝ
  have hT_int : ∀ r, Integrable (T r) μ := int_ft_inner_sub hs domG F Fcomp g ψ x₀ a hx_int
  have hsum_err : ∑ i ∈ Finset.Icc 1 k,
        ∫ ω, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x i ω ∂μ ≤
      (∑ i ∈ Finset.Icc 1 k, (∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ)) +
      (∑ i ∈ Finset.Icc 1 k, V (i - 1)) -
      (∑ i ∈ Finset.Icc 1 k, ((remA a (i - 1) * γ + 1) / 4) *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i ω -
          remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) ^ 2 ∂μ) +
      ∑ i ∈ Finset.Icc 1 k,
        ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, x ω⟫_ℝ ∂μ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hstep := integral_remErr_le hs hsum hd hγ hx₀ hp_pos hq_pos ha_nn hex hx_int hi1
      (ha_ne i hi)
    have hTdiff : ∫ ω, (T i ω - T (i - 1) ω) ∂μ = ∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ :=
      integral_sub (hT_int i) (hT_int (i - 1))
    change ∫ ω, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x i ω ∂μ ≤
      ∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ + V (i - 1) - _ + _
    rw [← hTdiff]
    simpa only [T, V, show i - 1 - 1 = i - 2 by omega] using hstep
  have htele : ∑ i ∈ Finset.Icc 1 k, (∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ) = ∫ ω, T k ω ∂μ := by
    have hgen : ∀ n, ∑ i ∈ Finset.Icc 1 n, (∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ) =
        ∫ ω, T n ω ∂μ - ∫ ω, T 0 ω ∂μ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.add_sub_cancel, ih]; ring
    rw [hgen k, show ∫ ω, T 0 ω ∂μ = 0 by simp [T, ha0], sub_zero]
  have hV_shift : ∑ i ∈ Finset.Icc 1 k, V (i - 1) + V k = ∑ i ∈ Finset.Icc 1 k, V i := by
    have hV0 : V 0 = 0 := by simp [V, ha0]
    have hgen : ∀ n, 1 ≤ n →
        ∑ i ∈ Finset.Icc 1 n, V (i - 1) + V n = ∑ i ∈ Finset.Icc 1 n, V i := fun n hn ↦ by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.add_sub_cancel]
        rcases n with _ | r
        · simp [hV0]
        · linarith [ih (by omega)]
    exact hgen k hk
  have hTk_le : ∫ ω, T k ω ∂μ ≤ V k +
      ((remA a k * γ + 1) / 4) *
        ∫ ω, pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ := by
    have hdenom : 0 < remA a k * γ + 1 := by have := remA_nonneg ha_nn k; nlinarith
    have hsum_p : ∑ j : Fin m, p j = 1 :=
      sum_law_eq_one ((hs.measurable_J 0).mono (ℱp.le 0) le_rfl) (hs.law_J 0)
    have hpw : ∀ ω, T k ω ≤
        (∑ j : Fin m, (a k ^ 2 / (p j * (remA a k * γ + 1))) *
          qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω) ^ 2) +
        ((remA a k * γ + 1) / 4) *
          pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 := fun ω ↦ by
      have hmem := remX_mem_domG Fcomp hx₀ p ha_nn hex J J' k ω
      have hdecomp : T k ω = ∑ j : Fin m, a k *
          ⟪Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω,
            remX domG Fcomp g ψ x₀ p a J J' k ω - x ω⟫_ℝ := by
        dsimp only [T]
        rw [isFiniteSumDecomp_iff.mp hsum _ hmem, remFtilde_apply, remFtildeDet_apply,
          ← Finset.sum_sub_distrib, sum_inner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [remFtildeEntry_apply]
      rw [hdecomp]
      have hbound : ∀ j : Fin m, a k *
          ⟪Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω,
            remX domG Fcomp g ψ x₀ p a J J' k ω - x ω⟫_ℝ ≤
          (a k ^ 2 / (p j * (remA a k * γ + 1))) *
            qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
              remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω) ^ 2 +
          p j * (((remA a k * γ + 1) / 4) *
            pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) := fun j ↦ by
        have hαj : 0 < p j * (remA a k * γ + 1) / 2 := by have := hp_pos j; positivity
        have hy := Optimization.isDualNormPair_inner_le_young hd hαj
          (a k • (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω))
          (remX domG Fcomp g ψ x₀ p a J J' k ω - x ω)
        rw [real_inner_smul_left, hd.smul_right, mul_pow, sq_abs,
          show pNorm (remX domG Fcomp g ψ x₀ p a J J' k ω - x ω) =
              pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) by
            rw [show remX domG Fcomp g ψ x₀ p a J J' k ω - x ω =
              -(x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) by abel, hd.neg_left]] at hy
        exact hy.trans_eq (by field_simp [(hp_pos j).ne', hdenom.ne']; ring)
      refine (Finset.sum_le_sum fun j _ ↦ hbound j).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p, one_mul]
    have hq_int : ∀ j : Fin m, Integrable (fun ω ↦ (a k ^ 2 / (p j * (remA a k * γ + 1))) *
        qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
          remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω) ^ 2) μ := fun j ↦
      int_of_histMid hs _ (fun u : HistType m k ↦ (a k ^ 2 / (p j * (remA a k * γ + 1))) *
        qNorm (Fcomp j (padX domG Fcomp g ψ x₀ p a k u k) -
          padFtEntry domG Fcomp g ψ x₀ p a k u (k - 1) j) ^ 2)
        fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' k le_rfl ω,
          remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' k (by omega : k - 1 < k) j ω]
    have hsum_int := integrable_finsetSum Finset.univ fun j _ ↦ hq_int j
    have hle := integral_mono (hT_int k) (hsum_int.add (hx_pSq.const_mul _)) hpw
    have hadd := integral_add hsum_int (hx_pSq.const_mul ((remA a k * γ + 1) / 4))
    simp only [Pi.add_apply] at hadd hle
    rw [hadd, integral_finsetSum Finset.univ fun j _ ↦ hq_int j,
      integral_const_mul ((remA a k * γ + 1) / 4)] at hle
    have hV_le : ∑ j : Fin m, ∫ ω, (a k ^ 2 / (p j * (remA a k * γ + 1))) *
          qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω) ^ 2 ∂μ ≤ V k := by
      dsimp only [V]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [integral_const_mul]
      have hvar := integral_qNorm_sub_remFtildeEntry_sq_le hs domG Fcomp g ψ x₀ a hd hk (hq_pos j)
      have hcoef : 0 ≤ a k ^ 2 / (p j * (remA a k * γ + 1)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (hp_pos j).le hdenom.le)
      refine (mul_le_mul_of_nonneg_left hvar hcoef).trans_eq ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      field_simp [(hp_pos j).ne', (hq_pos j).ne', hdenom.ne']
    exact hle.trans (add_le_add hV_le le_rfl)
  rw [htele] at hsum_err
  linarith

private lemma sum_step_decay_geom_le {γ qj δ : ℝ} (hγ : 0 ≤ γ) (hq_pos : 0 < qj) (hq_le : qj ≤ 1)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hprod : (1 + qj / 5) * (1 - qj / 2) ≤ 1 - δ)
    {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r) {i' k : ℕ} (hi' : 1 ≤ i') (hik : i' ≤ k)
    (hstep : ∀ i, 2 ≤ i → i ≤ k →
      a i ^ 2 / (remA a i * γ + 1) ≤
        (1 + qj / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1))) :
    ∑ i ∈ Finset.Icc i' k, (a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') ≤
      (1 / δ) * (a i' ^ 2 / (remA a i' * γ + 1)) := by
  let c : ℕ → ℝ := fun r ↦ a r ^ 2 / (remA a r * γ + 1)
  have hc_nn : ∀ r, 0 ≤ c r := fun r ↦
    div_nonneg (sq_nonneg _) (by have := remA_nonneg ha_nn r; nlinarith)
  have hgrow : ∀ d, i' + d ≤ k → c (i' + d) ≤ (1 + qj / 5) ^ d * c i' := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := hstep (i' + d + 1) (by omega) hd
      simp only [Nat.add_sub_cancel] at h1
      have h2 := ih (by omega)
      calc
        c (i' + (d + 1)) ≤ (1 + qj / 5) * c (i' + d) := h1
        _ ≤ (1 + qj / 5) * ((1 + qj / 5) ^ d * c i') :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (1 + qj / 5) ^ (d + 1) * c i' := by rw [pow_succ', mul_assoc]
  have hprod_nn : 0 ≤ (1 + qj / 5) * (1 - qj / 2) := mul_nonneg (by linarith) (by linarith)
  have hterm : ∀ i ∈ Finset.Icc i' k,
      (a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') ≤
        c i' * (1 - δ) ^ (i - i') := fun i hi ↦ by
    have hi_ge := (Finset.mem_Icc.mp hi).1
    have hi_le := (Finset.mem_Icc.mp hi).2
    have hci : c i ≤ (1 + qj / 5) ^ (i - i') * c i' := by
      simpa only [Nat.add_sub_of_le hi_ge] using hgrow (i - i') (by omega)
    have hpow : (1 + qj / 5) ^ (i - i') * (1 - qj / 2) ^ (i - i') ≤ (1 - δ) ^ (i - i') := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hprod_nn hprod _
    calc
      (a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') =
          c i * (1 - qj / 2) ^ (i - i') := rfl
      _ ≤ ((1 + qj / 5) ^ (i - i') * c i') * (1 - qj / 2) ^ (i - i') :=
        mul_le_mul_of_nonneg_right hci (pow_nonneg (by linarith) _)
      _ = c i' * ((1 + qj / 5) ^ (i - i') * (1 - qj / 2) ^ (i - i')) := by ring
      _ ≤ c i' * (1 - δ) ^ (i - i') := mul_le_mul_of_nonneg_left hpow (hc_nn i')
  have hgeom : ∑ i ∈ Finset.Icc i' k, (1 - δ) ^ (i - i') ≤ 1 / δ := by
    have hbij : ∑ i ∈ Finset.Icc i' k, (1 - δ) ^ (i - i') =
        ∑ d ∈ Finset.range (k - i' + 1), (1 - δ) ^ d := by
      refine Finset.sum_bij (fun i _ ↦ i - i') (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        (fun d hd ↦ ⟨i' + d, ?_, by omega⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_range]; have := Finset.mem_Icc.mp hi; omega
      · have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
      · simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
    rw [hbij, geom_sum_eq (by linarith)]
    have hpow_nn : 0 ≤ (1 - δ) ^ (k - i' + 1) := pow_nonneg (by linarith) _
    have hden : (1 - δ) - 1 < 0 := by linarith
    have hrew : ((1 - δ) ^ (k - i' + 1) - 1) / ((1 - δ) - 1) =
        (1 - (1 - δ) ^ (k - i' + 1)) / δ := by
      rw [div_eq_div_iff hden.ne hδ_pos.ne']
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hδ_pos.le
  calc
    ∑ i ∈ Finset.Icc i' k, (a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') ≤
        ∑ i ∈ Finset.Icc i' k, c i' * (1 - δ) ^ (i - i') :=
      Finset.sum_le_sum hterm
    _ = c i' * ∑ i ∈ Finset.Icc i' k, (1 - δ) ^ (i - i') := (Finset.mul_sum ..).symm
    _ ≤ c i' * (1 / δ) := mul_le_mul_of_nonneg_left hgeom (hc_nn i')
    _ = (1 / δ) * c i' := by ring

/-- Auxiliary geometric step-size sum bound (`\eqref{eq:aux-sum}`, `main.tex:504–508`). -/
theorem sum_step_decay_le {γ qj : ℝ} (hγ : 0 ≤ γ) (hq_pos : 0 < qj) (hq_le : qj ≤ 1)
    {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r) {i' k : ℕ} (hi' : 1 ≤ i') (hik : i' ≤ k)
    (hstep : ∀ i, 2 ≤ i → i ≤ k →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + qj / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1))) :
    ∑ i ∈ Finset.Icc i' k, (5 * a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') ≤
      (25 / qj) * (a i' ^ 2 / (remA a i' * γ + 1)) := by
  have hδ_pos : 0 < qj / 5 := by linarith
  have hgeom := sum_step_decay_geom_le hγ hq_pos hq_le hδ_pos (by linarith : qj / 5 ≤ 1)
    (by nlinarith : (1 + qj / 5) * (1 - qj / 2) ≤ 1 - qj / 5) ha_nn hi' hik hstep
  have h5 : (1 : ℝ) / (qj / 5) = 5 / qj := by
    rw [div_eq_div_iff hδ_pos.ne' hq_pos.ne']
    ring
  rw [h5] at hgeom
  calc
    ∑ i ∈ Finset.Icc i' k, (5 * a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') =
        5 * ∑ i ∈ Finset.Icc i' k, (a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 5 * ((5 / qj) * (a i' ^ 2 / (remA a i' * γ + 1))) :=
      mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = (25 / qj) * (a i' ^ 2 / (remA a i' * γ + 1)) := by ring

/-- Sharper geometric step-size sum bound using `(1 + q_j / 5) * (1 - q_j / 2) ≤ 1 - 3 * q_j / 10`
(giving geometric factor `10 / (3 * q_j)` rather than `5 / q_j` in `sum_step_decay_le`). -/
theorem sum_step_decay_sharp_le {γ qj : ℝ} (hγ : 0 ≤ γ) (hq_pos : 0 < qj) (hq_le : qj ≤ 1)
    {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r) {i' k : ℕ} (hi' : 1 ≤ i') (hik : i' ≤ k)
    (hstep : ∀ i, 2 ≤ i → i ≤ k →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + qj / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1))) :
    ∑ i ∈ Finset.Icc i' k, (a i ^ 2 / (remA a i * γ + 1)) * (1 - qj / 2) ^ (i - i') ≤
      (10 / (3 * qj)) * (a i' ^ 2 / (remA a i' * γ + 1)) := by
  have hδ_pos : 0 < 3 * qj / 10 := by linarith
  have hden2 : 0 < 3 * qj := by linarith
  have hgeom := sum_step_decay_geom_le hγ hq_pos hq_le hδ_pos (by linarith : 3 * qj / 10 ≤ 1)
    (by nlinarith : (1 + qj / 5) * (1 - qj / 2) ≤ 1 - 3 * qj / 10) ha_nn hi' hik hstep
  have hcoef : (1 : ℝ) / (3 * qj / 10) = 10 / (3 * qj) := by
    rw [div_eq_div_iff hδ_pos.ne' hden2.ne']
    ring
  rwa [hcoef] at hgeom

private lemma sum_Icc_Icc_comm {k : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 k, ∑ i' ∈ Finset.Icc 1 i, f i i' =
      ∑ i' ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc i' k, f i i' := by
  have h1 : ∀ i ∈ Finset.Icc 1 k, ∑ i' ∈ Finset.Icc 1 i, f i i' =
      ∑ i' ∈ Finset.Icc 1 k, if i' ≤ i then f i i' else 0 := fun i hi ↦ by
    rw [← Finset.sum_filter]; congr 1; ext i'; simp only [Finset.mem_filter, Finset.mem_Icc]
    have := (Finset.mem_Icc.mp hi).2; omega
  have h2 : ∀ i' ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc i' k, f i i' =
      ∑ i ∈ Finset.Icc 1 k, if i' ≤ i then f i i' else 0 := fun i' hi' ↦ by
    rw [← Finset.sum_filter]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
    have := (Finset.mem_Icc.mp hi').1; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' hi' ↦ (h2 i' hi').symm

private lemma sum_integral_remErr_const_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) {pNorm qNorm g ψ : E → ℝ} {γ Lval : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + q j / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)))
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k,
      25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤ (remA a (i - 1) * γ + 1) / 4)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u) (x : E) :
    ∑ i ∈ Finset.Icc 1 k, ∫ ω, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' (fun _ ↦ x) i ω ∂μ ≤
      ((remA a k * γ + 1) / 4) *
        ∫ ω, pNorm (x - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ := by
  have := hs.isProbabilityMeasure
  have hpSq_int : Integrable (fun ω ↦ pNorm (x - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ :=
    int_of_histMid hs _ (fun u : HistType m k ↦ pNorm (x - padX domG Fcomp g ψ x₀ p a k u k) ^ 2)
      fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' k le_rfl ω]
  have hbase := sum_integral_remErr_le hs hsum hd hγ hx₀ hp_pos hq_pos ha0 ha_nn hex hk
    (fun i hi ↦ (ha_pos i hi).ne') (integrable_const x) hpSq_int
  have hmart0 : ∑ i ∈ Finset.Icc 1 k,
      ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, x⟫_ℝ ∂μ = 0 :=
    Finset.sum_eq_zero fun i hi ↦ integral_inner_remMartingaleInc_eq_zero hs Fcomp hsum hx₀
      hp_pos ha_nn hex (Finset.mem_Icc.mp hi).1 stronglyMeasurable_const (integrable_const x)
  rw [hmart0, add_zero] at hbase
  let D : Fin m → ℕ → ℝ := fun j i' ↦ ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
    Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ
  have hswap : ∑ i ∈ Finset.Icc 1 k, (5 * a i ^ 2 / (remA a i * γ + 1)) *
        ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 i, ((1 - q j / 2) ^ (i - i') / (p j * q j)) * D j i' =
      ∑ i' ∈ Finset.Icc 1 k, ∑ j : Fin m, (1 / (p j * q j)) * D j i' *
        ∑ i ∈ Finset.Icc i' k, (5 * a i ^ 2 / (remA a i * γ + 1)) * (1 - q j / 2) ^ (i - i') := by
    have h1 : ∀ i ∈ Finset.Icc 1 k, (5 * a i ^ 2 / (remA a i * γ + 1)) *
        ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 i, ((1 - q j / 2) ^ (i - i') / (p j * q j)) * D j i' =
        ∑ i' ∈ Finset.Icc 1 i, ∑ j : Fin m, (1 / (p j * q j)) * D j i' *
          ((5 * a i ^ 2 / (remA a i * γ + 1)) * (1 - q j / 2) ^ (i - i')) := fun i _ ↦ by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl h1, sum_Icc_Icc_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
  have hvar_le : ∑ i ∈ Finset.Icc 1 k, (5 * a i ^ 2 / (remA a i * γ + 1)) *
        ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 i, ((1 - q j / 2) ^ (i - i') / (p j * q j)) * D j i' ≤
      ∑ i' ∈ Finset.Icc 1 k, (25 * Lval ^ 2 * a i' ^ 2 / (remA a i' * γ + 1)) *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i' ω -
          remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω) ^ 2 ∂μ := by
    rw [hswap]
    refine Finset.sum_le_sum fun i' hi' ↦ ?_
    have hi'1 := (Finset.mem_Icc.mp hi').1; have hi'k := (Finset.mem_Icc.mp hi').2
    have hq_le : ∀ j, q j ≤ 1 := fun j ↦
      law_le_one ((hs.measurable_J' 0).mono (ℱ.le 1) le_rfl) (hs.law_J' 0) j
    have hstep1 : ∑ j : Fin m, (1 / (p j * q j)) * D j i' *
          ∑ i ∈ Finset.Icc i' k, (5 * a i ^ 2 / (remA a i * γ + 1)) * (1 - q j / 2) ^ (i - i') ≤
        (25 * a i' ^ 2 / (remA a i' * γ + 1)) *
          ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * D j i' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hD_nn : 0 ≤ D j i' := integral_nonneg fun _ ↦ sq_nonneg _
      have hdec := sum_step_decay_le hγ (hq_pos j) (hq_le j) ha_nn hi'1 hi'k (hstep_growth j)
      refine (mul_le_mul_of_nonneg_left hdec (mul_nonneg
        (div_nonneg zero_le_one (mul_nonneg (hp_pos j).le (hq_pos j).le)) hD_nn)).trans_eq ?_
      have hd_ne : remA a i' * γ + 1 ≠ 0 := by have := remA_nonneg ha_nn i'; nlinarith
      field_simp [(hp_pos j).ne', (hq_pos j).ne', hd_ne]
    have hD_int : ∀ j : Fin m, Integrable (fun ω ↦ (p j * q j ^ 2)⁻¹ *
        qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2) μ := fun j ↦
      int_of_histMid hs _ (fun u : HistType m i' ↦ (p j * q j ^ 2)⁻¹ *
        qNorm (Fcomp j (padX domG Fcomp g ψ x₀ p a i' u i') -
          Fcomp j (padX domG Fcomp g ψ x₀ p a i' u (i' - 1))) ^ 2)
        fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i' le_rfl ω,
          remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i' (by omega : i' - 1 ≤ i') ω]
    have hp_int : Integrable (fun ω ↦ Lval ^ 2 *
        pNorm (remX domG Fcomp g ψ x₀ p a J J' i' ω -
          remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω) ^ 2) μ :=
      int_of_histMid hs _ (fun u : HistType m i' ↦ Lval ^ 2 *
        pNorm (padX domG Fcomp g ψ x₀ p a i' u i' -
          padX domG Fcomp g ψ x₀ p a i' u (i' - 1)) ^ 2)
        fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i' le_rfl ω,
          remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i' (by omega : i' - 1 ≤ i') ω]
    have hL_le : ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * D j i' ≤ Lval ^ 2 *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i' ω -
          remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω) ^ 2 ∂μ := by
      rw [show ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * D j i' =
          ∫ ω, ∑ j : Fin m, (p j * q j ^ 2)⁻¹ *
            qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
              Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ by
        rw [integral_finsetSum Finset.univ fun j _ ↦ hD_int j]
        exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm,
        ← integral_const_mul]
      exact integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hD_int j) hp_int fun ω ↦
        (isLpqBound_iff.mp hlpq).2 _ (remX_mem_domG Fcomp hx₀ p ha_nn hex J J' i' ω) _
          (remX_mem_domG Fcomp hx₀ p ha_nn hex J J' (i' - 1) ω)
    have hcoef_nn : 0 ≤ 25 * a i' ^ 2 / (remA a i' * γ + 1) :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (by have := remA_nonneg ha_nn i'; nlinarith)
    refine hstep1.trans ((mul_le_mul_of_nonneg_left hL_le hcoef_nn).trans_eq ?_)
    ring
  have hcancel : ∑ i ∈ Finset.Icc 1 k, (25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1)) *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i ω -
          remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) ^ 2 ∂μ ≤
      ∑ i ∈ Finset.Icc 1 k, ((remA a (i - 1) * γ + 1) / 4) *
        ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i ω -
          remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) ^ 2 ∂μ :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (hstep_Lpq i hi) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

private lemma remErr_sum_const_int {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (F : E → E) (Fcomp : Fin m → E → E)
    (pNorm g ψ : E → ℝ) (γ : ℝ) (x₀ : E) (a : ℕ → ℝ) (k : ℕ) (x : E) :
    (∀ i ∈ Finset.Icc 1 k,
      Integrable (fun ω ↦ remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' (fun _ ↦ x) i ω) μ) ∧
    Integrable (fun ω ↦ ((remA a k * γ + 1) / 2) *
      pNorm (x - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ := by
  refine ⟨fun i hi ↦ int_of_histMid hs _ (fun u : HistType m k ↦
      remErrDet F pNorm γ a (padX domG Fcomp g ψ x₀ p a k u)
        (padFhat domG Fcomp g ψ x₀ p a k u) x i) fun ω ↦ ?_,
    int_of_histMid hs _ (fun u : HistType m k ↦ ((remA a k * γ + 1) / 2) *
      pNorm (x - padX domG Fcomp g ψ x₀ p a k u k) ^ 2)
      fun ω ↦ by rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' k le_rfl ω]⟩
  have hik := (Finset.mem_Icc.mp hi).2
  simp only [remErr_apply, remErrDet_apply]
  rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' k hik ω,
    remX_eq_padMid domG Fcomp g ψ x₀ p a J J' k (by omega : i - 1 ≤ k) ω,
    remFhat_eq_padMid domG Fcomp g ψ x₀ p a J J' k hik ω]

/-- **Theorem 1, Case 1 (Fixed-`x` Expected Gap Bound)** (`\label{thm:main}`,
`main.tex:415–420`). -/
theorem integral_gmviGap_remAvgX_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    {pNorm qNorm g ψ : E → ℝ} {γ Lval : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + q j / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)))
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k,
      25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤ (remA a (i - 1) * γ + 1) / 4)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {x : E} (hx : x ∈ domG) :
    ∫ ω, gmviGap F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) x ∂μ ≤
      (bregmanDivergence ψ x x₀ -
        ((remA a k * γ + 1) / 4) *
          ∫ ω, pNorm (x - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ) / remA a k := by
  have := hs.isProbabilityMeasure
  have hAk : 0 < remA a k := by
    have ha1 := ha_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
    calc
      (0 : ℝ) < a 1 := ha1
      _ = remA a 1 := by rw [remA_succ, remA_zero, zero_add]
      _ ≤ remA a k := remA_mono ha_nn hk
  have hgap_int : Integrable
      (fun ω ↦ gmviGap F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) x) μ :=
    int_of_histMid hs _ (fun u : HistType m k ↦
      gmviGap F g ((remA a k)⁻¹ • ∑ i ∈ Finset.Icc 1 k, a i • padX domG Fcomp g ψ x₀ p a k u i) x)
      fun ω ↦ by
        rw [remAvgX_apply, remAvgXDet_apply]
        congr 2; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [← remX_apply,
            remX_eq_padMid domG Fcomp g ψ x₀ p a J J' k (Finset.mem_Icc.mp hi).2 ω]
  obtain ⟨herr_int, hp_int⟩ := remErr_sum_const_int hs domG F Fcomp pNorm g ψ γ x₀ a k x
  have hpw : ∀ ω, remA a k * gmviGap F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) x ≤
      (∑ i ∈ Finset.Icc 1 k, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' (fun _ ↦ x) i ω) +
        bregmanDivergence ψ x x₀ -
        ((remA a k * γ + 1) / 2) * pNorm (x - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 :=
    fun ω ↦ by
      have h1 := gmviGap_remAvgXDet_le (Fcomp := Fcomp) hd.neg_left hmono hγ hg_sc hψ_sc hx₀
        hdiff_x₀ p ha_nn (fun r ↦ J r ω) (fun r ↦ J' r ω) hex hAk hx
      rw [le_div_iff₀ hAk] at h1
      simpa only [remAvgX_apply, remX_apply, remErr_apply, remErrDet_apply, remFhat_apply,
        mul_comm (remA a k)] using h1
  let hsum_err_int := integrable_finsetSum (Finset.Icc 1 k) herr_int
  have hmono_int := integral_mono (hgap_int.const_mul (remA a k))
    ((hsum_err_int.add (integrable_const _)).sub hp_int) hpw
  have hsub := integral_sub
    (hsum_err_int.add (integrable_const (bregmanDivergence ψ x x₀))) hp_int
  have hadd := integral_add hsum_err_int (integrable_const (bregmanDivergence ψ x x₀))
  simp only [Pi.sub_def, Pi.add_apply] at hsub hadd hmono_int
  rw [integral_const_mul, hsub, hadd, integral_finsetSum _ herr_int, integral_const,
    probReal_univ, one_smul, integral_const_mul] at hmono_int
  have herr_le := sum_integral_remErr_const_le hs hsum hd hγ hx₀ hp_pos hq_pos hlpq ha0 ha_nn hk
    ha_pos hstep_growth hstep_Lpq hex x
  rw [le_div_iff₀ hAk]; linarith

/-- **Theorem 1 Distance-to-Solution Bound** (`main.tex:425`): for any Minty GMVI solution
`xStar`, `E[pNorm (xStar - x_k)^2] ≤ 4 * D_ψ(xStar, x₀) / (A_k γ + 1)`. -/
theorem integral_pNorm_sub_remX_sq_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) {pNorm qNorm g ψ : E → ℝ} {γ Lval : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + q j / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)))
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k,
      25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤ (remA a (i - 1) * γ + 1) / 4)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {xStar : E} (hsol : IsMintyGMVISol domG F g xStar) :
    ∫ ω, pNorm (xStar - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ ≤
      4 * bregmanDivergence ψ xStar x₀ / (remA a k * γ + 1) := by
  have := hs.isProbabilityMeasure
  have hdenom : 0 < remA a k * γ + 1 := by have := remA_nonneg ha_nn k; nlinarith
  obtain ⟨herr_int, hp_int⟩ := remErr_sum_const_int hs domG F Fcomp pNorm g ψ γ x₀ a k xStar
  have hpw : ∀ ω, (0 : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 k, remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' (fun _ ↦ xStar) i ω) +
        bregmanDivergence ψ xStar x₀ -
        ((remA a k * γ + 1) / 2) * pNorm (xStar - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 :=
    fun ω ↦ by
      have hx_mem : ∀ i ≤ k,
          remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) i ∈ domG := fun i _ ↦
        (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀ (fun r ↦ J r ω) (fun r ↦ J' r ω)
          hex ha_nn i).1
      have hmin : ∀ i ∈ Finset.Icc 1 k,
          IsMinOn (remProxObj g ψ x₀
            (∑ l ∈ Finset.Icc 1 i,
              a l • remFhatDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) l)
            (remA a i)) domG
            (remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) i) := fun i hi ↦ by
        have h1 := (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀ (fun r ↦ J r ω)
          (fun r ↦ J' r ω) hex ha_nn i).2 (Finset.mem_Icc.mp hi).1
        rwa [remZDet_eq_sum] at h1
      have hlin := sum_mul_linearizedGap_le_err_sum (F := F) hd.neg_left hg_sc hψ_sc hx₀ hdiff_x₀
        ha_nn (remXDet_zero domG Fcomp g ψ x₀ p a _ _) hx_mem hmin hsol.mem
      have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, a i *
          (⟪F (remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) i),
            remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) i - xStar⟫_ℝ +
          g (remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) i) - g xStar) :=
        Finset.sum_nonneg fun i hi ↦
          mul_nonneg (ha_nn i) (hsol.ineq (hx_mem i (Finset.mem_Icc.mp hi).2))
      simpa only [remX_apply, remErr_apply, remErrDet_apply, remFhat_apply] using hnn.trans hlin
  let hsum_err_int := integrable_finsetSum (Finset.Icc 1 k) herr_int
  have hmono_int := integral_mono (integrable_const (0 : ℝ))
    ((hsum_err_int.add (integrable_const _)).sub hp_int) hpw
  have hsub := integral_sub
    (hsum_err_int.add (integrable_const (bregmanDivergence ψ xStar x₀))) hp_int
  have hadd := integral_add hsum_err_int (integrable_const (bregmanDivergence ψ xStar x₀))
  simp only [Pi.sub_def, Pi.add_apply] at hsub hadd hmono_int
  rw [integral_const, smul_eq_mul, mul_zero, hsub, hadd, integral_finsetSum _ herr_int,
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono_int
  have herr_le := sum_integral_remErr_const_le hs hsum hd hγ hx₀ hp_pos hq_pos hlpq ha0 ha_nn hk
    ha_pos hstep_growth hstep_Lpq hex xStar
  rw [le_div_iff₀ hdenom]; linarith

end Lemma3AndTheorem1Case1

section AppendixBAndNotes

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every `i ≥ 1`, `remMartingaleInc ... i` is `ℱ (i + 1)`-strongly measurable, integrable,
in `L^2(μ)`, and conditionally mean-zero given `ℱ i`. -/
theorem remMartingaleInc_isMartingaleStep [CompleteSpace E]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    {g ψ : E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ domG) (hp_pos : ∀ j, 0 < p j)
    {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {i : ℕ} (hi : 1 ≤ i) :
    StronglyMeasurable[ℱ (i + 1)] (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i) ∧
      Integrable (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i) μ ∧
      MemLp (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i) 2 μ ∧
      μ[remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i | ℱ i] =ᵐ[μ] 0 := by
  have := hs.isProbabilityMeasure
  obtain ⟨fm, hfm⟩ := remMartingaleInc_factor domG F Fcomp g ψ x₀ p a J J' hi
  refine ⟨(sm_histMid hs fm hfm).mono (hs.plus_le i), int_of_histMid hs _ fm hfm,
    memLp_histMid hs fm hfm, ?_⟩
  have hne : i ≠ 0 := by omega
  let base : Ω → E := fun ω ↦ remCenteredSample F Fcomp p
    (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
    (fun r ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) r ω) (J i ω)
  have heq : remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i = a (i - 1) • base :=
    funext fun ω ↦ by simp only [base, remMartingaleInc_apply, hne, ↓reduceIte, Pi.smul_apply]
  have hJ_meas : Measurable[mΩ] (J i) := (hs.measurable_J i).mono (ℱp.le i) le_rfl
  have hce0 := condExp_remCenteredSample_eq_zero (m' := ℱ i) (m₀ := mΩ) (ℱ.le i)
    hJ_meas (hs.indep_J i) hp_pos (hs.law_J i) hsum
    (fun ω ↦ remX_mem_domG Fcomp hx₀ p ha_nn hex J J' (i - 1) ω)
    (fun j ↦ sm_preStep hs domG Fcomp g ψ x₀ a hi (fun u ft ↦ remCenteredSample F Fcomp p u ft j))
    (fun j ↦ int_preStep hs domG Fcomp g ψ x₀ a hi
      (fun u ft ↦ remCenteredSample F Fcomp p u ft j))
  rw [heq]
  filter_upwards [condExp_smul (a (i - 1)) base (ℱ i), hce0] with ω hsm h0
  simp only [Pi.smul_apply, Pi.zero_apply] at hsm h0 ⊢
  rw [hsm, h0, smul_zero]

/-- **Appendix B Bregman–Martingale Bound for `remMartingaleInc`**
(`\label{lemma:variance-bregman}`, corrected to the dual norm `qNorm`): bounds
`E[∑_{i=1}^K ⟪u_i, x⟫]` via any adapted ghost sequence `w` starting at `w 1 = x₀`. -/
theorem integral_sum_inner_remMartingaleInc_le [CompleteSpace E]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    {pNorm qNorm g ψ : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    {x₀ : E} (hx₀ : x₀ ∈ domG) (hp_pos : ∀ j, 0 < p j)
    {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {η : ℝ} (hη : 0 < η) (w : ℕ → Ω → E) (x : Ω → E) (K : ℕ)
    (hw1 : ∀ ω, w 1 ω = x₀)
    (hw_meas : ∀ k ∈ Finset.Icc 1 K, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k ∈ Finset.Icc 1 K, MemLp (w k) 2 μ)
    (hx_mem : ∀ ω, x ω ∈ domG) (hx_int : Integrable x μ)
    (hw_mem : ∀ k, 1 ≤ k → k ≤ K + 1 → ∀ ω, w k ω ∈ domG)
    (hw_diff : ∀ k, 1 ≤ k → k ≤ K + 1 → ∀ ω, DifferentiableAt ℝ ψ (w k ω))
    (hw_min : ∀ k ∈ Finset.Icc 1 K, ∀ ω,
      IsMinOn (Optimization.bregmanProxObj ψ
        (innerSL ℝ (-η • remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k ω)) 1 (w k ω))
        domG (w (k + 1) ω))
    (hint_D : Integrable (fun ω ↦ bregmanDivergence ψ (x ω) x₀) μ) :
    ∫ ω, (∑ k ∈ Finset.Icc 1 K,
        ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k ω, x ω⟫_ℝ) ∂μ ≤
      η⁻¹ * ∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ +
        (η / 2) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, qNorm (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ := by
  have := hs.isProbabilityMeasure
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      StronglyMeasurable[ℱ (k + 1)] (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k) ∧
        Integrable (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k) μ ∧
        MemLp (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k) 2 μ ∧
        μ[remMartingaleInc domG F Fcomp g ψ x₀ p a J J' k | ℱ k] =ᵐ[μ] 0 := fun k hk ↦
    remMartingaleInc_isMartingaleStep hs hsum hx₀ hp_pos ha_nn hex (Finset.mem_Icc.mp hk).1
  refine Optimization.integral_sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq
    hd hψ_sc hη (remMartingaleInc domG F Fcomp g ψ x₀ p a J J') w x₀ x K
    (fun k hk ↦ (hstep k hk).1) (fun k hk ↦ (hstep k hk).2.1) (fun k hk ↦ (hstep k hk).2.2.1)
    (fun k hk ↦ (hstep k hk).2.2.2) hw1 hw_meas hw_L2 hx_mem hw_mem hw_diff hw_min
    (fun k hk ↦ ?_) hint_D (fun k hk ↦ ?_)
  · obtain ⟨fm, hfm⟩ := remMartingaleInc_factor domG F Fcomp g ψ x₀ p a J J'
      (Finset.mem_Icc.mp hk).1
    exact int_inner_histMid hs _ x fm hfm hx_int
  · obtain ⟨fm, hfm⟩ := remMartingaleInc_factor domG F Fcomp g ψ x₀ p a J J'
      (Finset.mem_Icc.mp hk).1
    exact int_of_histMid hs _ (fun u ↦ qNorm (fm u) ^ 2) fun ω ↦ by rw [hfm ω]

private noncomputable def scale2 (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun z ↦ !₂[a * z 0, b * z 1]
     map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring } :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap

private lemma isDualNormPair_scale2 {a b a' b' : ℝ} (ha : a * a' = 1) (hb : b * b' = 1) :
    TauCeti.IsDualNormPair (fun z ↦ ‖scale2 a b z‖) (fun v ↦ ‖scale2 a' b' v‖) := by
  have hinner : ∀ u w : EuclideanSpace ℝ (Fin 2), ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := fun u w ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  have hTS : ∀ c d c' d' : ℝ, c * c' = 1 → d * d' = 1 →
      ∀ x v, ⟪scale2 c d x, scale2 c' d' v⟫_ℝ = ⟪x, v⟫_ℝ := fun c d c' d' hc hd x v ↦ by
    rw [hinner, hinner]
    simp only [scale2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (c * x 0) * (c' * v 0) + (d * x 1) * (d' * v 1)
        = (c * c') * (x 0 * v 0) + (d * d') * (x 1 * v 1) := by ring
      _ = x 0 * v 0 + x 1 * v 1 := by rw [hc, hd, one_mul, one_mul]
  have hcomp : ∀ c d c' d' : ℝ, c' * c = 1 → d' * d = 1 →
      ∀ z, scale2 c' d' (scale2 c d z) = z := fun c d c' d' hc hd z ↦ by
    ext i; fin_cases i <;> simp [scale2, LinearMap.coe_toContinuousLinearMap', ← mul_assoc, hc, hd]
  have hatt : ∀ (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ x v, ⟪A x, B v⟫_ℝ = ⟪x, v⟫_ℝ) → (∀ z, B (A z) = z) →
      ∀ x, ∃ v, ‖B v‖ ≤ 1 ∧ ⟪x, v⟫_ℝ = ‖A x‖ := fun A B hAB hBA x ↦ by
    by_cases hx : A x = 0
    · exact ⟨0, by simp, by simp [hx]⟩
    · have hpos : 0 < ‖A x‖ := norm_pos_iff.mpr hx
      refine ⟨‖A x‖⁻¹ • A (A x), ?_, ?_⟩
      · rw [map_smul, hBA, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      · rw [← hAB, map_smul, hBA, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
  refine TauCeti.IsDualNormPair.of_exists_dual_eq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun c x ↦ by rw [map_smul, norm_smul, Real.norm_eq_abs])
    (fun c v ↦ by rw [map_smul, norm_smul, Real.norm_eq_abs])
    (fun x v ↦ by rw [← hTS _ _ _ _ ha hb x v]; exact real_inner_le_norm _ _)
    (hatt _ _ (hTS _ _ _ _ ha hb) (hcomp _ _ _ _ (by linarith) (by linarith))) fun v ↦ ?_
  obtain ⟨x, hx, heq⟩ := hatt _ _
    (fun x y ↦ by rw [real_inner_comm, hTS _ _ _ _ ha hb, real_inner_comm])
    (hcomp _ _ _ _ ha hb) v
  exact ⟨x, hx, by rwa [real_inner_comm]⟩

/-- **Discrepancy counterexample for Appendix B (`main.tex:981`)**: the stated bound with the
ambient Euclidean norm `‖u_k‖₂²` fails for smooth non-Euclidean `1`-strongly convex `ψ`. -/
theorem exists_variance_bregman_l2_counterexample :
    ∃ (pNorm qNorm ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (x : Bool → EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsDualNormPair pNorm qNorm ∧
      TauCeti.IsStronglyConvexWrt Set.univ pNorm 1 ψ ∧
      Differentiable ℝ ψ ∧
      ((1 / 2 : ℝ) • u 0 true + (1 / 2 : ℝ) • u 0 false = 0) ∧
      ((1 / 2 : ℝ) * ⟪u 0 true, x true⟫_ℝ + (1 / 2 : ℝ) * ⟪u 0 false, x false⟫_ℝ >
        ((1 / 2 : ℝ) * bregmanDivergence ψ (x true) 0 +
          (1 / 2 : ℝ) * bregmanDivergence ψ (x false) 0) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖u 0 true‖ ^ 2 + (1 / 2 : ℝ) * ‖u 0 false‖ ^ 2)) := by
  let T := scale2 (Real.sqrt (1 / 10)) (Real.sqrt (9 / 10))
  have ha1 : Real.sqrt (1 / 10) * Real.sqrt 10 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hb1 : Real.sqrt (9 / 10) * Real.sqrt (10 / 9) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  let pNorm : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖T z‖
  let qNorm : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖scale2 (Real.sqrt 10) (Real.sqrt (10 / 9)) v‖
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖T z‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let u : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ b ↦ if b then e₀ else -e₀
  let x : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then (10 : ℝ) • e₀ else (-10 : ℝ) • e₀
  refine ⟨pNorm, qNorm, ψ, u, x, isDualNormPair_scale2 ha1 hb1, ?_, ?_, ?_, ?_⟩
  · have hsc := (TauCeti.isStronglyConvexWrt_norm_iff.mpr
      (Optimization.strongConvexOn_half_norm_sq convex_univ)).comp_linearMap T.toLinearMap
    rwa [Set.preimage_univ] at hsc
  · exact fun z ↦ ((hasFDerivAt_half_norm_sq (T z)).comp z T.hasFDerivAt).differentiableAt
  · simp [u, smul_neg]
  · have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) = (innerSL ℝ (T 0)).comp T := by
      ext v; simp
    have hT0 : HasFDerivAt ψ (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
      rw [h0]; exact (hasFDerivAt_half_norm_sq (T 0)).comp 0 T.hasFDerivAt
    have he0_norm : ‖e₀‖ ^ 2 = 1 := by
      simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hTe0_norm : ‖T e₀‖ ^ 2 = 1 / 10 := by
      simp only [T, scale2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.sq_sqrt (by norm_num)
    have hscale : ∀ r : ℝ, ‖T (r • e₀)‖ ^ 2 = r ^ 2 * (1 / 10) := fun r ↦ by
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hTe0_norm]
    have hD : ∀ b : Bool, bregmanDivergence ψ (x b) 0 = 5 := fun b ↦ by
      rw [hT0.bregmanDivergence_eq, zero_apply, sub_zero]
      dsimp only [ψ, x]
      rw [map_zero, norm_zero]
      split_ifs <;> rw [hscale] <;> norm_num
    have hinner_ux : ⟪u 0 true, x true⟫_ℝ = 10 ∧ ⟪u 0 false, x false⟫_ℝ = 10 := by
      simp [u, x, inner_smul_right, inner_neg_left, he0_norm]
    have hu_norm : ‖u 0 true‖ ^ 2 = 1 ∧ ‖u 0 false‖ ^ 2 = 1 := by
      simp [u, he0_norm]
    rw [hD true, hD false, hinner_ux.1, hinner_ux.2, hu_norm.1, hu_norm.2]
    norm_num

private def l1Norm3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := |x 0| + |x 1| + |x 2|

private def linfNorm3 (v : EuclideanSpace ℝ (Fin 3)) : ℝ := max |v 0| (max |v 1| |v 2|)

private lemma isDualNormPair_l1_linf3 : TauCeti.IsDualNormPair l1Norm3 linfNorm3 := by
  have hp0 : ∀ x, 0 ≤ l1Norm3 x := fun _ ↦ by dsimp only [l1Norm3]; positivity
  have hq0 : ∀ v, 0 ≤ linfNorm3 v := fun _ ↦ le_max_of_le_left (abs_nonneg _)
  have hsp : ∀ c x, l1Norm3 (c • x) = |c| * l1Norm3 x := fun c x ↦ by
    simp only [l1Norm3, PiLp.smul_apply, smul_eq_mul, abs_mul]; ring
  have hsq : ∀ c v, linfNorm3 (c • v) = |c| * linfNorm3 v := fun c v ↦ by
    simp only [linfNorm3, PiLp.smul_apply, smul_eq_mul, abs_mul,
      mul_max_of_nonneg _ _ (abs_nonneg c)]
  have hinner3 : ∀ x v : EuclideanSpace ℝ (Fin 3),
      ⟪x, v⟫_ℝ = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := fun x v ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
  have hhold : ∀ x v, ⟪x, v⟫_ℝ ≤ l1Norm3 x * linfNorm3 v := fun x v ↦ by
    rw [hinner3, l1Norm3, linfNorm3]
    have h0 : x 0 * v 0 ≤ |x 0| * max |v 0| (max |v 1| |v 2|) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    have h1 : x 1 * v 1 ≤ |x 1| * max |v 0| (max |v 1| |v 2|) :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (abs_nonneg _))
    have h2 : x 2 * v 2 ≤ |x 2| * max |v 0| (max |v 1| |v 2|) :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) (abs_nonneg _))
    linarith
  refine TauCeti.IsDualNormPair.of_exists_dual_eq hp0 hq0 hsp hsq hhold (fun x ↦ ?_) (fun v ↦ ?_)
  · let s : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
    have hs_abs : ∀ t, |s t| = 1 := fun t ↦ by dsimp only [s]; split_ifs <;> norm_num
    have hs_mul : ∀ t, t * s t = |t| := fun t ↦ by
      dsimp only [s]; split_ifs with ht
      · rw [mul_one, abs_of_nonneg ht]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge ht)]
    refine ⟨!₂[s (x 0), s (x 1), s (x 2)], ?_, ?_⟩
    · simp [linfNorm3, hs_abs]
    · rw [hinner3]; simp [l1Norm3, hs_mul]
  · let s : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
    have hs_abs : ∀ t, |s t| = 1 := fun t ↦ by dsimp only [s]; split_ifs <;> norm_num
    have hs_mul : ∀ t, s t * t = |t| := fun t ↦ by
      dsimp only [s]; split_ifs with ht
      · rw [one_mul, abs_of_nonneg ht]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ht)]
    by_cases h0 : max |v 1| |v 2| ≤ |v 0|
    · refine ⟨!₂[s (v 0), 0, 0], ?_, ?_⟩
      · simp [l1Norm3, hs_abs]
      · rw [hinner3]; simp [linfNorm3, hs_mul, max_eq_left h0]
    · by_cases h1 : |v 2| ≤ |v 1|
      · refine ⟨!₂[0, s (v 1), 0], ?_, ?_⟩
        · simp [l1Norm3, hs_abs]
        · have hv1 : max |v 1| |v 2| = |v 1| := max_eq_left h1
          have hv0 : |v 0| ≤ |v 1| := by linarith [lt_of_not_ge h0]
          rw [hinner3]; simp [linfNorm3, hs_mul, hv1, hv0]
      · refine ⟨!₂[0, 0, s (v 2)], ?_, ?_⟩
        · simp [l1Norm3, hs_abs]
        · have hv2 : max |v 1| |v 2| = |v 2| := max_eq_right (lt_of_not_ge h1).le
          have hv0 : |v 0| ≤ |v 2| := by linarith [lt_of_not_ge h0]
          rw [hinner3]; simp [linfNorm3, hs_mul, hv2, hv0]

/-- **Discrepancy counterexample for general-norm variance vs. second moment**
(`main.tex:472, 477`): for `(ℓ₁, ℓ_∞)` on `ℝ³` and the uniform distribution on
`{(-1, 1, 1), (1, -1, 1), (1, 1, -1)}`, `E[‖Z‖_∞²] = 1 < 16 / 9 = E[‖Z - E[Z]‖_∞²]`. -/
theorem exists_dualNorm_variance_gt_second_moment :
    ∃ (pNorm qNorm : EuclideanSpace ℝ (Fin 3) → ℝ)
      (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ)
      (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      TauCeti.IsDualNormPair pNorm qNorm ∧
      ∫ j, qNorm (Z j) ^ 2 ∂μ < ∫ j, qNorm (Z j - ∫ k, Z k ∂μ) ^ 2 ∂μ := by
  let μ : Measure (Fin 3) := (PMF.ofFintype (fun _ : Fin 3 ↦ (3 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num [ENNReal.mul_inv_cancel])).toMeasure
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let Z : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![!₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1]]
  have hmass : ∀ j : Fin 3, μ.real {j} = 1 / 3 := fun j ↦ by
    simp [μ, Measure.real, PMF.toMeasure_ofFintype_apply _ _ (measurableSet_singleton j)]
  have hint_mean : ∫ k, Z k ∂μ = !₂[(1 / 3 : ℝ), 1 / 3, 1 / 3] := by
    rw [integral_fintype Integrable.of_finite]
    ext i
    simp only [Fin.sum_univ_three, hmass, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z]
    fin_cases i <;> norm_num
  have h1 : ∫ j, linfNorm3 (Z j) ^ 2 ∂μ = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_three, hmass, smul_eq_mul, Z, linfNorm3]
    norm_num
  have h2 : ∫ j, linfNorm3 (Z j - ∫ k, Z k ∂μ) ^ 2 ∂μ = 16 / 9 := by
    rw [hint_mean, integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_three, hmass, smul_eq_mul, Z, linfNorm3, PiLp.sub_apply]
    norm_num
  refine ⟨l1Norm3, linfNorm3, μ, hprob, Z, isDualNormPair_l1_linf3, ?_⟩
  rw [h1, h2]; norm_num

end AppendixBAndNotes

end Papers.arxiv_2411_00979
