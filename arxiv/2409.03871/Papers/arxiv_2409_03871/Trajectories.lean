module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2409_03871.Defs

/-!
# Global Carathéodory Trajectories and Threshold Frequency Parameters

Constructs global Carathéodory trajectories $x_\omega(t; t_0, x_0)$ and $\bar{x}(t; t_0, x_0)$ on
$\mathbb{R}$ for the input-affine system `(S)` and the associated Lie-bracket system `(LBS)`,
proves existence, uniqueness, equilibrium invariance, and flow cocycle properties, and defines the
exponent aggregations $p', p'', p''', p^\star$ and threshold frequency $\omega^\star$ for
`arXiv:2409.03871v1`.

## Main declarations

* `Papers.arxiv_2409_03871.IsGlobalTrajectory`, `Papers.arxiv_2409_03871.esTrajectory`,
  `Papers.arxiv_2409_03871.lbsTrajectory`: global Carathéodory trajectories on $\mathbb{R}$.
* `Papers.arxiv_2409_03871.existsUnique_esTrajectory`,
  `Papers.arxiv_2409_03871.existsUnique_lbsTrajectory`: global existence and uniqueness under
  `AssumptionUi`, `AssumptionFi`, and `AssumptionPi`.
* `Papers.arxiv_2409_03871.pPrime`, `Papers.arxiv_2409_03871.pDoublePrime`,
  `Papers.arxiv_2409_03871.pTriplePrime`, `Papers.arxiv_2409_03871.pStar`,
  `Papers.arxiv_2409_03871.omegaStar`, `Papers.arxiv_2409_03871.omegaStarVerbatim`: exponent
  aggregations and threshold frequencies.

## Source correspondence

* `src/sections/problem-statement/es-lbs.tex`:
  `\label{eqn:es-system}`, `\label{eqn:lbs}`.
* `src/lemmata/trajectory-approximation.tex`:
  `\label{eqn:def:p:1}`–`\label{eqn:def:p:3}`,
  `\label{eqn:def:omega-star}`.

## Formalization Notes

* In `\label{eqn:def:omega-star}`, the stated threshold formula uses $L^2$ without $L \ge 1$,
  $\bar{\Lambda}/D$ in place of $(\bar{\Lambda} + D)/D$, and $9 t_f$ in place of $10 t_f$ when
  $\mathcal{P}_1 \neq \emptyset$. Both `omegaStarVerbatim` and `omegaStar` are provided; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators NNReal Topology

noncomputable section

/-! ### 1. Global Carathéodory trajectories on `ℝ` -/

/-- Global Carathéodory trajectory predicate on `ℝ`: `γ` is continuous, `s ↦ F s (γ s)` is
interval-integrable on every compact interval, and `γ t = x₀ + ∫ s in t₀..t, F s (γ s)` for all
`t ∈ ℝ`. -/
def IsGlobalTrajectory {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Continuous γ ∧
    (∀ a b : ℝ, IntervalIntegrable (fun s ↦ F s (γ s)) volume a b) ∧
    ∀ t : ℝ, γ t = x₀ + ∫ s in t₀..t, F s (γ s)

theorem isGlobalTrajectory_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsGlobalTrajectory F t₀ x₀ γ =
      (Continuous γ ∧
        (∀ a b : ℝ, IntervalIntegrable (fun s ↦ F s (γ s)) volume a b) ∧
        ∀ t : ℝ, γ t = x₀ + ∫ s in t₀..t, F s (γ s)) := rfl

private lemma isCaratheodoryLipschitzOn_of_global {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hK : 0 ≤ K) (hmeas : ∀ x, Measurable (fun t ↦ F t x))
    (hzero : ∀ t, F t 0 = 0)
    (hlip : ∀ t x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    {a b : ℝ} (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn F a b (fun _ ↦ K) := by
  refine ⟨hab, integrableOn_const measure_Icc_lt_top.ne, Eventually.of_forall fun _ ↦ hK,
    fun x ↦ (hmeas x).aestronglyMeasurable, ?_, Eventually.of_forall hlip⟩
  simp [hzero]

/-- Existence and uniqueness of a global Carathéodory trajectory on `ℝ` for any time-measurable,
origin-preserving, uniformly globally Lipschitz vector field. -/
theorem existsUnique_isGlobalTrajectory {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hK : 0 ≤ K) (hmeas : ∀ x, Measurable (fun t ↦ F t x))
    (hzero : ∀ t, F t 0 = 0)
    (hlip : ∀ t x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalTrajectory F t₀ x₀ γ := by
  have hCL : ∀ {a b : ℝ}, a ≤ b → ODE.IsCaratheodoryLipschitzOn F a b (fun _ ↦ K) :=
    fun hab ↦ isCaratheodoryLipschitzOn_of_global hK hmeas hzero hlip hab
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if ht : t₀ ≤ t then (hCL ht).forwardSol x₀ t else (hCL (le_of_not_ge ht)).backwardSol x₀ t
  have hγ_fwd : ∀ {b : ℝ} (hb : t₀ ≤ b) {t : ℝ}, t ∈ Icc t₀ b →
      γ t = (hCL hb).forwardSol x₀ t := by
    intro b hb t ht
    have h1 : t₀ ≤ t := ht.1
    have hγt : γ t = (hCL h1).forwardSol x₀ t := dite_eq_left_of_eq_true (eq_true h1)
    rw [hγt]
    have heq := (hCL h1).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hCL hb).continuousOn_forwardSol x₀ |>.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hCL hb).forwardSol_eq_add_intervalIntegral x₀ s ⟨hs.1, hs.2.trans ht.2⟩)
    exact (heq (right_mem_Icc.mpr h1)).symm
  have hγ_bwd : ∀ {a : ℝ} (ha : a ≤ t₀) {t : ℝ}, t ∈ Icc a t₀ →
      γ t = (hCL ha).backwardSol x₀ t := by
    intro a ha t ht
    by_cases h1 : t₀ ≤ t
    · have hteq : t = t₀ := le_antisymm ht.2 h1
      subst hteq
      have hγ0 : γ t = (hCL le_rfl).forwardSol x₀ t := dite_eq_left_of_eq_true (eq_true le_rfl)
      rw [hγ0, (hCL le_rfl).forwardSol_initial x₀, (hCL ha).backwardSol_terminal x₀]
    · have hγt : γ t = (hCL (le_of_not_ge h1)).backwardSol x₀ t :=
        dite_eq_right_of_eq_false (eq_false h1)
      rw [hγt]
      have ht' : t ≤ t₀ := ht.2
      have heq := (hCL ht').eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((hCL ha).continuousOn_backwardSol x₀ |>.mono (Icc_subset_Icc_left ht.1))
        (fun s hs ↦ (hCL ha).backwardSol_eq_sub_intervalIntegral x₀ s ⟨ht.1.trans hs.1, hs.2⟩)
      exact (heq (left_mem_Icc.mpr ht')).symm
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t
    set M : ℝ := max (|t| + 1) (|t₀| + 1)
    have ht0_mem : t₀ ∈ Icc (-M) M :=
      ⟨by linarith [neg_abs_le t₀, le_max_right (|t| + 1) (|t₀| + 1)],
        by linarith [le_abs_self t₀, le_max_right (|t| + 1) (|t₀| + 1)]⟩
    have hcont_left : ContinuousOn γ (Icc (-M) t₀) :=
      ((hCL ht0_mem.1).continuousOn_backwardSol x₀).congr fun s hs ↦ hγ_bwd ht0_mem.1 hs
    have hcont_right : ContinuousOn γ (Icc t₀ M) :=
      ((hCL ht0_mem.2).continuousOn_forwardSol x₀).congr fun s hs ↦ hγ_fwd ht0_mem.2 hs
    have hcont_Icc : ContinuousOn γ (Icc (-M) M) := by
      rw [(Icc_union_Icc_eq_Icc ht0_mem.1 ht0_mem.2).symm]
      exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
    exact hcont_Icc.continuousAt (Icc_mem_nhds
      (by linarith [neg_abs_le t, le_max_left (|t| + 1) (|t₀| + 1)])
      (by linarith [le_abs_self t, le_max_left (|t| + 1) (|t₀| + 1)]))
  have hγ_int : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ F s (γ s)) volume a b := by
    intro a b
    rcases le_total a b with hab | hba
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hCL hab).integrableOn_comp hγ_cont.continuousOn)
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
        ((hCL hba).integrableOn_comp hγ_cont.continuousOn)).symm
  have hγ_eq : ∀ t : ℝ, γ t = x₀ + ∫ s in t₀..t, F s (γ s) := by
    intro t
    by_cases ht : t₀ ≤ t
    · have hcongr : EqOn (fun s ↦ F s (γ s)) (fun s ↦ F s ((hCL ht).forwardSol x₀ s))
          (uIcc t₀ t) := by
        rw [uIcc_of_le ht]
        exact fun s hs ↦ congrArg (F s) (hγ_fwd ht hs)
      rw [hγ_fwd ht (right_mem_Icc.mpr ht),
        (hCL ht).forwardSol_eq_add_intervalIntegral x₀ t (right_mem_Icc.mpr ht),
        intervalIntegral.integral_congr hcongr]
    · have ht' : t ≤ t₀ := le_of_not_ge ht
      have hcongr : EqOn (fun s ↦ F s (γ s)) (fun s ↦ F s ((hCL ht').backwardSol x₀ s))
          (uIcc t t₀) := by
        rw [uIcc_of_le ht']
        exact fun s hs ↦ congrArg (F s) (hγ_bwd ht' hs)
      have h1 : γ t = x₀ - ∫ s in t..t₀, F s ((hCL ht').backwardSol x₀ s) := by
        rw [hγ_bwd ht' (left_mem_Icc.mpr ht'),
          (hCL ht').backwardSol_eq_sub_intervalIntegral x₀ t (left_mem_Icc.mpr ht')]
      have h2 : (∫ s in t..t₀, F s ((hCL ht').backwardSol x₀ s)) =
          ∫ s in t..t₀, F s (γ s) :=
        (intervalIntegral.integral_congr hcongr).symm
      rw [h1, h2, intervalIntegral.integral_symm t₀ t, sub_neg_eq_add]
  refine ⟨γ, ⟨hγ_cont, hγ_int, hγ_eq⟩, fun η ⟨hη_cont, _, hη_eq⟩ ↦ ?_⟩
  funext t
  by_cases ht : t₀ ≤ t
  · have heq := (hCL ht).eqOn_forwardSol_of_eq_add_intervalIntegral hη_cont.continuousOn
      (fun s _ ↦ hη_eq s)
    rw [heq (right_mem_Icc.mpr ht), hγ_fwd ht (right_mem_Icc.mpr ht)]
  · have ht' : t ≤ t₀ := le_of_not_ge ht
    have hη_sub : ∀ s ∈ Icc t t₀, η s = x₀ - ∫ τ in s..t₀, F τ (η τ) := by
      intro s _
      rw [hη_eq s, intervalIntegral.integral_symm s t₀, ← sub_eq_add_neg]
    have heq := (hCL ht').eqOn_backwardSol_of_eq_sub_intervalIntegral hη_cont.continuousOn hη_sub
    rw [heq (left_mem_Icc.mpr ht'), hγ_bwd ht' (left_mem_Icc.mpr ht')]

/-- Trajectory $x_\omega(t; t_0, x_0)$ of the input-affine system `(S)` through $x(t_0) = x_0$. -/
def esTrajectory {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ → EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (IsGlobalTrajectory (esVectorField f u p ω) t₀ x₀)

/-- Trajectory $\bar{x}(t; t_0, x_0)$ of the Lie-bracket system `(LBS)` through
$\bar{x}(t_0) = x_0$. -/
def lbsTrajectory {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ → EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (IsGlobalTrajectory (lbsVectorField f u p) t₀ x₀)

theorem existsUnique_esTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalTrajectory (esVectorField f u p ω) t₀ x₀ γ := by
  obtain ⟨L, hfL⟩ := hf
  set K : ℝ := L * (1 + ∑ i : Fin l, ω ^ p i)
  have hK : 0 ≤ K := mul_nonneg hfL.L_pos.le
    (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hω _).le))
  refine existsUnique_isGlobalTrajectory hK ?_ ?_ ?_ t₀ x₀
  · intro x
    refine (hfL.cont_f 0 x).measurable.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (measurable_const.mul ((hu.measurable i).comp (measurable_const_mul ω))).smul
      (hfL.cont_f i.succ x).measurable
  · intro t
    rw [esVectorField_def, hfL.zero_f 0 t, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hfL.zero_f i.succ t, smul_zero]
  · intro t x y
    rw [esVectorField_def, esVectorField_def, add_sub_add_comm, ← Finset.sum_sub_distrib]
    calc ‖(f 0 t x - f 0 t y) +
            ∑ i : Fin l, ((ω ^ p i * u i (ω * t)) • f i.succ t x -
              (ω ^ p i * u i (ω * t)) • f i.succ t y)‖
      _ ≤ ‖f 0 t x - f 0 t y‖ +
            ‖∑ i : Fin l, ((ω ^ p i * u i (ω * t)) • f i.succ t x -
              (ω ^ p i * u i (ω * t)) • f i.succ t y)‖ := norm_add_le _ _
      _ ≤ ‖f 0 t x - f 0 t y‖ +
            ∑ i : Fin l, ‖(ω ^ p i * u i (ω * t)) • (f i.succ t x - f i.succ t y)‖ := by
          gcongr
          simpa [smul_sub] using norm_sum_le Finset.univ
            (fun i : Fin l ↦ (ω ^ p i * u i (ω * t)) • (f i.succ t x - f i.succ t y))
      _ ≤ L * ‖x - y‖ + ∑ i : Fin l, ω ^ p i * (L * ‖x - y‖) := by
          gcongr with i
          · exact hfL.lip_f 0 t x y
          · rw [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hω _)]
            calc ω ^ p i * |u i (ω * t)| * ‖f i.succ t x - f i.succ t y‖
              _ ≤ ω ^ p i * 1 * (L * ‖x - y‖) := by
                  gcongr
                  · exact hu.abs_le_one i (ω * t)
                  · exact hfL.lip_f i.succ t x y
              _ = ω ^ p i * (L * ‖x - y‖) := by ring
      _ = K * ‖x - y‖ := by
          rw [← Finset.sum_mul]
          dsimp [K]; ring

theorem isGlobalTrajectory_esTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsGlobalTrajectory (esVectorField f u p ω) t₀ x₀ (esTrajectory f u p ω t₀ x₀) :=
  Classical.epsilon_spec (existsUnique_esTrajectory p hu hf hω t₀ x₀).exists

theorem continuous_esTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (esTrajectory f u p ω t₀ x₀) :=
  (isGlobalTrajectory_esTrajectory p hu hf hω t₀ x₀).1

theorem esTrajectory_eq_add_intervalIntegral {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    esTrajectory f u p ω t₀ x₀ t =
      x₀ + ∫ s in t₀..t, esVectorField f u p ω s (esTrajectory f u p ω t₀ x₀ s) :=
  (isGlobalTrajectory_esTrajectory p hu hf hω t₀ x₀).2.2 t

theorem esTrajectory_sub_esTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    esTrajectory f u p ω t₀ x₀ te - esTrajectory f u p ω t₀ x₀ ts =
      ∫ s in ts..te, esVectorField f u p ω s (esTrajectory f u p ω t₀ x₀ s) := by
  have h := isGlobalTrajectory_esTrajectory p hu hf hω t₀ x₀
  rw [h.2.2 te, h.2.2 ts, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (h.2.1 t₀ ts) (h.2.1 ts te)]
  abel

theorem eq_esTrajectory_of_isGlobalTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsGlobalTrajectory (esVectorField f u p ω) t₀ x₀ γ) :
    γ = esTrajectory f u p ω t₀ x₀ :=
  (existsUnique_esTrajectory p hu hf hω t₀ x₀).unique hγ
    (isGlobalTrajectory_esTrajectory p hu hf hω t₀ x₀)

theorem esTrajectory_init {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    esTrajectory f u p ω t₀ x₀ t₀ = x₀ := by
  simpa using (isGlobalTrajectory_esTrajectory p hu hf hω t₀ x₀).2.2 t₀

theorem esTrajectory_zero {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω) (t₀ t : ℝ) :
    esTrajectory f u p ω t₀ 0 t = 0 := by
  obtain ⟨L, hfL⟩ := hf
  have h0_field : ∀ s, esVectorField f u p ω s 0 = 0 := fun s ↦ by
    rw [esVectorField_def, hfL.zero_f 0 s, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hfL.zero_f i.succ s, smul_zero]
  have h0 : IsGlobalTrajectory (esVectorField f u p ω) t₀ 0 (fun _ ↦ 0) :=
    ⟨continuous_const, fun a b ↦ by simp_rw [h0_field]; exact intervalIntegrable_const,
      fun s ↦ by simp_rw [h0_field]; simp⟩
  exact congrFun (eq_esTrajectory_of_isGlobalTrajectory p hu ⟨L, hfL⟩ hω h0).symm t

theorem esTrajectory_trans {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (t₀ t₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    esTrajectory f u p ω t₁ (esTrajectory f u p ω t₀ x₀ t₁) t =
      esTrajectory f u p ω t₀ x₀ t := by
  have h0 := isGlobalTrajectory_esTrajectory p hu hf hω t₀ x₀
  have h1 : IsGlobalTrajectory (esVectorField f u p ω) t₁
      (esTrajectory f u p ω t₀ x₀ t₁) (esTrajectory f u p ω t₀ x₀) := by
    refine ⟨h0.1, h0.2.1, fun s ↦ ?_⟩
    rw [h0.2.2 s, h0.2.2 t₁, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (h0.2.1 t₀ t₁) (h0.2.1 t₁ s)]
  exact congrFun (eq_esTrajectory_of_isGlobalTrajectory p hu hf hω h1).symm t

theorem existsUnique_lbsTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalTrajectory (lbsVectorField f u p) t₀ x₀ γ := by
  obtain ⟨L, hfL⟩ := hf
  have hterm_cont : ∀ ij ∈ upperPairs l, ∀ x,
      Continuous (fun t ↦ lbsBracketTerm f u p ij.1 ij.2 t x) := by
    intro ij _ x
    rcases lt_trichotomy (p ij.1 + p ij.2) 1 with hlt | heq | hgt
    · simp_rw [(lbsBracketTerm_of_lt_one hlt _ x).2]; exact continuous_const
    · simp_rw [(lbsBracketTerm_of_eq_one heq _ x).2]
      exact ((hfL.cont_lie1 ij.2.succ ij.1.succ x).sub
        (hfL.cont_lie1 ij.1.succ ij.2.succ x)).const_smul
        (unitPeriodIteratedIntegral u ij.1 ij.2)
    · simp_rw [(hpi.lbsBracketTerm_of_gt_one hgt _ x).2.2]; exact continuous_const
  have hterm_zero : ∀ ij ∈ upperPairs l, ∀ t, lbsBracketTerm f u p ij.1 ij.2 t 0 = 0 := by
    intro ij _ t
    rcases lt_trichotomy (p ij.1 + p ij.2) 1 with hlt | heq | hgt
    · exact (lbsBracketTerm_of_lt_one hlt t 0).2
    · rw [(lbsBracketTerm_of_eq_one heq t 0).2, hfL.zero_lieBracket, smul_zero]
    · exact (hpi.lbsBracketTerm_of_gt_one hgt t 0).2.2
  have hterm_lip : ∀ ij ∈ upperPairs l, ∀ t x y,
      ‖lbsBracketTerm f u p ij.1 ij.2 t x - lbsBracketTerm f u p ij.1 ij.2 t y‖ ≤
        (2 * Real.pi * L) * ‖x - y‖ := by
    intro ij _ t x y
    rcases lt_trichotomy (p ij.1 + p ij.2) 1 with hlt | heq | hgt
    · rw [(lbsBracketTerm_of_lt_one hlt t x).2, (lbsBracketTerm_of_lt_one hlt t y).2, sub_self,
        norm_zero]
      exact mul_nonneg (mul_nonneg Real.two_pi_pos.le hfL.L_pos.le) (norm_nonneg _)
    · rw [(lbsBracketTerm_of_eq_one heq t x).2, (lbsBracketTerm_of_eq_one heq t y).2, ← smul_sub,
        norm_smul, Real.norm_eq_abs]
      calc |unitPeriodIteratedIntegral u ij.1 ij.2| *
              ‖lieBracketField (f ij.1.succ) (f ij.2.succ) t x -
                lieBracketField (f ij.1.succ) (f ij.2.succ) t y‖
        _ ≤ Real.pi * (2 * L * ‖x - y‖) :=
            mul_le_mul (hu.abs_unitPeriodIteratedIntegral_le ij.1 ij.2)
              (hfL.lip_lieBracket ij.1.succ ij.2.succ t x y) (norm_nonneg _) Real.pi_pos.le
        _ = (2 * Real.pi * L) * ‖x - y‖ := by ring
    · rw [(hpi.lbsBracketTerm_of_gt_one hgt t x).2.2,
        (hpi.lbsBracketTerm_of_gt_one hgt t y).2.2, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg Real.two_pi_pos.le hfL.L_pos.le) (norm_nonneg _)
  set K : ℝ := L + ((upperPairs l).card : ℝ) * (2 * Real.pi * L)
  have hL_pos : 0 < L := hfL.L_pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine existsUnique_isGlobalTrajectory hK ?_ ?_ ?_ t₀ x₀
  · intro x
    exact (hfL.cont_f 0 x).measurable.add
      (Finset.measurable_sum _ fun ij hij ↦ (hterm_cont ij hij x).measurable)
  · intro t
    rw [lbsVectorField_def, hfL.zero_f 0 t, zero_add]
    exact Finset.sum_eq_zero fun ij hij ↦ hterm_zero ij hij t
  · intro t x y
    rw [lbsVectorField_def, lbsVectorField_def, add_sub_add_comm, ← Finset.sum_sub_distrib]
    calc ‖(f 0 t x - f 0 t y) +
            ∑ ij ∈ upperPairs l,
              (lbsBracketTerm f u p ij.1 ij.2 t x - lbsBracketTerm f u p ij.1 ij.2 t y)‖
      _ ≤ ‖f 0 t x - f 0 t y‖ +
            ‖∑ ij ∈ upperPairs l,
              (lbsBracketTerm f u p ij.1 ij.2 t x - lbsBracketTerm f u p ij.1 ij.2 t y)‖ :=
          norm_add_le _ _
      _ ≤ ‖f 0 t x - f 0 t y‖ +
            ∑ ij ∈ upperPairs l,
              ‖lbsBracketTerm f u p ij.1 ij.2 t x - lbsBracketTerm f u p ij.1 ij.2 t y‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ L * ‖x - y‖ + ∑ _ij ∈ upperPairs l, (2 * Real.pi * L) * ‖x - y‖ :=
          add_le_add (hfL.lip_f 0 t x y) (Finset.sum_le_sum fun ij hij ↦ hterm_lip ij hij t x y)
      _ = K * ‖x - y‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp [K]; ring

theorem isGlobalTrajectory_lbsTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsGlobalTrajectory (lbsVectorField f u p) t₀ x₀ (lbsTrajectory f u p t₀ x₀) :=
  Classical.epsilon_spec (existsUnique_lbsTrajectory hu hf hpi t₀ x₀).exists

theorem continuous_lbsTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (lbsTrajectory f u p t₀ x₀) :=
  (isGlobalTrajectory_lbsTrajectory hu hf hpi t₀ x₀).1

theorem lbsTrajectory_eq_add_intervalIntegral {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lbsTrajectory f u p t₀ x₀ t =
      x₀ + ∫ s in t₀..t, lbsVectorField f u p s (lbsTrajectory f u p t₀ x₀ s) :=
  (isGlobalTrajectory_lbsTrajectory hu hf hpi t₀ x₀).2.2 t

theorem eq_lbsTrajectory_of_isGlobalTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsGlobalTrajectory (lbsVectorField f u p) t₀ x₀ γ) :
    γ = lbsTrajectory f u p t₀ x₀ :=
  (existsUnique_lbsTrajectory hu hf hpi t₀ x₀).unique hγ
    (isGlobalTrajectory_lbsTrajectory hu hf hpi t₀ x₀)

theorem lbsTrajectory_init {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    lbsTrajectory f u p t₀ x₀ t₀ = x₀ := by
  simpa using (isGlobalTrajectory_lbsTrajectory hu hf hpi t₀ x₀).2.2 t₀

theorem lbsTrajectory_zero {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p) (t₀ t : ℝ) :
    lbsTrajectory f u p t₀ 0 t = 0 := by
  obtain ⟨L, hfL⟩ := hf
  have h0_field : ∀ s, lbsVectorField f u p s 0 = 0 := fun s ↦ by
    rw [lbsVectorField_def, hfL.zero_f 0 s, zero_add]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    rcases lt_trichotomy (p ij.1 + p ij.2) 1 with hlt | heq | hgt
    · exact (lbsBracketTerm_of_lt_one hlt s 0).2
    · rw [(lbsBracketTerm_of_eq_one heq s 0).2, hfL.zero_lieBracket, smul_zero]
    · exact (hpi.lbsBracketTerm_of_gt_one hgt s 0).2.2
  have h0 : IsGlobalTrajectory (lbsVectorField f u p) t₀ 0 (fun _ ↦ 0) :=
    ⟨continuous_const, fun a b ↦ by simp_rw [h0_field]; exact intervalIntegrable_const,
      fun s ↦ by simp_rw [h0_field]; simp⟩
  exact congrFun (eq_lbsTrajectory_of_isGlobalTrajectory hu ⟨L, hfL⟩ hpi h0).symm t

theorem lbsTrajectory_trans {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    (t₀ t₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lbsTrajectory f u p t₁ (lbsTrajectory f u p t₀ x₀ t₁) t =
      lbsTrajectory f u p t₀ x₀ t := by
  have h0 := isGlobalTrajectory_lbsTrajectory hu hf hpi t₀ x₀
  have h1 : IsGlobalTrajectory (lbsVectorField f u p) t₁
      (lbsTrajectory f u p t₀ x₀ t₁) (lbsTrajectory f u p t₀ x₀) := by
    refine ⟨h0.1, h0.2.1, fun s ↦ ?_⟩
    rw [h0.2.2 s, h0.2.2 t₁, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (h0.2.1 t₀ t₁) (h0.2.1 t₁ s)]
  exact congrFun (eq_lbsTrajectory_of_isGlobalTrajectory hu hf hpi h1).symm t

/-! ### 2. Exponent aggregations $p', p'', p''', p^\star$ and frequency threshold $\omega^\star$ -/

/-- Index set $\mathcal{P}_1 = \{(i, j) \in (\mathrm{Fin}\,l)^2 \mid p_i + p_j < 1\}$. -/
def powerPairsSubOne {l : ℕ} (p : Fin l → ℝ) : Finset (Fin l × Fin l) :=
  Finset.univ.filter fun ij ↦ p ij.1 + p ij.2 < 1

theorem powerPairsSubOne_def {l : ℕ} (p : Fin l → ℝ) :
    powerPairsSubOne p = Finset.univ.filter fun ij ↦ p ij.1 + p ij.2 < 1 := rfl

@[simp]
theorem mem_powerPairsSubOne {l : ℕ} {p : Fin l → ℝ} {ij : Fin l × Fin l} :
    ij ∈ powerPairsSubOne p ↔ p ij.1 + p ij.2 < 1 := by
  simp [powerPairsSubOne]

/-- Index set $\mathcal{P}_2 = \{(i, j, m) \in (\mathrm{Fin}\,l)^3 \mid p_i + p_j + p_m < 2\}$. -/
def powerTriplesSubTwo {l : ℕ} (p : Fin l → ℝ) : Finset (Fin l × Fin l × Fin l) :=
  Finset.univ.filter fun ijm ↦ p ijm.1 + p ijm.2.1 + p ijm.2.2 < 2

theorem powerTriplesSubTwo_def {l : ℕ} (p : Fin l → ℝ) :
    powerTriplesSubTwo p = Finset.univ.filter fun ijm ↦ p ijm.1 + p ijm.2.1 + p ijm.2.2 < 2 := rfl

@[simp]
theorem mem_powerTriplesSubTwo {l : ℕ} {p : Fin l → ℝ} {ijm : Fin l × Fin l × Fin l} :
    ijm ∈ powerTriplesSubTwo p ↔ p ijm.1 + p ijm.2.1 + p ijm.2.2 < 2 := by
  simp [powerTriplesSubTwo]

/-- Maximum single-channel frequency exponent $p' = \max_i p_i$ (defaulting to `0` when $l = 0$).
-/
def pPrime {l : ℕ} (p : Fin l → ℝ) : ℝ :=
  Finset.univ.fold max 0 p

theorem pPrime_def {l : ℕ} (p : Fin l → ℝ) :
    pPrime p = Finset.univ.fold max 0 p := rfl

/-- Maximum sub-unit pair exponent sum $p'' = \max_{(i,j) \in \mathcal{P}_1} (p_i + p_j)$
(defaulting to `0` when $\mathcal{P}_1 = \emptyset$). -/
def pDoublePrime {l : ℕ} (p : Fin l → ℝ) : ℝ :=
  (powerPairsSubOne p).fold max 0 (fun ij ↦ p ij.1 + p ij.2)

theorem pDoublePrime_def {l : ℕ} (p : Fin l → ℝ) :
    pDoublePrime p = (powerPairsSubOne p).fold max 0 (fun ij ↦ p ij.1 + p ij.2) := rfl

/-- Maximum sub-quadratic triple exponent sum
$p''' = \max_{(i,j,m) \in \mathcal{P}_2} (p_i + p_j + p_m)$ (defaulting to `0` when
$\mathcal{P}_2 = \emptyset$). -/
def pTriplePrime {l : ℕ} (p : Fin l → ℝ) : ℝ :=
  (powerTriplesSubTwo p).fold max 0 (fun ijm ↦ p ijm.1 + p ijm.2.1 + p ijm.2.2)

theorem pTriplePrime_def {l : ℕ} (p : Fin l → ℝ) :
    pTriplePrime p =
      (powerTriplesSubTwo p).fold max 0 (fun ijm ↦ p ijm.1 + p ijm.2.1 + p ijm.2.2) := rfl

/-- Decay rate exponent $p^\star = \min\{1 - p', 1 - p'', 2 - p'''\}$. -/
def pStar {l : ℕ} (p : Fin l → ℝ) : ℝ :=
  min (1 - pPrime p) (min (1 - pDoublePrime p) (2 - pTriplePrime p))

theorem pStar_def {l : ℕ} (p : Fin l → ℝ) :
    pStar p = min (1 - pPrime p) (min (1 - pDoublePrime p) (2 - pTriplePrime p)) := rfl

theorem le_pPrime {l : ℕ} (p : Fin l → ℝ) (i : Fin l) : p i ≤ pPrime p := by
  rw [pPrime, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

theorem pPrime_nonneg {l : ℕ} (p : Fin l → ℝ) : 0 ≤ pPrime p := by
  rw [pPrime, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem extPower_le_pPrime {l : ℕ} (p : Fin l → ℝ) (i : Fin (l + 1)) :
    extPower p i ≤ pPrime p := by
  refine Fin.cases ?_ ?_ i
  · simpa using pPrime_nonneg p
  · exact le_pPrime p

theorem le_pDoublePrime_of_lt_one {l : ℕ} {p : Fin l → ℝ} {i j : Fin l} (h : p i + p j < 1) :
    p i + p j ≤ pDoublePrime p := by
  have hm : (i, j) ∈ powerPairsSubOne p := by simp [powerPairsSubOne, h]
  rw [pDoublePrime, Finset.le_fold_max]
  exact Or.inr ⟨(i, j), hm, le_rfl⟩

theorem le_pTriplePrime_of_lt_two {l : ℕ} {p : Fin l → ℝ} {i j m : Fin l}
    (h : p i + p j + p m < 2) :
    p i + p j + p m ≤ pTriplePrime p := by
  have hm : (i, j, m) ∈ powerTriplesSubTwo p := by simp [powerTriplesSubTwo, h]
  rw [pTriplePrime, Finset.le_fold_max]
  exact Or.inr ⟨(i, j, m), hm, le_rfl⟩

theorem pPrime_lt_one {l : ℕ} {p : Fin l → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    pPrime p < 1 := by
  rw [pPrime, Finset.fold_max_lt]
  exact ⟨zero_lt_one, fun i _ ↦ (hp i).2⟩

theorem pDoublePrime_lt_one {l : ℕ} (p : Fin l → ℝ) : pDoublePrime p < 1 := by
  rw [pDoublePrime, Finset.fold_max_lt]
  refine ⟨zero_lt_one, fun ij hij ↦ ?_⟩
  simpa [powerPairsSubOne] using hij

theorem pTriplePrime_lt_two {l : ℕ} (p : Fin l → ℝ) : pTriplePrime p < 2 := by
  rw [pTriplePrime, Finset.fold_max_lt]
  refine ⟨zero_lt_two, fun ijm hijm ↦ ?_⟩
  simpa [powerTriplesSubTwo] using hijm

theorem pStar_pos {l : ℕ} {p : Fin l → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    0 < pStar p := by
  rw [pStar, lt_min_iff, lt_min_iff]
  exact ⟨sub_pos.mpr (pPrime_lt_one hp), sub_pos.mpr (pDoublePrime_lt_one p),
    sub_pos.mpr (pTriplePrime_lt_two p)⟩

theorem pStar_le_one_sub_pPrime {l : ℕ} (p : Fin l → ℝ) : pStar p ≤ 1 - pPrime p :=
  min_le_left _ _

theorem pStar_le_one_sub_pDoublePrime {l : ℕ} (p : Fin l → ℝ) : pStar p ≤ 1 - pDoublePrime p :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem pStar_le_two_sub_pTriplePrime {l : ℕ} (p : Fin l → ℝ) : pStar p ≤ 2 - pTriplePrime p :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Sub-quadratic triple-power condition $p_i + p_j + p_m < 2$ for all $i, j, m \in \mathrm{Fin}\,l$
(equivalently $\mathcal{P}_2 = (\mathrm{Fin}\,l)^3$), satisfied in particular whenever
$p_i < 2/3$ for all $i$ (such as $p_i = 1/2$). -/
def HasSubQuadraticTriplePowers {l : ℕ} (p : Fin l → ℝ) : Prop :=
  ∀ i j m : Fin l, p i + p j + p m < 2

theorem hasSubQuadraticTriplePowers_def {l : ℕ} (p : Fin l → ℝ) :
    HasSubQuadraticTriplePowers p = ∀ i j m : Fin l, p i + p j + p m < 2 := rfl

@[simp]
theorem hasSubQuadraticTriplePowers_iff {l : ℕ} {p : Fin l → ℝ} :
    HasSubQuadraticTriplePowers p ↔ ∀ i j m : Fin l, p i + p j + p m < 2 := Iff.rfl

theorem hasSubQuadraticTriplePowers_of_lt_two_thirds {l : ℕ} {p : Fin l → ℝ}
    (hp : ∀ i : Fin l, p i < 2 / 3) : HasSubQuadraticTriplePowers p :=
  fun i j m ↦ by linarith [hp i, hp j, hp m]

/-- Third-order non-resonance condition on $(f, p)$: for any triple
$(i, j, m) \in (\mathrm{Fin}\,l)^3$ outside $\mathcal{P}_2$ (i.e., $p_i + p_j + p_m \ge 2$), the
iterated spatial Lie derivative $\mathcal{L}_{f_m} \mathcal{L}_{f_j} f_i$ vanishes identically on
$\mathbb{R} \times \mathbb{R}^n$. Holds vacuously under `HasSubQuadraticTriplePowers p`. -/
def ThirdOrderCondition {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : Fin l → ℝ) : Prop :=
  ∀ i j m : Fin l, 2 ≤ p i + p j + p m →
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      lieDeriv (f m.succ) (lieDeriv (f j.succ) (f i.succ)) t x = 0

theorem thirdOrderCondition_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : Fin l → ℝ) :
    ThirdOrderCondition f p =
      (∀ i j m : Fin l, 2 ≤ p i + p j + p m →
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
          lieDeriv (f m.succ) (lieDeriv (f j.succ) (f i.succ)) t x = 0) := rfl

theorem HasSubQuadraticTriplePowers.thirdOrderCondition {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {p : Fin l → ℝ} (hp : HasSubQuadraticTriplePowers p) :
    ThirdOrderCondition f p :=
  fun i j m hge ↦ absurd (hp i j m) (not_lt.mpr hge)

/-- Unadjusted threshold frequency expression using $L^2$, $\bar{\Lambda}/D$, and $9 t_f$, retained
for counterexample comparison when $L \in (0, 1)$. -/
def omegaStarVerbatim {l : ℕ} (p : Fin l → ℝ) (L barLambda D tf : ℝ) : ℝ :=
  max 1 ((Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * L ^ 2 * (barLambda / D) *
    (9 * tf + 12 + 8 * Real.pi) * Real.exp (2 * Real.pi * (l : ℝ) ^ 2 * L * tf)) ^ (pStar p)⁻¹)

theorem omegaStarVerbatim_def {l : ℕ} (p : Fin l → ℝ) (L barLambda D tf : ℝ) :
    omegaStarVerbatim p L barLambda D tf =
      max 1 ((Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * L ^ 2 * (barLambda / D) *
        (9 * tf + 12 + 8 * Real.pi) *
          Real.exp (2 * Real.pi * (l : ℝ) ^ 2 * L * tf)) ^ (pStar p)⁻¹) := rfl

/-- Repaired sufficient threshold frequency $\omega^\star$: replaces $L^2$ by $\max(L, 1)^2$,
$\bar{\Lambda}/D$ by $(\bar{\Lambda} + D)/D$, and $9 t_f$ by $10 t_f$ to cover all $L > 0$,
$\Lambda_1 = \bar{\Lambda} + D$, and sub-unit pair exponents $\mathcal{P}_1$. -/
def omegaStar {l : ℕ} (p : Fin l → ℝ) (L barLambda D tf : ℝ) : ℝ :=
  max 1 ((Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * ((barLambda + D) / D) *
    (10 * tf + 12 + 8 * Real.pi) * Real.exp (2 * Real.pi * (l : ℝ) ^ 2 * L * tf)) ^ (pStar p)⁻¹)

theorem omegaStar_def {l : ℕ} (p : Fin l → ℝ) (L barLambda D tf : ℝ) :
    omegaStar p L barLambda D tf =
      max 1 ((Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * ((barLambda + D) / D) *
        (10 * tf + 12 + 8 * Real.pi) *
          Real.exp (2 * Real.pi * (l : ℝ) ^ 2 * L * tf)) ^ (pStar p)⁻¹) := rfl

theorem one_le_omegaStar {l : ℕ} (p : Fin l → ℝ) (L barLambda D tf : ℝ) :
    1 ≤ omegaStar p L barLambda D tf :=
  le_max_left _ _

theorem omegaStar_pos {l : ℕ} (p : Fin l → ℝ) (L barLambda D tf : ℝ) :
    0 < omegaStar p L barLambda D tf :=
  zero_lt_one.trans_le (one_le_omegaStar p L barLambda D tf)

end

end Papers.arxiv_2409_03871
