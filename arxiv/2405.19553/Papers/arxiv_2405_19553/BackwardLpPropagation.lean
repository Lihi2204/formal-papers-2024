module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.VarianceRecursion

/-!
# Backward Operator `L^2` and `L^{2p}` Contraction Bounds

Formalizes expectation conservation along `q_{j,k}` and `\hat q_{j,k}`, pointwise positivity and
domination for `\hat q_{j,k}`, Schweizer's `L^2` bound (`Lemma \ref{l:3.3}`), the one-step `L^{2p}`
bound (`Lemma \ref{l:3.3*}`), and the multi-step `L^{2p}` bound (`Lemma \ref{l:3.4}`) from
Section 5 of `arXiv:2405.19553`.

## Main declarations

- `Papers.arxiv_2405_19553.integral_qStep_eq_of_rn_inv`,
  `Papers.arxiv_2405_19553.integral_qHatStep_eq_of_rn_inv`,
  `Papers.arxiv_2405_19553.integral_qHatOp_eq`: expectation conservation along forward and
  backward SMC operators.
- `Papers.arxiv_2405_19553.lpNorm_two_qHatOp_le`: `Lemma \ref{l:3.3}` (`main.tex:1067`).
- `Papers.arxiv_2405_19553.lpNorm_two_mul_qHatStep_le`: `Lemma \ref{l:3.3*}` (`main.tex:1084`).
- `Papers.arxiv_2405_19553.lpNorm_two_mul_qHatOp_le`: `Lemma \ref{l:3.4}` (`main.tex:1092`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section BackwardOperatorPropagation

variable {E : Type*} [MeasurableSpace E]

/-- Expectation conservation for single-step `qStep` derived from Radon–Nikodym density
`gBar j = dμ_{j+1}/dμ_j` and invariance of `P_{j+1}` under `μ_{j+1}`. -/
lemma integral_qStep_eq_of_rn_inv {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ}
    (hg_rn : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, gBar j x * h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ))
    (hP_inv : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, markovStepOp (P k) h x ∂(μ k) = ∫ x, h x ∂(μ k))
    (j : Fin steps) {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
      ∫ x, h x ∂(μ j.succ) := by
  have heq : qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h =
      fun x ↦ gBar j x * markovStepOp (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x := by
    ext x; simp [qStep_apply, markovStepOp_apply]
  rw [heq, hg_rn j _ (isBoundedMeasurable_markovStepOp _ hh)]
  exact hP_inv ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ h hh

/-- Expectation conservation for single-step `qHatStep` (`main.tex:1076`). -/
lemma integral_qHatStep_eq_of_rn_inv {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    (P : Fin (steps + 1) → Kernel E E)
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_rn : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, gBar j x * h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ))
    (hP_inv : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, markovStepOp (P k) h x ∂(μ k) = ∫ x, h x ∂(μ k))
    (j : Fin steps) {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ x, qHatStep (gBar j) (P j.castSucc) h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ) := by
  have heq : qHatStep (gBar j) (P j.castSucc) h = markovStepOp (P j.castSucc) (gBar j * h) := by
    ext x; simp [qHatStep_apply, markovStepOp_apply]
  rw [heq, hP_inv j.castSucc _ ((hg_bm j).mul hh)]
  exact hg_rn j h hh

/-- Multi-step expectation conservation `μ_j(\hat q_{j,k} h) = μ_k(h)` (`main.tex:1076`). -/
lemma integral_qHatOp_eq {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hqHat_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qHatStep (gBar j) (P j.castSucc) h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ))
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ x, qHatOp gBar P j k h x ∂(μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) =
      ∫ x, h x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩) := by
  induction k, hjk using Nat.le_induction generalizing h with
  | base => simp
  | succ m hm ih =>
    have hm_lt : m < steps := hk
    have hqm := isBoundedMeasurable_qHatStep (hg_bm ⟨m, hm_lt⟩)
      (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) hh
    rw [← qHatOp_comp gBar P hm (Nat.le_succ m) hk h,
      qHatOp_succ_left gBar P (Nat.lt_succ_self m) hk h, qHatOp_self, ih (le_of_lt hm_lt) hqm]
    exact hqHat_step ⟨m, hm_lt⟩ h hh

lemma qHatStep_nonneg {g : E → ℝ} (hg : ∀ x, 0 ≤ g x) (P : Kernel E E)
    {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (x : E) : 0 ≤ qHatStep g P f x := by
  rw [qHatStep_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (hg y) (hf y)

lemma qHatOp_nonneg {steps : ℕ} {gBar : Fin steps → E → ℝ} (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (P : Fin (steps + 1) → Kernel E E) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps)
    {f : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (x : E) :
    0 ≤ qHatOp gBar P j k f x := by
  induction k, hjk using Nat.le_induction generalizing f with
  | base => simpa using hf_nn x
  | succ m hm ih =>
    have hm_lt : m < steps := hk
    rw [← qHatOp_comp gBar P hm (Nat.le_succ m) hk f,
      qHatOp_succ_left gBar P (Nat.lt_succ_self m) hk f, qHatOp_self]
    exact ih (le_of_lt hm_lt)
      (qHatStep_nonneg (hg_nn ⟨m, hm_lt⟩) (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) hf_nn)

lemma abs_qHatStep_le {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (P : Kernel E E) (f : E → ℝ) (x : E) :
    |qHatStep g P f x| ≤ qHatStep g P (fun y ↦ |f y|) x := by
  rw [qHatStep_apply, qHatStep_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn y)]

lemma qHatStep_mono {g : E → ℝ} (hg_bm : IsBoundedMeasurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (P : Kernel E E) [IsMarkovKernel P] {u v : E → ℝ} (hu : IsBoundedMeasurable u)
    (hv : IsBoundedMeasurable v) (huv : ∀ y, u y ≤ v y) (x : E) :
    qHatStep g P u x ≤ qHatStep g P v x := by
  rw [qHatStep_apply, qHatStep_apply]
  exact integral_mono (hg_bm.mul hu).integrable_finite (hg_bm.mul hv).integrable_finite
    fun y ↦ mul_le_mul_of_nonneg_left (huv y) (hg_nn y)

lemma qHatOp_mono {steps : ℕ} {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) {u v : E → ℝ}
    (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v)
    (huv : ∀ y, u y ≤ v y) (x : E) :
    qHatOp gBar P j k u x ≤ qHatOp gBar P j k v x := by
  induction k, hjk using Nat.le_induction generalizing u v with
  | base => simpa using huv x
  | succ m hm ih =>
    have hm_lt : m < steps := hk
    rw [← qHatOp_comp gBar P hm (Nat.le_succ m) hk u,
      ← qHatOp_comp gBar P hm (Nat.le_succ m) hk v,
      qHatOp_succ_left gBar P (Nat.lt_succ_self m) hk u, qHatOp_self,
      qHatOp_succ_left gBar P (Nat.lt_succ_self m) hk v, qHatOp_self]
    exact ih (le_of_lt hm_lt)
      (isBoundedMeasurable_qHatStep (hg_bm ⟨m, hm_lt⟩) (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) hu)
      (isBoundedMeasurable_qHatStep (hg_bm ⟨m, hm_lt⟩) (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) hv)
      (qHatStep_mono (hg_bm ⟨m, hm_lt⟩) (hg_nn ⟨m, hm_lt⟩) _ hu hv huv)

lemma abs_qHatOp_le_qHatOp_abs {steps : ℕ} {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    |qHatOp gBar P j k f x| ≤ qHatOp gBar P j k (fun y ↦ |f y|) x := by
  induction k, hjk using Nat.le_induction generalizing f with
  | base => simp
  | succ m hm ih =>
    have hm_lt : m < steps := hk
    rw [← qHatOp_comp gBar P hm (Nat.le_succ m) hk f,
      ← qHatOp_comp gBar P hm (Nat.le_succ m) hk (fun y ↦ |f y|),
      qHatOp_succ_left gBar P (Nat.lt_succ_self m) hk f, qHatOp_self,
      qHatOp_succ_left gBar P (Nat.lt_succ_self m) hk (fun y ↦ |f y|), qHatOp_self]
    have hstep_bm := isBoundedMeasurable_qHatStep (hg_bm ⟨m, hm_lt⟩)
      (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) hf
    have h1 := ih (le_of_lt hm_lt) hstep_bm
    have h2 : ∀ z, |qHatStep (gBar ⟨m, hm_lt⟩) (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) f z| ≤
        qHatStep (gBar ⟨m, hm_lt⟩) (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) (fun y ↦ |f y|) z :=
      abs_qHatStep_le (hg_nn ⟨m, hm_lt⟩) (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) f
    have h3 := qHatOp_mono hg_bm hg_nn P hm (le_of_lt hm_lt)
      (isBoundedMeasurable_abs hstep_bm)
      (isBoundedMeasurable_qHatStep (hg_bm ⟨m, hm_lt⟩)
        (P ⟨m, Nat.lt_succ_of_lt hm_lt⟩) (isBoundedMeasurable_abs hf)) h2 x
    exact h1.trans h3

private lemma geom_sum_le_inv_one_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, α ^ i ≤ 1 / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htel : (1 - α) * ∑ i ∈ Finset.range m, α ^ i = 1 - α ^ m := by
    have hsub : ∑ i ∈ Finset.range m, (α ^ i - α ^ (i + 1)) = 1 - α ^ m := by
      simpa using Finset.sum_range_sub' (fun i ↦ α ^ i) m
    calc (1 - α) * ∑ i ∈ Finset.range m, α ^ i
        = ∑ i ∈ Finset.range m, (α ^ i - α ^ (i + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ']
          ring
      _ = 1 - α ^ m := hsub
  rw [le_div_iff₀' h1α, htel]
  linarith [pow_nonneg hα0 m]

/-- **Backward `L^2` Contraction Bound (`Lemma \ref{l:3.3}`, `main.tex:1067`)**:
under the one-step inequality `\eqref{ab}`,
`‖\hat q_{j,k}(f)‖_{L_2(μ_j)} ≤ √(β/(1-α)) ‖f‖_{L_2(μ_k)}`. -/
theorem lpNorm_two_qHatOp_le {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hqHat_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qHatStep (gBar j) (P j.castSucc) h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ))
    {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 ≤ β)
    (hab : ∀ (m : Fin steps) (h : E → ℝ), IsBoundedMeasurable h → (∀ x, 0 ≤ h x) →
      lpNorm 2 (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) h) ^ 2 ≤
        α * lpNorm 2 (μ m.succ) h ^ 2 + β * (∫ x, h x ∂(μ m.succ)) ^ 2)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k f) ≤
      Real.sqrt (β / (1 - α)) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f := by
  let g := fun x ↦ |f x|
  have hg : IsBoundedMeasurable g := isBoundedMeasurable_abs hf
  have hg_pos : ∀ x, 0 ≤ g x := fun _ ↦ abs_nonneg _
  have hiter : ∀ (d j : ℕ) (hjd : j + d ≤ steps),
      lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (by omega)⟩) (qHatOp gBar P j (j + d) g) ^ 2 ≤
        α ^ d * lpNorm 2 (μ ⟨j + d, Nat.lt_succ_of_le hjd⟩) g ^ 2 +
          β * (∑ i ∈ Finset.range d, α ^ i) *
            (∫ x, g x ∂(μ ⟨j + d, Nat.lt_succ_of_le hjd⟩)) ^ 2 := by
    intro d
    induction d with
    | zero =>
      intro j hjd
      simp [qHatOp_self]
    | succ d ih =>
      intro j hjd
      have hj_lt : j < steps := by omega
      have hsucc_eq : qHatOp gBar P j (j + (d + 1)) g =
          qHatStep (gBar ⟨j, hj_lt⟩) (P ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
            (qHatOp gBar P (j + 1) (j + (d + 1)) g) :=
        qHatOp_succ_left gBar P (by omega) hjd g
      have hq_bm := isBoundedMeasurable_qHatOp hg_bm P (j + 1) (j + (d + 1)) hg
      have hq_nn := qHatOp_nonneg hg_nn P (by omega : j + 1 ≤ j + (d + 1)) hjd hg_pos
      rw [hsucc_eq]
      have h1 := hab ⟨j, hj_lt⟩ (qHatOp gBar P (j + 1) (j + (d + 1)) g) hq_bm hq_nn
      have hmean : ∫ x, qHatOp gBar P (j + 1) (j + (d + 1)) g x
            ∂(μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩) =
          ∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) :=
        integral_qHatOp_eq μ P hg_bm hqHat_step (by omega) hjd hg
      have hadd : j + 1 + d = j + (d + 1) := by omega
      have hsub' : lpNorm 2 (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
            (qHatOp gBar P (j + 1) (j + (d + 1)) g) ^ 2 ≤
          α ^ d * lpNorm 2 (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) g ^ 2 +
            β * (∑ i ∈ Finset.range d, α ^ i) *
              (∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩)) ^ 2 := by
        have hih := ih (j + 1) (by omega)
        simp only [hadd] at hih
        exact hih
      have hmean' : ∫ x, qHatOp gBar P (j + 1) (j + (d + 1)) g x
            ∂(μ (⟨j, hj_lt⟩ : Fin steps).succ) =
          ∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) := hmean
      rw [hmean'] at h1
      calc lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (by omega)⟩)
              (qHatStep (gBar ⟨j, hj_lt⟩) (P ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
                (qHatOp gBar P (j + 1) (j + (d + 1)) g)) ^ 2
          ≤ α * lpNorm 2 (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
                (qHatOp gBar P (j + 1) (j + (d + 1)) g) ^ 2 +
              β * (∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩)) ^ 2 := h1
        _ ≤ α * (α ^ d * lpNorm 2 (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) g ^ 2 +
              β * (∑ i ∈ Finset.range d, α ^ i) *
                (∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩)) ^ 2) +
              β * (∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩)) ^ 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hsub' hα0) _
        _ = α ^ (d + 1) * lpNorm 2 (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) g ^ 2 +
              β * (1 + α * ∑ i ∈ Finset.range d, α ^ i) *
                (∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩)) ^ 2 := by
            rw [pow_succ']
            ring
        _ = α ^ (d + 1) * lpNorm 2 (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) g ^ 2 +
              β * (∑ i ∈ Finset.range (d + 1), α ^ i) *
                (∫ x, g x ∂(μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩)) ^ 2 := by
            rw [Finset.sum_range_succ', Finset.mul_sum]
            have hpow : ∑ i ∈ Finset.range d, α * α ^ i = ∑ i ∈ Finset.range d, α ^ (i + 1) :=
              Finset.sum_congr rfl fun i _ ↦ (pow_succ' α i).symm
            rw [hpow]
            ring
  have hstep_d := hiter (k - j) j (by omega)
  have hmean_le : (∫ x, g x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩)) ^ 2 ≤
      lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
    have h1 : ∫ x, g x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩) =
        lpNorm 1 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f := by
      rw [lpNorm_eq_integral_rpow zero_lt_one _ hf]
      simp [g]
    rw [h1]
    exact pow_le_pow_left₀ (lpNorm_nonneg 1 _ f)
      (lpNorm_mono_exponent (by norm_num : (1 : ℝ) ≤ 2) _ hf) 2
  have hnorm_g : lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) g =
      lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f := lpNorm_abs 2 _ hf
  have hsq_le : lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k f) ^ 2 ≤
      (β / (1 - α)) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
    have habs_le : lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k f) ≤
        lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k g) :=
      lpNorm_mono _ (isBoundedMeasurable_qHatOp hg_bm P j k hf)
        (isBoundedMeasurable_qHatOp hg_bm P j k hg)
        fun x ↦ (abs_qHatOp_le_qHatOp_abs hg_bm hg_nn P hjk hk hf x).trans
          (le_abs_self _)
    have hpow_le := pow_le_pow_left₀ (lpNorm_nonneg 2 _ _) habs_le 2
    have hstep_d' : lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k g) ^ 2 ≤
        α ^ (k - j) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 +
          β * (∑ i ∈ Finset.range (k - j), α ^ i) *
            (∫ x, g x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩)) ^ 2 := by
      have hk_eq : j + (k - j) = k := by omega
      have hq_eq : qHatOp gBar P j (j + (k - j)) g = qHatOp gBar P j k g := by rw [hk_eq]
      have hfin_k : (⟨j + (k - j), Nat.lt_succ_of_le (by omega)⟩ : Fin (steps + 1)) =
          ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext (by dsimp; omega)
      rw [hq_eq, hfin_k, hnorm_g] at hstep_d
      exact hstep_d
    have hsum_comb : α ^ (k - j) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 +
          β * (∑ i ∈ Finset.range (k - j), α ^ i) *
            (∫ x, g x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩)) ^ 2 ≤
        β * (∑ i ∈ Finset.range (k - j + 1), α ^ i) *
          lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
      rw [Finset.sum_range_succ]
      calc α ^ (k - j) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 +
            β * (∑ i ∈ Finset.range (k - j), α ^ i) *
              (∫ x, g x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩)) ^ 2
          ≤ β * α ^ (k - j) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 +
              β * (∑ i ∈ Finset.range (k - j), α ^ i) *
                lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
            have h1 : α ^ (k - j) ≤ β * α ^ (k - j) := by
              nlinarith [pow_nonneg hα0 (k - j)]
            exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hmean_le
                (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hα0 _)))
        _ = β * ((∑ i ∈ Finset.range (k - j), α ^ i) + α ^ (k - j)) *
              lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by ring
    have hgeom := geom_sum_le_inv_one_sub hα0 hα1 (k - j + 1)
    calc lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k f) ^ 2
        ≤ lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k g) ^ 2 := hpow_le
      _ ≤ β * (∑ i ∈ Finset.range (k - j + 1), α ^ i) *
            lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := hstep_d'.trans hsum_comb
      _ ≤ β * (1 / (1 - α)) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
          gcongr
      _ = (β / (1 - α)) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by ring
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hratio_nn : 0 ≤ β / (1 - α) := div_nonneg (by linarith) h1α.le
  calc lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k f)
      = Real.sqrt (lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
          (qHatOp gBar P j k f) ^ 2) := (Real.sqrt_sq (lpNorm_nonneg 2 _ _)).symm
    _ ≤ Real.sqrt ((β / (1 - α)) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (β / (1 - α)) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f := by
        rw [Real.sqrt_mul hratio_nn, Real.sqrt_sq (lpNorm_nonneg 2 _ _)]

/-- Weighted Hölder inequality `(∫ g f dν)^p ≤ (∫ g dν)^(p-1) (∫ g f^p dν)` for `p ≥ 1` and
non-negative bounded measurable functions `g, f` against a probability measure `ν`. -/
private lemma rpow_integral_mul_le_rpow_mul_integral {ν : Measure E} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) {g f : E → ℝ} (hg_bm : IsBoundedMeasurable g)
    (hf_bm : IsBoundedMeasurable f) (hg_nn : ∀ y, 0 ≤ g y) (hf_nn : ∀ y, 0 ≤ f y) :
    (∫ y, g y * f y ∂ν) ^ p ≤ (∫ y, g y ∂ν) ^ (p - 1) * ∫ y, g y * f y ^ p ∂ν := by
  have hp_pos : 0 < p := by linarith
  have hfp_bm : IsBoundedMeasurable (fun y ↦ f y ^ p) := by
    have heq : (fun y ↦ f y ^ p) = fun y ↦ |f y| ^ p := by ext y; rw [abs_of_nonneg (hf_nn y)]
    rw [heq]; exact isBoundedMeasurable_rpow_abs hf_bm hp_pos.le
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  · let A : ℝ := ∫ y, g y ∂ν
    let B : ℝ := ∫ y, g y * f y ^ p ∂ν
    have hA_nn : 0 ≤ A := integral_nonneg hg_nn
    have hB_nn : 0 ≤ B :=
      integral_nonneg fun y ↦ mul_nonneg (hg_nn y) (Real.rpow_nonneg (hf_nn y) p)
    by_cases hA0 : A = 0
    · have hae : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_bm.integrable_finite).mp hA0
      have hint0 : ∫ y, g y * f y ∂ν = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with y hy using by simp [hy]
      change (∫ y, g y * f y ∂ν) ^ p ≤ A ^ (p - 1) * B
      rw [hint0, hA0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (sub_ne_zero.mpr hp_gt.ne'),
        zero_mul]
    · by_cases hB0 : B = 0
      · have hae : (fun y ↦ g y * f y ^ p) =ᵐ[ν] 0 :=
          (integral_eq_zero_iff_of_nonneg
            (fun y ↦ mul_nonneg (hg_nn y) (Real.rpow_nonneg (hf_nn y) p))
            (hg_bm.mul hfp_bm).integrable_finite).mp hB0
        have hint0 : ∫ y, g y * f y ∂ν = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with y hy
          simp only [Pi.zero_apply, mul_eq_zero, Real.rpow_eq_zero (hf_nn y) hp_pos.ne'] at hy
          rcases hy with h | h <;> simp [h]
        change (∫ y, g y * f y ∂ν) ^ p ≤ A ^ (p - 1) * B
        rw [hint0, hB0, Real.zero_rpow hp_pos.ne', mul_zero]
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        let a : ℝ := A ^ (1 / p)
        let b : ℝ := B ^ (1 / p)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos hA_pos _
        have hb_pos : 0 < b := Real.rpow_pos_of_pos hB_pos _
        have hap : a ^ p = A := by
          rw [← Real.rpow_mul hA_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hbp : b ^ p = B := by
          rw [← Real.rpow_mul hB_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hw1 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp_pos.le
        have hw2 : 0 ≤ 1 / p := one_div_nonneg.mpr hp_pos.le
        have hw12 : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
        have hpt : ∀ y, g y * (a ^ (-(p - 1)) * (f y / b)) ≤
            ((p - 1) / p / A) * g y + (1 / p / B) * (g y * f y ^ p) := fun y ↦ by
          have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
            (inv_nonneg.mpr hA_nn)
            (div_nonneg (Real.rpow_nonneg (hf_nn y) p) hB_nn) hw12
          have hlhs : (A⁻¹) ^ ((p - 1) / p) * (f y ^ p / B) ^ (1 / p) =
              a ^ (-(p - 1)) * (f y / b) := by
            rw [Real.inv_rpow hA_nn, ← Real.rpow_neg hA_nn,
              ← Real.rpow_mul hA_nn, Real.div_rpow (Real.rpow_nonneg (hf_nn y) p) hB_nn,
              ← Real.rpow_mul (hf_nn y), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
              div_eq_mul_inv, div_eq_mul_inv]
            congr 1
            congr 1; field_simp [hp_pos.ne']
          rw [hlhs] at hyoung
          have hmul := mul_le_mul_of_nonneg_left hyoung (hg_nn y)
          refine hmul.trans_eq ?_
          ring
        have hint_le : a ^ (-(p - 1)) * b⁻¹ * ∫ y, g y * f y ∂ν ≤ 1 := by
          have hint1 : Integrable (fun y ↦ g y * (a ^ (-(p - 1)) * (f y / b))) ν := by
            have heq : (fun y ↦ g y * (a ^ (-(p - 1)) * (f y / b))) =
                fun y ↦ (a ^ (-(p - 1)) * b⁻¹) * (g * f) y := by
              ext y; simp only [Pi.mul_apply, div_eq_mul_inv]; ring
            rw [heq]; exact ((hg_bm.mul hf_bm).const_mul _).integrable_finite
          have hint2a : Integrable (fun y ↦ ((p - 1) / p / A) * g y) ν :=
            (hg_bm.const_mul _).integrable_finite
          have hint2b : Integrable (fun y ↦ (1 / p / B) * (g y * f y ^ p)) ν :=
            ((hg_bm.mul hfp_bm).const_mul _).integrable_finite
          calc a ^ (-(p - 1)) * b⁻¹ * ∫ y, g y * f y ∂ν
              = ∫ y, g y * (a ^ (-(p - 1)) * (f y / b)) ∂ν := by
                rw [← integral_const_mul]
                refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
            _ ≤ ∫ y, (((p - 1) / p / A) * g y + (1 / p / B) * (g y * f y ^ p)) ∂ν :=
                integral_mono hint1 (hint2a.add hint2b) hpt
            _ = ((p - 1) / p / A) * A + (1 / p / B) * B := by
                rw [integral_add hint2a hint2b, integral_const_mul, integral_const_mul]
            _ = 1 := by field_simp [hA0, hB0]; ring
        have hlin : ∫ y, g y * f y ∂ν ≤ a ^ (p - 1) * b := by
          have hmul := mul_le_mul_of_nonneg_left hint_le (mul_nonneg
            (Real.rpow_nonneg ha_pos.le (p - 1)) hb_pos.le)
          have hid : a ^ (p - 1) * b * (a ^ (-(p - 1)) * b⁻¹) = 1 := by
            calc a ^ (p - 1) * b * (a ^ (-(p - 1)) * b⁻¹)
                = (a ^ (p - 1) * a ^ (-(p - 1))) * (b * b⁻¹) := by ring
              _ = 1 * 1 := by
                  rw [← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero,
                    mul_inv_cancel₀ hb_pos.ne']
              _ = 1 := mul_one 1
          rw [← mul_assoc, hid, one_mul, mul_one] at hmul
          exact hmul
        calc (∫ y, g y * f y ∂ν) ^ p
            ≤ (a ^ (p - 1) * b) ^ p :=
              Real.rpow_le_rpow (integral_nonneg fun y ↦ mul_nonneg (hg_nn y) (hf_nn y))
                hlin hp_pos.le
          _ = (a ^ p) ^ (p - 1) * b ^ p := by
              rw [Real.mul_rpow (Real.rpow_nonneg ha_pos.le (p - 1)) hb_pos.le,
                ← Real.rpow_mul ha_pos.le, mul_comm (p - 1) p, Real.rpow_mul ha_pos.le]
          _ = A ^ (p - 1) * B := by rw [hap, hbp]

/-- **One-Step `L^{2p}` Contraction Bound (`Lemma \ref{l:3.3*}`, `main.tex:1084`)**:
for `p ≥ 1`, `‖\hat q_{k-1,k}(f)‖_{L_{2p}(μ_{k-1})}^{2p} ≤
α γ^{2p-2} ‖f‖_{L_{2p}(μ_k)}^{2p} + β γ^{2p-2} ‖f‖_{L_p(μ_k)}^{2p}`. -/
theorem lpNorm_two_mul_qHatStep_le {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    {γ : ℝ} (hγ_le : ∀ j x, gBar j x ≤ γ) {α β : ℝ}
    (hab : ∀ (m : Fin steps) (h : E → ℝ), IsBoundedMeasurable h → (∀ x, 0 ≤ h x) →
      lpNorm 2 (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) h) ^ 2 ≤
        α * lpNorm 2 (μ m.succ) h ^ 2 + β * (∫ x, h x ∂(μ m.succ)) ^ 2)
    {p : ℝ} (hp : 1 ≤ p) (m : Fin steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm (2 * p) (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) f) ^ (2 * p) ≤
      α * γ ^ (2 * p - 2) * lpNorm (2 * p) (μ m.succ) f ^ (2 * p) +
        β * γ ^ (2 * p - 2) * lpNorm p (μ m.succ) f ^ (2 * p) := by
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 * p := by positivity
  let g := fun x ↦ |f x|
  have hg : IsBoundedMeasurable g := isBoundedMeasurable_abs hf
  have hg_pos : ∀ x, 0 ≤ g x := fun _ ↦ abs_nonneg _
  let gp : E → ℝ := fun x ↦ g x ^ p
  have hgp : IsBoundedMeasurable gp := isBoundedMeasurable_rpow_abs hf hp_pos.le
  have hgp_pos : ∀ x, 0 ≤ gp x := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hγ_nn : 0 ≤ γ := by
    have : Nonempty E := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := (inferInstance : IsProbabilityMeasure (μ m.castSucc)).measure_univ
      simp [Set.eq_empty_of_isEmpty Set.univ] at this
    rcases this with ⟨x₀⟩
    exact (hg_nn m x₀).trans (hγ_le m x₀)
  have hpt_sq : ∀ x, |qHatStep (gBar m) (P m.castSucc) f x| ^ (2 * p) ≤
      γ ^ (2 * p - 2) * qHatStep (gBar m) (P m.castSucc) gp x ^ 2 := fun x ↦ by
    have h1 : |qHatStep (gBar m) (P m.castSucc) f x| ≤ qHatStep (gBar m) (P m.castSucc) g x :=
      abs_qHatStep_le (hg_nn m) (P m.castSucc) f x
    have h2 : |qHatStep (gBar m) (P m.castSucc) f x| ^ p ≤
        (qHatStep (gBar m) (P m.castSucc) g x) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hp_pos.le
    have h3 : (qHatStep (gBar m) (P m.castSucc) g x) ^ p ≤
        (∫ y, gBar m y ∂(P m.castSucc x)) ^ (p - 1) * qHatStep (gBar m) (P m.castSucc) gp x := by
      rw [qHatStep_apply, qHatStep_apply]
      exact rpow_integral_mul_le_rpow_mul_integral hp (hg_bm m) hg (hg_nn m) hg_pos
    have h4 : (∫ y, gBar m y ∂(P m.castSucc x)) ^ (p - 1) ≤ γ ^ (p - 1) :=
      Real.rpow_le_rpow (integral_nonneg (hg_nn m))
        ((integral_mono (hg_bm m).integrable_finite (integrable_const γ) (hγ_le m)).trans_eq
          (by simp [integral_const])) (by linarith)
    have h5 : |qHatStep (gBar m) (P m.castSucc) f x| ^ p ≤
        γ ^ (p - 1) * qHatStep (gBar m) (P m.castSucc) gp x :=
      h2.trans (h3.trans (mul_le_mul_of_nonneg_right h4 (qHatStep_nonneg (hg_nn m) _ hgp_pos x)))
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) p) h5 2
    have hlhs : (|qHatStep (gBar m) (P m.castSucc) f x| ^ p) ^ 2 =
        |qHatStep (gBar m) (P m.castSucc) f x| ^ (2 * p) := by
      rw [← Real.rpow_natCast (|qHatStep (gBar m) (P m.castSucc) f x| ^ p) 2,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm p 2]
    have hrhs : (γ ^ (p - 1) * qHatStep (gBar m) (P m.castSucc) gp x) ^ 2 =
        γ ^ (2 * p - 2) * qHatStep (gBar m) (P m.castSucc) gp x ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (γ ^ (p - 1)) 2, ← Real.rpow_mul hγ_nn, Nat.cast_ofNat]
      congr 2; ring
    rwa [hlhs, hrhs] at hsq
  have hq_bm := isBoundedMeasurable_qHatStep (hg_bm m) (P m.castSucc) hf
  have hqgp_bm := isBoundedMeasurable_qHatStep (hg_bm m) (P m.castSucc) hgp
  rw [lpNorm_rpow_eq_integral h2p_pos _ hq_bm]
  have hint_le : ∫ x, |qHatStep (gBar m) (P m.castSucc) f x| ^ (2 * p) ∂(μ m.castSucc) ≤
      γ ^ (2 * p - 2) * lpNorm 2 (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) gp) ^ 2 := by
    calc ∫ x, |qHatStep (gBar m) (P m.castSucc) f x| ^ (2 * p) ∂(μ m.castSucc)
        ≤ ∫ x, γ ^ (2 * p - 2) * qHatStep (gBar m) (P m.castSucc) gp x ^ 2 ∂(μ m.castSucc) :=
          integral_mono (isBoundedMeasurable_rpow_abs hq_bm h2p_pos.le).integrable_finite
            ((hqgp_bm.pow 2).const_mul _).integrable_finite hpt_sq
      _ = γ ^ (2 * p - 2) * ∫ x, qHatStep (gBar m) (P m.castSucc) gp x ^ 2 ∂(μ m.castSucc) :=
          integral_const_mul _ _
      _ = γ ^ (2 * p - 2) *
            lpNorm 2 (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) gp) ^ 2 := by
          rw [lpNorm_two_sq_eq_integral_sq _ hqgp_bm]
  have hab_gp := hab m gp hgp hgp_pos
  have hgp_l2 : lpNorm 2 (μ m.succ) gp ^ 2 = lpNorm (2 * p) (μ m.succ) f ^ (2 * p) := by
    rw [lpNorm_two_sq_eq_integral_sq _ hgp, lpNorm_rpow_eq_integral h2p_pos _ hf]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [gp, g]
    rw [← Real.rpow_natCast (|f y| ^ p) 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
      mul_comm p 2]
  have hgp_mean : (∫ x, gp x ∂(μ m.succ)) ^ 2 = lpNorm p (μ m.succ) f ^ (2 * p) := by
    have hm1 : ∫ x, gp x ∂(μ m.succ) = lpNorm p (μ m.succ) f ^ p :=
      (lpNorm_rpow_eq_integral hp_pos _ hf).symm
    rw [hm1, ← Real.rpow_natCast (lpNorm p (μ m.succ) f ^ p) 2,
      ← Real.rpow_mul (lpNorm_nonneg p _ f), Nat.cast_ofNat, mul_comm p 2]
  calc ∫ x, |qHatStep (gBar m) (P m.castSucc) f x| ^ (2 * p) ∂(μ m.castSucc)
      ≤ γ ^ (2 * p - 2) * lpNorm 2 (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) gp) ^ 2 :=
        hint_le
    _ ≤ γ ^ (2 * p - 2) * (α * lpNorm 2 (μ m.succ) gp ^ 2 + β * (∫ x, gp x ∂(μ m.succ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hab_gp (Real.rpow_nonneg hγ_nn _)
    _ = α * γ ^ (2 * p - 2) * lpNorm (2 * p) (μ m.succ) f ^ (2 * p) +
          β * γ ^ (2 * p - 2) * lpNorm p (μ m.succ) f ^ (2 * p) := by
        rw [hgp_l2, hgp_mean]; ring

/-- **Multi-Step `L^{2p}` Contraction Bound (`Lemma \ref{l:3.4}`, `main.tex:1092`)**:
doubling the integrability exponent from `L^p` (`δ_p`) to `L^{2p}` (`δ_{2p}`). -/
theorem lpNorm_two_mul_qHatOp_le {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ_le : ∀ j x, gBar j x ≤ γ)
    {α β p δp : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α) (hβ : 1 ≤ β) (hδp : 1 ≤ δp)
    (hθ : α * γ ^ (2 * p - 2) < 1)
    (hab : ∀ (m : Fin steps) (h : E → ℝ), IsBoundedMeasurable h → (∀ x, 0 ≤ h x) →
      lpNorm 2 (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) h) ^ 2 ≤
        α * lpNorm 2 (μ m.succ) h ^ 2 + β * (∫ x, h x ∂(μ m.succ)) ^ 2)
    (h_lp : ∀ (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ steps) (h : E → ℝ), IsBoundedMeasurable h →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k h) ≤
        δp * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) h)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k f) ≤
      δp * (β * γ ^ (2 * p - 2) / (1 - α * γ ^ (2 * p - 2))) ^ (1 / (2 * p)) *
        lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f := by
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 * p := by positivity
  let θ : ℝ := α * γ ^ (2 * p - 2)
  have hγ_pow_ge1 : 1 ≤ γ ^ (2 * p - 2) := Real.one_le_rpow hγ1 (by linarith)
  have hθ0 : 0 ≤ θ := mul_nonneg hα0 (by linarith)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hiter : ∀ (d j : ℕ) (hjd : j + d ≤ steps),
      lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le (by omega)⟩) (qHatOp gBar P j (j + d) f) ^ (2 * p) ≤
        θ ^ d * lpNorm (2 * p) (μ ⟨j + d, Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) +
          β * γ ^ (2 * p - 2) * δp ^ (2 * p) * (∑ i ∈ Finset.range d, θ ^ i) *
            lpNorm p (μ ⟨j + d, Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) := by
    intro d
    induction d with
    | zero =>
      intro j hjd
      simp [qHatOp_self]
    | succ d ih =>
      intro j hjd
      have hj_lt : j < steps := by omega
      have hsucc_eq : qHatOp gBar P j (j + (d + 1)) f =
          qHatStep (gBar ⟨j, hj_lt⟩) (P ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
            (qHatOp gBar P (j + 1) (j + (d + 1)) f) :=
        qHatOp_succ_left gBar P (by omega) hjd f
      have hq_bm := isBoundedMeasurable_qHatOp hg_bm P (j + 1) (j + (d + 1)) hf
      rw [hsucc_eq]
      have h1 := lpNorm_two_mul_qHatStep_le μ P hg_bm hg_nn hγ_le hab hp ⟨j, hj_lt⟩ hq_bm
      have hadd : j + 1 + d = j + (d + 1) := by omega
      have hsub : lpNorm (2 * p) (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
            (qHatOp gBar P (j + 1) (j + (d + 1)) f) ^ (2 * p) ≤
          θ ^ d * lpNorm (2 * p) (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) +
            β * γ ^ (2 * p - 2) * δp ^ (2 * p) * (∑ i ∈ Finset.range d, θ ^ i) *
              lpNorm p (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) := by
        have hih := ih (j + 1) (by omega)
        simp only [hadd] at hih
        exact hih
      have hlp_step : lpNorm p (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
            (qHatOp gBar P (j + 1) (j + (d + 1)) f) ^ (2 * p) ≤
          δp ^ (2 * p) * lpNorm p (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) := by
        have hlp1 := h_lp (j + 1) (j + (d + 1)) (by omega) hjd f hf
        have hrp := Real.rpow_le_rpow (lpNorm_nonneg p _ _) hlp1 h2p_pos.le
        rwa [Real.mul_rpow (by linarith) (lpNorm_nonneg p _ _)] at hrp
      calc lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le (by omega)⟩)
              (qHatStep (gBar ⟨j, hj_lt⟩) (P ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
                (qHatOp gBar P (j + 1) (j + (d + 1)) f)) ^ (2 * p)
          ≤ θ * lpNorm (2 * p) (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
                (qHatOp gBar P (j + 1) (j + (d + 1)) f) ^ (2 * p) +
              β * γ ^ (2 * p - 2) * lpNorm p (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
                (qHatOp gBar P (j + 1) (j + (d + 1)) f) ^ (2 * p) := by
            simpa [θ] using h1
        _ ≤ θ * (θ ^ d * lpNorm (2 * p) (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) +
              β * γ ^ (2 * p - 2) * δp ^ (2 * p) * (∑ i ∈ Finset.range d, θ ^ i) *
                lpNorm p (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p)) +
              β * γ ^ (2 * p - 2) *
                (δp ^ (2 * p) * lpNorm p (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p)) :=
            add_le_add (mul_le_mul_of_nonneg_left hsub hθ0)
              (mul_le_mul_of_nonneg_left hlp_step (mul_nonneg (by linarith) (by linarith)))
        _ = θ ^ (d + 1) * lpNorm (2 * p) (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) +
              β * γ ^ (2 * p - 2) * δp ^ (2 * p) * (1 + θ * ∑ i ∈ Finset.range d, θ ^ i) *
                lpNorm p (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) := by
            rw [pow_succ']
            ring
        _ = θ ^ (d + 1) * lpNorm (2 * p) (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) +
              β * γ ^ (2 * p - 2) * δp ^ (2 * p) * (∑ i ∈ Finset.range (d + 1), θ ^ i) *
                lpNorm p (μ ⟨j + (d + 1), Nat.lt_succ_of_le hjd⟩) f ^ (2 * p) := by
            rw [Finset.sum_range_succ', Finset.mul_sum]
            have hpow : ∑ i ∈ Finset.range d, θ * θ ^ i = ∑ i ∈ Finset.range d, θ ^ (i + 1) :=
              Finset.sum_congr rfl fun i _ ↦ (pow_succ' θ i).symm
            rw [hpow]
            ring
  have hstep_d : lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
        (qHatOp gBar P j k f) ^ (2 * p) ≤
      θ ^ (k - j) * lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) +
        β * γ ^ (2 * p - 2) * δp ^ (2 * p) * (∑ i ∈ Finset.range (k - j), θ ^ i) *
          lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) := by
    have hk_eq : j + (k - j) = k := by omega
    have hq_eq : qHatOp gBar P j (j + (k - j)) f = qHatOp gBar P j k f := by rw [hk_eq]
    have hfin_k : (⟨j + (k - j), Nat.lt_succ_of_le (by omega)⟩ : Fin (steps + 1)) =
        ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext (by dsimp; omega)
    have hid := hiter (k - j) j (by omega)
    rw [hq_eq, hfin_k] at hid
    exact hid
  have hlp_le_2p : lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) ≤
      lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) :=
    Real.rpow_le_rpow (lpNorm_nonneg p _ f)
      (lpNorm_mono_exponent (by linarith) _ hf) h2p_pos.le
  have hδp_pow : 1 ≤ δp ^ (2 * p) := Real.one_le_rpow hδp h2p_pos.le
  have hcoeff_ge1 : 1 ≤ β * γ ^ (2 * p - 2) * δp ^ (2 * p) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hβ hγ_pow_ge1) hδp_pow
  have hpow_bd : lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
        (qHatOp gBar P j k f) ^ (2 * p) ≤
      (δp ^ (2 * p) * (β * γ ^ (2 * p - 2) / (1 - θ))) *
        lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) := by
    calc lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
            (qHatOp gBar P j k f) ^ (2 * p)
        ≤ θ ^ (k - j) * lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) +
            β * γ ^ (2 * p - 2) * δp ^ (2 * p) * (∑ i ∈ Finset.range (k - j), θ ^ i) *
              lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) :=
          hstep_d.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlp_le_2p
            (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
              (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hθ0 _))))
      _ ≤ (β * γ ^ (2 * p - 2) * δp ^ (2 * p)) *
            ((∑ i ∈ Finset.range (k - j), θ ^ i) + θ ^ (k - j)) *
            lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) := by
          have h1 : θ ^ (k - j) ≤ (β * γ ^ (2 * p - 2) * δp ^ (2 * p)) * θ ^ (k - j) := by
            nlinarith [pow_nonneg hθ0 (k - j)]
          have h2 : (θ ^ (k - j) + β * γ ^ (2 * p - 2) * δp ^ (2 * p) *
                ∑ i ∈ Finset.range (k - j), θ ^ i) *
              lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) ≤
              (β * γ ^ (2 * p - 2) * δp ^ (2 * p)) *
                ((∑ i ∈ Finset.range (k - j), θ ^ i) + θ ^ (k - j)) *
                lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (lpNorm_nonneg _ _ _) _)
            linarith
          linarith
      _ = (β * γ ^ (2 * p - 2) * δp ^ (2 * p)) * (∑ i ∈ Finset.range (k - j + 1), θ ^ i) *
            lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) := by
          rw [Finset.sum_range_succ]
      _ ≤ (β * γ ^ (2 * p - 2) * δp ^ (2 * p)) * (1 / (1 - θ)) *
            lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hθ0 hθ (k - j + 1)) (by positivity))
            (Real.rpow_nonneg (lpNorm_nonneg _ _ _) _)
      _ = (δp ^ (2 * p) * (β * γ ^ (2 * p - 2) / (1 - θ))) *
            lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ (2 * p) := by ring
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg (2 * p) _ _) _) hpow_bd
    (one_div_nonneg.mpr h2p_pos.le)
  rw [← Real.rpow_mul (lpNorm_nonneg (2 * p) _ _), mul_one_div_cancel h2p_pos.ne',
    Real.rpow_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg (2 * p) _ _) _),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel h2p_pos.ne', Real.rpow_one,
    ← Real.rpow_mul (lpNorm_nonneg (2 * p) _ _), mul_one_div_cancel h2p_pos.ne',
    Real.rpow_one] at hraise
  simpa [θ] using hraise

end BackwardOperatorPropagation

end Papers.arxiv_2405_19553
