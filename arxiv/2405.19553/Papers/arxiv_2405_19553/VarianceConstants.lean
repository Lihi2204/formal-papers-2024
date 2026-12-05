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

public import Papers.arxiv_2405_19553.LpNormTools
public import Papers.arxiv_2405_19553.SmcMoments

/-!
# Schweizer Path-Variance and Stability Constants

Defines the path-variance constants `vHat`, `vBar` and stability constants `cHat`, `cBar` for
Schweizer's non-asymptotic SMC variance recursion (`Theorem \ref{t:2.1}`, Section 5 of
`arXiv:2405.19553`), together with their definition lemmas, nonnegativity, monotonicity,
boundedness, the path-variance supremum bound `sum_ite_variance_qOp_le_vBar_mul`, and the
covariance helper `integral_nuN_one_sub_mul_nuN_le`.

## Main declarations

- `Papers.arxiv_2405_19553.vHat`, `Papers.arxiv_2405_19553.vBar`: per-level and running-maximum
  path variance suprema (`main.tex:1053`).
- `Papers.arxiv_2405_19553.cHat`, `Papers.arxiv_2405_19553.cBar`: stability error coefficients
  (`main.tex:1043`).
- `Papers.arxiv_2405_19553.sum_ite_variance_qOp_le_vBar_mul`: path-variance bound by `\bar v_k`.
- `Papers.arxiv_2405_19553.integral_nuN_one_sub_mul_nuN_le`: Cauchy–Schwarz covariance bound for
  `ν_m^N`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section SchweizerConstants

variable {E : Type*} [MeasurableSpace E]

/-- Per-level path variance supremum `\hat v_k` of `Theorem \ref{t:2.1}` (`main.tex:1053`):
`sup { ∑_{j=0}^k Var_{μ_j}(q_{j,k} f) : f ∈ B(E), ‖f‖_{L_p(μ_k)} ≤ 1 }`. -/
def vHat {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f : E → ℝ, IsBoundedMeasurable f ∧
    (∀ h : k ≤ steps, lpNorm p (μ ⟨k, Nat.lt_succ_of_le h⟩) f ≤ 1) ∧
    r = ∑ j ∈ Finset.range (k + 1),
      if hj : j ≤ steps then variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0}

/-- Running maximum `\bar v_k = \max_{m ≤ k} \hat v_m` of `Theorem \ref{t:2.1}`. -/
def vBar {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (k : ℕ) : ℝ :=
  Finset.sup' (Finset.range (k + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
    (vHat p gBar P μ)

/-- Error coefficient `\hat c_k(p) = ∑_{j=0}^{k-1} c_{j,k}(p) (2 + ‖q_{j,j+1}(1) - 1‖_{L_p})`
of `Theorem \ref{t:2.1}` (`main.tex:1043`). -/
def cHat {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (c : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    if hj : j ≤ steps then
      c j k * (2 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hj⟩) (fun x ↦ qOp gBar P j (j + 1) 1 x - 1))
    else 0

/-- Running maximum `\bar c_k(p) = \max_{m ≤ k} \hat c_m(p)` of `Theorem \ref{t:2.1}`. -/
def cBar {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (c : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  Finset.sup' (Finset.range (k + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
    (cHat p gBar P μ c)

lemma vHat_def {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (k : ℕ) :
    vHat p gBar P μ k =
      sSup {r : ℝ | ∃ f : E → ℝ, IsBoundedMeasurable f ∧
        (∀ h : k ≤ steps, lpNorm p (μ ⟨k, Nat.lt_succ_of_le h⟩) f ≤ 1) ∧
        r = ∑ j ∈ Finset.range (k + 1),
          if hj : j ≤ steps then variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩)
          else 0} := by simp [vHat]

lemma vBar_def {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (k : ℕ) :
    vBar p gBar P μ k =
      Finset.sup' (Finset.range (k + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
        (vHat p gBar P μ) := by simp [vBar]

lemma cHat_def {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (c : ℕ → ℕ → ℝ) (k : ℕ) :
    cHat p gBar P μ c k =
      ∑ j ∈ Finset.range k,
        if hj : j ≤ steps then
          c j k * (2 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hj⟩)
            (fun x ↦ qOp gBar P j (j + 1) 1 x - 1))
        else 0 := by simp [cHat]

lemma cBar_def {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (c : ℕ → ℕ → ℝ) (k : ℕ) :
    cBar p gBar P μ c k =
      Finset.sup' (Finset.range (k + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
        (cHat p gBar P μ c) := by simp [cBar]

lemma cHat_zero {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (c : ℕ → ℕ → ℝ) :
    cHat p gBar P μ c 0 = 0 := by
  simp [cHat]

lemma cHat_nonneg {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) {c : ℕ → ℕ → ℝ}
    (hc_nn : ∀ (j k : ℕ), j < k → k ≤ steps → 0 ≤ c j k) {k : ℕ} (hk : k ≤ steps) :
    0 ≤ cHat p gBar P μ c k := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  split_ifs with hjs
  · have hln : 0 ≤ lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩)
        (fun x ↦ qOp gBar P j (j + 1) 1 x - 1) :=
      lpNorm_nonneg p _ _
    exact mul_nonneg (hc_nn j k hjk hk) (by linarith)
  · exact le_rfl

lemma cHat_le_cBar {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (c : ℕ → ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    cHat p gBar P μ c m ≤ cBar p gBar P μ c k :=
  Finset.le_sup' (cHat p gBar P μ c) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))

lemma vHat_le_vBar {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) {m k : ℕ} (hmk : m ≤ k) :
    vHat p gBar P μ m ≤ vBar p gBar P μ k :=
  Finset.le_sup' (vHat p gBar P μ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))

lemma vBar_mono {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) {m k : ℕ} (hmk : m ≤ k) :
    vBar p gBar P μ m ≤ vBar p gBar P μ k :=
  Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hmk)) _

lemma vHat_nonneg {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (k : ℕ) :
    0 ≤ vHat p gBar P μ k := by
  refine Real.sSup_nonneg fun r hr ↦ ?_
  rcases hr with ⟨_, _, _, rfl⟩
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact variance_nonneg _ _
  · exact le_rfl

lemma vBar_nonneg {steps : ℕ} (p : ℝ) (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (μ : Fin (steps + 1) → Measure E) (k : ℕ) :
    0 ≤ vBar p gBar P μ k :=
  (vHat_nonneg p gBar P μ 0).trans (vHat_le_vBar p gBar P μ (Nat.zero_le k))

lemma bddAbove_vHat_of_bound {steps : ℕ} {p : ℝ} (hp : 2 ≤ p) {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] {c : ℕ → ℕ → ℝ}
    (hc_bd : ∀ (j k : ℕ) (hjk : j < k) (hk : k ≤ steps) (f : E → ℝ), IsBoundedMeasurable f →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩) (qOp gBar P j k f) ^ 2 ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2)
    {k : ℕ} (hk : k ≤ steps) :
    BddAbove {r : ℝ | ∃ f : E → ℝ, IsBoundedMeasurable f ∧
      (∀ h : k ≤ steps, lpNorm p (μ ⟨k, Nat.lt_succ_of_le h⟩) f ≤ 1) ∧
      r = ∑ j ∈ Finset.range (k + 1),
        if hj : j ≤ steps then
          variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0} := by
  refine ⟨1 + ∑ j ∈ Finset.range k, max (c j k) 0, ?_⟩
  rintro r ⟨f, hf, hf1, rfl⟩
  have hf_le1 := hf1 hk
  have hf2 : lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (lpNorm_nonneg p _ f) hf_le1 2
    simpa using this
  rw [Finset.sum_range_succ, add_comm]
  have hlast : (if hks : k ≤ steps then variance (qOp gBar P k k f) (μ ⟨k, Nat.lt_succ_of_le hks⟩)
      else 0) ≤ 1 := by
    simp only [hk, ↓reduceDIte, qOp_self]
    exact (variance_le_lpNorm_sq hp (μ ⟨k, Nat.lt_succ_of_le hk⟩) hf).trans hf2
  have hprev : (∑ j ∈ Finset.range k, if hj : j ≤ steps then
        variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) ≤
      ∑ j ∈ Finset.range k, max (c j k) 0 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hjs : j ≤ steps := le_trans (le_of_lt hjk) hk
    simp only [hjs, ↓reduceDIte]
    have hq_bm := isBoundedMeasurable_qOp hg_bm P j k hf
    have hv := variance_le_lpNorm_sq hp (μ ⟨j, Nat.lt_succ_of_le hjs⟩) hq_bm
    have hcb := hc_bd j k hjk hk f hf
    have hc1 : c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 ≤ max (c j k) 0 := by
      have h1 : c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 ≤
          max (c j k) 0 * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      exact h1.trans (by nlinarith [le_max_right (c j k) 0])
    exact hv.trans (hcb.trans hc1)
  linarith

lemma sum_ite_variance_qOp_le_vBar_mul {steps : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    (μ : Fin (steps + 1) → Measure E) [∀ k, IsProbabilityMeasure (μ k)] {c : ℕ → ℕ → ℝ}
    (hc_bd : ∀ (j k : ℕ) (hjk : j < k) (hk : k ≤ steps) (f : E → ℝ), IsBoundedMeasurable f →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩) (qOp gBar P j k f) ^ 2 ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2)
    {k : ℕ} (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    (∑ j ∈ Finset.range (k + 1), if hj : j ≤ steps then
        variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) ≤
      vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
  let Nnorm := lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f
  have hN_nn : 0 ≤ Nnorm := lpNorm_nonneg p _ f
  by_cases hN0 : Nnorm = 0
  · have hsum0 : (∑ j ∈ Finset.range (k + 1),
        if hj : j ≤ steps then variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjs : j ≤ steps := hjk.trans hk
      simp only [hjs, ↓reduceDIte]
      refine le_antisymm ?_ (variance_nonneg _ _)
      rcases lt_or_eq_of_le hjk with hlt | heq
      · have h1 := variance_le_lpNorm_sq hp (μ ⟨j, Nat.lt_succ_of_le hjs⟩)
          (isBoundedMeasurable_qOp hg_bm P j k hf)
        have h2 := hc_bd j k hlt hk f hf
        rw [show lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f = Nnorm from rfl, hN0] at h2
        linarith
      · subst heq
        rw [qOp_self]
        have h1 := variance_le_lpNorm_sq hp (μ ⟨j, Nat.lt_succ_of_le hk⟩) hf
        rw [show lpNorm p (μ ⟨j, Nat.lt_succ_of_le hk⟩) f = Nnorm from rfl, hN0] at h1
        simpa using h1
    rw [hsum0, show lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f = Nnorm from rfl, hN0]
    simp
  · have hNpos : 0 < Nnorm := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    let g : E → ℝ := fun x ↦ Nnorm⁻¹ * f x
    have hg_bm' : IsBoundedMeasurable g := hf.const_mul Nnorm⁻¹
    have hg_norm : lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) g ≤ 1 := by
      dsimp only [g]
      rw [lpNorm_const_mul, abs_of_pos (inv_pos.mpr hNpos), inv_mul_cancel₀ hNpos.ne']
    have hmem : (∑ j ∈ Finset.range (k + 1),
        if hj : j ≤ steps then variance (qOp gBar P j k g) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) ∈
        {r : ℝ | ∃ φ : E → ℝ, IsBoundedMeasurable φ ∧
          (∀ h : k ≤ steps, lpNorm p (μ ⟨k, Nat.lt_succ_of_le h⟩) φ ≤ 1) ∧
          r = ∑ j ∈ Finset.range (k + 1), if hj : j ≤ steps then
            variance (qOp gBar P j k φ) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0} :=
      ⟨g, hg_bm', fun _ ↦ hg_norm, rfl⟩
    have hsup := (le_csSup (bddAbove_vHat_of_bound hp hg_bm P μ hc_bd hk) hmem).trans
      (vHat_le_vBar p gBar P μ le_rfl)
    have hscale : (∑ j ∈ Finset.range (k + 1), if hj : j ≤ steps then
          variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) =
        Nnorm ^ 2 * ∑ j ∈ Finset.range (k + 1), if hj : j ≤ steps then
          variance (qOp gBar P j k g) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjs : j ≤ steps := hjk.trans hk
      simp only [hjs, ↓reduceDIte]
      have hq_eq : qOp gBar P j k g = fun x ↦ Nnorm⁻¹ * qOp gBar P j k f x :=
        funext (qOp_const_mul gBar P Nnorm⁻¹ hjk hk f)
      rw [hq_eq, ProbabilityTheory.variance_const_mul]
      field_simp [hNpos.ne']
    rw [hscale]
    calc Nnorm ^ 2 * (∑ j ∈ Finset.range (k + 1),
          if hj : j ≤ steps then variance (qOp gBar P j k g) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0)
        ≤ Nnorm ^ 2 * vBar p gBar P μ k := mul_le_mul_of_nonneg_left hsup (sq_nonneg _)
      _ = vBar p gBar P μ k * Nnorm ^ 2 := mul_comm _ _

lemma integral_nuN_one_sub_mul_nuN_le {steps N : ℕ} [NeZero N]
    (μ : Fin (steps + 1) → Measure E) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ))
    {m : ℕ} (hm : m ≤ steps) {a b : E → ℝ} (ha : IsBoundedMeasurable a)
    (hb : IsBoundedMeasurable b) (ha_mean : ∫ x, a x ∂(μ ⟨m, Nat.lt_succ_of_le hm⟩) = 1) :
    ∫ ω, (nuN gBar m a ω * nuN gBar m b ω)
        ∂(smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) -
      ∫ x, b x ∂(μ ⟨m, Nat.lt_succ_of_le hm⟩) ≤
      Real.sqrt (variance (nuN gBar m a)
          (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable))) *
        Real.sqrt (variance (nuN gBar m b)
          (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable))) := by
  let traj := smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)
  let nu_a := nuN (N := N) gBar m a
  let nu_b := nuN (N := N) gBar m b
  have ha_bm : IsBoundedMeasurable nu_a := isBoundedMeasurable_nuN hg_bm m ha
  have hb_bm : IsBoundedMeasurable nu_b := isBoundedMeasurable_nuN hg_bm m hb
  have ea : ∫ ω, nu_a ω ∂traj = 1 := by
    simpa [nu_a, traj] using (integral_nuN_eq μ P hg_bm hg_nn hq_step hm ha).trans ha_mean
  have eb : ∫ ω, nu_b ω ∂traj = ∫ x, b x ∂(μ ⟨m, Nat.lt_succ_of_le hm⟩) :=
    integral_nuN_eq μ P hg_bm hg_nn hq_step hm hb
  let da : (ℕ → Fin N → E) → ℝ := fun ω ↦ nu_a ω - 1
  let db : (ℕ → Fin N → E) → ℝ := fun ω ↦ nu_b ω - ∫ ω', nu_b ω' ∂traj
  have hda_bm : IsBoundedMeasurable da := ha_bm.sub (isBoundedMeasurable_const 1)
  have hdb_bm : IsBoundedMeasurable db := hb_bm.sub (isBoundedMeasurable_const _)
  have hid : ∫ ω, nu_a ω * nu_b ω ∂traj - ∫ ω, nu_b ω ∂traj = ∫ ω, da ω * db ω ∂traj := by
    have hpt : (fun ω ↦ da ω * db ω) = fun ω ↦
        (nu_a ω * nu_b ω - nu_b ω) - (∫ ω', nu_b ω' ∂traj) * (nu_a ω - 1) := by
      ext ω; dsimp [da, db]; ring
    have h_a1 : ∫ ω, (nu_a ω - 1) ∂traj = 0 := by
      rw [integral_sub ha_bm.integrable_finite (integrable_const 1), ea, integral_const,
        probReal_univ, smul_eq_mul, mul_one, sub_self]
    have hab_bm : IsBoundedMeasurable (fun ω ↦ nu_a ω * nu_b ω) := ha_bm.mul hb_bm
    have hsub_bm : IsBoundedMeasurable (fun ω ↦ nu_a ω * nu_b ω - nu_b ω) := hab_bm.sub hb_bm
    have hmul_da : IsBoundedMeasurable (fun ω ↦ (∫ ω', nu_b ω' ∂traj) * (nu_a ω - 1)) :=
      hda_bm.const_mul _
    rw [hpt, integral_sub hsub_bm.integrable_finite hmul_da.integrable_finite,
      integral_sub hab_bm.integrable_finite hb_bm.integrable_finite,
      integral_const_mul, h_a1, mul_zero, sub_zero]
  have hva : variance nu_a traj = ∫ ω, da ω ^ 2 ∂traj := by
    rw [variance_eq_integral ha_bm.measurable.aemeasurable, ea]
  have hvb : variance nu_b traj = ∫ ω, db ω ^ 2 ∂traj :=
    variance_eq_integral hb_bm.measurable.aemeasurable
  rw [← eb, hid]
  calc ∫ ω, da ω * db ω ∂traj
      ≤ |∫ ω, da ω * db ω ∂traj| := le_abs_self _
    _ ≤ Real.sqrt (∫ ω, da ω ^ 2 ∂traj) * Real.sqrt (∫ ω, db ω ^ 2 ∂traj) :=
        abs_integral_mul_le_sqrt_mul_sqrt traj hda_bm hdb_bm
    _ = Real.sqrt (variance nu_a traj) * Real.sqrt (variance nu_b traj) := by rw [← hva, ← hvb]

end SchweizerConstants

end Papers.arxiv_2405_19553
