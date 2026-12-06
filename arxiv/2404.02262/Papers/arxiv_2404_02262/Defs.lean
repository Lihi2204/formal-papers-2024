module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.Scheffe
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Analytical and Ergodic-Density Foundations (`arXiv:2404.02262v1`)

This module develops the Cesàro-average calculus, uniform ergodic Cesàro convergence
conditions, and Scheffé $L^1$ density convergence results used in Sections 2 and 3 of
Ghurumuruhan Ganesan, *Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks* (`arXiv:2404.02262v1`).

## Main declarations

- `inhomCesaroMean`, `tendsto_inhomCesaroMean_of_tendsto`,
  `tendsto_inhomCesaroMean_shift_succ`, `tendsto_inhomCesaroMean_shift_succ_iff`,
  `tendsto_inhomCesaroMean_mul_of_tendsto`: finite Cesàro means, shift invariance, and the
  bounded-factor product Cesàro limit theorem.
- `HasUniformCesaroConvergence`, `HasUniformCesaroAbsConvergence`,
  `HasUniformCesaroAbsConvergence.hasUniformCesaroConvergence`,
  `measurable_of_hasUniformCesaroConvergence`, `mem_Icc_of_hasUniformCesaroConvergence`:
  uniform Cesàro convergence conditions and automatic measurability and range preservation.
- `IsProbDensityOn`, `IsProbDensityOn.isProbabilityMeasure_withDensity`,
  `tendsto_integral_abs_inhomCesaroMean_sub_of_isProbDensityOn`,
  `tendsto_setIntegral_inhomCesaroMean_of_isProbDensityOn`,
  `tendsto_inhomCesaroMean_setIntegral_shift_succ_of_isProbDensityOn`: probability density
  predicate and Scheffé's $L^1$ convergence for Cesàro averages of densities.

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`):
  - Section 2, Eq. (2.2) and tail-integral convergence:
    `HasUniformCesaroConvergence`, `IsProbDensityOn`,
    `tendsto_integral_abs_inhomCesaroMean_sub_of_isProbDensityOn`,
    `tendsto_setIntegral_inhomCesaroMean_of_isProbDensityOn`,
    `tendsto_inhomCesaroMean_setIntegral_shift_succ_of_isProbDensityOn`.
  - Section 3, Eq. (3.6) and Eq. (3.8):
    `HasUniformCesaroAbsConvergence`,
    `HasUniformCesaroAbsConvergence.hasUniformCesaroConvergence`.
  - Section 3, Eq. (3.27):
    `inhomCesaroMean`, `tendsto_inhomCesaroMean_mul_of_tendsto`.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Cesàro averages and product Cesàro convergence -/

section CesaroMeans

/-- The finite Cesàro mean `(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i` of a real sequence `a : ℕ → ℝ`
over its first `n` terms (taking value `0` at `n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def inhomCesaroMean (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i

/-- Function-level definitional expansion of `inhomCesaroMean`. -/
theorem inhomCesaroMean_def (a : ℕ → ℝ) :
    inhomCesaroMean a = fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i := by
  rfl

/-- Pointwise definitional expansion of `inhomCesaroMean a n`. -/
@[simp, grind =]
theorem inhomCesaroMean_apply (a : ℕ → ℝ) (n : ℕ) :
    inhomCesaroMean a n = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i := by
  rfl

/-- At `n = 0`, `inhomCesaroMean a 0 = 0`. -/
theorem inhomCesaroMean_zero (a : ℕ → ℝ) : inhomCesaroMean a 0 = 0 := by simp

/-- At `n = 1`, `inhomCesaroMean a 1 = a 0`. -/
theorem inhomCesaroMean_one (a : ℕ → ℝ) : inhomCesaroMean a 1 = a 0 := by simp

/-- The Cesàro mean of a constant sequence `(fun _ ↦ c)` at `n ≠ 0` equals `c`. -/
theorem inhomCesaroMean_const {c : ℝ} {n : ℕ} (hn : n ≠ 0) :
    inhomCesaroMean (fun _ ↦ c) n = c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [hn']

/-- Linearity of `inhomCesaroMean` over pointwise addition. -/
theorem inhomCesaroMean_add (a b : ℕ → ℝ) (n : ℕ) :
    inhomCesaroMean (fun i ↦ a i + b i) n = inhomCesaroMean a n + inhomCesaroMean b n := by
  simp [Finset.sum_add_distrib, mul_add]

/-- Linearity of `inhomCesaroMean` over pointwise subtraction. -/
theorem inhomCesaroMean_sub (a b : ℕ → ℝ) (n : ℕ) :
    inhomCesaroMean (fun i ↦ a i - b i) n = inhomCesaroMean a n - inhomCesaroMean b n := by
  simp [Finset.sum_sub_distrib, mul_sub]

/-- Left scalar multiplication commutes with `inhomCesaroMean`. -/
theorem inhomCesaroMean_mul_left (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    inhomCesaroMean (fun i ↦ c * a i) n = c * inhomCesaroMean a n := by
  simp only [inhomCesaroMean_apply, ← Finset.mul_sum]
  ring

/-- Nonnegativity of `inhomCesaroMean a n` when `0 ≤ a i` for all `i < n`. -/
theorem inhomCesaroMean_nonneg {a : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, 0 ≤ a i) :
    0 ≤ inhomCesaroMean a n := by
  rw [inhomCesaroMean_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i hi ↦ h i (Finset.mem_range.mp hi))

/-- Monotonicity of `inhomCesaroMean` under pointwise domination on `i < n`. -/
theorem inhomCesaroMean_le_of_forall_le {a b : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, a i ≤ b i) :
    inhomCesaroMean a n ≤ inhomCesaroMean b n := by
  rw [inhomCesaroMean_apply, inhomCesaroMean_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_range.mp hi))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Triangle inequality for `inhomCesaroMean`: `|inhomCesaroMean a n|` is bounded above by the
Cesàro mean of `i ↦ |a i|`. -/
theorem abs_inhomCesaroMean_le (a : ℕ → ℝ) (n : ℕ) :
    |inhomCesaroMean a n| ≤ inhomCesaroMean (fun i ↦ |a i|) n := by
  rw [inhomCesaroMean_apply, inhomCesaroMean_apply, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- **Cesàro mean convergence**: if a real sequence `a` converges to `L`, then its Cesàro averages
`inhomCesaroMean a` converge to `L`. -/
theorem tendsto_inhomCesaroMean_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (inhomCesaroMean a) atTop (𝓝 L) := by
  simpa only [inhomCesaroMean_def] using ha.cesaro

/-- **Shift invariance of Cesàro means for bounded sequences**: if `b : ℕ → ℝ` is bounded, then
`inhomCesaroMean (fun i ↦ b (i + 1)) n - inhomCesaroMean b n` converges to `0` as `n → ∞`. -/
theorem tendsto_inhomCesaroMean_shift_succ {b : ℕ → ℝ} (hb : ∃ M : ℝ, ∀ i, |b i| ≤ M) :
    Tendsto (fun n ↦ inhomCesaroMean (fun i ↦ b (i + 1)) n - inhomCesaroMean b n)
      atTop (𝓝 0) := by
  rcases hb with ⟨M, hM⟩
  have htel : ∀ n : ℕ,
      inhomCesaroMean (fun i ↦ b (i + 1)) n - inhomCesaroMean b n =
        (n : ℝ)⁻¹ * (b n - b 0) := fun n ↦ by
    simp only [inhomCesaroMean_apply, ← mul_sub]
    congr 1
    have h1 := Finset.sum_range_succ b n
    have h2 := Finset.sum_range_succ' b n
    linarith
  have hzero : Tendsto (fun n : ℕ ↦ (2 * M) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * M)
  refine squeeze_zero_norm (fun n ↦ ?_) hzero
  rw [htel n, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hsub : |b n - b 0| ≤ 2 * M := by
    calc
      |b n - b 0| ≤ |b n| + |b 0| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM n) (hM 0)
      _ = 2 * M := by ring
  calc
    (n : ℝ)⁻¹ * |b n - b 0| ≤ (n : ℝ)⁻¹ * (2 * M) :=
      mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 2 * M * (n : ℝ)⁻¹ := by ring

/-- For a bounded sequence `b : ℕ → ℝ`, the shifted Cesàro averages
`inhomCesaroMean (fun i ↦ b (i + 1))` converge to `B` if and only if `inhomCesaroMean b`
converges to `B`. -/
theorem tendsto_inhomCesaroMean_shift_succ_iff {b : ℕ → ℝ} {B : ℝ}
    (hb : ∃ M : ℝ, ∀ i, |b i| ≤ M) :
    Tendsto (inhomCesaroMean (fun i ↦ b (i + 1))) atTop (𝓝 B) ↔
      Tendsto (inhomCesaroMean b) atTop (𝓝 B) := by
  have hdiff := tendsto_inhomCesaroMean_shift_succ hb
  constructor
  · intro h
    have hsub := h.sub hdiff
    simp only [sub_zero, sub_sub_cancel] at hsub
    exact hsub
  · intro h
    have hadd := hdiff.add h
    simp only [zero_add, sub_add_cancel] at hadd
    exact hadd

/-- **Product Cesàro convergence**: if `a n → A`, `inhomCesaroMean b n → B`, and `b` is bounded,
then `inhomCesaroMean (fun i ↦ a i * b i) n → A * B` as `n → ∞`. -/
theorem tendsto_inhomCesaroMean_mul_of_tendsto {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto (inhomCesaroMean b) atTop (𝓝 B))
    (hb_bdd : ∃ M : ℝ, ∀ i, |b i| ≤ M) :
    Tendsto (inhomCesaroMean (fun i ↦ a i * b i)) atTop (𝓝 (A * B)) := by
  rcases hb_bdd with ⟨M, hM⟩
  have hsplit : ∀ n,
      inhomCesaroMean (fun i ↦ a i * b i) n =
        inhomCesaroMean (fun i ↦ (a i - A) * b i) n + A * inhomCesaroMean b n := fun n ↦ by
    rw [← inhomCesaroMean_mul_left, ← inhomCesaroMean_add]
    congr 1; ext i; ring
  have ha_abs : Tendsto (fun i ↦ |a i - A|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun i ↦ a i - A) atTop (𝓝 (A - A)) := ha.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa using hsub.abs
  have hces_abs : Tendsto (inhomCesaroMean (fun i ↦ |a i - A|)) atTop (𝓝 0) :=
    tendsto_inhomCesaroMean_of_tendsto ha_abs
  have hrem_zero : Tendsto (inhomCesaroMean (fun i ↦ (a i - A) * b i)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n ↦ M * inhomCesaroMean (fun i ↦ |a i - A|) n) atTop (𝓝 0) := by
      simpa using hces_abs.const_mul M
    refine squeeze_zero_norm (fun n ↦ ?_) hmaj
    rw [Real.norm_eq_abs, ← inhomCesaroMean_mul_left]
    refine (abs_inhomCesaroMean_le _ _).trans ?_
    refine inhomCesaroMean_le_of_forall_le fun i _ ↦ ?_
    rw [abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
  have hmain := hrem_zero.add (hb.const_mul A)
  rw [zero_add] at hmain
  exact hmain.congr fun n ↦ (hsplit n).symm

end CesaroMeans

/-! ### 2. Ergodic uniform Cesàro conditions and Scheffé's $L^1$ density lemma -/

section UniformCesaroAndDensities

/-- **Uniform Cesàro convergence**: the Cesàro averages `n⁻¹ ∑_{i < n} f i x` converge
uniformly in `x : α` to `fLim x` as `n → ∞`. -/
@[nolint defsWithUnderscore]
def HasUniformCesaroConvergence {α : Type*} (f : ℕ → α → ℝ) (fLim : α → ℝ) : Prop :=
  TendstoUniformly (fun n x ↦ inhomCesaroMean (fun i ↦ f i x) n) fLim atTop

/-- Definitional expansion of `HasUniformCesaroConvergence`. -/
theorem hasUniformCesaroConvergence_def {α : Type*} (f : ℕ → α → ℝ) (fLim : α → ℝ) :
    HasUniformCesaroConvergence f fLim =
      TendstoUniformly (fun n x ↦ inhomCesaroMean (fun i ↦ f i x) n) fLim atTop := by
  rfl

/-- Characterization of `HasUniformCesaroConvergence` in terms of uniform `ε`-bounds. -/
theorem hasUniformCesaroConvergence_iff {α : Type*} {f : ℕ → α → ℝ} {fLim : α → ℝ} :
    HasUniformCesaroConvergence f fLim ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |inhomCesaroMean (fun i ↦ f i x) n - fLim x| < ε := by
  rw [hasUniformCesaroConvergence_def, Metric.tendstoUniformly_iff]
  simp only [Real.dist_eq, abs_sub_comm]

/-- Uniform Cesàro convergence implies pointwise Cesàro convergence at every `x : α`. -/
theorem HasUniformCesaroConvergence.tendsto_at {α : Type*} {f : ℕ → α → ℝ} {fLim : α → ℝ}
    (h : HasUniformCesaroConvergence f fLim) (x : α) :
    Tendsto (fun n ↦ inhomCesaroMean (fun i ↦ f i x) n) atTop (𝓝 (fLim x)) :=
  TendstoUniformly.tendsto_at h x

/-- A uniform Cesàro limit of measurable functions `f i : α → ℝ` is measurable. -/
theorem measurable_of_hasUniformCesaroConvergence {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} {fLim : α → ℝ} (hf : ∀ i, Measurable (f i))
    (hunif : HasUniformCesaroConvergence f fLim) : Measurable fLim := by
  refine measurable_of_tendsto_metrizable
    (f := fun n x ↦ inhomCesaroMean (fun i ↦ f i x) n) (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr hunif.tendsto_at)
  simp only [inhomCesaroMean_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hf i)

/-- A uniform Cesàro limit of `[a, b]`-valued functions takes values in `[a, b]`. -/
theorem mem_Icc_of_hasUniformCesaroConvergence {α : Type*} {f : ℕ → α → ℝ} {fLim : α → ℝ}
    {a b : ℝ} (hmem : ∀ i x, f i x ∈ Icc a b) (hunif : HasUniformCesaroConvergence f fLim)
    (x : α) : fLim x ∈ Icc a b := by
  refine isClosed_Icc.mem_of_tendsto (hunif.tendsto_at x) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn0
  refine ⟨?_, ?_⟩
  · exact (inhomCesaroMean_const hn0).symm.le.trans
      (inhomCesaroMean_le_of_forall_le fun i _ ↦ (hmem i x).1)
  · exact (inhomCesaroMean_le_of_forall_le fun i _ ↦ (hmem i x).2).trans
      (inhomCesaroMean_const hn0).le

/-- Uniform Cesàro convergence is invariant under the index shift `i ↦ i + 1` when the sequence is
uniformly bounded. -/
theorem HasUniformCesaroConvergence.shift_succ {α : Type*} {f : ℕ → α → ℝ} {fLim : α → ℝ}
    (hf : HasUniformCesaroConvergence f fLim) (hb : ∃ M : ℝ, ∀ i x, |f i x| ≤ M) :
    HasUniformCesaroConvergence (fun i x ↦ f (i + 1) x) fLim := by
  rcases hb with ⟨M, hM⟩
  rw [hasUniformCesaroConvergence_iff] at hf ⊢
  intro ε hε
  have htel : ∀ n x,
      inhomCesaroMean (fun i ↦ f (i + 1) x) n - inhomCesaroMean (fun i ↦ f i x) n =
        (n : ℝ)⁻¹ * (f n x - f 0 x) := fun n x ↦ by
    simp only [inhomCesaroMean_apply, ← mul_sub]
    congr 1
    have h1 := Finset.sum_range_succ (fun i ↦ f i x) n
    have h2 := Finset.sum_range_succ' (fun i ↦ f i x) n
    linarith
  have hshift : ∀ᶠ n : ℕ in atTop, ∀ x : α,
      |inhomCesaroMean (fun i ↦ f (i + 1) x) n - inhomCesaroMean (fun i ↦ f i x) n| < ε / 2 := by
    rcases isEmpty_or_nonempty α with _ | ⟨⟨x₀⟩⟩
    · exact Eventually.of_forall fun _ x ↦ (IsEmpty.false x).elim
    · have hM0 : 0 ≤ M := le_trans (abs_nonneg (f 0 x₀)) (hM 0 x₀)
      have hM_pos : 0 ≤ 2 * M := by linarith
      obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < N ∧ 2 * M / (N : ℝ) < ε / 2 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / ε)
        refine ⟨max N 1, by omega, ?_⟩
        have hN_pos : (0 : ℝ) < (max N 1 : ℕ) := by positivity
        rw [div_lt_iff₀ hN_pos]
        have h1 : 4 * M / ε < (max N 1 : ℕ) :=
          lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
        have h2 : 4 * M < (max N 1 : ℕ) * ε := (div_lt_iff₀ hε).mp h1
        linarith
      filter_upwards [eventually_ge_atTop N] with n hn x
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN.1 hn)
      rw [htel n x, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hsub : |f n x - f 0 x| ≤ 2 * M := by
        calc
          |f n x - f 0 x| ≤ |f n x| + |f 0 x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM n x) (hM 0 x)
          _ = 2 * M := by ring
      calc
        (n : ℝ)⁻¹ * |f n x - f 0 x| ≤ (n : ℝ)⁻¹ * (2 * M) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hn_pos.le)
        _ = 2 * M / (n : ℝ) := by ring
        _ ≤ 2 * M / (N : ℝ) :=
          div_le_div_of_nonneg_left hM_pos (Nat.cast_pos.mpr hN.1) (by exact_mod_cast hn)
        _ < ε / 2 := hN.2
  filter_upwards [hf (ε / 2) (half_pos hε), hshift] with n hn1 hn2 x
  calc
    |inhomCesaroMean (fun i ↦ f (i + 1) x) n - fLim x|
      = |(inhomCesaroMean (fun i ↦ f (i + 1) x) n - inhomCesaroMean (fun i ↦ f i x) n) +
          (inhomCesaroMean (fun i ↦ f i x) n - fLim x)| := by ring_nf
    _ ≤ |inhomCesaroMean (fun i ↦ f (i + 1) x) n - inhomCesaroMean (fun i ↦ f i x) n| +
          |inhomCesaroMean (fun i ↦ f i x) n - fLim x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn2 x) (hn1 x)
    _ = ε := add_halves ε

/-- **Strong uniform absolute Cesàro convergence**: the Cesàro averages
`n⁻¹ ∑_{i < n} |h i x - hLim x|` converge uniformly in `x : α` to `0` as `n → ∞`. -/
@[nolint defsWithUnderscore]
def HasUniformCesaroAbsConvergence {α : Type*} (h : ℕ → α → ℝ) (hLim : α → ℝ) : Prop :=
  TendstoUniformly (fun n x ↦ inhomCesaroMean (fun i ↦ |h i x - hLim x|) n) 0 atTop

/-- Definitional expansion of `HasUniformCesaroAbsConvergence`. -/
theorem hasUniformCesaroAbsConvergence_def {α : Type*} (h : ℕ → α → ℝ) (hLim : α → ℝ) :
    HasUniformCesaroAbsConvergence h hLim =
      TendstoUniformly (fun n x ↦ inhomCesaroMean (fun i ↦ |h i x - hLim x|) n) 0 atTop := by
  rfl

/-- Characterization of `HasUniformCesaroAbsConvergence` in terms of uniform `ε`-bounds. -/
theorem hasUniformCesaroAbsConvergence_iff {α : Type*} {h : ℕ → α → ℝ} {hLim : α → ℝ} :
    HasUniformCesaroAbsConvergence h hLim ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, inhomCesaroMean (fun i ↦ |h i x - hLim x|) n < ε := by
  rw [hasUniformCesaroAbsConvergence_def, Metric.tendstoUniformly_iff]
  refine forall₂_congr fun ε _ ↦
    eventually_congr (Eventually.of_forall fun n ↦ forall_congr' fun x ↦ ?_)
  have hnn : 0 ≤ inhomCesaroMean (fun i ↦ |h i x - hLim x|) n :=
    inhomCesaroMean_nonneg fun _ _ ↦ abs_nonneg _
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn]

/-- Uniform absolute Cesàro convergence implies uniform Cesàro convergence. -/
theorem HasUniformCesaroAbsConvergence.hasUniformCesaroConvergence {α : Type*}
    {h : ℕ → α → ℝ} {hLim : α → ℝ} (hab : HasUniformCesaroAbsConvergence h hLim) :
    HasUniformCesaroConvergence h hLim := by
  rw [hasUniformCesaroAbsConvergence_iff] at hab
  rw [hasUniformCesaroConvergence_iff]
  intro ε hε
  filter_upwards [hab ε hε, eventually_ne_atTop 0] with n hn hn0 x
  have hdiff : inhomCesaroMean (fun i ↦ h i x) n - hLim x =
      inhomCesaroMean (fun i ↦ h i x - hLim x) n := by
    rw [inhomCesaroMean_sub, inhomCesaroMean_const hn0]
  rw [hdiff]
  exact lt_of_le_of_lt (abs_inhomCesaroMean_le _ _) (hn x)

/-- A real-valued function `f : α → ℝ` is a probability density with respect to a measure `μ` if
it is measurable, everywhere nonnegative, `μ`-integrable, and integrates to `1`. -/
@[nolint defsWithUnderscore]
def IsProbDensityOn {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1

/-- Definitional expansion of `IsProbDensityOn`. -/
theorem isProbDensityOn_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    IsProbDensityOn μ f =
      (Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1) := by
  rfl

/-- Logical equivalence unfolding `IsProbDensityOn`. -/
theorem isProbDensityOn_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    IsProbDensityOn μ f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1 :=
  Iff.rfl

/-- Measurability projection from `IsProbDensityOn`. -/
theorem IsProbDensityOn.measurable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : IsProbDensityOn μ f) : Measurable f := hf.1

/-- Nonnegativity projection from `IsProbDensityOn`. -/
theorem IsProbDensityOn.nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : IsProbDensityOn μ f) (x : α) : 0 ≤ f x := hf.2.1 x

/-- Integrability projection from `IsProbDensityOn`. -/
theorem IsProbDensityOn.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : IsProbDensityOn μ f) : Integrable f μ := hf.2.2.1

/-- Unit-total-integral projection from `IsProbDensityOn`. -/
theorem IsProbDensityOn.integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : IsProbDensityOn μ f) : ∫ x, f x ∂μ = 1 := hf.2.2.2

/-- For any probability density `f` with respect to `μ`, the weighted measure
`μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` is a probability measure. -/
theorem IsProbDensityOn.isProbabilityMeasure_withDensity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : IsProbDensityOn μ f) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  MeasureTheory.isProbabilityMeasure_withDensity_ofReal hf.integrable
    (ae_of_all _ hf.nonneg) hf.integral_eq_one

/-- For any probability density `f` on `μ` and any set `s`, `0 ≤ ∫ x in s, f x ∂μ`. -/
theorem IsProbDensityOn.setIntegral_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : IsProbDensityOn μ f) (s : Set α) :
    0 ≤ ∫ x in s, f x ∂μ :=
  integral_nonneg hf.nonneg

/-- For any probability density `f` on `μ` and any set `s`, `∫ x in s, f x ∂μ ≤ 1`. -/
theorem IsProbDensityOn.setIntegral_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : IsProbDensityOn μ f) (s : Set α) :
    ∫ x in s, f x ∂μ ≤ 1 := by
  rw [← hf.integral_eq_one]
  exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)

/-- The Cesàro mean of a sequence of probability densities is `μ`-integrable for every `n : ℕ`. -/
theorem integrable_inhomCesaroMean_of_isProbDensityOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ i, IsProbDensityOn μ (f i)) (n : ℕ) :
    Integrable (fun x ↦ inhomCesaroMean (fun i ↦ f i x) n) μ :=
  (integrable_finsetSum _ fun i _ ↦ (hf i).integrable).const_mul (n : ℝ)⁻¹

/-- For every `n ≠ 0`, the Cesàro mean of a sequence of probability densities is itself a
probability density on `μ`. -/
theorem isProbDensityOn_inhomCesaroMean {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ i, IsProbDensityOn μ (f i)) {n : ℕ} (hn : n ≠ 0) :
    IsProbDensityOn μ (fun x ↦ inhomCesaroMean (fun i ↦ f i x) n) := by
  refine ⟨?_, ?_, integrable_inhomCesaroMean_of_isProbDensityOn hf n, ?_⟩
  · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hf i).measurable)
  · intro x
    exact inhomCesaroMean_nonneg fun i _ ↦ (hf i).nonneg x
  · simp only [inhomCesaroMean_apply]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hf i).integrable]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [(hf _).integral_eq_one, hn']

/-- **Scheffé's $L^1$ convergence theorem for Cesàro averages of probability densities**: if each
`f i` and `fLim` is a probability density on `(α, μ)` and `HasUniformCesaroConvergence f fLim`
holds, then `∫ x, |inhomCesaroMean (fun i ↦ f i x) n - fLim x| ∂μ → 0` as `n → ∞`. -/
theorem tendsto_integral_abs_inhomCesaroMean_sub_of_isProbDensityOn {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {fLim : α → ℝ}
    (hf : ∀ i, IsProbDensityOn μ (f i)) (hfLim : IsProbDensityOn μ fLim)
    (hunif : HasUniformCesaroConvergence f fLim) :
    Tendsto (fun n ↦ ∫ x, |inhomCesaroMean (fun i ↦ f i x) n - fLim x| ∂μ) atTop (𝓝 0) := by
  refine MeasureTheory.tendsto_integral_abs_sub_of_tendsto_ae
    (integrable_inhomCesaroMean_of_isProbDensityOn hf) hfLim.integrable
    (fun n ↦ ae_of_all _ fun x ↦ inhomCesaroMean_nonneg fun i _ ↦ (hf i).nonneg x)
    (ae_of_all _ hfLim.nonneg) (ae_of_all _ hunif.tendsto_at) ?_
  rw [hfLim.integral_eq_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact ((isProbDensityOn_inhomCesaroMean hf hn).integral_eq_one).symm

/-- Under `HasUniformCesaroConvergence f fLim` for probability densities, the set integrals
`∫ x in s, inhomCesaroMean (fun i ↦ f i x) n ∂μ` converge to `∫ x in s, fLim x ∂μ` for every set
`s : Set α`. -/
theorem tendsto_setIntegral_inhomCesaroMean_of_isProbDensityOn {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {fLim : α → ℝ}
    (hf : ∀ i, IsProbDensityOn μ (f i)) (hfLim : IsProbDensityOn μ fLim)
    (hunif : HasUniformCesaroConvergence f fLim) (s : Set α) :
    Tendsto (fun n ↦ ∫ x in s, inhomCesaroMean (fun i ↦ f i x) n ∂μ) atTop
      (𝓝 (∫ x in s, fLim x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_integral_abs_inhomCesaroMean_sub_of_isProbDensityOn hf hfLim hunif)
  have hfn_int : Integrable (fun x ↦ inhomCesaroMean (fun i ↦ f i x) n) μ :=
    integrable_inhomCesaroMean_of_isProbDensityOn hf n
  rw [← integral_sub hfn_int.integrableOn hfLim.integrable.integrableOn]
  calc
    ‖∫ x in s, (inhomCesaroMean (fun i ↦ f i x) n - fLim x) ∂μ‖
      ≤ ∫ x in s, ‖inhomCesaroMean (fun i ↦ f i x) n - fLim x‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in s, |inhomCesaroMean (fun i ↦ f i x) n - fLim x| ∂μ := by
        simp_rw [Real.norm_eq_abs]
    _ ≤ ∫ x, |inhomCesaroMean (fun i ↦ f i x) n - fLim x| ∂μ :=
        setIntegral_le_integral (hfn_int.sub hfLim.integrable).abs
          (ae_of_all _ fun _ ↦ abs_nonneg _)

/-- Under `HasUniformCesaroConvergence f fLim` for probability densities, the shifted Cesàro
averages `inhomCesaroMean (fun i ↦ ∫ x in s, f (i + 1) x ∂μ) n` converge to
`∫ x in s, fLim x ∂μ` for every set `s : Set α`. -/
theorem tendsto_inhomCesaroMean_setIntegral_shift_succ_of_isProbDensityOn {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {fLim : α → ℝ}
    (hf : ∀ i, IsProbDensityOn μ (f i)) (hfLim : IsProbDensityOn μ fLim)
    (hunif : HasUniformCesaroConvergence f fLim) (s : Set α) :
    Tendsto (inhomCesaroMean (fun i ↦ ∫ x in s, f (i + 1) x ∂μ)) atTop
      (𝓝 (∫ x in s, fLim x ∂μ)) := by
  have hbdd : ∃ M : ℝ, ∀ i, |∫ x in s, f i x ∂μ| ≤ M :=
    ⟨1, fun i ↦ by
      rw [abs_of_nonneg ((hf i).setIntegral_nonneg s)]
      exact (hf i).setIntegral_le_one s⟩
  rw [tendsto_inhomCesaroMean_shift_succ_iff hbdd]
  refine (tendsto_setIntegral_inhomCesaroMean_of_isProbDensityOn hf hfLim hunif s).congr fun n ↦ ?_
  simp only [inhomCesaroMean_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hf i).integrable.integrableOn]

end UniformCesaroAndDensities

end Papers.arxiv_2404_02262
