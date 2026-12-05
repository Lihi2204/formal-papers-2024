module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Zhiyanov, A. V. Shklyaev, "On
   Asymptotic Behavior of Extinction Moment of Critical Bisexual Branching Process in Random
   Environment", arXiv:2411.07737, https://arxiv.org/abs/2411.07737. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2411_07737.Model
public import Papers.arxiv_2411_07737.QuenchedStep
public import Papers.arxiv_2411_07737.RandomWalkHitting

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2411_07737.Auxiliary
import Papers.arxiv_2411_07737.QuenchedBounds
import TauCeti.Probability.Independence.InfinitePi

/-!
# Standard Mating Schemes, Monogamous Critical BBPRE Model, and Errata Counterexamples

Formalizes the three standard mating families from Section 1 of `arXiv:2411.07737v1` (polygamous,
generalized/standard monogamous, and controlled/simple branching mating), constructs a canonical
`compProd` realization of `IsBBPRE` and a genuine two-sex monogamous critical BBPRE inhabiting all
hypotheses of Theorem 1, and proves three genuine-carrier counterexamples for
`README.md#formalization-notes`.

Source correspondence (`arXiv:2411.07737v1`):
- `eq:mating-standard`: `polygamousMating`, `monogamousMating`, `stdMonogamousMating`,
  `not_hasLipApproxMating_polygamousMating`, `hasLipApproxMating_monogamousMating`
- Section 1 controlled branching reduction: `controlledMating`, `simpleBranchingMating`
- Conditions C1–C7 joint realization: `isBBPRE_infinitePi_compProd`,
  `exists_nondegenerate_monogamous_bbpre`
- Source discrepancy counterexamples: `exists_counterexample_single_zeta_step_and_residual_bound`,
  `exists_counterexample_small_alpha_step_and_residual_bound`,
  `exists_counterexample_zero_variance_critical_bbpre`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2411_07737

/-! ### Section 1: Standard Mating Functions and Sharpness of Conditions C2–C4 -/

/-- Unbounded polygamous mating function `L(x, y, z) = x * min 1 y` from `eq:mating-standard`. -/
def polygamousMating (x y : ℕ) (_z : ℝ) : ℕ := x * min 1 y

/-- Unfolding equality for `polygamousMating`. -/
theorem polygamousMating_def : polygamousMating = fun x y _z ↦ x * min 1 y := by rfl

/-- Evaluation of `polygamousMating`. -/
@[simp]
theorem polygamousMating_apply (x y : ℕ) (z : ℝ) : polygamousMating x y z = x * min 1 y := by rfl

/-- Measurability of `z ↦ polygamousMating x y z` for fixed `(x, y)`. -/
theorem measurable_polygamousMating (x y : ℕ) :
    Measurable (fun z ↦ polygamousMating x y z) := measurable_const

/-- Unbounded polygamous mating satisfies superadditivity C1 (`cond:mating-superadditive`). -/
theorem isSuperadditiveMating_polygamousMating : IsSuperadditiveMating polygamousMating := by
  rw [isSuperadditiveMating_iff]; intro x y u v _; simp only [polygamousMating_apply]
  exact (Nat.add_le_add (Nat.mul_le_mul_left x (min_le_min_left 1 (Nat.le_add_right y v)))
    (Nat.mul_le_mul_left u (min_le_min_left 1 (Nat.le_add_left v y)))).trans_eq
    (Nat.add_mul x u _).symm

/-- Unbounded polygamous mating `L(x, y, z) = x * min 1 y` fails Conditions C2–C4
(`HasLipApproxMating`) for every choice of `g`, `lam`, `rho`, and `α`. -/
theorem not_hasLipApproxMating_polygamousMating (g : ℝ → ℝ → ℝ → ℝ) (lam rho : ℝ → ℝ) (α : ℝ) :
    ¬ HasLipApproxMating polygamousMating g lam rho α := by
  intro hg
  have hg10_nn : 0 ≤ g 1 0 0 := hg.g_nonneg 1 0 0 zero_le_one le_rfl
  have hg_x0 : ∀ k : ℕ, g (k : ℝ) 0 0 = (k : ℝ) * g 1 0 0 := fun k ↦ by
    simpa using hg.g_homog (k : ℝ) 1 0 0 (Nat.cast_nonneg k) zero_le_one le_rfl
  have htend_neg : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hg.alpha_lt_one)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hg10_eq : g 1 0 0 = 0 := by
    have hbound : ∀ k : ℕ, g 1 0 0 ≤ rho 0 * ((k + 1 : ℕ) : ℝ) ^ (-(1 - α)) := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have happr := hg.approx_bound (k + 1) 0 0
      rw [polygamousMating_apply, min_eq_right (Nat.zero_le 1), mul_zero, Nat.cast_zero,
        zero_sub, abs_neg, hg_x0 (k + 1), abs_mul, abs_of_pos hk_pos, abs_of_nonneg hg10_nn,
        add_zero] at happr
      calc g 1 0 0 ≤ (rho 0 * ((k + 1 : ℕ) : ℝ) ^ α) / ((k + 1 : ℕ) : ℝ) :=
            (le_div_iff₀ hk_pos).mpr (by linarith)
        _ = rho 0 * ((k + 1 : ℕ) : ℝ) ^ (-(1 - α)) := by
            rw [neg_sub, Real.rpow_sub hk_pos, Real.rpow_one]; ring
    exact le_antisymm
      (ge_of_tendsto (by simpa using htend_neg.const_mul (rho 0)) (Eventually.of_forall hbound))
      hg10_nn
  have hg_x1_le : ∀ k : ℕ, g (k : ℝ) 1 0 ≤ lam 0 := fun k ↦ by
    have hlip := hg.g_lip (k : ℝ) 1 (k : ℝ) 0 0 (Nat.cast_nonneg k) zero_le_one
      (Nat.cast_nonneg k) le_rfl
    rwa [hg_x0 k, hg10_eq, mul_zero, sub_zero, sub_self, abs_zero, zero_add, sub_zero, abs_one,
      mul_one, abs_of_nonneg (hg.g_nonneg (k : ℝ) 1 0 (Nat.cast_nonneg k) zero_le_one)] at hlip
  have h_one_le : ∀ k : ℕ, (1 : ℝ) ≤ (1 + lam 0) * (((k + 1 : ℕ) : ℝ))⁻¹ +
      rho 0 * ((k + 1 : ℕ) : ℝ) ^ (-(1 - α)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have happr := hg.approx_bound k 1 0
    rw [show polygamousMating k 1 0 = k by simp, Nat.cast_one] at happr
    have hsum : ((k + 1 : ℕ) : ℝ) ≤ (1 + lam 0) + rho 0 * ((k + 1 : ℕ) : ℝ) ^ α := by
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
      linarith [le_abs_self ((k : ℝ) - g (k : ℝ) 1 0), hg_x1_le k]
    calc (1 : ℝ) = ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := (div_self hk_pos.ne').symm
      _ ≤ ((1 + lam 0) + rho 0 * ((k + 1 : ℕ) : ℝ) ^ α) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hsum hk_pos.le
      _ = (1 + lam 0) * (((k + 1 : ℕ) : ℝ))⁻¹ + rho 0 * ((k + 1 : ℕ) : ℝ) ^ (-(1 - α)) := by
          rw [neg_sub, Real.rpow_sub hk_pos, Real.rpow_one]; ring
  have htend_rhs : Tendsto (fun k : ℕ ↦ (1 + lam 0) * (((k + 1 : ℕ) : ℝ))⁻¹ +
      rho 0 * ((k + 1 : ℕ) : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (h1.const_mul (1 + lam 0)).add (htend_neg.const_mul (rho 0))
  linarith [ge_of_tendsto htend_rhs (Eventually.of_forall h_one_le)]

/-- Generalized monogamous (bounded-harem) mating `L(x, y, z) = min x (y * d z)` from
`eq:mating-standard`. -/
def monogamousMating (d : ℝ → ℕ) (x y : ℕ) (z : ℝ) : ℕ := min x (y * d z)

/-- Unfolding equality for `monogamousMating`. -/
theorem monogamousMating_def (d : ℝ → ℕ) :
    monogamousMating d = fun x y z ↦ min x (y * d z) := by rfl

/-- Evaluation of `monogamousMating`. -/
@[simp]
theorem monogamousMating_apply (d : ℝ → ℕ) (x y : ℕ) (z : ℝ) :
    monogamousMating d x y z = min x (y * d z) := by rfl

/-- Measurability of `z ↦ monogamousMating d x y z` when `d` is measurable. -/
theorem measurable_monogamousMating {d : ℝ → ℕ} (hd : Measurable d) (x y : ℕ) :
    Measurable (fun z ↦ monogamousMating d x y z) :=
  measurable_const.min (measurable_const.mul hd)

/-- Generalized monogamous mating satisfies superadditivity C1 for any `d : ℝ → ℕ`. -/
theorem isSuperadditiveMating_monogamousMating (d : ℝ → ℕ) :
    IsSuperadditiveMating (monogamousMating d) := by
  rw [isSuperadditiveMating_iff]; intro x y u v z
  simp only [monogamousMating_apply, Nat.add_mul]; omega

private theorem abs_min_sub_min_le (a b c e : ℝ) :
    |min a b - min c e| ≤ |a - c| + |b - e| := by
  rw [abs_le]; constructor
  · have h1 : min c e - min a b ≤ |c - a| + |e - b| := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab]
        exact (sub_le_sub_right (min_le_left c e) a).trans
          ((le_abs_self (c - a)).trans (le_add_of_nonneg_right (abs_nonneg _)))
      · rw [min_eq_right hba]
        exact (sub_le_sub_right (min_le_right c e) b).trans
          ((le_abs_self (e - b)).trans (le_add_of_nonneg_left (abs_nonneg _)))
    rw [abs_sub_comm c a, abs_sub_comm e b] at h1; linarith
  · rcases le_total c e with hce | hec
    · rw [min_eq_left hce]
      exact (sub_le_sub_right (min_le_left a b) c).trans
        ((le_abs_self (a - c)).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · rw [min_eq_right hec]
      exact (sub_le_sub_right (min_le_right a b) e).trans
        ((le_abs_self (b - e)).trans (le_add_of_nonneg_left (abs_nonneg _)))

/-- Generalized monogamous mating satisfies Conditions C2–C4 (`HasLipApproxMating`) for every
`0 < α < 1` and measurable `d : ℝ → ℕ`. -/
theorem hasLipApproxMating_monogamousMating {d : ℝ → ℕ} (hd : Measurable d) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasLipApproxMating (monogamousMating d) (fun x y z ↦ min x (y * (d z : ℝ)))
      (fun z ↦ max 1 (d z : ℝ)) (fun _ ↦ 1) α where
  alpha_pos := hα₀
  alpha_lt_one := hα₁
  measurable_lam := measurable_const.max (measurable_from_top.comp hd)
  lam_pos z := lt_of_lt_of_le zero_lt_one (le_max_left 1 (d z : ℝ))
  measurable_rho := measurable_const
  rho_pos _ := zero_lt_one
  g_nonneg _ _ z hx hy := le_min hx (mul_nonneg hy (Nat.cast_nonneg (d z)))
  g_lip x y u v z _ _ _ _ := by
    have hb : |y * (d z : ℝ) - v * (d z : ℝ)| = (d z : ℝ) * |y - v| := by
      rw [← sub_mul, abs_mul, mul_comm, abs_of_nonneg (Nat.cast_nonneg (d z))]
    calc |min x (y * (d z : ℝ)) - min u (v * (d z : ℝ))|
        ≤ 1 * |x - u| + (d z : ℝ) * |y - v| := by
          simpa [hb, one_mul] using abs_min_sub_min_le x (y * (d z : ℝ)) u (v * (d z : ℝ))
      _ ≤ max 1 (d z : ℝ) * |x - u| + max 1 (d z : ℝ) * |y - v| :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = max 1 (d z : ℝ) * (|x - u| + |y - v|) := by ring
  g_homog t x y z ht _ _ := by rw [mul_assoc t y (d z : ℝ), ← mul_min_of_nonneg _ _ ht]
  approx_bound x y z := by
    simp only [monogamousMating_apply, Nat.cast_min, Nat.cast_mul, sub_self, abs_zero, one_mul]
    exact Real.rpow_nonneg (by positivity) α

/-- Standard one-to-one monogamous mating function `L(x, y, z) = min x y` (`d(z) = 1`). -/
def stdMonogamousMating : ℕ → ℕ → ℝ → ℕ := monogamousMating (fun _ ↦ 1)

/-- Unfolding equality for `stdMonogamousMating`. -/
theorem stdMonogamousMating_def : stdMonogamousMating = monogamousMating (fun _ ↦ 1) := by rfl

/-- Evaluation of `stdMonogamousMating`. -/
@[simp]
theorem stdMonogamousMating_apply (x y : ℕ) (z : ℝ) :
    stdMonogamousMating x y z = min x y := by simp [stdMonogamousMating_def]

/-- Measurability of `z ↦ stdMonogamousMating x y z`. -/
theorem measurable_stdMonogamousMating (x y : ℕ) :
    Measurable (fun z ↦ stdMonogamousMating x y z) :=
  measurable_monogamousMating measurable_const x y

/-- Standard monogamous mating satisfies superadditivity C1. -/
theorem isSuperadditiveMating_stdMonogamousMating :
    IsSuperadditiveMating stdMonogamousMating := isSuperadditiveMating_monogamousMating (fun _ ↦ 1)

/-- Standard monogamous mating satisfies Conditions C2–C4 with `g(x, y, z) = min x y`,
`λ(z) = 1`, and `ρ(z) = 1` for every `0 < α < 1`. -/
theorem hasLipApproxMating_stdMonogamousMating {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasLipApproxMating stdMonogamousMating (fun x y _ ↦ min x y) (fun _ ↦ 1) (fun _ ↦ 1) α := by
  simpa [stdMonogamousMating_def] using
    hasLipApproxMating_monogamousMating (d := fun _ ↦ 1) measurable_const hα₀ hα₁

/-- Controlled branching mating function `L(x, y, z) = h x z` (`paper.tex` lines 214–218). -/
def controlledMating (h : ℕ → ℝ → ℕ) (x _y : ℕ) (z : ℝ) : ℕ := h x z

/-- Unfolding equality for `controlledMating`. -/
theorem controlledMating_def (h : ℕ → ℝ → ℕ) :
    controlledMating h = fun x _y z ↦ h x z := by rfl

/-- Evaluation of `controlledMating`. -/
@[simp]
theorem controlledMating_apply (h : ℕ → ℝ → ℕ) (x y : ℕ) (z : ℝ) :
    controlledMating h x y z = h x z := by rfl

/-- Measurability of `controlledMating h` when each `h x` is measurable. -/
theorem measurable_controlledMating {h : ℕ → ℝ → ℕ} (hh : ∀ x : ℕ, Measurable (h x)) (x y : ℕ) :
    Measurable (fun z ↦ controlledMating h x y z) := hh x

/-- Characterization of superadditivity C1 for `controlledMating h`. -/
theorem isSuperadditiveMating_controlledMating_iff {h : ℕ → ℝ → ℕ} :
    IsSuperadditiveMating (controlledMating h) ↔
      ∀ x u : ℕ, ∀ z : ℝ, h x z + h u z ≤ h (x + u) z := by simp [isSuperadditiveMating_iff]

/-- Simple asexual branching mating function `L(x, y, z) = x`. -/
def simpleBranchingMating : ℕ → ℕ → ℝ → ℕ := controlledMating (fun x _ ↦ x)

/-- Unfolding equality for `simpleBranchingMating`. -/
theorem simpleBranchingMating_def :
    simpleBranchingMating = controlledMating (fun x _ ↦ x) := by rfl

/-- Evaluation of `simpleBranchingMating`. -/
@[simp]
theorem simpleBranchingMating_apply (x y : ℕ) (z : ℝ) : simpleBranchingMating x y z = x := by rfl

/-- Measurability of `simpleBranchingMating`. -/
theorem measurable_simpleBranchingMating (x y : ℕ) :
    Measurable (fun z ↦ simpleBranchingMating x y z) := measurable_const

/-- `simpleBranchingMating` satisfies superadditivity C1 with equality. -/
theorem isSuperadditiveMating_simpleBranchingMating :
    IsSuperadditiveMating simpleBranchingMating := by simp [isSuperadditiveMating_iff]

/-- `simpleBranchingMating` satisfies Conditions C2–C4 for every `0 < α < 1`. -/
theorem hasLipApproxMating_simpleBranchingMating {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasLipApproxMating simpleBranchingMating (fun x _ _ ↦ x) (fun _ ↦ 1) (fun _ ↦ 1) α :=
  ⟨hα₀, hα₁, measurable_const, fun _ ↦ zero_lt_one, measurable_const, fun _ ↦ zero_lt_one,
    fun x _ _ hx _ ↦ hx,
    fun _ y _ v _ _ _ _ _ ↦ by rw [one_mul]; exact le_add_of_nonneg_right (abs_nonneg (y - v)),
    fun _ _ _ _ _ _ _ ↦ rfl, fun x y _ ↦ by
      simp only [simpleBranchingMating_apply, sub_self, abs_zero, one_mul]
      exact Real.rpow_nonneg (by positivity) α⟩

/-! ### Section 2: Canonical `compProd` Realization and Two-Sex Monogamous Critical BBPRE -/

private abbrev CanonicalSample : Type := (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ)

private def canEta (n : ℕ) (ω : CanonicalSample) : ℝ := ω.1 n
private def canF (n j : ℕ) (ω : CanonicalSample) : ℕ := (ω.2 n j).1
private def canM (n j : ℕ) (ω : CanonicalSample) : ℕ := (ω.2 n j).2

private def canMeasure (μ0 : Measure ℝ) (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    Measure CanonicalSample :=
  (Measure.infinitePi fun _ : ℕ ↦ μ0).compProd (offspringProductKernel κ)

private instance instIsProbabilityMeasureCanMeasure (μ0 : Measure ℝ) [IsProbabilityMeasure μ0]
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    IsProbabilityMeasure (canMeasure μ0 κ) := by unfold canMeasure; infer_instance

private theorem envSeq_canEta_eq : envSeq canEta = Prod.fst := by ext ω n; simp [canEta]

private theorem offspringArray_canFM_eq : offspringArray canF canM = Prod.snd := by
  ext ω n j <;> simp [canF, canM]

private theorem map_envSeq_canMeasure (μ0 : Measure ℝ) [IsProbabilityMeasure μ0]
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    (canMeasure μ0 κ).map (envSeq canEta) = Measure.infinitePi fun _ : ℕ ↦ μ0 := by
  rw [envSeq_canEta_eq]
  exact Measure.fst_compProd (Measure.infinitePi fun _ : ℕ ↦ μ0) (offspringProductKernel κ)

private theorem map_canEta_eq (μ0 : Measure ℝ) [IsProbabilityMeasure μ0]
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] (n : ℕ) :
    (canMeasure μ0 κ).map (canEta n) = μ0 := by
  have heq : canEta n = (fun e : ℕ → ℝ ↦ e n) ∘ Prod.fst := rfl
  rw [heq, ← Measure.map_map (measurable_pi_apply n) measurable_fst,
    ← envSeq_canEta_eq, map_envSeq_canMeasure, Measure.infinitePi_map_eval]

/-- Canonical probability-space realization of `IsBBPRE` on `(ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ)` from any
single-step environment probability distribution `μ0` and Markov offspring kernel `κ`. -/
theorem isBBPRE_infinitePi_compProd (μ0 : Measure ℝ) [IsProbabilityMeasure μ0]
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    IsBBPRE ((Measure.infinitePi fun _ : ℕ ↦ μ0).compProd (offspringProductKernel κ))
      (fun n ω ↦ ω.1 n) (fun n j ω ↦ (ω.2 n j).1) (fun n j ω ↦ (ω.2 n j).2) κ := by
  change IsBBPRE (canMeasure μ0 κ) canEta canF canM κ
  have hη : ∀ n : ℕ, Measurable (canEta n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hF : ∀ n j : ℕ, Measurable (canF n j) := fun n j ↦
    measurable_fst.comp ((measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_snd))
  have hM : ∀ n j : ℕ, Measurable (canM n j) := fun n j ↦
    measurable_snd.comp ((measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_snd))
  refine ⟨hη, hF, hM, ?_, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hη]
    have hfun : (fun (ω : CanonicalSample) (n : ℕ) ↦ canEta n ω) = envSeq canEta := by
      ext ω n; simp [canEta]
    rw [hfun, map_envSeq_canMeasure]; simp_rw [map_canEta_eq]
  · exact fun n ↦ ⟨(hη n).aemeasurable, (hη 0).aemeasurable, by rw [map_canEta_eq, map_canEta_eq]⟩
  · have hX : Measurable (envSeq canEta) := envSeq_canEta_eq ▸ measurable_fst
    have hY : Measurable (offspringArray canF canM) := offspringArray_canFM_eq ▸ measurable_snd
    have hid : (fun ω : CanonicalSample ↦ (envSeq canEta ω, offspringArray canF canM ω)) = id := by
      rw [envSeq_canEta_eq, offspringArray_canFM_eq]; ext ⟨_, _⟩ <;> rfl
    have hcomp : (canMeasure μ0 κ).map
          (fun ω ↦ (envSeq canEta ω, offspringArray canF canM ω)) =
        ((canMeasure μ0 κ).map (envSeq canEta)).compProd (offspringProductKernel κ) := by
      rw [hid, Measure.map_id, map_envSeq_canMeasure, canMeasure]
    filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY hcomp] with e he
    rw [he, offspringProductKernel_apply]

private theorem integrable_comp_canEta_zero {μ0 : Measure ℝ} [IsProbabilityMeasure μ0]
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {f : ℝ → ℝ} (hf : Integrable f μ0) :
    Integrable (fun ω ↦ f (canEta 0 ω)) (canMeasure μ0 κ) := by
  have hη0 : Measurable (canEta 0) := (measurable_pi_apply 0).comp measurable_fst
  have hm : AEStronglyMeasurable f ((canMeasure μ0 κ).map (canEta 0)) := by
    rw [map_canEta_eq]; exact hf.aestronglyMeasurable
  exact (integrable_map_measure hm hη0.aemeasurable).mp (by rwa [map_canEta_eq])

private theorem integral_comp_canEta_zero {μ0 : Measure ℝ} [IsProbabilityMeasure μ0]
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ0) :
    ∫ ω, f (canEta 0 ω) ∂(canMeasure μ0 κ) = ∫ z, f z ∂μ0 := by
  have hη0 : Measurable (canEta 0) := (measurable_pi_apply 0).comp measurable_fst
  rw [← integral_map hη0.aemeasurable (by rwa [map_canEta_eq]), map_canEta_eq]

private theorem variance_comp_canEta_zero {μ0 : Measure ℝ} [IsProbabilityMeasure μ0]
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun z ↦ f z ^ 2) μ0) :
    Var[fun ω ↦ f (canEta 0 ω); canMeasure μ0 κ] =
      (∫ z, f z ^ 2 ∂μ0) - (∫ z, f z ∂μ0) ^ 2 := by
  have hη0 : Measurable (canEta 0) := (measurable_pi_apply 0).comp measurable_fst
  have hL2 : MemLp (fun ω ↦ f (canEta 0 ω)) 2 (canMeasure μ0 κ) :=
    (memLp_two_iff_integrable_sq (hf_meas.comp hη0).aestronglyMeasurable).mpr
      (integrable_comp_canEta_zero (f := fun z ↦ f z ^ 2) hf_sq)
  rw [variance_eq_sub hL2]
  change (∫ ω, f (canEta 0 ω) ^ 2 ∂(canMeasure μ0 κ)) -
    (∫ ω, f (canEta 0 ω) ∂(canMeasure μ0 κ)) ^ 2 = _
  rw [integral_comp_canEta_zero (f := fun z ↦ f z ^ 2) (hf_meas.pow_const 2).aestronglyMeasurable,
    integral_comp_canEta_zero hf_meas.aestronglyMeasurable]

private theorem map_envSeq_eval_zero_singleton (μ0 : Measure ℝ) [IsProbabilityMeasure μ0]
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] (z₀ : ℝ) :
    ((canMeasure μ0 κ).map (envSeq canEta)) {e : ℕ → ℝ | e 0 = z₀} = μ0 {z₀} := by
  rw [map_envSeq_canMeasure, show {e : ℕ → ℝ | e 0 = z₀} = (fun e ↦ e 0) ⁻¹' {z₀} from rfl,
    ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton z₀),
    Measure.infinitePi_map_eval]

private theorem offspringProductMeasure_map_eval_pair (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ]
    (e : ℕ → ℝ) (n j : ℕ) :
    (offspringProductMeasure κ e).map (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n j) = κ (e n) := by
  rw [show (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n j) =
      (fun g_o : ℕ → ℕ × ℕ ↦ g_o j) ∘ (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n) from rfl,
    ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply n),
    offspringProductMeasure_map_eval, Measure.infinitePi_map_eval]

private theorem not_ae_condDistrib_le_of_viol {μ0 : Measure ℝ} [IsProbabilityMeasure μ0]
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {E : Set (ℕ → ℝ)}
    (hE : ((canMeasure μ0 κ).map (envSeq canEta)) E ≠ 0)
    (Φ Ψ : (ℕ → ℝ) → Measure (ℕ → ℕ → ℕ × ℕ) → ℝ)
    (hviol : ∀ e ∈ E, Ψ e (offspringProductMeasure κ e) < Φ e (offspringProductMeasure κ e)) :
    ¬ ∀ᵐ e ∂((canMeasure μ0 κ).map (envSeq canEta)),
      Φ e (condDistrib (offspringArray canF canM) (envSeq canEta) (canMeasure μ0 κ) e) ≤
        Ψ e (condDistrib (offspringArray canF canM) (envSeq canEta) (canMeasure μ0 κ) e) := by
  intro hae
  have hBB : IsBBPRE (canMeasure μ0 κ) canEta canF canM κ := isBBPRE_infinitePi_compProd μ0 κ
  have hae' : ∀ᵐ e ∂((canMeasure μ0 κ).map (envSeq canEta)),
      Φ e (offspringProductMeasure κ e) ≤ Ψ e (offspringProductMeasure κ e) := by
    filter_upwards [hae, hBB.condDistrib_offspring] with e h1 h2
    rwa [h2] at h1
  exact hE (measure_mono_null (fun e he ↦ not_le.mpr (hviol e he)) (ae_iff.mp hae'))

private def mixMeasure {α : Type*} [MeasurableSpace α] (p : ℝ) (μ ν : Measure α) : Measure α :=
  ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν

private theorem isProbabilityMeasure_mixMeasure {α : Type*} [MeasurableSpace α]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mixMeasure p μ ν) := by
  refine ⟨?_⟩
  simp only [mixMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

private theorem integrable_mixMeasure {α : Type*} [MeasurableSpace α] {p : ℝ}
    {μ ν : Measure α} {f : α → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable f (mixMeasure p μ ν) :=
  (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure (hν.smul_measure ENNReal.ofReal_ne_top)

private theorem integral_mixMeasure {α : Type*} [MeasurableSpace α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {μ ν : Measure α} {f : α → ℝ}
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ x, f x ∂(mixMeasure p μ ν) = (1 - p) * (∫ x, f x ∂μ) + p * (∫ x, f x ∂ν) := by
  rw [mixMeasure, integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0,
    smul_eq_mul, smul_eq_mul]

private def twoPointUniform {α : Type*} [MeasurableSpace α] (a b : α) : Measure α :=
  mixMeasure (1 / 2) (Measure.dirac a) (Measure.dirac b)

private instance instIsProbabilityMeasureTwoPointUniform {α : Type*} [MeasurableSpace α]
    (a b : α) : IsProbabilityMeasure (twoPointUniform a b) :=
  isProbabilityMeasure_mixMeasure (by norm_num) (by norm_num) _ _

private theorem integrable_twoPointUniform {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : α) (f : α → ℝ) : Integrable f (twoPointUniform a b) :=
  integrable_mixMeasure (integrable_dirac (by simp)) (integrable_dirac (by simp))

private theorem integral_twoPointUniform {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : α) (f : α → ℝ) :
    ∫ x, f x ∂(twoPointUniform a b) = (f a + f b) / 2 := by
  rw [twoPointUniform, integral_mixMeasure (by norm_num) (by norm_num)
    (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  ring

private def fourPointUniform {α : Type*} [MeasurableSpace α] (a b c d : α) : Measure α :=
  mixMeasure (1 / 2) (twoPointUniform a b) (twoPointUniform c d)

private instance instIsProbabilityMeasureFourPointUniform {α : Type*} [MeasurableSpace α]
    (a b c d : α) : IsProbabilityMeasure (fourPointUniform a b c d) :=
  isProbabilityMeasure_mixMeasure (by norm_num) (by norm_num) _ _

private theorem integrable_fourPointUniform {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b c d : α) (f : α → ℝ) :
    Integrable f (fourPointUniform a b c d) :=
  integrable_mixMeasure (integrable_twoPointUniform a b f) (integrable_twoPointUniform c d f)

private theorem integral_fourPointUniform {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b c d : α) (f : α → ℝ) :
    ∫ x, f x ∂(fourPointUniform a b c d) = (f a + f b + f c + f d) / 4 := by
  rw [fourPointUniform, integral_mixMeasure (by norm_num) (by norm_num)
    (integrable_twoPointUniform a b f) (integrable_twoPointUniform c d f),
    integral_twoPointUniform, integral_twoPointUniform]; ring

private theorem fourPointUniform_ge_quarter_second {α : Type*} [MeasurableSpace α]
    (a b c d : α) {D : Set α} (hD : MeasurableSet D) (hb : b ∈ D) :
    ENNReal.ofReal (1 / 4) ≤ fourPointUniform a b c d D := by
  have hc : ENNReal.ofReal (1 - 1 / 2) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hdir : Measure.dirac b D = 1 := by
    rw [Measure.dirac_apply' _ hD, Set.indicator_of_mem hb, Pi.one_apply]
  simp only [fourPointUniform, twoPointUniform, mixMeasure, add_apply, smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (1 / 4) =
        ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal (1 / 2) * Measure.dirac b D) := by
          rw [hdir, mul_one, hc]
    _ ≤ ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal (1 - 1 / 2) * Measure.dirac a D +
          ENNReal.ofReal (1 / 2) * Measure.dirac b D) := by gcongr; exact le_add_self
    _ ≤ _ := le_self_add

private theorem symTwoPoint_critical_moments {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    (hκ_int : ∀ (z : ℝ) (f : ℕ × ℕ → ℝ), Integrable f (κ z))
    (hmean_cond : ∀ z : ℝ, condMeanFst κ z = (if 0 ≤ z then 2 else 1 / 2) ∧
      condMeanSnd κ z = (if 0 ≤ z then 2 else 1 / 2))
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) :
    let P := canMeasure (twoPointUniform 1 (-1)) κ
    let g : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ min x y
    HasFiniteOffspringMoments P canEta κ β ∧
      HasFiniteEnvMoments P canEta (fun _ ↦ 1) (fun _ ↦ 1) g κ α β ∧
      IsCriticalNonDegenerate P canEta g κ ∧
      Var[fun ω ↦ xiFn g κ (canEta 0 ω); P] = (Real.log 2) ^ 2 := by
  intro P g
  have hg := hasLipApproxMating_stdMonogamousMating hα₀ hα₁
  have hg_pos : ∀ z : ℝ, 0 < g (condMeanFst κ z) (condMeanSnd κ z) z := fun z ↦ by
    obtain ⟨h1, h2⟩ := hmean_cond z; dsimp only [g]; rw [h1, h2]; split_ifs <;> norm_num
  have hxi : ∀ z : ℝ, xiFn g κ z = if 0 ≤ z then Real.log 2 else -Real.log 2 := fun z ↦ by
    obtain ⟨h1, h2⟩ := hmean_cond z; rw [xiFn_apply, h1, h2]; split_ifs with hz
    · simp [g]
    · simp only [g, min_self, one_div, Real.log_inv]
  have hmean : ∫ ω, xiFn g κ (canEta 0 ω) ∂P = 0 := by
    rw [integral_comp_canEta_zero
      (hg.measurable_xiFn measurable_stdMonogamousMating κ).aestronglyMeasurable,
      integral_twoPointUniform, hxi 1, hxi (-1)]; norm_num
  have hvar : Var[fun ω ↦ xiFn g κ (canEta 0 ω); P] = (Real.log 2) ^ 2 := by
    rw [variance_comp_canEta_zero (hg.measurable_xiFn measurable_stdMonogamousMating κ)
      (integrable_twoPointUniform 1 (-1) _),
      integral_twoPointUniform 1 (-1) (fun z ↦ xiFn g κ z ^ 2),
      integral_twoPointUniform 1 (-1) (xiFn g κ), hxi 1, hxi (-1)]
    simp only [zero_le_one, ↓reduceIte, show ¬ (0 : ℝ) ≤ -1 by norm_num]; ring
  exact ⟨⟨hβ, Eventually.of_forall fun z ↦ ⟨hκ_int z _, hκ_int z _⟩⟩,
    ⟨Eventually.of_forall hg_pos, Eventually.of_forall fun z ↦ ⟨hκ_int z _, hκ_int z _⟩,
      integrable_comp_canEta_zero (f := fun z ↦ |xiFn g κ z| ^ (1 + β))
        (integrable_twoPointUniform 1 (-1) _),
      integrable_comp_canEta_zero (f := fun z ↦ |zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ α z| ^ (1 + β))
        (integrable_twoPointUniform 1 (-1) _)⟩,
    ⟨hmean, hvar ▸ sq_pos_of_pos (Real.log_pos one_lt_two)⟩, hvar⟩

private def monogamousKernel : Kernel ℝ (ℕ × ℕ) :=
  Kernel.piecewise (s := Set.Ici (0 : ℝ)) measurableSet_Ici
    (Kernel.const ℝ (fourPointUniform (0, 0) (0, 4) (4, 0) (4, 4)))
    (Kernel.const ℝ (fourPointUniform (0, 0) (0, 1) (1, 0) (1, 1)))

private instance instIsMarkovKernelMonogamousKernel : IsMarkovKernel monogamousKernel := by
  unfold monogamousKernel; infer_instance

private theorem monogamousKernel_apply_nonneg {z : ℝ} (hz : 0 ≤ z) :
    monogamousKernel z = fourPointUniform (0, 0) (0, 4) (4, 0) (4, 4) := by
  simp [monogamousKernel, Kernel.piecewise_apply, hz]

private theorem monogamousKernel_apply_neg {z : ℝ} (hz : z < 0) :
    monogamousKernel z = fourPointUniform (0, 0) (0, 1) (1, 0) (1, 1) := by
  simp [monogamousKernel, Kernel.piecewise_apply, not_le.mpr hz]

private theorem condMean_monogamousKernel (z : ℝ) :
    condMeanFst monogamousKernel z = (if 0 ≤ z then 2 else 1 / 2) ∧
      condMeanSnd monogamousKernel z = (if 0 ≤ z then 2 else 1 / 2) := by
  rcases le_or_gt 0 z with hz | hz
  · simp only [condMeanFst_apply, condMeanSnd_apply, monogamousKernel_apply_nonneg hz, hz,
      ↓reduceIte, integral_fourPointUniform]; norm_num
  · simp only [condMeanFst_apply, condMeanSnd_apply, monogamousKernel_apply_neg hz,
      not_le.mpr hz, ↓reduceIte, integral_fourPointUniform]; norm_num

/-- Joint non-vacuity and genuine two-sex realization of Theorem 1 on `stdMonogamousMating`:
there exists a probability space and genuine two-sex critical BBPRE satisfying `IsBBPRE`,
`IsSuperadditiveMating`, `HasLipApproxMating` (`α = 1 / 2`), `HasFiniteOffspringMoments` and
`HasFiniteEnvMoments` (`β = 2` and `β = 3`, with `1 < α⁻¹ = 2 < 3`), `IsCriticalNonDegenerate`
with explicit positive walk variance `(Real.log 2) ^ 2`, and non-zero probability of unequal
female and male offspring counts (`P {ω | F 0 0 ω ≠ M 0 0 ω} ≠ 0`). -/
theorem exists_nondegenerate_monogamous_bbpre :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : ℕ → Ω → ℝ) (F M : ℕ → ℕ → Ω → ℕ)
      (κ : Kernel ℝ (ℕ × ℕ)) (_ : IsMarkovKernel κ),
      IsBBPRE P η F M κ ∧ IsSuperadditiveMating stdMonogamousMating ∧
      (∀ x y : ℕ, Measurable (fun z ↦ stdMonogamousMating x y z)) ∧
      HasLipApproxMating stdMonogamousMating
        (fun x y _ ↦ min x y) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∧
      HasFiniteOffspringMoments P η κ 2 ∧
      HasFiniteEnvMoments P η (fun _ ↦ 1) (fun _ ↦ 1) (fun x y _ ↦ min x y) κ (1 / 2) 2 ∧
      HasFiniteOffspringMoments P η κ 3 ∧
      HasFiniteEnvMoments P η (fun _ ↦ 1) (fun _ ↦ 1) (fun x y _ ↦ min x y) κ (1 / 2) 3 ∧
      IsCriticalNonDegenerate P η (fun x y _ ↦ min x y) κ ∧
      Var[fun ω ↦ xiFn (fun x y _ ↦ min x y) κ (η 0 ω); P] = (Real.log 2) ^ 2 ∧
      P {ω | F 0 0 ω ≠ M 0 0 ω} ≠ 0 := by
  let μ0 : Measure ℝ := twoPointUniform 1 (-1)
  let κ := monogamousKernel
  let P := canMeasure μ0 κ
  have hκ_int : ∀ (z : ℝ) (f : ℕ × ℕ → ℝ), Integrable f (κ z) := fun z f ↦ by
    rcases le_or_gt 0 z with hz | hz
    · rw [monogamousKernel_apply_nonneg hz]; exact integrable_fourPointUniform _ _ _ _ f
    · rw [monogamousKernel_apply_neg hz]; exact integrable_fourPointUniform _ _ _ _ f
  obtain ⟨hC5_2, hEnv_2, hCrit, hvar⟩ := symTwoPoint_critical_moments hκ_int
    condMean_monogamousKernel (α := 1 / 2) (β := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hC5_3, hEnv_3, _, _⟩ := symTwoPoint_critical_moments hκ_int
    condMean_monogamousKernel (α := 1 / 2) (β := 3) (by norm_num) (by norm_num) (by norm_num)
  have hasym : P {ω | canF 0 0 ω ≠ canM 0 0 ω} ≠ 0 := by
    let D : Set (ℕ × ℕ) := {p | p.1 ≠ p.2}
    let B : Set (ℕ → ℕ → ℕ × ℕ) := (fun o ↦ o 0 0) ⁻¹' D
    have hD_meas : MeasurableSet D := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have ho00 : Measurable (fun o : ℕ → ℕ → ℕ × ℕ ↦ o 0 0) :=
      (measurable_pi_apply 0).comp (measurable_pi_apply 0)
    have hPe_B : ∀ e : ℕ → ℝ, ENNReal.ofReal (1 / 4) ≤ offspringProductKernel κ e B := fun e ↦ by
      rw [offspringProductKernel_apply, show B = (fun o : ℕ → ℕ → ℕ × ℕ ↦ o 0 0) ⁻¹' D from rfl,
        ← Measure.map_apply ho00 hD_meas, offspringProductMeasure_map_eval_pair]
      rcases le_or_gt 0 (e 0) with hz | hz
      · rw [monogamousKernel_apply_nonneg hz]
        exact fourPointUniform_ge_quarter_second _ _ _ _ hD_meas (by simp [D])
      · rw [monogamousKernel_apply_neg hz]
        exact fourPointUniform_ge_quarter_second _ _ _ _ hD_meas (by simp [D])
    refine (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)) ?_).ne'
    rw [show {ω : CanonicalSample | canF 0 0 ω ≠ canM 0 0 ω} = Set.univ ×ˢ B by
      ext ⟨_, _⟩; simp [canF, canM, B, D]]
    change _ ≤ ((Measure.infinitePi fun _ : ℕ ↦ μ0).compProd (offspringProductKernel κ))
      (Set.univ ×ˢ B)
    rw [Measure.compProd_apply_prod MeasurableSet.univ (hD_meas.preimage ho00), setLIntegral_univ,
      show ENNReal.ofReal (1 / 4) =
        ∫⁻ _, ENNReal.ofReal (1 / 4) ∂(Measure.infinitePi fun _ : ℕ ↦ μ0) by
        rw [lintegral_const, measure_univ, mul_one]]
    exact lintegral_mono hPe_B
  exact ⟨CanonicalSample, inferInstance, P, inferInstance, canEta, canF, canM, κ, inferInstance,
    isBBPRE_infinitePi_compProd μ0 κ, isSuperadditiveMating_stdMonogamousMating,
    measurable_stdMonogamousMating,
    hasLipApproxMating_stdMonogamousMating (by norm_num) (by norm_num),
    hC5_2, hEnv_2, hC5_3, hEnv_3, hCrit, hvar, hasym⟩

/-! ### Section 3: Genuine-Carrier Counterexamples for `README.md#formalization-notes` -/

/-! #### Counterexample 1: `exp(zetaFn ...)` vs `exp(2 * zetaFn ...)` in Lemmas 4 and 6 -/

private def c1Scale (z : ℝ) : ℕ := ⌊max 0 z⌋₊ + 1

private theorem measurable_c1Scale : Measurable c1Scale :=
  ((measurable_const.max measurable_id).nat_floor).add measurable_const

private theorem c1Scale_pos (z : ℝ) : 1 ≤ c1Scale z := Nat.succ_pos _
private theorem c1Scale_of_neg {z : ℝ} (hz : z < 0) : c1Scale z = 1 := by
  simp [c1Scale, max_eq_left hz.le]
private theorem c1Scale_of_nonneg {z : ℝ} (hz : 0 ≤ z) : c1Scale z = ⌊z⌋₊ + 1 := by
  simp [c1Scale, max_eq_right hz]
private theorem c1Scale_natCast (k : ℕ) : c1Scale (k : ℝ) = k + 1 := by
  rw [c1Scale_of_nonneg (Nat.cast_nonneg k), Nat.floor_natCast]

private def c1Mating (x y : ℕ) (z : ℝ) : ℕ := c1Scale z * min x y
private def c1G (x y z : ℝ) : ℝ := (c1Scale z : ℝ) * min x y
private def c1Lam (z : ℝ) : ℝ := (c1Scale z : ℝ)
private def c1Rho (_ : ℝ) : ℝ := 1

private theorem isSuperadditiveMating_c1Mating : IsSuperadditiveMating c1Mating := by
  rw [isSuperadditiveMating_iff]; intro x y u v z
  simp only [c1Mating, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

private theorem measurable_c1Mating (x y : ℕ) : Measurable (fun z ↦ c1Mating x y z) :=
  measurable_c1Scale.mul measurable_const

private theorem hasLipApproxMating_c1 : HasLipApproxMating c1Mating c1G c1Lam c1Rho (1 / 2) :=
  ⟨by norm_num, by norm_num, measurable_from_top.comp measurable_c1Scale,
    fun z ↦ Nat.cast_pos.mpr (c1Scale_pos z), measurable_const, fun _ ↦ zero_lt_one,
    fun _ _ z hx hy ↦ mul_nonneg (Nat.cast_nonneg (c1Scale z)) (le_min hx hy),
    fun x y u v z _ _ _ _ ↦ by
      dsimp only [c1G, c1Lam]; rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (c1Scale z))]
      exact mul_le_mul_of_nonneg_left (abs_min_sub_min_le x y u v) (Nat.cast_nonneg _),
    fun t x y z ht _ _ ↦ by
      dsimp only [c1G]
      rw [← mul_min_of_nonneg x y ht, ← mul_assoc, mul_comm (c1Scale z : ℝ) t, mul_assoc],
    fun x y z ↦ by
      simp only [c1Mating, c1G, c1Rho, Nat.cast_mul, Nat.cast_min, sub_self, abs_zero, one_mul]
      exact Real.rpow_nonneg (by positivity) _⟩

private theorem summable_pow_add_two_mul_half_pow (p : ℕ) :
    Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ p * (2 : ℝ)⁻¹ ^ (m + 2)) :=
  (summable_nat_add_iff 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one p (r := (2 : ℝ)⁻¹) (by norm_num))

private theorem summable_c1PosTerm :
    Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 2) * (2 * Real.log ((m + 2 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity)
      (mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (m + 1)))))
    (fun m ↦ ?_) ((summable_pow_add_two_mul_half_pow 1).mul_left 2)
  have hlog : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc (2 : ℝ)⁻¹ ^ (m + 2) * (2 * Real.log ((m + 2 : ℕ) : ℝ))
      ≤ (2 : ℝ)⁻¹ ^ (m + 2) * (2 * ((m + 2 : ℕ) : ℝ)) := by gcongr
    _ = 2 * (((m + 2 : ℕ) : ℝ) ^ 1 * (2 : ℝ)⁻¹ ^ (m + 2)) := by ring

private def c1PosSum : ℝ := ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 2) * (2 * Real.log ((m + 2 : ℕ) : ℝ))

private theorem c1PosSum_pos : 0 < c1PosSum :=
  (mul_pos (by positivity) (mul_pos two_pos (Real.log_pos (by norm_num)))).trans_le
    (summable_c1PosTerm.le_tsum 0 fun m _ ↦ mul_nonneg (by positivity)
      (mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (m + 1)))))

private def c1PNeg : ℝ := Real.exp (-2 * c1PosSum)
private theorem c1PNeg_pos : 0 < c1PNeg := Real.exp_pos _
private theorem c1PNeg_le_one : c1PNeg ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [c1PosSum_pos])

private def c1PosKernel : Kernel ℝ (ℕ × ℕ) where
  toFun := (fun n : ℕ ↦ twoPointUniform (0, 0) (2 * (n + 1), 2 * (n + 1))) ∘ fun z : ℝ ↦ ⌊z⌋₊
  measurable' := (measurable_from_top (f := fun n : ℕ ↦
    twoPointUniform (0, 0) (2 * (n + 1), 2 * (n + 1)))).comp measurable_id.nat_floor

private instance instIsMarkovKernelC1PosKernel : IsMarkovKernel c1PosKernel :=
  ⟨fun _ ↦ by dsimp [c1PosKernel]; infer_instance⟩

private def c1NegMeasure : Measure (ℕ × ℕ) :=
  mixMeasure c1PNeg (Measure.dirac (0, 0)) (Measure.dirac (1, 1))

private instance instIsProbabilityMeasureC1NegMeasure : IsProbabilityMeasure c1NegMeasure :=
  isProbabilityMeasure_mixMeasure c1PNeg_pos.le c1PNeg_le_one _ _

private def c1Kernel : Kernel ℝ (ℕ × ℕ) :=
  Kernel.piecewise (s := Set.Ici (0 : ℝ)) measurableSet_Ici
    c1PosKernel (Kernel.const ℝ c1NegMeasure)

private instance instIsMarkovKernelC1Kernel : IsMarkovKernel c1Kernel := by
  unfold c1Kernel; infer_instance

private theorem c1Kernel_apply_nonneg {z : ℝ} (hz : 0 ≤ z) :
    c1Kernel z = twoPointUniform (0, 0) (2 * c1Scale z, 2 * c1Scale z) := by
  simp [c1Kernel, c1PosKernel, Kernel.piecewise_apply, hz, c1Scale_of_nonneg hz]

private theorem c1Kernel_apply_neg {z : ℝ} (hz : z < 0) : c1Kernel z = c1NegMeasure := by
  simp [c1Kernel, Kernel.piecewise_apply, not_le.mpr hz]

private theorem condMean_c1Kernel_nonneg {z : ℝ} (hz : 0 ≤ z) :
    condMeanFst c1Kernel z = (c1Scale z : ℝ) ∧ condMeanSnd c1Kernel z = (c1Scale z : ℝ) := by
  rw [condMeanFst_apply, condMeanSnd_apply, c1Kernel_apply_nonneg hz,
    integral_twoPointUniform, integral_twoPointUniform]; constructor <;> (push_cast; ring)

private theorem condMean_c1Kernel_neg {z : ℝ} (hz : z < 0) :
    condMeanFst c1Kernel z = c1PNeg ∧ condMeanSnd c1Kernel z = c1PNeg := by
  rw [condMeanFst_apply, condMeanSnd_apply, c1Kernel_apply_neg hz, c1NegMeasure,
    integral_mixMeasure c1PNeg_pos.le c1PNeg_le_one
      (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_mixMeasure c1PNeg_pos.le c1PNeg_le_one
      (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  constructor <;> (push_cast; ring)

private theorem xiFn_c1_nonneg {z : ℝ} (hz : 0 ≤ z) :
    xiFn c1G c1Kernel z = 2 * Real.log (c1Scale z : ℝ) := by
  obtain ⟨h1, h2⟩ := condMean_c1Kernel_nonneg hz
  rw [xiFn_apply, h1, h2, c1G, min_self, ← sq, Real.log_pow, Nat.cast_ofNat]

private theorem xiFn_c1_neg {z : ℝ} (hz : z < 0) : xiFn c1G c1Kernel z = -2 * c1PosSum := by
  obtain ⟨h1, h2⟩ := condMean_c1Kernel_neg hz
  rw [xiFn_apply, h1, h2, c1G, c1Scale_of_neg hz, Nat.cast_one, one_mul, min_self,
    c1PNeg, Real.log_exp]

private theorem zetaFn_c1_nonneg {z : ℝ} (hz : 0 ≤ z) :
    zetaFn c1Lam c1Rho c1Kernel (1 / 2) z =
      Real.log (3 * (c1Scale z : ℝ) ^ 2 + 2 * (c1Scale z : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := condMean_c1Kernel_nonneg hz
  have hexp : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  have ho1 : omega1 c1Lam c1Rho (1 / 2) z = (c1Scale z : ℝ) ^ 2 + 1 := by
    rw [omega1_apply, hexp, c1Lam, c1Rho, Real.rpow_two, Real.one_rpow]
  have ho2 : omega2 c1Kernel z = 2 * (c1Scale z : ℝ) := by rw [omega2_apply, h1, h2]; ring
  have ho3 : omega3 c1Kernel (1 / 2) z = 2 * (c1Scale z : ℝ) ^ 2 := by
    rw [omega3_apply, h1, h2, hexp, c1Kernel_apply_nonneg hz,
      integral_twoPointUniform, integral_twoPointUniform]
    simp only [Real.rpow_two, sq_abs]; push_cast; ring
  have hge1 : 1 ≤ 3 * (c1Scale z : ℝ) ^ 2 + 2 * (c1Scale z : ℝ) + 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (c1Scale z)]
  rw [zetaFn_apply, ho1, ho2, ho3,
    show (c1Scale z : ℝ) ^ 2 + 1 + 2 * (c1Scale z : ℝ) + 2 * (c1Scale z : ℝ) ^ 2 =
      3 * (c1Scale z : ℝ) ^ 2 + 2 * (c1Scale z : ℝ) + 1 by ring,
    max_eq_right (Real.log_nonneg hge1)]

private def c1Atom (k : ℕ) : ℝ := if k = 0 then -1 else (k : ℝ)
private def c1Weight (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1))
private def c1EnvMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ c1Weight k • Measure.dirac (c1Atom k)

private instance instIsProbabilityMeasureC1EnvMeasure : IsProbabilityMeasure c1EnvMeasure := by
  refine ⟨?_⟩; rw [c1EnvMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [show ∀ k : ℕ, (c1Weight k • Measure.dirac (c1Atom k)) Set.univ =
    ENNReal.ofReal ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k) from fun k ↦ by
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, c1Weight, pow_succ']]
  have hgeom : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k) 1 := by
    simpa [show (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 by norm_num] using
      (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable,
    hgeom.tsum_eq, ENNReal.ofReal_one]

private theorem c1_quenched_violation {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hk : 6 * c < ((k + 2 : ℕ) : ℝ) ^ 2) {e : ℕ → ℝ} (he0 : e 0 = ((k + 1 : ℕ) : ℝ)) :
    c * Real.exp (zetaFn c1Lam c1Rho c1Kernel (1 / 2) (e 0)) *
        ∫ o, (bbpreEnv c1Mating e 1 0 o : ℝ) ∂(offspringProductMeasure c1Kernel e) <
      ∫ o, |bbpreResidualEnv c1Mating c1G c1Kernel e 1 0 o| ^ (1 / 2 : ℝ)⁻¹
        ∂(offspringProductMeasure c1Kernel e) ∧
    c * (1 : ℝ) ^ ((1 / 2 : ℝ)⁻¹ - 1) * (1 : ℝ) * Real.exp (rwWalkEnv c1G c1Kernel e 1) *
        (∑ i ∈ Finset.range 1, Real.exp (zetaFn c1Lam c1Rho c1Kernel (1 / 2) (e i) -
          xiFn c1G c1Kernel (e i) +
          ((1 / 2 : ℝ)⁻¹ - 1) * (rwWalkEnv c1G c1Kernel e 1 - rwWalkEnv c1G c1Kernel e (i + 1)))) <
      ∫ o, |(bbpreEnv c1Mating e 1 1 o : ℝ) - (1 : ℝ) * Real.exp (rwWalkEnv c1G c1Kernel e 1)| ^
        (1 / 2 : ℝ)⁻¹ ∂(offspringProductMeasure c1Kernel e) := by
  let z₀ : ℝ := ((k + 1 : ℕ) : ℝ)
  let m : ℕ := k + 2
  have hz0_nn : 0 ≤ z₀ := Nat.cast_nonneg (k + 1)
  have hscale : c1Scale z₀ = m := c1Scale_natCast (k + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  have hexp_xi : Real.exp (xiFn c1G c1Kernel z₀) = (m : ℝ) ^ 2 := by
    rw [xiFn_c1_nonneg hz0_nn, hscale, two_mul, Real.exp_add, Real.exp_log hm_pos, sq]
  have hwalk1 : rwWalkEnv c1G c1Kernel e 1 = xiFn c1G c1Kernel z₀ := by
    rw [rwWalkEnv_succ, rwWalkEnv_zero, zero_add, he0]
  have hexp_zeta : Real.exp (zetaFn c1Lam c1Rho c1Kernel (1 / 2) z₀) =
      3 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 := by
    rw [zetaFn_c1_nonneg hz0_nn, hscale, Real.exp_log (by positivity)]
  let φ : ℕ × ℕ → ℝ := fun p ↦ |(c1Mating p.1 p.2 z₀ : ℝ) - (m : ℝ) ^ 2| ^ (1 / 2 : ℝ)⁻¹
  have ho00 : Measurable (fun o : ℕ → ℕ → ℕ × ℕ ↦ o 0 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hres_pt : ∀ o : ℕ → ℕ → ℕ × ℕ,
      |bbpreResidualEnv c1Mating c1G c1Kernel e 1 0 o| ^ (1 / 2 : ℝ)⁻¹ = φ (o 0 0) := fun o ↦ by
    rw [bbpreResidualEnv_apply, bbpreEnv_zero, Nat.cast_one, one_mul, he0, hexp_xi,
      bbpreEnv_succ, bbpreEnv_zero, sum_range_one, sum_range_one, he0]
  have hsub_pt : ∀ o : ℕ → ℕ → ℕ × ℕ,
      |(bbpreEnv c1Mating e 1 1 o : ℝ) - (1 : ℝ) * Real.exp (rwWalkEnv c1G c1Kernel e 1)| ^
        (1 / 2 : ℝ)⁻¹ = φ (o 0 0) := fun o ↦ by
    rw [hwalk1, hexp_xi, one_mul, bbpreEnv_succ, bbpreEnv_zero, sum_range_one, sum_range_one, he0]
  have hint_φ : ∫ o, φ (o 0 0) ∂(offspringProductMeasure c1Kernel e) = (m : ℝ) ^ 4 := by
    rw [← integral_map ho00.aemeasurable
        (measurable_of_countable φ).stronglyMeasurable.aestronglyMeasurable,
      offspringProductMeasure_map_eval_pair c1Kernel e 0 0, he0,
      c1Kernel_apply_nonneg hz0_nn, hscale, integral_twoPointUniform]
    simp only [φ, c1Mating, hscale, min_self, mul_zero, Nat.cast_zero, zero_sub,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.rpow_two, sq_abs]
    push_cast; ring
  have hint_N0 :
      ∫ o, (bbpreEnv c1Mating e 1 0 o : ℝ) ∂(offspringProductMeasure c1Kernel e) = 1 := by
    simp_rw [bbpreEnv_zero, Nat.cast_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hrhs_lt : c * (3 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) < (m : ℝ) ^ 4 := by
    have hquad : 3 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 ≤ 6 * (m : ℝ) ^ 2 := by nlinarith
    have h1 : c * (3 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) ≤ (6 * c) * (m : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hquad hc.le).trans_eq (by ring)
    have h2 : (6 * c) * (m : ℝ) ^ 2 < (m : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hk (sq_pos_of_pos hm_pos)
    linarith [show (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = (m : ℝ) ^ 4 by ring]
  constructor
  · simp_rw [hres_pt]; rw [hint_φ, hint_N0, mul_one, he0, hexp_zeta]; exact hrhs_lt
  · simp_rw [hsub_pt]
    rw [hint_φ, Real.one_rpow, mul_one, mul_one, sum_range_one, sub_self, mul_zero, add_zero,
      hwalk1, he0, Real.exp_sub, hexp_zeta, hexp_xi, mul_assoc,
      mul_div_cancel₀ _ (sq_pos_of_pos hm_pos).ne']
    exact hrhs_lt

/-- Genuine-carrier counterexample showing that the un-repaired single-`zetaFn` factor
`exp (zetaFn ...)` in `lemma:step-bound` (Lemma 4) and `lemma:residual-bound` (Lemma 6) of
`arXiv:2411.07737v1` fails for **every** constant `c > 0`, even under `α = 1 / 2`, `β = 3`
(`1 < α⁻¹ = 2 < 3`), and `IsCriticalNonDegenerate` (`E[ξ_0] = 0`, `0 < Var[ξ_0]`). -/
theorem exists_counterexample_single_zeta_step_and_residual_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : ℕ → Ω → ℝ) (F M : ℕ → ℕ → Ω → ℕ)
      (κ : Kernel ℝ (ℕ × ℕ)) (_ : IsMarkovKernel κ)
      (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ) (lam rho : ℝ → ℝ),
      IsBBPRE P η F M κ ∧ IsSuperadditiveMating L ∧
      (∀ x y : ℕ, Measurable (fun z ↦ L x y z)) ∧
      HasLipApproxMating L g lam rho (1 / 2) ∧
      HasFiniteOffspringMoments P η κ 3 ∧
      HasFiniteEnvMoments P η lam rho g κ (1 / 2) 3 ∧
      IsCriticalNonDegenerate P η g κ ∧
      (∀ c : ℝ, 0 < c →
        (∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (P.map (envSeq η)) E ≠ 0 ∧
          ∀ e ∈ E,
            c * Real.exp (zetaFn lam rho κ (1 / 2) (e 0)) *
                ∫ o, (bbpreEnv L e 1 0 o : ℝ) ∂(offspringProductMeasure κ e) <
              ∫ o, |bbpreResidualEnv L g κ e 1 0 o| ^ (1 / 2 : ℝ)⁻¹
                ∂(offspringProductMeasure κ e) ∧
            c * (1 : ℝ) ^ ((1 / 2 : ℝ)⁻¹ - 1) * (1 : ℝ) * Real.exp (rwWalkEnv g κ e 1) *
                (∑ i ∈ Finset.range 1, Real.exp (zetaFn lam rho κ (1 / 2) (e i) -
                  xiFn g κ (e i) +
                  ((1 / 2 : ℝ)⁻¹ - 1) * (rwWalkEnv g κ e 1 - rwWalkEnv g κ e (i + 1)))) <
              ∫ o, |(bbpreEnv L e 1 1 o : ℝ) - (1 : ℝ) * Real.exp (rwWalkEnv g κ e 1)| ^
                (1 / 2 : ℝ)⁻¹ ∂(offspringProductMeasure κ e)) ∧
        (¬ ∀ᵐ e ∂(P.map (envSeq η)),
          ∫ o, |bbpreResidualEnv L g κ e 1 0 o| ^ (1 / 2 : ℝ)⁻¹
              ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
            c * Real.exp (zetaFn lam rho κ (1 / 2) (e 0)) *
              ∫ o, (bbpreEnv L e 1 0 o : ℝ)
                ∂(condDistrib (offspringArray F M) (envSeq η) P e)) ∧
        (¬ ∀ᵐ e ∂(P.map (envSeq η)),
          ∫ o, |(bbpreEnv L e 1 1 o : ℝ) - (1 : ℝ) * Real.exp (rwWalkEnv g κ e 1)| ^
              (1 / 2 : ℝ)⁻¹ ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
            c * (1 : ℝ) ^ ((1 / 2 : ℝ)⁻¹ - 1) * (1 : ℝ) * Real.exp (rwWalkEnv g κ e 1) *
              ∑ i ∈ Finset.range 1, Real.exp (zetaFn lam rho κ (1 / 2) (e i) -
                xiFn g κ (e i) +
                ((1 / 2 : ℝ)⁻¹ - 1) * (rwWalkEnv g κ e 1 - rwWalkEnv g κ e (i + 1))))) := by
  let P := canMeasure c1EnvMeasure c1Kernel
  have hκ_int : ∀ (z : ℝ) (f : ℕ × ℕ → ℝ), Integrable f (c1Kernel z) := fun z f ↦ by
    rcases le_or_gt 0 z with hz | hz
    · rw [c1Kernel_apply_nonneg hz]; exact integrable_twoPointUniform _ _ f
    · rw [c1Kernel_apply_neg hz, c1NegMeasure]
      exact integrable_mixMeasure (integrable_dirac (by simp)) (integrable_dirac (by simp))
  have hg_pos : ∀ z : ℝ, 0 < c1G (condMeanFst c1Kernel z) (condMeanSnd c1Kernel z) z := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · obtain ⟨h1, h2⟩ := condMean_c1Kernel_nonneg hz; rw [c1G, h1, h2, min_self]
      have : (0 : ℝ) < (c1Scale z : ℝ) := Nat.cast_pos.mpr (c1Scale_pos z); positivity
    · obtain ⟨h1, h2⟩ := condMean_c1Kernel_neg hz
      rw [c1G, h1, h2, min_self, c1Scale_of_neg hz, Nat.cast_one, one_mul]; exact c1PNeg_pos
  have hc_ne : ∀ k : ℕ, c1Weight k ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have hc_toReal : ∀ k : ℕ, (c1Weight k).toReal = (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦
    ENNReal.toReal_ofReal (by positivity)
  have hint_xi4 : Integrable (fun z ↦ |xiFn c1G c1Kernel z| ^ (1 + (3 : ℝ))) c1EnvMeasure := by
    refine integrable_sum_dirac hc_ne ?_; simp_rw [hc_toReal]; rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_pow_add_two_mul_half_pow 4).mul_left 16)
    have hxi_eq : xiFn c1G c1Kernel (c1Atom (m + 1)) = 2 * Real.log ((m + 2 : ℕ) : ℝ) := by
      rw [show c1Atom (m + 1) = ((m + 1 : ℕ) : ℝ) by simp [c1Atom],
        xiFn_c1_nonneg (Nat.cast_nonneg (m + 1)), c1Scale_natCast (m + 1)]
    have hm_ge1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (m + 1)
    have hlog_nn : 0 ≤ 2 * Real.log ((m + 2 : ℕ) : ℝ) :=
      mul_nonneg zero_le_two (Real.log_nonneg hm_ge1)
    have hlog_le : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm_ge1)).trans (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hxi_eq, abs_of_nonneg hlog_nn,
      show (1 + (3 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (2 : ℝ)⁻¹ ^ (m + 1 + 1) * (2 * Real.log ((m + 2 : ℕ) : ℝ)) ^ 4
        ≤ (2 : ℝ)⁻¹ ^ (m + 2) * (2 * ((m + 2 : ℕ) : ℝ)) ^ 4 := by gcongr
      _ = 16 * (((m + 2 : ℕ) : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ (m + 2)) := by ring
  have hint_zeta4 : Integrable
      (fun z ↦ |zetaFn c1Lam c1Rho c1Kernel (1 / 2) z| ^ (1 + (3 : ℝ))) c1EnvMeasure := by
    refine integrable_sum_dirac hc_ne ?_; simp_rw [hc_toReal]; rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_pow_add_two_mul_half_pow 8).mul_left 1296)
    have hzeta_eq : zetaFn c1Lam c1Rho c1Kernel (1 / 2) (c1Atom (m + 1)) =
        Real.log (3 * ((m + 2 : ℕ) : ℝ) ^ 2 + 2 * ((m + 2 : ℕ) : ℝ) + 1) := by
      rw [show c1Atom (m + 1) = ((m + 1 : ℕ) : ℝ) by simp [c1Atom],
        zetaFn_c1_nonneg (Nat.cast_nonneg (m + 1)), c1Scale_natCast (m + 1)]
    let M : ℝ := ((m + 2 : ℕ) : ℝ)
    have hM_ge2 : (2 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast Nat.le_add_left 2 m
    have hzeta_nn := zetaFn_nonneg c1Lam c1Rho c1Kernel (1 / 2) (c1Atom (m + 1))
    have hzeta_le : zetaFn c1Lam c1Rho c1Kernel (1 / 2) (c1Atom (m + 1)) ≤ 6 * M ^ 2 := by
      rw [hzeta_eq]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by nlinarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hzeta_nn,
      show (1 + (3 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (2 : ℝ)⁻¹ ^ (m + 1 + 1) * (zetaFn c1Lam c1Rho c1Kernel (1 / 2) (c1Atom (m + 1))) ^ 4
        ≤ (2 : ℝ)⁻¹ ^ (m + 2) * (6 * M ^ 2) ^ 4 := by gcongr
      _ = 1296 * (M ^ 8 * (2 : ℝ)⁻¹ ^ (m + 2)) := by ring
  have hxi_sq_int : Integrable (fun z ↦ xiFn c1G c1Kernel z ^ 2) c1EnvMeasure := by
    refine ((integrable_const (1 : ℝ)).add hint_xi4).mono'
      ((hasLipApproxMating_c1.measurable_xiFn measurable_c1Mating c1Kernel).pow_const
        2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
    rcases le_total |xiFn c1G c1Kernel z| 1 with hle | hge
    · have : xiFn c1G c1Kernel z ^ 2 ≤ 1 := by
        rw [← sq_abs, sq]; linarith [mul_le_mul hle hle (abs_nonneg _) zero_le_one]
      linarith [Real.rpow_nonneg (abs_nonneg (xiFn c1G c1Kernel z)) (1 + 3)]
    · have hpow := Real.rpow_le_rpow_of_exponent_le hge (by norm_num : (2 : ℝ) ≤ 1 + 3)
      rw [← sq_abs, ← Real.rpow_two]; linarith
  have hxi_sum : Summable (fun k : ℕ ↦ (c1Weight k).toReal * ‖xiFn c1G c1Kernel (c1Atom k)‖) := by
    simp_rw [hc_toReal]; rw [← summable_nat_add_iff 1]
    refine summable_c1PosTerm.congr fun m ↦ ?_
    rw [show c1Atom (m + 1) = ((m + 1 : ℕ) : ℝ) by simp [c1Atom],
      xiFn_c1_nonneg (Nat.cast_nonneg (m + 1)), c1Scale_natCast (m + 1), Real.norm_of_nonneg
      (mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (m + 1))))]
  have hmean : ∫ ω, xiFn c1G c1Kernel (canEta 0 ω) ∂P = 0 := by
    rw [integral_comp_canEta_zero
      (hasLipApproxMating_c1.measurable_xiFn measurable_c1Mating c1Kernel).aestronglyMeasurable,
      c1EnvMeasure, integral_sum_dirac hc_ne]; simp_rw [smul_eq_mul, hc_toReal]
    have hsumm : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * xiFn c1G c1Kernel (c1Atom k)) :=
      Summable.of_norm (by simpa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ _),
        ← hc_toReal] using hxi_sum)
    rw [hsumm.tsum_eq_zero_add,
      show (2 : ℝ)⁻¹ ^ (0 + 1) * xiFn c1G c1Kernel (c1Atom 0) = -c1PosSum by
        rw [show c1Atom 0 = -1 from rfl, xiFn_c1_neg (by norm_num)]; ring,
      show (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1 + 1) * xiFn c1G c1Kernel (c1Atom (m + 1))) = c1PosSum from
        tsum_congr fun m ↦ by
          rw [show c1Atom (m + 1) = ((m + 1 : ℕ) : ℝ) by simp [c1Atom],
            xiFn_c1_nonneg (Nat.cast_nonneg (m + 1)), c1Scale_natCast (m + 1)],
      neg_add_cancel]
  have hvar_pos : 0 < Var[fun ω ↦ xiFn c1G c1Kernel (canEta 0 ω); P] := by
    rw [variance_comp_canEta_zero
      (hasLipApproxMating_c1.measurable_xiFn measurable_c1Mating c1Kernel) hxi_sq_int]
    have hmean_z : ∫ z, xiFn c1G c1Kernel z ∂c1EnvMeasure = 0 := by
      rwa [← integral_comp_canEta_zero (μ0 := c1EnvMeasure) (κ := c1Kernel)
        (hasLipApproxMating_c1.measurable_xiFn measurable_c1Mating c1Kernel).aestronglyMeasurable]
    rw [hmean_z, sq, mul_zero, sub_zero, c1EnvMeasure, integral_sum_dirac hc_ne]
    simp_rw [smul_eq_mul, hc_toReal]
    have hsq_summ := hxi_sq_int.summable_of_dirac
    simp_rw [hc_toReal] at hsq_summ
    have hsq_summ' :
        Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * xiFn c1G c1Kernel (c1Atom k) ^ 2) :=
      hsq_summ.congr fun k ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0_pos : 0 < (2 : ℝ)⁻¹ ^ (0 + 1) * xiFn c1G c1Kernel (c1Atom 0) ^ 2 := by
      rw [show c1Atom 0 = -1 from rfl, xiFn_c1_neg (by norm_num)]; nlinarith [c1PosSum_pos]
    exact h0_pos.trans_le (hsq_summ'.le_tsum 0 fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
  refine ⟨CanonicalSample, inferInstance, P, inferInstance, canEta, canF, canM, c1Kernel,
    inferInstance, c1Mating, c1G, c1Lam, c1Rho, isBBPRE_infinitePi_compProd c1EnvMeasure c1Kernel,
    isSuperadditiveMating_c1Mating, measurable_c1Mating, hasLipApproxMating_c1,
    ⟨by norm_num, Eventually.of_forall fun z ↦ ⟨hκ_int z _, hκ_int z _⟩⟩,
    ⟨Eventually.of_forall hg_pos, Eventually.of_forall fun z ↦ ⟨hκ_int z _, hκ_int z _⟩,
      integrable_comp_canEta_zero hint_xi4, integrable_comp_canEta_zero hint_zeta4⟩,
    ⟨hmean, hvar_pos⟩, ?_⟩
  intro c hc
  let k : ℕ := ⌈6 * c⌉₊ + 1
  let z₀ : ℝ := ((k + 1 : ℕ) : ℝ)
  let E : Set (ℕ → ℝ) := {e | e 0 = z₀}
  have hE_meas : MeasurableSet E := (MeasurableSet.singleton z₀).preimage (measurable_pi_apply 0)
  have hE_ne : (P.map (envSeq canEta)) E ≠ 0 := by
    rw [map_envSeq_eval_zero_singleton c1EnvMeasure c1Kernel z₀]
    have hle : (c1Weight (k + 1) • Measure.dirac (c1Atom (k + 1))) {z₀} ≤ c1EnvMeasure {z₀} :=
      Measure.le_sum (fun j : ℕ ↦ c1Weight j • Measure.dirac (c1Atom j)) (k + 1) {z₀}
    have hpos : 0 < (c1Weight (k + 1) • Measure.dirac (c1Atom (k + 1))) {z₀} := by
      rw [smul_apply, show c1Atom (k + 1) = z₀ by simp [c1Atom, z₀],
        Measure.dirac_apply' _ (MeasurableSet.singleton z₀),
        Set.indicator_of_mem (Set.mem_singleton z₀), Pi.one_apply, smul_eq_mul, mul_one, c1Weight]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact (hpos.trans_le hle).ne'
  have hk_gt : 6 * c < ((k + 2 : ℕ) : ℝ) ^ 2 := by
    have hm_gt : 6 * c + 2 < ((k + 2 : ℕ) : ℝ) := by
      rw [show ((k + 2 : ℕ) : ℝ) = (⌈6 * c⌉₊ : ℝ) + 3 by simp [k]; ring]
      linarith [Nat.le_ceil (6 * c)]
    nlinarith
  exact ⟨⟨E, hE_meas, hE_ne, fun e he ↦ c1_quenched_violation hc k hk_gt he⟩,
    not_ae_condDistrib_le_of_viol hE_ne
      (fun e ν ↦ ∫ o, |bbpreResidualEnv c1Mating c1G c1Kernel e 1 0 o| ^ (1 / 2 : ℝ)⁻¹ ∂ν)
      (fun e ν ↦ c * Real.exp (zetaFn c1Lam c1Rho c1Kernel (1 / 2) (e 0)) *
        ∫ o, (bbpreEnv c1Mating e 1 0 o : ℝ) ∂ν)
      (fun e he ↦ (c1_quenched_violation hc k hk_gt he).1),
    not_ae_condDistrib_le_of_viol hE_ne
      (fun e ν ↦ ∫ o, |(bbpreEnv c1Mating e 1 1 o : ℝ) -
        (1 : ℝ) * Real.exp (rwWalkEnv c1G c1Kernel e 1)| ^ (1 / 2 : ℝ)⁻¹ ∂ν)
      (fun e _ ↦ c * (1 : ℝ) ^ ((1 / 2 : ℝ)⁻¹ - 1) * (1 : ℝ) *
        Real.exp (rwWalkEnv c1G c1Kernel e 1) *
        ∑ i ∈ Finset.range 1, Real.exp (zetaFn c1Lam c1Rho c1Kernel (1 / 2) (e i) -
          xiFn c1G c1Kernel (e i) + ((1 / 2 : ℝ)⁻¹ - 1) *
            (rwWalkEnv c1G c1Kernel e 1 - rwWalkEnv c1G c1Kernel e (i + 1))))
      (fun e he ↦ (c1_quenched_violation hc k hk_gt he).2)⟩

/-! #### Counterexample 2: Failure of Lemmas 4 and 6 when `0 < α < 1 / 2` -/

private def c2Kernel : Kernel ℝ (ℕ × ℕ) :=
  Kernel.piecewise (s := Set.Ici (0 : ℝ)) measurableSet_Ici
    (Kernel.const ℝ (twoPointUniform (0, 0) (4, 4)))
    (Kernel.const ℝ (twoPointUniform (0, 0) (1, 1)))

private instance instIsMarkovKernelC2Kernel : IsMarkovKernel c2Kernel := by
  unfold c2Kernel; infer_instance

private theorem c2Kernel_apply_nonneg {z : ℝ} (hz : 0 ≤ z) :
    c2Kernel z = twoPointUniform (0, 0) (4, 4) := by
  simp [c2Kernel, Kernel.piecewise_apply, hz]

private theorem c2Kernel_apply_neg {z : ℝ} (hz : z < 0) :
    c2Kernel z = twoPointUniform (0, 0) (1, 1) := by
  simp [c2Kernel, Kernel.piecewise_apply, not_le.mpr hz]

private theorem condMean_c2Kernel (z : ℝ) :
    condMeanFst c2Kernel z = (if 0 ≤ z then 2 else 1 / 2) ∧
      condMeanSnd c2Kernel z = (if 0 ≤ z then 2 else 1 / 2) := by
  rcases le_or_gt 0 z with hz | hz
  · simp only [condMeanFst_apply, condMeanSnd_apply, c2Kernel_apply_nonneg hz, hz,
      ↓reduceIte, integral_twoPointUniform]; norm_num
  · simp only [condMeanFst_apply, condMeanSnd_apply, c2Kernel_apply_neg hz,
      not_le.mpr hz, ↓reduceIte, integral_twoPointUniform]; norm_num

private theorem integral_eval_infinitePi_pair (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν]
    (j : ℕ) (f : ℕ × ℕ → ℝ) :
    ∫ g_o : ℕ → ℕ × ℕ, f (g_o j) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = ∫ p, f p ∂ν := by
  rw [← integral_map (measurable_pi_apply j).aemeasurable
      (measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable,
    Measure.infinitePi_map_eval]

private theorem integrable_eval_infinitePi_pair (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν]
    (j : ℕ) {f : ℕ × ℕ → ℝ} (hf : Integrable f ν) :
    Integrable (fun g_o : ℕ → ℕ × ℕ ↦ f (g_o j)) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have hm : AEStronglyMeasurable f ((Measure.infinitePi fun _ : ℕ ↦ ν).map (fun g_o ↦ g_o j)) :=
    (measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable
  exact (integrable_map_measure hm (measurable_pi_apply j).aemeasurable).mp
    (by rwa [Measure.infinitePi_map_eval])

private theorem integral_sq_sum_centered_of_measure (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν]
    (hint : ∀ f : ℕ × ℕ → ℝ, Integrable f ν)
    (hmean : ∫ p : ℕ × ℕ, ((p.1 : ℝ) - 2) ∂ν = 0)
    (hsq : ∫ p : ℕ × ℕ, ((p.1 : ℝ) - 2) ^ 2 ∂ν = 4) (N : ℕ) :
    ∫ g_o : ℕ → ℕ × ℕ, (∑ j ∈ range N, (((g_o j).1 : ℝ) - 2)) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 4 * (N : ℝ) := by
  let X : ℕ → (ℕ → ℕ × ℕ) → ℝ := fun j g_o ↦ ((g_o j).1 : ℝ) - 2
  have hi : iIndepFun X (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp
      (fun _ (p : ℕ × ℕ) ↦ (p.1 : ℝ) - 2) fun _ ↦ measurable_of_countable _
  have hX_meas : ∀ j : ℕ, Measurable (X j) := fun j ↦
    (measurable_of_countable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) - 2)).comp (measurable_pi_apply j)
  have hX_sq_int : ∀ j : ℕ,
      Integrable (fun g_o ↦ (X j g_o) ^ 2) (Measure.infinitePi fun _ : ℕ ↦ ν) := fun j ↦
    integrable_eval_infinitePi_pair ν j (f := fun p ↦ ((p.1 : ℝ) - 2) ^ 2) (hint _)
  have hX_mean : ∀ j : ℕ, ∫ g_o, X j g_o ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 0 := fun j ↦ by
    rw [integral_eval_infinitePi_pair ν j (fun p ↦ (p.1 : ℝ) - 2), hmean]
  have hX_sq : ∀ j : ℕ, ∫ g_o, (X j g_o) ^ 2 ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 4 := fun j ↦ by
    rw [integral_eval_infinitePi_pair ν j (fun p ↦ ((p.1 : ℝ) - 2) ^ 2), hsq]
  change ∫ g_o, (∑ j ∈ range N, X j g_o) ^ 2 ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 4 * (N : ℝ)
  induction N with
  | zero => simp
  | succ N ih =>
    let S : (ℕ → ℕ × ℕ) → ℝ := fun g_o ↦ ∑ j ∈ range N, X j g_o
    have hS_sq_int : Integrable (fun g_o ↦ (S g_o) ^ 2) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
      simpa [S, Real.rpow_two, sq_abs] using
        integrable_abs_sum_rpow (s := range N) (α := 2) one_le_two
          (fun j _ ↦ (hX_meas j).aemeasurable)
          (fun j _ ↦ by simpa [Real.rpow_two, sq_abs] using hX_sq_int j)
    have hprod_int : ∀ j ∈ range N,
        Integrable (fun g_o ↦ X j g_o * X N g_o) (Measure.infinitePi fun _ : ℕ ↦ ν) := fun j _ ↦ by
      refine ((hX_sq_int j).add (hX_sq_int N)).mono'
        ((hX_meas j).mul (hX_meas N)).aestronglyMeasurable (Eventually.of_forall fun g_o ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]; simp only [Pi.add_apply]
      nlinarith [sq_abs (X j g_o), sq_abs (X N g_o), sq_nonneg (|X j g_o| - |X N g_o|)]
    have hcross_int :
        Integrable (fun g_o ↦ 2 * (S g_o * X N g_o)) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
      have hsum_int : Integrable (fun g_o ↦ S g_o * X N g_o)
          (Measure.infinitePi fun _ : ℕ ↦ ν) := by
        rw [show (fun g_o ↦ S g_o * X N g_o) = fun g_o ↦ ∑ j ∈ range N, X j g_o * X N g_o from
          funext fun _ ↦ sum_mul _ _ _]
        exact integrable_finsetSum (range N) hprod_int
      exact hsum_int.const_mul 2
    have hcross_zero :
        ∫ g_o, 2 * (S g_o * X N g_o) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 0 := by
      rw [integral_const_mul, show (fun g_o ↦ S g_o * X N g_o) =
          fun g_o ↦ ∑ j ∈ range N, X j g_o * X N g_o from funext fun _ ↦ sum_mul _ _ _,
        integral_finsetSum (range N) hprod_int]
      have hz : ∀ j ∈ range N,
          ∫ g_o, X j g_o * X N g_o ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 0 := fun j hj ↦ by
        have hind := hi.indepFun (mem_range.mp hj).ne
        change (Measure.infinitePi fun _ : ℕ ↦ ν)[X j * X N] = 0
        rw [hind.integral_mul_eq_mul_integral (hX_meas j).aestronglyMeasurable
          (hX_meas N).aestronglyMeasurable]
        change (∫ g_o, X j g_o ∂_) * (∫ g_o, X N g_o ∂_) = 0
        rw [hX_mean j, zero_mul]
      rw [sum_eq_zero hz, mul_zero]
    have hstep1 := integral_add (μ := Measure.infinitePi fun _ : ℕ ↦ ν)
      (hS_sq_int.add hcross_int) (hX_sq_int N)
    have hstep2 := integral_add (μ := Measure.infinitePi fun _ : ℕ ↦ ν) hS_sq_int hcross_int
    simp only [Pi.add_apply] at hstep1 hstep2
    have hexpand : (fun g_o ↦ (∑ j ∈ range (N + 1), X j g_o) ^ 2) =
        fun g_o ↦ (S g_o ^ 2 + 2 * (S g_o * X N g_o)) + X N g_o ^ 2 := by
      ext g_o; simp only [S, sum_range_succ]; ring
    rw [hexpand, hstep1, hstep2, ih, hcross_zero, hX_sq N]; push_cast; ring

private theorem c2_quenched_violation {c : ℝ} (M : ℕ)
    (hM : c * Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) c2Kernel (1 / 3) 1) < 8 * (M : ℝ))
    (hM1 : 1 ≤ M) {e : ℕ → ℝ} (he0 : e 0 = 1) :
    let N := M ^ 2
    let g : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ min x y
    c * Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) c2Kernel (1 / 3) (e 0)) *
        ∫ o, (bbpreEnv stdMonogamousMating e N 0 o : ℝ)
          ∂(offspringProductMeasure c2Kernel e) <
      ∫ o, |bbpreResidualEnv stdMonogamousMating g c2Kernel e N 0 o| ^
        (1 / 3 : ℝ)⁻¹ ∂(offspringProductMeasure c2Kernel e) ∧
    c * (1 : ℝ) ^ ((1 / 3 : ℝ)⁻¹ - 1) * (N : ℝ) * Real.exp (rwWalkEnv g c2Kernel e 1) *
        (∑ i ∈ Finset.range 1,
          Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) c2Kernel (1 / 3) (e i) -
            xiFn g c2Kernel (e i) + ((1 / 3 : ℝ)⁻¹ - 1) *
              (rwWalkEnv g c2Kernel e 1 - rwWalkEnv g c2Kernel e (i + 1)))) <
      ∫ o, |(bbpreEnv stdMonogamousMating e N 1 o : ℝ) -
          (N : ℝ) * Real.exp (rwWalkEnv g c2Kernel e 1)| ^
        (1 / 3 : ℝ)⁻¹ ∂(offspringProductMeasure c2Kernel e) := by
  intro N g
  let ν : Measure (ℕ × ℕ) := twoPointUniform (0, 0) (4, 4)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by dsimp [N]; nlinarith
    exact_mod_cast this
  have hexp_xi : Real.exp (xiFn g c2Kernel 1) = 2 := by
    obtain ⟨h1, h2⟩ := condMean_c2Kernel 1
    rw [xiFn_apply, h1, h2, ite_eq_left_iff.mpr (fun h ↦ absurd zero_le_one h)]
    dsimp only [g]; rw [min_self, Real.exp_log two_pos]
  have hwalk1 : rwWalkEnv g c2Kernel e 1 = xiFn g c2Kernel 1 := by
    rw [rwWalkEnv_succ, rwWalkEnv_zero, zero_add, he0]
  have hsub_eq_res : ∀ o : ℕ → ℕ → ℕ × ℕ,
      |(bbpreEnv stdMonogamousMating e N 1 o : ℝ) -
          (N : ℝ) * Real.exp (rwWalkEnv g c2Kernel e 1)| ^ (1 / 3 : ℝ)⁻¹ =
        |bbpreResidualEnv stdMonogamousMating g c2Kernel e N 0 o| ^ (1 / 3 : ℝ)⁻¹ := fun o ↦ by
    rw [bbpreResidualEnv_apply, bbpreEnv_zero, hwalk1, he0]
  let ψ : (ℕ → ℕ × ℕ) → ℝ := fun g_o ↦
    |(((min (∑ j ∈ range N, (g_o j).1) (∑ j ∈ range N, (g_o j).2) : ℕ) : ℝ)) -
      (N : ℝ) * 2| ^ (1 / 3 : ℝ)⁻¹
  have hψ_meas : Measurable ψ := by
    have hpair : Measurable (fun g_o : ℕ → ℕ × ℕ ↦
        (∑ j ∈ range N, (g_o j).1, ∑ j ∈ range N, (g_o j).2)) :=
      (Finset.measurable_sum _ fun j _ ↦
        (measurable_of_countable _).comp (measurable_pi_apply j)).prodMk
        (Finset.measurable_sum _ fun j _ ↦
          (measurable_of_countable _).comp (measurable_pi_apply j))
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).measurable.comp
      (((measurable_of_countable (fun p : ℕ × ℕ ↦ ((min p.1 p.2 : ℕ) : ℝ))).comp hpair).sub_const _)
  have hmap0 : (offspringProductMeasure c2Kernel e).map (fun o : ℕ → ℕ → ℕ × ℕ ↦ o 0) =
      Measure.infinitePi fun _ : ℕ ↦ ν := by
    rw [offspringProductMeasure_map_eval, he0, c2Kernel_apply_nonneg zero_le_one]
  have hres_eq : ∫ o, |bbpreResidualEnv stdMonogamousMating g c2Kernel e N 0 o| ^ (1 / 3 : ℝ)⁻¹
      ∂(offspringProductMeasure c2Kernel e) = ∫ g_o, ψ g_o ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
    have hpt : (fun o : ℕ → ℕ → ℕ × ℕ ↦
        |bbpreResidualEnv stdMonogamousMating g c2Kernel e N 0 o| ^ (1 / 3 : ℝ)⁻¹) =
        fun o ↦ ψ (o 0) := funext fun o ↦ by
      rw [bbpreResidualEnv_apply, bbpreEnv_zero, bbpreEnv_succ, bbpreEnv_zero,
        stdMonogamousMating_apply, he0, hexp_xi]
    rw [hpt, ← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
      hψ_meas.stronglyMeasurable.aestronglyMeasurable]
  have hae_diag : ∀ᵐ g_o ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ j : ℕ, (g_o j).1 = (g_o j).2 := by
    rw [ae_all_iff]; intro j; rw [ae_iff]
    let D : Set (ℕ × ℕ) := {p | p.1 ≠ p.2}
    have hD : MeasurableSet D := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [show {g_o : ℕ → ℕ × ℕ | ¬ (g_o j).1 = (g_o j).2} = (fun g_o ↦ g_o j) ⁻¹' D from rfl,
      ← Measure.map_apply (measurable_pi_apply j) hD, Measure.infinitePi_map_eval]
    simp only [ν, twoPointUniform, mixMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hD]
    rw [Set.indicator_of_notMem (by simp [D] : ((0, 0) : ℕ × ℕ) ∉ D),
      Set.indicator_of_notMem (by simp [D] : ((4, 4) : ℕ × ℕ) ∉ D)]; simp
  let S : (ℕ → ℕ × ℕ) → ℝ := fun g_o ↦ ∑ j ∈ range N, (((g_o j).1 : ℝ) - 2)
  have hψ_ae : ψ =ᵐ[Measure.infinitePi fun _ : ℕ ↦ ν] fun g_o ↦ |S g_o| ^ (3 : ℝ) := by
    filter_upwards [hae_diag] with g_o hg_o
    have hsum_eq : ∑ j ∈ range N, (g_o j).2 = ∑ j ∈ range N, (g_o j).1 :=
      sum_congr rfl fun j _ ↦ (hg_o j).symm
    dsimp only [ψ, S]; rw [hsum_eq, min_self, show (1 / 3 : ℝ)⁻¹ = 3 by norm_num]
    congr 2; simp only [Nat.cast_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hS3_int : Integrable (fun g_o ↦ |S g_o| ^ (3 : ℝ)) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    integrable_abs_sum_rpow (by norm_num : (1 : ℝ) ≤ 3)
      (fun j _ ↦ ((measurable_of_countable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) - 2)).comp
        (measurable_pi_apply j)).aemeasurable)
      (fun j _ ↦ integrable_eval_infinitePi_pair ν j
        (f := fun p ↦ |(p.1 : ℝ) - 2| ^ (3 : ℝ)) (integrable_twoPointUniform (0, 0) (4, 4) _))
  have hf_pow : (fun g_o ↦ |S g_o ^ 2| ^ (3 / 2 : ℝ)) = fun g_o ↦ |S g_o| ^ (3 : ℝ) := by
    ext g_o
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hjens := abs_integral_rpow_le_integral_abs_rpow (P := Measure.infinitePi fun _ : ℕ ↦ ν)
    (f := fun g_o ↦ S g_o ^ 2) (α := 3 / 2) (by norm_num) (by rwa [hf_pow])
  rw [show (fun g_o ↦ |S g_o ^ 2|) = fun g_o ↦ S g_o ^ 2 from
      funext fun _ ↦ abs_of_nonneg (sq_nonneg _), hf_pow,
    integral_sq_sum_centered_of_measure ν (integrable_twoPointUniform (0, 0) (4, 4))
      (by rw [integral_twoPointUniform]; norm_num)
      (by rw [integral_twoPointUniform]; norm_num) N] at hjens
  have hlb : 8 * (M : ℝ) * (N : ℝ) ≤
      ∫ o, |bbpreResidualEnv stdMonogamousMating g c2Kernel e N 0 o| ^ (1 / 3 : ℝ)⁻¹
        ∂(offspringProductMeasure c2Kernel e) := by
    rw [hres_eq, integral_congr_ae hψ_ae]
    have h4N : (4 * (N : ℝ)) ^ (3 / 2 : ℝ) = 8 * (M : ℝ) * (N : ℝ) := by
      have hN_eq : (N : ℝ) = (M : ℝ) ^ 2 := by simp [N]
      have hsq : 4 * (N : ℝ) = (2 * (M : ℝ)) ^ (2 : ℝ) := by rw [hN_eq, Real.rpow_two]; ring
      rw [hsq, ← Real.rpow_mul (by positivity)]; norm_num; rw [hN_eq]; ring
    rwa [← h4N]
  have hK_lt := mul_lt_mul_of_pos_right hM hN_pos
  have hint_N0 : ∫ o, (bbpreEnv stdMonogamousMating e N 0 o : ℝ)
      ∂(offspringProductMeasure c2Kernel e) = (N : ℝ) := by
    simp_rw [bbpreEnv_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨by rw [hint_N0, he0]; exact hK_lt.trans_le hlb, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hsub_eq_res), Real.one_rpow, mul_one, sum_range_one,
    sub_self, mul_zero, add_zero, hwalk1, he0, Real.exp_sub, hexp_xi,
    show c * (N : ℝ) * 2 *
      (Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) c2Kernel (1 / 3) 1) / 2) =
      c * Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) c2Kernel (1 / 3) 1) * (N : ℝ) by ring]
  exact hK_lt.trans_le hlb

/-- Genuine-carrier counterexample showing that `lemma:step-bound` (Lemma 4) and
`lemma:residual-bound` (Lemma 6) fail when `0 < α < 1 / 2` (`α = 1 / 3`, `1 + δ = 3 > 2`), even
on `stdMonogamousMating` under `1 < α⁻¹ = 3 < β = 4`, `IsCriticalNonDegenerate`, and even with
the repaired `2 * zetaFn` factor: as `N → ∞`, the `3`-rd absolute residual moment grows at least
like `8 * N ^ (3 / 2)` rather than `O(N)`. -/
theorem exists_counterexample_small_alpha_step_and_residual_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : ℕ → Ω → ℝ) (F M : ℕ → ℕ → Ω → ℕ)
      (κ : Kernel ℝ (ℕ × ℕ)) (_ : IsMarkovKernel κ),
      IsBBPRE P η F M κ ∧ IsSuperadditiveMating stdMonogamousMating ∧
      (∀ x y : ℕ, Measurable (fun z ↦ stdMonogamousMating x y z)) ∧
      HasLipApproxMating stdMonogamousMating
        (fun x y _ ↦ min x y) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 3) ∧
      HasFiniteOffspringMoments P η κ 4 ∧
      HasFiniteEnvMoments P η (fun _ ↦ 1) (fun _ ↦ 1) (fun x y _ ↦ min x y) κ (1 / 3) 4 ∧
      IsCriticalNonDegenerate P η (fun x y _ ↦ min x y) κ ∧
      (∀ c : ℝ, 0 < c →
        ∃ N : ℕ, 1 ≤ N ∧
          (∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (P.map (envSeq η)) E ≠ 0 ∧
            ∀ e ∈ E,
              c * Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 3) (e 0)) *
                  ∫ o, (bbpreEnv stdMonogamousMating e N 0 o : ℝ)
                    ∂(offspringProductMeasure κ e) <
                ∫ o, |bbpreResidualEnv stdMonogamousMating (fun x y _ ↦ min x y) κ e N 0 o| ^
                  (1 / 3 : ℝ)⁻¹ ∂(offspringProductMeasure κ e) ∧
              c * (1 : ℝ) ^ ((1 / 3 : ℝ)⁻¹ - 1) * (N : ℝ) *
                  Real.exp (rwWalkEnv (fun x y _ ↦ min x y) κ e 1) *
                  (∑ i ∈ Finset.range 1,
                    Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 3) (e i) -
                      xiFn (fun x y _ ↦ min x y) κ (e i) + ((1 / 3 : ℝ)⁻¹ - 1) *
                        (rwWalkEnv (fun x y _ ↦ min x y) κ e 1 -
                          rwWalkEnv (fun x y _ ↦ min x y) κ e (i + 1)))) <
                ∫ o, |(bbpreEnv stdMonogamousMating e N 1 o : ℝ) -
                    (N : ℝ) * Real.exp (rwWalkEnv (fun x y _ ↦ min x y) κ e 1)| ^
                  (1 / 3 : ℝ)⁻¹ ∂(offspringProductMeasure κ e)) ∧
          (¬ ∀ᵐ e ∂(P.map (envSeq η)),
            ∫ o, |bbpreResidualEnv stdMonogamousMating (fun x y _ ↦ min x y) κ e N 0 o| ^
                (1 / 3 : ℝ)⁻¹ ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
              c * Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 3) (e 0)) *
                ∫ o, (bbpreEnv stdMonogamousMating e N 0 o : ℝ)
                  ∂(condDistrib (offspringArray F M) (envSeq η) P e)) ∧
          (¬ ∀ᵐ e ∂(P.map (envSeq η)),
            ∫ o, |(bbpreEnv stdMonogamousMating e N 1 o : ℝ) -
                (N : ℝ) * Real.exp (rwWalkEnv (fun x y _ ↦ min x y) κ e 1)| ^
                (1 / 3 : ℝ)⁻¹ ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
              c * (1 : ℝ) ^ ((1 / 3 : ℝ)⁻¹ - 1) * (N : ℝ) *
                Real.exp (rwWalkEnv (fun x y _ ↦ min x y) κ e 1) *
                ∑ i ∈ Finset.range 1,
                  Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 3) (e i) -
                    xiFn (fun x y _ ↦ min x y) κ (e i) + ((1 / 3 : ℝ)⁻¹ - 1) *
                      (rwWalkEnv (fun x y _ ↦ min x y) κ e 1 -
                        rwWalkEnv (fun x y _ ↦ min x y) κ e (i + 1))))) := by
  let μ0 : Measure ℝ := twoPointUniform 1 (-1)
  let κ := c2Kernel
  let P := canMeasure μ0 κ
  have hκ_int : ∀ (z : ℝ) (f : ℕ × ℕ → ℝ), Integrable f (κ z) := fun z f ↦ by
    rcases le_or_gt 0 z with hz | hz
    · rw [c2Kernel_apply_nonneg hz]; exact integrable_twoPointUniform _ _ f
    · rw [c2Kernel_apply_neg hz]; exact integrable_twoPointUniform _ _ f
  obtain ⟨hC5, hEnv, hCrit, _⟩ := symTwoPoint_critical_moments hκ_int condMean_c2Kernel
    (α := 1 / 3) (β := 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨CanonicalSample, inferInstance, P, inferInstance, canEta, canF, canM, κ, inferInstance,
    isBBPRE_infinitePi_compProd μ0 κ, isSuperadditiveMating_stdMonogamousMating,
    measurable_stdMonogamousMating,
    hasLipApproxMating_stdMonogamousMating (by norm_num) (by norm_num), hC5, hEnv, hCrit, ?_⟩
  intro c _
  let K : ℝ := c * Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 3) 1)
  let M : ℕ := ⌈K⌉₊ + 1
  let N : ℕ := M ^ 2
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  have hM_gt : K < 8 * (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have : (⌈K⌉₊ : ℝ) + 1 = (M : ℝ) := by simp [M]
    linarith [Nat.le_ceil K]
  let E : Set (ℕ → ℝ) := {e | e 0 = 1}
  have hE_meas : MeasurableSet E :=
    (MeasurableSet.singleton (1 : ℝ)).preimage (measurable_pi_apply 0)
  have hE_ne : (P.map (envSeq canEta)) E ≠ 0 := by
    rw [map_envSeq_eval_zero_singleton μ0 κ 1]
    have h1 : Measure.dirac (1 : ℝ) {1} = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton (1 : ℝ)),
        Set.indicator_of_mem (Set.mem_singleton (1 : ℝ)), Pi.one_apply]
    have hpos : 0 < μ0 {1} := by
      simp only [μ0, twoPointUniform, mixMeasure, add_apply, smul_apply, smul_eq_mul, h1, mul_one]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) le_self_add
    exact hpos.ne'
  exact ⟨N, hN1, ⟨E, hE_meas, hE_ne, fun e he ↦ c2_quenched_violation M hM_gt hM1 he⟩,
    not_ae_condDistrib_le_of_viol hE_ne
      (fun e ν ↦ ∫ o, |bbpreResidualEnv stdMonogamousMating (fun x y _ ↦ min x y) κ e N 0 o| ^
        (1 / 3 : ℝ)⁻¹ ∂ν)
      (fun e ν ↦ c * Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 3) (e 0)) *
        ∫ o, (bbpreEnv stdMonogamousMating e N 0 o : ℝ) ∂ν)
      (fun e he ↦ (c2_quenched_violation M hM_gt hM1 he).1),
    not_ae_condDistrib_le_of_viol hE_ne
      (fun e ν ↦ ∫ o, |(bbpreEnv stdMonogamousMating e N 1 o : ℝ) -
        (N : ℝ) * Real.exp (rwWalkEnv (fun x y _ ↦ min x y) κ e 1)| ^ (1 / 3 : ℝ)⁻¹ ∂ν)
      (fun e _ ↦ c * (1 : ℝ) ^ ((1 / 3 : ℝ)⁻¹ - 1) * (N : ℝ) *
        Real.exp (rwWalkEnv (fun x y _ ↦ min x y) κ e 1) *
        ∑ i ∈ Finset.range 1,
          Real.exp (2 * zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 3) (e i) -
            xiFn (fun x y _ ↦ min x y) κ (e i) + ((1 / 3 : ℝ)⁻¹ - 1) *
              (rwWalkEnv (fun x y _ ↦ min x y) κ e 1 -
                rwWalkEnv (fun x y _ ↦ min x y) κ e (i + 1))))
      (fun e he ↦ (c2_quenched_violation M hM_gt hM1 he).2)⟩

/-! #### Counterexample 3: Zero-Variance Degenerate Critical BBPRE (`E[ξ_0] = 0`, `Var[ξ_0] = 0`) -/

private theorem not_exists_cdf_tendsto_of_eventually_eq_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {T : ℕ → Ω → ℕ∞} {N₀ : ℕ} (hT : ∀ N : ℕ, N₀ ≤ N → ∀ ω : Ω, T N ω = ⊤) :
    ¬ ∃ ν : ProbabilityMeasure ℝ, ∀ x : ℝ, ContinuousAt (cdf (ν : Measure ℝ)) x →
      Tendsto (fun N : ℕ ↦ P.real {ω | T N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)})
        atTop (𝓝 (cdf (ν : Measure ℝ) x)) := by
  rintro ⟨ν, hν⟩
  have hcdf_zero : ∀ x : ℝ, ContinuousAt (cdf (ν : Measure ℝ)) x → cdf (ν : Measure ℝ) x = 0 := by
    intro x hx
    refine tendsto_nhds_unique (hν x hx) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.Ici_mem_atTop N₀] with N hN
    rw [show {ω : Ω | T N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} = ∅ by ext ω; simp [hT N hN ω],
      measureReal_empty]
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp (ProbabilityTheory.tendsto_cdf_atTop (ν : Measure ℝ))).1
      (1 / 2) (by norm_num))
  have hcnt : {x : ℝ | ¬ ContinuousAt (cdf (ν : Measure ℝ)) x}.Countable :=
    (ProbabilityTheory.monotone_cdf (ν : Measure ℝ)).countable_not_continuousAt
  have hex_cont : ∃ x ∈ Set.Ioo x₀ (x₀ + 1), ContinuousAt (cdf (ν : Measure ℝ)) x := by
    by_contra! hsub
    have hvol0 : (volume : Measure ℝ) (Set.Ioo x₀ (x₀ + 1)) = 0 :=
      measure_mono_null (fun x hx ↦ hsub x hx) (hcnt.measure_zero volume)
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one] at hvol0
    exact one_ne_zero hvol0
  obtain ⟨x, hx_mem, hx_cont⟩ := hex_cont
  have hgt : (1 / 2 : ℝ) < cdf (ν : Measure ℝ) x := hx₀ x hx_mem.1.le
  rw [hcdf_zero x hx_cont] at hgt; norm_num at hgt

/-- Genuine-carrier counterexample showing that under literal Condition C7 (`E[ξ_0] = 0`) without
positive walk variance `0 < Var[ξ_0]`, both `lemma:rw-descent-asymptotics` (Lemma 7) and
`theorem:main` (Theorem 1) fail: on `stdMonogamousMating` with `E[ξ_0] = 0` and `Var[ξ_0] = 0`,
`extinctionTime = ⊤` for all `N ≥ 1`, `rwHittingTime = ⊤` for all `N ≥ 3`, and neither scaled
time converges in distribution to any probability measure on `ℝ`. -/
theorem exists_counterexample_zero_variance_critical_bbpre :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : ℕ → Ω → ℝ) (F M : ℕ → ℕ → Ω → ℕ)
      (κ : Kernel ℝ (ℕ × ℕ)) (_ : IsMarkovKernel κ),
      IsBBPRE P η F M κ ∧ IsSuperadditiveMating stdMonogamousMating ∧
      (∀ x y : ℕ, Measurable (fun z ↦ stdMonogamousMating x y z)) ∧
      HasLipApproxMating stdMonogamousMating
        (fun x y _ ↦ min x y) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∧
      HasFiniteOffspringMoments P η κ 2 ∧
      HasFiniteEnvMoments P η (fun _ ↦ 1) (fun _ ↦ 1) (fun x y _ ↦ min x y) κ (1 / 2) 2 ∧
      (∫ ω, xiFn (fun x y _ ↦ min x y) κ (η 0 ω) ∂P = 0) ∧
      (Var[fun ω ↦ xiFn (fun x y _ ↦ min x y) κ (η 0 ω); P] = 0) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ ω : Ω, extinctionTime stdMonogamousMating F M η N ω = ⊤) ∧
      (∀ N : ℕ, 3 ≤ N → ∀ ω : Ω, rwHittingTime (xi (fun x y _ ↦ min x y) κ η) 2 N ω = ⊤) ∧
      (¬ ∃ ν : ProbabilityMeasure ℝ, ∀ x : ℝ, ContinuousAt (cdf (ν : Measure ℝ)) x →
        Tendsto (fun N : ℕ ↦ P.real {ω |
          rwHittingTime (xi (fun x y _ ↦ min x y) κ η) 2 N ω ≤
            (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)}) atTop (𝓝 (cdf (ν : Measure ℝ) x))) ∧
      (¬ ∃ ν : ProbabilityMeasure ℝ, ∀ x : ℝ, ContinuousAt (cdf (ν : Measure ℝ)) x →
        Tendsto (fun N : ℕ ↦ P.real {ω |
          extinctionTime stdMonogamousMating F M η N ω ≤
            (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)}) atTop (𝓝 (cdf (ν : Measure ℝ) x))) := by
  let μ0 : Measure ℝ := Measure.dirac 0
  let κ : Kernel ℝ (ℕ × ℕ) := Kernel.const ℝ (Measure.dirac (1, 1))
  let P := canMeasure μ0 κ
  let F : ℕ → ℕ → CanonicalSample → ℕ := fun _ _ _ ↦ 1
  let M : ℕ → ℕ → CanonicalSample → ℕ := fun _ _ _ ↦ 1
  let g : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ min x y
  have hCan : IsBBPRE P canEta canF canM κ := isBBPRE_infinitePi_compProd μ0 κ
  have hae_one : offspringArray F M =ᵐ[P] offspringArray canF canM := by
    have hae_all : ∀ᵐ ω ∂P, ∀ (n j : ℕ), ω.2 n j = (1, 1) := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro j; rw [ae_iff]
      let D : Set (ℕ × ℕ) := {p | p ≠ (1, 1)}
      have hD : MeasurableSet D := (MeasurableSet.singleton ((1, 1) : ℕ × ℕ)).compl
      have honj : Measurable (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n j) :=
        (measurable_pi_apply j).comp (measurable_pi_apply n)
      let B : Set (ℕ → ℕ → ℕ × ℕ) := (fun o ↦ o n j) ⁻¹' D
      rw [show {ω : CanonicalSample | ¬ ω.2 n j = (1, 1)} = Set.univ ×ˢ B by
        ext ⟨_, _⟩; simp [B, D]]
      change ((Measure.infinitePi fun _ : ℕ ↦ μ0).compProd (offspringProductKernel κ))
        (Set.univ ×ˢ B) = 0
      rw [Measure.compProd_apply_prod MeasurableSet.univ (hD.preimage honj), setLIntegral_univ]
      have hPe0 : ∀ e : ℕ → ℝ, offspringProductKernel κ e B = 0 := fun e ↦ by
        rw [offspringProductKernel_apply,
          show B = (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n j) ⁻¹' D from rfl,
          ← Measure.map_apply honj hD, offspringProductMeasure_map_eval_pair,
          Kernel.const_apply, Measure.dirac_apply' _ hD]
        simp [show ((1, 1) : ℕ × ℕ) ∉ D by simp [D]]
      exact (lintegral_congr hPe0).trans lintegral_zero
    filter_upwards [hae_all] with ω hω
    ext n j <;> simp [F, M, canF, canM, hω n j]
  have hBBPRE : IsBBPRE P canEta F M κ :=
    ⟨hCan.measurable_eta, fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const,
      hCan.indep_eta, hCan.ident_eta, by
        rw [condDistrib_congr_left hae_one]; exact hCan.condDistrib_offspring⟩
  have hcondMean : ∀ z : ℝ, condMeanFst κ z = 1 ∧ condMeanSnd κ z = 1 := fun z ↦ by
    rw [condMeanFst_apply, condMeanSnd_apply, Kernel.const_apply, integral_dirac, integral_dirac]
    exact ⟨Nat.cast_one, Nat.cast_one⟩
  have hxi_zero : ∀ z : ℝ, xiFn g κ z = 0 := fun z ↦ by
    obtain ⟨h1, h2⟩ := hcondMean z; rw [xiFn_apply, h1, h2]; simp [g]
  have hC5 : HasFiniteOffspringMoments P canEta κ 2 :=
    ⟨by norm_num, Eventually.of_forall fun _ ↦ by
      rw [Kernel.const_apply]; exact ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩⟩
  have hEnv : HasFiniteEnvMoments P canEta (fun _ ↦ 1) (fun _ ↦ 1) g κ (1 / 2) 2 :=
    ⟨Eventually.of_forall fun z ↦ by obtain ⟨h1, h2⟩ := hcondMean z; simp [g, h1, h2],
      Eventually.of_forall fun _ ↦ by
        rw [Kernel.const_apply]; exact ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩,
      integrable_comp_canEta_zero (f := fun z ↦ |xiFn g κ z| ^ (1 + 2))
        (integrable_dirac (by simp)),
      integrable_comp_canEta_zero
        (f := fun z ↦ |zetaFn (fun _ ↦ 1) (fun _ ↦ 1) κ (1 / 2) z| ^ (1 + 2))
        (integrable_dirac (by simp))⟩
  have hmean : ∫ ω, xiFn g κ (canEta 0 ω) ∂P = 0 := by simp_rw [hxi_zero, integral_zero]
  have hvar : Var[fun ω ↦ xiFn g κ (canEta 0 ω); P] = 0 := by
    rw [show (fun ω ↦ xiFn g κ (canEta 0 ω)) = 0 from funext fun _ ↦ hxi_zero _, variance_zero]
  have hbbpre_eq : ∀ (N n : ℕ) (ω : CanonicalSample),
      bbpre stdMonogamousMating F M canEta N n ω = N := by
    intro N n ω
    induction n with
    | zero => simp
    | succ n ih => rw [bbpre_succ, ih, stdMonogamousMating_apply]; simp [F, M]
  have hext_top : ∀ N : ℕ, 1 ≤ N → ∀ ω : CanonicalSample,
      extinctionTime stdMonogamousMating F M canEta N ω = ⊤ := fun N hN ω ↦ by
    rw [extinctionTime_eq_top_iff]; intro n _; rw [hbbpre_eq]; omega
  have hhit_top : ∀ N : ℕ, 3 ≤ N → ∀ ω : CanonicalSample,
      rwHittingTime (xi g κ canEta) 2 N ω = ⊤ := fun N hN ω ↦ by
    rw [rwHittingTime_eq_top_iff]; intro n _
    rw [show rwWalk (xi g κ canEta) n ω = 0 by
      rw [rwWalk_def]; exact sum_eq_zero fun i _ ↦ by rw [xi_apply, hxi_zero]]
    exact rwHittingThreshold_neg (by norm_num : (1 : ℝ) < 2) hN
  exact ⟨CanonicalSample, inferInstance, P, inferInstance, canEta, F, M, κ, inferInstance,
    hBBPRE, isSuperadditiveMating_stdMonogamousMating, measurable_stdMonogamousMating,
    hasLipApproxMating_stdMonogamousMating (by norm_num) (by norm_num),
    hC5, hEnv, hmean, hvar, hext_top, hhit_top,
    not_exists_cdf_tendsto_of_eventually_eq_top P hhit_top,
    not_exists_cdf_tendsto_of_eventually_eq_top P hext_top⟩

end Papers.arxiv_2411_07737

end
