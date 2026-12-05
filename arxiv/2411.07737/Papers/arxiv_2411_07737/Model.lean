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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# BBPRE Model, Mating Conditions C1–C7, and Remarks 1–2

Constructive formalization of the bisexual branching process in a random environment (BBPRE),
mating conditions C1–C4, conditional offspring laws via Markov kernels, associated random walk
and error scales, technical conditions C5–C7, and Remarks 1–2 from `arXiv:2411.07737v1`.

Main declarations:
- `IsSuperadditiveMating`, `HasLipApproxMating` (with derived measurability and monotonicity)
- `bbpre`, `bbpreEnv`, `extinctionTime`, `offspringProductMeasure`, `IsBBPRE`
- `condMeanFst`, `condMeanSnd`, `xiFn`, `xi`, `omega1`, `omega2`, `omega3`, `zetaFn`, `zeta`,
  `rwWalk`, `bbpreResidual`
- `HasFiniteOffspringMoments`, `HasFiniteEnvMoments`, `IsCriticalNonDegenerate`
- `exists_wlog_alpha_exponent` (Remark 1), `integrable_zeta_of_component_moments` (Remark 2)

Source correspondence (`arXiv:2411.07737v1`):
- `eq:bbpre-definition` (`bbpre`), `cond:mating-superadditive` (`IsSuperadditiveMating`)
- `cond:mating-apprx-lipsh`, `cond:mating-apprx-scale`, `cond:mating-apprx-apprx`
  (`HasLipApproxMating`)
- `cond:bbpre-technical-step` (`HasFiniteOffspringMoments`), `cond:bbpre-technical-resid`
  (`HasFiniteEnvMoments`), `cond:bbpre-criticality` (`IsCriticalNonDegenerate`)
- Section 1 Remarks 1–2 (`exists_wlog_alpha_exponent`, `integrable_zeta_of_component_moments`)

Source discrepancies: None.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace Papers.arxiv_2411_07737

/-! ### Mating Functions and Conditions C1–C4 -/

/-- Condition C1: a mating function `L : ℕ → ℕ → ℝ → ℕ` is superadditive in `(x, y)`. -/
def IsSuperadditiveMating (L : ℕ → ℕ → ℝ → ℕ) : Prop :=
  ∀ x y u v : ℕ, ∀ z : ℝ, L x y z + L u v z ≤ L (x + u) (y + v) z

/-- Unfolding equality for `IsSuperadditiveMating`. -/
theorem isSuperadditiveMating_def (L : ℕ → ℕ → ℝ → ℕ) :
    IsSuperadditiveMating L =
      ∀ x y u v : ℕ, ∀ z : ℝ, L x y z + L u v z ≤ L (x + u) (y + v) z := by rfl

/-- Characterization of `IsSuperadditiveMating`. -/
@[simp]
theorem isSuperadditiveMating_iff (L : ℕ → ℕ → ℝ → ℕ) :
    IsSuperadditiveMating L ↔
      ∀ x y u v : ℕ, ∀ z : ℝ, L x y z + L u v z ≤ L (x + u) (y + v) z :=
  Iff.rfl

/-- Conditions C2–C4: `L` is approximated up to `ρ(z) * (x + y)^α` (`0 < α < 1`) by a
nonnegative, positively homogeneous, `λ(z)`-Lipschitz function `g`. -/
structure HasLipApproxMating (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ)
    (lam rho : ℝ → ℝ) (α : ℝ) : Prop where
  /-- Lower bound `0 < α` on the approximation exponent in C4. -/
  alpha_pos : 0 < α
  /-- Upper bound `α < 1` on the approximation exponent in C4. -/
  alpha_lt_one : α < 1
  /-- Measurability of the Lipschitz coefficient `λ` in C2. -/
  measurable_lam : Measurable lam
  /-- Positivity of `λ(z)` for every `z : ℝ`. -/
  lam_pos : ∀ z : ℝ, 0 < lam z
  /-- Measurability of the error coefficient `ρ` in C4. -/
  measurable_rho : Measurable rho
  /-- Positivity of `ρ(z)` for every `z : ℝ`. -/
  rho_pos : ∀ z : ℝ, 0 < rho z
  /-- Nonnegativity of `g(x, y, z)` for `x, y ≥ 0` in C2. -/
  g_nonneg : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ g x y z
  /-- Lipschitz bound `|g(x, y, z) - g(u, v, z)| ≤ λ(z) (|x - u| + |y - v|)` in C2. -/
  g_lip : ∀ x y u v z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ u → 0 ≤ v →
    |g x y z - g u v z| ≤ lam z * (|x - u| + |y - v|)
  /-- Positive homogeneity `g(tx, ty, z) = t g(x, y, z)` for `t, x, y ≥ 0` in C3. -/
  g_homog : ∀ t x y z : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → g (t * x) (t * y) z = t * g x y z
  /-- Sublinear approximation bound `|L(x, y, z) - g(x, y, z)| ≤ ρ(z)(x + y)^α` in C4. -/
  approx_bound : ∀ (x y : ℕ) (z : ℝ), |(L x y z : ℝ) - g x y z| ≤ rho z * ((x : ℝ) + y) ^ α

/-- By positive homogeneity C3, `g 0 0 z = 0` for all `z : ℝ`. -/
theorem HasLipApproxMating.g_zero_zero_eq_zero {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) (z : ℝ) :
    g 0 0 z = 0 := by
  simpa using hg.g_homog 0 0 0 z le_rfl le_rfl le_rfl

/-- By C3 and C4, `L 0 0 z = 0` for all `z : ℝ`. -/
theorem HasLipApproxMating.L_zero_zero_eq_zero {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) (z : ℝ) :
    L 0 0 z = 0 := by
  have h := hg.approx_bound 0 0 z
  rw [Nat.cast_zero, zero_add, Real.zero_rpow hg.alpha_pos.ne', mul_zero,
    hg.g_zero_zero_eq_zero z, sub_zero] at h
  exact Nat.cast_eq_zero.mp (abs_nonpos_iff.mp h)

/-- By superadditivity C1 alone, `L 0 0 z = 0` for all `z : ℝ`. -/
theorem IsSuperadditiveMating.L_zero_zero_eq_zero {L : ℕ → ℕ → ℝ → ℕ}
    (hL : IsSuperadditiveMating L) (z : ℝ) : L 0 0 z = 0 := by
  have h := hL 0 0 0 0 z
  rw [add_zero] at h
  omega

/-- Superadditive mating functions are componentwise monotone in `(x, y)`. -/
theorem mono_of_isSuperadditiveMating {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {x₁ y₁ x₂ y₂ : ℕ} {z : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    L x₁ y₁ z ≤ L x₂ y₂ z := by
  have h := hL x₁ y₁ (x₂ - x₁) (y₂ - y₁) z
  rw [Nat.add_sub_of_le hx, Nat.add_sub_of_le hy] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

/-- Linear upper bound on `g` from C2 and C3: `g x y z ≤ λ(z) * (x + y)` for `x, y ≥ 0`. -/
theorem HasLipApproxMating.g_le_lam_mul_add {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) : g x y z ≤ lam z * (x + y) := by
  have h := hg.g_lip x y 0 0 z hx hy le_rfl le_rfl
  rwa [hg.g_zero_zero_eq_zero z, sub_zero, sub_zero, sub_zero,
    abs_of_nonneg (hg.g_nonneg x y z hx hy), abs_of_nonneg hx, abs_of_nonneg hy] at h

/-- Linear upper bound `(L x y z : ℝ) ≤ (λ(z) + ρ(z)) * (x + y)` from C2–C4. -/
theorem mating_linear_upper_bound {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (x y : ℕ) (z : ℝ) : (L x y z : ℝ) ≤ (lam z + rho z) * ((x : ℝ) + y) := by
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩; simp [hg.L_zero_zero_eq_zero z]
  · have hsum_one : (1 : ℝ) ≤ (x : ℝ) + y := by
      exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hxy (Nat.add_eq_zero_iff.mp h)
    have hrpow : ((x : ℝ) + y) ^ α ≤ (x : ℝ) + y := by
      simpa using Real.rpow_le_rpow_of_exponent_le hsum_one hg.alpha_lt_one.le
    have hL_sub : (L x y z : ℝ) - g x y z ≤ rho z * ((x : ℝ) + y) :=
      (le_abs_self _).trans <| (hg.approx_bound x y z).trans <|
        mul_le_mul_of_nonneg_left hrpow (hg.rho_pos z).le
    linarith [hg.g_le_lam_mul_add (Nat.cast_nonneg x) (Nat.cast_nonneg y) z]

/-- Measurability of `z ↦ g (p / d) (q / d) z` (`1 ≤ d`) via C3–C4 as `k → ∞`. -/
theorem HasLipApproxMating.measurable_g_div {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (p q d : ℕ) (hd : 1 ≤ d) :
    Measurable (fun z ↦ g ((p : ℝ) / d) ((q : ℝ) / d) z) := by
  let f : ℕ → ℝ → ℝ := fun k z ↦
    (L ((k + 1) * p) ((k + 1) * q) z : ℝ) / (((k + 1 : ℕ) : ℝ) * d)
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦
    (measurable_from_top.comp (hL ((k + 1) * p) ((k + 1) * q))).div_const _
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun z ↦ ?_)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have ht_pos : ∀ k : ℕ, (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * d := fun k ↦ by positivity
  have hhom : ∀ k : ℕ,
      g (((k + 1) * p : ℕ) : ℝ) (((k + 1) * q : ℕ) : ℝ) z / (((k + 1 : ℕ) : ℝ) * d) =
        g ((p : ℝ) / d) ((q : ℝ) / d) z := fun k ↦ by
    have hp : (((k + 1) * p : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ) * d) * ((p : ℝ) / d) := by
      push_cast; field_simp
    have hq : (((k + 1) * q : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ) * d) * ((q : ℝ) / d) := by
      push_cast; field_simp
    rw [hp, hq, hg.g_homog _ _ _ z (ht_pos k).le (by positivity) (by positivity)]
    field_simp
  have hbound : ∀ k : ℕ,
      |f k z - g ((p : ℝ) / d) ((q : ℝ) / d) z| ≤
        (rho z * ((p : ℝ) + q) ^ α / d) * ((k + 1 : ℕ) : ℝ) ^ (-(1 - α)) := fun k ↦ by
    rw [← hhom k]
    change |(L ((k + 1) * p) ((k + 1) * q) z : ℝ) / (((k + 1 : ℕ) : ℝ) * d) -
        g (((k + 1) * p : ℕ) : ℝ) (((k + 1) * q : ℕ) : ℝ) z /
          (((k + 1 : ℕ) : ℝ) * d)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (ht_pos k)]
    have happrox := hg.approx_bound ((k + 1) * p) ((k + 1) * q) z
    have hsum_eq : (((k + 1) * p : ℕ) : ℝ) + (((k + 1) * q : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * ((p : ℝ) + q) := by push_cast; ring
    rw [hsum_eq, Real.mul_rpow (Nat.cast_nonneg _) (by positivity)] at happrox
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc
      |(L ((k + 1) * p) ((k + 1) * q) z : ℝ) -
          g (((k + 1) * p : ℕ) : ℝ) (((k + 1) * q : ℕ) : ℝ) z| /
          (((k + 1 : ℕ) : ℝ) * d)
        ≤ (rho z * (((k + 1 : ℕ) : ℝ) ^ α * ((p : ℝ) + q) ^ α)) /
            (((k + 1 : ℕ) : ℝ) * d) := div_le_div_of_nonneg_right happrox (ht_pos k).le
      _ = (rho z * ((p : ℝ) + q) ^ α / d) *
            (((k + 1 : ℕ) : ℝ) ^ α / ((k + 1 : ℕ) : ℝ)) := by ring
      _ = (rho z * ((p : ℝ) + q) ^ α / d) * ((k + 1 : ℕ) : ℝ) ^ (-(1 - α)) := by
          rw [neg_sub, Real.rpow_sub hk_pos, Real.rpow_one]
  have htend_zero : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hg.alpha_lt_one)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun k ↦ abs_nonneg _) hbound
    (by simpa using htend_zero.const_mul (rho z * ((p : ℝ) + q) ^ α / d))

/-- General measurability of `x ↦ g (m₁ x) (m₂ x) (η x)` for nonnegative measurable `m₁, m₂`
and measurable `η`. -/
theorem HasLipApproxMating.measurable_g_comp {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z))
    {X : Type*} [MeasurableSpace X] {m₁ m₂ η : X → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hη : Measurable η)
    (hm₁_nonneg : ∀ x, 0 ≤ m₁ x) (hm₂_nonneg : ∀ x, 0 ≤ m₂ x) :
    Measurable (fun x ↦ g (m₁ x) (m₂ x) (η x)) := by
  let a₁ : ℕ → X → ℕ := fun n x ↦ Nat.floor (((n + 1 : ℕ) : ℝ) * m₁ x)
  let a₂ : ℕ → X → ℕ := fun n x ↦ Nat.floor (((n + 1 : ℕ) : ℝ) * m₂ x)
  let approx : ℕ → X → ℝ := fun n x ↦
    g ((a₁ n x : ℝ) / ((n + 1 : ℕ) : ℝ)) ((a₂ n x : ℝ) / ((n + 1 : ℕ) : ℝ)) (η x)
  have happrox_meas : ∀ n, Measurable (approx n) := fun n s hs ↦ by
    have hpre : approx n ⁻¹' s = ⋃ p : ℕ, ⋃ q : ℕ,
        ({x | a₁ n x = p} ∩ {x | a₂ n x = q}) ∩
          (η ⁻¹' ((fun z ↦ g ((p : ℝ) / ((n + 1 : ℕ) : ℝ))
            ((q : ℝ) / ((n + 1 : ℕ) : ℝ)) z) ⁻¹' s)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        approx]
      exact ⟨fun hx ↦ ⟨a₁ n x, a₂ n x, ⟨rfl, rfl⟩, hx⟩,
        fun ⟨p, q, ⟨hp, hq⟩, hx⟩ ↦ by simpa [hp, hq] using hx⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ ?_
    refine (((measurable_const.mul hm₁).nat_floor (MeasurableSet.singleton p)).inter
      ((measurable_const.mul hm₂).nat_floor (MeasurableSet.singleton q))).inter ?_
    exact hη ((hg.measurable_g_div hL p q (n + 1) (Nat.succ_pos n)) hs)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hdiff : ∀ (m : X → ℝ), (∀ y, 0 ≤ m y) → ∀ n : ℕ,
      |(Nat.floor (((n + 1 : ℕ) : ℝ) * m x) : ℝ) / ((n + 1 : ℕ) : ℝ) - m x| ≤
        ((n + 1 : ℕ) : ℝ)⁻¹ := fun m hm n ↦ by
    have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle := Nat.floor_le (mul_nonneg hd.le (hm x))
    have hlt := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * m x)
    have hle_div : (Nat.floor (((n + 1 : ℕ) : ℝ) * m x) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ m x :=
      (div_le_iff₀ hd).mpr (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_div),
      inv_eq_one_div, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  have hbound : ∀ n : ℕ,
      |approx n x - g (m₁ x) (m₂ x) (η x)| ≤ (2 * lam (η x)) * ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
    have hlip := hg.g_lip ((a₁ n x : ℝ) / ((n + 1 : ℕ) : ℝ))
      ((a₂ n x : ℝ) / ((n + 1 : ℕ) : ℝ)) (m₁ x) (m₂ x) (η x)
      (by positivity) (by positivity) (hm₁_nonneg x) (hm₂_nonneg x)
    refine hlip.trans ?_
    have hsum := add_le_add (hdiff m₁ hm₁_nonneg n) (hdiff m₂ hm₂_nonneg n)
    exact (mul_le_mul_of_nonneg_left hsum (hg.lam_pos (η x)).le).trans_eq (by ring)
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun n ↦ abs_nonneg _) hbound
    (by simpa using htend_inv.const_mul (2 * lam (η x)))

/-- Monotonicity of `HasLipApproxMating` in the exponent `α`: if `α ≤ α' < 1`, then
`HasLipApproxMating L g lam rho α'`. -/
theorem HasLipApproxMating.mono_exponent {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α α' : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hα : α ≤ α') (hα' : α' < 1) : HasLipApproxMating L g lam rho α' where
  alpha_pos := hg.alpha_pos.trans_le hα
  alpha_lt_one := hα'
  measurable_lam := hg.measurable_lam
  lam_pos := hg.lam_pos
  measurable_rho := hg.measurable_rho
  rho_pos := hg.rho_pos
  g_nonneg := hg.g_nonneg
  g_lip := hg.g_lip
  g_homog := hg.g_homog
  approx_bound x y z := by
    refine (hg.approx_bound x y z).trans ?_
    by_cases hxy : x = 0 ∧ y = 0
    · rcases hxy with ⟨rfl, rfl⟩
      simp [Real.zero_rpow hg.alpha_pos.ne', Real.zero_rpow (hg.alpha_pos.trans_le hα).ne']
    · have hsum_one : (1 : ℝ) ≤ (x : ℝ) + y := by
        exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hxy (Nat.add_eq_zero_iff.mp h)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hsum_one hα)
        (hg.rho_pos z).le

/-! ### Constructive BBPRE and Extinction Time -/

/-- Constructive bisexual branching process in a random environment (`bbpre`), starting with
`N` couples at generation `0`. -/
def bbpre {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ) (η : ℕ → Ω → ℝ)
    (N : ℕ) : ℕ → Ω → ℕ
  | 0, _ => N
  | n + 1, ω =>
    L (∑ j ∈ range (bbpre L F M η N n ω), F n j ω)
      (∑ j ∈ range (bbpre L F M η N n ω), M n j ω) (η n ω)

/-- Initial value `bbpre L F M η N 0 ω = N`. -/
@[simp]
theorem bbpre_zero {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ) (η : ℕ → Ω → ℝ)
    (N : ℕ) (ω : Ω) : bbpre L F M η N 0 ω = N := by rfl

/-- One-step recurrence for `bbpre`. -/
theorem bbpre_succ {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ) (η : ℕ → Ω → ℝ)
    (N n : ℕ) (ω : Ω) :
    bbpre L F M η N (n + 1) ω =
      L (∑ j ∈ range (bbpre L F M η N n ω), F n j ω)
        (∑ j ∈ range (bbpre L F M η N n ω), M n j ω) (η n ω) := by rfl

/-- Once `bbpre` reaches `0`, it remains `0` at the next step whenever `L 0 0 z = 0` for all
`z`. -/
theorem bbpre_eq_zero_succ {Ω : Type*} {L : ℕ → ℕ → ℝ → ℕ} {F M : ℕ → ℕ → Ω → ℕ}
    {η : ℕ → Ω → ℝ} {N n : ℕ} {ω : Ω} (hL0 : ∀ z : ℝ, L 0 0 z = 0)
    (hn : bbpre L F M η N n ω = 0) : bbpre L F M η N (n + 1) ω = 0 := by
  rw [bbpre_succ, hn, range_zero, sum_empty, sum_empty, hL0]

/-- `0` is an absorbing state for `bbpre` whenever `L 0 0 z = 0` for all `z`. -/
theorem bbpre_eq_zero_of_le {Ω : Type*} {L : ℕ → ℕ → ℝ → ℕ} {F M : ℕ → ℕ → Ω → ℕ}
    {η : ℕ → Ω → ℝ} {N m n : ℕ} {ω : Ω} (hL0 : ∀ z : ℝ, L 0 0 z = 0)
    (hmn : m ≤ n) (hm : bbpre L F M η N m ω = 0) : bbpre L F M η N n ω = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using hm
  | succ k ih => exact bbpre_eq_zero_succ hL0 (ih (Nat.le_add_right m k))

/-- Measurability of `bbpre` at each generation `n`. -/
theorem bbpre_measurable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z))
    {F M : ℕ → ℕ → Ω → ℕ} (hF : ∀ n j : ℕ, Measurable (F n j))
    (hM : ∀ n j : ℕ, Measurable (M n j)) {η : ℕ → Ω → ℝ} (hη : ∀ n : ℕ, Measurable (η n))
    (N n : ℕ) : Measurable (bbpre L F M η N n) := by
  induction n with
  | zero =>
    rw [show bbpre L F M η N 0 = fun _ ↦ N from funext (bbpre_zero L F M η N)]
    exact measurable_const
  | succ n ih =>
    intro s hs
    have hpre : bbpre L F M η N (n + 1) ⁻¹' s = ⋃ k : ℕ, ⋃ a : ℕ, ⋃ b : ℕ,
        {ω | bbpre L F M η N n ω = k} ∩ {ω | ∑ j ∈ range k, F n j ω = a} ∩
          {ω | ∑ j ∈ range k, M n j ω = b} ∩ {ω | L a b (η n ω) ∈ s} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        bbpre_succ]
      exact ⟨fun hω ↦ ⟨_, _, _, ⟨⟨⟨rfl, rfl⟩, rfl⟩, hω⟩⟩,
        fun ⟨_, _, _, ⟨⟨⟨hk, ha⟩, hb⟩, hω⟩⟩ ↦ by simpa [hk, ha, hb] using hω⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun a ↦
      MeasurableSet.iUnion fun b ↦ ?_
    exact (((ih (MeasurableSet.singleton k)).inter
      ((Finset.measurable_sum _ fun j _ ↦ hF n j) (MeasurableSet.singleton a))).inter
      ((Finset.measurable_sum _ fun j _ ↦ hM n j) (MeasurableSet.singleton b))).inter
      ((hL a b).comp (hη n) hs)

/-- Environment sequence `ω ↦ (η 0 ω, η 1 ω, ...)`. -/
def envSeq {Ω : Type*} (η : ℕ → Ω → ℝ) (ω : Ω) : ℕ → ℝ := fun n ↦ η n ω

/-- Unfolding equality for `envSeq`. -/
theorem envSeq_def {Ω : Type*} (η : ℕ → Ω → ℝ) : envSeq η = fun ω n ↦ η n ω := by rfl

/-- Evaluation of `envSeq` at index `n`. -/
@[simp]
theorem envSeq_apply {Ω : Type*} (η : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    envSeq η ω n = η n ω := by rfl

/-- Offspring array `ω ↦ ((n, j) ↦ (F n j ω, M n j ω))`. -/
def offspringArray {Ω : Type*} (F M : ℕ → ℕ → Ω → ℕ) (ω : Ω) : ℕ → ℕ → ℕ × ℕ :=
  fun n j ↦ (F n j ω, M n j ω)

/-- Unfolding equality for `offspringArray`. -/
theorem offspringArray_def {Ω : Type*} (F M : ℕ → ℕ → Ω → ℕ) :
    offspringArray F M = fun ω n j ↦ (F n j ω, M n j ω) := by rfl

/-- Evaluation of `offspringArray` at `(n, j)`. -/
@[simp]
theorem offspringArray_apply {Ω : Type*} (F M : ℕ → ℕ → Ω → ℕ) (ω : Ω) (n j : ℕ) :
    offspringArray F M ω n j = (F n j ω, M n j ω) := by rfl

/-- σ-algebra generated by the entire environment sequence `η`. -/
@[instance_reducible]
def envSigma {Ω : Type*} (η : ℕ → Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (envSeq η) inferInstance

/-- Unfolding equality for `envSigma`. -/
theorem envSigma_def {Ω : Type*} (η : ℕ → Ω → ℝ) :
    envSigma η = MeasurableSpace.comap (envSeq η) inferInstance := by rfl

/-- Quenched BBPRE evaluated on environment sequence `e : ℕ → ℝ` and offspring array `o`. -/
def bbpreEnv (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N n : ℕ) (o : ℕ → ℕ → ℕ × ℕ) : ℕ :=
  bbpre L (fun n j o ↦ (o n j).1) (fun n j o ↦ (o n j).2) (fun n _ ↦ e n) N n o

/-- Unfolding equality for `bbpreEnv`. -/
theorem bbpreEnv_def (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N : ℕ) :
    bbpreEnv L e N =
      bbpre L (fun n j o ↦ (o n j).1) (fun n j o ↦ (o n j).2) (fun n _ ↦ e n) N := by rfl

/-- Initial value `bbpreEnv L e N 0 o = N`. -/
@[simp]
theorem bbpreEnv_zero (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N : ℕ) (o : ℕ → ℕ → ℕ × ℕ) :
    bbpreEnv L e N 0 o = N := by rfl

/-- One-step recurrence for `bbpreEnv`. -/
theorem bbpreEnv_succ (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N n : ℕ) (o : ℕ → ℕ → ℕ × ℕ) :
    bbpreEnv L e N (n + 1) o =
      L (∑ j ∈ range (bbpreEnv L e N n o), (o n j).1)
        (∑ j ∈ range (bbpreEnv L e N n o), (o n j).2) (e n) := by rfl

/-- `bbpre` agrees pointwise with `bbpreEnv` applied to `envSeq η ω` and
`offspringArray F M ω`. -/
theorem bbpre_eq_bbpreEnv {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) :
    bbpre L F M η N n ω = bbpreEnv L (envSeq η ω) N n (offspringArray F M ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [bbpre_succ, bbpreEnv_succ, ih]; rfl

/-- Measurability of `bbpreEnv L e N n` as a function of the offspring array `o`. -/
theorem bbpreEnv_measurable {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (e : ℕ → ℝ) (N n : ℕ) :
    Measurable (bbpreEnv L e N n) := by
  rw [bbpreEnv_def]
  exact bbpre_measurable hL
    (fun n j ↦ measurable_fst.comp ((measurable_pi_apply j).comp (measurable_pi_apply n)))
    (fun n j ↦ measurable_snd.comp ((measurable_pi_apply j).comp (measurable_pi_apply n)))
    (fun _ ↦ measurable_const) N n

/-- Joint measurability of `(e, o) ↦ bbpreEnv L e N n o` on `(ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ)`. -/
theorem bbpreEnv_uncurry_measurable {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (N n : ℕ) :
    Measurable (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) ↦ bbpreEnv L p.1 N n p.2) := by
  have heq : (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) ↦ bbpreEnv L p.1 N n p.2) =
      bbpre L (fun n j p ↦ (p.2 n j).1) (fun n j p ↦ (p.2 n j).2) (fun n p ↦ p.1 n) N n := by
    ext p
    induction n with
    | zero => simp
    | succ n ih => rw [bbpreEnv_succ, bbpre_succ]; congr 1 <;> rw [ih]
  rw [heq]
  exact bbpre_measurable hL
    (fun n j ↦ measurable_fst.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_snd)))
    (fun n j ↦ measurable_snd.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_snd)))
    (fun n ↦ (measurable_pi_apply n).comp measurable_fst) N n

/-- Extinction time `τ = inf { n ≥ 1 | N_n = 0 }` taking values in `ℕ∞`. -/
def extinctionTime {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ bbpre L F M η N n ω = 0), (n : ℕ∞)

/-- Unfolding equality for `extinctionTime`. -/
theorem extinctionTime_def {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    extinctionTime L F M η N ω =
      ⨅ (n : ℕ) (_ : 1 ≤ n ∧ bbpre L F M η N n ω = 0), (n : ℕ∞) := by rfl

/-- The extinction time is always at least `1`. -/
theorem one_le_extinctionTime {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : 1 ≤ extinctionTime L F M η N ω := by
  rw [extinctionTime_def]
  exact le_iInf fun n ↦ le_iInf fun hn ↦ by exact_mod_cast hn.1

/-- The extinction time is always strictly positive. -/
theorem extinctionTime_pos {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : 0 < extinctionTime L F M η N ω :=
  lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (one_le_extinctionTime L F M η N ω)

/-- Characterization of `extinctionTime ≤ k` without absorption assumptions. -/
theorem extinctionTime_le_iff_exists {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N k : ℕ) (ω : Ω) :
    extinctionTime L F M η N ω ≤ (k : ℕ∞) ↔
      ∃ n : ℕ, n ≤ k ∧ 1 ≤ n ∧ bbpre L F M η N n ω = 0 := by
  constructor
  · intro hk
    rw [extinctionTime_def] at hk
    have hlt_top := lt_of_le_of_lt hk (WithTop.coe_lt_top k)
    have hne : {n : ℕ | 1 ≤ n ∧ bbpre L F M η N n ω = 0}.Nonempty := by
      by_contra hempty
      exact hlt_top.ne (iInf_eq_top.mpr fun n ↦ iInf_eq_top.mpr fun hn ↦
        False.elim (hempty ⟨n, hn⟩))
    have hinf_eq : (⨅ (n : ℕ) (_ : 1 ≤ n ∧ bbpre L F M η N n ω = 0), (n : ℕ∞)) =
        ((sInf {n : ℕ | 1 ≤ n ∧ bbpre L F M η N n ω = 0} : ℕ) : ℕ∞) :=
      (ENat.natCast_sInf hne).symm
    rw [hinf_eq, Nat.cast_le] at hk
    have hmem := Nat.sInf_mem hne
    exact ⟨_, hk, hmem.1, hmem.2⟩
  · rintro ⟨n, hnk, hn1, hbn⟩
    rw [extinctionTime_def]
    exact (iInf_le _ n).trans ((iInf_le _ ⟨hn1, hbn⟩).trans (by exact_mod_cast hnk))

/-- Characterization of `extinctionTime ≤ k` for `1 ≤ k` when `0` is absorbing. -/
theorem extinctionTime_le_iff {Ω : Type*} {L : ℕ → ℕ → ℝ → ℕ} (hL0 : ∀ z : ℝ, L 0 0 z = 0)
    (F M : ℕ → ℕ → Ω → ℕ) (η : ℕ → Ω → ℝ) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    extinctionTime L F M η N ω ≤ (k : ℕ∞) ↔ bbpre L F M η N k ω = 0 := by
  rw [extinctionTime_le_iff_exists]
  exact ⟨fun ⟨_, hnk, _, hbn⟩ ↦ bbpre_eq_zero_of_le hL0 hnk hbn,
    fun hbk ↦ ⟨k, le_rfl, hk, hbk⟩⟩

/-- Characterization of `k < extinctionTime` for `1 ≤ k` when `0` is absorbing. -/
theorem lt_extinctionTime_iff {Ω : Type*} {L : ℕ → ℕ → ℝ → ℕ} (hL0 : ∀ z : ℝ, L 0 0 z = 0)
    (F M : ℕ → ℕ → Ω → ℕ) (η : ℕ → Ω → ℝ) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    (k : ℕ∞) < extinctionTime L F M η N ω ↔ 0 < bbpre L F M η N k ω := by
  rw [← not_le, extinctionTime_le_iff hL0 F M η N hk ω, Nat.pos_iff_ne_zero]

/-- Characterization of `extinctionTime = ⊤`. -/
theorem extinctionTime_eq_top_iff {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    extinctionTime L F M η N ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → bbpre L F M η N n ω ≠ 0 := by
  rw [extinctionTime_def, iInf_eq_top]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false, not_and]

/-- Measurability of the extinction time `extinctionTime L F M η N`. -/
theorem extinctionTime_measurable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z))
    {F M : ℕ → ℕ → Ω → ℕ} (hF : ∀ n j : ℕ, Measurable (F n j))
    (hM : ∀ n j : ℕ, Measurable (M n j))
    {η : ℕ → Ω → ℝ} (hη : ∀ n : ℕ, Measurable (η n)) (N : ℕ) :
    Measurable (extinctionTime L F M η N) := by
  have hbb := bbpre_measurable hL hF hM hη N
  have hle : ∀ k : ℕ, MeasurableSet {ω | extinctionTime L F M η N ω ≤ (k : ℕ∞)} := fun k ↦ by
    have heq : {ω | extinctionTime L F M η N ω ≤ (k : ℕ∞)} =
        ⋃ n ∈ Icc 1 k, {ω | bbpre L F M η N n ω = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_Icc, exists_prop,
        extinctionTime_le_iff_exists]
      exact ⟨fun ⟨n, hnk, hn1, h0⟩ ↦ ⟨n, ⟨hn1, hnk⟩, h0⟩,
        fun ⟨n, ⟨hn1, hnk⟩, h0⟩ ↦ ⟨n, hnk, hn1, h0⟩⟩
    rw [heq]
    exact measurableSet_biUnion _ fun n _ ↦ (hbb n) (MeasurableSet.singleton 0)
  intro s _
  rw [show s = ⋃ a ∈ s, ({a} : Set ℕ∞) by ext x; simp, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ ?_
  by_cases ha : a = ⊤
  · subst ha
    have heq : (extinctionTime L F M η N ⁻¹' {⊤}) =
        (⋃ k : ℕ, {ω | extinctionTime L F M η N ω ≤ (k : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      refine ⟨fun h k ↦ by simp [h], fun h ↦ by_contra fun hne ↦ ?_⟩
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      exact h k hk.symm.le
    rw [heq]
    exact (MeasurableSet.iUnion hle).compl
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    cases k with
    | zero =>
      have heq : extinctionTime L F M η N ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext ω; simp [(extinctionTime_pos L F M η N ω).ne']
      rw [heq]
      exact MeasurableSet.empty
    | succ k =>
      have heq : extinctionTime L F M η N ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
          {ω | extinctionTime L F M η N ω ≤ ((k + 1 : ℕ) : ℕ∞)} \
            {ω | extinctionTime L F M η N ω ≤ (k : ℕ∞)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.le, by rw [h]; exact_mod_cast Nat.not_succ_le_self k⟩,
          fun ⟨h1, h2⟩ ↦ le_antisymm h1 ((ENat.add_one_le_iff (by simp)).mpr (not_le.mp h2))⟩
      rw [heq]
      exact (hle (k + 1)).diff (hle k)

/-! ### Conditional Offspring Law and `IsBBPRE` -/

/-- Quenched infinite-product offspring distribution given the full environment sequence `e`,
with conditionally independent i.i.d. pairs `(F_{n,j}, M_{n,j}) ~ κ(e n)`. -/
def offspringProductMeasure (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) :
    Measure (ℕ → ℕ → ℕ × ℕ) :=
  Measure.infinitePi fun n ↦ Measure.infinitePi fun _ : ℕ ↦ κ (e n)

/-- Unfolding equality for `offspringProductMeasure`. -/
theorem offspringProductMeasure_def (κ : Kernel ℝ (ℕ × ℕ)) :
    offspringProductMeasure κ =
      fun e ↦ Measure.infinitePi fun n ↦ Measure.infinitePi fun _ : ℕ ↦ κ (e n) := by rfl

/-- Applied unfolding equality for `offspringProductMeasure`. -/
theorem offspringProductMeasure_apply (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) :
    offspringProductMeasure κ e =
      Measure.infinitePi fun n ↦ Measure.infinitePi fun _ : ℕ ↦ κ (e n) := by rfl

/-- `offspringProductMeasure κ e` is a probability measure for every `e : ℕ → ℝ`. -/
instance instIsProbabilityMeasureOffspringProductMeasure
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] (e : ℕ → ℝ) :
    IsProbabilityMeasure (offspringProductMeasure κ e) := by
  rw [offspringProductMeasure_apply]
  infer_instance

private theorem measurable_infinitePi_const_kernel (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    Measurable (fun z : ℝ ↦ Measure.infinitePi fun _ : ℕ ↦ κ z) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  rw [show (fun z : ℝ ↦ (Measure.infinitePi fun _ : ℕ ↦ κ z) ((s : Set ℕ).pi t)) =
      fun z ↦ ∏ j ∈ s, κ z (t j) from
    funext fun z ↦ Measure.infinitePi_pi (fun _ ↦ κ z) (fun j _ ↦ ht j)]
  exact Finset.measurable_prod s fun j _ ↦ κ.measurable_coe (ht j)

private theorem measurable_offspringProductMeasure (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    Measurable (offspringProductMeasure κ) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  rw [show (fun e : ℕ → ℝ ↦ offspringProductMeasure κ e ((s : Set ℕ).pi t)) =
      fun e ↦ ∏ n ∈ s, (Measure.infinitePi fun _ : ℕ ↦ κ (e n)) (t n) from funext fun e ↦ by
    rw [offspringProductMeasure_apply]
    exact Measure.infinitePi_pi (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ κ (e n))
      (fun n _ ↦ ht n)]
  exact Finset.measurable_prod s fun n _ ↦
    ((Measure.measurable_coe (ht n)).comp (measurable_infinitePi_const_kernel κ)).comp
      (measurable_pi_apply n)

/-- The Markov kernel `(e : ℕ → ℝ) ↦ offspringProductMeasure κ e`. -/
def offspringProductKernel (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    Kernel (ℕ → ℝ) (ℕ → ℕ → ℕ × ℕ) where
  toFun := offspringProductMeasure κ
  measurable' := measurable_offspringProductMeasure κ

/-- Evaluation of `offspringProductKernel`. -/
@[simp]
theorem offspringProductKernel_apply (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] (e : ℕ → ℝ) :
    offspringProductKernel κ e = offspringProductMeasure κ e := by rfl

/-- `offspringProductKernel κ` is a Markov kernel. -/
instance instIsMarkovKernelOffspringProductKernel (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] :
    IsMarkovKernel (offspringProductKernel κ) :=
  ⟨fun e ↦ by rw [offspringProductKernel_apply]; infer_instance⟩

/-- Structural specification of a BBPRE with i.i.d. environment `η` and conditional offspring
Markov kernel `κ`. -/
structure IsBBPRE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (η : ℕ → Ω → ℝ) (F M : ℕ → ℕ → Ω → ℕ)
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] : Prop where
  /-- Each environment coordinate `η n` is measurable. -/
  measurable_eta : ∀ n : ℕ, Measurable (η n)
  /-- Each female offspring count `F n j` is measurable. -/
  measurable_F : ∀ n j : ℕ, Measurable (F n j)
  /-- Each male offspring count `M n j` is measurable. -/
  measurable_M : ∀ n j : ℕ, Measurable (M n j)
  /-- The environment variables `η n` are mutually independent. -/
  indep_eta : iIndepFun η P
  /-- The environment variables `η n` are identically distributed with law `P.map (η 0)`. -/
  ident_eta : ∀ n : ℕ, IdentDistrib (η n) (η 0) P P
  /-- Conditional on `envSeq η`, the offspring array has law `offspringProductMeasure κ`. -/
  condDistrib_offspring :
    ∀ᵐ e ∂(P.map (envSeq η)),
      condDistrib (offspringArray F M) (envSeq η) P e = offspringProductMeasure κ e

/-- `envSigma η` is a sub-σ-algebra of the ambient measurable space on `Ω`. -/
theorem envSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {η : ℕ → Ω → ℝ}
    (hη : ∀ n : ℕ, Measurable (η n)) : envSigma η ≤ mΩ :=
  (measurable_pi_iff.mpr hη).comap_le

/-- `envSigma η` is a sub-σ-algebra under `IsBBPRE`. -/
theorem IsBBPRE.envSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (h : IsBBPRE P η F M κ) :
    envSigma η ≤ mΩ :=
  Papers.arxiv_2411_07737.envSigma_le h.measurable_eta

section BBPRELaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ} {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]

/-- Measurability of `envSeq η` under `IsBBPRE`. -/
theorem IsBBPRE.measurable_envSeq (h : IsBBPRE P η F M κ) : Measurable (envSeq η) :=
  measurable_pi_iff.mpr h.measurable_eta

/-- Measurability of `offspringArray F M` under `IsBBPRE`. -/
theorem IsBBPRE.measurable_offspringArray (h : IsBBPRE P η F M κ) :
    Measurable (offspringArray F M) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun j ↦
    (h.measurable_F n j).prodMk (h.measurable_M n j)

/-- Any property holding `P.map (η 0)`-a.e. holds simultaneously at all times `n : ℕ` for
`P.map (envSeq η)`-a.e. environment sequence `e`. -/
theorem IsBBPRE.ae_forall_env (h : IsBBPRE P η F M κ) {p : ℝ → Prop}
    (hp : ∀ᵐ z ∂(P.map (η 0)), p z) :
    ∀ᵐ e ∂(P.map (envSeq η)), ∀ n : ℕ, p (e n) := by
  rw [ae_all_iff]
  intro n
  have hmap : (P.map (envSeq η)).map (fun e : ℕ → ℝ ↦ e n) = P.map (η 0) := by
    rw [Measure.map_map (measurable_pi_apply n) h.measurable_envSeq]
    exact (h.ident_eta n).map_eq
  refine ae_of_ae_map (measurable_pi_apply n).aemeasurable ?_
  rwa [hmap]

/-- Any property holding `P.map (η 0)`-a.e. holds `P`-a.e. simultaneously for all `η n`. -/
theorem IsBBPRE.ae_forall_eta (h : IsBBPRE P η F M κ) {p : ℝ → Prop}
    (hp : ∀ᵐ z ∂(P.map (η 0)), p z) : ∀ᵐ ω ∂P, ∀ n : ℕ, p (η n ω) :=
  ae_of_ae_map h.measurable_envSeq.aemeasurable (h.ae_forall_env hp)

/-- Product-form bridge from `condExp (envSigma η) P` to integration against
`offspringProductMeasure κ`. -/
theorem IsBBPRE.condExp_prod_ae_eq_integral_offspringProduct {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsBBPRE P η F M κ) {f : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) → E}
    (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (envSeq η ω, offspringArray F M ω)) P) :
    P[fun ω ↦ f (envSeq η ω, offspringArray F M ω) | envSigma η] =ᵐ[P]
      fun ω ↦ ∫ o, f (envSeq η ω, o) ∂offspringProductMeasure κ (envSeq η ω) := by
  have hcond := condExp_prod_ae_eq_integral_condDistrib (μ := P) h.measurable_envSeq
    h.measurable_offspringArray.aemeasurable hf hf_int
  have hlaw : ∀ᵐ ω ∂P,
      condDistrib (offspringArray F M) (envSeq η) P (envSeq η ω) =
        offspringProductMeasure κ (envSeq η ω) :=
    ae_of_ae_map h.measurable_envSeq.aemeasurable h.condDistrib_offspring
  rw [envSigma_def]
  filter_upwards [hcond, hlaw] with ω hω1 hω2
  rw [hω1, hω2]

/-- Curried bridge from `condExp (envSigma η) P` to integration against
`offspringProductMeasure κ`. -/
theorem IsBBPRE.condExp_ae_eq_integral_offspringProduct {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsBBPRE P η F M κ) {f : (ℕ → ℝ) → (ℕ → ℕ → ℕ × ℕ) → E}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hf_int : Integrable (fun ω ↦ f (envSeq η ω) (offspringArray F M ω)) P) :
    P[fun ω ↦ f (envSeq η ω) (offspringArray F M ω) | envSigma η] =ᵐ[P]
      fun ω ↦ ∫ o, f (envSeq η ω) o ∂offspringProductMeasure κ (envSeq η ω) :=
  h.condExp_prod_ae_eq_integral_offspringProduct hf hf_int

/-- Event conditional probability `P(A | envSigma η)` expressed via `offspringProductMeasure`. -/
theorem IsBBPRE.condExp_indicator_ae_eq_offspringProduct (h : IsBBPRE P η F M κ)
    {S : Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ))} (hS : MeasurableSet S) :
    P[((fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
        envSigma η] =ᵐ[P]
      fun ω ↦ (offspringProductMeasure κ (envSeq η ω)).real {o | (envSeq η ω, o) ∈ S} := by
  have hind : ((fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (envSeq η ω, offspringArray F M ω) := rfl
  rw [hind]
  have hf_int : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ))
      (envSeq η ω, offspringArray F M ω)) P :=
    (integrable_const (1 : ℝ)).indicator
      (hS.preimage (h.measurable_envSeq.prodMk h.measurable_offspringArray))
  filter_upwards [h.condExp_prod_ae_eq_integral_offspringProduct
    (stronglyMeasurable_const.indicator hS) hf_int] with ω hω
  rw [hω]
  have hsec : MeasurableSet {o : ℕ → ℕ → ℕ × ℕ | (envSeq η ω, o) ∈ S} :=
    measurable_prodMk_left hS
  have hsec_eq : (fun o ↦ S.indicator (fun _ ↦ (1 : ℝ)) (envSeq η ω, o)) =
      ({o : ℕ → ℕ → ℕ × ℕ | (envSeq η ω, o) ∈ S}).indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [hsec_eq, integral_indicator hsec, setIntegral_const, smul_eq_mul, mul_one]

/-- Total probability formula integrating the quenched `offspringProductMeasure` over `P`. -/
theorem IsBBPRE.measureReal_eq_integral_offspringProduct (h : IsBBPRE P η F M κ)
    {S : Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ))} (hS : MeasurableSet S) :
    P.real ((fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S) =
      ∫ ω, (offspringProductMeasure κ (envSeq η ω)).real
        {o | (envSeq η ω, o) ∈ S} ∂P := by
  have hA : MeasurableSet ((fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S) :=
    hS.preimage (h.measurable_envSeq.prodMk h.measurable_offspringArray)
  have h1 : P.real ((fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S) =
      ∫ ω, P[((fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S).indicator
        (fun _ ↦ (1 : ℝ)) | envSigma η] ω ∂P := by
    rw [integral_condExp h.envSigma_le, integral_indicator hA, setIntegral_const,
      smul_eq_mul, mul_one]
  rw [h1]
  exact integral_congr_ae (h.condExp_indicator_ae_eq_offspringProduct hS)

/-- Total probability formula integrating the quenched `offspringProductMeasure` over
`P.map (envSeq η)`. -/
theorem IsBBPRE.measureReal_eq_integral_map_offspringProduct (h : IsBBPRE P η F M κ)
    {S : Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ))} (hS : MeasurableSet S) :
    P.real ((fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S) =
      ∫ e, (offspringProductMeasure κ e).real {o | (e, o) ∈ S} ∂(P.map (envSeq η)) := by
  rw [h.measureReal_eq_integral_offspringProduct hS]
  have hmeas_enn :
      Measurable (fun e : ℕ → ℝ ↦ (offspringProductMeasure κ e) {o | (e, o) ∈ S}) := by
    change Measurable fun e ↦ (offspringProductKernel κ e) (Prod.mk e ⁻¹' S)
    exact Kernel.measurable_kernel_prodMk_left (κ := offspringProductKernel κ) hS
  have hmeas : AEStronglyMeasurable
      (fun e : ℕ → ℝ ↦ (offspringProductMeasure κ e).real {o | (e, o) ∈ S})
      (P.map (envSeq η)) :=
    (show Measurable (fun e : ℕ → ℝ ↦ (offspringProductMeasure κ e).real {o | (e, o) ∈ S}) by
      simpa [measureReal_def] using hmeas_enn.ennreal_toReal).aestronglyMeasurable
  exact (integral_map h.measurable_envSeq.aemeasurable hmeas).symm

end BBPRELaw

/-! ### Log-Mean Walk `xi`, Error Scale `zeta`, Residual, and Conditions C5–C7 -/

/-- Conditional mean female offspring `E[φ | η = z]` under kernel `κ`. -/
def condMeanFst (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) : ℝ := ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂(κ z)

/-- Unfolding equality for `condMeanFst`. -/
theorem condMeanFst_def (κ : Kernel ℝ (ℕ × ℕ)) :
    condMeanFst κ = fun z ↦ ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂(κ z) := by rfl

/-- Applied unfolding equality for `condMeanFst`. -/
theorem condMeanFst_apply (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) :
    condMeanFst κ z = ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂(κ z) := by rfl

/-- `condMeanFst κ z` is always nonnegative. -/
theorem condMeanFst_nonneg (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) : 0 ≤ condMeanFst κ z :=
  integral_nonneg fun p ↦ Nat.cast_nonneg p.1

/-- Measurability of `condMeanFst κ`. -/
theorem measurable_condMeanFst (κ : Kernel ℝ (ℕ × ℕ)) : Measurable (condMeanFst κ) :=
  (StronglyMeasurable.integral_kernel (κ := κ)
    (Measurable.stronglyMeasurable (measurable_of_countable _))).measurable

/-- Conditional mean male offspring `E[μ | η = z]` under kernel `κ`. -/
def condMeanSnd (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) : ℝ := ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂(κ z)

/-- Unfolding equality for `condMeanSnd`. -/
theorem condMeanSnd_def (κ : Kernel ℝ (ℕ × ℕ)) :
    condMeanSnd κ = fun z ↦ ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂(κ z) := by rfl

/-- Applied unfolding equality for `condMeanSnd`. -/
theorem condMeanSnd_apply (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) :
    condMeanSnd κ z = ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂(κ z) := by rfl

/-- `condMeanSnd κ z` is always nonnegative. -/
theorem condMeanSnd_nonneg (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) : 0 ≤ condMeanSnd κ z :=
  integral_nonneg fun p ↦ Nat.cast_nonneg p.2

/-- Measurability of `condMeanSnd κ`. -/
theorem measurable_condMeanSnd (κ : Kernel ℝ (ℕ × ℕ)) : Measurable (condMeanSnd κ) :=
  (StronglyMeasurable.integral_kernel (κ := κ)
    (Measurable.stronglyMeasurable (measurable_of_countable _))).measurable

/-- Environment log-growth function `z ↦ log (g (E_z φ) (E_z μ) z)`. -/
def xiFn (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) : ℝ :=
  Real.log (g (condMeanFst κ z) (condMeanSnd κ z) z)

/-- Unfolding equality for `xiFn`. -/
theorem xiFn_def (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) :
    xiFn g κ = fun z ↦ Real.log (g (condMeanFst κ z) (condMeanSnd κ z) z) := by rfl

/-- Applied unfolding equality for `xiFn`. -/
theorem xiFn_apply (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) :
    xiFn g κ z = Real.log (g (condMeanFst κ z) (condMeanSnd κ z) z) := by rfl

/-- Measurability of `xiFn g κ` derived from `HasLipApproxMating` and `hL`. -/
theorem HasLipApproxMating.measurable_xiFn {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (κ : Kernel ℝ (ℕ × ℕ)) :
    Measurable (xiFn g κ) := by
  rw [xiFn_def]
  exact Real.measurable_log.comp <| hg.measurable_g_comp hL (measurable_condMeanFst κ)
    (measurable_condMeanSnd κ) measurable_id (condMeanFst_nonneg κ) (condMeanSnd_nonneg κ)

/-- Increment `ξ_n = xiFn g κ (η n ω)` of the associated random walk. -/
def xi {Ω : Type*} (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (η : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ := xiFn g κ (η n ω)

/-- Unfolding equality for `xi`. -/
theorem xi_def {Ω : Type*} (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (η : ℕ → Ω → ℝ) :
    xi g κ η = fun n ω ↦ xiFn g κ (η n ω) := by rfl

/-- Evaluation of `xi` at step `n` and sample `ω`. -/
@[simp]
theorem xi_apply {Ω : Type*} (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (η : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : xi g κ η n ω = xiFn g κ (η n ω) := by rfl

/-- First error-scale component `ω¹(z) = λ(z)^(α⁻¹) + ρ(z)^(α⁻¹)`. -/
def omega1 (lam rho : ℝ → ℝ) (α z : ℝ) : ℝ := (lam z) ^ α⁻¹ + (rho z) ^ α⁻¹

/-- Unfolding equality for `omega1`. -/
theorem omega1_def (lam rho : ℝ → ℝ) (α : ℝ) :
    omega1 lam rho α = fun z ↦ (lam z) ^ α⁻¹ + (rho z) ^ α⁻¹ := by rfl

/-- Applied unfolding equality for `omega1`. -/
theorem omega1_apply (lam rho : ℝ → ℝ) (α z : ℝ) :
    omega1 lam rho α z = (lam z) ^ α⁻¹ + (rho z) ^ α⁻¹ := by rfl

/-- Nonnegativity of `omega1` when `lam` and `rho` are nonnegative. -/
theorem omega1_nonneg {lam rho : ℝ → ℝ} (hlam : ∀ z, 0 ≤ lam z) (hrho : ∀ z, 0 ≤ rho z)
    (α z : ℝ) : 0 ≤ omega1 lam rho α z :=
  add_nonneg (Real.rpow_nonneg (hlam z) _) (Real.rpow_nonneg (hrho z) _)

/-- Measurability of `omega1 lam rho α` when `lam` and `rho` are measurable. -/
theorem measurable_omega1_of_measurable {lam rho : ℝ → ℝ} (hlam : Measurable lam)
    (hrho : Measurable rho) (α : ℝ) : Measurable (omega1 lam rho α) :=
  (hlam.pow_const α⁻¹).add (hrho.pow_const α⁻¹)

/-- Measurability of `omega1 lam rho α` under `HasLipApproxMating`. -/
theorem HasLipApproxMating.measurable_omega1 {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) :
    Measurable (omega1 lam rho α) :=
  measurable_omega1_of_measurable hg.measurable_lam hg.measurable_rho α

/-- Second error-scale component `ω²(z) = E_z φ + E_z μ`. -/
def omega2 (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) : ℝ := condMeanFst κ z + condMeanSnd κ z

/-- Unfolding equality for `omega2`. -/
theorem omega2_def (κ : Kernel ℝ (ℕ × ℕ)) :
    omega2 κ = fun z ↦ condMeanFst κ z + condMeanSnd κ z := by rfl

/-- Applied unfolding equality for `omega2`. -/
theorem omega2_apply (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) :
    omega2 κ z = condMeanFst κ z + condMeanSnd κ z := by rfl

/-- Nonnegativity of `omega2 κ z`. -/
theorem omega2_nonneg (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) : 0 ≤ omega2 κ z :=
  add_nonneg (condMeanFst_nonneg κ z) (condMeanSnd_nonneg κ z)

/-- Measurability of `omega2 κ`. -/
theorem measurable_omega2 (κ : Kernel ℝ (ℕ × ℕ)) : Measurable (omega2 κ) :=
  (measurable_condMeanFst κ).add (measurable_condMeanSnd κ)

/-- Third error-scale component `ω³(z) = E_z |φ - E_z φ|^(α⁻¹) + E_z |μ - E_z μ|^(α⁻¹)`. -/
def omega3 (κ : Kernel ℝ (ℕ × ℕ)) (α z : ℝ) : ℝ :=
  (∫ p : ℕ × ℕ, |(p.1 : ℝ) - condMeanFst κ z| ^ α⁻¹ ∂(κ z)) +
    (∫ p : ℕ × ℕ, |(p.2 : ℝ) - condMeanSnd κ z| ^ α⁻¹ ∂(κ z))

/-- Unfolding equality for `omega3`. -/
theorem omega3_def (κ : Kernel ℝ (ℕ × ℕ)) (α : ℝ) :
    omega3 κ α = fun z ↦
      (∫ p : ℕ × ℕ, |(p.1 : ℝ) - condMeanFst κ z| ^ α⁻¹ ∂(κ z)) +
        (∫ p : ℕ × ℕ, |(p.2 : ℝ) - condMeanSnd κ z| ^ α⁻¹ ∂(κ z)) := by rfl

/-- Applied unfolding equality for `omega3`. -/
theorem omega3_apply (κ : Kernel ℝ (ℕ × ℕ)) (α z : ℝ) :
    omega3 κ α z =
      (∫ p : ℕ × ℕ, |(p.1 : ℝ) - condMeanFst κ z| ^ α⁻¹ ∂(κ z)) +
        (∫ p : ℕ × ℕ, |(p.2 : ℝ) - condMeanSnd κ z| ^ α⁻¹ ∂(κ z)) := by rfl

/-- Nonnegativity of `omega3 κ α z`. -/
theorem omega3_nonneg (κ : Kernel ℝ (ℕ × ℕ)) (α z : ℝ) : 0 ≤ omega3 κ α z :=
  add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

private theorem measurable_condAbsFst_rpow (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ]
    (α : ℝ) :
    Measurable (fun z ↦ ∫ p : ℕ × ℕ, |(p.1 : ℝ) - condMeanFst κ z| ^ α⁻¹ ∂(κ z)) := by
  have hm : StronglyMeasurable
      (Function.uncurry fun z (p : ℕ × ℕ) ↦ |(p.1 : ℝ) - condMeanFst κ z| ^ α⁻¹) :=
    ((continuous_abs.measurable.comp
      (((measurable_of_countable (fun p : ℕ × ℕ ↦ (p.1 : ℝ))).comp measurable_snd).sub
        ((measurable_condMeanFst κ).comp measurable_fst))).pow_const α⁻¹).stronglyMeasurable
  exact hm.integral_kernel_prod_right.measurable

private theorem measurable_condAbsSnd_rpow (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ]
    (α : ℝ) :
    Measurable (fun z ↦ ∫ p : ℕ × ℕ, |(p.2 : ℝ) - condMeanSnd κ z| ^ α⁻¹ ∂(κ z)) := by
  have hm : StronglyMeasurable
      (Function.uncurry fun z (p : ℕ × ℕ) ↦ |(p.2 : ℝ) - condMeanSnd κ z| ^ α⁻¹) :=
    ((continuous_abs.measurable.comp
      (((measurable_of_countable (fun p : ℕ × ℕ ↦ (p.2 : ℝ))).comp measurable_snd).sub
        ((measurable_condMeanSnd κ).comp measurable_fst))).pow_const α⁻¹).stronglyMeasurable
  exact hm.integral_kernel_prod_right.measurable

/-- Measurability of `omega3 κ α` for any Markov kernel `κ`. -/
theorem measurable_omega3 (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] (α : ℝ) :
    Measurable (omega3 κ α) :=
  (measurable_condAbsFst_rpow κ α).add (measurable_condAbsSnd_rpow κ α)

/-- Environment error scale `ζ(z) = max 0 (log (ω¹(z) + ω²(z) + ω³(z)))`. -/
def zetaFn (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (α z : ℝ) : ℝ :=
  max 0 (Real.log (omega1 lam rho α z + omega2 κ z + omega3 κ α z))

/-- Unfolding equality for `zetaFn`. -/
theorem zetaFn_def (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (α : ℝ) :
    zetaFn lam rho κ α =
      fun z ↦ max 0 (Real.log (omega1 lam rho α z + omega2 κ z + omega3 κ α z)) := by rfl

/-- Applied unfolding equality for `zetaFn`. -/
theorem zetaFn_apply (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (α z : ℝ) :
    zetaFn lam rho κ α z =
      max 0 (Real.log (omega1 lam rho α z + omega2 κ z + omega3 κ α z)) := by rfl

/-- Nonnegativity of `zetaFn`. -/
theorem zetaFn_nonneg (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (α z : ℝ) :
    0 ≤ zetaFn lam rho κ α z := le_max_left _ _

/-- Measurability of `zetaFn` from measurability of `lam` and `rho`. -/
theorem measurable_zetaFn_of_measurable {lam rho : ℝ → ℝ} (hlam : Measurable lam)
    (hrho : Measurable rho) (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] (α : ℝ) :
    Measurable (zetaFn lam rho κ α) := by
  rw [zetaFn_def]
  exact measurable_const.max <| Real.measurable_log.comp <|
    ((measurable_omega1_of_measurable hlam hrho α).add (measurable_omega2 κ)).add
      (measurable_omega3 κ α)

/-- Measurability of `zetaFn` under `HasLipApproxMating`. -/
theorem HasLipApproxMating.measurable_zetaFn {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ] : Measurable (zetaFn lam rho κ α) :=
  measurable_zetaFn_of_measurable hg.measurable_lam hg.measurable_rho κ α

/-- Error-scale sequence `ζ_n = zetaFn lam rho κ α (η n ω)`. -/
def zeta {Ω : Type*} (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (α : ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := zetaFn lam rho κ α (η n ω)

/-- Unfolding equality for `zeta`. -/
theorem zeta_def {Ω : Type*} (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (α : ℝ) (η : ℕ → Ω → ℝ) :
    zeta lam rho κ α η = fun n ω ↦ zetaFn lam rho κ α (η n ω) := by rfl

/-- Evaluation of `zeta` at step `n` and sample `ω`. -/
@[simp]
theorem zeta_apply {Ω : Type*} (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (α : ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    zeta lam rho κ α η n ω = zetaFn lam rho κ α (η n ω) := by rfl

/-- Nonnegativity of `zeta`. -/
theorem zeta_nonneg {Ω : Type*} (lam rho : ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (α : ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ zeta lam rho κ α η n ω :=
  zetaFn_nonneg lam rho κ α (η n ω)

/-- Partial sum random walk `S_n = ∑_{i=0}^{n-1} x_i`, with `rwWalk x 0 ω = 0`. -/
def rwWalk {Ω : Type*} (x : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range n, x i ω

/-- Unfolding equality for `rwWalk`. -/
theorem rwWalk_def {Ω : Type*} (x : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rwWalk x n ω = ∑ i ∈ range n, x i ω := by rfl

/-- Initial value `rwWalk x 0 ω = 0`. -/
@[simp]
theorem rwWalk_zero {Ω : Type*} (x : ℕ → Ω → ℝ) (ω : Ω) : rwWalk x 0 ω = 0 := by
  simp [rwWalk_def]

/-- Recurrence `S_{n + 1} = S_n + x_n` for `rwWalk`. -/
theorem rwWalk_succ {Ω : Type*} (x : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rwWalk x (n + 1) ω = rwWalk x n ω + x n ω := by
  simp [rwWalk_def, sum_range_succ]

/-- Measurability of `rwWalk x n`. -/
theorem rwWalk_measurable {Ω : Type*} [MeasurableSpace Ω] {x : ℕ → Ω → ℝ}
    (hx : ∀ i : ℕ, Measurable (x i)) (n : ℕ) : Measurable (rwWalk x n) := by
  rw [show rwWalk x n = fun ω ↦ ∑ i ∈ range n, x i ω from funext (rwWalk_def x n)]
  exact Finset.measurable_sum _ fun i _ ↦ hx i

/-- Step residual `R_{n+1} = N_{n+1} - N_n exp(ξ_n)` in 0-based indexing. -/
def bbpreResidual {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (N n : ℕ) (ω : Ω) : ℝ :=
  (bbpre L F M η N (n + 1) ω : ℝ) -
    (bbpre L F M η N n ω : ℝ) * Real.exp (xi g κ η n ω)

/-- Unfolding equality for `bbpreResidual`. -/
theorem bbpreResidual_def {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (N n : ℕ) :
    bbpreResidual L F M η g κ N n = fun ω ↦
      (bbpre L F M η N (n + 1) ω : ℝ) -
        (bbpre L F M η N n ω : ℝ) * Real.exp (xi g κ η n ω) := by rfl

/-- Applied unfolding equality for `bbpreResidual`. -/
theorem bbpreResidual_apply {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (N n : ℕ) (ω : Ω) :
    bbpreResidual L F M η g κ N n ω =
      (bbpre L F M η N (n + 1) ω : ℝ) -
        (bbpre L F M η N n ω : ℝ) * Real.exp (xi g κ η n ω) := by rfl

/-- Condition C5: there exists `β > 1` such that `E_η[φ^β]` and `E_η[μ^β]` are finite a.s. -/
structure HasFiniteOffspringMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (β : ℝ) : Prop where
  /-- Moment order `β > 1`. -/
  one_lt_beta : 1 < β
  /-- Almost sure finiteness of conditional `β`-th moments under `κ`. -/
  ae_integrable_rpow :
    ∀ᵐ z ∂(P.map (η 0)),
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ z) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ z)

/-- Characterization of `HasFiniteOffspringMoments`. -/
theorem hasFiniteOffspringMoments_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (β : ℝ) :
    HasFiniteOffspringMoments P η κ β ↔
      1 < β ∧
        ∀ᵐ z ∂(P.map (η 0)),
          Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ z) ∧
            Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ z) :=
  ⟨fun h ↦ ⟨h.one_lt_beta, h.ae_integrable_rpow⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Condition C6 together with positivity of `g(E_z φ, E_z μ, z)` and `(1+δ) = α⁻¹` conditional
offspring moments (guarding `Real.log 0 = 0` and `∫` defaults when `α⁻¹ ≥ β`). -/
structure HasFiniteEnvMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℝ) (lam rho : ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (κ : Kernel ℝ (ℕ × ℕ)) (α β : ℝ) : Prop where
  /-- Almost sure positivity of `g(E_z φ, E_z μ, z)` so `xiFn` is a genuine logarithm. -/
  ae_g_pos : ∀ᵐ z ∂(P.map (η 0)), 0 < g (condMeanFst κ z) (condMeanSnd κ z) z
  /-- Almost sure finiteness of `α⁻¹`-th conditional offspring moments under `κ`. -/
  ae_integrable_inv_alpha :
    ∀ᵐ z ∂(P.map (η 0)),
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ z) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ z)
  /-- Finite `(1 + β)`-th absolute moment of `ξ_0` in C6. -/
  integrable_xi_rpow : Integrable (fun ω ↦ |xiFn g κ (η 0 ω)| ^ (1 + β)) P
  /-- Finite `(1 + β)`-th absolute moment of `ζ_0` in C6. -/
  integrable_zeta_rpow : Integrable (fun ω ↦ |zetaFn lam rho κ α (η 0 ω)| ^ (1 + β)) P

/-- Characterization of `HasFiniteEnvMoments`. -/
theorem hasFiniteEnvMoments_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℝ) (lam rho : ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (κ : Kernel ℝ (ℕ × ℕ)) (α β : ℝ) :
    HasFiniteEnvMoments P η lam rho g κ α β ↔
      (∀ᵐ z ∂(P.map (η 0)), 0 < g (condMeanFst κ z) (condMeanSnd κ z) z) ∧
        (∀ᵐ z ∂(P.map (η 0)),
          Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ z) ∧
            Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ z)) ∧
        Integrable (fun ω ↦ |xiFn g κ (η 0 ω)| ^ (1 + β)) P ∧
        Integrable (fun ω ↦ |zetaFn lam rho κ α (η 0 ω)| ^ (1 + β)) P :=
  ⟨fun h ↦ ⟨h.ae_g_pos, h.ae_integrable_inv_alpha, h.integrable_xi_rpow,
      h.integrable_zeta_rpow⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Condition C7 together with non-degeneracy `0 < Var(ξ_0)` (`0 < σ²`). -/
structure IsCriticalNonDegenerate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) : Prop where
  /-- Criticality C7: `E[ξ_0] = 0`. -/
  integral_xi_eq_zero : ∫ ω, xiFn g κ (η 0 ω) ∂P = 0
  /-- Non-degeneracy: `0 < Var(ξ_0)`. -/
  variance_xi_pos : 0 < variance (fun ω ↦ xiFn g κ (η 0 ω)) P

/-- Characterization of `IsCriticalNonDegenerate`. -/
theorem isCriticalNonDegenerate_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) :
    IsCriticalNonDegenerate P η g κ ↔
      ∫ ω, xiFn g κ (η 0 ω) ∂P = 0 ∧ 0 < variance (fun ω ↦ xiFn g κ (η 0 ω)) P :=
  ⟨fun h ↦ ⟨h.integral_xi_eq_zero, h.variance_xi_pos⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-! ### Independence and Identical Distribution of `xi` and `zeta` -/

section WalkDist

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ} {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]

/-- Any measurable transform of `η` forms an independent sequence under `IsBBPRE`. -/
theorem IsBBPRE.iIndepFun_comp {β : Type*} [MeasurableSpace β] (h : IsBBPRE P η F M κ)
    {f : ℝ → β} (hf : Measurable f) : iIndepFun (fun n ω ↦ f (η n ω)) P :=
  h.indep_eta.comp (fun _ ↦ f) (fun _ ↦ hf)

/-- Any measurable transform of `η n` is identically distributed with that of `η 0`. -/
theorem IsBBPRE.identDistrib_comp {β : Type*} [MeasurableSpace β] (h : IsBBPRE P η F M κ)
    {f : ℝ → β} (hf : Measurable f) (n : ℕ) :
    IdentDistrib (fun ω ↦ f (η n ω)) (fun ω ↦ f (η 0 ω)) P P :=
  (h.ident_eta n).comp hf

/-- Mutual independence of the walk increments `xi g κ η`. -/
theorem IsBBPRE.iIndepFun_xi (h : IsBBPRE P η F M κ) {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) :
    iIndepFun (xi g κ η) P :=
  h.iIndepFun_comp (hg.measurable_xiFn hL κ)

/-- Identical distribution of `xi g κ η n` with `xi g κ η 0`. -/
theorem IsBBPRE.identDistrib_xi (h : IsBBPRE P η F M κ) {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) (n : ℕ) :
    IdentDistrib (xi g κ η n) (xi g κ η 0) P P :=
  h.identDistrib_comp (hg.measurable_xiFn hL κ) n

/-- Mutual independence of the error scales `zeta lam rho κ α η`. -/
theorem IsBBPRE.iIndepFun_zeta (h : IsBBPRE P η F M κ) {L : ℕ → ℕ → ℝ → ℕ}
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) :
    iIndepFun (zeta lam rho κ α η) P :=
  h.iIndepFun_comp (hg.measurable_zetaFn κ)

/-- Identical distribution of `zeta lam rho κ α η n` with `zeta lam rho κ α η 0`. -/
theorem IsBBPRE.identDistrib_zeta (h : IsBBPRE P η F M κ) {L : ℕ → ℕ → ℝ → ℕ}
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (n : ℕ) : IdentDistrib (zeta lam rho κ α η n) (zeta lam rho κ α η 0) P P :=
  h.identDistrib_comp (hg.measurable_zetaFn κ) n

/-- Mutual independence of `n ↦ (ω ↦ zeta ... n ω - xi ... n ω)`. -/
theorem IsBBPRE.iIndepFun_zeta_sub_xi (h : IsBBPRE P η F M κ) {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) :
    iIndepFun (fun n ω ↦ zeta lam rho κ α η n ω - xi g κ η n ω) P :=
  h.iIndepFun_comp ((hg.measurable_zetaFn κ).sub (hg.measurable_xiFn hL κ))

/-- Identical distribution of `zeta ... n - xi ... n` with `zeta ... 0 - xi ... 0`. -/
theorem IsBBPRE.identDistrib_zeta_sub_xi (h : IsBBPRE P η F M κ) {L : ℕ → ℕ → ℝ → ℕ}
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α) (n : ℕ) :
    IdentDistrib (fun ω ↦ zeta lam rho κ α η n ω - xi g κ η n ω)
      (fun ω ↦ zeta lam rho κ α η 0 ω - xi g κ η 0 ω) P P :=
  h.identDistrib_comp ((hg.measurable_zetaFn κ).sub (hg.measurable_xiFn hL κ)) n

end WalkDist

/-! ### Exponent Reduction (Remark 1) and Moment Sufficiency (Remark 2) -/

private theorem two_rpow_sum_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  let v : Fin 2 → ℝ := ![a, b]
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ v i := fun i _ ↦ by
    fin_cases i <;> assumption
  simpa [v, Fin.sum_univ_two] using
    Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hp hv

private theorem rpow_le_one_add_rpow {x q p : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hqp : q ≤ p) :
    x ^ q ≤ 1 + x ^ p := by
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hq).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx p))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hqp).trans (le_add_of_nonneg_left zero_le_one)

private theorem integrable_abs_sub_rpow {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {f : ℕ × ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) {z c r : ℝ} (hr : 1 ≤ r)
    (h_int : Integrable (fun p ↦ f p ^ r) (κ z)) :
    Integrable (fun p ↦ |f p - c| ^ r) (κ z) := by
  refine ((h_int.add (integrable_const (|c| ^ r))).const_mul ((2 : ℝ) ^ (r - 1))).mono'
    ((measurable_of_countable _).stronglyMeasurable.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    |f p - c| ^ r ≤ (|f p| + |c|) ^ r := by gcongr; exact abs_sub _ _
    _ = (f p + |c|) ^ r := by rw [abs_of_nonneg (hf p)]
    _ ≤ (2 : ℝ) ^ (r - 1) * (f p ^ r + |c| ^ r) := two_rpow_sum_le (hf p) (abs_nonneg c) hr

private theorem integrable_add_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_m : AEMeasurable f P) (hg_m : AEMeasurable g P)
    (hf : Integrable (fun ω ↦ f ω ^ r) P) (hg : Integrable (fun ω ↦ g ω ^ r) P) :
    Integrable (fun ω ↦ (f ω + g ω) ^ r) P := by
  refine ((hf.add hg).const_mul ((2 : ℝ) ^ (r - 1))).mono'
    ((hf_m.add hg_m).pow_const r).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (hf_nn ω) (hg_nn ω)) _)]
  exact two_rpow_sum_le (hf_nn ω) (hg_nn ω) hr

/-- Transfer of `HasFiniteEnvMoments` from `α` to any larger `α' ∈ [α, 1)` satisfying
`α'⁻¹ < β`, using `HasFiniteOffspringMoments` for `β`. -/
theorem HasFiniteEnvMoments.of_lt_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} (hη0 : AEMeasurable (η 0) P)
    {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {α α' β : ℝ} (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hg : HasLipApproxMating L g lam rho α) (hC5 : HasFiniteOffspringMoments P η κ β)
    (hα : α ≤ α') (hα'_lt_one : α' < 1) (hα'_lt_beta : α'⁻¹ < β) :
    HasFiniteEnvMoments P η lam rho g κ α' β := by
  have hα'_pos : 0 < α' := hg.alpha_pos.trans_le hα
  have hq_gt_one : 1 < α'⁻¹ := (one_lt_inv₀ hα'_pos).mpr hα'_lt_one
  have hq_le_p : α'⁻¹ ≤ α⁻¹ := inv_anti₀ hg.alpha_pos hα
  have hp_gt_one : 1 < α⁻¹ := hq_gt_one.trans_le hq_le_p
  have hae_inv_alpha' : ∀ᵐ z ∂(P.map (η 0)),
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α'⁻¹) (κ z) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α'⁻¹) (κ z) := by
    have hsub : ∀ (f : ℕ × ℕ → ℝ), (∀ p, 0 ≤ f p) → ∀ z : ℝ,
        Integrable (fun p ↦ f p ^ β) (κ z) → Integrable (fun p ↦ f p ^ α'⁻¹) (κ z) :=
      fun f hf z hz ↦ ((integrable_const (1 : ℝ)).add hz).mono'
        ((measurable_of_countable _).stronglyMeasurable.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf p) _)]
          exact rpow_le_one_add_rpow (hf p) (by positivity) hα'_lt_beta.le)
    filter_upwards [hC5.ae_integrable_rpow] with z ⟨hz1, hz2⟩
    exact ⟨hsub (fun p ↦ (p.1 : ℝ)) (fun p ↦ Nat.cast_nonneg p.1) z hz1,
      hsub (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2) z hz2⟩
  have hae_zeta_z : ∀ᵐ z ∂(P.map (η 0)),
      zetaFn lam rho κ α' z ≤ Real.log 5 + zetaFn lam rho κ α z := by
    filter_upwards [hEnv.ae_integrable_inv_alpha, hae_inv_alpha'] with z ⟨hz1, hz2⟩ ⟨hz1', hz2'⟩
    have ho1 : omega1 lam rho α' z ≤ 2 + omega1 lam rho α z := by
      rw [omega1_apply, omega1_apply]
      linarith [rpow_le_one_add_rpow (hg.lam_pos z).le (by positivity) hq_le_p,
        rpow_le_one_add_rpow (hg.rho_pos z).le (by positivity) hq_le_p]
    have hcomp : ∀ (f : ℕ × ℕ → ℝ), (∀ p, 0 ≤ f p) → ∀ (c : ℝ),
        Integrable (fun p ↦ f p ^ α⁻¹) (κ z) → Integrable (fun p ↦ f p ^ α'⁻¹) (κ z) →
        ∫ p, |f p - c| ^ α'⁻¹ ∂(κ z) ≤ 1 + ∫ p, |f p - c| ^ α⁻¹ ∂(κ z) :=
      fun f hf c h_p h_q ↦ by
      have hp' := integrable_abs_sub_rpow hf hp_gt_one.le h_p (c := c)
      have hq' := integrable_abs_sub_rpow hf hq_gt_one.le h_q (c := c)
      calc
        ∫ p, |f p - c| ^ α'⁻¹ ∂(κ z)
          ≤ ∫ p, (1 + |f p - c| ^ α⁻¹) ∂(κ z) :=
            integral_mono hq' ((integrable_const (1 : ℝ)).add hp') fun p ↦
              rpow_le_one_add_rpow (abs_nonneg _) (by positivity) hq_le_p
        _ = 1 + ∫ p, |f p - c| ^ α⁻¹ ∂(κ z) := by
            rw [integral_add (integrable_const (1 : ℝ)) hp', integral_const, probReal_univ,
              smul_eq_mul, mul_one]
    have ho3 : omega3 κ α' z ≤ 2 + omega3 κ α z := by
      rw [omega3_apply, omega3_apply]
      linarith [hcomp (fun p ↦ (p.1 : ℝ)) (fun p ↦ Nat.cast_nonneg p.1)
          (condMeanFst κ z) hz1 hz1',
        hcomp (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2)
          (condMeanSnd κ z) hz2 hz2']
    set S' := omega1 lam rho α' z + omega2 κ z + omega3 κ α' z
    set S := omega1 lam rho α z + omega2 κ z + omega3 κ α z
    have hS'_pos : 0 < S' := by
      have h1 : 0 < omega1 lam rho α' z :=
        add_pos (Real.rpow_pos_of_pos (hg.lam_pos z) _)
          (Real.rpow_pos_of_pos (hg.rho_pos z) _)
      linarith [omega2_nonneg κ z, omega3_nonneg κ α' z]
    have hS_nn : 0 ≤ S := by
      linarith [omega1_nonneg (fun w ↦ (hg.lam_pos w).le) (fun w ↦ (hg.rho_pos w).le) α z,
        omega2_nonneg κ z, omega3_nonneg κ α z]
    have hlog : Real.log S' ≤ Real.log 5 + zetaFn lam rho κ α z := by
      have hmax_pos : 0 < max 1 S := lt_of_lt_of_le zero_lt_one (le_max_left 1 S)
      calc
        Real.log S' ≤ Real.log (5 * max 1 S) :=
          Real.log_le_log hS'_pos (by linarith [le_max_left (1 : ℝ) S, le_max_right (1 : ℝ) S])
        _ = Real.log 5 + Real.log (max 1 S) := Real.log_mul (by norm_num) hmax_pos.ne'
        _ = Real.log 5 + zetaFn lam rho κ α z := by
            rw [zetaFn_apply, ← Real.posLog_apply, Real.posLog_eq_log_max_one hS_nn]
    rw [zetaFn_apply]
    exact max_le (add_nonneg (Real.log_nonneg (by norm_num)) (zetaFn_nonneg lam rho κ α z)) hlog
  have h1_le_beta : 1 ≤ 1 + β := by linarith [hC5.one_lt_beta]
  have hm_zeta : Measurable (fun z ↦ |zetaFn lam rho κ α' z| ^ (1 + β)) :=
    (continuous_abs.measurable.comp
      (measurable_zetaFn_of_measurable hg.measurable_lam hg.measurable_rho κ α')).pow_const _
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ β *
      (Real.log 5 ^ (1 + β) + |zetaFn lam rho κ α (η 0 ω)| ^ (1 + β))) P :=
    ((integrable_const (Real.log 5 ^ (1 + β))).add hEnv.integrable_zeta_rpow).const_mul _
  refine ⟨hEnv.ae_g_pos, hae_inv_alpha', hEnv.integrable_xi_rpow,
    hdom.mono' (hm_zeta.comp_aemeasurable hη0).aestronglyMeasurable ?_⟩
  filter_upwards [ae_of_ae_map hη0 hae_zeta_z] with ω hω
  have hnn' := zetaFn_nonneg lam rho κ α' (η 0 ω)
  have hnn := zetaFn_nonneg lam rho κ α (η 0 ω)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hnn']
  calc
    zetaFn lam rho κ α' (η 0 ω) ^ (1 + β)
      ≤ (Real.log 5 + zetaFn lam rho κ α (η 0 ω)) ^ (1 + β) := by gcongr
    _ ≤ (2 : ℝ) ^ ((1 + β) - 1) *
          (Real.log 5 ^ (1 + β) + zetaFn lam rho κ α (η 0 ω) ^ (1 + β)) :=
        two_rpow_sum_le (Real.log_nonneg (by norm_num)) hnn h1_le_beta
    _ = (2 : ℝ) ^ β * (Real.log 5 ^ (1 + β) + |zetaFn lam rho κ α (η 0 ω)| ^ (1 + β)) := by
        rw [add_sub_cancel_left, abs_of_nonneg hnn]

/-- Remark 1: Without loss of generality one may replace `α` by `α' ∈ [max α (1/2), 1)` so that
`1 < α'⁻¹ ≤ 2` and `α'⁻¹ < β`, preserving `HasLipApproxMating` and `HasFiniteEnvMoments`. -/
theorem exists_wlog_alpha_exponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} (hη0 : AEMeasurable (η 0) P)
    {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β)
    (hEnv : HasFiniteEnvMoments P η lam rho g κ α β) :
    ∃ α' : ℝ,
      max α (1 / 2) ≤ α' ∧ α' < 1 ∧ α'⁻¹ < β ∧ 1 < α'⁻¹ ∧ α'⁻¹ ≤ 2 ∧
        HasLipApproxMating L g lam rho α' ∧
        HasFiniteEnvMoments P η lam rho g κ α' β := by
  have hβ_inv_pos : 0 < β⁻¹ := inv_pos.mpr (zero_lt_one.trans hC5.one_lt_beta)
  have hβ_inv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC5.one_lt_beta
  let α' : ℝ := max (max α (1 / 2)) ((β⁻¹ + 1) / 2)
  have hmax_le : max α (1 / 2) ≤ α' := le_max_left _ _
  have hα_le : α ≤ α' := (le_max_left α (1 / 2)).trans hmax_le
  have hmid_gt : β⁻¹ < (β⁻¹ + 1) / 2 := by linarith
  have hα'_lt_one : α' < 1 := max_lt (max_lt hg.alpha_lt_one (by norm_num)) (by linarith)
  have hα'_pos : 0 < α' := by positivity
  have hα'_inv_lt_beta : α'⁻¹ < β := by
    have h1 : α'⁻¹ ≤ ((β⁻¹ + 1) / 2)⁻¹ :=
      inv_anti₀ (hβ_inv_pos.trans hmid_gt) (le_max_right _ _)
    have h2 : ((β⁻¹ + 1) / 2)⁻¹ < (β⁻¹)⁻¹ := inv_strictAnti₀ hβ_inv_pos hmid_gt
    rw [inv_inv] at h2
    exact h1.trans_lt h2
  have h_inv_le_two : α'⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num) ((le_max_right α (1 / 2)).trans hmax_le)).trans_eq (by norm_num)
  exact ⟨α', hmax_le, hα'_lt_one, hα'_inv_lt_beta, (one_lt_inv₀ hα'_pos).mpr hα'_lt_one,
    h_inv_le_two, hg.mono_exponent hα_le hα'_lt_one,
    hEnv.of_lt_beta hη0 hg hC5 hα_le hα'_lt_one hα'_inv_lt_beta⟩

/-- Remark 2: `E |ζ_0|^(1 + β) < ∞` holds whenever the six component `ln^+` terms have finite
`(1 + β)`-th moments. -/
theorem integrable_zeta_of_component_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} (hη0 : AEMeasurable (η 0) P)
    {lam rho : ℝ → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z : ℝ, 0 ≤ lam z)
    (hrho_meas : Measurable rho) (hrho_nonneg : ∀ z : ℝ, 0 ≤ rho z)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (h1 : Integrable (fun ω ↦ (max 0 (Real.log (lam (η 0 ω)))) ^ (1 + β)) P)
    (h2 : Integrable (fun ω ↦ (max 0 (Real.log (rho (η 0 ω)))) ^ (1 + β)) P)
    (h3 : Integrable (fun ω ↦ (max 0 (Real.log (condMeanFst κ (η 0 ω)))) ^ (1 + β)) P)
    (h4 : Integrable (fun ω ↦ (max 0 (Real.log (condMeanSnd κ (η 0 ω)))) ^ (1 + β)) P)
    (h5 : Integrable (fun ω ↦
      (max 0 (Real.log (∫ p : ℕ × ℕ, |(p.1 : ℝ) - condMeanFst κ (η 0 ω)| ^ α⁻¹ ∂(κ (η 0 ω)))))
        ^ (1 + β)) P)
    (h6 : Integrable (fun ω ↦
      (max 0 (Real.log (∫ p : ℕ × ℕ, |(p.2 : ℝ) - condMeanSnd κ (η 0 ω)| ^ α⁻¹ ∂(κ (η 0 ω)))))
        ^ (1 + β)) P) :
    Integrable (fun ω ↦ |zetaFn lam rho κ α (η 0 ω)| ^ (1 + β)) P := by
  let g1 : Ω → ℝ := fun ω ↦ α⁻¹ * max 0 (Real.log (lam (η 0 ω)))
  let g2 : Ω → ℝ := fun ω ↦ α⁻¹ * max 0 (Real.log (rho (η 0 ω)))
  let g3 : Ω → ℝ := fun ω ↦ max 0 (Real.log (condMeanFst κ (η 0 ω)))
  let g4 : Ω → ℝ := fun ω ↦ max 0 (Real.log (condMeanSnd κ (η 0 ω)))
  let g5 : Ω → ℝ := fun ω ↦
    max 0 (Real.log (∫ p : ℕ × ℕ, |(p.1 : ℝ) - condMeanFst κ (η 0 ω)| ^ α⁻¹ ∂(κ (η 0 ω))))
  let g6 : Ω → ℝ := fun ω ↦
    max 0 (Real.log (∫ p : ℕ × ℕ, |(p.2 : ℝ) - condMeanSnd κ (η 0 ω)| ^ α⁻¹ ∂(κ (η 0 ω))))
  let c0 : ℝ := 5 * Real.log 2
  let bound : Ω → ℝ := fun ω ↦ c0 + g1 ω + g2 ω + g3 ω + g4 ω + g5 ω + g6 ω
  have hc0_nn : 0 ≤ c0 := mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)
  have hg1_nn : ∀ ω, 0 ≤ g1 ω := fun _ ↦ mul_nonneg (inv_nonneg.mpr hα.le) (le_max_left _ _)
  have hg2_nn : ∀ ω, 0 ≤ g2 ω := fun _ ↦ mul_nonneg (inv_nonneg.mpr hα.le) (le_max_left _ _)
  have hg3_nn : ∀ ω, 0 ≤ g3 ω := fun _ ↦ le_max_left _ _
  have hg4_nn : ∀ ω, 0 ≤ g4 ω := fun _ ↦ le_max_left _ _
  have hg5_nn : ∀ ω, 0 ≤ g5 ω := fun _ ↦ le_max_left _ _
  have hg6_nn : ∀ ω, 0 ≤ g6 ω := fun _ ↦ le_max_left _ _
  have hm_zeta : Measurable (fun z ↦ |zetaFn lam rho κ α z| ^ (1 + β)) :=
    (continuous_abs.measurable.comp
      (measurable_zetaFn_of_measurable hlam_meas hrho_meas κ α)).pow_const _
  have hβ1 : 1 ≤ 1 + β := le_add_of_nonneg_right hβ
  have hi1 : Integrable (fun ω ↦ g1 ω ^ (1 + β)) P := by
    have heq : (fun ω ↦ g1 ω ^ (1 + β)) =
        fun ω ↦ α⁻¹ ^ (1 + β) * (max 0 (Real.log (lam (η 0 ω)))) ^ (1 + β) :=
      funext fun ω ↦ Real.mul_rpow (inv_nonneg.mpr hα.le) (le_max_left _ _)
    rw [heq]; exact h1.const_mul _
  have hi2 : Integrable (fun ω ↦ g2 ω ^ (1 + β)) P := by
    have heq : (fun ω ↦ g2 ω ^ (1 + β)) =
        fun ω ↦ α⁻¹ ^ (1 + β) * (max 0 (Real.log (rho (η 0 ω)))) ^ (1 + β) :=
      funext fun ω ↦ Real.mul_rpow (inv_nonneg.mpr hα.le) (le_max_left _ _)
    rw [heq]; exact h2.const_mul _
  have m1 : AEMeasurable g1 P :=
    (measurable_const.mul (measurable_const.max (Real.measurable_log.comp hlam_meas))
      ).comp_aemeasurable hη0
  have m2 : AEMeasurable g2 P :=
    (measurable_const.mul (measurable_const.max (Real.measurable_log.comp hrho_meas))
      ).comp_aemeasurable hη0
  have m3 : AEMeasurable g3 P :=
    (measurable_const.max (Real.measurable_log.comp (measurable_condMeanFst κ))
      ).comp_aemeasurable hη0
  have m4 : AEMeasurable g4 P :=
    (measurable_const.max (Real.measurable_log.comp (measurable_condMeanSnd κ))
      ).comp_aemeasurable hη0
  have m5 : AEMeasurable g5 P :=
    (measurable_const.max (Real.measurable_log.comp (measurable_condAbsFst_rpow κ α))
      ).comp_aemeasurable hη0
  have m6 : AEMeasurable g6 P :=
    (measurable_const.max (Real.measurable_log.comp (measurable_condAbsSnd_rpow κ α))
      ).comp_aemeasurable hη0
  have s1 := integrable_add_rpow hβ1 (fun _ ↦ hc0_nn) hg1_nn measurable_const.aemeasurable m1
    (integrable_const _) hi1
  have s2 := integrable_add_rpow hβ1 (fun ω ↦ add_nonneg hc0_nn (hg1_nn ω)) hg2_nn
    (measurable_const.aemeasurable.add m1) m2 s1 hi2
  have s3 := integrable_add_rpow hβ1
    (fun ω ↦ add_nonneg (add_nonneg hc0_nn (hg1_nn ω)) (hg2_nn ω)) hg3_nn
    ((measurable_const.aemeasurable.add m1).add m2) m3 s2 h3
  have s4 := integrable_add_rpow hβ1
    (fun ω ↦ add_nonneg (add_nonneg (add_nonneg hc0_nn (hg1_nn ω)) (hg2_nn ω)) (hg3_nn ω))
    hg4_nn (((measurable_const.aemeasurable.add m1).add m2).add m3) m4 s3 h4
  have s5 := integrable_add_rpow hβ1
    (fun ω ↦ add_nonneg (add_nonneg (add_nonneg (add_nonneg hc0_nn (hg1_nn ω)) (hg2_nn ω))
      (hg3_nn ω)) (hg4_nn ω))
    hg5_nn ((((measurable_const.aemeasurable.add m1).add m2).add m3).add m4) m5 s4 h5
  have hdom := integrable_add_rpow hβ1
    (fun ω ↦ add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hc0_nn (hg1_nn ω))
      (hg2_nn ω)) (hg3_nn ω)) (hg4_nn ω)) (hg5_nn ω))
    hg6_nn (((((measurable_const.aemeasurable.add m1).add m2).add m3).add m4).add m5) m6 s5 h6
  refine hdom.mono' (hm_zeta.comp_aemeasurable hη0).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have h123 := Real.posLog_add (x := omega1 lam rho α (η 0 ω) + omega2 κ (η 0 ω))
    (y := omega3 κ α (η 0 ω))
  have h12 := Real.posLog_add (x := omega1 lam rho α (η 0 ω)) (y := omega2 κ (η 0 ω))
  have ho1 : Real.posLog (omega1 lam rho α (η 0 ω)) ≤ Real.log 2 + g1 ω + g2 ω := by
    rw [omega1_apply]
    refine (Real.posLog_add (x := (lam (η 0 ω)) ^ α⁻¹) (y := (rho (η 0 ω)) ^ α⁻¹)).trans_eq ?_
    rw [Real.posLog_rpow (by linarith [hlam_nonneg (η 0 ω)]) (inv_nonneg.mpr hα.le),
      Real.posLog_rpow (by linarith [hrho_nonneg (η 0 ω)]) (inv_nonneg.mpr hα.le),
      Real.posLog_apply, Real.posLog_apply]
  have ho2 : Real.posLog (omega2 κ (η 0 ω)) ≤ Real.log 2 + g3 ω + g4 ω := by
    rw [omega2_apply]
    refine (Real.posLog_add (x := condMeanFst κ (η 0 ω))
      (y := condMeanSnd κ (η 0 ω))).trans_eq ?_
    rw [Real.posLog_apply, Real.posLog_apply]
  have ho3 : Real.posLog (omega3 κ α (η 0 ω)) ≤ Real.log 2 + g5 ω + g6 ω := by
    rw [omega3_apply]
    refine (Real.posLog_add
      (x := ∫ p : ℕ × ℕ, |(p.1 : ℝ) - condMeanFst κ (η 0 ω)| ^ α⁻¹ ∂(κ (η 0 ω)))
      (y := ∫ p : ℕ × ℕ, |(p.2 : ℝ) - condMeanSnd κ (η 0 ω)| ^ α⁻¹ ∂(κ (η 0 ω)))).trans_eq ?_
    rw [Real.posLog_apply, Real.posLog_apply]
  have hzeta_le : zetaFn lam rho κ α (η 0 ω) ≤ bound ω := by
    rw [zetaFn_apply, ← Real.posLog_apply]
    change (omega1 lam rho α (η 0 ω) + omega2 κ (η 0 ω) + omega3 κ α (η 0 ω)).posLog ≤
      c0 + g1 ω + g2 ω + g3 ω + g4 ω + g5 ω + g6 ω
    linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (zetaFn_nonneg lam rho κ α (η 0 ω))]
  exact Real.rpow_le_rpow (zetaFn_nonneg lam rho κ α (η 0 ω)) hzeta_le (by linarith)

end Papers.arxiv_2411_07737

end
