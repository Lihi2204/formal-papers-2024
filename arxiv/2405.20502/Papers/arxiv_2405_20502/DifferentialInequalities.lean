module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear and Bernoulli-Type Differential Inequalities

This module formalizes Section II-C (Differential inequalities, Lemmas 4–6) and the Appendix proof
of Lemma 6 of Mohamed Serry, Haocheng Chang, and Jun Liu, *"Reach-Avoid Control Synthesis for a
Quadrotor UAV with Formal Safety Guarantees"*, arXiv:2405.20502v1, under standard Lean axioms:

1. **Grönwall's differential inequality** (`gronwall_le_of_hasDerivWithinAt` on `[t₀, T]` and
   `gronwall_le_on_interval` on any interval `I` with left endpoint `t₀`).
2. **Bernoulli-type square-root differential inequality** (`bernoulli_sqrt_le_of_nonneg`,
   `bernoulli_sqrt_le_of_pos`, and `bernoulli_sqrt_le_on_interval`).
3. **Specialized exponential-decay Bernoulli inequality** (`specific_bernoulli_sqrt_le_of_nonneg`,
   `specific_bernoulli_sqrt_le_of_pos`, `specific_bernoulli_sqrt_le_on_interval`, and
   `specific_bernoulli_sqrt_le_on_interval_nonneg`).

## Main declarations

- `gronwall_le_of_hasDerivWithinAt`, `gronwall_le_on_interval`
- `bernoulli_sqrt_le_of_nonneg`, `bernoulli_sqrt_le_of_pos`, `bernoulli_sqrt_le_on_interval`
- `specific_bernoulli_sqrt_le_of_nonneg`, `specific_bernoulli_sqrt_le_of_pos`,
  `specific_bernoulli_sqrt_le_on_interval`, `specific_bernoulli_sqrt_le_on_interval_nonneg`

## Source correspondence

- Section II-C (lines 291–326): `\label{lem:GronWallInequality}`, and
  `\label{lem:SpecificBernoulliInequality}`.
- Appendix (lines 1361–1380): proof of `\label{lem:SpecificBernoulliInequality}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20502

open Set Filter MeasureTheory

section DifferentialInequalities

private lemma hasDerivWithinAt_integral_Icc {t₀ T : ℝ} {b : ℝ → ℝ}
    (hb : ContinuousOn b (Set.Icc t₀ T)) {s : ℝ} (hs : s ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (fun u ↦ ∫ z in t₀..u, b z) (b s) (Set.Icc t₀ T) s := by
  have : Fact (s ∈ Set.Icc t₀ T) := ⟨hs⟩
  have hI : Set.uIcc t₀ s ⊆ Set.Icc t₀ T :=
    Set.uIcc_subset_Icc ⟨le_rfl, hs.1.trans hs.2⟩ hs
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hb.mono hI).intervalIntegrable
    (hb.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
    (hb s hs)

theorem sub_le_integral_of_hasDerivWithinAt_Icc {t₀ T : ℝ} {F F' φ : ℝ → ℝ}
    (hT : t₀ ≤ T)
    (hF : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt F (F' s) (Set.Icc t₀ T) s)
    (hφ : ContinuousOn φ (Set.Icc t₀ T))
    (hineq : ∀ s ∈ Set.Icc t₀ T, F' s ≤ φ s)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    F t - F t₀ ≤ ∫ s in t₀..t, φ s := by
  have ht0 : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, hT⟩
  have hsub_Icc : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc ht0.1 ht.2
  have hFT_cont : ContinuousOn F (Set.Icc t₀ T) :=
    fun s hs ↦ (hF s hs).continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc t₀ t) := hFT_cont.mono hsub_Icc
  have hF_right : ∀ s ∈ Set.Ioo t₀ t, HasDerivWithinAt F (F' s) (Set.Ioi s) s := by
    intro s hs
    have hsT : s ∈ Set.Icc t₀ T := hsub_Icc ⟨hs.1.le, hs.2.le⟩
    exact ((hF s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt
  have hφ_int : IntegrableOn φ (Set.Icc t₀ t) := (hφ.mono hsub_Icc).integrableOn_Icc
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1 hF_cont hF_right hφ_int
    (fun s hs ↦ hineq s (hsub_Icc ⟨hs.1.le, hs.2.le⟩))

/-- **Grönwall's differential inequality on `[t₀, T]`**: if $b : [t_0, T] \to \mathbb{R}$
is continuous and $u : [t_0, T] \to \mathbb{R}$ satisfies $\dot{u}(t) \le b(t) u(t)$ on
$[t_0, T]$, then $u(t) \le u(t_0) \exp\left(\int_{t_0}^t b(s)\,ds\right)$ for all
$t \in [t_0, T]$. -/
theorem gronwall_le_of_hasDerivWithinAt {t₀ T : ℝ} {b u u' : ℝ → ℝ}
    (hT : t₀ ≤ T) (hb : ContinuousOn b (Set.Icc t₀ T))
    (hu : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u (u' t) (Set.Icc t₀ T) t)
    (hineq : ∀ t ∈ Set.Icc t₀ T, u' t ≤ b t * u t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    u t ≤ u t₀ * Real.exp (∫ s in t₀..t, b s) := by
  let B : ℝ → ℝ := fun s ↦ ∫ z in t₀..s, b z
  let F : ℝ → ℝ := fun s ↦ u s * Real.exp (-B s)
  let F' : ℝ → ℝ := fun s ↦ (u' s - b s * u s) * Real.exp (-B s)
  have hF_deriv : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt F (F' s) (Set.Icc t₀ T) s := by
    intro s hs
    have hB := hasDerivWithinAt_integral_Icc hb hs
    have hexp : HasDerivWithinAt (fun z ↦ Real.exp (-B z)) (Real.exp (-B s) * (-b s))
        (Set.Icc t₀ T) s := hB.fun_neg.exp
    exact ((hu s hs).mul hexp).congr_deriv (by dsimp only [F']; ring)
  have hF_le : ∀ s ∈ Set.Icc t₀ T, F' s ≤ 0 := fun s hs ↦
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq s hs)) (Real.exp_pos _).le
  have hsub := sub_le_integral_of_hasDerivWithinAt_Icc hT hF_deriv continuousOn_const hF_le ht
  rw [intervalIntegral.integral_zero, sub_le_iff_le_add, zero_add] at hsub
  have hFt0 : F t₀ = u t₀ := by simp [F, B]
  rw [hFt0] at hsub
  have hmul := mul_le_mul_of_nonneg_right hsub (Real.exp_pos (B t)).le
  have hFt : F t * Real.exp (B t) = u t := by
    dsimp only [F]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rwa [hFt] at hmul

/-- **Grönwall's differential inequality on an arbitrary interval `I`** (Section II-C, Lemma 4):
for any interval $I \subseteq \mathbb{R}$ with left endpoint $t_0$, continuous $b : \mathbb{R} \to
\mathbb{R}$ on $I$, and $u$ differentiable within $I$ satisfying $\dot{u}(t) \le b(t) u(t)$ on $I$,
$u(t) \le u(t_0) \exp\left(\int_{t_0}^t b(s)\,ds\right)$ for all $t \in I$. -/
theorem gronwall_le_on_interval {I : Set ℝ} [OrdConnected I] {t₀ : ℝ} {b u u' : ℝ → ℝ}
    (ht₀ : t₀ ∈ I) (hleft : ∀ t ∈ I, t₀ ≤ t)
    (hb : ContinuousOn b I)
    (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hineq : ∀ t ∈ I, u' t ≤ b t * u t)
    {t : ℝ} (ht : t ∈ I) :
    u t ≤ u t₀ * Real.exp (∫ s in t₀..t, b s) := by
  have hsub : Set.Icc t₀ t ⊆ I := (inferInstance : OrdConnected I).out ht₀ ht
  exact gronwall_le_of_hasDerivWithinAt (hleft t ht) (hb.mono hsub)
    (fun s hs ↦ (hu s (hsub hs)).mono hsub) (fun s hs ↦ hineq s (hsub hs)) ⟨hleft t ht, le_rfl⟩

private lemma bernoulli_sqrt_le_of_pos_aux {t₀ T : ℝ} {b k u u' : ℝ → ℝ}
    (hT : t₀ ≤ T) (hb : ContinuousOn b (Set.Icc t₀ T))
    (hk : ContinuousOn k (Set.Icc t₀ T))
    (hu_pos : ∀ t ∈ Set.Icc t₀ T, 0 < u t)
    (hu : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u (u' t) (Set.Icc t₀ T) t)
    (hineq : ∀ t ∈ Set.Icc t₀ T, u' t ≤ b t * u t + k t * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    Real.sqrt (u t) ≤
      Real.exp ((1 / 2 : ℝ) * ∫ s in t₀..t, b s) *
        (Real.sqrt (u t₀) +
          (1 / 2 : ℝ) * ∫ s in t₀..t,
            k s * Real.exp (-(1 / 2 : ℝ) * ∫ z in t₀..s, b z)) := by
  let B : ℝ → ℝ := fun s ↦ ∫ z in t₀..s, b z
  let E : ℝ → ℝ := fun s ↦ Real.exp (-(1 / 2 : ℝ) * B s)
  let F : ℝ → ℝ := fun s ↦ Real.sqrt (u s) * E s
  let F' : ℝ → ℝ := fun s ↦
    (u' s / (2 * Real.sqrt (u s)) - (1 / 2 : ℝ) * b s * Real.sqrt (u s)) * E s
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (k s * E s)
  have hF_deriv : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt F (F' s) (Set.Icc t₀ T) s := by
    intro s hs
    have hsqrt : HasDerivWithinAt (fun z ↦ Real.sqrt (u z))
        (u' s / (2 * Real.sqrt (u s))) (Set.Icc t₀ T) s :=
      (hu s hs).sqrt (hu_pos s hs).ne'
    have hB := hasDerivWithinAt_integral_Icc hb hs
    have hE : HasDerivWithinAt E (E s * (-(1 / 2 : ℝ) * b s)) (Set.Icc t₀ T) s :=
      (hB.const_mul (-(1 / 2 : ℝ))).exp
    exact (hsqrt.mul hE).congr_deriv (by dsimp only [F', E]; ring)
  have hB_cont : ContinuousOn B (Set.Icc t₀ T) :=
    fun s hs ↦ (hasDerivWithinAt_integral_Icc hb hs).continuousWithinAt
  have hE_cont : ContinuousOn E (Set.Icc t₀ T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hB_cont)
  have hφ_cont : ContinuousOn φ (Set.Icc t₀ T) := continuousOn_const.mul (hk.mul hE_cont)
  have hF_le : ∀ s ∈ Set.Icc t₀ T, F' s ≤ φ s := by
    intro s hs
    have hsq_pos : 0 < Real.sqrt (u s) := Real.sqrt_pos.mpr (hu_pos s hs)
    have h2sq_pos : 0 < 2 * Real.sqrt (u s) := by positivity
    have hdiv : u' s / (2 * Real.sqrt (u s)) ≤
        (b s * u s + k s * Real.sqrt (u s)) / (2 * Real.sqrt (u s)) :=
      div_le_div_of_nonneg_right (hineq s hs) h2sq_pos.le
    have hsimp : (b s * u s + k s * Real.sqrt (u s)) / (2 * Real.sqrt (u s)) =
        (1 / 2 : ℝ) * b s * Real.sqrt (u s) + (1 / 2 : ℝ) * k s := by
      have hus : u s = Real.sqrt (u s) * Real.sqrt (u s) :=
        (Real.mul_self_sqrt (hu_pos s hs).le).symm
      conv_lhs => enter [1, 1, 2]; rw [hus]
      have hne : Real.sqrt (u s) ≠ 0 := hsq_pos.ne'
      field_simp [hne]
    have hdiff : u' s / (2 * Real.sqrt (u s)) - (1 / 2 : ℝ) * b s * Real.sqrt (u s) ≤
        (1 / 2 : ℝ) * k s := by linarith
    calc F' s ≤ ((1 / 2 : ℝ) * k s) * E s :=
          mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le
      _ = φ s := by dsimp only [φ]; ring
  have hsub := sub_le_integral_of_hasDerivWithinAt_Icc hT hF_deriv hφ_cont hF_le ht
  have hFt0 : F t₀ = Real.sqrt (u t₀) := by simp [F, E, B]
  rw [hFt0, sub_le_iff_le_add, add_comm _ (Real.sqrt (u t₀)),
    intervalIntegral.integral_const_mul] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub (Real.exp_pos ((1 / 2 : ℝ) * B t)).le
  have hFt : Real.exp ((1 / 2 : ℝ) * B t) * F t = Real.sqrt (u t) := by
    dsimp only [F, E]
    rw [mul_comm (Real.sqrt (u t)), ← mul_assoc, ← Real.exp_add]
    have h0 : (1 / 2 : ℝ) * B t + -(1 / 2 : ℝ) * B t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rwa [hFt] at hmul

/-- **Bernoulli-type differential inequality for non-negative solutions on `[t₀, T]`**:
if $b$ is continuous, $k \ge 0$ is continuous, and $u \ge 0$ satisfies
$\dot{u}(t) \le b(t) u(t) + k(t) \sqrt{u(t)}$ on $[t_0, T]$, then
$\sqrt{u(t)} \le \exp\left(\frac{1}{2}\int_{t_0}^t b(s)\,ds\right)\left(\sqrt{u(t_0)} +
\frac{1}{2}\int_{t_0}^t k(s) \exp\left(-\frac{1}{2}\int_{t_0}^s b(z)\,dz\right) ds\right)$. -/
theorem bernoulli_sqrt_le_of_nonneg {t₀ T : ℝ} {b k u u' : ℝ → ℝ}
    (hT : t₀ ≤ T) (hb : ContinuousOn b (Set.Icc t₀ T))
    (hk : ContinuousOn k (Set.Icc t₀ T)) (hk_nonneg : ∀ t ∈ Set.Icc t₀ T, 0 ≤ k t)
    (hu_nonneg : ∀ t ∈ Set.Icc t₀ T, 0 ≤ u t)
    (hu : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u (u' t) (Set.Icc t₀ T) t)
    (hineq : ∀ t ∈ Set.Icc t₀ T, u' t ≤ b t * u t + k t * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    Real.sqrt (u t) ≤
      Real.exp ((1 / 2 : ℝ) * ∫ s in t₀..t, b s) *
        (Real.sqrt (u t₀) +
          (1 / 2 : ℝ) * ∫ s in t₀..t,
            k s * Real.exp (-(1 / 2 : ℝ) * ∫ z in t₀..s, b z)) := by
  let B : ℝ → ℝ := fun s ↦ ∫ z in t₀..s, b z
  let E : ℝ → ℝ := fun s ↦ Real.exp (-(1 / 2 : ℝ) * B s)
  have hB_cont : ContinuousOn B (Set.Icc t₀ T) :=
    fun s hs ↦ (hasDerivWithinAt_integral_Icc hb hs).continuousWithinAt
  have hE_cont : ContinuousOn E (Set.Icc t₀ T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hB_cont)
  have hI : Set.uIcc t₀ t ⊆ Set.Icc t₀ T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
  have hkE_int : IntervalIntegrable (fun s ↦ k s * E s) volume t₀ t :=
    ((hk.mul hE_cont).mono hI).intervalIntegrable
  have hbE_int : IntervalIntegrable (fun s ↦ |b s| * E s) volume t₀ t :=
    (((continuous_abs.comp_continuousOn hb).mul hE_cont).mono hI).intervalIntegrable
  have hbE_nonneg : 0 ≤ ∫ s in t₀..t, |b s| * E s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  set C : ℝ := Real.exp ((1 / 2 : ℝ) * B t) * (1 + (1 / 2 : ℝ) * ∫ s in t₀..t, |b s| * E s)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hbound : ∀ δ : ℝ, 0 < δ →
      Real.sqrt (u t) ≤
        Real.exp ((1 / 2 : ℝ) * B t) *
          (Real.sqrt (u t₀) + (1 / 2 : ℝ) * ∫ s in t₀..t, k s * E s) + δ * C := by
    intro δ hδ
    let uδ : ℝ → ℝ := fun s ↦ u s + δ ^ 2
    let kδ : ℝ → ℝ := fun s ↦ k s + δ * |b s|
    have hkδ_cont : ContinuousOn kδ (Set.Icc t₀ T) :=
      hk.add (continuousOn_const.mul (continuous_abs.comp_continuousOn hb))
    have huδ_pos : ∀ s ∈ Set.Icc t₀ T, 0 < uδ s := fun s hs ↦
      add_pos_of_nonneg_of_pos (hu_nonneg s hs) (sq_pos_of_pos hδ)
    have huδ_deriv : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt uδ (u' s) (Set.Icc t₀ T) s :=
      fun s hs ↦ (hu s hs).add_const (δ ^ 2)
    have huδ_ineq : ∀ s ∈ Set.Icc t₀ T, u' s ≤ b s * uδ s + kδ s * Real.sqrt (uδ s) := by
      intro s hs
      have hsq1 : Real.sqrt (u s) ≤ Real.sqrt (uδ s) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
      have hsq2 : δ ≤ Real.sqrt (uδ s) := by
        rw [← Real.sqrt_sq hδ.le]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hu_nonneg s hs))
      have h1 : k s * Real.sqrt (u s) ≤ k s * Real.sqrt (uδ s) :=
        mul_le_mul_of_nonneg_left hsq1 (hk_nonneg s hs)
      have h2 : -b s * δ ^ 2 ≤ (δ * |b s|) * Real.sqrt (uδ s) := by
        calc -b s * δ ^ 2 ≤ |b s| * δ ^ 2 :=
              mul_le_mul_of_nonneg_right (neg_le_abs (b s)) (sq_nonneg δ)
          _ = (δ * |b s|) * δ := by ring
          _ ≤ (δ * |b s|) * Real.sqrt (uδ s) :=
              mul_le_mul_of_nonneg_left hsq2 (mul_nonneg hδ.le (abs_nonneg _))
      calc u' s ≤ b s * u s + k s * Real.sqrt (u s) := hineq s hs
        _ = b s * uδ s + (-b s * δ ^ 2) + k s * Real.sqrt (u s) := by dsimp only [uδ]; ring
        _ ≤ b s * uδ s + (δ * |b s|) * Real.sqrt (uδ s) + k s * Real.sqrt (uδ s) := by linarith
        _ = b s * uδ s + kδ s * Real.sqrt (uδ s) := by dsimp only [kδ]; ring
    have hpos := bernoulli_sqrt_le_of_pos_aux hT hb hkδ_cont huδ_pos huδ_deriv huδ_ineq ht
    have hsqrt_t : Real.sqrt (u t) ≤ Real.sqrt (uδ t) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hsqrt_t0 : Real.sqrt (uδ t₀) ≤ Real.sqrt (u t₀) + δ := by
      have ht0_mem : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, hT⟩
      have hnonneg0 : 0 ≤ Real.sqrt (u t₀) + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
      rw [← Real.sqrt_sq hnonneg0]
      apply Real.sqrt_le_sqrt
      calc uδ t₀ = u t₀ + δ ^ 2 := rfl
        _ = Real.sqrt (u t₀) ^ 2 + δ ^ 2 := by rw [Real.sq_sqrt (hu_nonneg t₀ ht0_mem)]
        _ ≤ (Real.sqrt (u t₀) + δ) ^ 2 := by
            nlinarith [mul_nonneg (Real.sqrt_nonneg (u t₀)) hδ.le]
    have hint_eq : (∫ s in t₀..t, kδ s * E s) =
        (∫ s in t₀..t, k s * E s) + δ * (∫ s in t₀..t, |b s| * E s) := by
      have hfun : (fun s ↦ kδ s * E s) = fun s ↦ k s * E s + δ * (|b s| * E s) := by
        ext s; dsimp only [kδ]; ring
      rw [hfun, intervalIntegral.integral_add hkE_int (hbE_int.const_mul δ),
        intervalIntegral.integral_const_mul]
    calc Real.sqrt (u t) ≤ Real.sqrt (uδ t) := hsqrt_t
      _ ≤ Real.exp ((1 / 2 : ℝ) * B t) *
            (Real.sqrt (uδ t₀) + (1 / 2 : ℝ) * ∫ s in t₀..t, kδ s * E s) := hpos
      _ ≤ Real.exp ((1 / 2 : ℝ) * B t) *
            ((Real.sqrt (u t₀) + δ) +
              (1 / 2 : ℝ) * ((∫ s in t₀..t, k s * E s) +
                δ * (∫ s in t₀..t, |b s| * E s))) := by
          rw [hint_eq]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp ((1 / 2 : ℝ) * B t) *
            (Real.sqrt (u t₀) + (1 / 2 : ℝ) * ∫ s in t₀..t, k s * E s) + δ * C := by
          dsimp only [C]; ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := hbound (ε / C) (div_pos hε hC_pos)
  rwa [div_mul_cancel₀ _ hC_pos.ne'] at h

/-- **Bernoulli-type differential inequality for positive solutions on `[t₀, T]`**:
positive-solution specialization of `bernoulli_sqrt_le_of_nonneg`. -/
theorem bernoulli_sqrt_le_of_pos {t₀ T : ℝ} {b k u u' : ℝ → ℝ}
    (hT : t₀ ≤ T) (hb : ContinuousOn b (Set.Icc t₀ T))
    (hk : ContinuousOn k (Set.Icc t₀ T)) (hk_nonneg : ∀ t ∈ Set.Icc t₀ T, 0 ≤ k t)
    (hu_pos : ∀ t ∈ Set.Icc t₀ T, 0 < u t)
    (hu : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u (u' t) (Set.Icc t₀ T) t)
    (hineq : ∀ t ∈ Set.Icc t₀ T, u' t ≤ b t * u t + k t * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    Real.sqrt (u t) ≤
      Real.exp ((1 / 2 : ℝ) * ∫ s in t₀..t, b s) *
        (Real.sqrt (u t₀) +
          (1 / 2 : ℝ) * ∫ s in t₀..t,
            k s * Real.exp (-(1 / 2 : ℝ) * ∫ z in t₀..s, b z)) :=
  bernoulli_sqrt_le_of_nonneg hT hb hk hk_nonneg (fun s hs ↦ (hu_pos s hs).le) hu hineq ht

/-- **Bernoulli-type differential inequality on an arbitrary interval `I`** (Section II-C,
Lemma 5). -/
theorem bernoulli_sqrt_le_on_interval {I : Set ℝ} [OrdConnected I] {t₀ : ℝ} {b k u u' : ℝ → ℝ}
    (ht₀ : t₀ ∈ I) (hleft : ∀ t ∈ I, t₀ ≤ t)
    (hb : ContinuousOn b I) (hk : ContinuousOn k I) (hk_nonneg : ∀ t ∈ I, 0 ≤ k t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hineq : ∀ t ∈ I, u' t ≤ b t * u t + k t * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ I) :
    Real.sqrt (u t) ≤
      Real.exp ((1 / 2 : ℝ) * ∫ s in t₀..t, b s) *
        (Real.sqrt (u t₀) +
          (1 / 2 : ℝ) * ∫ s in t₀..t,
            k s * Real.exp (-(1 / 2 : ℝ) * ∫ z in t₀..s, b z)) := by
  have hsub : Set.Icc t₀ t ⊆ I := (inferInstance : OrdConnected I).out ht₀ ht
  exact bernoulli_sqrt_le_of_pos (hleft t ht) (hb.mono hsub) (hk.mono hsub)
    (fun s hs ↦ hk_nonneg s (hsub hs)) (fun s hs ↦ hu_pos s (hsub hs))
    (fun s hs ↦ (hu s (hsub hs)).mono hsub) (fun s hs ↦ hineq s (hsub hs)) ⟨hleft t ht, le_rfl⟩

/-- **Specialized exponential-decay Bernoulli inequality for non-negative solutions on `[0, T]`**:
for $a_0 \in \mathbb{R}$, $c > 0$, $a_1, a_2 \ge 0$, and $u(t) \ge 0$ satisfying
$\dot{u}(t) \le -(a_0 - a_1 e^{-c t}) u(t) + a_2 e^{-c t} \sqrt{u(t)}$ on $[0, T]$,
$\sqrt{u(t)} \le e^{\frac{a_1}{2c}}\left(\sqrt{u(0)} e^{-\frac{a_0}{2} t} +
\frac{a_2}{2} e^{-\frac{a_0}{2} t} \int_0^t e^{(\frac{a_0}{2} - c) s}\,ds\right)$. -/
theorem specific_bernoulli_sqrt_le_of_nonneg {T a₀ a₁ a₂ c : ℝ} {u u' : ℝ → ℝ}
    (hT : 0 ≤ T) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hc : 0 < c)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t)
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (u' t) (Set.Icc 0 T) t)
    (hineq : ∀ t ∈ Set.Icc 0 T,
      u' t ≤ -(a₀ - a₁ * Real.exp (-c * t)) * u t + a₂ * Real.exp (-c * t) * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Real.sqrt (u t) ≤
      Real.exp (a₁ / (2 * c)) *
        (Real.sqrt (u 0) * Real.exp (-(a₀ / 2) * t) +
          (a₂ / 2) * Real.exp (-(a₀ / 2) * t) *
            ∫ s in (0 : ℝ)..t, Real.exp ((a₀ / 2 - c) * s)) := by
  let b : ℝ → ℝ := fun s ↦ -(a₀ - a₁ * Real.exp (-c * s))
  let k : ℝ → ℝ := fun s ↦ a₂ * Real.exp (-c * s)
  have hb_cont : ContinuousOn b (Set.Icc 0 T) := (by fun_prop : Continuous b).continuousOn
  have hk_cont : ContinuousOn k (Set.Icc 0 T) := (by fun_prop : Continuous k).continuousOn
  have hk_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ k s := fun s _ ↦
    mul_nonneg ha₂ (Real.exp_pos _).le
  have hbern := bernoulli_sqrt_le_of_nonneg hT hb_cont hk_cont hk_nonneg hu_nonneg hu hineq ht
  have hint_b : ∀ s : ℝ, ∫ z in (0 : ℝ)..s, b z =
      -a₀ * s + (a₁ / c) * (1 - Real.exp (-c * s)) := by
    intro s
    let G : ℝ → ℝ := fun z ↦ -(a₀ * z) - (a₁ / c) * Real.exp (-c * z)
    have hG : ∀ z ∈ Set.uIcc 0 s, HasDerivAt G (b z) z := by
      intro z _
      have h1 : HasDerivAt (fun w : ℝ ↦ -(a₀ * w)) (-a₀) z := by
        simpa using ((hasDerivAt_id z).const_mul a₀).fun_neg
      have h2 : HasDerivAt (fun w : ℝ ↦ -c * w) (-c) z := by
        simpa using (hasDerivAt_id z).const_mul (-c)
      have h3 : HasDerivAt (fun w : ℝ ↦ (a₁ / c) * Real.exp (-c * w))
          ((a₁ / c) * (Real.exp (-c * z) * (-c))) z :=
        h2.exp.const_mul (a₁ / c)
      refine (h1.sub h3).congr_deriv ?_
      dsimp only [b]
      have hne : c ≠ 0 := hc.ne'
      field_simp [hne]; ring
    have hb_int : IntervalIntegrable b volume 0 s :=
      (by fun_prop : Continuous b).intervalIntegrable 0 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hb_int]
    dsimp only [G]; simp only [mul_zero, Real.exp_zero]; ring
  have hexp_t : Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, b s) ≤
      Real.exp (a₁ / (2 * c)) * Real.exp (-(a₀ / 2) * t) := by
    rw [hint_b t, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ (a₁ / (2 * c)) * Real.exp (-c * t) :=
      mul_nonneg (div_nonneg ha₁ (mul_nonneg zero_le_two hc.le)) (Real.exp_pos _).le
    have hlin : (1 / 2 : ℝ) * (-a₀ * t + a₁ / c * (1 - Real.exp (-c * t))) =
        a₁ / (2 * c) + -(a₀ / 2) * t - (a₁ / (2 * c)) * Real.exp (-c * t) := by ring
    linarith
  have hint_k : (∫ s in (0 : ℝ)..t, k s * Real.exp (-(1 / 2 : ℝ) * ∫ z in (0 : ℝ)..s, b z)) ≤
      a₂ * ∫ s in (0 : ℝ)..t, Real.exp ((a₀ / 2 - c) * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun s hs ↦ ?_
    · refine Continuous.intervalIntegrable ?_ 0 t
      have hcont_int : Continuous (fun s ↦ ∫ z in (0 : ℝ)..s, b z) := by
        rw [funext hint_b]; fun_prop
      exact (by fun_prop : Continuous k).mul
        (Real.continuous_exp.comp (continuous_const.mul hcont_int))
    · exact (by fun_prop : Continuous _).intervalIntegrable 0 t
    · dsimp only [k]
      rw [hint_b s]
      have hexp_le1 : Real.exp (-c * s) ≤ 1 := by
        rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith [hs.1, hc]
      have hnonneg_term : 0 ≤ (a₁ / c) * (1 - Real.exp (-c * s)) :=
        mul_nonneg (div_nonneg ha₁ hc.le) (sub_nonneg.mpr hexp_le1)
      have hle_exp : Real.exp (-(1 / 2 : ℝ) * (-a₀ * s + (a₁ / c) * (1 - Real.exp (-c * s)))) ≤
          Real.exp ((a₀ / 2) * s) := by
        apply Real.exp_le_exp.mpr; linarith
      calc a₂ * Real.exp (-c * s) *
            Real.exp (-(1 / 2 : ℝ) * (-a₀ * s + (a₁ / c) * (1 - Real.exp (-c * s))))
          ≤ a₂ * Real.exp (-c * s) * Real.exp ((a₀ / 2) * s) :=
            mul_le_mul_of_nonneg_left hle_exp (mul_nonneg ha₂ (Real.exp_pos _).le)
        _ = a₂ * Real.exp ((a₀ / 2 - c) * s) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hinner_nonneg : 0 ≤ Real.sqrt (u 0) +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
        k s * Real.exp (-(1 / 2 : ℝ) * ∫ z in (0 : ℝ)..s, b z) := by
    refine add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ?_)
    exact intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (hk_nonneg s ⟨hs.1, hs.2.trans ht.2⟩) (Real.exp_pos _).le
  have hexp_nonneg : 0 ≤ Real.exp (a₁ / (2 * c)) * Real.exp (-(a₀ / 2) * t) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc Real.sqrt (u t)
      ≤ Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, b s) *
          (Real.sqrt (u 0) +
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
              k s * Real.exp (-(1 / 2 : ℝ) * ∫ z in (0 : ℝ)..s, b z)) := hbern
    _ ≤ (Real.exp (a₁ / (2 * c)) * Real.exp (-(a₀ / 2) * t)) *
          (Real.sqrt (u 0) +
            (1 / 2 : ℝ) * (a₂ * ∫ s in (0 : ℝ)..t, Real.exp ((a₀ / 2 - c) * s))) :=
        mul_le_mul hexp_t (by linarith) hinner_nonneg hexp_nonneg
    _ = Real.exp (a₁ / (2 * c)) *
          (Real.sqrt (u 0) * Real.exp (-(a₀ / 2) * t) +
            (a₂ / 2) * Real.exp (-(a₀ / 2) * t) *
              ∫ s in (0 : ℝ)..t, Real.exp ((a₀ / 2 - c) * s)) := by ring

/-- **Specialized exponential-decay Bernoulli inequality for positive solutions on `[0, T]`**. -/
theorem specific_bernoulli_sqrt_le_of_pos {T a₀ a₁ a₂ c : ℝ} {u u' : ℝ → ℝ}
    (hT : 0 ≤ T) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (hu_pos : ∀ t ∈ Set.Icc 0 T, 0 < u t)
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (u' t) (Set.Icc 0 T) t)
    (hineq : ∀ t ∈ Set.Icc 0 T,
      u' t ≤ -(a₀ - a₁ * Real.exp (-c * t)) * u t + a₂ * Real.exp (-c * t) * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Real.sqrt (u t) ≤
      Real.exp (a₁ / (2 * c)) *
        (Real.sqrt (u 0) * Real.exp (-(a₀ / 2) * t) +
          (a₂ / 2) * Real.exp (-(a₀ / 2) * t) *
            ∫ s in (0 : ℝ)..t, Real.exp ((a₀ / 2 - c) * s)) :=
  specific_bernoulli_sqrt_le_of_nonneg hT ha₁.le ha₂.le hc
    (fun s hs ↦ (hu_pos s hs).le) hu hineq ht

/-- **Specialized exponential-decay Bernoulli inequality on an arbitrary interval `I ⊆ ℝ₊` with
left endpoint `0`** for non-negative solutions and non-negative $a_1, a_2$ (holding for every
$a_0 \in \mathbb{R}$, in particular $a_0 > 0$). -/
theorem specific_bernoulli_sqrt_le_on_interval_nonneg {I : Set ℝ} [OrdConnected I]
    {a₀ a₁ a₂ c : ℝ} {u u' : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ I) (hleft : ∀ t ∈ I, 0 ≤ t)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hc : 0 < c)
    (hu_nonneg : ∀ t ∈ I, 0 ≤ u t)
    (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hineq : ∀ t ∈ I,
      u' t ≤ -(a₀ - a₁ * Real.exp (-c * t)) * u t + a₂ * Real.exp (-c * t) * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ I) :
    Real.sqrt (u t) ≤
      Real.exp (a₁ / (2 * c)) *
        (Real.sqrt (u 0) * Real.exp (-(a₀ / 2) * t) +
          (a₂ / 2) * Real.exp (-(a₀ / 2) * t) *
            ∫ s in (0 : ℝ)..t, Real.exp ((a₀ / 2 - c) * s)) := by
  have hsub : Set.Icc 0 t ⊆ I := (inferInstance : OrdConnected I).out h0 ht
  exact specific_bernoulli_sqrt_le_of_nonneg (hleft t ht) ha₁ ha₂ hc
    (fun s hs ↦ hu_nonneg s (hsub hs)) (fun s hs ↦ (hu s (hsub hs)).mono hsub)
    (fun s hs ↦ hineq s (hsub hs)) ⟨hleft t ht, le_rfl⟩

/-- **Specialized exponential-decay Bernoulli inequality on an arbitrary interval `I ⊆ ℝ₊`**
(Section II-C, Lemma 6; valid for every $a_0 \in \mathbb{R}$, in particular $a_0 > 0$). -/
theorem specific_bernoulli_sqrt_le_on_interval {I : Set ℝ} [OrdConnected I]
    {a₀ a₁ a₂ c : ℝ} {u u' : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ I) (hleft : ∀ t ∈ I, 0 ≤ t)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hineq : ∀ t ∈ I,
      u' t ≤ -(a₀ - a₁ * Real.exp (-c * t)) * u t + a₂ * Real.exp (-c * t) * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ I) :
    Real.sqrt (u t) ≤
      Real.exp (a₁ / (2 * c)) *
        (Real.sqrt (u 0) * Real.exp (-(a₀ / 2) * t) +
          (a₂ / 2) * Real.exp (-(a₀ / 2) * t) *
            ∫ s in (0 : ℝ)..t, Real.exp ((a₀ / 2 - c) * s)) :=
  specific_bernoulli_sqrt_le_on_interval_nonneg h0 hleft ha₁.le ha₂.le hc
    (fun s hs ↦ (hu_pos s hs).le) hu hineq ht

end DifferentialInequalities

end Papers.arxiv_2405_20502
