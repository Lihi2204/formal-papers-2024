module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import Papers.arxiv_2401_04640.Prob
import PaperLib.Optimization.FirstOrder.DescentRecurrence
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Randomized Block Coordinate Descent: Convex and `q`-Growth Analysis

This module formalizes Algorithm 1 and its convergence analysis in Sections 4.1 and 4.3 of
Chorobura and Necoara, *Coordinate descent methods beyond smoothness and separability*
(`arXiv:2401.04640`).

## Main declarations

- `alg1Step`, `alg1Iter`: single block coordinate descent step and randomized trajectory for
  Algorithm 1.
- `alg1Step_descent`, `alg1Step_le`, `alg1Iter_succ_le`, `alg1Iter_antitone`, `alg1Iter_le_init`,
  `alg1_expected_step_descent`: deterministic and expected one-step descent inequalities (`eq:dec`).
- `initial_gap_le_half_weightSum_mul_weightedNormSq`: Nesterov's initial objective-gap bound in the
  weighted block norm `‖·‖_{1-α}`.
- `theorem_alg1_convex_smooth`, `theorem_alg1_convex_orig`: sublinear `O(1 / (k + 4))` rates for
  the smooth approximation (`theo:1`) and original objective (`theo:2`).
- `qgrowthEta`, `qgrowthRate`: linear convergence constants `η` and `C_1` (`eq:33`).
- `alg1_qgrowth_step_sum_le`, `alg1_qgrowth_lyapunov_step_le`: one-step uniform-sampling Lyapunov
  contraction (`eq:5`).
- `theorem_alg1_qgrowth_smooth_two`, `theorem_alg1_qgrowth_orig_two`,
  `theorem_alg1_qgrowth_smooth`, `theorem_alg1_qgrowth_orig`,
  `theorem_alg1_qgrowth_smooth_of_eucl`, `theorem_alg1_qgrowth_orig_of_eucl`: linear convergence
  rates under `q`-growth for `qBar ∈ [1, 2]` (`theo:qdif2`, `theo:qdif2F`).
- `alg1_nesterov_small_gap_lt`: two-regime accuracy persistence bound for Nesterov smoothing.

## Source correspondence

- `Revision1-COAP.tex`, Section 4.1 (Algorithm 1, `eq:dec`,
  `theo:1`, `theo:2`, lines 847–955) and Section 4.3 (`eq:33`, `theo:qdif2`, `eq:5`, `eq:6`,
  `eq:20`, `eq:34`, `eq:21`, `theo:qdif2F`, `eq:36`, Nesterov two-regime remark, lines 1145–1323).

## Formalization Notes

- In `theo:qdif2` and `theo:qdif2F` (lines 1153–1309), defining `xBar_k` as the Euclidean
  projection onto `X^*` does not guarantee `‖x_{k+1} - xBar_{k+1}‖_1^2 ≤ ‖x_{k+1} - xBar_k‖_1^2`
  when the block Lipschitz constants `L_i` are unequal and `X^*` is not a singleton; moreover,
  `eq:36` (`theo:qdif2F`) omits the `1/2` factor on `‖x - xBar‖_1^2` present in `theo:qdif2`. We
  formalize the sharp repaired statements using `‖·‖_1`-weighted projections `IsWeightedProj` and
  the matching `1/2` factor, together with corollaries transferring Assumption 3
  (`HasSmoothQGrowthOn`) via `HasSmoothQGrowthOn.toWeighted`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open MeasureTheory ProbabilityTheory PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace BigOperators

/-! ### Private auxiliary lemmas -/

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
  exact zero_ne_one h1

private lemma integral_const_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) : ∫ _ : Ω, c ∂μ = c := by
  rw [integral_const, probReal_univ, one_smul]

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (f ω - c)
  have hexp : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ ((f ω) ^ 2 - (2 * c) * f ω) + c ^ 2 := by
    ext ω; ring
  have hsub : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * c) * f ω) μ := hf2.sub (hf.const_mul (2 * c))
  rw [hexp, integral_add hsub (integrable_const (c ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const_prob] at hnn
  linarith

private lemma add_rpow_le_rpow_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  · have hsub : ∀ {x : ℝ}, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ (x / (a + b)) ^ p := by
      intro x hx hle
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [Real.zero_rpow hp0.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (div_pos hxpos hpos) ((div_le_one hpos).mpr hle) hp1
    have h1 := hsub ha (by linarith)
    have h2 := hsub hb (by linarith)
    have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have hone : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at hsum
    exact (one_le_div (Real.rpow_pos_of_pos hpos p)).mp hsum

private lemma forall_step_randIterate_of_forall_succ {Ω S : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob) (hpos : ∀ j, 0 < prob j)
    {step : S → Fin N → S} {s₀ : S} {Q : S → Prop} {k : ℕ}
    (hQ : ∀ ω, Q (randIterate step s₀ idx (k + 1) ω)) (ω : Ω) (i : Fin N) :
    Q (step (randIterate step s₀ idx k ω) i) := by
  let t : Fin k → Fin N := fun m ↦ idx m.1 ω
  let t' : Fin (k + 1) → Fin N := Fin.snoc t i
  have hmeas_pos : 0 < μ.real (coordCyl idx (k + 1) t') := by
    rw [measureReal_coordCyl hs (k + 1) t']
    exact Finset.prod_pos fun m _ ↦ hpos (t' m)
  have hne : (coordCyl idx (k + 1) t').Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hmeas_pos
    exact lt_irrefl 0 hmeas_pos
  rcases hne with ⟨ω', hω'⟩
  have hiter : randIterate step s₀ idx (k + 1) ω' = step (randIterate step s₀ idx k ω) i := by
    rw [randIterate_succ, randIterate_eq_detIterate, randIterate_eq_detIterate]
    have hprev : (fun m : Fin k ↦ idx m.1 ω') = fun m : Fin k ↦ idx m.1 ω := funext fun m ↦ by
      simpa [t', t] using hω' m.castSucc
    have hlast : idx k ω' = i := by simpa [t', t] using hω' (Fin.last k)
    rw [hprev, hlast]
  rw [← hiter]
  exact hQ ω'

/-! ### Algorithm 1 and one-step descent inequalities -/

/-- Single block coordinate descent step (Algorithm 1):
`x⁺ = x - L_i⁻¹ U_i U_i^T ∇F_γ(x)`. -/
noncomputable def alg1Step {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (x : Euc n) (i : Fin N) : Euc n :=
  x - (L i)⁻¹ • P.embed i (P.proj i (gradient Fγ x))

/-- Randomized block coordinate descent trajectory `x_k(ω)` generated by Algorithm 1. -/
noncomputable def alg1Iter {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (x₀ : Euc n) (idx : ℕ → Ω → Fin N) : ℕ → Ω → Euc n :=
  randIterate (alg1Step P Fγ L) x₀ idx

section Alg1Basic

variable {Ω : Type*} {n N : ℕ} {P : BlockPartition n N} {Fγ : Euc n → ℝ} {L : Fin N → ℝ}

@[simp]
lemma alg1Iter_zero (P : BlockPartition n N) (Fγ : Euc n → ℝ) (L : Fin N → ℝ)
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (ω : Ω) :
    alg1Iter P Fγ L x₀ idx 0 ω = x₀ := rfl

@[simp]
lemma alg1Iter_succ (P : BlockPartition n N) (Fγ : Euc n → ℝ) (L : Fin N → ℝ)
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    alg1Iter P Fγ L x₀ idx (k + 1) ω =
      alg1Step P Fγ L (alg1Iter P Fγ L x₀ idx k ω) (idx k ω) := rfl

private lemma integrable_comp_alg1Iter [MeasurableSpace Ω] {μ : Measure Ω}
    {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ} (hs : IsCoordSampler μ idx prob)
    (P : BlockPartition n N) (Fγ : Euc n → ℝ) (L : Fin N → ℝ) (x₀ : Euc n)
    (g : Euc n → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ g (alg1Iter P Fγ L x₀ idx k ω)) μ :=
  integrable_comp_randIterate hs (alg1Step P Fγ L) x₀ g k

/-- One-step quadratic descent inequality for Algorithm 1 (`eq:dec`):
`F_γ(x^+) ≤ F_γ(x) - (1 / (2 L_i)) ‖U_i^T ∇F_γ(x)‖^2`. -/
theorem alg1Step_descent (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L) (x : Euc n) (i : Fin N) :
    Fγ (alg1Step P Fγ L x i) ≤
      Fγ x - (1 / (2 * L i)) * ‖P.proj i (gradient Fγ x)‖ ^ 2 := by
  have hLi : 0 < L i := hLip.1 i
  have hquad := P.hasBlockQuadUpperOn_of_hasBlockLipschitzGradOn convex_univ hLip
  let g : Euc (P.blockDim i) := P.proj i (gradient Fγ x)
  let h : Euc (P.blockDim i) := -((L i)⁻¹ • g)
  have hstep_eq : alg1Step P Fγ L x i = x + P.embed i h := by
    simp only [alg1Step, h, g, map_neg, map_smul, sub_eq_add_neg]
  have hq := hquad.2.2 i x h (Set.mem_univ _) (Set.mem_univ _)
  have hinner : ⟪g, h⟫ = -(L i)⁻¹ * ‖g‖ ^ 2 := by
    simp only [h, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖h‖ = (L i)⁻¹ * ‖g‖ := by
    simp only [h, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLi.le)]
  rw [hstep_eq]
  have hcalc : Fγ (x + P.embed i h) ≤ Fγ x + ⟪g, h⟫ + (L i / 2) * ‖h‖ ^ 2 := by linarith
  rw [hinner, hnorm] at hcalc
  have hsimp : -(L i)⁻¹ * ‖g‖ ^ 2 + (L i / 2) * ((L i)⁻¹ * ‖g‖) ^ 2 =
      -(1 / (2 * L i)) * ‖g‖ ^ 2 := by field_simp [hLi.ne']; ring
  linarith

/-- Monotonicity of a single Algorithm 1 step (`eq:dec`): `F_γ(x^+) ≤ F_γ(x)`. -/
theorem alg1Step_le (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L) (x : Euc n) (i : Fin N) :
    Fγ (alg1Step P Fγ L x i) ≤ Fγ x := by
  have hnn : 0 ≤ (1 / (2 * L i)) * ‖P.proj i (gradient Fγ x)‖ ^ 2 :=
    mul_nonneg (by positivity [hLip.1 i]) (sq_nonneg _)
  linarith [alg1Step_descent hLip x i]

/-- One-step iterate monotonicity of Algorithm 1 (`eq:dec`): `F_γ(x_{k+1}(ω)) ≤ F_γ(x_k(ω))`. -/
theorem alg1Iter_succ_le (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L)
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    Fγ (alg1Iter P Fγ L x₀ idx (k + 1) ω) ≤ Fγ (alg1Iter P Fγ L x₀ idx k ω) :=
  alg1Step_le hLip (alg1Iter P Fγ L x₀ idx k ω) (idx k ω)

/-- Objective values along Algorithm 1 are antitone (`eq:dec`). -/
theorem alg1Iter_antitone (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L)
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (ω : Ω) :
    Antitone (fun k ↦ Fγ (alg1Iter P Fγ L x₀ idx k ω)) :=
  antitone_nat_of_succ_le fun k ↦ alg1Iter_succ_le hLip x₀ idx k ω

/-- Every Algorithm 1 iterate stays in the initial sublevel set: `F_γ(x_k(ω)) ≤ F_γ(x_0)`. -/
theorem alg1Iter_le_init (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L)
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    Fγ (alg1Iter P Fγ L x₀ idx k ω) ≤ Fγ x₀ :=
  alg1Iter_antitone hLip x₀ idx ω (Nat.zero_le k)

/-- One-step expected descent of Algorithm 1 in the dual weighted norm `‖·‖_{1-α}^*`:
`𝔼[F_γ(x_{k+1})] ≤ 𝔼[F_γ(x_k)] - (1 / (2 S_α)) 𝔼[(‖∇F_γ(x_k)‖_{1-α}^*)^2]`. -/
theorem alg1_expected_step_descent [MeasurableSpace Ω] [NeZero N] {α : ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N}
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L) (x₀ : Euc n) (k : ℕ) :
    ∫ ω, Fγ (alg1Iter P Fγ L x₀ idx (k + 1) ω) ∂μ ≤
      (∫ ω, Fγ (alg1Iter P Fγ L x₀ idx k ω) ∂μ) -
        (1 / (2 * weightSum L α)) *
          ∫ ω, P.dualWeightedNormSq L (1 - α)
            (gradient Fγ (alg1Iter P Fγ L x₀ idx k ω)) ∂μ := by
  have hS_pos : 0 < weightSum L α := weightSum_pos hLip.1 α
  have hpt : ∀ z : Euc n,
      ∑ i : Fin N, coordProb L α i * Fγ (alg1Step P Fγ L z i) ≤
        Fγ z - (1 / (2 * weightSum L α)) * P.dualWeightedNormSq L (1 - α) (gradient Fγ z) := by
    intro z
    have hsum_le : ∑ i : Fin N, coordProb L α i * Fγ (alg1Step P Fγ L z i) ≤
        ∑ i : Fin N, coordProb L α i *
          (Fγ z - (1 / (2 * L i)) * ‖P.proj i (gradient Fγ z)‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (alg1Step_descent hLip z i) (coordProb_nonneg hLip.1 α i)
    have hsplit : ∑ i : Fin N, coordProb L α i *
        (Fγ z - (1 / (2 * L i)) * ‖P.proj i (gradient Fγ z)‖ ^ 2) =
        (∑ i : Fin N, coordProb L α i) * Fγ z -
          (1 / (2 * weightSum L α)) * P.dualWeightedNormSq L (1 - α) (gradient Fγ z) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [P.dualWeightedNormSq_eq_weightedNormSq_neg, P.weightedNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hLi : 0 < L i := hLip.1 i
      have hrpow : (L i) ^ (-(1 - α)) = (L i) ^ α / L i := by
        rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hLi, Real.rpow_one]
      have hcp : coordProb L α i = (L i) ^ α / weightSum L α := rfl
      rw [hrpow, hcp]
      field_simp [hLi.ne', hS_pos.ne']
    rw [hsplit, sum_coordProb hLip.1 α, one_mul] at hsum_le
    exact hsum_le
  have hsucc : ∫ ω, Fγ (alg1Iter P Fγ L x₀ idx (k + 1) ω) ∂μ =
      ∫ ω, (∑ i : Fin N, coordProb L α i *
        Fγ (alg1Step P Fγ L (alg1Iter P Fγ L x₀ idx k ω) i)) ∂μ :=
    integral_comp_randIterate_succ hs (alg1Step P Fγ L) x₀ Fγ k
  have hint_lhs := integrable_comp_alg1Iter hs P Fγ L x₀
    (fun z ↦ ∑ i : Fin N, coordProb L α i * Fγ (alg1Step P Fγ L z i)) k
  have hint_F := integrable_comp_alg1Iter hs P Fγ L x₀ Fγ k
  have hint_G := integrable_comp_alg1Iter hs P Fγ L x₀
    (fun z ↦ P.dualWeightedNormSq L (1 - α) (gradient Fγ z)) k
  have hint_rhs := integrable_comp_alg1Iter hs P Fγ L x₀
    (fun z ↦ Fγ z - (1 / (2 * weightSum L α)) * P.dualWeightedNormSq L (1 - α) (gradient Fγ z)) k
  have hmono : ∫ ω, (∑ i : Fin N, coordProb L α i *
        Fγ (alg1Step P Fγ L (alg1Iter P Fγ L x₀ idx k ω) i)) ∂μ ≤
      ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) -
        (1 / (2 * weightSum L α)) *
          P.dualWeightedNormSq L (1 - α) (gradient Fγ (alg1Iter P Fγ L x₀ idx k ω))) ∂μ :=
    integral_mono hint_lhs hint_rhs fun ω ↦ hpt _
  rw [integral_sub hint_F (hint_G.const_mul _), integral_const_mul] at hmono
  linarith

end Alg1Basic

/-! ### Section 4.1: Convex convergence rates (Theorems 3 and 4) -/

/-- Nesterov's initial objective-gap bound in the weighted block norm `‖·‖_{1-α}`:
for convex `F_γ` with block coordinate-wise `L`-Lipschitz gradient and global minimizer `xStar`,
`F_γ(x_0) - F_γ(xStar) ≤ (1 / 2) * S_α * ‖x_0 - xStar‖_{1-α}^2`. -/
theorem initial_gap_le_half_weightSum_mul_weightedNormSq {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {Fγ : Euc n → ℝ} {L : Fin N → ℝ}
    (hconv : ConvexOn ℝ Set.univ Fγ) (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L)
    {xStar : Euc n} (hmin : IsMinOn Fγ Set.univ xStar) (α : ℝ) (x₀ : Euc n) :
    Fγ x₀ - Fγ xStar ≤ (1 / 2 : ℝ) * weightSum L α * P.weightedNormSq L (1 - α) (x₀ - xStar) := by
  have hgrad0 : gradient Fγ xStar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv
      (fun x ↦ (hLip.2.1 x).hasGradientAt) xStar).mp hmin
  let p : Fin N → ℝ := coordProb L α
  have hp_pos : ∀ i, 0 < p i := coordProb_pos hLip.1 α
  have hp_sum : ∑ i : Fin N, p i = 1 := sum_coordProb hLip.1 α
  let y : Fin N → Euc n := fun i ↦ xStar + P.embed i ((p i)⁻¹ • P.proj i (x₀ - xStar))
  have hcomb : ∑ i : Fin N, p i • y i = x₀ := by
    have hterm : ∀ i : Fin N,
        p i • y i = p i • xStar + P.embed i (P.proj i (x₀ - xStar)) := fun i ↦ by
      simp only [y, smul_add, map_smul, smul_smul, mul_inv_cancel₀ (hp_pos i).ne', one_smul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, hp_sum, one_smul,
      P.sum_embed_proj, add_sub_cancel]
  have hjensen : Fγ x₀ ≤ ∑ i : Fin N, p i * Fγ (y i) := by
    have hj := hconv.map_sum_le (t := Finset.univ) (w := p) (p := y)
      (fun i _ ↦ (hp_pos i).le) hp_sum (fun _ _ ↦ Set.mem_univ _)
    simpa only [hcomb, smul_eq_mul] using hj
  have hquad := P.hasBlockQuadUpperOn_of_hasBlockLipschitzGradOn convex_univ hLip
  have hy_bound : ∀ i : Fin N,
      Fγ (y i) ≤ Fγ xStar + (L i / 2) * ((p i)⁻¹) ^ 2 * ‖P.proj i (x₀ - xStar)‖ ^ 2 := by
    intro i
    have hq := hquad.2.2 i xStar ((p i)⁻¹ • P.proj i (x₀ - xStar)) (Set.mem_univ _) (Set.mem_univ _)
    have hnorm : ‖(p i)⁻¹ • P.proj i (x₀ - xStar)‖ ^ 2 =
        ((p i)⁻¹) ^ 2 * ‖P.proj i (x₀ - xStar)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp_pos i).le), mul_pow]
    rw [hgrad0, map_zero, inner_zero_left, sub_zero, hnorm] at hq
    linarith
  have hsum_le : ∑ i : Fin N, p i * Fγ (y i) ≤
      Fγ xStar + (1 / 2 : ℝ) * weightSum L α * P.weightedNormSq L (1 - α) (x₀ - xStar) := by
    calc ∑ i : Fin N, p i * Fγ (y i)
        ≤ ∑ i : Fin N, p i *
            (Fγ xStar + (L i / 2) * ((p i)⁻¹) ^ 2 * ‖P.proj i (x₀ - xStar)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy_bound i) (hp_pos i).le
      _ = (∑ i : Fin N, p i) * Fγ xStar +
            ∑ i : Fin N, p i * ((L i / 2) * ((p i)⁻¹) ^ 2 * ‖P.proj i (x₀ - xStar)‖ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = Fγ xStar + (1 / 2 : ℝ) * weightSum L α * P.weightedNormSq L (1 - α) (x₀ - xStar) := by
          rw [hp_sum, one_mul, P.weightedNormSq_def, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hLi : 0 < L i := hLip.1 i
          have hS_pos : 0 < weightSum L α := weightSum_pos hLip.1 α
          have hrpow : (L i) ^ (1 - α) = L i / (L i) ^ α := by
            rw [Real.rpow_sub hLi, Real.rpow_one]
          have hp_eq : p i = (L i) ^ α / weightSum L α := rfl
          rw [hrpow, hp_eq]
          field_simp [(Real.rpow_pos_of_pos hLi α).ne', hS_pos.ne']
  linarith

section ConvexRates

variable {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
  {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
  {FγStar γ : ℝ} {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ} {α R : ℝ}
  {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {x₀ : Euc n}

/-- Theorem 3 (`theo:1`): sublinear convergence of Algorithm 1 for the smooth approximation `F_γ`:
`𝔼[F_γ(x_k)] - F_γ^* ≤ 2 S_α R_{1-α}^2 / (k + 4)`. -/
theorem theorem_alg1_convex_smooth (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hR : ∀ k ω, ∃ xStar ∈ minimizers Fγ, Fγ xStar = FγStar ∧
      P.weightedNorm L (1 - α) (alg1Iter P Fγ L x₀ idx k ω - xStar) ≤ R)
    (k : ℕ) :
    (∫ ω, Fγ (alg1Iter P Fγ L x₀ idx k ω) ∂μ) - FγStar ≤
      (2 * weightSum L α * R ^ 2) / ((k : ℝ) + 4) := by
  have := hs.isProb
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (μ := μ)
  rcases hR 0 ω₀ with ⟨xStar₀, hxStar₀_min, hxStar₀_val, hxStar₀_dist⟩
  have hR_nn : 0 ≤ R := (P.weightedNorm_nonneg L (1 - α) _).trans hxStar₀_dist
  have hS_pos : 0 < weightSum L α := weightSum_pos happrox.block_lip.1 α
  let Δ : ℕ → ℝ := fun j ↦ (∫ ω, Fγ (alg1Iter P Fγ L x₀ idx j ω) ∂μ) - FγStar
  have hΔ_eq : ∀ j, Δ j = ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx j ω) - FγStar) ∂μ := fun j ↦ by
    dsimp only [Δ]
    rw [integral_sub (integrable_comp_alg1Iter hs P Fγ L x₀ Fγ j) (integrable_const FγStar),
      integral_const_prob]
  have hΔ_nn : ∀ j, 0 ≤ Δ j := fun j ↦ by
    rw [hΔ_eq j]; exact integral_nonneg fun ω ↦ sub_nonneg.mpr (happrox.FγStar_le _)
  have hΔ0_le : Δ 0 ≤ (1 / 2 : ℝ) * weightSum L α * R ^ 2 := by
    have h0 : Δ 0 = Fγ x₀ - Fγ xStar₀ := by
      simp only [Δ, alg1Iter_zero, integral_const_prob, hxStar₀_val]
    rw [h0]
    have hinit := initial_gap_le_half_weightSum_mul_weightedNormSq happrox.convex
      happrox.block_lip hxStar₀_min α x₀
    have hsq : P.weightedNormSq L (1 - α) (x₀ - xStar₀) ≤ R ^ 2 := by
      rw [← P.weightedNorm_sq happrox.block_lip.1 (1 - α) (x₀ - xStar₀)]
      exact pow_le_pow_left₀ (P.weightedNorm_nonneg L (1 - α) _) hxStar₀_dist 2
    exact hinit.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
  · have hΔ0_zero : Δ 0 = 0 := le_antisymm (by simpa using hΔ0_le) (hΔ_nn 0)
    have hmono : ∫ ω, Fγ (alg1Iter P Fγ L x₀ idx k ω) ∂μ ≤
        ∫ ω, Fγ (alg1Iter P Fγ L x₀ idx 0 ω) ∂μ :=
      integral_mono (integrable_comp_alg1Iter hs P Fγ L x₀ Fγ k)
        (integrable_comp_alg1Iter hs P Fγ L x₀ Fγ 0)
        fun ω ↦ alg1Iter_le_init happrox.block_lip x₀ idx k ω
    have hΔk_zero : Δ k = 0 := le_antisymm (by dsimp only [Δ] at hΔ0_zero ⊢; linarith) (hΔ_nn k)
    change Δ k ≤ _; rw [hΔk_zero]; simp
  · have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ (happrox.block_lip.2.1 z).hasGradientAt)).mp happrox.convex
    let γrec : ℝ := 1 / (2 * weightSum L α * R ^ 2)
    have hγrec_pos : 0 < γrec := by positivity
    have hstep : ∀ j ≥ 0, γrec * (Δ j) ^ 2 ≤ Δ j - Δ (j + 1) := by
      intro j _
      have hpt_gap : ∀ ω, Fγ (alg1Iter P Fγ L x₀ idx j ω) - FγStar ≤
          R * P.dualWeightedNorm L (1 - α) (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) := by
        intro ω
        rcases hR j ω with ⟨xStar, _, hxStar_val, hxStar_dist⟩
        let z := alg1Iter P Fγ L x₀ idx j ω
        have ht := htan z (Set.mem_univ _) xStar (Set.mem_univ _)
        have hinner_eq : ⟪gradient Fγ z, xStar - z⟫ = -⟪gradient Fγ z, z - xStar⟫ := by
          rw [← neg_sub z xStar, inner_neg_right]
        have hgap : Fγ z - FγStar ≤ ⟪gradient Fγ z, z - xStar⟫ := by
          rw [hinner_eq, hxStar_val] at ht; linarith
        have hcs := P.inner_le_dualWeightedNorm_mul_weightedNorm happrox.block_lip.1 (1 - α)
          (gradient Fγ z) (z - xStar)
        have hmul := mul_le_mul_of_nonneg_left hxStar_dist
          (P.dualWeightedNorm_nonneg L (1 - α) (gradient Fγ z))
        linarith
      have hint_gnorm := integrable_comp_alg1Iter hs P Fγ L x₀
        (fun z ↦ P.dualWeightedNorm L (1 - α) (gradient Fγ z)) j
      have hint_gnorm_sq := integrable_comp_alg1Iter hs P Fγ L x₀
        (fun z ↦ (P.dualWeightedNorm L (1 - α) (gradient Fγ z)) ^ 2) j
      have hint_gap := integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ Fγ z - FγStar) j
      have hΔ_le_R : Δ j ≤
          R * ∫ ω, P.dualWeightedNorm L (1 - α) (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ := by
        rw [hΔ_eq j, ← integral_const_mul]
        exact integral_mono hint_gap (hint_gnorm.const_mul R) hpt_gap
      have hsq_eq : (∫ ω, (P.dualWeightedNorm L (1 - α)
            (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω))) ^ 2 ∂μ) =
          ∫ ω, P.dualWeightedNormSq L (1 - α)
            (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          P.dualWeightedNorm_sq happrox.block_lip.1 (1 - α) _)
      have hΔ_sq : (Δ j) ^ 2 ≤
          R ^ 2 * ∫ ω, P.dualWeightedNormSq L (1 - α)
            (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ := by
        calc (Δ j) ^ 2
            ≤ (R * ∫ ω, P.dualWeightedNorm L (1 - α)
                (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ) ^ 2 :=
              pow_le_pow_left₀ (hΔ_nn j) hΔ_le_R 2
          _ = R ^ 2 * (∫ ω, P.dualWeightedNorm L (1 - α)
                (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ) ^ 2 := mul_pow _ _ 2
          _ ≤ R ^ 2 * ∫ ω, (P.dualWeightedNorm L (1 - α)
                (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω))) ^ 2 ∂μ :=
              mul_le_mul_of_nonneg_left (sq_integral_le_integral_sq hint_gnorm hint_gnorm_sq)
                (sq_nonneg R)
          _ = R ^ 2 * ∫ ω, P.dualWeightedNormSq L (1 - α)
                (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ := by rw [hsq_eq]
      have hdesc := alg1_expected_step_descent hs happrox.block_lip x₀ j
      have hscaled := mul_le_mul_of_nonneg_left hΔ_sq hγrec_pos.le
      have hcancel : γrec * (R ^ 2 * ∫ ω, P.dualWeightedNormSq L (1 - α)
            (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ) =
          (1 / (2 * weightSum L α)) * ∫ ω, P.dualWeightedNormSq L (1 - α)
            (gradient Fγ (alg1Iter P Fγ L x₀ idx j ω)) ∂μ := by
        dsimp only [γrec]; field_simp [hR_pos.ne', hS_pos.ne']
      dsimp only [Δ]; linarith
    have hanc := Optimization.quad_descent_le_anchored hγrec_pos.le (k₀ := 0) (k := k)
      (fun j _ ↦ hΔ_nn j) hstep (Nat.zero_le k)
    simp only [Nat.sub_zero] at hanc
    have hden1 : 0 < 1 + γrec * Δ 0 * (k : ℝ) := by
      linarith [mul_nonneg (mul_nonneg hγrec_pos.le (hΔ_nn 0)) (Nat.cast_nonneg k)]
    have hbound : Δ 0 / (1 + γrec * Δ 0 * (k : ℝ)) ≤
        (2 * weightSum L α * R ^ 2) / ((k : ℝ) + 4) := by
      rw [div_le_div_iff₀ hden1 (by positivity)]
      have hrhs_eq : (2 * weightSum L α * R ^ 2) * (1 + γrec * Δ 0 * (k : ℝ)) =
          2 * weightSum L α * R ^ 2 + Δ 0 * (k : ℝ) := by
        dsimp only [γrec]; have hne : 2 * weightSum L α * R ^ 2 ≠ 0 := by positivity
        field_simp [hne]
      rw [hrhs_eq]; linarith
    exact hanc.trans hbound

/-- Theorem 4 (`theo:2`): sublinear convergence of Algorithm 1 for the original objective `F`:
`𝔼[F(B(x_k))] - F^* ≤ 2 S_α R_{1-α}^2 / (k + 4) + γ D`. -/
theorem theorem_alg1_convex_orig (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hR : ∀ k ω, ∃ xStar ∈ minimizers Fγ, Fγ xStar = FγStar ∧
      P.weightedNorm L (1 - α) (alg1Iter P Fγ L x₀ idx k ω - xStar) ≤ R)
    (k : ℕ) :
    (∫ ω, (F (B (alg1Iter P Fγ L x₀ idx k ω))).toReal ∂μ) - FStar ≤
      (2 * weightSum L α * R ^ 2) / ((k : ℝ) + 4) + γ * D := by
  have := hs.isProb
  have hint_F := integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ (F (B z)).toReal) k
  have hint_Fγ := integrable_comp_alg1Iter hs P Fγ L x₀ Fγ k
  have hint_rhs := integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ Fγ z + γ * D) k
  have hmono : ∫ ω, (F (B (alg1Iter P Fγ L x₀ idx k ω))).toReal ∂μ ≤
      ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) + γ * D) ∂μ :=
    integral_mono hint_F hint_rhs fun ω ↦ happrox.toReal_apply_B_le _
  rw [integral_add hint_Fγ (integrable_const (γ * D)), integral_const_prob] at hmono
  linarith [theorem_alg1_convex_smooth happrox hs hR k, happrox.opt_le]

end ConvexRates

/-! ### Section 4.3: Linear convergence under `q`-growth (Theorems 7 and 8) -/

/-- Auxiliary `q`-growth constant `η = min {κBar, κBar^{2 / qBar}}` (`eq:33`). -/
noncomputable def qgrowthEta (κBar qBar : ℝ) : ℝ :=
  min κBar (κBar ^ (2 / qBar))

/-- Contraction factor `C_1` for Algorithm 1 under `q`-growth (`eq:33`). -/
noncomputable def qgrowthRate (N : ℕ) (κBar qBar Δ₀ : ℝ) : ℝ :=
  max (1 - κBar * Δ₀ ^ ((qBar - 2) / 2) / ((N : ℝ) * (1 + κBar)))
    (1 - qgrowthEta κBar qBar / ((N : ℝ) * (1 + κBar)))

lemma qgrowthEta_two (κBar : ℝ) : qgrowthEta κBar 2 = κBar := by
  simp [qgrowthEta]

lemma qgrowthRate_two (N : ℕ) (κBar Δ₀ : ℝ) :
    qgrowthRate N κBar 2 Δ₀ = 1 - κBar / ((N : ℝ) * (1 + κBar)) := by
  simp [qgrowthRate, qgrowthEta_two]

private lemma qgrowth_scaled_rpow_eq {n N : ℕ} {P : BlockPartition n N} {L : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (κBar qBar : ℝ) (w : Euc n) :
    (κBar / (2 : ℝ) ^ (qBar / 2)) * (P.weightedNorm L 1 w) ^ qBar =
      κBar * ((1 / 2 : ℝ) * P.weightedNormSq L 1 w) ^ (qBar / 2) := by
  have hv_nn : 0 ≤ (1 / 2 : ℝ) * P.weightedNormSq L 1 w :=
    mul_nonneg (by norm_num) (P.weightedNormSq_nonneg hL 1 w)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (qBar / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hnorm_rpow : (P.weightedNorm L 1 w) ^ qBar = (P.weightedNormSq L 1 w) ^ (qBar / 2) := by
    rw [← P.weightedNorm_sq hL 1 w, ← Real.rpow_natCast (P.weightedNorm L 1 w) 2,
      ← Real.rpow_mul (P.weightedNorm_nonneg L 1 w)]
    congr 1; push_cast; ring
  rw [hnorm_rpow,
    show P.weightedNormSq L 1 w = 2 * ((1 / 2 : ℝ) * P.weightedNormSq L 1 w) by ring,
    Real.mul_rpow zero_le_two hv_nn]
  field_simp [h2_pos.ne']

private lemma qgrowth_pointwise_lb_two {κBar u v : ℝ} (hκ : 0 < κBar) (hgrowth : κBar * v ≤ u) :
    (κBar / (1 + κBar)) * (v + u) ≤ u := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith

private lemma qgrowth_pointwise_lb {N : ℕ} [NeZero N] {κBar qBar Δ₀ u v : ℝ}
    (hκ : 0 < κBar) (hq1 : 1 ≤ qBar) (hq2 : qBar ≤ 2) (hv : 0 ≤ v)
    (hgrowth : κBar * v ^ (qBar / 2) ≤ u) (hΔ₀ : u + v ≤ Δ₀) :
    (1 - qgrowthRate N κBar qBar Δ₀) * (v + u) ≤ (1 / (N : ℝ)) * u := by
  have hu : 0 ≤ u := (mul_nonneg hκ.le (Real.rpow_nonneg hv _)).trans hgrowth
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1κ : 0 < 1 + κBar := by linarith
  have h1C_left : 1 - qgrowthRate N κBar qBar Δ₀ ≤
      κBar * Δ₀ ^ ((qBar - 2) / 2) / ((N : ℝ) * (1 + κBar)) := by
    unfold qgrowthRate
    linarith [le_max_left (1 - κBar * Δ₀ ^ ((qBar - 2) / 2) / ((N : ℝ) * (1 + κBar)))
      (1 - qgrowthEta κBar qBar / ((N : ℝ) * (1 + κBar)))]
  have h1C_right : 1 - qgrowthRate N κBar qBar Δ₀ ≤
      qgrowthEta κBar qBar / ((N : ℝ) * (1 + κBar)) := by
    unfold qgrowthRate
    linarith [le_max_right (1 - κBar * Δ₀ ^ ((qBar - 2) / 2) / ((N : ℝ) * (1 + κBar)))
      (1 - qgrowthEta κBar qBar / ((N : ℝ) * (1 + κBar)))]
  rcases eq_or_lt_of_le hq2 with rfl | hq_lt
  · rw [qgrowthRate_two]
    have hgv : κBar * v ≤ u := by simpa using hgrowth
    have hdiv := mul_le_mul_of_nonneg_left (qgrowth_pointwise_lb_two hκ hgv)
      (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hrew : 1 - (1 - κBar / ((N : ℝ) * (1 + κBar))) =
        (1 / (N : ℝ)) * (κBar / (1 + κBar)) := by field_simp [hN.ne', h1κ.ne']; ring
    rw [hrew, mul_assoc]; exact hdiv
  · by_cases hu1 : u ≤ 1
    · have hq_pos : 0 < qBar := by linarith
      have hexp_pos : 0 < 2 / qBar := by positivity
      have hexp_ge1 : 1 ≤ 2 / qBar := (one_le_div hq_pos).mpr hq_lt.le
      have hu_pow_le : u ^ (2 / qBar) ≤ u := by
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · simp [Real.zero_rpow hexp_pos.ne']
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hexp_ge1
      have hgv : κBar ^ (2 / qBar) * v ≤ u := by
        have hpow := Real.rpow_le_rpow (mul_nonneg hκ.le (Real.rpow_nonneg hv _)) hgrowth
          hexp_pos.le
        rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hv _), ← Real.rpow_mul hv,
          show (qBar / 2) * (2 / qBar) = 1 by field_simp [hq_pos.ne'], Real.rpow_one] at hpow
        exact hpow.trans hu_pow_le
      have hlb : (qgrowthEta κBar qBar / (1 + κBar)) * (v + u) ≤ u := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1κ]
        have h1 : qgrowthEta κBar qBar * v ≤ κBar ^ (2 / qBar) * v :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hv
        have h2 : qgrowthEta κBar qBar * u ≤ κBar * u :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hu
        linarith
      have hdiv : (qgrowthEta κBar qBar / ((N : ℝ) * (1 + κBar))) * (v + u) ≤
          (1 / (N : ℝ)) * u := by
        have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        have hrew : qgrowthEta κBar qBar / ((N : ℝ) * (1 + κBar)) =
            (1 / (N : ℝ)) * (qgrowthEta κBar qBar / (1 + κBar)) := by field_simp [hN.ne', h1κ.ne']
        rw [hrew, mul_assoc]; exact hmul
      exact (mul_le_mul_of_nonneg_right h1C_right (by linarith)).trans hdiv
    · push Not at hu1
      have hp0 : 0 < qBar / 2 := by linarith
      have hp1 : qBar / 2 ≤ 1 := by linarith
      have hu_p : u ^ (qBar / 2) ≤ u := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1.le hp1
      have hsubadd := add_rpow_le_rpow_add_rpow hu hv hp0 hp1
      have huv_pos : 0 < u + v := by linarith
      have hΔ_rpow := Real.rpow_le_rpow_of_nonpos huv_pos hΔ₀ (by linarith : (qBar - 2) / 2 ≤ 0)
      have huv_split : (u + v) * (u + v) ^ ((qBar - 2) / 2) = (u + v) ^ (qBar / 2) := by
        calc (u + v) * (u + v) ^ ((qBar - 2) / 2)
            = (u + v) ^ (1 : ℝ) * (u + v) ^ ((qBar - 2) / 2) := by rw [Real.rpow_one]
          _ = (u + v) ^ (1 + (qBar - 2) / 2) := (Real.rpow_add huv_pos _ _).symm
          _ = (u + v) ^ (qBar / 2) := by ring_nf
      have hlin_p : (u + v) * Δ₀ ^ ((qBar - 2) / 2) ≤ (u + v) ^ (qBar / 2) := by
        rw [← huv_split]; exact mul_le_mul_of_nonneg_left hΔ_rpow huv_pos.le
      have hlb : (κBar * Δ₀ ^ ((qBar - 2) / 2) / (1 + κBar)) * (v + u) ≤ u := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1κ]
        have hstep1 : κBar * Δ₀ ^ ((qBar - 2) / 2) * (v + u) ≤ κBar * (u + v) ^ (qBar / 2) := by
          rw [show κBar * Δ₀ ^ ((qBar - 2) / 2) * (v + u) =
            κBar * ((u + v) * Δ₀ ^ ((qBar - 2) / 2)) by ring]
          exact mul_le_mul_of_nonneg_left hlin_p hκ.le
        have hstep2 := mul_le_mul_of_nonneg_left hsubadd hκ.le
        have hstep3 := mul_le_mul_of_nonneg_left hu_p hκ.le
        linarith
      have hdiv : (κBar * Δ₀ ^ ((qBar - 2) / 2) / ((N : ℝ) * (1 + κBar))) * (v + u) ≤
          (1 / (N : ℝ)) * u := by
        have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        have hrew : κBar * Δ₀ ^ ((qBar - 2) / 2) / ((N : ℝ) * (1 + κBar)) =
            (1 / (N : ℝ)) * (κBar * Δ₀ ^ ((qBar - 2) / 2) / (1 + κBar)) := by
          field_simp [hN.ne', h1κ.ne']
        rw [hrew, mul_assoc]; exact hmul
      exact (mul_le_mul_of_nonneg_right h1C_left (by linarith)).trans hdiv

section QGrowthRates

variable {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
  {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
  {FγStar γ : ℝ} {B : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
  {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {x₀ : Euc n}
  {XBar : Set (Euc n)} {κBar qBar R : ℝ} {proj : Euc n → Euc n}

/-- Deterministic uniform-sampling one-step Lyapunov contraction (`eq:5`, lines 1165–1194):
for any `z : Euc n` and any `x : Euc n` with `F(x) = F^*`,
`(1/2) (1/N) ∑_i ‖x_i^+ - x‖_1^2 + (1/N) ∑_i (F_γ(x_i^+) - F^*)
  ≤ (1/2) ‖z - x‖_1^2 + (F_γ(z) - F^*) - (1/N) (F_γ(z) - F^*)`. -/
theorem alg1_qgrowth_step_sum_le (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (z : Euc n) {x : Euc n} (hx : F x = (FStar : EReal)) :
    (1 / 2 : ℝ) * (∑ i : Fin N, (1 / (N : ℝ)) * P.weightedNormSq L 1 (alg1Step P Fγ L z i - x)) +
        ∑ i : Fin N, (1 / (N : ℝ)) * (Fγ (alg1Step P Fγ L z i) - FStar) ≤
      (1 / 2 : ℝ) * P.weightedNormSq L 1 (z - x) + (Fγ z - FStar) -
        (1 / (N : ℝ)) * (Fγ z - FStar) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hblock : ∀ i : Fin N,
      (1 / 2 : ℝ) * P.weightedNormSq L 1 (alg1Step P Fγ L z i - x) +
          (Fγ (alg1Step P Fγ L z i) - FStar) ≤
        (1 / 2 : ℝ) * P.weightedNormSq L 1 (z - x) + (Fγ z - FStar) -
          ⟪P.proj i (gradient Fγ z), P.proj i (z - x)⟫ := by
    intro i
    have hLi : 0 < L i := happrox.block_lip.1 i
    let g : Euc (P.blockDim i) := P.proj i (gradient Fγ z)
    let d : Euc (P.blockDim i) := -((L i)⁻¹ • g)
    have hsub : alg1Step P Fγ L z i - x = (z - x) + P.embed i d := by
      simp only [alg1Step, d, g, map_neg, map_smul]; abel
    have hexp := P.weightedNormSq_add_embed L 1 (z - x) i d
    rw [Real.rpow_one] at hexp
    have hinner : ⟪P.proj i (z - x), d⟫ = -(L i)⁻¹ * ⟪g, P.proj i (z - x)⟫ := by
      simp only [d, inner_neg_right, inner_smul_right]; rw [real_inner_comm]; ring
    have hnorm : ‖d‖ ^ 2 = ((L i)⁻¹) ^ 2 * ‖g‖ ^ 2 := by
      rw [show ‖d‖ = (L i)⁻¹ * ‖g‖ by
        simp only [d, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLi.le)], mul_pow]
    have hnorm_id : (1 / 2 : ℝ) * P.weightedNormSq L 1 (alg1Step P Fγ L z i - x) =
        (1 / 2 : ℝ) * P.weightedNormSq L 1 (z - x) -
          ⟪g, P.proj i (z - x)⟫ + (1 / (2 * L i)) * ‖g‖ ^ 2 := by
      rw [hsub, hexp, hinner, hnorm]; field_simp [hLi.ne']; ring
    have hdec := alg1Step_descent happrox.block_lip z i
    dsimp only [g] at hnorm_id ⊢; linarith
  have hsum : ∑ i : Fin N, (1 / (N : ℝ)) *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (alg1Step P Fγ L z i - x) +
          (Fγ (alg1Step P Fγ L z i) - FStar)) ≤
      ∑ i : Fin N, (1 / (N : ℝ)) *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (z - x) + (Fγ z - FStar) -
          ⟪P.proj i (gradient Fγ z), P.proj i (z - x)⟫) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hblock i) (by positivity)
  have hlhs_eq : ∑ i : Fin N, (1 / (N : ℝ)) *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (alg1Step P Fγ L z i - x) +
          (Fγ (alg1Step P Fγ L z i) - FStar)) =
      (1 / 2 : ℝ) * (∑ i : Fin N, (1 / (N : ℝ)) *
          P.weightedNormSq L 1 (alg1Step P Fγ L z i - x)) +
        ∑ i : Fin N, (1 / (N : ℝ)) * (Fγ (alg1Step P Fγ L z i) - FStar) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hsum_inv : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by simp
  have hrhs_eq : ∑ i : Fin N, (1 / (N : ℝ)) *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (z - x) + (Fγ z - FStar) -
          ⟪P.proj i (gradient Fγ z), P.proj i (z - x)⟫) =
      (1 / 2 : ℝ) * P.weightedNormSq L 1 (z - x) + (Fγ z - FStar) -
        (1 / (N : ℝ)) * ⟪gradient Fγ z, z - x⟫ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_inv, one_mul,
      ← Finset.mul_sum, ← P.inner_eq_sum_proj]
  rw [hlhs_eq, hrhs_eq] at hsum
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun w _ ↦ (happrox.block_lip.2.1 w).hasGradientAt)).mp happrox.convex
    z (Set.mem_univ _) x (Set.mem_univ _)
  have hinner_neg : ⟪gradient Fγ z, x - z⟫ = -⟪gradient Fγ z, z - x⟫ := by
    rw [← neg_sub z x, inner_neg_right]
  have hFγx_le : Fγ x ≤ FStar := by
    have hup := happrox.upper_bound x; simp only [id_eq, hx] at hup
    exact EReal.coe_le_coe_iff.mp hup
  have hgrad_lb : Fγ z - FStar ≤ ⟪gradient Fγ z, z - x⟫ := by rw [hinner_neg] at htan; linarith
  linarith [mul_le_mul_of_nonneg_left hgrad_lb (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]

/-- Expected one-step Lyapunov contraction (`eq:5`) using `‖·‖_1`-weighted projections `proj` onto
`erealMinimizers F`. -/
theorem alg1_qgrowth_lyapunov_step_le (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx (k + 1) ω - proj (alg1Iter P Fγ L x₀ idx (k + 1) ω)) ∂μ +
        ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx (k + 1) ω) - FStar) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) ∂μ -
        (1 / (N : ℝ)) * ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) ∂μ := by
  have hprob_pos : ∀ j : Fin N, 0 < coordProb L 0 j := coordProb_pos happrox.block_lip.1 0
  let φ : Euc n → ℝ := fun z ↦ (1 / 2 : ℝ) * P.weightedNormSq L 1 (z - proj z) + (Fγ z - FStar)
  have hint_dist : ∀ j, Integrable
      (fun ω ↦ P.weightedNormSq L 1
        (alg1Iter P Fγ L x₀ idx j ω - proj (alg1Iter P Fγ L x₀ idx j ω))) μ := fun j ↦
    integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ P.weightedNormSq L 1 (z - proj z)) j
  have hint_gap : ∀ j, Integrable (fun ω ↦ Fγ (alg1Iter P Fγ L x₀ idx j ω) - FStar) μ := fun j ↦
    integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ Fγ z - FStar) j
  have hφ_int : ∀ j, ∫ ω, φ (alg1Iter P Fγ L x₀ idx j ω) ∂μ =
      (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx j ω - proj (alg1Iter P Fγ L x₀ idx j ω)) ∂μ +
        ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx j ω) - FStar) ∂μ := fun j ↦ by
    dsimp only [φ]
    rw [integral_add ((hint_dist j).const_mul (1 / 2)) (hint_gap j), integral_const_mul]
  rw [← hφ_int (k + 1), ← hφ_int k]
  have hsucc : ∫ ω, φ (alg1Iter P Fγ L x₀ idx (k + 1) ω) ∂μ =
      ∫ ω, (∑ i : Fin N, coordProb L 0 i *
        φ (alg1Step P Fγ L (alg1Iter P Fγ L x₀ idx k ω) i)) ∂μ :=
    integral_comp_randIterate_succ hs (alg1Step P Fγ L) x₀ φ k
  have hpt : ∀ ω : Ω,
      ∑ i : Fin N, coordProb L 0 i * φ (alg1Step P Fγ L (alg1Iter P Fγ L x₀ idx k ω) i) ≤
        φ (alg1Iter P Fγ L x₀ idx k ω) -
          (1 / (N : ℝ)) * (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) := by
    intro ω
    let z := alg1Iter P Fγ L x₀ idx k ω
    have hproj_z := hproj z (hXBar k ω)
    have hstep_mem : ∀ i : Fin N, alg1Step P Fγ L z i ∈ XBar := fun i ↦
      forall_step_randIterate_of_forall_succ hs hprob_pos (hXBar (k + 1)) ω i
    have hproj_le : ∀ i : Fin N,
        P.weightedNormSq L 1 (alg1Step P Fγ L z i - proj (alg1Step P Fγ L z i)) ≤
          P.weightedNormSq L 1 (alg1Step P Fγ L z i - proj z) := fun i ↦
      (hproj _ (hstep_mem i)).1.2 (proj z) hproj_z.1.1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hsum_le : ∑ i : Fin N, coordProb L 0 i * φ (alg1Step P Fγ L z i) ≤
        (1 / 2 : ℝ) * (∑ i : Fin N, (1 / (N : ℝ)) *
            P.weightedNormSq L 1 (alg1Step P Fγ L z i - proj z)) +
          ∑ i : Fin N, (1 / (N : ℝ)) * (Fγ (alg1Step P Fγ L z i) - FStar) := by
      simp_rw [coordProb_zero, φ, mul_add, Finset.sum_add_distrib]
      gcongr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      linarith [mul_le_mul_of_nonneg_left (hproj_le i) (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    exact hsum_le.trans (alg1_qgrowth_step_sum_le happrox z hproj_z.2)
  have hint_lhs := integrable_comp_alg1Iter hs P Fγ L x₀
    (fun z ↦ ∑ i : Fin N, coordProb L 0 i * φ (alg1Step P Fγ L z i)) k
  have hint_φ := integrable_comp_alg1Iter hs P Fγ L x₀ φ k
  have hint_rhs := integrable_comp_alg1Iter hs P Fγ L x₀
    (fun z ↦ φ z - (1 / (N : ℝ)) * (Fγ z - FStar)) k
  have hmono : ∫ ω, (∑ i : Fin N, coordProb L 0 i *
        φ (alg1Step P Fγ L (alg1Iter P Fγ L x₀ idx k ω) i)) ∂μ ≤
      ∫ ω, (φ (alg1Iter P Fγ L x₀ idx k ω) -
        (1 / (N : ℝ)) * (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar)) ∂μ :=
    integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub hint_φ ((hint_gap k).const_mul _), integral_const_mul] at hmono
  linarith

private lemma alg1_qgrowth_lyapunov_unroll {rate : ℝ}
    (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasWeightedSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (hpt_rate : ∀ j ω, (1 - rate) *
      ((1 / 2 : ℝ) * P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx j ω - proj (alg1Iter P Fγ L x₀ idx j ω)) +
        (Fγ (alg1Iter P Fγ L x₀ idx j ω) - FStar)) ≤
      (1 / (N : ℝ)) * (Fγ (alg1Iter P Fγ L x₀ idx j ω) - FStar))
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) ∂μ ≤
      rate ^ k * ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar)) := by
  have := hs.isProb
  let W : ℕ → ℝ := fun j ↦
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
        (alg1Iter P Fγ L x₀ idx j ω - proj (alg1Iter P Fγ L x₀ idx j ω)) ∂μ +
      ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx j ω) - FStar) ∂μ
  have hW_nn : ∀ j ≥ 0, 0 ≤ W j := fun j _ ↦ by
    have h1 : 0 ≤ ∫ ω, P.weightedNormSq L 1
        (alg1Iter P Fγ L x₀ idx j ω - proj (alg1Iter P Fγ L x₀ idx j ω)) ∂μ :=
      integral_nonneg fun ω ↦ P.weightedNormSq_nonneg happrox.block_lip.1 1 _
    have h2 : 0 ≤ ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx j ω) - FStar) ∂μ :=
      integral_nonneg fun ω ↦ by
        have hq_pt := hq.2.2 _ (hXBar j ω) _ (hproj _ (hXBar j ω)).1
        exact (mul_nonneg (div_nonneg hq.1.le (Real.rpow_nonneg zero_le_two _))
          (Real.rpow_nonneg (P.weightedNorm_nonneg L 1 _) _)).trans hq_pt
    dsimp only [W]; linarith
  have hstep : ∀ j ≥ 0, (1 - rate) * W j ≤ W j - W (j + 1) := by
    intro j _
    have hlyap := alg1_qgrowth_lyapunov_step_le happrox hs hXBar hproj j
    have hint_dist := integrable_comp_alg1Iter hs P Fγ L x₀
      (fun z ↦ P.weightedNormSq L 1 (z - proj z)) j
    have hint_gap := integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ Fγ z - FStar) j
    have hint_lhs := integrable_comp_alg1Iter hs P Fγ L x₀
      (fun z ↦ (1 - rate) * ((1 / 2 : ℝ) * P.weightedNormSq L 1 (z - proj z) + (Fγ z - FStar))) j
    have hint_rhs := integrable_comp_alg1Iter hs P Fγ L x₀
      (fun z ↦ (1 / (N : ℝ)) * (Fγ z - FStar)) j
    have hint_lb := integral_mono hint_lhs hint_rhs (hpt_rate j)
    rw [integral_const_mul, integral_add (hint_dist.const_mul (1 / 2)) hint_gap,
      integral_const_mul, integral_const_mul] at hint_lb
    dsimp only [W] at hlyap ⊢; linarith
  have hlin := Optimization.linear_descent_le_pow hW_nn hstep (Nat.zero_le k)
  simp only [Nat.sub_zero, sub_sub_cancel] at hlin
  have hW0 : W 0 = (1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar) := by
    simp only [W, alg1Iter_zero, integral_const_prob]
  rw [hW0] at hlin
  exact hlin

omit [NeZero N] in
private lemma integral_orig_gap_le_smooth_gap {C : Euc n → Euc n} {prob : Fin N → ℝ}
    (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hs : IsCoordSampler μ idx prob) (x₀ : Euc n) (k : ℕ) :
    ∫ ω, ((F (B (alg1Iter P Fγ L x₀ idx k ω))).toReal - FStar) ∂μ ≤
      (∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) ∂μ) + γ * D := by
  have := hs.isProb
  have hint_F := integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ (F (B z)).toReal - FStar) k
  have hint_Fγ := integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ Fγ z - FStar) k
  have hint_rhs := integrable_comp_alg1Iter hs P Fγ L x₀ (fun z ↦ (Fγ z - FStar) + γ * D) k
  have hmono : ∫ ω, ((F (B (alg1Iter P Fγ L x₀ idx k ω))).toReal - FStar) ∂μ ≤
      ∫ ω, ((Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) + γ * D) ∂μ :=
    integral_mono hint_F hint_rhs fun ω ↦ by
      linarith [happrox.toReal_apply_B_le (alg1Iter P Fγ L x₀ idx k ω)]
  rw [integral_add hint_Fγ (integrable_const (γ * D)), integral_const_prob] at hmono
  exact hmono

/-- Theorem 7 (`theo:qdif2`), quadratic-growth case (`qBar = 2`): linear convergence of Algorithm 1
under uniform sampling without requiring an auxiliary radius bound `R`. -/
theorem theorem_alg1_qgrowth_smooth_two (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasWeightedSmoothQGrowthOn P L F FStar Fγ XBar κBar 2)
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) ∂μ ≤
      (1 - κBar / ((N : ℝ) * (1 + κBar))) ^ k *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar)) := by
  refine alg1_qgrowth_lyapunov_unroll happrox hs hq hXBar hproj (fun j ω ↦ ?_) k
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1κ : 0 < 1 + κBar := by linarith [hq.1]
  have hq_pt := hq.2.2 _ (hXBar j ω) _ (hproj _ (hXBar j ω)).1
  rw [qgrowth_scaled_rpow_eq happrox.block_lip.1 κBar 2,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hq_pt
  have hdiv := mul_le_mul_of_nonneg_left (qgrowth_pointwise_lb_two hq.1 hq_pt)
    (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  have hrew : 1 - (1 - κBar / ((N : ℝ) * (1 + κBar))) =
      (1 / (N : ℝ)) * (κBar / (1 + κBar)) := by field_simp [hN.ne', h1κ.ne']; ring
  rw [hrew, mul_assoc]; exact hdiv

/-- Theorem 8 (`theo:qdif2F`), quadratic-growth case (`qBar = 2`), repaired with `‖·‖_1`-weighted
projections and matching `1/2` factor. -/
theorem theorem_alg1_qgrowth_orig_two (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasWeightedSmoothQGrowthOn P L F FStar Fγ XBar κBar 2)
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, ((F (B (alg1Iter P Fγ L x₀ idx k ω))).toReal - FStar) ∂μ ≤
      (1 - κBar / ((N : ℝ) * (1 + κBar))) ^ k *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar)) + γ * D := by
  linarith [integral_orig_gap_le_smooth_gap happrox hs x₀ k,
    theorem_alg1_qgrowth_smooth_two happrox hs hq hXBar hproj k]

/-- Theorem 7 (`theo:qdif2`, repaired with `‖·‖_1`-weighted projections): linear convergence of
Algorithm 1 for `F_γ` under uniform sampling and `q`-growth with `qBar ∈ [1, 2]`. -/
theorem theorem_alg1_qgrowth_smooth (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasWeightedSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (hR : ∀ k ω, (1 / 2 : ℝ) * P.weightedNormSq L 1
      (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ≤ R)
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) ∂μ ≤
      qgrowthRate N κBar qBar (Fγ x₀ - FStar + R) ^ k *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar)) := by
  refine alg1_qgrowth_lyapunov_unroll happrox hs hq hXBar hproj (fun j ω ↦ ?_) k
  have hq_pt := hq.2.2 _ (hXBar j ω) _ (hproj _ (hXBar j ω)).1
  rw [qgrowth_scaled_rpow_eq happrox.block_lip.1 κBar qBar] at hq_pt
  have hv_nn : 0 ≤ (1 / 2 : ℝ) * P.weightedNormSq L 1
      (alg1Iter P Fγ L x₀ idx j ω - proj (alg1Iter P Fγ L x₀ idx j ω)) :=
    mul_nonneg (by norm_num) (P.weightedNormSq_nonneg happrox.block_lip.1 1 _)
  have hle_Δ₀ : (Fγ (alg1Iter P Fγ L x₀ idx j ω) - FStar) +
      (1 / 2 : ℝ) * P.weightedNormSq L 1
        (alg1Iter P Fγ L x₀ idx j ω - proj (alg1Iter P Fγ L x₀ idx j ω)) ≤
      Fγ x₀ - FStar + R := by
    linarith [alg1Iter_le_init happrox.block_lip x₀ idx j ω, hR j ω]
  exact qgrowth_pointwise_lb hq.1 hq.2.1.1 hq.2.1.2 hv_nn hq_pt hle_Δ₀

/-- Theorem 8 (`theo:qdif2F`, repaired with `‖·‖_1`-weighted projections and matching `1/2` factor):
linear convergence of Algorithm 1 for the original objective `F` under `q`-growth. -/
theorem theorem_alg1_qgrowth_orig (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasWeightedSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (hR : ∀ k ω, (1 / 2 : ℝ) * P.weightedNormSq L 1
      (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ≤ R)
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, ((F (B (alg1Iter P Fγ L x₀ idx k ω))).toReal - FStar) ∂μ ≤
      qgrowthRate N κBar qBar (Fγ x₀ - FStar + R) ^ k *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar)) + γ * D := by
  linarith [integral_orig_gap_le_smooth_gap happrox hs x₀ k,
    theorem_alg1_qgrowth_smooth happrox hs hq hXBar hproj hR k]

/-- Corollary of Theorem 7 (`theo:qdif2`) accepting Assumption 3 (`HasSmoothQGrowthOn`) with
Euclidean projections, transferred automatically to `‖·‖_1`-weighted projections via
`HasSmoothQGrowthOn.toWeighted`. -/
theorem theorem_alg1_qgrowth_smooth_of_eucl
    (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hEucl : ∀ z ∈ XBar, ∃ zE, IsEuclProj (erealMinimizers F) z zE)
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (hR : ∀ k ω, (1 / 2 : ℝ) * P.weightedNormSq L 1
      (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ≤ R)
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx k ω) - FStar) ∂μ ≤
      qgrowthRate N κBar qBar (Fγ x₀ - FStar + R) ^ k *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar)) :=
  theorem_alg1_qgrowth_smooth happrox hs (hq.toWeighted hEucl) hXBar hproj hR k

/-- Corollary of Theorem 8 (`theo:qdif2F`) accepting Assumption 3 (`HasSmoothQGrowthOn`) with
Euclidean projections, transferred automatically to `‖·‖_1`-weighted projections via
`HasSmoothQGrowthOn.toWeighted`. -/
theorem theorem_alg1_qgrowth_orig_of_eucl
    (happrox : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hEucl : ∀ z ∈ XBar, ∃ zE, IsEuclProj (erealMinimizers F) z zE)
    (hXBar : ∀ k ω, alg1Iter P Fγ L x₀ idx k ω ∈ XBar)
    (hproj : ∀ z ∈ XBar, IsWeightedProj P L (erealMinimizers F) z (proj z) ∧
      F (proj z) = (FStar : EReal))
    (hR : ∀ k ω, (1 / 2 : ℝ) * P.weightedNormSq L 1
      (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ≤ R)
    (k : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
          (alg1Iter P Fγ L x₀ idx k ω - proj (alg1Iter P Fγ L x₀ idx k ω)) ∂μ +
        ∫ ω, ((F (B (alg1Iter P Fγ L x₀ idx k ω))).toReal - FStar) ∂μ ≤
      qgrowthRate N κBar qBar (Fγ x₀ - FStar + R) ^ k *
        ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - proj x₀) + (Fγ x₀ - FStar)) + γ * D :=
  theorem_alg1_qgrowth_orig happrox hs (hq.toWeighted hEucl) hXBar hproj hR k

end QGrowthRates

/-- Nesterov-smoothing two-regime persistence remark (Section 4.3, lines 1315–1320):
when `B = id` and `F_γ(x_{kHat}(ω)) - F^* < γ D`, monotonicity of Algorithm 1 yields
`F(x_k(ω)) - F^* < 2 γ D` for all `k ≥ kHat`. -/
theorem alg1_nesterov_small_gap_lt {Ω : Type*} {n N : ℕ} {P : BlockPartition n N}
    {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ} {FγStar γ : ℝ}
    {C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {x₀ : Euc n} {idx : ℕ → Ω → Fin N} {kHat k : ℕ} {ω : Ω}
    (happrox : IsSmoothApprox P F FStar Fγ FγStar γ id C D L)
    (hsmall : Fγ (alg1Iter P Fγ L x₀ idx kHat ω) - FStar < γ * D) (hk : kHat ≤ k) :
    (F (alg1Iter P Fγ L x₀ idx k ω)).toReal - FStar < 2 * γ * D := by
  have h1 := happrox.toReal_apply_B_le (alg1Iter P Fγ L x₀ idx k ω)
  have h2 := alg1Iter_antitone happrox.block_lip x₀ idx ω hk
  simp only [id_eq] at h1
  linarith

end Papers.arxiv_2401_04640
