module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.SubsolutionMaximal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete De Giorgi-Grigor'yan Iteration and Mean Value Inequality on Graphs

This module formalizes Subsections 3.2 and 3.3 of Christian Rose, *Gaussian upper heat kernel
bounds and Faber-Krahn inequalities on graphs* (`arXiv:2410.11715v2`), establishing the discrete
elementary pointwise estimate at a single vertex, the relative Faber-Krahn De Giorgi iteration
step on concentric intrinsic balls, and the $\ell^2$-mean value inequality for non-negative heat
subsolutions on locally finite weighted graphs, under standard Lean axioms.

## Main declarations

- **Subsection 3.2 (De Giorgi elementary steps)**:
  `Papers.arxiv_2410_11715.elementary_point_estimate`,
  `Papers.arxiv_2410_11715.de_giorgi_elementary_step`.
- **Subsection 3.3 (Iteration and mean value inequality)**:
  `Papers.arxiv_2410_11715.mvConst`,
  `Papers.arxiv_2410_11715.mvConst_pos`,
  `Papers.arxiv_2410_11715.mean_value_inequality_half`,
  `Papers.arxiv_2410_11715.mean_value_inequality`,
  `Papers.arxiv_2410_11715.mean_value_inequality_Icc`,
  `Papers.arxiv_2410_11715.exists_mean_value_inequality`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v2`), Subsections 3.2
and 3.3 (`main.tex:1028–1508`, and
`\label{thm:mv}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Subsection 3.2: De Giorgi Elementary Pointwise and Iteration Steps -/

section DeGiorgiElementarySteps

variable {X : Type*}

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cutoff_eq_zero_of_notMem_combInterior {B : Finset X} {b : X → X → ℝ} {φ : X → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {x : X} (hx : x ∉ combInterior b (B : Set X)) : φ x = 0 :=
  le_antisymm (by simpa [Set.indicator_of_notMem hx] using hφB x) (hφ0 x)

private lemma tsum_cutoff_prod_grad_eq_sum {B : Finset X} {b : X → X → ℝ} (hb : IsGraphWeight b)
    {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x) (c : ℝ) (f : X → ℝ) :
    (∑' p : X × X, b p.1 p.2 * (c * φ p.1 * f p.1 - c * φ p.2 * f p.2) ^ 2) =
      ∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x * f x - c * φ y * f y) ^ 2 := by
  rw [tsum_eq_sum (s := B ×ˢ B), Finset.sum_product]
  intro p hp
  by_cases hbp : b p.1 p.2 = 0
  · simp [hbp]
  · have h01 : φ p.1 = 0 := cutoff_eq_zero_of_notMem_combInterior hφ0 hφB fun hx ↦
      hbp (hx.2 p.2 fun hyB ↦ hp (Finset.mem_product.mpr ⟨hx.1, hyB⟩))
    have h02 : φ p.2 = 0 := cutoff_eq_zero_of_notMem_combInterior hφ0 hφB fun hy ↦ by
      rw [hb.symm p.1 p.2] at hbp
      exact hbp (hy.2 p.1 fun hxB ↦ hp (Finset.mem_product.mpr ⟨hxB, hy.1⟩))
    simp [h01, h02]

private lemma le_of_forall_nat_le_add_div {A B C : ℝ}
    (h : ∀ k : ℕ, A ≤ B + C / ((k : ℝ) + 1)) : A ≤ B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (A - B))
  have hk1 : C / (A - B) < (k : ℝ) + 1 := by linarith
  have hdiv : C / ((k : ℝ) + 1) < A - B := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hlt)).mp hk1
  linarith [h k]

private lemma intrinsicNeighborhood_ball_subset {ρ : X → X → ℝ} (hρ : IsPseudometric ρ)
    (o : X) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (R : ℝ) :
    intrinsicNeighborhood ρ (intrinsicBall ρ o r₀) R ⊆ intrinsicBall ρ o (r₀ + R) := by
  intro x hx
  rw [mem_intrinsicNeighborhood] at hx
  rw [mem_intrinsicBall]
  have hle : ρ o x - r₀ ≤ infDistToSet ρ x (intrinsicBall ρ o r₀) := by
    rw [infDistToSet_def]
    refine le_csInf ⟨ρ x o, o, self_mem_intrinsicBall hρ o hr₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_intrinsicBall] at ha
    linarith [hρ.triangle o a x, hρ.symm a x]
  linarith

private lemma intrinsicCutoff_ball_spec {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_in r_out R : ℝ} (hr_in : 0 ≤ r_in)
    (hR : 0 < R) (hsub : r_in + R + jumpSize b ρ ≤ r_out) :
    let φ := intrinsicCutoff ρ (intrinsicBall ρ o r_in) R
    (∀ x, 0 ≤ φ x) ∧
    (∀ x, φ x ≤ Set.indicator (combInterior b (ballFinset hG o r_out : Set X)) 1 x) ∧
    (∀ x ∈ intrinsicBall ρ o r_in, φ x = 1) ∧
    setSup (pointwiseGradSq b m φ) Set.univ ≤ 1 / R ^ 2 := by
  intro φ
  have hne : (intrinsicBall ρ o r_in).Nonempty :=
    ⟨o, self_mem_intrinsicBall hG.isPseudometric o hr_in⟩
  have hcomb : intrinsicNeighborhood ρ (intrinsicBall ρ o r_in) R ⊆
      combInterior b (ballFinset hG o r_out : Set X) := by
    rw [coe_ballFinset]
    refine intrinsicNeighborhood_subset_combInterior hG hne ?_
    exact (intrinsicNeighborhood_ball_subset hG.isPseudometric o hr_in
      (R + jumpSize b ρ)).trans (intrinsicBall_mono (by linarith))
  have hφ0 : ∀ x, 0 ≤ φ x := intrinsicCutoff_nonneg ρ _ R
  have hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (ballFinset hG o r_out : Set X)) 1 x :=
    fun x ↦ (intrinsicCutoff_le_indicator_intrinsicNeighborhood hG.isPseudometric _ hR x).trans
      (Set.indicator_le_indicator_of_subset hcomb (fun _ ↦ zero_le_one) x)
  refine ⟨hφ0, hφB, fun x hx ↦ intrinsicCutoff_eq_one_of_mem hG.isPseudometric R hx, ?_⟩
  rw [setSup_def]
  refine csSup_le ⟨|pointwiseGradSq b m φ o|, ⟨o, trivial, rfl⟩⟩ ?_
  rintro _ ⟨z, _, rfl⟩
  dsimp only
  rw [abs_of_nonneg (pointwiseGradSq_nonneg hG.hb hG.hm.nonneg φ z)]
  exact pointwiseGradSq_intrinsicCutoff_le hG.hb hG.hm hG.hintr hne hR z

private lemma posPart_L2_at_t_le {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_in r_out R t₁ t₂ t T : ℝ} (ε : ℝ)
    (hr_in : 0 ≤ r_in) (hR : 0 < R) (hsub : r_in + R + jumpSize b ρ ≤ r_out)
    (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ t) (htT : t ≤ T)
    {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m t₁ T (intrinsicBall ρ o r_out) u) :
    ∑ x ∈ ballFinset hG o r_in, m x * (max (u t x - ε) 0) ^ 2 ≤
      (2 / (t₂ - t₁) + 1 / R ^ 2) *
        ∫ s in t₁..t, ∑ x ∈ ballFinset hG o r_out, m x * (max (u s x - ε) 0) ^ 2 := by
  obtain ⟨hφ0, hφB, hφ_one, hφ_grad⟩ := intrinsicCutoff_ball_spec hG o hr_in hR hsub
  let φ := intrinsicCutoff ρ (intrinsicBall ρ o r_in) R
  have hu_B : IsHeatSubsolutionOn b m t₁ T (ballFinset hG o r_out : Set X) u := by
    rwa [coe_ballFinset]
  have hsub_fin : ballFinset hG o r_in ⊆ ballFinset hG o r_out :=
    ballFinset_mono hG o (by linarith [jumpSize_nonneg b ρ])
  refine le_of_forall_nat_le_add_div
    (C := ∑ x ∈ ballFinset hG o r_in, m x * max (u t x - ε) 0) fun k ↦ ?_
  obtain ⟨hFk_reg, hFk_conv, hFk_0, hFk_nn, hFk_le1, _⟩ := posPartApprox_spec k
  have hcac := caccioppoli_energy_estimate hG.hb hG.hfin hG.hm (ballFinset hG o r_out) ht₁₂ ht₂ htT
    hφ0 hφB hu_B hFk_reg hFk_conv hFk_0 hFk_nn hFk_le1 ε
  dsimp only at hcac
  have hχt : timeCutoff t₁ t₂ t = 1 := timeCutoff_of_ge ht₁₂ ht₂
  have hsum_le : ∑ x ∈ ballFinset hG o r_in, m x * (posPartApprox k (u t x - ε)) ^ 2 ≤
      ∑ x ∈ ballFinset hG o r_out,
        m x * (timeCutoff t₁ t₂ t * φ x * posPartApprox k (u t x - ε)) ^ 2 := by
    have heq : ∑ x ∈ ballFinset hG o r_in, m x * (posPartApprox k (u t x - ε)) ^ 2 =
        ∑ x ∈ ballFinset hG o r_in,
          m x * (timeCutoff t₁ t₂ t * φ x * posPartApprox k (u t x - ε)) ^ 2 :=
      Finset.sum_congr rfl fun x hx ↦ by
        dsimp only [φ]
        rw [hχt, hφ_one x ((mem_ballFinset hG).mp hx), one_mul, one_mul]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun x _ _ ↦
      mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
  have hE_nn : 0 ≤ ∫ s in t₁..t, ∑' p : X × X, b p.1 p.2 *
      (timeCutoff t₁ t₂ s * φ p.1 * posPartApprox k (u s p.1 - ε) -
        timeCutoff t₁ t₂ s * φ p.2 * posPartApprox k (u s p.2 - ε)) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (ht₁₂.le.trans ht₂) fun _ ↦
      tsum_nonneg fun p ↦ mul_nonneg (hG.hb.nonneg p.1 p.2) (sq_nonneg _)
  have hint_nn : 0 ≤ ∫ s in t₁..t, ∑ x ∈ ballFinset hG o r_out, m x * (max (u s x - ε) 0) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (ht₁₂.le.trans ht₂) fun _ ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
  have hcoeff : 1 ^ 2 * (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) ≤
      2 / (t₂ - t₁) + 1 / R ^ 2 := by
    have hfg : setSup (pointwiseGradSq b m φ) Set.univ ≤ 1 / R ^ 2 := hφ_grad
    linarith
  have hk_le : ∑ x ∈ ballFinset hG o r_in, m x * (posPartApprox k (u t x - ε)) ^ 2 ≤
      (2 / (t₂ - t₁) + 1 / R ^ 2) *
        ∫ s in t₁..t, ∑ x ∈ ballFinset hG o r_out, m x * (max (u s x - ε) 0) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hint_nn
    linarith
  have hgap : ∑ x ∈ ballFinset hG o r_in, m x * (max (u t x - ε) 0) ^ 2 -
      ∑ x ∈ ballFinset hG o r_in, m x * (posPartApprox k (u t x - ε)) ^ 2 ≤
      (∑ x ∈ ballFinset hG o r_in, m x * max (u t x - ε) 0) / ((k : ℝ) + 1) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hg := mul_le_mul_of_nonneg_left (sq_posPart_sub_posPartApprox_le k (u t x - ε))
      (hG.hm.nonneg x)
    linarith [show m x * (max (u t x - ε) 0 / ((k : ℝ) + 1)) =
      (m x * max (u t x - ε) 0) / ((k : ℝ) + 1) by ring]
  linarith

/-- **Discrete Elementary Pointwise Estimate**: if $r_1 - r_2 > S$, $b_1 \le b_2$, $t_1 < T$, and
$u$ is a heat subsolution on $[t_1, T] \times B_o(r_1)$, then
$m(o)(u_T(o) - b_2)_+^2 \le 2^8 \bigl(\frac{1}{T - t_1} + \frac{1}{(r_1 - r_2 - S)^2}\bigr)
\int_{t_1}^T \sum_{x \in B_o(r_1)} m(x)(u_s(x) - b_1)_+^2\,\mathrm{d}s$. -/
theorem elementary_point_estimate {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {b₁ b₂ r₁ r₂ t₁ T : ℝ}
    (hb₁₂ : b₁ ≤ b₂) (hr₂ : 0 ≤ r₂) (hr : r₂ + jumpSize b ρ < r₁) (ht₁ : t₁ < T)
    {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m t₁ T (intrinsicBall ρ o r₁) u) :
    m o * (max (u T o - b₂) 0) ^ 2 ≤
      2 ^ 8 * (1 / (T - t₁) + 1 / (r₁ - r₂ - jumpSize b ρ) ^ 2) *
        ∫ s in t₁..T, ∑ x ∈ ballFinset hG o r₁, m x * (max (u s x - b₁) 0) ^ 2 := by
  let R := r₁ - r₂ - jumpSize b ρ
  have hR : 0 < R := by dsimp [R]; linarith
  have hL2 := posPart_L2_at_t_le hG o b₁ hr₂ hR (by dsimp [R]; linarith) ht₁ le_rfl le_rfl hu
  have ho_mem : o ∈ ballFinset hG o r₂ := self_mem_ballFinset hG o hr₂
  have hmono_b : (max (u T o - b₂) 0) ^ 2 ≤ (max (u T o - b₁) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2
  have ho_le : m o * (max (u T o - b₁) 0) ^ 2 ≤
      ∑ x ∈ ballFinset hG o r₂, m x * (max (u T x - b₁) 0) ^ 2 :=
    Finset.single_le_sum (f := fun x ↦ m x * (max (u T x - b₁) 0) ^ 2)
      (fun x _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)) ho_mem
  have ha₁_nn : 0 ≤ ∫ s in t₁..T, ∑ x ∈ ballFinset hG o r₁, m x * (max (u s x - b₁) 0) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht₁.le fun _ ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
  have ht_pos : 0 < 1 / (T - t₁) := div_pos zero_lt_one (sub_pos.mpr ht₁)
  have hR_pos : 0 < 1 / R ^ 2 := div_pos zero_lt_one (sq_pos_of_pos hR)
  calc m o * (max (u T o - b₂) 0) ^ 2
      ≤ m o * (max (u T o - b₁) 0) ^ 2 := mul_le_mul_of_nonneg_left hmono_b (hG.hm.nonneg o)
    _ ≤ (2 / (T - t₁) + 1 / R ^ 2) *
          ∫ s in t₁..T, ∑ x ∈ ballFinset hG o r₁, m x * (max (u s x - b₁) 0) ^ 2 :=
          ho_le.trans hL2
    _ ≤ 2 ^ 8 * (1 / (T - t₁) + 1 / R ^ 2) *
          ∫ s in t₁..T, ∑ x ∈ ballFinset hG o r₁, m x * (max (u s x - b₁) 0) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ ha₁_nn
          have h2 : 2 / (T - t₁) = 2 * (1 / (T - t₁)) := by ring
          have h28 : (2 : ℝ) ^ 8 = 256 := by norm_num
          rw [h2, h28]; linarith

/-- **Discrete De Giorgi-Grigor'yan Elementary Step**: if $r_1 - r_2 > 4 S$, $b_1 < b_2$,
$t_1 < t_2 \le T$, and $\lambda(U) \ge a \, m(U)^{-2 / n}$ for all nonempty
$U \subseteq B_o(r_1)$, then $a_2 \le \frac{2^{28 / n}}{a (b_2 - b_1)^{4 / n}}
\bigl(\frac{1}{t_2 - t_1} + \frac{1}{(r_1 - r_2 - 4 S)^2}\bigr)^{1 + 2 / n} a_1^{1 + 2 / n}$. -/
theorem de_giorgi_elementary_step {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {b₁ b₂ r₁ r₂ t₁ t₂ T a n : ℝ}
    (hb₁₂ : b₁ < b₂) (hr₂ : 0 ≤ r₂) (hr : r₂ + 4 * jumpSize b ρ < r₁)
    (ht₁₂ : t₁ < t₂) (ht₂T : t₂ ≤ T) (ha : 0 < a) (hn : 0 < n)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ o r₁ →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U)
    {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m t₁ T (intrinsicBall ρ o r₁) u) :
    (∫ s in t₂..T, ∑ x ∈ ballFinset hG o r₂, m x * (max (u s x - b₂) 0) ^ 2) ≤
      (2 ^ (28 / n) / (a * (b₂ - b₁) ^ (4 / n))) *
        (1 / (t₂ - t₁) + 1 / (r₁ - r₂ - 4 * jumpSize b ρ) ^ 2) ^ (1 + 2 / n) *
        (∫ s in t₁..T, ∑ x ∈ ballFinset hG o r₁, m x * (max (u s x - b₁) 0) ^ 2) ^
          (1 + 2 / n) := by
  classical
  let S := jumpSize b ρ
  have hS : 0 ≤ S := jumpSize_nonneg b ρ
  let r := r₁ - r₂
  have hr4 : 0 < r - 4 * S := by dsimp [r, S]; linarith
  let rU := r₂ + (3 / 4) * r
  have hrU : 0 ≤ rU := by dsimp [rU, r]; linarith
  let U : Set X := intrinsicBall ρ o rU
  have hU_sub_B₁ : U ⊆ intrinsicBall ρ o r₁ := intrinsicBall_mono (by dsimp [rU, r]; linarith)
  let B₁_fin := ballFinset hG o r₁
  let B₂_fin := ballFinset hG o r₂
  let U_fin := ballFinset hG o rU
  have hu_B₁ : IsHeatSubsolutionOn b m t₁ T (B₁_fin : Set X) u := by rwa [coe_ballFinset]
  let a₁ := ∫ s in t₁..T, ∑ x ∈ B₁_fin, m x * (max (u s x - b₁) 0) ^ 2
  have ha₁_nn : 0 ≤ a₁ := intervalIntegral.integral_nonneg_of_forall (ht₁₂.le.trans ht₂T) fun _ ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
  let P := 1 / (t₂ - t₁) + 1 / (r - 4 * S) ^ 2
  have hP_pos : 0 < P := add_pos (div_pos zero_lt_one (sub_pos.mpr ht₁₂))
    (div_pos zero_lt_one (sq_pos_of_pos hr4))
  have hU_cont : ∀ ε : ℝ, ContinuousOn (fun s ↦ ∑ x ∈ B₁_fin, m x * (max (u s x - ε) 0) ^ 2)
      (Set.Icc t₁ T) := fun ε ↦ continuousOn_finset_sum B₁_fin fun x _ ↦
    continuousOn_const.mul (((hu.1 x).sub continuousOn_const).sup continuousOn_const |>.pow 2)
  let ξ := (b₁ + b₂) / 2
  let R₂_cut := (1 / 4) * r - S
  have hR₂_cut : 0 < R₂_cut := by dsimp [R₂_cut, r, S]; linarith
  have hU_level_bd : ∀ s ∈ Set.Icc t₂ T,
      ∑ x ∈ U_fin, m x * (max (u s x - ξ) 0) ^ 2 ≤ 16 * P * a₁ := fun s hs ↦ by
    have hL2 := posPart_L2_at_t_le hG o ξ hrU hR₂_cut (by dsimp [rU, R₂_cut, r, S]; linarith)
      ht₁₂ hs.1 hs.2 hu
    have hint_le_a₁ : (∫ τ in t₁..s, ∑ x ∈ B₁_fin, m x * (max (u τ x - ξ) 0) ^ 2) ≤ a₁ := by
      have hsub_int : (∫ τ in t₁..s, ∑ x ∈ B₁_fin, m x * (max (u τ x - ξ) 0) ^ 2) ≤
          ∫ τ in t₁..s, ∑ x ∈ B₁_fin, m x * (max (u τ x - b₁) 0) ^ 2 :=
        intervalIntegral.integral_mono_on (ht₁₂.le.trans hs.1)
          (((hU_cont ξ).mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc
            (ht₁₂.le.trans hs.1))
          (((hU_cont b₁).mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc
            (ht₁₂.le.trans hs.1)) fun τ _ ↦ Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by dsimp [ξ]; linarith)) 2)
              (hG.hm.nonneg x)
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (((hU_cont b₁).mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc
          (ht₁₂.le.trans hs.1))
        (((hU_cont b₁).mono
          (Set.Icc_subset_Icc (ht₁₂.le.trans hs.1) le_rfl)).intervalIntegrable_of_Icc hs.2)
      have htail_nn : 0 ≤ ∫ τ in s..T, ∑ x ∈ B₁_fin, m x * (max (u τ x - b₁) 0) ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall hs.2 fun _ ↦
          Finset.sum_nonneg fun x _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
      dsimp only [a₁]; linarith
    have heq16 : 1 / R₂_cut ^ 2 = 16 / (r - 4 * S) ^ 2 := by
      have hR2 : R₂_cut = (r - 4 * S) / 4 := by dsimp [R₂_cut]; ring
      rw [hR2]; field_simp [hr4.ne']; ring
    have hcoeff16 : 2 / (t₂ - t₁) + 1 / R₂_cut ^ 2 ≤ 16 * P := by
      rw [heq16]; dsimp only [P]
      have ht_pos : 0 < 1 / (t₂ - t₁) := div_pos zero_lt_one (sub_pos.mpr ht₁₂)
      have h2 : 2 / (t₂ - t₁) = 2 * (1 / (t₂ - t₁)) := by ring
      have h16 : 16 / (r - 4 * S) ^ 2 = 16 * (1 / (r - 4 * S) ^ 2) := by ring
      rw [h2, h16]; linarith
    have hint_nn : 0 ≤ ∫ τ in t₁..s, ∑ x ∈ B₁_fin, m x * (max (u τ x - ξ) 0) ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (ht₁₂.le.trans hs.1) fun _ ↦
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
    exact hL2.trans ((mul_le_mul_of_nonneg_right hcoeff16 hint_nn).trans
      (mul_le_mul_of_nonneg_left hint_le_a₁ (by positivity)))
  let K_eig := (2 ^ (28 / n) / (a * (b₂ - b₁) ^ (4 / n))) * P ^ (2 / n) * a₁ ^ (2 / n)
  have hK_eig_nn : 0 ≤ K_eig :=
    mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _)
      (mul_nonneg ha.le (Real.rpow_nonneg (sub_pos.mpr hb₁₂).le _)))
      (Real.rpow_nonneg hP_pos.le _)) (Real.rpow_nonneg ha₁_nn _)
  have hmE_bound : ∀ s ∈ Set.Icc t₂ T, ∀ E_s : Set X,
      E_s = U ∩ {x | b₂ ≤ u s x} → E_s.Nonempty →
      1 / dirichletEigenvalue b m E_s ≤ K_eig := fun s hs E_s hEs_def hEs_ne ↦ by
    have hEs_sub_U : E_s ⊆ U := hEs_def ▸ Set.inter_subset_left
    have hEs_fin : E_s.Finite := (hG.hballs o rU).subset hEs_sub_U
    have hmE_pos : 0 < subsetMeasure m E_s :=
      subsetMeasure_pos_of_nonempty_finite hG.hm hEs_ne hEs_fin
    have hE_toFin_sub : hEs_fin.toFinset ⊆ U_fin := fun x hx ↦
      (mem_ballFinset hG).mpr (hEs_sub_U (hEs_fin.mem_toFinset.mp hx))
    have hmE_le : ((b₂ - b₁) ^ 2 / 4) * subsetMeasure m E_s ≤ 16 * P * a₁ := by
      rw [← hEs_fin.coe_toFinset, subsetMeasure_coe_finset, Finset.mul_sum]
      refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hE_toFin_sub fun z _ _ ↦
          mul_nonneg (hG.hm.nonneg z) (sq_nonneg _)).trans (hU_level_bd s hs))
      have hxE : x ∈ E_s := hEs_fin.mem_toFinset.mp hx
      rw [hEs_def] at hxE
      have hb2 : b₂ ≤ u s x := hxE.2
      have hge : (b₂ - b₁) / 2 ≤ max (u s x - ξ) 0 :=
        (by dsimp [ξ]; linarith : (b₂ - b₁) / 2 ≤ u s x - ξ).trans (le_max_left _ _)
      have hsq : ((b₂ - b₁) / 2) ^ 2 ≤ (max (u s x - ξ) 0) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (sub_pos.mpr hb₁₂).le zero_le_two) hge 2
      calc ((b₂ - b₁) ^ 2 / 4) * m x = m x * ((b₂ - b₁) / 2) ^ 2 := by ring
        _ ≤ m x * (max (u s x - ξ) 0) ^ 2 := mul_le_mul_of_nonneg_left hsq (hG.hm.nonneg x)
    have hbd_mE : subsetMeasure m E_s ≤ ((2 : ℝ) ^ 14 / (b₂ - b₁) ^ 2) * P * a₁ := by
      have hpos_b : 0 < (b₂ - b₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr hb₁₂)
      have h64 : subsetMeasure m E_s * (b₂ - b₁) ^ 2 ≤ 64 * (P * a₁) := by linarith
      have hpa_nn : 0 ≤ P * a₁ := mul_nonneg hP_pos.le ha₁_nn
      calc subsetMeasure m E_s ≤ 64 * (P * a₁) / (b₂ - b₁) ^ 2 := (le_div_iff₀ hpos_b).mpr h64
        _ ≤ (2 : ℝ) ^ 14 * (P * a₁) / (b₂ - b₁) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) hpos_b.le
        _ = ((2 : ℝ) ^ 14 / (b₂ - b₁) ^ 2) * P * a₁ := by ring
    have hrpow_mE : (subsetMeasure m E_s) ^ (2 / n) ≤
        ((2 : ℝ) ^ (28 / n) / (b₂ - b₁) ^ (4 / n)) * P ^ (2 / n) * a₁ ^ (2 / n) := by
      calc (subsetMeasure m E_s) ^ (2 / n)
          ≤ (((2 : ℝ) ^ 14 / (b₂ - b₁) ^ 2) * P * a₁) ^ (2 / n) :=
            Real.rpow_le_rpow hmE_pos.le hbd_mE (div_nonneg zero_le_two hn.le)
        _ = ((2 : ℝ) ^ 14 / (b₂ - b₁) ^ 2) ^ (2 / n) * P ^ (2 / n) * a₁ ^ (2 / n) := by
            rw [Real.mul_rpow (mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) hP_pos.le)
              ha₁_nn, Real.mul_rpow (div_nonneg (by positivity) (sq_nonneg _)) hP_pos.le]
        _ = ((2 : ℝ) ^ (28 / n) / (b₂ - b₁) ^ (4 / n)) * P ^ (2 / n) * a₁ ^ (2 / n) := by
            rw [Real.div_rpow (by positivity) (sq_nonneg _),
              ← Real.rpow_natCast (2 : ℝ) 14, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast (b₂ - b₁) 2, ← Real.rpow_mul (sub_pos.mpr hb₁₂).le,
              show ((14 : ℕ) : ℝ) * (2 / n) = 28 / n by push_cast; ring,
              show ((2 : ℕ) : ℝ) * (2 / n) = 4 / n by push_cast; ring]
    have hfk_E := hFK E_s hEs_ne (hEs_sub_U.trans hU_sub_B₁)
    have hfk_pos : 0 < a * (subsetMeasure m E_s) ^ (-(2 / n)) :=
      mul_pos ha (Real.rpow_pos_of_pos hmE_pos _)
    calc 1 / dirichletEigenvalue b m E_s
        ≤ 1 / (a * (subsetMeasure m E_s) ^ (-(2 / n))) := one_div_le_one_div_of_le hfk_pos hfk_E
      _ = (1 / a) * (subsetMeasure m E_s) ^ (2 / n) := by
          rw [Real.rpow_neg hmE_pos.le]; field_simp [ha.ne']
      _ ≤ (1 / a) * (((2 : ℝ) ^ (28 / n) / (b₂ - b₁) ^ (4 / n)) * P ^ (2 / n) * a₁ ^ (2 / n)) :=
          mul_le_mul_of_nonneg_left hrpow_mE (by positivity)
      _ = K_eig := by dsimp [K_eig]; ring
  let R₁_cut := (3 / 4) * r - S
  have hR₁_cut : 0 < R₁_cut := by dsimp [R₁_cut, r, S]; linarith
  obtain ⟨hφ₁0, hφ₁B, hφ₁_one, hφ₁_grad⟩ :=
    intrinsicCutoff_ball_spec hG o (r_out := r₁) hr₂ hR₁_cut (by dsimp [R₁_cut, r, S]; linarith)
  let φ₁ := intrinsicCutoff ρ (intrinsicBall ρ o r₂) R₁_cut
  have hφ₁_supp_U : ∀ x, φ₁ x ≠ 0 → x ∈ U := fun x hx ↦
    (intrinsicNeighborhood_ball_subset hG.isPseudometric o hr₂ R₁_cut).trans
      (intrinsicBall_mono (by dsimp [rU, R₁_cut]; linarith))
      (mem_intrinsicNeighborhood_of_intrinsicCutoff_ne_zero hR₁_cut hx)
  have hhalf_grad : (1 / 2) * setSup (pointwiseGradSq b m φ₁) Set.univ ≤ 1 / (r - 4 * S) ^ 2 := by
    have hsq_ge : (r - 4 * S) ^ 2 ≤ 2 * R₁_cut ^ 2 := by
      have hge : (3 / 4) * (r - 4 * S) ≤ R₁_cut := by dsimp [R₁_cut]; linarith
      have hsq := pow_le_pow_left₀ (by positivity) hge 2
      nlinarith [sq_nonneg (r - 4 * S)]
    calc (1 / 2) * setSup (pointwiseGradSq b m φ₁) Set.univ
        ≤ (1 / 2) * (1 / R₁_cut ^ 2) := mul_le_mul_of_nonneg_left hφ₁_grad (by positivity)
      _ = 1 / (2 * R₁_cut ^ 2) := by ring
      _ ≤ 1 / (r - 4 * S) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hr4) hsq_ge
  have hg_cont : ContinuousOn (fun s ↦ ∑ x ∈ B₂_fin, m x * max (u s x - b₂) 0) (Set.Icc t₂ T) :=
    continuousOn_finset_sum B₂_fin fun x _ ↦ continuousOn_const.mul
      ((((hu.1 x).mono (Set.Icc_subset_Icc ht₁₂.le le_rfl)).sub continuousOn_const).sup
        continuousOn_const)
  refine le_of_forall_nat_le_add_div
    (C := ∫ s in t₂..T, ∑ x ∈ B₂_fin, m x * max (u s x - b₂) 0) fun k ↦ ?_
  obtain ⟨hFk_reg, hFk_conv, hFk_0, hFk_nn, hFk_le1, _⟩ := posPartApprox_spec k
  have hcac1 := caccioppoli_energy_estimate hG.hb hG.hfin hG.hm B₁_fin ht₁₂ ht₂T le_rfl
    hφ₁0 hφ₁B hu_B₁ hFk_reg hFk_conv hFk_0 hFk_nn hFk_le1 b₂
  dsimp only at hcac1
  let g_raw : ℝ → X → ℝ := fun s x ↦ timeCutoff t₁ t₂ s * φ₁ x * posPartApprox k (u s x - b₂)
  have hg_out : ∀ s, ∀ x ∉ B₁_fin, g_raw s x = 0 := fun s x hx ↦ by
    have hφ0 : φ₁ x = 0 := cutoff_eq_zero_of_notMem_combInterior hφ₁0 hφ₁B fun h ↦ hx h.1
    simp [g_raw, hφ0]
  let g_fs : ℝ → X →₀ ℝ := fun s ↦
    Finsupp.onFinset B₁_fin (g_raw s) fun x hx ↦ by by_contra hnx; exact hx (hg_out s x hnx)
  have hschrod_eq : ∀ s, 2 * schrodingerForm b 0 (g_fs s) =
      ∑' p : X × X, b p.1 p.2 * (g_raw s p.1 - g_raw s p.2) ^ 2 := fun s ↦ by
    rw [schrodingerForm_zero_pot_eq]; ring_nf; rfl
  have hschrod_cont : ContinuousOn (fun s ↦ schrodingerForm b 0 (g_fs s)) (Set.Icc t₁ T) := by
    have heq : (fun s ↦ schrodingerForm b 0 (g_fs s)) = fun s ↦
        (1 / 2) * ∑ x ∈ B₁_fin, ∑ y ∈ B₁_fin, b x y * (g_raw s x - g_raw s y) ^ 2 := by
      ext s; rw [← tsum_cutoff_prod_grad_eq_sum hG.hb hφ₁0 hφ₁B (timeCutoff t₁ t₂ s)
        (fun x ↦ posPartApprox k (u s x - b₂)), ← hschrod_eq s]; ring
    rw [heq]
    have hgc : ∀ x, ContinuousOn (fun s ↦ g_raw s x) (Set.Icc t₁ T) := fun x ↦
      ((continuous_timeCutoff t₁ t₂).continuousOn.mul continuousOn_const).mul
        ((contDiff_one_iff_deriv.mp hFk_reg).1.continuous.comp_continuousOn
          ((hu.1 x).sub continuousOn_const))
    exact continuousOn_const.mul (continuousOn_finset_sum B₁_fin fun x _ ↦
      continuousOn_finset_sum B₁_fin fun y _ ↦
        continuousOn_const.mul (((hgc x).sub (hgc y)).pow 2))
  have hFk_B₂_cont : ContinuousOn
      (fun s ↦ ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2) (Set.Icc t₂ T) :=
    continuousOn_finset_sum B₂_fin fun x _ ↦ continuousOn_const.mul
      (((contDiff_one_iff_deriv.mp hFk_reg).1.continuous.comp_continuousOn
        (((hu.1 x).mono (Set.Icc_subset_Icc ht₁₂.le le_rfl)).sub continuousOn_const)).pow 2)
  have hpt_rayleigh : ∀ s ∈ Set.Icc t₂ T,
      ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2 ≤
        K_eig * schrodingerForm b 0 (g_fs s) := fun s hs ↦ by
    let E_s : Set X := U ∩ {x | b₂ ≤ u s x}
    rcases E_s.eq_empty_or_nonempty with hEs_empty | hEs_ne
    · have hzero : ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxU : x ∈ U := intrinsicBall_mono (by dsimp [rU, r]; linarith)
          ((mem_ballFinset hG).mp hx)
        have hlt : u s x < b₂ := by
          by_contra hge; push Not at hge; exact Set.notMem_empty x (hEs_empty ▸ ⟨hxU, hge⟩)
        simp [hFk_0 _ (by linarith : u s x - b₂ ≤ 0)]
      rw [hzero]; exact mul_nonneg hK_eig_nn (schrodingerForm_zero_pot_nonneg hG.hb _)
    · have hsupp_Es : ((g_fs s).support : Set X) ⊆ E_s := fun x hx ↦ by
        have hgx : g_raw s x ≠ 0 := Finsupp.mem_support_iff.mp hx
        have hφx : φ₁ x ≠ 0 := fun h0 ↦ hgx (by simp [g_raw, h0])
        have hFx : posPartApprox k (u s x - b₂) ≠ 0 := fun h0 ↦ hgx (by simp [g_raw, h0])
        have hub₂ : b₂ ≤ u s x := by
          by_contra hlt; push Not at hlt; exact hFx (hFk_0 _ (by linarith))
        exact ⟨hφ₁_supp_U x hφx, hub₂⟩
      have hB₂_le_wnorm : ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2 ≤
           weightedNormSq m (g_fs s) := by
        rw [weightedNormSq_eq_sum_of_support_subset (U := B₁_fin) Finsupp.support_onFinset_subset]
        have heq : ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2 =
            ∑ x ∈ B₂_fin, m x * (g_fs s x) ^ 2 :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hφ1x : φ₁ x = 1 := hφ₁_one x ((mem_ballFinset hG).mp hx)
            change _ = m x * (g_raw s x) ^ 2
            simp [g_raw, timeCutoff_of_ge ht₁₂ hs.1, hφ1x]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (ballFinset_mono hG o (by linarith))
          fun x _ _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
      have hfk_pos : 0 < dirichletEigenvalue b m E_s :=
        lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos
          (subsetMeasure_pos_of_nonempty_finite hG.hm hEs_ne
            ((hG.hballs o rU).subset Set.inter_subset_left)) _))
          (hFK E_s hEs_ne (Set.inter_subset_left.trans hU_sub_B₁))
      have hwnorm_le : weightedNormSq m (g_fs s) ≤
          (1 / dirichletEigenvalue b m E_s) * schrodingerForm b 0 (g_fs s) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hfk_pos, mul_comm]
        exact dirichletEigenvalue_mul_weightedNormSq_le hG.hb hG.hm hsupp_Es
      exact hB₂_le_wnorm.trans (hwnorm_le.trans (mul_le_mul_of_nonneg_right
        (hmE_bound s hs E_s rfl hEs_ne) (schrodingerForm_zero_pot_nonneg hG.hb _)))
  have hint_Fk_le : (∫ s in t₂..T, ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2) ≤
      K_eig * ∫ s in t₂..T, schrodingerForm b 0 (g_fs s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht₂T (hFk_B₂_cont.intervalIntegrable_of_Icc ht₂T)
      (((hschrod_cont.mono (Set.Icc_subset_Icc ht₁₂.le le_rfl)).intervalIntegrable_of_Icc
         ht₂T).const_mul K_eig) hpt_rayleigh
  have hschrod_t₂_le_t₁ : (∫ s in t₂..T, schrodingerForm b 0 (g_fs s)) ≤
      ∫ s in t₁..T, schrodingerForm b 0 (g_fs s) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hschrod_cont.mono (Set.Icc_subset_Icc le_rfl ht₂T)).intervalIntegrable_of_Icc ht₁₂.le)
      ((hschrod_cont.mono (Set.Icc_subset_Icc ht₁₂.le le_rfl)).intervalIntegrable_of_Icc ht₂T)
    have hhead_nn : 0 ≤ ∫ s in t₁..t₂, schrodingerForm b 0 (g_fs s) :=
      intervalIntegral.integral_nonneg_of_forall ht₁₂.le fun _ ↦
        schrodingerForm_zero_pot_nonneg hG.hb _
    linarith
  have hschrod_le_Pa₁ : (∫ s in t₁..T, schrodingerForm b 0 (g_fs s)) ≤ P * a₁ := by
    have htwo : 2 * (∫ s in t₁..T, schrodingerForm b 0 (g_fs s)) =
        ∫ s in t₁..T, ∑' p : X × X, b p.1 p.2 * (g_raw s p.1 - g_raw s p.2) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ hschrod_eq s
    have hN_nn : 0 ≤ ∑ x ∈ B₁_fin, m x * (g_raw T x) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hG.hm.nonneg x) (sq_nonneg _)
    have hb₂_le_b₁ : (∫ s in t₁..T, ∑ x ∈ B₁_fin, m x * (max (u s x - b₂) 0) ^ 2) ≤ a₁ :=
      intervalIntegral.integral_mono_on (ht₁₂.le.trans ht₂T)
        ((hU_cont b₂).intervalIntegrable_of_Icc (ht₁₂.le.trans ht₂T))
        ((hU_cont b₁).intervalIntegrable_of_Icc (ht₁₂.le.trans ht₂T)) fun s _ ↦
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2)
          (hG.hm.nonneg x)
    have hfac_nn : 0 ≤ 2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ₁) Set.univ :=
      add_nonneg (div_nonneg zero_le_two (sub_pos.mpr ht₁₂).le) (setSup_nonneg _ _)
    have hc1 : 2 * (∫ s in t₁..T, schrodingerForm b 0 (g_fs s)) ≤
        (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ₁) Set.univ) * a₁ := by
      have hm := mul_le_mul_of_nonneg_left hb₂_le_b₁ hfac_nn
      change ∑ x ∈ B₁_fin, m x * (g_raw T x) ^ 2 +
          ∫ s in t₁..T, ∑' p : X × X, b p.1 p.2 * (g_raw s p.1 - g_raw s p.2) ^ 2 ≤ _ at hcac1
      linarith
    have hc2 : (1 / 2) * (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ₁) Set.univ) ≤ P := by
      dsimp only [P]
      linarith [hhalf_grad, show (1 / 2) * (2 / (t₂ - t₁)) = 1 / (t₂ - t₁) by ring]
    have hm2 := mul_le_mul_of_nonneg_right hc2 ha₁_nn
    linarith
  have hprod_eq : K_eig * (P * a₁) =
      (2 ^ (28 / n) / (a * (b₂ - b₁) ^ (4 / n))) * P ^ (1 + 2 / n) * a₁ ^ (1 + 2 / n) := by
    dsimp only [K_eig]
    have hP_pow : P ^ (2 / n) * P = P ^ (1 + 2 / n) := by
      rw [add_comm, Real.rpow_add_one hP_pos.ne']
    have ha₁_pow : a₁ ^ (2 / n) * a₁ = a₁ ^ (1 + 2 / n) := by
      rcases eq_or_lt_of_le ha₁_nn with ha0 | ha₁_pos
      · rw [← ha0, mul_zero, Real.zero_rpow (by positivity : (1 : ℝ) + 2 / n ≠ 0)]
      · rw [add_comm, Real.rpow_add_one ha₁_pos.ne']
    calc (2 ^ (28 / n) / (a * (b₂ - b₁) ^ (4 / n))) * P ^ (2 / n) * a₁ ^ (2 / n) * (P * a₁)
        = (2 ^ (28 / n) / (a * (b₂ - b₁) ^ (4 / n))) * (P ^ (2 / n) * P) *
            (a₁ ^ (2 / n) * a₁) := by ring
      _ = (2 ^ (28 / n) / (a * (b₂ - b₁) ^ (4 / n))) * P ^ (1 + 2 / n) *
            a₁ ^ (1 + 2 / n) := by rw [hP_pow, ha₁_pow]
  have hmax_B₂_cont : ContinuousOn (fun s ↦ ∑ x ∈ B₂_fin, m x * (max (u s x - b₂) 0) ^ 2)
      (Set.Icc t₂ T) :=
    continuousOn_finset_sum B₂_fin fun x _ ↦ continuousOn_const.mul
      ((((hu.1 x).mono (Set.Icc_subset_Icc ht₁₂.le le_rfl)).sub continuousOn_const).sup
        continuousOn_const |>.pow 2)
  have hint_gap : (∫ s in t₂..T, ∑ x ∈ B₂_fin, m x * (max (u s x - b₂) 0) ^ 2) -
      (∫ s in t₂..T, ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2) ≤
      (∫ s in t₂..T, ∑ x ∈ B₂_fin, m x * max (u s x - b₂) 0) / ((k : ℝ) + 1) := by
    rw [← intervalIntegral.integral_sub (hmax_B₂_cont.intervalIntegrable_of_Icc ht₂T)
      (hFk_B₂_cont.intervalIntegrable_of_Icc ht₂T), div_eq_inv_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht₂T
      ((hmax_B₂_cont.sub hFk_B₂_cont).intervalIntegrable_of_Icc ht₂T)
      ((hg_cont.intervalIntegrable_of_Icc ht₂T).const_mul _) fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hg := mul_le_mul_of_nonneg_left (sq_posPart_sub_posPartApprox_le k (u s x - b₂))
      (hG.hm.nonneg x)
    linarith [show ((k : ℝ) + 1)⁻¹ * (m x * max (u s x - b₂) 0) =
      m x * (max (u s x - b₂) 0 / ((k : ℝ) + 1)) by ring]
  have hchain : (∫ s in t₂..T, ∑ x ∈ B₂_fin, m x * (posPartApprox k (u s x - b₂)) ^ 2) ≤
      (2 ^ (28 / n) / (a * (b₂ - b₁) ^ (4 / n))) * P ^ (1 + 2 / n) * a₁ ^ (1 + 2 / n) :=
    hint_Fk_le.trans ((mul_le_mul_of_nonneg_left
      (hschrod_t₂_le_t₁.trans hschrod_le_Pa₁) hK_eig_nn).trans_eq hprod_eq)
  linarith

end DeGiorgiElementarySteps

/-! ### Subsection 3.3: De Giorgi-Grigor'yan Iteration and Mean Value Inequality -/

section MeanValueInequality

variable {X : Type*}

/-- Dimension- and jump-size-dependent prefactor $C_{n, S} = (1 \vee S)^n 2^{4 n^2 + 18 n + 42}$
in the $\ell^2$-mean value inequality. -/
@[expose] noncomputable def mvConst (n S : ℝ) : ℝ :=
  (max 1 S) ^ n * (2 : ℝ) ^ (4 * n ^ 2 + 18 * n + 42)

lemma mvConst_def (n S : ℝ) :
    mvConst n S = (max 1 S) ^ n * (2 : ℝ) ^ (4 * n ^ 2 + 18 * n + 42) := rfl

/-- Strict positivity of `mvConst n S` for all $n, S \in \mathbb{R}$. -/
theorem mvConst_pos (n S : ℝ) : 0 < mvConst n S :=
  mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 S)) n)
    (Real.rpow_pos_of_pos zero_lt_two _)

private lemma jumpSize_pos_of_faberKrahn {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {R a n : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x R →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) :
    0 < jumpSize b ρ := by
  have hx_mem : x ∈ intrinsicBall ρ x R := self_mem_intrinsicBall hG.isPseudometric x hR
  have hfk_x := hFK {x} ⟨x, rfl⟩ (Set.singleton_subset_iff.mpr hx_mem)
  rw [dirichletEigenvalue_singleton hG.hb hG.hm x] at hfk_x
  have hpos_lhs : 0 < a * (subsetMeasure m {x}) ^ (-(2 / n)) :=
    mul_pos ha (Real.rpow_pos_of_pos
      (subsetMeasure_pos_of_nonempty_finite hG.hm ⟨x, rfl⟩ (Set.finite_singleton x)) _)
  have hdeg_pos : 0 < weightedDegree b x := by
    have hdiv : 0 < weightedDegree b x / m x := lt_of_lt_of_le hpos_lhs hfk_x
    exact (div_pos_iff_of_pos_right (hG.hm x)).mp hdiv
  have hex_edge : ∃ y, 0 < b x y := by
    by_contra hall; push Not at hall
    have h0 : weightedDegree b x = 0 := by
      rw [weightedDegree_def, tsum_congr fun y ↦ le_antisymm (hall y) (hG.hb.nonneg x y),
        tsum_zero]
    linarith
  obtain ⟨y, hbxy⟩ := hex_edge
  have hxy_ne : x ≠ y := fun h ↦ by subst h; linarith [hG.hb.diag x]
  exact lt_of_lt_of_le (ρ_pos_of_ne hG hxy_ne) (le_jumpSize_of_pos_weight hG.hjump hbxy)

private lemma geom_sum_q_eq (n : ℝ) (hn : 0 < n) (m : ℕ) :
    let q := n / (n + 2)
    ∑ k ∈ Finset.range m, q ^ (k + 1) = (n / 2) * (1 - q ^ m) := by
  intro q
  have hn2 : n + 2 ≠ 0 := by linarith
  have hq_sub : 1 - q = 2 / (n + 2) := by dsimp [q]; field_simp [hn2]; ring
  have hq_div : q / (1 - q) = n / 2 := by rw [hq_sub]; dsimp [q]; field_simp [hn2]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hstep : (n / 2) * (1 - q ^ m) + q ^ m * q = (n / 2) * (1 - q ^ m * q) := by
      have h1q_ne : 1 - q ≠ 0 := by rw [hq_sub]; positivity
      have hq_id : q = (n / 2) * (1 - q) := by
        rw [← hq_div, div_mul_cancel₀ _ h1q_ne]
      calc (n / 2) * (1 - q ^ m) + q ^ m * q
          = (n / 2) * (1 - q ^ m) + q ^ m * ((n / 2) * (1 - q)) := by rw [← hq_id]
        _ = (n / 2) * (1 - q ^ m * q) := by ring
    exact hstep

private lemma geom_sum_mul_q_le (n : ℝ) (hn : 0 < n) (m : ℕ) :
    let q := n / (n + 2)
    ∑ k ∈ Finset.range m, (k : ℝ) * q ^ k ≤ n * (n + 2) / 4 := by
  intro q
  have hn2 : n + 2 ≠ 0 := by linarith
  have hq0 : 0 ≤ q := div_nonneg hn.le (by linarith)
  have hq_sub : 1 - q = 2 / (n + 2) := by dsimp [q]; field_simp [hn2]; ring
  have hq_lt1 : q < 1 := by linarith [show 0 < 2 / (n + 2) by positivity]
  have hq_rel : (1 - q) ^ 2 * (n * (n + 2) / 4) = q := by
    rw [hq_sub]; dsimp [q]; field_simp [hn2]; ring
  have hgeom : ∀ k : ℕ, (1 - q) * ∑ j ∈ Finset.range k, q ^ j = 1 - q ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ihj => rw [Finset.sum_range_succ, mul_add, ihj, pow_succ]; ring
  have hdiff : ∀ k : ℕ, (1 - q) ^ 2 * ∑ j ∈ Finset.range k, (j : ℝ) * q ^ j =
      q - (k : ℝ) * q ^ k + ((k : ℝ) - 1) * q ^ (k + 1) -
        q * (1 - (1 - q) * ∑ j ∈ Finset.range k, q ^ j - q ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ihj =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, ihj, pow_succ, pow_succ]
      push_cast; ring
  have hid : ∀ k : ℕ, (1 - q) ^ 2 * ∑ j ∈ Finset.range k, (j : ℝ) * q ^ j ≤ q := fun k ↦ by
    have hd := hdiff k
    rw [hgeom k] at hd
    have hd' : (1 - q) ^ 2 * ∑ j ∈ Finset.range k, (j : ℝ) * q ^ j =
        q - (k : ℝ) * q ^ k * (1 - q) - q ^ (k + 1) := by rw [hd, pow_succ]; ring
    have hrem : 0 ≤ (k : ℝ) * q ^ k * (1 - q) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hq0 k)) (by linarith)
    linarith [pow_nonneg hq0 (k + 1)]
  have hpos : 0 < (1 - q) ^ 2 := sq_pos_of_pos (by linarith)
  calc ∑ k ∈ Finset.range m, (k : ℝ) * q ^ k
      ≤ q / (1 - q) ^ 2 := (le_div_iff₀' hpos).mpr (hid m)
    _ = ((1 - q) ^ 2 * (n * (n + 2) / 4)) / (1 - q) ^ 2 := by rw [hq_rel]
    _ = n * (n + 2) / 4 := mul_div_cancel_left₀ _ hpos.ne'

private lemma iter_recurrence_bound {B_base q a₀ : ℝ} {a_seq : ℕ → ℝ} {κ : ℕ}
    (hB : 0 < B_base) (hq : 0 < q) (ha_nn : ∀ m : ℕ, 0 ≤ a_seq m) (ha0 : a_seq 0 = a₀)
    (hstep : ∀ k ≤ κ, a_seq (k + 1) ≤ B_base * (2 : ℝ) ^ ((4 / q) * (k : ℝ)) * (a_seq k) ^ (1 / q))
    (m : ℕ) (hm_le : m ≤ κ + 1) :
    (a_seq m) ^ (q ^ m) ≤
      B_base ^ (∑ k ∈ Finset.range m, q ^ (k + 1)) *
        (2 : ℝ) ^ (4 * ∑ k ∈ Finset.range m, (k : ℝ) * q ^ k) * a₀ := by
  induction m with
  | zero => simp [ha0]
  | succ m ih =>
    have hm_le' : m ≤ κ := Nat.lt_succ_iff.mp hm_le
    have hpow_step : (a_seq (m + 1)) ^ (q ^ (m + 1)) ≤
        B_base ^ (q ^ (m + 1)) * (2 : ℝ) ^ (4 * (m : ℝ) * q ^ m) * (a_seq m) ^ (q ^ m) := by
      calc (a_seq (m + 1)) ^ (q ^ (m + 1))
          ≤ (B_base * (2 : ℝ) ^ ((4 / q) * (m : ℝ)) * (a_seq m) ^ (1 / q)) ^ (q ^ (m + 1)) :=
            Real.rpow_le_rpow (ha_nn (m + 1)) (hstep m hm_le') (by positivity)
        _ = B_base ^ (q ^ (m + 1)) * ((2 : ℝ) ^ ((4 / q) * (m : ℝ))) ^ (q ^ (m + 1)) *
              ((a_seq m) ^ (1 / q)) ^ (q ^ (m + 1)) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (ha_nn m) _),
              Real.mul_rpow hB.le (by positivity)]
        _ = B_base ^ (q ^ (m + 1)) * (2 : ℝ) ^ (4 * (m : ℝ) * q ^ m) * (a_seq m) ^ (q ^ m) := by
            rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul (ha_nn m),
              show (4 / q) * (m : ℝ) * q ^ (m + 1) = 4 * (m : ℝ) * q ^ m by
                rw [pow_succ]; field_simp [hq.ne'],
              show (1 / q) * q ^ (m + 1) = q ^ m by rw [pow_succ]; field_simp [hq.ne']]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.rpow_add hB, mul_add,
      Real.rpow_add zero_lt_two]
    calc (a_seq (m + 1)) ^ (q ^ (m + 1))
        ≤ B_base ^ (q ^ (m + 1)) * (2 : ℝ) ^ (4 * (m : ℝ) * q ^ m) * (a_seq m) ^ (q ^ m) :=
          hpow_step
      _ ≤ B_base ^ (q ^ (m + 1)) * (2 : ℝ) ^ (4 * (m : ℝ) * q ^ m) *
            (B_base ^ (∑ k ∈ Finset.range m, q ^ (k + 1)) *
              (2 : ℝ) ^ (4 * ∑ k ∈ Finset.range m, (k : ℝ) * q ^ k) * a₀) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_succ_of_le hm_le')) (by positivity)
      _ = B_base ^ (∑ k ∈ Finset.range m, q ^ (k + 1)) * B_base ^ (q ^ (m + 1)) *
            ((2 : ℝ) ^ (4 * ∑ k ∈ Finset.range m, (k : ℝ) * q ^ k) *
              (2 : ℝ) ^ (4 * ((m : ℝ) * q ^ m))) * a₀ := by ring

private lemma terminal_iter_bound {n a b_lvl τ q p A S₂ a₀ : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b_lvl) (hτ : 0 < τ) (hq : 0 < q)
    (hq_inv : 1 / q = 1 + 2 / n) (hp0 : 0 < p) (ha₀ : 0 ≤ a₀)
    (hS₂ : 4 * S₂ ≤ n ^ 2 + 2 * n)
    (h1 : A ≤ ((2 : ℝ) ^ (32 / n + 7 / q) / (a * b_lvl ^ (4 / n) * τ ^ (1 / q))) ^
        ((n / 2) * (1 - p)) * (2 : ℝ) ^ (4 * S₂) * a₀) :
    A ≤ (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
      (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀ := by
  have h1p_le : 1 - p ≤ 1 := by linarith
  have h2_term : (2 : ℝ) ^ (4 * S₂) ≤ (2 : ℝ) ^ (n ^ 2 + 2 * n) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hS₂
  have hB_split : ((2 : ℝ) ^ (32 / n + 7 / q) / (a * b_lvl ^ (4 / n) * τ ^ (1 / q))) ^
      ((n / 2) * (1 - p)) =
      ((2 : ℝ) ^ (32 / n + 7 / q)) ^ ((n / 2) * (1 - p)) *
        (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) := by
    rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
    congr 1
    have hden_id : (a * b_lvl ^ (4 / n) * τ ^ (1 / q)) ^ (n / 2) =
        a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow ha.le (by positivity),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul hτ.le,
        show (4 / n) * (n / 2) = 2 by field_simp [hn.ne']; ring,
        show (1 / q) * (n / 2) = n / 2 + 1 by rw [hq_inv]; field_simp [hn.ne'],
        Real.rpow_two b_lvl]
    rw [Real.rpow_mul (by positivity), hden_id, one_div, Real.inv_rpow (by positivity)]
  have h2_pref : ((2 : ℝ) ^ (32 / n + 7 / q)) ^ ((n / 2) * (1 - p)) ≤
      (2 : ℝ) ^ ((7 / 2) * n + 23) := by
    rw [← Real.rpow_mul zero_le_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    calc (32 / n + 7 / q) * ((n / 2) * (1 - p))
        ≤ (32 / n + 7 / q) * ((n / 2) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1p_le (by positivity))
            (by positivity)
      _ = 16 * (n / n) + (7 / 2) * (n * (1 / q)) := by ring
      _ = (7 / 2) * n + 23 := by rw [div_self hn.ne', hq_inv]; field_simp [hn.ne']; ring
  rw [hB_split] at h1
  have h2add : (2 : ℝ) ^ ((7 / 2) * n + 23) * (2 : ℝ) ^ (n ^ 2 + 2 * n) =
      (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  calc A ≤ ((2 : ℝ) ^ (32 / n + 7 / q)) ^ ((n / 2) * (1 - p)) *
        (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) * (2 : ℝ) ^ (4 * S₂) * a₀ := h1
    _ ≤ (2 : ℝ) ^ ((7 / 2) * n + 23) *
        (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) *
        (2 : ℝ) ^ (n ^ 2 + 2 * n) * a₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2_pref (by positivity))
        h2_term (by positivity) (by positivity)) ha₀
    _ = ((2 : ℝ) ^ ((7 / 2) * n + 23) * (2 : ℝ) ^ (n ^ 2 + 2 * n)) *
        (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀ := by ring
    _ = (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
        (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀ := by rw [h2add]

private lemma iteration_exponent_bounds {n S R : ℝ} (hn : 0 < n) (hS : 0 < S) (hR : 288 * S ≤ R) :
    let q := n / (n + 2)
    let M_log := (1 / 8) * Real.sqrt (R / S)
    let κ := Int.toNat ⌊Real.logb 2 M_log⌋
    let p := q ^ (κ + 1)
    (2 : ℝ) ^ κ ≤ M_log ∧
    M_log < (2 : ℝ) ^ (κ + 1) ∧
    p ≤ (64 * S / R) ^ (1 / (n + 2)) ∧
    p ≤ theta S n R ∧
    (2 * (κ : ℝ) + 15) * p ≤ n + 17 ∧
    (R / (64 * S)) ^ (n * p) ≤ (2 : ℝ) ^ (2 * n ^ 2 + 4 * n) := by
  intro q M_log κ p
  have hn2 : n + 2 ≠ 0 := by linarith
  have hRS64 : 64 ≤ R / S := (le_div_iff₀ hS).mpr (by linarith)
  have hM_ge1 : 1 ≤ M_log := by
    have hsqrt8 : 8 ≤ Real.sqrt (R / S) := by
      have h8 : (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [h8]; exact Real.sqrt_le_sqrt (by linarith)
    dsimp only [M_log]; linarith
  have hM_pos : 0 < M_log := lt_of_lt_of_le zero_lt_one hM_ge1
  have hlog_nn : 0 ≤ Real.logb 2 M_log := Real.logb_nonneg one_lt_two hM_ge1
  have hκ_nat : (κ : ℤ) = ⌊Real.logb 2 M_log⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hlog_nn)
  have hκ_cast : (κ : ℝ) = (⌊Real.logb 2 M_log⌋ : ℝ) := by exact_mod_cast hκ_nat
  have hκ_le : (κ : ℝ) ≤ Real.logb 2 M_log := hκ_cast ▸ Int.floor_le _
  have hκ_gt : Real.logb 2 M_log < (κ : ℝ) + 1 := hκ_cast ▸ Int.lt_floor_add_one _
  have h2_ne_1 : (2 : ℝ) ≠ 1 := by norm_num
  have h2κ_le : (2 : ℝ) ^ κ ≤ M_log := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hκ_le).trans_eq
      (Real.rpow_logb zero_lt_two h2_ne_1 hM_pos)
  have h2κ_gt : M_log < (2 : ℝ) ^ (κ + 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
      ← Real.rpow_logb zero_lt_two h2_ne_1 hM_pos]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hκ_gt
  have hM_sq : M_log ^ 2 = R / (64 * S) := by
    dsimp only [M_log]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hS.ne']; ring
  have h4κ_gt : R / (64 * S) ≤ (4 : ℝ) ^ (κ + 1) := by
    rw [← hM_sq, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ hM_pos.le h2κ_gt.le 2
  have hq0 : 0 < q := div_pos hn (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by linarith : 0 < n + 2)).mpr (by linarith)
  have hq_le_4 : q ≤ (4 : ℝ) ^ (-(1 / (n + 2))) := by
    have hexp : q ≤ Real.exp (-(2 / (n + 2))) := by
      have h1 := Real.add_one_le_exp (-(2 / (n + 2)))
      have hq_eq : q = -(2 / (n + 2)) + 1 := by
        dsimp [q]; field_simp [hn2]; ring
      linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    have hle_exp : -(2 / (n + 2)) ≤ Real.log 4 * -(1 / (n + 2)) := by
      rw [mul_neg, neg_le_neg_iff]
      calc Real.log 4 * (1 / (n + 2)) ≤ 2 * (1 / (n + 2)) :=
            mul_le_mul_of_nonneg_right hlog4 (by positivity)
        _ = 2 / (n + 2) := by ring
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact hexp.trans (Real.exp_le_exp.mpr hle_exp)
  have hR_pos : 0 < R := by linarith
  have hp_le_rpow : p ≤ (64 * S / R) ^ (1 / (n + 2)) := by
    have hp_pow : p ≤ ((4 : ℝ) ^ (κ + 1)) ^ (-(1 / (n + 2))) := by
      dsimp only [p]
      calc q ^ (κ + 1) ≤ ((4 : ℝ) ^ (-(1 / (n + 2)))) ^ (κ + 1) :=
            pow_le_pow_left₀ hq0.le hq_le_4 (κ + 1)
        _ = ((4 : ℝ) ^ (-(1 / (n + 2)))) ^ ((κ + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (4 : ℝ) ^ (-(1 / (n + 2)) * ((κ + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul (by norm_num) _ _).symm
        _ = (4 : ℝ) ^ (((κ + 1 : ℕ) : ℝ) * (-(1 / (n + 2)))) := by rw [mul_comm]
        _ = ((4 : ℝ) ^ ((κ + 1 : ℕ) : ℝ)) ^ (-(1 / (n + 2))) :=
            Real.rpow_mul (by norm_num) _ _
        _ = ((4 : ℝ) ^ (κ + 1)) ^ (-(1 / (n + 2))) := by rw [Real.rpow_natCast]
    have hX_pos : 0 < R / (64 * S) := div_pos hR_pos (by positivity)
    have hexp_np : -(1 / (n + 2)) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))
    calc p ≤ ((4 : ℝ) ^ (κ + 1)) ^ (-(1 / (n + 2))) := hp_pow
      _ ≤ (R / (64 * S)) ^ (-(1 / (n + 2))) :=
          Real.rpow_le_rpow_of_nonpos hX_pos h4κ_gt hexp_np
      _ = ((R / (64 * S))⁻¹) ^ (1 / (n + 2)) := by
          rw [Real.rpow_neg hX_pos.le, ← Real.inv_rpow hX_pos.le]
      _ = (64 * S / R) ^ (1 / (n + 2)) := by rw [inv_div]
  have hp_le_theta : p ≤ theta S n R := by
    have h64_le_288 : 64 * S / R ≤ 288 * S / R :=
      div_le_div_of_nonneg_right (by linarith) hR_pos.le
    have h288_le_1 : 288 * S / R ≤ 1 := (div_le_one hR_pos).mpr hR
    have hrpow_le : (64 * S / R) ^ (1 / (n + 2)) ≤ min 1 ((288 * S / R) ^ (1 / (n + 2))) :=
      le_min ((Real.rpow_le_rpow (by positivity) (h64_le_288.trans h288_le_1)
          (by positivity)).trans_eq (Real.one_rpow _))
        (Real.rpow_le_rpow (by positivity) h64_le_288 (by positivity))
    have hfac : 1 ≤ (n + 2) / n := (le_div_iff₀ hn).mpr (by linarith)
    rw [theta_def]
    calc p ≤ 1 * min 1 ((288 * S / R) ^ (1 / (n + 2))) := by
          rw [one_mul]; exact hp_le_rpow.trans hrpow_le
      _ ≤ ((n + 2) / n) * min 1 ((288 * S / R) ^ (1 / (n + 2))) :=
          mul_le_mul_of_nonneg_right hfac
            (le_min zero_le_one (Real.rpow_nonneg (by positivity) _))
  have hκp_le : (2 * (κ : ℝ) + 15) * p ≤ n + 17 := by
    have h1q : 1 / q = 1 + 2 / n := by dsimp [q]; field_simp [hn.ne']
    have hbern : 1 + (κ : ℝ) * (2 / n) ≤ (1 / q) ^ κ := by
      rw [h1q]; exact one_add_mul_le_pow (by linarith [div_pos zero_lt_two hn]) κ
    have hκq : (κ : ℝ) * q ^ κ ≤ n / 2 := by
      have hmul : (1 + (κ : ℝ) * (2 / n)) * q ^ κ ≤ 1 := by
        calc (1 + (κ : ℝ) * (2 / n)) * q ^ κ
            ≤ (1 / q) ^ κ * q ^ κ := mul_le_mul_of_nonneg_right hbern (pow_nonneg hq0.le κ)
          _ = ((1 / q) * q) ^ κ := (mul_pow _ _ κ).symm
          _ = 1 := by rw [one_div_mul_cancel hq0.ne', one_pow]
      have hpos_q : 0 ≤ q ^ κ := pow_nonneg hq0.le κ
      have h2n : (κ : ℝ) * q ^ κ * (2 / n) ≤ 1 := by nlinarith
      exact (le_div_iff₀ (div_pos zero_lt_two hn)).mpr h2n |>.trans_eq (by field_simp [hn.ne'])
    have hp_le1 : p ≤ 1 := pow_le_one₀ hq0.le hq1
    dsimp only [p]
    rw [pow_succ]
    have h1 : 2 * (κ : ℝ) * (q ^ κ * q) ≤ n := by
      have hmul := mul_le_mul_of_nonneg_left hκq (mul_nonneg zero_le_two hq0.le)
      linarith [show 2 * (κ : ℝ) * (q ^ κ * q) = 2 * q * ((κ : ℝ) * q ^ κ) by ring,
        show 2 * q * (n / 2) = q * n by ring,
        show q * n ≤ 1 * n by exact mul_le_mul_of_nonneg_right hq1 hn.le]
    linarith [show (2 * (κ : ℝ) + 15) * (q ^ κ * q) =
      2 * (κ : ℝ) * (q ^ κ * q) + 15 * p by dsimp [p]; rw [pow_succ]; ring]
  have hXr_bound : (R / (64 * S)) ^ (n * p) ≤ (2 : ℝ) ^ (2 * n ^ 2 + 4 * n) := by
    let Xr := R / (64 * S)
    have hXr1 : 1 ≤ Xr := (one_le_div (by positivity)).mpr (by linarith)
    have hXr_pos : 0 < Xr := lt_of_lt_of_le zero_lt_one hXr1
    let w := Real.log Xr
    have hw0 : 0 ≤ w := Real.log_nonneg hXr1
    have hw_bound : w * Xr ^ (-(1 / (n + 2))) ≤ n + 2 := by
      have hexp1 : w / (n + 2) + 1 ≤ Real.exp (w / (n + 2)) := Real.add_one_le_exp _
      have hrpow_exp : Xr ^ (-(1 / (n + 2))) = Real.exp (-(w / (n + 2))) := by
        rw [Real.rpow_def_of_pos hXr_pos]; congr 1; dsimp [w]; ring
      rw [hrpow_exp]
      have hmul := mul_le_mul_of_nonneg_right hexp1 (Real.exp_nonneg (-(w / (n + 2))))
      rw [add_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      have h1 : (w / (n + 2)) * Real.exp (-(w / (n + 2))) ≤ 1 := by
        linarith [Real.exp_pos (-(w / (n + 2)))]
      exact (div_le_one (by linarith : 0 < n + 2)).mp (h1.trans_eq' (by ring))
    have hlog_le : Real.log (Xr ^ (n * p)) ≤ Real.log 2 * (2 * n ^ 2 + 4 * n) := by
      rw [Real.log_rpow hXr_pos]
      have hp_Xr : p ≤ Xr ^ (-(1 / (n + 2))) := by
        rw [Real.rpow_neg hXr_pos.le, ← Real.inv_rpow hXr_pos.le, inv_div]; exact hp_le_rpow
      have hnp_w : n * p * w ≤ n * (n + 2) := by
        calc n * p * w = n * (w * p) := by ring
          _ ≤ n * (w * Xr ^ (-(1 / (n + 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_Xr hw0) hn.le
          _ ≤ n * (n + 2) := mul_le_mul_of_nonneg_left hw_bound hn.le
      have hlog2 : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc n * p * w ≤ n * (n + 2) := hnp_w
        _ = (n ^ 2 + 2 * n) * 1 := by ring
        _ ≤ (n ^ 2 + 2 * n) * (2 * Real.log 2) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = Real.log 2 * (2 * n ^ 2 + 4 * n) := by ring
    rw [← Real.exp_log (Real.rpow_pos_of_pos hXr_pos _), Real.rpow_def_of_pos zero_lt_two]
    exact Real.exp_le_exp.mpr hlog_le
  exact ⟨h2κ_le, h2κ_gt, hp_le_rpow, hp_le_theta, hκp_le, hXr_bound⟩

private lemma final_pointwise_algebra {n S R a mx τ p b_lvl a₀ : ℝ} {κ : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hS : 0 < S) (hR : 0 < R) (hmx : 0 < mx) (hτ : 0 < τ)
    (hτ_le_R2 : τ ≤ R ^ 2) (hb_pos : 0 < b_lvl) (hp_pos : 0 < p) (hp_le1 : p ≤ 1)
    (ha₀_nn : 0 ≤ a₀) (hp_le_theta : p ≤ theta S n R)
    (hκp_le : (2 * (κ : ℝ) + 15) * p ≤ n + 17)
    (hXr_bound : (R / (64 * S)) ^ (n * p) ≤ (2 : ℝ) ^ (2 * n ^ 2 + 4 * n))
    {A : ℝ} (hA_nn : 0 ≤ A)
    (hb_sq_le : b_lvl ^ 2 ≤ ((2 : ℝ) ^ (2 * κ + 15) / (mx * τ)) * A)
    (ha_kap : A ^ p ≤ (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
      (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀) :
    4 * b_lvl ^ 2 ≤ mvConst n S * (max 1 (a ^ (n / 2) / mx)) ^ (theta S n R) *
      (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) * a₀ := by
  have hb_pow_p : b_lvl ^ 2 ≤
      ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) / (mx ^ p * τ ^ p)) *
        (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
        (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀ := by
    have hrpow := Real.rpow_le_rpow (sq_nonneg b_lvl) hb_sq_le hp_pos.le
    have h2_id : (b_lvl ^ 2) ^ p = b_lvl ^ (2 * p) := by
      rw [← Real.rpow_natCast b_lvl 2, ← Real.rpow_mul hb_pos.le]; push_cast; rfl
    have hcoeff_id : (((2 : ℝ) ^ (2 * κ + 15) / (mx * τ)) * A) ^ p =
        ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) / (mx ^ p * τ ^ p)) * A ^ p := by
      rw [Real.mul_rpow (by positivity) hA_nn, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hmx.le hτ.le, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two]
      congr 3; push_cast; ring
    rw [h2_id, hcoeff_id] at hrpow
    have hmul_b := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hb_pos.le (2 * (1 - p)))
    have hblhs : b_lvl ^ (2 * (1 - p)) * b_lvl ^ (2 * p) = b_lvl ^ 2 := by
      rw [← Real.rpow_add hb_pos, show 2 * (1 - p) + 2 * p = ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hblhs] at hmul_b
    have hcancel_b : b_lvl ^ (2 * (1 - p)) *
        (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) =
        (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p) := by
      have hsplit : (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) =
          (1 / b_lvl ^ 2) ^ (1 - p) * (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [ha.ne', hb_pos.ne', hτ.ne']
      have h1b : b_lvl ^ (2 * (1 - p)) * (1 / b_lvl ^ 2) ^ (1 - p) = 1 := by
        rw [one_div, Real.inv_rpow (sq_nonneg b_lvl), ← Real.rpow_natCast b_lvl 2,
          ← Real.rpow_mul hb_pos.le, show ((2 : ℕ) : ℝ) * (1 - p) = 2 * (1 - p) by push_cast; ring,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hb_pos _).ne']
      rw [hsplit, ← mul_assoc, h1b, one_mul]
    calc b_lvl ^ 2
        ≤ b_lvl ^ (2 * (1 - p)) * (((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) / (mx ^ p * τ ^ p)) *
            A ^ p) := hmul_b
      _ ≤ b_lvl ^ (2 * (1 - p)) * (((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) / (mx ^ p * τ ^ p)) *
            ((2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
              (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_kap (by positivity))
            (Real.rpow_nonneg hb_pos.le _)
      _ = ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) / (mx ^ p * τ ^ p)) *
            (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
            (b_lvl ^ (2 * (1 - p)) *
              (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p)) * a₀ := by ring
      _ = ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) / (mx ^ p * τ ^ p)) *
            (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
            (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀ := by rw [hcancel_b]
  have hsplit_amt :
      (1 / (mx ^ p * τ ^ p)) * (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p) =
        (a ^ (n / 2) / mx) ^ p * τ ^ ((n / 2) * p) * (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) := by
    have ha_pos : 0 < a ^ (n / 2) := Real.rpow_pos_of_pos ha _
    have hτ_pos2 : 0 < τ ^ (n / 2 + 1) := Real.rpow_pos_of_pos hτ _
    have h1 : (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p) =
        ((a ^ (n / 2)) ^ (1 - p))⁻¹ * ((τ ^ (n / 2 + 1)) ^ (1 - p))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow ha_pos.le hτ_pos2.le, mul_inv]
    have ha_eq : ((a ^ (n / 2)) ^ (1 - p))⁻¹ = (a ^ (n / 2)) ^ p * (a ^ (n / 2))⁻¹ := by
      rw [← Real.rpow_neg ha_pos.le, ← Real.rpow_neg_one (a ^ (n / 2)),
        ← Real.rpow_add ha_pos]; congr 1; ring
    have hτ_eq : (τ ^ p)⁻¹ * ((τ ^ (n / 2 + 1)) ^ (1 - p))⁻¹ =
        τ ^ ((n / 2) * p) * (τ ^ (n / 2 + 1))⁻¹ := by
      rw [← Real.rpow_neg hτ.le, ← Real.rpow_neg hτ_pos2.le, ← Real.rpow_mul hτ.le,
        ← Real.rpow_add hτ, ← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]; congr 1; ring
    rw [h1, one_div (mx ^ p * τ ^ p), mul_inv, Real.div_rpow ha_pos.le hmx.le,
      div_eq_mul_inv ((a ^ (n / 2)) ^ p), one_div, mul_inv]
    calc (mx ^ p)⁻¹ * (τ ^ p)⁻¹ * (((a ^ (n / 2)) ^ (1 - p))⁻¹ * ((τ ^ (n / 2 + 1)) ^ (1 - p))⁻¹)
        = ((a ^ (n / 2)) ^ (1 - p))⁻¹ * (mx ^ p)⁻¹ *
            ((τ ^ p)⁻¹ * ((τ ^ (n / 2 + 1)) ^ (1 - p))⁻¹) := by ring
      _ = ((a ^ (n / 2)) ^ p * (a ^ (n / 2))⁻¹) * (mx ^ p)⁻¹ *
            (τ ^ ((n / 2) * p) * (τ ^ (n / 2 + 1))⁻¹) := by rw [ha_eq, hτ_eq]
      _ = (a ^ (n / 2)) ^ p * (mx ^ p)⁻¹ * τ ^ ((n / 2) * p) *
            ((a ^ (n / 2))⁻¹ * (τ ^ (n / 2 + 1))⁻¹) := by ring
  have hmax_bd : (a ^ (n / 2) / mx) ^ p ≤ (max 1 (a ^ (n / 2) / mx)) ^ (theta S n R) :=
    (Real.rpow_le_rpow (by positivity) (le_max_right 1 _) hp_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hp_le_theta)
  have hτ_bd : τ ^ ((n / 2) * p) ≤ (max 1 S) ^ n * (2 : ℝ) ^ (2 * n ^ 2 + 10 * n) := by
    have h1 : τ ^ ((n / 2) * p) ≤ R ^ (n * p) :=
      (Real.rpow_le_rpow hτ.le hτ_le_R2 (by positivity)).trans_eq (by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; congr 1; push_cast; ring)
    have hR_split : R ^ (n * p) = (64 * S) ^ (n * p) * (R / (64 * S)) ^ (n * p) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ R (by positivity)]
    have h64S_bd : (64 * S) ^ (n * p) ≤ (max 1 S) ^ n * (2 : ℝ) ^ (6 * n) := by
      have hbase : 64 * S ≤ (2 : ℝ) ^ 6 * max 1 S := by
        linarith [le_max_right 1 S, show (2 : ℝ) ^ 6 = 64 by norm_num]
      have hm1 : 1 ≤ (2 : ℝ) ^ 6 * max 1 S := by
        linarith [le_max_left 1 S, show (2 : ℝ) ^ 6 = 64 by norm_num]
      calc (64 * S) ^ (n * p)
          ≤ ((2 : ℝ) ^ 6 * max 1 S) ^ (n * p) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ ≤ ((2 : ℝ) ^ 6 * max 1 S) ^ n := Real.rpow_le_rpow_of_exponent_le hm1 (by nlinarith)
        _ = (max 1 S) ^ n * (2 : ℝ) ^ (6 * n) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul zero_le_two, mul_comm]
            congr 2
    calc τ ^ ((n / 2) * p)
        ≤ (64 * S) ^ (n * p) * (R / (64 * S)) ^ (n * p) := h1.trans_eq hR_split
      _ ≤ ((max 1 S) ^ n * (2 : ℝ) ^ (6 * n)) * (2 : ℝ) ^ (2 * n ^ 2 + 4 * n) :=
          mul_le_mul h64S_bd hXr_bound (by positivity) (by positivity)
      _ = (max 1 S) ^ n * (2 : ℝ) ^ (2 * n ^ 2 + 10 * n) := by
          rw [mul_assoc, ← Real.rpow_add zero_lt_two]; congr 2; ring
  have h2_total :
      4 * ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) * (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
        (2 : ℝ) ^ (2 * n ^ 2 + 10 * n)) ≤ (2 : ℝ) ^ (4 * n ^ 2 + 18 * n + 42) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [sq_nonneg n])
  rw [mvConst_def]
  calc 4 * b_lvl ^ 2
      ≤ 4 * (((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) / (mx ^ p * τ ^ p)) *
          (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
          (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀) :=
        mul_le_mul_of_nonneg_left hb_pow_p (by norm_num)
    _ = (4 * ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) * (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23))) *
          ((1 / (mx ^ p * τ ^ p)) * (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) ^ (1 - p)) * a₀ := by ring
    _ = (4 * ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) * (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23))) *
          ((a ^ (n / 2) / mx) ^ p * τ ^ ((n / 2) * p) *
            (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1)))) * a₀ := by rw [hsplit_amt]
    _ ≤ (4 * ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) * (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23))) *
          ((max 1 (a ^ (n / 2) / mx)) ^ (theta S n R) *
            ((max 1 S) ^ n * (2 : ℝ) ^ (2 * n ^ 2 + 10 * n)) *
            (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1)))) * a₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul hmax_bd hτ_bd (by positivity) (by positivity))
            (by positivity)) (by positivity)) ha₀_nn
    _ = (4 * ((2 : ℝ) ^ ((2 * (κ : ℝ) + 15) * p) * (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
          (2 : ℝ) ^ (2 * n ^ 2 + 10 * n))) * (max 1 S) ^ n *
          (max 1 (a ^ (n / 2) / mx)) ^ (theta S n R) *
          (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) * a₀ := by ring
    _ ≤ (2 : ℝ) ^ (4 * n ^ 2 + 18 * n + 42) * (max 1 S) ^ n *
          (max 1 (a ^ (n / 2) / mx)) ^ (theta S n R) *
          (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) * a₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2_total (by positivity)) (by positivity))
          (by positivity)) ha₀_nn
    _ = (max 1 S) ^ n * (2 : ℝ) ^ (4 * n ^ 2 + 18 * n + 42) *
          (max 1 (a ^ (n / 2) / mx)) ^ (theta S n R) *
          (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1))) * a₀ := by ring

private lemma step_coeff_bound {n a b_lvl τ q Δb ΔT gap : ℝ} (k : ℕ)
    (ha : 0 < a) (hb : 0 < b_lvl) (hτ : 0 < τ) (hq : 0 < q) (hq_inv : 1 / q = 1 + 2 / n)
    (hΔb : Δb = b_lvl * (1 / 2 : ℝ) ^ (k + 1)) (hΔT : 0 < ΔT)
    (hΔT_inv : 1 / ΔT ≤ 16 * (4 : ℝ) ^ k / τ)
    (hgap : 0 < gap) (hgap_inv : 1 / gap ^ 2 ≤ 64 * (4 : ℝ) ^ k / τ) :
    ((2 : ℝ) ^ (28 / n) / (a * Δb ^ (4 / n))) * (1 / ΔT + 1 / gap ^ 2) ^ (1 + 2 / n) ≤
      ((2 : ℝ) ^ (32 / n + 7 / q) / (a * b_lvl ^ (4 / n) * τ ^ (1 / q))) *
        (2 : ℝ) ^ ((4 / q) * (k : ℝ)) := by
  have hb_fac : (2 : ℝ) ^ (28 / n) / (a * Δb ^ (4 / n)) ≤
      ((2 : ℝ) ^ (32 / n) / (a * b_lvl ^ (4 / n))) * (2 : ℝ) ^ ((2 / q) * (k : ℝ)) := by
    have hb_pow : Δb ^ (4 / n) = b_lvl ^ (4 / n) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (4 / n)) := by
      rw [hΔb, one_div_pow 2 (k + 1), mul_one_div, Real.div_rpow hb.le (pow_nonneg zero_le_two _),
        ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two]
    rw [hb_pow, ← mul_div_assoc, div_div_eq_mul_div, ← Real.rpow_add zero_lt_two,
      div_mul_eq_mul_div, ← Real.rpow_add zero_lt_two]
    have h4n_le : 4 / n ≤ 2 / q := by
      rw [show 2 / q = 2 * (1 / q) by ring, hq_inv]
      linarith [show 2 * (1 + 2 / n) = 2 + 4 / n by ring]
    have hexp_le : 28 / n + ((k + 1 : ℕ) : ℝ) * (4 / n) ≤ 32 / n + (2 / q) * (k : ℝ) := by
      push_cast
      have hmul_k := mul_le_mul_of_nonneg_left h4n_le (Nat.cast_nonneg k)
      linarith [show 28 / n + ((k : ℝ) + 1) * (4 / n) = 32 / n + (k : ℝ) * (4 / n) by ring,
        show (2 / q) * (k : ℝ) = (k : ℝ) * (2 / q) by ring]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le)
      (mul_nonneg ha.le (Real.rpow_nonneg hb.le _))
  have hP_fac : (1 / ΔT + 1 / gap ^ 2) ^ (1 / q) ≤
      ((2 : ℝ) ^ (7 / q) / τ ^ (1 / q)) * (2 : ℝ) ^ ((2 / q) * (k : ℝ)) := by
    have hsum_le : 1 / ΔT + 1 / gap ^ 2 ≤ 128 * (4 : ℝ) ^ k / τ := by
      have hnn : 0 ≤ (4 : ℝ) ^ k / τ := by positivity
      calc 1 / ΔT + 1 / gap ^ 2
          ≤ 16 * (4 : ℝ) ^ k / τ + 64 * (4 : ℝ) ^ k / τ := add_le_add hΔT_inv hgap_inv
        _ = 80 * ((4 : ℝ) ^ k / τ) := by ring
        _ ≤ 128 * ((4 : ℝ) ^ k / τ) := by linarith
        _ = 128 * (4 : ℝ) ^ k / τ := by ring
    have h128 : (128 : ℝ) ^ (1 / q) = (2 : ℝ) ^ (7 / q) := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← Real.rpow_natCast (2 : ℝ) 7,
        ← Real.rpow_mul zero_le_two]; congr 1; ring
    have h4k : ((4 : ℝ) ^ k) ^ (1 / q) = (2 : ℝ) ^ ((2 / q) * (k : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
    calc (1 / ΔT + 1 / gap ^ 2) ^ (1 / q)
        ≤ (128 * (4 : ℝ) ^ k / τ) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
      _ = 128 ^ (1 / q) * ((4 : ℝ) ^ k) ^ (1 / q) / τ ^ (1 / q) := by
          rw [Real.div_rpow (by positivity) hτ.le, Real.mul_rpow (by norm_num) (by positivity)]
      _ = ((2 : ℝ) ^ (7 / q) / τ ^ (1 / q)) * (2 : ℝ) ^ ((2 / q) * (k : ℝ)) := by
          rw [h128, h4k]; ring
  rw [← hq_inv]
  refine (mul_le_mul hb_fac hP_fac (by positivity) (by positivity)).trans_eq ?_
  calc (((2 : ℝ) ^ (32 / n) / (a * b_lvl ^ (4 / n))) * (2 : ℝ) ^ ((2 / q) * (k : ℝ))) *
        (((2 : ℝ) ^ (7 / q) / τ ^ (1 / q)) * (2 : ℝ) ^ ((2 / q) * (k : ℝ)))
      = (((2 : ℝ) ^ (32 / n) * (2 : ℝ) ^ (7 / q)) / (a * b_lvl ^ (4 / n) * τ ^ (1 / q))) *
          ((2 : ℝ) ^ ((2 / q) * (k : ℝ)) * (2 : ℝ) ^ ((2 / q) * (k : ℝ))) := by ring
    _ = ((2 : ℝ) ^ (32 / n + 7 / q) / (a * b_lvl ^ (4 / n) * τ ^ (1 / q))) *
          (2 : ℝ) ^ ((4 / q) * (k : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 3; ring

private lemma end_point_algebra {R τ mx b_lvl A gap ΔT : ℝ} (κ : ℕ)
    (hR : 0 < R) (hτ : 0 < τ) (hmx : 0 < mx) (hτ_R2 : τ ≤ R ^ 2)
    (hA_nn : 0 ≤ A) (hΔT : τ / 6 ≤ ΔT) (hgap : R / (8 * (2 : ℝ) ^ κ) ≤ gap)
    (hpt : mx * b_lvl ^ 2 ≤ (2 : ℝ) ^ 8 * (1 / ΔT + 1 / gap ^ 2) * A) :
    b_lvl ^ 2 ≤ ((2 : ℝ) ^ (2 * κ + 15) / (mx * τ)) * A := by
  have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ κ := one_le_pow₀ (by norm_num)
  have h6_64 : 6 ≤ 64 * (4 : ℝ) ^ κ := by linarith
  have h1 : 1 / ΔT ≤ 64 * (4 : ℝ) ^ κ / τ :=
    (one_div_le_one_div_of_le (by positivity) hΔT).trans
      ((by ring : 1 / (τ / 6) = 6 / τ).trans_le (div_le_div_of_nonneg_right h6_64 hτ.le))
  have h2 : 1 / gap ^ 2 ≤ 64 * (4 : ℝ) ^ κ / τ := by
    calc 1 / gap ^ 2
        ≤ 1 / (R / (8 * (2 : ℝ) ^ κ)) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hgap 2)
      _ = 64 * (4 : ℝ) ^ κ / R ^ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
          field_simp [hR.ne']; ring
      _ ≤ 64 * (4 : ℝ) ^ κ / τ := div_le_div_of_nonneg_left (by positivity) hτ hτ_R2
  have h128 : (128 : ℝ) * (4 : ℝ) ^ κ = (2 : ℝ) ^ (2 * κ + 7) := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num,
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have hP : 1 / ΔT + 1 / gap ^ 2 ≤ (2 : ℝ) ^ (2 * κ + 7) / τ :=
    (add_le_add h1 h2).trans_eq (by rw [← h128]; ring)
  have h215 : (2 : ℝ) ^ 8 * ((2 : ℝ) ^ (2 * κ + 7) / τ) = (2 : ℝ) ^ (2 * κ + 15) / τ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add, div_eq_mul_inv]; congr 2; ring
  have hcomb : mx * b_lvl ^ 2 ≤ ((2 : ℝ) ^ (2 * κ + 15) / τ) * A :=
    hpt.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (by positivity)) hA_nn).trans_eq (by rw [h215]))
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hmx hτ),
    show b_lvl ^ 2 * (mx * τ) = (mx * b_lvl ^ 2) * τ by ring]
  exact (le_div_iff₀ hτ).mp (hcomb.trans_eq (div_mul_eq_mul_div _ _ _))

/-- **De Giorgi-Grigor'yan $\ell^2$-Mean Value Inequality on $[T/2, T]$**: if $a, n > 0$,
$R \ge 288 S$, $T > 0$, the relative Faber-Krahn inequality $\lambda(U) \ge a \, m(U)^{-2 / n}$
holds for all nonempty $U \subseteq B_x(R)$, and $u \ge 0$ is a heat subsolution on
$[T/2, T] \times B_x(R)$, then
$u_T(x)^2 \le C_{n, S} \bigl[1 \vee \frac{a^{n / 2}}{m(x)}\bigr]^{\theta(n, R)}
\frac{1}{a^{n / 2} (T \wedge R^2)^{n / 2 + 1}} \int_{T/2}^T \sum_{y \in B_x(R)} m(y) u_t(y)^2
\,\mathrm{d}t$. -/
theorem mean_value_inequality_half {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {a n R T : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hR : 288 * jumpSize b ρ ≤ R) (hT : 0 < T)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x R →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U)
    {u : ℝ → X → ℝ} (hu_nn : ∀ t ∈ Set.Icc (T / 2) T, ∀ y, 0 ≤ u t y)
    (hu : IsHeatSubsolutionOn b m (T / 2) T (intrinsicBall ρ x R) u) :
    (u T x) ^ 2 ≤
      mvConst n (jumpSize b ρ) *
        (max 1 (a ^ (n / 2) / m x)) ^ (theta (jumpSize b ρ) n R) *
        (1 / (a ^ (n / 2) * (min T (R ^ 2)) ^ (n / 2 + 1))) *
        ∫ t in (T / 2)..T, ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2 := by
  let S := jumpSize b ρ
  have hS_pos : 0 < S := jumpSize_pos_of_faberKrahn hG x ha
    ((mul_nonneg (by norm_num) (jumpSize_nonneg b ρ)).trans hR) hFK
  have hR_pos : 0 < R := by dsimp [S] at hS_pos hR; linarith
  let τ := min T (R ^ 2)
  have hτ_pos : 0 < τ := lt_min hT (sq_pos_of_pos hR_pos)
  have hτ_le_T : τ ≤ T := min_le_left _ _
  have hτ_le_R2 : τ ≤ R ^ 2 := min_le_right _ _
  let a₀ := ∫ t in (T / 2)..T, ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2
  have ha₀_nn : 0 ≤ a₀ := intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hG.hm.nonneg y) (sq_nonneg _)
  rcases eq_or_lt_of_le (hu_nn T ⟨by linarith, le_rfl⟩ x) with hu0 | hu_pos
  · rw [← hu0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mvConst_pos n S).le
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
      (div_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg ha.le _)
        (Real.rpow_nonneg hτ_pos.le _)))) ha₀_nn
  · let b_lvl := u T x / 2
    have hb_pos : 0 < b_lvl := div_pos hu_pos zero_lt_two
    let q := n / (n + 2)
    have hq_pos : 0 < q := div_pos hn (by linarith)
    have hq_lt1 : q < 1 := (div_lt_one (by linarith : 0 < n + 2)).mpr (by linarith)
    have hq_inv : 1 / q = 1 + 2 / n := by dsimp [q]; field_simp [hn.ne']
    have hex_κ : ∃ (κ : ℕ) (p : ℝ), p = q ^ (κ + 1) ∧
        (2 : ℝ) ^ κ ≤ (1 / 8) * Real.sqrt (R / S) ∧
        p ≤ theta S n R ∧ (2 * (κ : ℝ) + 15) * p ≤ n + 17 ∧
        (R / (64 * S)) ^ (n * p) ≤ (2 : ℝ) ^ (2 * n ^ 2 + 4 * n) := by
      obtain ⟨h1, _, _, h4, h5, h6⟩ := iteration_exponent_bounds hn hS_pos hR
      exact ⟨Int.toNat ⌊Real.logb 2 ((1 / 8) * Real.sqrt (R / S))⌋, _, rfl, h1, h4, h5, h6⟩
    obtain ⟨κ, p, hp_def, h2κ_le, hp_le_theta, hκp_le, hXr_bound⟩ := hex_κ
    have hp_pos : 0 < p := hp_def ▸ pow_pos hq_pos _
    have hp_le1 : p ≤ 1 := hp_def ▸ pow_le_one₀ hq_pos.le hq_lt1.le
    let R_seq : ℕ → ℝ := fun k ↦ (1 + (1 / 2 : ℝ) ^ k) * (R / 2)
    let b_seq : ℕ → ℝ := fun k ↦ (1 - (1 / 2 : ℝ) ^ k) * b_lvl
    let T_seq : ℕ → ℝ := fun k ↦ T / 2 + τ * (1 - (1 / 4 : ℝ) ^ k) / 12
    let a_seq : ℕ → ℝ := fun k ↦
      ∫ s in (T_seq k)..T, ∑ y ∈ ballFinset hG x (R_seq k), m y * (max (u s y - b_seq k) 0) ^ 2
    have hR_step : ∀ k : ℕ, R_seq k - R_seq (k + 1) = (R / 4) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp only [R_seq]; rw [pow_succ]; ring
    have hb_step : ∀ k : ℕ, b_seq (k + 1) - b_seq k = b_lvl * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
      dsimp only [b_seq]; rw [pow_succ]; ring
    have hT_step : ∀ k : ℕ, T_seq (k + 1) - T_seq k = (τ / 16) * (1 / 4 : ℝ) ^ k := fun k ↦ by
      dsimp only [T_seq]; rw [pow_succ]; ring
    have hT_bounds : ∀ k : ℕ, T / 2 ≤ T_seq k ∧ T_seq k ≤ (5 / 6) * T := fun k ↦ by
      dsimp only [T_seq]
      have h4_nn : 0 ≤ (1 / 4 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have h4_le1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact ⟨by nlinarith, by linarith [show τ * (1 - (1 / 4 : ℝ) ^ k) / 12 ≤ T / 3 by nlinarith]⟩
    have hR_gap : ∀ k ≤ κ, R / (8 * (2 : ℝ) ^ k) ≤ R_seq k - R_seq (k + 1) - 4 * S :=
      fun k hk ↦ by
        have hk_pow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ κ := pow_le_pow_right₀ one_le_two hk
        have hsqrt_le : Real.sqrt (R / S) ≤ R / (4 * S) := by
          have h64 : 64 ≤ R / S := (le_div_iff₀ hS_pos).mpr (by linarith)
          have hsq : (4 * Real.sqrt (R / S)) ^ 2 ≤ (R / S) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
          have h4 : 4 * Real.sqrt (R / S) ≤ R / S := by nlinarith [Real.sqrt_nonneg (R / S)]
          rw [le_div_iff₀ (by positivity)]
          calc Real.sqrt (R / S) * (4 * S) = (4 * Real.sqrt (R / S)) * S := by ring
            _ ≤ (R / S) * S := mul_le_mul_of_nonneg_right h4 hS_pos.le
            _ = R := div_mul_cancel₀ R hS_pos.ne'
        have h2 : (2 : ℝ) ^ k ≤ R / (32 * S) :=
          (hk_pow.trans h2κ_le).trans
            ((mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (by ring))
        have h8S : 8 * S ≤ R / (4 * (2 : ℝ) ^ k) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [(le_div_iff₀ (by positivity : 0 < 32 * S)).mp h2,
            show 8 * S * (4 * (2 : ℝ) ^ k) = (2 : ℝ) ^ k * (32 * S) by ring]
        rw [hR_step k]
        have heq1 : (R / 4) * (1 / 2 : ℝ) ^ k = R / (4 * (2 : ℝ) ^ k) := by
          rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        linarith [show R / (8 * (2 : ℝ) ^ k) = R / (4 * (2 : ℝ) ^ k) / 2 by ring]
    let B_base := (2 : ℝ) ^ (32 / n + 7 / q) / (a * b_lvl ^ (4 / n) * τ ^ (1 / q))
    have hB_pos : 0 < B_base := by dsimp [B_base]; positivity
    have ha_seq_nn : ∀ m : ℕ, 0 ≤ a_seq m := fun m ↦
      intervalIntegral.integral_nonneg_of_forall (by linarith [(hT_bounds m).2]) fun _ ↦
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (hG.hm.nonneg y) (sq_nonneg _)
    have ha_step : ∀ k ≤ κ, a_seq (k + 1) ≤
        B_base * (2 : ℝ) ^ ((4 / q) * (k : ℝ)) * (a_seq k) ^ (1 / q) := fun k hk ↦ by
      have hgap_k := hR_gap k hk
      have hgap_pos : 0 < R_seq k - R_seq (k + 1) - 4 * S :=
        lt_of_lt_of_le (by positivity) hgap_k
      have hR_le_R : R_seq k ≤ R := by
        dsimp only [R_seq]
        nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)]
      have ht₁₂ : T_seq k < T_seq (k + 1) := by
        linarith [hT_step k, show 0 < (τ / 16) * (1 / 4 : ℝ) ^ k by positivity]
      have hb_lt : b_seq k < b_seq (k + 1) := by
        linarith [hb_step k, show 0 < b_lvl * (1 / 2 : ℝ) ^ (k + 1) by positivity]
      have hel := de_giorgi_elementary_step hG x (b₁ := b_seq k) (b₂ := b_seq (k + 1))
        (r₁ := R_seq k) (r₂ := R_seq (k + 1)) (t₁ := T_seq k) (t₂ := T_seq (k + 1)) (T := T)
        (a := a) (n := n) hb_lt (by dsimp [R_seq]; positivity)
        (by dsimp [S] at hgap_pos; linarith) ht₁₂ (by linarith [(hT_bounds (k + 1)).2]) ha hn
        (fun U hU hUR ↦ hFK U hU (hUR.trans (intrinsicBall_mono hR_le_R)))
        (hu.mono (hT_bounds k).1 le_rfl (intrinsicBall_mono hR_le_R))
      have hΔT_inv : 1 / (T_seq (k + 1) - T_seq k) ≤ 16 * (4 : ℝ) ^ k / τ := by
        refine le_of_eq ?_
        rw [hT_step k, one_div_pow 4 k]; field_simp [hτ_pos.ne']
      have hgap_inv : 1 / (R_seq k - R_seq (k + 1) - 4 * S) ^ 2 ≤ 64 * (4 : ℝ) ^ k / τ := by
        calc 1 / (R_seq k - R_seq (k + 1) - 4 * S) ^ 2
            ≤ 1 / (R / (8 * (2 : ℝ) ^ k)) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hgap_k 2)
          _ = 64 * (4 : ℝ) ^ k / R ^ 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
              field_simp [hR_pos.ne']; ring
          _ ≤ 64 * (4 : ℝ) ^ k / τ := div_le_div_of_nonneg_left (by positivity) hτ_pos hτ_le_R2
      have hcf := step_coeff_bound k ha hb_pos hτ_pos hq_pos hq_inv (hb_step k)
        (sub_pos.mpr ht₁₂) hΔT_inv hgap_pos hgap_inv
      exact hel.trans ((by rw [← hq_inv] : _ * (a_seq k) ^ (1 + 2 / n) = _ * (a_seq k) ^ (1 / q)) ▸
        mul_le_mul_of_nonneg_right hcf (Real.rpow_nonneg (ha_seq_nn k) _))
    have ha_seq0 : a_seq 0 = a₀ := by
      dsimp only [a_seq, T_seq, R_seq, b_seq, a₀]
      rw [show T / 2 + τ * (1 - (1 / 4 : ℝ) ^ 0) / 12 = T / 2 by ring,
        show (1 + (1 / 2 : ℝ) ^ 0) * (R / 2) = R by ring,
        show (1 - (1 / 2 : ℝ) ^ 0) * b_lvl = 0 by ring]
      refine intervalIntegral.integral_congr fun s hs ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Set.uIcc_of_le (by linarith : T / 2 ≤ T)] at hs
      rw [sub_zero, max_eq_left (hu_nn s hs y)]
    have ha_kap : (a_seq (κ + 1)) ^ p ≤
        (2 : ℝ) ^ (n ^ 2 + (11 / 2) * n + 23) *
          (1 / (a ^ (n / 2) * b_lvl ^ 2 * τ ^ (n / 2 + 1))) ^ (1 - p) * a₀ := by
      rw [hp_def]
      have h1 := iter_recurrence_bound hB_pos hq_pos ha_seq_nn ha_seq0 ha_step (κ + 1) le_rfl
      rw [geom_sum_q_eq n hn (κ + 1)] at h1
      have hsum2_4 : 4 * ∑ k ∈ Finset.range (κ + 1), (k : ℝ) * q ^ k ≤ n ^ 2 + 2 * n :=
        (mul_le_mul_of_nonneg_left (geom_sum_mul_q_le n hn (κ + 1)) (by norm_num)).trans_eq
          (by ring)
      exact terminal_iter_bound hn ha hb_pos hτ_pos hq_pos hq_inv (pow_pos hq_pos (κ + 1))
        ha₀_nn hsum2_4 h1
    have hR_kap_gt : R / (8 * (2 : ℝ) ^ κ) ≤ R_seq (κ + 1) - R / 2 - S := by
      have hdiff_eq : R_seq (κ + 1) - R / 2 = R_seq κ - R_seq (κ + 1) := by
        dsimp only [R_seq]; rw [pow_succ]; ring
      linarith [hR_gap κ le_rfl]
    have hR_kap_le_R : R_seq (κ + 1) ≤ R := by
      dsimp only [R_seq]
      nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := κ + 1)]
    have hR_kap_strict : R / 2 + jumpSize b ρ < R_seq (κ + 1) := by
      have hpos : 0 < R / (8 * (2 : ℝ) ^ κ) := by positivity
      dsimp only [S] at hR_kap_gt; linarith
    have hpt_end := elementary_point_estimate hG x (b₁ := b_seq (κ + 1)) (b₂ := b_lvl)
      (r₁ := R_seq (κ + 1)) (r₂ := R / 2) (t₁ := T_seq (κ + 1)) (T := T)
      (mul_le_of_le_one_left hb_pos.le (sub_le_self 1 (pow_nonneg (by norm_num) (κ + 1))))
      (div_nonneg hR_pos.le zero_le_two) hR_kap_strict
      ((hT_bounds (κ + 1)).2.trans_lt (by linarith : (5 / 6) * T < T))
      (hu.mono (hT_bounds (κ + 1)).1 le_rfl (intrinsicBall_mono hR_kap_le_R))
    rw [show max (u T x - b_lvl) 0 = b_lvl by
      rw [show u T x - b_lvl = b_lvl by dsimp only [b_lvl]; ring, max_eq_left hb_pos.le]] at hpt_end
    have hT_sub : τ / 6 ≤ T - T_seq (κ + 1) :=
      (div_le_div_of_nonneg_right hτ_le_T (by norm_num)).trans
        ((by ring : T / 6 = T - (5 / 6) * T).trans_le (sub_le_sub_left (hT_bounds (κ + 1)).2 T))
    have hb_sq_le := end_point_algebra κ hR_pos hτ_pos (hG.hm x) hτ_le_R2
      (ha_seq_nn (κ + 1)) hT_sub hR_kap_gt hpt_end
    rw [show (u T x) ^ 2 = 4 * b_lvl ^ 2 by dsimp only [b_lvl]; ring]
    exact final_pointwise_algebra ha hn hS_pos hR_pos (hG.hm x) hτ_pos hτ_le_R2 hb_pos hp_pos
      hp_le1 ha₀_nn hp_le_theta hκp_le hXr_bound (ha_seq_nn (κ + 1)) hb_sq_le ha_kap

/-- **De Giorgi-Grigor'yan $\ell^2$-Mean Value Inequality on $(0, T]$**: if $a, n > 0$,
$R \ge 288 S$, $T > 0$, the relative Faber-Krahn inequality $\lambda(U) \ge a \, m(U)^{-2 / n}$
holds for all nonempty $U \subseteq B_x(R)$, and $u \ge 0$ is a heat subsolution on
$[\varepsilon, T] \times B_x(R)$ for every $\varepsilon \in (0, T)$ with
$t \mapsto \sum_{y \in B_x(R)} m(y) u_t(y)^2$ integrable on $[0, T]$, then
$u_T(x)^2 \le C_{n, S} \bigl[1 \vee \frac{a^{n / 2}}{m(x)}\bigr]^{\theta(n, R)}
\frac{1}{a^{n / 2} (T \wedge R^2)^{n / 2 + 1}} \int_0^T \sum_{y \in B_x(R)} m(y) u_t(y)^2
\,\mathrm{d}t$. -/
theorem mean_value_inequality {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {a n R T : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hR : 288 * jumpSize b ρ ≤ R) (hT : 0 < T)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x R →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U)
    {u : ℝ → X → ℝ} (hu_nn : ∀ t ∈ Set.Ioc 0 T, ∀ y, 0 ≤ u t y)
    (hu_int : IntervalIntegrable
      (fun t ↦ ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2) MeasureTheory.volume 0 T)
    (hu : ∀ ε ∈ Set.Ioo 0 T, IsHeatSubsolutionOn b m ε T (intrinsicBall ρ x R) u) :
    (u T x) ^ 2 ≤
      mvConst n (jumpSize b ρ) *
        (max 1 (a ^ (n / 2) / m x)) ^ (theta (jumpSize b ρ) n R) *
        (1 / (a ^ (n / 2) * (min T (R ^ 2)) ^ (n / 2 + 1))) *
        ∫ t in (0 : ℝ)..T, ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2 := by
  have hS_pos : 0 < jumpSize b ρ := jumpSize_pos_of_faberKrahn hG x ha
    ((mul_nonneg (by norm_num) (jumpSize_nonneg b ρ)).trans hR) hFK
  have hR_pos : 0 < R := by linarith
  have hτ_pos : 0 < min T (R ^ 2) := lt_min hT (sq_pos_of_pos hR_pos)
  have hhalf := mean_value_inequality_half hG x ha hn hR hT hFK
    (fun t ht y ↦ hu_nn t ⟨by linarith [ht.1], ht.2⟩ y)
    (hu (T / 2) ⟨by linarith, by linarith⟩)
  have hmid : T / 2 ∈ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hT.le]; exact ⟨by linarith, by linarith⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (b := T / 2)
    (hu_int.mono_set (Set.uIcc_subset_uIcc_left hmid))
    (hu_int.mono_set (Set.uIcc_subset_uIcc_right hmid))
  have hhead_nn : 0 ≤ ∫ t in (0 : ℝ)..(T / 2), ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hG.hm.nonneg y) (sq_nonneg _)
  have hint_le : (∫ t in (T / 2)..T, ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2) ≤
      ∫ t in (0 : ℝ)..T, ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2 := by linarith
  have hfac_nn : 0 ≤ mvConst n (jumpSize b ρ) *
      (max 1 (a ^ (n / 2) / m x)) ^ (theta (jumpSize b ρ) n R) *
      (1 / (a ^ (n / 2) * (min T (R ^ 2)) ^ (n / 2 + 1))) :=
    mul_nonneg (mul_nonneg (mvConst_pos n _).le
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
      (div_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg ha.le _)
        (Real.rpow_nonneg hτ_pos.le _)))
  exact hhalf.trans (mul_le_mul_of_nonneg_left hint_le hfac_nn)

/-- Closed-interval specialization of `mean_value_inequality` for heat subsolutions on
$[0, T] \times B_x(R)$. -/
theorem mean_value_inequality_Icc {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {a n R T : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hR : 288 * jumpSize b ρ ≤ R) (hT : 0 < T)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x R →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U)
    {u : ℝ → X → ℝ} (hu_nn : ∀ t ∈ Set.Icc 0 T, ∀ y, 0 ≤ u t y)
    (hu : IsHeatSubsolutionOn b m 0 T (intrinsicBall ρ x R) u) :
    (u T x) ^ 2 ≤
      mvConst n (jumpSize b ρ) *
        (max 1 (a ^ (n / 2) / m x)) ^ (theta (jumpSize b ρ) n R) *
        (1 / (a ^ (n / 2) * (min T (R ^ 2)) ^ (n / 2 + 1))) *
        ∫ t in (0 : ℝ)..T, ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2 := by
  have hu_int : IntervalIntegrable
      (fun t ↦ ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2) MeasureTheory.volume 0 T :=
    (continuousOn_finset_sum (ballFinset hG x R) fun y _ ↦
      continuousOn_const.mul ((hu.1 y).pow 2)).intervalIntegrable_of_Icc hT.le
  exact mean_value_inequality hG x ha hn hR hT hFK
    (fun t ht y ↦ hu_nn t ⟨ht.1.le, ht.2⟩ y) hu_int
    (fun ε hε ↦ hu.mono hε.1.le le_rfl Set.Subset.rfl)

/-- Existential form of the De Giorgi-Grigor'yan $\ell^2$-mean value inequality on $(0, T]$,
exhibiting a constant $C = C(n, S) > 0$ independent of $x, a, R, T, u$. -/
theorem exists_mean_value_inequality (n S : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type*} {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
        (hG : IsIntrinsicPathMetric b m ρ), jumpSize b ρ = S →
        ∀ (x : X) {a R T : ℝ},
          0 < a → 0 < n → 288 * S ≤ R → 0 < T →
          (∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x R →
            a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) →
          ∀ {u : ℝ → X → ℝ},
            (∀ t ∈ Set.Ioc 0 T, ∀ y, 0 ≤ u t y) →
            IntervalIntegrable
              (fun t ↦ ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2) MeasureTheory.volume 0 T →
            (∀ ε ∈ Set.Ioo 0 T, IsHeatSubsolutionOn b m ε T (intrinsicBall ρ x R) u) →
            (u T x) ^ 2 ≤
              C * (max 1 (a ^ (n / 2) / m x)) ^ (theta S n R) *
                (1 / (a ^ (n / 2) * (min T (R ^ 2)) ^ (n / 2 + 1))) *
                ∫ t in (0 : ℝ)..T, ∑ y ∈ ballFinset hG x R, m y * (u t y) ^ 2 :=
  ⟨mvConst n S, mvConst_pos n S,
    fun {X b m ρ} hG hS x {a R T} ha hn hR hT hFK {u} hu_nn hu_int hu ↦ by
      subst hS; exact mean_value_inequality hG x ha hn hR hT hFK hu_nn hu_int hu⟩

end MeanValueInequality

end Papers.arxiv_2410_11715

end
