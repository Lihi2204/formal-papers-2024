/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ouyang, Jane Ye, Binbin Zhang, "New
   Second-Order Optimality Conditions for Directional Optimality of a General Set-Constrained
   Optimization Problem", arXiv:2404.17696, https://arxiv.org/abs/2404.17696, DOI:
   https://doi.org/10.1137/24m1657493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_17696.Defs

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2404_17696.AbstractOptimality
import Papers.arxiv_2404_17696.SecondOrderGeometry
import Papers.arxiv_2404_17696.SufficientConditions

/-!
# Concrete Variational-Analytic and Optimality Examples

Formalizes the concrete two-dimensional examples of Ouyang, Ye, and Zhang (`arXiv:2404.17696`),
using standard Lean axioms only:
- Example 2.5 (`\label{ff1j}`, `main.tex:377-381`): cusp $x_1^2 - x_2^3 = 0$, strict inclusion
  $N_{T_S''(0; e_2)}(w) \subsetneq N_S(0; e_2)$.
- Example 3.3 (`\label{1j}`, `main.tex:624-627`): necessity of $\nabla f(\bar x) d = 0$ in the
  directional first-order necessary condition on $\mathbb{R}_+^2$.
- Example 3.5 (`\label{fj2}`, `main.tex:665-674`): strictly positive infimum in the primary
  second-order necessary condition on $\mathbb{R}_+^2$.
- Example 4.16 (`\label{ccff}`, `main.tex:1061-1090`): directional and global second-order growth
  and local optimality via explicit second-order sufficient conditions, plus the cusp variant with
  empty outer second-order tangent set (`main.tex:1090`).
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2404_17696

/-! ### Private Two-Dimensional Helpers -/

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma e2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma e2_coord_tendsto {u : ℕ → E2} {v : E2} (h : Tendsto u atTop (𝓝 v)) (i : Fin 2) :
    Tendsto (fun k ↦ u k i) atTop (𝓝 (v i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).tendsto v).comp h

private lemma e2_tendsto_of_coords {u : ℕ → E2} {v : E2}
    (h0 : Tendsto (fun k ↦ u k 0) atTop (𝓝 (v 0)))
    (h1 : Tendsto (fun k ↦ u k 1) atTop (𝓝 (v 1))) :
    Tendsto u atTop (𝓝 v) := by
  have heq : ∀ x : E2, x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun x ↦
    e2_ext (by simp) (by simp)
  rw [heq v]
  exact ((h0.smul_const _).add (h1.smul_const _)).congr fun k ↦ (heq (u k)).symm

private lemma e2_inner (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma e2_coord_abs_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma e2_single_zero_ne_zero :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) ≠ 0 := fun h ↦ by
  have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) 0 = 0 := by simp [h]
  simp at h0

private lemma e2_single_one_ne_zero :
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2) ≠ 0 := fun h ↦ by
  have h1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2) 1 = 0 := by simp [h]
  simp at h1

private lemma inner_eq_zero_of_mem_innerFrechetNormalCone_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {x v u : E} {γ : ℝ → E}
    (hv : v ∈ VariationalAnalysis.innerFrechetNormalCone S x) (hγ0 : γ 0 = x)
    (hγS : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ S) (hderiv : HasDerivAt γ u 0) :
    ⟪v, u⟫_ℝ = 0 := by
  have hle_zero : ∀ c : ℝ, c = 1 ∨ c = -1 → ⟪v, c • u⟫_ℝ ≤ 0 := by
    intro c hc
    have hc_abs : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (‖u‖ + 1) := by positivity
    obtain ⟨_, hball⟩ := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hv
    obtain ⟨δ, hδ, hδ_ball⟩ := hball (ε / (‖u‖ + 1)) hε'
    have hcont : ContinuousAt γ 0 := hderiv.continuousAt
    have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        γ (c * s) ∈ S ∧ ‖γ (c * s) - x‖ < δ := by
      have hcs : Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hcont : Continuous (fun s : ℝ ↦ c * s) := by fun_prop
        simpa only [mul_zero] using
          (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ (c * s) ∈ S := hcs.eventually hγS
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖γ (c * s) - x‖ < δ := by
        have hlim : Tendsto (fun s : ℝ ↦ ‖γ (c * s) - x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [hγ0] using (((hcont.tendsto.comp hcs).sub_const x).norm)
        exact hlim.eventually (Iio_mem_nhds hδ)
      exact h1.and h2
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (γ (c * s) - x)) (𝓝[>] (0 : ℝ)) (𝓝 (c • u)) := by
      have hcomp : HasDerivAt (fun s : ℝ ↦ γ (c * s)) (c • u) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
        have hderiv0 : HasDerivAt γ u (c * 0) := by rwa [mul_zero]
        simpa [Function.comp_def] using hderiv0.scomp (0 : ℝ) h1
      have hq := (hasDerivAt_iff_tendsto.1 hcomp).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
      have heq : s⁻¹ • (γ (c * s) - x) - c • u = s⁻¹ • (γ (c * s) - x - s • (c • u)) := by
        rw [smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), sub_zero, Real.norm_eq_abs,
        abs_of_pos hs, mul_zero, hγ0]
    have hlim_in : Tendsto (fun s : ℝ ↦ ⟪v, s⁻¹ • (γ (c * s) - x)⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, c • u⟫_ℝ) :=
      (tendsto_const_nhds (x := v)).inner hslope
    have hlim_nm : Tendsto (fun s : ℝ ↦ (ε / (‖u‖ + 1)) * ‖s⁻¹ • (γ (c * s) - x)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ((ε / (‖u‖ + 1)) * ‖c • u‖)) :=
      tendsto_const_nhds.mul hslope.norm
    have hineq : ⟪v, c • u⟫_ℝ ≤ (ε / (‖u‖ + 1)) * ‖c • u‖ := by
      refine le_of_tendsto_of_tendsto hlim_in hlim_nm ?_
      filter_upwards [hnear, self_mem_nhdsWithin] with s hs hspos
      have hs_pos : (0 : ℝ) < s := hspos
      have h0 := hδ_ball (γ (c * s)) hs.1 hs.2
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le)]
      have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hs_pos.le)
      linarith
    have hbd : (ε / (‖u‖ + 1)) * ‖c • u‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, hc_abs, one_mul]
      have hle : ‖u‖ ≤ ‖u‖ + 1 := by linarith
      calc (ε / (‖u‖ + 1)) * ‖u‖ ≤ (ε / (‖u‖ + 1)) * (‖u‖ + 1) := by gcongr
        _ = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hpos := hle_zero 1 (Or.inl rfl)
  have hneg := hle_zero (-1) (Or.inr rfl)
  rw [one_smul] at hpos
  rw [neg_one_smul, inner_neg_right] at hneg
  linarith

private lemma cusp_asymp_seq (w : E2) :
    ∃ (t r : ℕ → ℝ) (wk : ℕ → E2),
      (∀ k, 0 < t k) ∧ (∀ k, 0 < r k) ∧
      Tendsto t atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) ∧
      Tendsto wk atTop (𝓝 w) ∧
      (∀ k, ((t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 0) ^ 2 =
        ((t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 1) ^ 3) ∧
      (0 ≤ w 0 → ∀ k, 0 ≤ (t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 0) := by
  let a : ℕ → ℝ := fun k ↦ if w 0 = 0 then 1 / ((k : ℝ) + 1) else w 0
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1 + |w 1|)
  let denom : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) * r k * w 1
  let t : ℕ → ℝ := fun k ↦ r k ^ 2 * a k ^ 2 / (4 * denom k ^ 3)
  let wk : ℕ → E2 := fun k ↦
    a k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have ha_ne : ∀ k, a k ≠ 0 := fun k ↦ by
    dsimp [a]; split_ifs with h
    · positivity
    · exact h
  have ha_lim : Tendsto a atTop (𝓝 (w 0)) := by
    by_cases h : w 0 = 0
    · simpa [a, h] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
    · simp [a, h]
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    dsimp [r]; have : 0 ≤ |w 1| := abs_nonneg _; positivity
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hr_pos k).le) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp [r]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [abs_nonneg (w 1)])
  have hden_ge : ∀ k, (1 / 2 : ℝ) ≤ denom k := fun k ↦ by
    have hmul : |r k * w 1| ≤ 1 := by
      rw [abs_mul, abs_of_pos (hr_pos k)]
      have hdiv : r k * |w 1| = |w 1| / ((k : ℝ) + 1 + |w 1|) := by dsimp [r]; ring
      rw [hdiv, div_le_one (by have : 0 ≤ |w 1| := abs_nonneg _; positivity)]
      linarith
    have h1 := (abs_le.1 hmul).1
    dsimp [denom]; linarith
  have hden_pos : ∀ k, 0 < denom k := fun k ↦ lt_of_lt_of_le (by norm_num) (hden_ge k)
  have hden_lim : Tendsto denom atTop (𝓝 1) := by
    simpa [denom] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((hr_lim.const_mul (1 / 2 : ℝ)).mul_const (w 1))
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by
    dsimp [t]; have := sq_pos_of_ne_zero (ha_ne k); have := hr_pos k; have := hden_pos k
    positivity
  have htr_lim : Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) := by
    have hquot : Tendsto (fun k ↦ r k * a k ^ 2 / (4 * denom k ^ 3)) atTop (𝓝 0) := by
      convert (hr_lim.mul (ha_lim.pow 2)).div ((hden_lim.pow 3).const_mul (4 : ℝ))
        (by norm_num) using 1
      ring
    refine hquot.congr fun k ↦ ?_
    dsimp [t]; field_simp [(hr_pos k).ne', (hden_pos k).ne']
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    simpa using (htr_lim.mul hr_lim).congr fun k ↦ div_mul_cancel₀ (t k) (hr_pos k).ne'
  have hwk_lim : Tendsto wk atTop (𝓝 w) :=
    e2_tendsto_of_coords (by simpa [wk] using ha_lim) (by simp [wk])
  refine ⟨t, r, wk, ht_pos, hr_pos, ht_lim, hr_lim, htr_lim, hwk_lim, fun k ↦ ?_, fun hw0 k ↦ ?_⟩
  · have hc0 : (t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 0 = (1 / 2 : ℝ) * t k * r k * a k := by
      simp [wk]
    have hc1 : (t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 1 = t k * denom k := by
      simp [wk, denom]; ring
    rw [hc0, hc1]
    have htk : 4 * denom k ^ 3 * t k = r k ^ 2 * a k ^ 2 := by
      dsimp [t]; field_simp [(hden_pos k).ne']
    calc ((1 / 2 : ℝ) * t k * r k * a k) ^ 2
        = (1 / 4 : ℝ) * t k ^ 2 * (r k ^ 2 * a k ^ 2) := by ring
      _ = (1 / 4 : ℝ) * t k ^ 2 * (4 * denom k ^ 3 * t k) := by rw [← htk]
      _ = (t k * denom k) ^ 3 := by ring
  · have ha_nonneg : 0 ≤ a k := by
      dsimp [a]; split_ifs
      · positivity
      · exact hw0
    have hc0 : (t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 0 = (1 / 2 : ℝ) * t k * r k * a k := by
      simp [wk]
    rw [hc0]; have := ht_pos k; have := hr_pos k; positivity

end Helpers

/-! ### Example 2.5: Cusp and Strict Normal-Cone Inclusion -/

section Example25

/-- The planar cusp curve $S = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_1^2 - x_2^3 = 0\}$. -/
def example25Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0) ^ 2 - (x 1) ^ 3 = 0}

/-- Definitional unfolding of `example25Set`. -/
theorem example25Set_def :
    example25Set = {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 - (x 1) ^ 3 = 0} := by rfl

/-- Membership characterization for `example25Set`. -/
@[simp]
theorem mem_example25Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ example25Set ↔ (x 0) ^ 2 - (x 1) ^ 3 = 0 := by
  rw [example25Set_def, mem_ofPred_eq]

/-- The cusp set $S = \{x \in \mathbb{R}^2 \mid x_1^2 - x_2^3 = 0\}$ is closed. -/
theorem isClosed_example25Set : IsClosed example25Set := by
  have hpre : example25Set =
      (fun x : E2 ↦ (x 0) ^ 2 - (x 1) ^ 3) ⁻¹' {0} := by ext x; simp
  rw [hpre]
  exact isClosed_singleton.preimage
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 3))

/-- The origin belongs to the cusp set $S$. -/
theorem zero_mem_example25Set : (0 : EuclideanSpace ℝ (Fin 2)) ∈ example25Set := by
  simp

/-- The contingent cone to the cusp $S$ at the origin is the nonnegative vertical ray
$\mathbb{R}_+ e_2$. -/
theorem posTangentConeAt_example25Set :
    posTangentConeAt example25Set 0 =
      {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} := by
  ext w; constructor
  · intro hw
    obtain ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩ :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.1 hw
    have hrel : ∀ k, (wk k 0) ^ 2 = t k * (wk k 1) ^ 3 := fun k ↦ by
      have hk := mem_example25Set_iff.1 (hmem k)
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hk
      have hsq_eq : t k ^ 2 * ((wk k 0) ^ 2 - t k * (wk k 1) ^ 3) =
          (t k * wk k 0) ^ 2 - (t k * wk k 1) ^ 3 := by ring
      have hsq : t k ^ 2 * ((wk k 0) ^ 2 - t k * (wk k 1) ^ 3) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 hsq).resolve_left (pow_ne_zero 2 (ht_pos k).ne'))
    have h0_sq : (w 0) ^ 2 = 0 := tendsto_nhds_unique ((e2_coord_tendsto hwk 0).pow 2)
      (by simpa using (ht₀.mul ((e2_coord_tendsto hwk 1).pow 3)).congr fun k ↦ (hrel k).symm)
    have h0 : w 0 = 0 := sq_eq_zero_iff.1 h0_sq
    have h1_nonneg : 0 ≤ w 1 := ge_of_tendsto (e2_coord_tendsto hwk 1)
      (Eventually.of_forall fun k ↦ by
        have h3 : 0 ≤ (wk k 1) ^ 3 := by
          have : 0 ≤ t k * (wk k 1) ^ 3 := hrel k ▸ sq_nonneg (wk k 0)
          exact nonneg_of_mul_nonneg_right this (ht_pos k)
        by_contra hlt; push Not at hlt
        have : (wk k 1) ^ 3 < 0 := Odd.pow_neg (by decide) hlt
        linarith)
    exact ⟨w 1, h1_nonneg, e2_ext (by simp [h0]) (by simp)⟩
  · rintro ⟨c, hc, rfl⟩
    have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ posTangentConeAt example25Set 0 := by
      rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
      let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      let wk : ℕ → E2 := fun k ↦
        Real.sqrt (s k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; positivity
      have hs_lim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hs_sqrt : Tendsto (fun k ↦ Real.sqrt (s k)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hs_lim
      refine ⟨s, wk, hs_pos, hs_lim, e2_tendsto_of_coords
        (by simpa [wk, EuclideanSpace.single] using hs_sqrt)
        (by simp [wk]), fun k ↦ ?_⟩
      rw [mem_example25Set_iff]
      have hc0 : ((0 : E2) + s k • wk k) 0 = s k * Real.sqrt (s k) := by simp [wk]
      have hc1 : ((0 : E2) + s k • wk k) 1 = s k := by simp [wk]
      rw [hc0, hc1, mul_pow, Real.sq_sqrt (hs_pos k).le]; ring
    exact VariationalAnalysis.smul_mem_posTangentConeAt he1 hc

/-- The asymptotic second-order tangent cone to the cusp $S$ at $0$ in direction $e_2$ is the whole
plane $\mathbb{R}^2$. -/
theorem asympSecondOrderTangentCone_example25Set :
    asympSecondOrderTangentCone example25Set 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = Set.univ := by
  refine eq_univ_of_forall fun w ↦ ?_
  obtain ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hcurve, -⟩ := cusp_asymp_seq w
  exact mem_asympSecondOrderTangentCone_iff.2 ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk,
    fun k ↦ by rw [mem_example25Set_iff, zero_add]; exact sub_eq_zero.2 (hcurve k)⟩

/-- The outer second-order tangent set to the cusp $S$ at $0$ in direction $e_2$ is empty. -/
theorem secondOrderTangentSet_example25Set :
    VariationalAnalysis.secondOrderTangentSet example25Set 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩ :=
    VariationalAnalysis.mem_secondOrderTangentSet_iff.1 hw
  have hrel : ∀ k, (1 / 4 : ℝ) * t k * (wk k 0) ^ 2 = (1 + (1 / 2 : ℝ) * t k * wk k 1) ^ 3 := by
    intro k
    have hk := mem_example25Set_iff.1 (hmem k)
    have hc0 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 0 = (1 / 2 : ℝ) * t k ^ 2 * wk k 0 := by simp
    have hc1 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 1 = t k * (1 + (1 / 2 : ℝ) * t k * wk k 1) := by
      simp; ring
    rw [hc0, hc1] at hk
    have hfac_eq : t k ^ 3 * ((1 / 4 : ℝ) * t k * (wk k 0) ^ 2 -
          (1 + (1 / 2 : ℝ) * t k * wk k 1) ^ 3) =
        ((1 / 2 : ℝ) * t k ^ 2 * wk k 0) ^ 2 -
          (t k * (1 + (1 / 2 : ℝ) * t k * wk k 1)) ^ 3 := by ring
    have hfac : t k ^ 3 * ((1 / 4 : ℝ) * t k * (wk k 0) ^ 2 -
        (1 + (1 / 2 : ℝ) * t k * wk k 1) ^ 3) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left (pow_ne_zero 3 (ht_pos k).ne'))
  have hlhs : Tendsto (fun k ↦ (1 / 4 : ℝ) * t k * (wk k 0) ^ 2) atTop (𝓝 0) := by
    simpa using (ht₀.const_mul (1 / 4 : ℝ)).mul ((e2_coord_tendsto hwk 0).pow 2)
  have hrhs : Tendsto (fun k ↦ (1 + (1 / 2 : ℝ) * t k * wk k 1) ^ 3) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((ht₀.const_mul (1 / 2 : ℝ)).mul (e2_coord_tendsto hwk 1))).pow 3
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (hrel k).symm)
  norm_num at h01

/-- At every $w \in \mathbb{R}^2$, the limiting normal cone to $T_S''(0; e_2)$ is $\{0\}$. -/
theorem innerLimitingNormalCone_asympSecondOrderTangentCone_example25Set
    (w : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerLimitingNormalCone
      (asympSecondOrderTangentCone example25Set 0
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) w = {0} := by
  rw [asympSecondOrderTangentCone_example25Set, VariationalAnalysis.innerLimitingNormalCone_univ]

/-- The directional limiting normal cone to the cusp $S$ at $0$ in direction $e_2$ is the
horizontal axis $\mathbb{R} \times \{0\}$. -/
theorem dirLimitingNormalCone_example25Set :
    dirLimitingNormalCone example25Set 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = {v | v 1 = 0} := by
  ext v; constructor
  · intro hv
    obtain ⟨t, dk, vk, ht_pos, ht₀, hdk, hvk, hmem⟩ := mem_dirLimitingNormalCone_iff.1 hv
    have hd1_pos : ∀ᶠ k in atTop, (0 : ℝ) < dk k 1 :=
      (e2_coord_tendsto hdk 1).eventually (Ioi_mem_nhds (by simp))
    have hrel : ∀ᶠ k in atTop,
        |vk k 1| = (3 / 2 : ℝ) * Real.sqrt (t k * dk k 1) * |vk k 0| := by
      filter_upwards [hd1_pos] with k hk1
      let x : E2 := t k • dk k
      have hx_mem : x ∈ example25Set := by
        simpa [x] using (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1
          (hmem k)).1
      have hx1_pos : 0 < x 1 := mul_pos (ht_pos k) hk1
      let σ : ℝ := if 0 ≤ x 0 then 1 else -1
      have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have hx0_eq : x 0 = σ * (x 1 * Real.sqrt (x 1)) := by
        have hsq : (x 0) ^ 2 = (x 1 * Real.sqrt (x 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hx1_pos.le]
          linarith [mem_example25Set_iff.1 hx_mem]
        have hnn : 0 ≤ x 1 * Real.sqrt (x 1) := mul_nonneg hx1_pos.le (Real.sqrt_nonneg _)
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
        · dsimp [σ]; split_ifs with h0
          · rw [one_mul, h]
          · exact absurd (h.symm ▸ hnn) h0
        · dsimp [σ]; split_ifs with h0
          · have hzero : x 1 * Real.sqrt (x 1) = 0 := by linarith
            rw [one_mul, hzero, h, hzero, neg_zero]
          · rw [h]; ring
      let γ : ℝ → E2 := fun s ↦
        (σ * ((x 1 + s) * Real.sqrt (x 1 + s))) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) +
        (x 1 + s) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)
      have hγ0 : γ 0 = x := e2_ext (by simp [γ, hx0_eq]) (by simp [γ])
      have hγS : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ example25Set := by
        have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < x 1 + s :=
          (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds (by simpa))
        filter_upwards [hpos] with s hs
        rw [mem_example25Set_iff]
        have hc0 : γ s 0 = σ * ((x 1 + s) * Real.sqrt (x 1 + s)) := by simp [γ]
        have hc1 : γ s 1 = x 1 + s := by simp [γ]
        rw [hc0, hc1, mul_pow, hσ_sq, one_mul, mul_pow, Real.sq_sqrt hs.le]; ring
      have hderiv : HasDerivAt γ
          (((3 / 2 : ℝ) * σ * Real.sqrt (x 1)) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) +
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
        have hsqrt0 : HasDerivAt Real.sqrt ((2 * Real.sqrt (x 1))⁻¹) (x 1 + 0) := by
          simpa using Real.hasDerivAt_sqrt hx1_pos.ne'
        have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (x 1 + s))
            ((2 * Real.sqrt (x 1))⁻¹) 0 := by
          simpa [Function.comp_def] using hsqrt0.comp (0 : ℝ) hlin
        have hprod : HasDerivAt (fun s : ℝ ↦ (x 1 + s) * Real.sqrt (x 1 + s))
            ((3 / 2 : ℝ) * Real.sqrt (x 1)) 0 := by
          have h := hlin.mul hsqrt
          convert h using 1
          have hsq : Real.sqrt (x 1) ≠ 0 := (Real.sqrt_pos.2 hx1_pos).ne'
          simp only [add_zero, one_mul]; field_simp [hsq]; rw [Real.sq_sqrt hx1_pos.le]; ring
        have h0' : HasDerivAt (fun s : ℝ ↦
            (σ * ((x 1 + s) * Real.sqrt (x 1 + s))) •
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2))
            ((σ * ((3 / 2 : ℝ) * Real.sqrt (x 1))) •
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)) 0 :=
          (hprod.const_mul σ).smul_const _
        have h1' : HasDerivAt (fun s : ℝ ↦
            (x 1 + s) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2))
            ((1 : ℝ) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)) 0 :=
          hlin.smul_const _
        exact (h0'.add h1').congr_deriv (by
          rw [one_smul]; congr 2; rw [mul_assoc, mul_left_comm])
      have horth := inner_eq_zero_of_mem_innerFrechetNormalCone_of_hasDerivAt
        (by simpa [x] using hmem k) hγ0 hγS hderiv
      rw [e2_inner] at horth
      simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
        Fin.isValue, smul_eq_mul] at horth
      norm_num at horth
      have hv1 : vk k 1 = -((3 / 2 : ℝ) * σ * Real.sqrt (x 1) * vk k 0) := by linarith
      have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      rw [hv1, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        hσ_abs, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
      rfl
    have hzero : Tendsto (fun k ↦ (3 / 2 : ℝ) * Real.sqrt (t k * dk k 1) * |vk k 0|)
        atTop (𝓝 0) := by
      have hprod_lim : Tendsto (fun k ↦ t k * dk k 1) atTop (𝓝 0) := by
        simpa using ht₀.mul (e2_coord_tendsto hdk 1)
      have hsqrt : Tendsto (fun k ↦ Real.sqrt (t k * dk k 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hprod_lim
      simpa using (hsqrt.const_mul (3 / 2 : ℝ)).mul (e2_coord_tendsto hvk 0).abs
    have habs : |v 1| = 0 := tendsto_nhds_unique (e2_coord_tendsto hvk 1).abs
      (hzero.congr' (hrel.mono fun _ h ↦ h.symm))
    exact abs_eq_zero.1 habs
  · intro hv
    change v 1 = 0 at hv
    let c : ℝ := v 0
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let dk : ℕ → E2 := fun k ↦
      Real.sqrt (t k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let vk : ℕ → E2 := fun k ↦
      c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-(3 / 2 : ℝ) * c * Real.sqrt (t k)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsqrt₀ : Tendsto (fun k ↦ Real.sqrt (t k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht₀
    refine mem_dirLimitingNormalCone_iff.2 ⟨t, dk, vk, ht_pos, ht₀,
      e2_tendsto_of_coords (by simpa [dk] using hsqrt₀) (by simp [dk]),
      e2_tendsto_of_coords (by simp [vk, c])
        (by simpa [vk, hv] using hsqrt₀.const_mul (-(3 / 2 : ℝ) * c)),
      fun k ↦ ?_⟩
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
    let x : E2 := (0 : E2) + t k • dk k
    have hx0 : x 0 = t k * Real.sqrt (t k) := by simp [x, dk]
    have hx1 : x 1 = t k := by simp [x, dk]
    have hx_mem : x ∈ example25Set := by
      rw [mem_example25Set_iff, hx0, hx1, mul_pow, Real.sq_sqrt (ht_pos k).le]; ring
    refine ⟨hx_mem, fun ε hε ↦ ?_⟩
    let M : ℝ := |c| / (2 * t k * Real.sqrt (t k)) * (1 + 3 * t k + 1)
    have hden_pos : 0 < 2 * t k * Real.sqrt (t k) := by
      have := ht_pos k; have := Real.sqrt_pos.2 (ht_pos k); positivity
    have hM_nonneg : 0 ≤ M := by dsimp [M]; have := ht_pos k; positivity
    refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (by positivity), fun y hy hnorm ↦ ?_⟩
    let d0 : ℝ := y 0 - x 0
    let d1 : ℝ := y 1 - x 1
    have hbal : 2 * x 0 * d0 - 3 * (x 1) ^ 2 * d1 =
        -(d0 ^ 2) + 3 * x 1 * d1 ^ 2 + d1 ^ 3 := by
      have hyS := mem_example25Set_iff.1 hy
      have hxS := mem_example25Set_iff.1 hx_mem
      have hy0 : y 0 = x 0 + d0 := by dsimp [d0]; ring
      have hy1 : y 1 = x 1 + d1 := by dsimp [d1]; ring
      rw [hy0, hy1] at hyS; linarith [show
        (x 0 + d0) ^ 2 - (x 1 + d1) ^ 3 - ((x 0) ^ 2 - (x 1) ^ 3) =
          (2 * x 0 * d0 - 3 * (x 1) ^ 2 * d1) - (-(d0 ^ 2) + 3 * x 1 * d1 ^ 2 + d1 ^ 3) by ring]
    have hinner : ⟪vk k, y - x⟫_ℝ =
        c / (2 * t k * Real.sqrt (t k)) * (-(d0 ^ 2) + 3 * t k * d1 ^ 2 + d1 ^ 3) := by
      rw [e2_inner]
      have hv0 : vk k 0 = c := by simp [vk]
      have hv1 : vk k 1 = -(3 / 2 : ℝ) * c * Real.sqrt (t k) := by simp [vk]
      rw [hv0, hv1]
      have hs_ne : Real.sqrt (t k) ≠ 0 := (Real.sqrt_pos.2 (ht_pos k)).ne'
      change c * d0 + -(3 / 2 : ℝ) * c * Real.sqrt (t k) * d1 = _
      rw [← hx1, ← hbal, hx0, hx1]
      field_simp [(ht_pos k).ne', hden_pos.ne', hs_ne]
      ring_nf; rw [Real.sq_sqrt (ht_pos k).le]; ring
    have hd0_le : |d0| ≤ ‖y - x‖ := e2_coord_abs_le_norm (y - x) 0
    have hd1_le : |d1| ≤ ‖y - x‖ := e2_coord_abs_le_norm (y - x) 1
    have hnorm_lt1 : ‖y - x‖ ≤ 1 := (hnorm.trans_le (min_le_left _ _)).le
    have hnorm_ltε : ‖y - x‖ ≤ ε / (M + 1) := (hnorm.trans_le (min_le_right _ _)).le
    have hpoly : |-(d0 ^ 2) + 3 * t k * d1 ^ 2 + d1 ^ 3| ≤
        (1 + 3 * t k + 1) * ‖y - x‖ ^ 2 := by
      have h1 : |d0 ^ 2| ≤ ‖y - x‖ ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd0_le 2
      have h2 : |3 * t k * d1 ^ 2| ≤ 3 * t k * ‖y - x‖ ^ 2 := by
        rw [abs_mul, abs_of_pos (by have := ht_pos k; positivity), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd1_le 2)
          (by have := ht_pos k; positivity)
      have h3 : |d1 ^ 3| ≤ ‖y - x‖ ^ 2 := by
        rw [abs_pow]
        calc |d1| ^ 3 ≤ ‖y - x‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hd1_le 3
          _ = ‖y - x‖ ^ 2 * ‖y - x‖ := by ring
          _ ≤ ‖y - x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hnorm_lt1 (sq_nonneg _)
          _ = ‖y - x‖ ^ 2 := mul_one _
      calc |-(d0 ^ 2) + 3 * t k * d1 ^ 2 + d1 ^ 3|
          ≤ |-(d0 ^ 2) + 3 * t k * d1 ^ 2| + |d1 ^ 3| := abs_add_le _ _
        _ ≤ |-(d0 ^ 2)| + |3 * t k * d1 ^ 2| + |d1 ^ 3| := by gcongr; exact abs_add_le _ _
        _ = |d0 ^ 2| + |3 * t k * d1 ^ 2| + |d1 ^ 3| := by rw [abs_neg]
        _ ≤ (1 + 3 * t k + 1) * ‖y - x‖ ^ 2 := by linarith
    have habs_in : |⟪vk k, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2 := by
      rw [hinner, abs_mul, abs_div, abs_of_pos hden_pos]
      calc |c| / (2 * t k * Real.sqrt (t k)) * |-(d0 ^ 2) + 3 * t k * d1 ^ 2 + d1 ^ 3|
          ≤ |c| / (2 * t k * Real.sqrt (t k)) * ((1 + 3 * t k + 1) * ‖y - x‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = M * ‖y - x‖ ^ 2 := by dsimp [M]; ring
    have hM_le : M * ‖y - x‖ ≤ ε := by
      calc M * ‖y - x‖ ≤ (M + 1) * (ε / (M + 1)) := by
            have := norm_nonneg (y - x)
            exact mul_le_mul (by linarith) hnorm_ltε this (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    calc ⟪vk k, y - x⟫_ℝ ≤ |⟪vk k, y - x⟫_ℝ| := le_abs_self _
      _ ≤ M * ‖y - x‖ ^ 2 := habs_in
      _ = (M * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)

/-- For every $w \in \mathbb{R}^2$, the inclusion $N_{T_S''(0; e_2)}(w) \subsetneq N_S(0; e_2)$
is strict for the cusp set $S$. -/
theorem innerLimitingNormalCone_asymp_ssubset_dirLimitingNormalCone_example25Set
    (w : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.innerLimitingNormalCone
      (asympSecondOrderTangentCone example25Set 0
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) w ⊂
      dirLimitingNormalCone example25Set 0
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [innerLimitingNormalCone_asympSecondOrderTangentCone_example25Set,
    dirLimitingNormalCone_example25Set]
  refine ssubset_iff_subset_ne.2 ⟨fun v hv ↦ by simp [mem_singleton_iff.1 hv], fun heq ↦ ?_⟩
  have hmem : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) ∈ ({0} : Set E2) := by
    rw [heq]; simp
  exact e2_single_zero_ne_zero (mem_singleton_iff.1 hmem)

end Example25

/-! ### Example 3.3: Necessity of Criticality for Dual First-Order Optimality -/

section Example33

/-- The nonnegative orthant $\mathbb{R}_+^2 = \{x \in \mathbb{R}^2 \mid x_1 \ge 0 \land
x_2 \ge 0\}$. -/
def nonnegOrthant2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Definitional unfolding of `nonnegOrthant2`. -/
theorem nonnegOrthant2_def :
    nonnegOrthant2 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := by rfl

/-- Membership characterization for `nonnegOrthant2`. -/
@[simp]
theorem mem_nonnegOrthant2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonnegOrthant2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [nonnegOrthant2_def, mem_ofPred_eq]

/-- Objective function $f(x_1, x_2) = (x_1 + 1)^2$ on $\mathbb{R}^2$. -/
def example33Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 + 1) ^ 2

/-- Definitional unfolding of `example33Obj`. -/
theorem example33Obj_def :
    example33Obj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + 1) ^ 2 := by rfl

/-- Pointwise evaluation of `example33Obj`. -/
@[simp]
theorem example33Obj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example33Obj x = (x 0 + 1) ^ 2 := by rfl

private lemma hasFDerivAt_example33Obj (x : E2) :
    HasFDerivAt example33Obj ((2 * (x 0 + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
  have hlin : HasFDerivAt (fun y : E2 ↦ y 0 + 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add_const 1
  exact (hlin.pow 2).congr_fderiv (by congr 1; simp [nsmul_eq_mul]; ring)

/-- The origin is a directional local minimizer of $f(x_1, x_2) = (x_1 + 1)^2$ over
$\mathbb{R}_+^2$ in direction $d = (1, 1)$. -/
theorem isDirLocalMinOn_example33 :
    IsDirLocalMinOn example33Obj nonnegOrthant2 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  refine isDirLocalMinOn_iff.2 ⟨by simp, 1, zero_lt_one, 1, zero_lt_one, fun x hx _ ↦ ?_⟩
  simp only [example33Obj_apply, PiLp.zero_apply, zero_add, one_pow]
  have hx0 : 0 ≤ x 0 := (mem_nonnegOrthant2_iff.1 hx).1
  nlinarith

/-- The directional derivative $\langle \nabla f(0), (1, 1) \rangle$ is nonzero. -/
theorem inner_gradient_example33_ne_zero :
    ⟪gradient example33Obj 0,
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ ≠ 0 := by
  rw [inner_gradient_eq_fderiv, (hasFDerivAt_example33Obj 0).fderiv]
  simp

/-- The directional limiting normal cone to $\mathbb{R}_+^2$ at $0$ in direction $(1, 1)$ is
$\{0\}$. -/
theorem dirLimitingNormalCone_example33 :
    dirLimitingNormalCone nonnegOrthant2 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = {0} := by
  let d : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  ext v; constructor
  · intro hv
    obtain ⟨t, dk, vk, ht_pos, _, hdk, hvk, hmem⟩ := mem_dirLimitingNormalCone_iff.1 hv
    have h0 : ∀ᶠ k in atTop, (0 : ℝ) < dk k 0 :=
      (e2_coord_tendsto hdk 0).eventually (Ioi_mem_nhds (by simp [EuclideanSpace.single]))
    have h1 : ∀ᶠ k in atTop, (0 : ℝ) < dk k 1 :=
      (e2_coord_tendsto hdk 1).eventually (Ioi_mem_nhds (by simp [EuclideanSpace.single]))
    have hvk_zero : ∀ᶠ k in atTop, vk k = 0 := by
      filter_upwards [h0, h1] with k hk0 hk1
      let x : E2 := (0 : E2) + t k • dk k
      have hx0 : 0 < x 0 := by simpa [x] using mul_pos (ht_pos k) hk0
      have hx1 : 0 < x 1 := by simpa [x] using mul_pos (ht_pos k) hk1
      have hmin : 0 < min (x 0) (x 1) := lt_min hx0 hx1
      obtain ⟨_, hball⟩ := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 (hmem k)
      by_contra hne
      have hvn : 0 < ‖vk k‖ := norm_pos_iff.2 hne
      obtain ⟨δ, hδ, hδ_ball⟩ := hball (‖vk k‖ / 2) (half_pos hvn)
      let s : ℝ := min (min (x 0) (x 1)) δ / (2 * ‖vk k‖)
      have hs_pos : 0 < s := by positivity
      have hsnorm : ‖(x + s • vk k) - x‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hmul : s * ‖vk k‖ = min (min (x 0) (x 1)) δ / 2 := by
          dsimp [s]; field_simp [hvn.ne']
        rw [hmul]
        linarith [min_le_right (min (x 0) (x 1)) δ, lt_min hmin hδ]
      have hmem_C : x + s • vk k ∈ nonnegOrthant2 := by
        have hbd : s * ‖vk k‖ ≤ min (x 0) (x 1) := by
          dsimp [s]; field_simp [hvn.ne']
          linarith [min_le_left (min (x 0) (x 1)) δ, lt_min hmin hδ]
        have hc : ∀ i : Fin 2, |s * vk k i| ≤ min (x 0) (x 1) := fun i ↦ by
          rw [abs_mul, abs_of_pos hs_pos]
          exact (mul_le_mul_of_nonneg_left (e2_coord_abs_le_norm (vk k) i) hs_pos.le).trans hbd
        rw [mem_nonnegOrthant2_iff]
        exact ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  linarith [(abs_le.1 (hc 0)).1, min_le_left (x 0) (x 1)],
               by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  linarith [(abs_le.1 (hc 1)).1, min_le_right (x 0) (x 1)]⟩
      have hineq := hδ_ball (x + s • vk k) hmem_C hsnorm
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_of_nonneg hs_pos.le] at hineq
      have hpos : 0 < s * ‖vk k‖ ^ 2 := mul_pos hs_pos (sq_pos_of_pos hvn)
      linarith
    exact mem_singleton_iff.2 (tendsto_nhds_unique hvk (tendsto_const_nhds.congr'
      (hvk_zero.mono fun _ h ↦ h.symm)))
  · intro hv
    rw [mem_singleton_iff.1 hv]
    refine zero_mem_dirLimitingNormalCone_of_mem_posTangentConeAt ?_
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    have hd0 : d 0 = 1 := by simp [d]
    have hd1 : d 1 = 1 := by simp [d]
    exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ d, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds,
      fun k ↦ ⟨by rw [PiLp.add_apply, PiLp.zero_apply, zero_add, PiLp.smul_apply, hd0,
                    smul_eq_mul, mul_one]
                  positivity,
               by rw [PiLp.add_apply, PiLp.zero_apply, zero_add, PiLp.smul_apply, hd1,
                    smul_eq_mul, mul_one]
                  positivity⟩⟩

/-- Without criticality $\langle \nabla f(0), d \rangle = 0$, $-\nabla f(0)$ does not belong to
$N_{\mathbb{R}_+^2}(0; (1, 1))$. -/
theorem neg_gradient_notMem_dirLimitingNormalCone_example33 :
    -gradient example33Obj 0 ∉ dirLimitingNormalCone nonnegOrthant2 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [dirLimitingNormalCone_example33, mem_singleton_iff, neg_eq_zero]
  intro h0
  exact inner_gradient_example33_ne_zero (by rw [h0, inner_zero_left])

end Example33

/-! ### Example 3.5: Strictly Positive Second-Order Necessary Infimum -/

section Example35

/-- Objective function $f(x_1, x_2) = x_2^2$ on $\mathbb{R}^2$. -/
def example35Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1) ^ 2

/-- Definitional unfolding of `example35Obj`. -/
theorem example35Obj_def :
    example35Obj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2 := by rfl

/-- Pointwise evaluation of `example35Obj`. -/
@[simp]
theorem example35Obj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example35Obj x = (x 1) ^ 2 := by rfl

private lemma hasFDerivAt_example35Obj (x : E2) :
    HasFDerivAt example35Obj ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).pow 2 |>.congr_fderiv
    (by ext u; simp)

private lemma fderiv_example35Obj :
    fderiv ℝ example35Obj = fun x : E2 ↦
      (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext x v; rw [(hasFDerivAt_example35Obj x).fderiv]

private lemma fderiv_fderiv_example35Obj_zero (u v : E2) :
    fderiv ℝ (fderiv ℝ example35Obj) 0 u v = 2 * u 1 * v 1 := by
  rw [fderiv_example35Obj]
  have hL : HasFDerivAt (fun x : E2 ↦
      (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (ContinuousLinearMap.smulRight
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) 0 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      (x := (0 : E2))).const_mul 2).smul_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  rw [hL.fderiv]
  simp [mul_assoc]

/-- The origin is a directional local minimizer of $f(x_1, x_2) = x_2^2$ over $\mathbb{R}_+^2$ in
direction $e_2$. -/
theorem isDirLocalMinOn_example35 :
    IsDirLocalMinOn example35Obj nonnegOrthant2 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  refine isDirLocalMinOn_iff.2 ⟨by simp, 1, zero_lt_one, 1, zero_lt_one, fun x _ _ ↦ ?_⟩
  simp only [example35Obj_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  exact sq_nonneg _

/-- The direction $e_2$ belongs to the contingent cone $T_{\mathbb{R}_+^2}(0)$. -/
theorem mem_posTangentConeAt_example35 :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ posTangentConeAt nonnegOrthant2 0 := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
    fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds,
    fun k ↦ ⟨?_, ?_⟩⟩
  · simp only [zero_add, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero, le_refl]
  · simp only [zero_add, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, smul_eq_mul, mul_one]
    positivity

/-- The directional derivative of $f(x_1, x_2) = x_2^2$ at $0$ along $e_2$ vanishes. -/
theorem inner_gradient_example35_eq_zero :
    ⟪gradient example35Obj 0, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
  rw [inner_gradient_eq_fderiv, fderiv_example35Obj]; simp

/-- The outer second-order tangent set to $\mathbb{R}_+^2$ at $0$ in direction $e_2$ is the right
half-plane $\mathbb{R}_+ \times \mathbb{R}$. -/
theorem secondOrderTangentSet_example35 :
    VariationalAnalysis.secondOrderTangentSet nonnegOrthant2 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = {w | 0 ≤ w 0} := by
  ext w; constructor
  · intro hw
    obtain ⟨t, wk, ht_pos, _, hwk, hmem⟩ :=
      VariationalAnalysis.mem_secondOrderTangentSet_iff.1 hw
    exact ge_of_tendsto (e2_coord_tendsto hwk 0) (Eventually.of_forall fun k ↦ by
      have hk := (mem_nonnegOrthant2_iff.1 (hmem k)).1
      simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
        PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero] at hk
      exact nonneg_of_mul_nonneg_right hk (by have := ht_pos k; positivity))
  · intro hw0
    rw [VariationalAnalysis.mem_secondOrderTangentSet_iff_eventually]
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨t, fun _ ↦ w, ht_pos, ht₀, tendsto_const_nhds, ?_⟩
    have hev : ∀ᶠ k in atTop, (0 : ℝ) < 1 + (1 / 2 : ℝ) * t k * w 1 :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((ht₀.const_mul (1 / 2 : ℝ)).mul_const (w 1))).eventually
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 + (1 / 2 : ℝ) * 0 * w 1))
    filter_upwards [hev] with k hk
    rw [mem_nonnegOrthant2_iff]
    refine ⟨?_, ?_⟩
    · simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
        PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero]
      have := ht_pos k; exact mul_nonneg (by positivity) hw0
    · have hc1 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          ((1 / 2 : ℝ) * t k ^ 2) • w) 1 = t k * (1 + (1 / 2 : ℝ) * t k * w 1) := by simp; ring
      rw [hc1]; exact mul_nonneg (ht_pos k).le hk.le

/-- Along every $w \in T_{\mathbb{R}_+^2}^2(0; e_2)$, the primary second-order expression equals
$2$. -/
theorem secondOrder_eval_example35 :
    ∀ w ∈ VariationalAnalysis.secondOrderTangentSet nonnegOrthant2 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
      ⟪gradient example35Obj 0, w⟫_ℝ +
        fderiv ℝ (fderiv ℝ example35Obj) 0
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 2 := by
  intro w _
  rw [inner_gradient_eq_fderiv, fderiv_fderiv_example35Obj_zero, fderiv_example35Obj]
  simp

/-- The infimum of $\langle \nabla f(0), w \rangle + \nabla^2 f(0)(e_2, e_2)$ over
$w \in T_{\mathbb{R}_+^2}^2(0; e_2)$ equals $2 > 0$. -/
theorem iInf_secondOrder_example35 :
    (⨅ w ∈ VariationalAnalysis.secondOrderTangentSet nonnegOrthant2 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
      ((⟪gradient example35Obj 0, w⟫_ℝ +
        fderiv ℝ (fderiv ℝ example35Obj) 0
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) : ℝ) : EReal)) = (2 : EReal) := by
  refine le_antisymm ?_ ?_
  · have h0 : (0 : E2) ∈ VariationalAnalysis.secondOrderTangentSet nonnegOrthant2 0
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      rw [secondOrderTangentSet_example35]; simp
    exact (biInf_le (fun w ↦ ((⟪gradient example35Obj 0, w⟫_ℝ +
      fderiv ℝ (fderiv ℝ example35Obj) 0
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) : ℝ) : EReal)) h0).trans_eq
      (by rw [secondOrder_eval_example35 0 h0]; norm_cast)
  · exact le_iInf₂ fun w hw ↦ by rw [secondOrder_eval_example35 w hw]; norm_cast

end Example35

/-! ### Example 4.16 (`\label{ccff}` + Cusp Variant): Explicit Sufficient Conditions -/

section Example416

/-- Objective function $f(x_1, x_2) = x_1 + x_1^2 + x_2^2$ on $\mathbb{R}^2$. -/
def example416Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + (x 0) ^ 2 + (x 1) ^ 2

/-- Definitional unfolding of `example416Obj`. -/
theorem example416Obj_def :
    example416Obj = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + (x 0) ^ 2 + (x 1) ^ 2 := by rfl

/-- Pointwise evaluation of `example416Obj`. -/
@[simp]
theorem example416Obj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example416Obj x = x 0 + (x 0) ^ 2 + (x 1) ^ 2 := by rfl

/-- Constraint map $g(x_1, x_2) = (x_1 + x_2^2, 2 x_2)$ on $\mathbb{R}^2$. -/
noncomputable def example416Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 + (x 1) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `example416Map`. -/
theorem example416Map_def :
    example416Map = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 + (x 1) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Pointwise evaluation of `example416Map`. -/
@[simp]
theorem example416Map_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example416Map x = (x 0 + (x 1) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Parabolic constraint set $K = \{(y_1, y_2) \in \mathbb{R}^2 \mid y_2^2 / 2 \le y_1\}$. -/
def example416Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | (y 1) ^ 2 / 2 ≤ y 0}

/-- Definitional unfolding of `example416Set`. -/
theorem example416Set_def :
    example416Set = {y : EuclideanSpace ℝ (Fin 2) | (y 1) ^ 2 / 2 ≤ y 0} := by rfl

/-- Membership characterization for `example416Set`. -/
@[simp]
theorem mem_example416Set_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ example416Set ↔ (y 1) ^ 2 / 2 ≤ y 0 := by
  rw [example416Set_def, mem_ofPred_eq]

/-- Half-cusp constraint set $K_2 = \{(y_1, y_2) \in \mathbb{R}^2 \mid y_1 \ge 0 \land
y_1^2 = y_2^3\}$. -/
def example416CuspSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 0 ∧ (y 0) ^ 2 = (y 1) ^ 3}

/-- Definitional unfolding of `example416CuspSet`. -/
theorem example416CuspSet_def :
    example416CuspSet = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ (y 0) ^ 2 = (y 1) ^ 3} := by rfl

/-- Membership characterization for `example416CuspSet`. -/
@[simp]
theorem mem_example416CuspSet_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ example416CuspSet ↔ 0 ≤ y 0 ∧ (y 0) ^ 2 = (y 1) ^ 3 := by
  rw [example416CuspSet_def, mem_ofPred_eq]

private lemma contDiffAt_example416Obj : ContDiffAt ℝ 2 example416Obj 0 := by
  have h0 : ContDiff ℝ 2 (fun x : E2 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun x : E2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((h0.add (h0.pow 2)).add (h1.pow 2)).contDiffAt

private lemma contDiffAt_example416Map : ContDiffAt ℝ 2 example416Map 0 := by
  have h0 : ContDiff ℝ 2 (fun x : E2 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun x : E2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (((h0.add (h1.pow 2)).smul contDiff_const).add
    ((contDiff_const.mul h1).smul contDiff_const)).contDiffAt

private lemma hasFDerivAt_example416Obj (x : E2) :
    HasFDerivAt example416Obj
      ((1 + 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hsq0 : HasFDerivAt (fun y : E2 ↦ (y 0) ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (h0.pow 2).congr_fderiv (by congr 1; simp [nsmul_eq_mul])
  have hsq1 : HasFDerivAt (fun y : E2 ↦ (y 1) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (h1.pow 2).congr_fderiv (by congr 1; simp [nsmul_eq_mul])
  exact ((h0.add hsq0).add hsq1).congr_fderiv (by
    ext u
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring)

private lemma fderiv_example416Obj :
    fderiv ℝ example416Obj = fun x : E2 ↦
      (1 + 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext x v; rw [(hasFDerivAt_example416Obj x).fderiv]

private lemma gradient_example416Obj_zero :
    gradient example416Obj 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_eq_fderiv, fderiv_example416Obj, e2_inner]
  simp [EuclideanSpace.single]

private lemma fderiv_fderiv_example416Obj_zero (u v : E2) :
    fderiv ℝ (fderiv ℝ example416Obj) 0 u v = 2 * u 0 * v 0 + 2 * u 1 * v 1 := by
  rw [fderiv_example416Obj]
  let L0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRight
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  let L1 : E2 →L[ℝ] (E2 →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRight
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hL : HasFDerivAt (fun x : E2 ↦
      (1 + 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (L0 + L1) 0 := by
    have h1 := ((L0.hasFDerivAt (x := (0 : E2))).const_add
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).add (L1.hasFDerivAt (x := (0 : E2)))
    convert h1 using 1
    ext x w; simp [L0, L1]; ring
  rw [hL.fderiv]; simp [L0, L1, mul_assoc]

private lemma hasFDerivAt_example416Map (x : E2) :
    HasFDerivAt example416Map
      (ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ContinuousLinearMap.smulRight
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hsq1 : HasFDerivAt (fun y : E2 ↦ (y 1) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (h1.pow 2).congr_fderiv (by congr 1; simp [nsmul_eq_mul])
  have hc0 : HasFDerivAt (fun y : E2 ↦
      (y 0 + (y 1) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) x :=
    (h0.add hsq1).smul_const _
  have hc1 : HasFDerivAt (fun y : E2 ↦
      (2 * y 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (ContinuousLinearMap.smulRight
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x :=
    (h1.const_mul 2).smul_const _
  exact hc0.add hc1

private lemma fderiv_example416Map :
    fderiv ℝ example416Map = fun x : E2 ↦
      ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ContinuousLinearMap.smulRight
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  ext x v i; rw [(hasFDerivAt_example416Map x).fderiv]

private lemma fderiv_example416Map_zero_apply (u : E2) :
    fderiv ℝ example416Map 0 u =
      u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 * u 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rw [fderiv_example416Map]; simp

private lemma adjoint_fderiv_example416Map_zero_neg_e0 :
    (fderiv ℝ example416Map 0).adjoint (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  apply ext_inner_right ℝ; intro u
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_example416Map_zero_apply, e2_inner, e2_inner]
  simp [EuclideanSpace.single]

private lemma fderiv_fderiv_example416Map_zero (u v : E2) :
    fderiv ℝ (fderiv ℝ example416Map) 0 u v =
      (2 * u 1 * v 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [fderiv_example416Map]
  let B : E2 →L[ℝ] E2 :=
    ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let C : E2 →L[ℝ] E2 :=
    ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    ContinuousLinearMap.smulRight
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let L : E2 →L[ℝ] (E2 →L[ℝ] E2) :=
    ContinuousLinearMap.smulRight
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) B
  have hL : HasFDerivAt (fun x : E2 ↦
      ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ContinuousLinearMap.smulRight
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) L 0 := by
    have h1 := (L.hasFDerivAt (x := (0 : E2))).const_add C
    convert h1 using 1
    ext x w i; simp [L, B, C, add_smul, smul_smul]; ring
  rw [hL.fderiv]
  simp [L, B, smul_smul, mul_assoc]

private lemma lagrangianHess_example416 (u : E2) :
    lagrangianHess example416Obj example416Map 0
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) u = 2 * (u 0) ^ 2 := by
  rw [lagrangianHess_apply, fderiv_fderiv_example416Obj_zero, fderiv_fderiv_example416Map_zero,
    e2_inner]
  simp [EuclideanSpace.single]; ring

/-- The feasible set $g^{-1}(K)$ equals $\{(x_1, x_2) \in \mathbb{R}^2 \mid x_2^2 \le x_1\}$. -/
theorem preimage_example416Set :
    example416Map ⁻¹' example416Set = {x | (x 1) ^ 2 ≤ x 0} := by
  ext x; simp only [mem_preimage, mem_example416Set_iff, example416Map_apply, mem_ofPred_eq]
  have hc0 : ((x 0 + (x 1) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = x 0 + (x 1) ^ 2 := by
    simp [EuclideanSpace.single]
  have hc1 : ((x 0 + (x 1) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 2 * x 1 := by
    simp [EuclideanSpace.single]
  rw [hc0, hc1]; constructor <;> intro h <;> linarith

private lemma posTangentConeAt_parabola {a : ℝ} (ha : 0 < a) :
    posTangentConeAt {x : E2 | a * (x 1) ^ 2 ≤ x 0} 0 = {w | 0 ≤ w 0} := by
  ext w; constructor
  · intro hw
    obtain ⟨t, wk, ht_pos, _, hwk, hmem⟩ :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.1 hw
    exact ge_of_tendsto (e2_coord_tendsto hwk 0) (Eventually.of_forall fun k ↦ by
      have hk : a * (t k * wk k 1) ^ 2 ≤ t k * wk k 0 := by simpa using hmem k
      have : 0 ≤ t k * wk k 0 := le_trans (by positivity) hk
      exact nonneg_of_mul_nonneg_right this (ht_pos k))
  · intro hw0
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let wk : ℕ → E2 := fun k ↦
      w + (a * t k * (w 1) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨t, wk, ht_pos, ht₀, ?_, fun k ↦ ?_⟩
    · simpa [wk] using tendsto_const_nhds.add
        (((ht₀.const_mul a).mul_const ((w 1) ^ 2)).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    · change a * (((0 : E2) + t k • wk k) 1) ^ 2 ≤ ((0 : E2) + t k • wk k) 0
      have hc0 : ((0 : E2) + t k • wk k) 0 = t k * (w 0 + a * t k * (w 1) ^ 2) := by
        simp [wk, EuclideanSpace.single]; ring
      have hc1 : ((0 : E2) + t k • wk k) 1 = t k * w 1 := by
        simp [wk, EuclideanSpace.single]
      rw [hc0, hc1]
      have h0 : 0 ≤ t k * w 0 := mul_nonneg (ht_pos k).le hw0
      linarith [show a * (t k * w 1) ^ 2 = t k * (a * t k * (w 1) ^ 2) by ring]

/-- The contingent cone to the feasible set $g^{-1}(K)$ at $0$ is the right half-plane
$\mathbb{R}_+ \times \mathbb{R}$. -/
theorem posTangentConeAt_preimage_example416Set :
    posTangentConeAt (example416Map ⁻¹' example416Set) 0 = {w | 0 ≤ w 0} := by
  rw [preimage_example416Set]
  simpa using posTangentConeAt_parabola zero_lt_one

private lemma posTangentConeAt_example416Set :
    posTangentConeAt example416Set 0 = {w | 0 ≤ w 0} := by
  have heq : example416Set = {y : E2 | (1 / 2 : ℝ) * (y 1) ^ 2 ≤ y 0} := by
    ext y; simp [div_eq_inv_mul]
  rw [heq]; exact posTangentConeAt_parabola (by norm_num)

private lemma secondOrderTangentSet_example416Set_smul (c : ℝ) :
    VariationalAnalysis.secondOrderTangentSet example416Set 0
      ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = {w | 4 * c ^ 2 ≤ w 0} := by
  ext w; constructor
  · intro hw
    obtain ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩ :=
      VariationalAnalysis.mem_secondOrderTangentSet_iff.1 hw
    have hle : ∀ k, (2 * c + (1 / 2 : ℝ) * t k * wk k 1) ^ 2 ≤ wk k 0 := fun k ↦ by
      have hk := mem_example416Set_iff.1 (hmem k)
      have hc0 : ((0 : E2) + t k • ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
          ((1 / 2 : ℝ) * t k ^ 2) • wk k) 0 = (1 / 2 : ℝ) * t k ^ 2 * wk k 0 := by
        simp [EuclideanSpace.single]
      have hc1 : ((0 : E2) + t k • ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
          ((1 / 2 : ℝ) * t k ^ 2) • wk k) 1 = t k * (2 * c + (1 / 2 : ℝ) * t k * wk k 1) := by
        simp [EuclideanSpace.single]; ring
      rw [hc0, hc1] at hk
      have hpos : 0 < (1 / 2 : ℝ) * t k ^ 2 := by have := ht_pos k; positivity
      have hmul : (1 / 2 : ℝ) * t k ^ 2 * (2 * c + (1 / 2 : ℝ) * t k * wk k 1) ^ 2 ≤
          (1 / 2 : ℝ) * t k ^ 2 * wk k 0 := by linarith
      exact le_of_mul_le_mul_left hmul hpos
    have hlim : Tendsto (fun k ↦ (2 * c + (1 / 2 : ℝ) * t k * wk k 1) ^ 2)
        atTop (𝓝 (4 * c ^ 2)) := by
      have h := ((tendsto_const_nhds (x := 2 * c)).add
        ((ht₀.const_mul (1 / 2 : ℝ)).mul (e2_coord_tendsto hwk 1))).pow 2
      convert h using 2; ring
    exact le_of_tendsto_of_tendsto hlim (e2_coord_tendsto hwk 0) (Eventually.of_forall hle)
  · intro hw0
    rw [VariationalAnalysis.mem_secondOrderTangentSet_iff]
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let wk : ℕ → E2 := fun k ↦
      ((w 0 - 4 * c ^ 2) + (2 * c + (1 / 2 : ℝ) * t k * w 1) ^ 2) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hwk0 : Tendsto (fun k ↦ wk k 0) atTop (𝓝 (w 0)) := by
      have hsq : Tendsto (fun k ↦ (2 * c + (1 / 2 : ℝ) * t k * w 1) ^ 2)
          atTop (𝓝 (4 * c ^ 2)) := by
        have h := ((tendsto_const_nhds (x := 2 * c)).add
          ((ht₀.const_mul (1 / 2 : ℝ)).mul_const (w 1))).pow 2
        convert h using 2; ring
      have hadd := (tendsto_const_nhds (x := w 0 - 4 * c ^ 2)).add hsq
      convert hadd using 1
      · ext k; simp [wk, EuclideanSpace.single]
      · ring
    have hwk1 : Tendsto (fun k ↦ wk k 1) atTop (𝓝 (w 1)) := by
      have h1 : ∀ k, wk k 1 = w 1 := fun k ↦ by simp [wk, EuclideanSpace.single]
      exact tendsto_const_nhds.congr fun k ↦ (h1 k).symm
    refine ⟨t, wk, ht_pos, ht₀, e2_tendsto_of_coords hwk0 hwk1, fun k ↦ ?_⟩
    rw [mem_example416Set_iff]
    have hc0 : ((0 : E2) + t k • ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 0 =
        (1 / 2 : ℝ) * t k ^ 2 * ((w 0 - 4 * c ^ 2) + (2 * c + (1 / 2 : ℝ) * t k * w 1) ^ 2) := by
      simp [wk, EuclideanSpace.single]
    have hc1 : ((0 : E2) + t k • ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 1 = t k * (2 * c + (1 / 2 : ℝ) * t k * w 1) := by
      simp [wk, EuclideanSpace.single]; ring
    rw [hc0, hc1]
    have hnn : 0 ≤ (1 / 2 : ℝ) * t k ^ 2 * (w 0 - 4 * c ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hw0)
    linarith [show (t k * (2 * c + (1 / 2 : ℝ) * t k * w 1)) ^ 2 / 2 =
      (1 / 2 : ℝ) * t k ^ 2 * (2 * c + (1 / 2 : ℝ) * t k * w 1) ^ 2 by ring]

private lemma asympSecondOrderTangentCone_example416Set_smul (c : ℝ) :
    asympSecondOrderTangentCone example416Set 0
      ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = {w | 0 ≤ w 0} := by
  ext w; constructor
  · intro hw
    obtain ⟨t, r, wk, ht_pos, hr_pos, _, _, _, hwk, hmem⟩ :=
      mem_asympSecondOrderTangentCone_iff.1 hw
    exact ge_of_tendsto (e2_coord_tendsto hwk 0) (Eventually.of_forall fun k ↦ by
      have hk := mem_example416Set_iff.1 (hmem k)
      have hc0 : ((0 : E2) + t k • ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
          ((1 / 2 : ℝ) * t k * r k) • wk k) 0 = (1 / 2 : ℝ) * t k * r k * wk k 0 := by
        simp [EuclideanSpace.single]
      rw [hc0] at hk
      have hnn : 0 ≤ (1 / 2 : ℝ) * t k * r k * wk k 0 := le_trans (by positivity) hk
      exact nonneg_of_mul_nonneg_right hnn (by have := ht_pos k; have := hr_pos k; positivity))
  · intro hw0
    rw [mem_asympSecondOrderTangentCone_iff]
    let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let t : ℕ → ℝ := fun k ↦ r k ^ 2
    let wk : ℕ → E2 := fun k ↦
      (w 0 + r k * (2 * c + (1 / 2 : ℝ) * r k * w 1) ^ 2) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
    have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hwk0 : Tendsto (fun k ↦ wk k 0) atTop (𝓝 (w 0)) := by
      have hsq : Tendsto (fun k ↦ r k * (2 * c + (1 / 2 : ℝ) * r k * w 1) ^ 2) atTop (𝓝 0) := by
        simpa using hr₀.mul (((tendsto_const_nhds (x := 2 * c)).add
          ((hr₀.const_mul (1 / 2 : ℝ)).mul_const (w 1))).pow 2)
      have hadd := (tendsto_const_nhds (x := w 0)).add hsq
      convert hadd using 1
      · ext k; simp [wk, EuclideanSpace.single]
      · simp
    have hwk1 : Tendsto (fun k ↦ wk k 1) atTop (𝓝 (w 1)) := by
      have h1 : ∀ k, wk k 1 = w 1 := fun k ↦ by simp [wk, EuclideanSpace.single]
      exact tendsto_const_nhds.congr fun k ↦ (h1 k).symm
    refine ⟨t, r, wk, fun k ↦ sq_pos_of_pos (hr_pos k), hr_pos, by simpa [t] using hr₀.pow 2, hr₀,
      hr₀.congr fun k ↦ by dsimp [t]; field_simp [(hr_pos k).ne'],
      e2_tendsto_of_coords hwk0 hwk1, fun k ↦ ?_⟩
    rw [mem_example416Set_iff]
    have hc0 : ((0 : E2) + t k • ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 0 =
        (1 / 2 : ℝ) * r k ^ 3 * (w 0 + r k * (2 * c + (1 / 2 : ℝ) * r k * w 1) ^ 2) := by
      conv_lhs => simp [t, wk, EuclideanSpace.single]
      ring
    have hc1 : ((0 : E2) + t k • ((2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 1 =
        r k ^ 2 * (2 * c + (1 / 2 : ℝ) * r k * w 1) := by
      conv_lhs => simp [t, wk, EuclideanSpace.single]
      ring
    rw [hc0, hc1]
    have hnn : 0 ≤ (1 / 2 : ℝ) * r k ^ 3 * w 0 :=
      mul_nonneg (by have := hr_pos k; positivity) hw0
    linarith [show (r k ^ 2 * (2 * c + (1 / 2 : ℝ) * r k * w 1)) ^ 2 / 2 =
      (1 / 2 : ℝ) * r k ^ 3 * (r k * (2 * c + (1 / 2 : ℝ) * r k * w 1) ^ 2) by ring]

private lemma image_orth_example416Map {c : ℝ} (hc : c ≠ 0) :
    fderiv ℝ example416Map 0 ''
      {u : E2 | ⟪u, c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 ∧ u ≠ 0} =
      {w : E2 | w 0 ≠ 0 ∧ w 1 = 0} := by
  ext w; constructor
  · rintro ⟨u, ⟨horth, hne⟩, rfl⟩
    rw [e2_inner] at horth
    simp [EuclideanSpace.single] at horth
    have hu1 : u 1 = 0 := horth.resolve_right hc
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hne (e2_ext (by simpa using h0) (by simpa using hu1))
    rw [fderiv_example416Map_zero_apply]
    simp [hu0, hu1, EuclideanSpace.single]
  · rintro ⟨hw0, hw1⟩
    refine ⟨w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ⟨?_, ?_⟩, ?_⟩
    · rw [e2_inner]; simp [EuclideanSpace.single]
    · intro h0
      exact hw0 (by
        have h0' : (w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) 0 = 0 := by simp [h0]
        simpa [EuclideanSpace.single] using h0')
    · rw [fderiv_example416Map_zero_apply]
      exact e2_ext (by simp [EuclideanSpace.single])
        (by simp [hw1, EuclideanSpace.single])

/-- The outer second-order tangent set $T_K^2(0; \nabla g(0) e_2)$ equals
$\{(w_1, w_2) \in \mathbb{R}^2 \mid w_1 \ge 4\}$. -/
theorem secondOrderTangentSet_example416Set :
    VariationalAnalysis.secondOrderTangentSet example416Set 0
      (fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      {w | 4 ≤ w 0} := by
  have hdg : fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (2 * 1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [fderiv_example416Map_zero_apply]; simp [EuclideanSpace.single]
  rw [hdg, secondOrderTangentSet_example416Set_smul]; norm_num

/-- The intersection $T_K''(0; \nabla g(0) e_2) \cap \nabla g(0)(\{e_2\}^\perp \setminus \{0\})$
equals $\{(w_1, w_2) \in \mathbb{R}^2 \mid w_1 > 0 \land w_2 = 0\}$. -/
theorem asympSecondOrderTangentCone_inter_example416Set :
    asympSecondOrderTangentCone example416Set 0
      (fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) ∩
      fderiv ℝ example416Map 0 ''
        {u | ⟪u, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 ∧ u ≠ 0} =
      {w | 0 < w 0 ∧ w 1 = 0} := by
  have hdg : fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (2 * 1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [fderiv_example416Map_zero_apply]; simp [EuclideanSpace.single]
  rw [hdg, asympSecondOrderTangentCone_example416Set_smul,
    show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
      (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by simp,
    image_orth_example416Map one_ne_zero]
  ext w; simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨h0, hne, h1⟩ ↦ ⟨lt_of_le_of_ne h0 hne.symm, h1⟩,
    fun ⟨hpos, h1⟩ ↦ ⟨hpos.le, hpos.ne', h1⟩⟩

private lemma sufficient_witness_example416 {c : ℝ} (hc : c ≠ 0) :
    let d : E2 := c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ∃ lam : E2, gradient example416Obj 0 + (fderiv ℝ example416Map 0).adjoint lam = 0 ∧
      (∀ v ∈ asympSecondOrderTangentCone example416Set (example416Map 0)
        (fderiv ℝ example416Map 0 d) ∩ fderiv ℝ example416Map 0 '' {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0},
        ⟪lam, v⟫_ℝ < 0) ∧
      (0 : EReal) < (lagrangianHess example416Obj example416Map 0 lam d : EReal) -
        supportFn (VariationalAnalysis.secondOrderTangentSet example416Set (example416Map 0)
          (fderiv ℝ example416Map 0 d)) lam := by
  intro d
  have hg0 : example416Map 0 = 0 := by simp
  have hdg : fderiv ℝ example416Map 0 d =
      (2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [fderiv_example416Map_zero_apply]; simp [d, EuclideanSpace.single]
  refine ⟨-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_, ?_, ?_⟩
  · rw [gradient_example416Obj_zero, adjoint_fderiv_example416Map_zero_neg_e0, add_neg_cancel]
  · intro v hv
    rw [hg0, hdg, asympSecondOrderTangentCone_example416Set_smul,
      image_orth_example416Map hc] at hv
    have hv0 : 0 < v 0 := lt_of_le_of_ne hv.1 hv.2.1.symm
    rw [e2_inner]; simp [EuclideanSpace.single]; linarith
  · rw [hg0, hdg, secondOrderTangentSet_example416Set_smul, lagrangianHess_example416]
    have hd0 : d 0 = 0 := by simp [d, EuclideanSpace.single]
    rw [hd0, sq, mul_zero, mul_zero]
    have hsup : supportFn {w : E2 | 4 * c ^ 2 ≤ w 0}
        (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≤ ((-(4 * c ^ 2) : ℝ) : EReal) := by
      rw [supportFn_le_iff]
      intro w hw
      rw [EReal.coe_le_coe_iff, e2_inner]
      simp [EuclideanSpace.single]
      linarith [show 4 * c ^ 2 ≤ w 0 from hw]
    have hpos : (0 : EReal) < ((4 * c ^ 2 : ℝ) : EReal) := by
      exact_mod_cast (by have := sq_pos_of_ne_zero hc; positivity : (0 : ℝ) < 4 * c ^ 2)
    calc (0 : EReal) < ((4 * c ^ 2 : ℝ) : EReal) := hpos
      _ = ((0 : ℝ) : EReal) - ((-(4 * c ^ 2) : ℝ) : EReal) := by norm_cast; ring
      _ ≤ ((0 : ℝ) : EReal) - supportFn {w : E2 | 4 * c ^ 2 ≤ w 0}
          (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := EReal.sub_le_sub le_rfl hsup

/-- Directional second-order growth holds at $0$ in direction $e_2$ for the constrained quadratic
problem. -/
theorem hasDirSecondOrderGrowth_example416 :
    HasDirSecondOrderGrowth example416Obj (example416Map ⁻¹' example416Set) 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  refine second_order_sufficient_dir_explicit contDiffAt_example416Obj contDiffAt_example416Map
    (by simp) e2_single_one_ne_zero
    (by rw [gradient_example416Obj_zero, e2_inner]
        simp [EuclideanSpace.single]) ?_
  simpa using sufficient_witness_example416 one_ne_zero

/-- Global second-order growth holds at $0$ for the constrained quadratic problem. -/
theorem hasSecondOrderGrowth_example416 :
    HasSecondOrderGrowth example416Obj (example416Map ⁻¹' example416Set) 0 := by
  refine second_order_sufficient_global_explicit contDiffAt_example416Obj contDiffAt_example416Map
    (by simp) ?_ ?_
  · intro d hd
    rw [posTangentConeAt_preimage_example416Set] at hd
    rw [gradient_example416Obj_zero, e2_inner]
    simpa [EuclideanSpace.single] using hd
  · intro d hd hd_ne
    rw [mem_criticalCone_iff, show example416Map 0 = 0 by simp, posTangentConeAt_example416Set,
      fderiv_example416Map_zero_apply, gradient_example416Obj_zero, e2_inner] at hd
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one,
      mul_zero, add_zero, one_mul, zero_mul] at hd
    have hd0 : d 0 = 0 := le_antisymm hd.2 hd.1
    have hd1 : d 1 ≠ 0 := fun h1 ↦ hd_ne (e2_ext (by simpa using hd0) (by simpa using h1))
    have hdeq : d = d 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      e2_ext (by simp [hd0, EuclideanSpace.single])
        (by simp [EuclideanSpace.single])
    rw [hdeq]
    exact sufficient_witness_example416 hd1

/-- The origin is a local minimizer of $f$ over $g^{-1}(K)$. -/
theorem isLocalMinOn_example416 :
    IsLocalMinOn example416Obj (example416Map ⁻¹' example416Set) 0 :=
  hasSecondOrderGrowth_example416.isLocalMinOn

/-- For the half-cusp variant $K_2 = \{y \in \mathbb{R}^2 \mid y_1 \ge 0 \land y_1^2 = y_2^3\}$,
the outer second-order tangent set $T_{K_2}^2(0; \nabla g(0) e_2)$ is empty. -/
theorem secondOrderTangentSet_example416CuspSet :
    VariationalAnalysis.secondOrderTangentSet example416CuspSet 0
      (fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = ∅ := by
  have hdg : fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [fderiv_example416Map_zero_apply]; simp [EuclideanSpace.single]
  have hsub : example416CuspSet ⊆ example25Set := fun y hy ↦
    mem_example25Set_iff.2 (sub_eq_zero.2 (mem_example416CuspSet_iff.1 hy).2)
  rw [hdg]
  suffices hsub2 : VariationalAnalysis.secondOrderTangentSet example416CuspSet 0
      ((2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ⊆ ∅ from
    Set.subset_empty_iff.1 hsub2
  refine Set.Subset.trans
    (VariationalAnalysis.secondOrderTangentSet_mono hsub 0
      ((2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) ?_
  rw [secondOrderTangentSet_smul_pos example25Set 0 _ (by norm_num : (0 : ℝ) < 2),
    secondOrderTangentSet_example25Set]
  simp

/-- For the half-cusp variant $K_2$, the asymptotic second-order tangent cone
$T_{K_2}''(0; \nabla g(0) e_2)$ is the right half-plane $\mathbb{R}_+ \times \mathbb{R}$. -/
theorem asympSecondOrderTangentCone_example416CuspSet :
    asympSecondOrderTangentCone example416CuspSet 0
      (fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      {w | 0 ≤ w 0} := by
  have hdg : fderiv ℝ example416Map 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [fderiv_example416Map_zero_apply]; simp [EuclideanSpace.single]
  rw [hdg, asympSecondOrderTangentCone_smul_pos example416CuspSet 0 _ (by norm_num : (0 : ℝ) < 2)]
  ext w; constructor
  · intro hw
    obtain ⟨t, r, wk, ht_pos, hr_pos, _, _, _, hwk, hmem⟩ :=
      mem_asympSecondOrderTangentCone_iff.1 hw
    exact ge_of_tendsto (e2_coord_tendsto hwk 0) (Eventually.of_forall fun k ↦ by
      have hk := (mem_example416CuspSet_iff.1 (hmem k)).1
      have hc0 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          ((1 / 2 : ℝ) * t k * r k) • wk k) 0 = (1 / 2 : ℝ) * t k * r k * wk k 0 := by
        simp [EuclideanSpace.single]
      rw [hc0] at hk
      exact nonneg_of_mul_nonneg_right hk (by have := ht_pos k; have := hr_pos k; positivity))
  · intro hw0
    obtain ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hcurve, hnn⟩ := cusp_asymp_seq w
    exact mem_asympSecondOrderTangentCone_iff.2 ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk,
      fun k ↦ by rw [mem_example416CuspSet_iff, zero_add]; exact ⟨hnn hw0 k, hcurve k⟩⟩

/-- Directional second-order growth holds at $0$ in direction $e_2$ for the half-cusp variant,
where the outer second-order tangent set is empty and condition (ii) holds vacuously. -/
theorem hasDirSecondOrderGrowth_example416Cusp :
    HasDirSecondOrderGrowth example416Obj (example416Map ⁻¹' example416CuspSet) 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  refine second_order_sufficient_dir_explicit contDiffAt_example416Obj contDiffAt_example416Map
    (by simp) e2_single_one_ne_zero
    (by rw [gradient_example416Obj_zero, e2_inner]
        simp [EuclideanSpace.single]) ?_
  have hg0 : example416Map 0 = 0 := by simp
  refine ⟨-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_, ?_, ?_⟩
  · rw [gradient_example416Obj_zero, adjoint_fderiv_example416Map_zero_neg_e0, add_neg_cancel]
  · intro v hv
    rw [hg0, asympSecondOrderTangentCone_example416CuspSet,
      show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
        (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by simp,
      image_orth_example416Map one_ne_zero] at hv
    have hv0 : 0 < v 0 := lt_of_le_of_ne hv.1 hv.2.1.symm
    rw [e2_inner]; simp [EuclideanSpace.single]; linarith
  · rw [hg0, secondOrderTangentSet_example416CuspSet, supportFn_empty]
    simp [EReal.sub_bot]

end Example416

end Papers.arxiv_2404_17696
