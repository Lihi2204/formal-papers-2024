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

/-!
# Second-Order Sufficient Optimality Conditions

Formalizes Section 4 (`\label{li}` through `\label{cor4.15}`) of Ouyang, Ye, and Zhang
(`arXiv:2404.17696`). Anchored to `main.tex`:
- Lemma `\label{li}` (`main.tex:971-977`): `lemma_li_literal_counterexample`,
  `exists_subseq_secondOrderTangent_or_asymp`.
- Theorem `\label{sff}` (`main.tex:979-1042`): `second_order_sufficient_dir`,
  `isDirLocalMinOn_of_second_order_sufficient_dir`, `second_order_sufficient_global`,
  `isLocalMinOn_of_second_order_sufficient_global`.
- Corollary `\label{cor4.15}` (`main.tex:1045-1052`): `second_order_sufficient_dir_explicit`,
  `second_order_sufficient_global_explicit`,
  `isLocalMinOn_of_second_order_sufficient_global_explicit`.

## Formalization Notes

Lemma `\label{li}` (`main.tex:971-977`) omits passing to a subsequence in its literal statement:
for $S = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_2^2 = x_1^4 / 4\}$ at $\bar x = (0, 0)$ with
$x_k = (s_k, (-1)^k s_k^2 / 2)$, $s_k = 1 / (k + 1)$, the parabolic quotients alternate between
$(0, 1)$ and $(0, -1)$ while the asymptotic quotients tend to $0$ whenever $t_k / r_k \to 0$.
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2404_17696

section Helpers

private lemma asympSecondOrderTangentCone_smul_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {xBar u w : E} {c : ℝ} (hc : 0 < c)
    (hw : w ∈ asympSecondOrderTangentCone S xBar u) :
    w ∈ asympSecondOrderTangentCone S xBar (c • u) := by
  rw [mem_asympSecondOrderTangentCone_iff] at hw ⊢
  rcases hw with ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hmem⟩
  refine ⟨fun k ↦ t k / c, fun k ↦ c * r k, wk, fun k ↦ div_pos (ht_pos k) hc,
    fun k ↦ mul_pos hc (hr_pos k), by simpa using ht₀.div_const c,
    by simpa using hr₀.const_mul c, ?_, hwk, fun k ↦ ?_⟩
  · exact (by simpa using htr.div_const (c ^ 2) : Tendsto (fun k ↦ t k / r k / c ^ 2) atTop
      (𝓝 0)).congr fun k ↦ by field_simp [hc.ne', (hr_pos k).ne']
  · rw [smul_smul, div_mul_cancel₀ _ hc.ne', show (1 / 2 : ℝ) * (t k / c) * (c * r k) =
      (1 / 2 : ℝ) * t k * r k by field_simp [hc.ne']]; exact hmem k

private lemma tendsto_inv_smul_sub_fderiv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : E → G} {xBar d : E} {t : ℕ → ℝ} {dk : ℕ → E}
    (hh : DifferentiableAt ℝ h xBar) (ht_pos : ∀ k, 0 < t k) (ht₀ : Tendsto t atTop (𝓝 0))
    (hdk : Tendsto dk atTop (𝓝 d)) :
    Tendsto (fun k ↦ (t k)⁻¹ • (h (xBar + t k • dk k) - h xBar)) atTop
      (𝓝 (fderiv ℝ h xBar d)) := by
  have hdiff : Tendsto (fun k ↦ (t k)⁻¹ • (h (xBar + t k • dk k) - h xBar) -
      fderiv ℝ h xBar (dk k)) atTop (𝓝 (0 : G)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := ε / (‖d‖ + 1); have hδ : 0 < δ := div_pos hε (by positivity)
    have hx_lim : Tendsto (fun k ↦ xBar + t k • dk k) atTop (𝓝 xBar) := by
      simpa using (tendsto_const_nhds (x := xBar)).add (ht₀.smul hdk)
    filter_upwards
      [hx_lim.eventually ((Asymptotics.isLittleO_iff.1 hh.hasFDerivAt.isLittleO) hδ),
        hdk.norm.eventually (Iio_mem_nhds (by linarith : ‖d‖ < ‖d‖ + 1))] with k hk1 hk2
    have htk := ht_pos k
    have heq : (t k)⁻¹ • (h (xBar + t k • dk k) - h xBar) - fderiv ℝ h xBar (dk k) =
        (t k)⁻¹ • (h (xBar + t k • dk k) - h xBar - fderiv ℝ h xBar (t k • dk k)) := by
      rw [← inv_smul_smul₀ htk.ne' (fderiv ℝ h xBar (dk k)), ← map_smul, ← smul_sub]
    rw [add_sub_cancel_left] at hk1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), heq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 htk.le)]
    calc (t k)⁻¹ * ‖h (xBar + t k • dk k) - h xBar - fderiv ℝ h xBar (t k • dk k)‖
        ≤ (t k)⁻¹ * (δ * ‖t k • dk k‖) := by gcongr
      _ = δ * ‖dk k‖ := by rw [norm_smul, Real.norm_of_nonneg htk.le]; field_simp [htk.ne']
      _ < δ * (‖d‖ + 1) := mul_lt_mul_of_pos_left hk2 hδ
      _ = ε := div_mul_cancel₀ ε (by positivity)
  simpa using hdiff.add (((fderiv ℝ h xBar).continuous.tendsto d).comp hdk)

private lemma mem_posTangentConeAt_fderiv_of_mem_preimage
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {K : Set F} {xBar d : E}
    (hg : DifferentiableAt ℝ g xBar) (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar) :
    fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hd ⊢
  rcases hd with ⟨t, dk, ht_pos, ht₀, hdk, hmem⟩
  refine ⟨t, fun k ↦ (t k)⁻¹ • (g (xBar + t k • dk k) - g xBar), ht_pos, ht₀,
    tendsto_inv_smul_sub_fderiv hg ht_pos ht₀ hdk, fun k ↦ ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]; exact hmem k

private lemma tendsto_second_order_quotient
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E → G} {xBar u w₀ : E} {t r : ℕ → ℝ} {w : ℕ → E} {c : ℝ}
    (hh : ContDiffAt ℝ 2 h xBar) (ht_pos : ∀ k, 0 < t k) (hr_pos : ∀ k, 0 < r k)
    (ht₀ : Tendsto t atTop (𝓝 0)) (hr₀ : Tendsto r atTop (𝓝 0))
    (htr : Tendsto (fun k ↦ t k / r k) atTop (𝓝 c)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun k ↦ (2 / (t k * r k)) •
      (h (xBar + t k • u + (1 / 2 * t k * r k) • w k) - h xBar - t k • fderiv ℝ h xBar u))
      atTop (𝓝 (fderiv ℝ h xBar w₀ + c • fderiv ℝ (fderiv ℝ h) xBar u u)) := by
  let Dh := fderiv ℝ h xBar; let D2h := fderiv ℝ (fderiv ℝ h) xBar
  let z : ℕ → E := fun k ↦ u + (1 / 2 * r k) • w k
  have hz : Tendsto z atTop (𝓝 u) := by
    simpa [z] using (tendsto_const_nhds (x := u)).add ((hr₀.const_mul (1 / 2 : ℝ)).smul hw)
  have hR0 : Tendsto (fun k ↦ ((t k)⁻¹ ^ 2) • (h (xBar + t k • z k) - h xBar -
      Dh (t k • z k) - (1 / 2 : ℝ) • D2h (t k • z k) (t k • z k))) atTop (𝓝 (0 : G)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro η hη
    let ε : ℝ := η / (‖u‖ ^ 2 + 1); have hε : 0 < ε := div_pos hη (by positivity)
    obtain ⟨δ, hδ, hrem⟩ := taylor_second_order_norm_le hh hε
    have hv_norm : Tendsto (fun k ↦ ‖t k • z k‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using (ht₀.smul hz).norm
    filter_upwards [hv_norm.eventually (Iio_mem_nhds hδ),
      (hz.norm.pow 2).eventually (Iio_mem_nhds (by linarith : ‖u‖ ^ 2 < ‖u‖ ^ 2 + 1))]
      with k hvk hzk
    have htk := ht_pos k
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    calc (t k)⁻¹ ^ 2 * ‖h (xBar + t k • z k) - h xBar - Dh (t k • z k) -
          (1 / 2 : ℝ) • D2h (t k • z k) (t k • z k)‖
        ≤ (t k)⁻¹ ^ 2 * (ε * ‖t k • z k‖ ^ 2) := by gcongr; exact hrem _ hvk
      _ = ε * ‖z k‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg htk.le, mul_pow]; field_simp [htk.ne']
      _ < ε * (‖u‖ ^ 2 + 1) := mul_lt_mul_of_pos_left hzk hε
      _ = η := div_mul_cancel₀ η (by positivity)
  have hR : Tendsto (fun k ↦ (2 * (t k / r k)) • (((t k)⁻¹ ^ 2) • (h (xBar + t k • z k) -
      h xBar - Dh (t k • z k) - (1 / 2 : ℝ) • D2h (t k • z k) (t k • z k)))) atTop (𝓝 0) := by
    simpa using (htr.const_mul (2 : ℝ)).smul hR0
  have hsum := ((hR.add ((Dh.continuous.tendsto w₀).comp hw)).add
    (htr.smul ((D2h.continuous₂.tendsto (u, u)).comp (hz.prodMk_nhds hz))))
  rw [zero_add] at hsum; refine hsum.congr fun k ↦ ?_
  have hpt : xBar + t k • z k = xBar + t k • u + (1 / 2 * t k * r k) • w k := by
    dsimp only [z]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
  have hDh : Dh (t k • z k) = t k • Dh u + (1 / 2 * t k * r k) • Dh (w k) := by
    dsimp only [z]; rw [map_smul, map_add, map_smul, smul_add, smul_smul]; congr 2; ring
  have hD2h : (1 / 2 : ℝ) • D2h (t k • z k) (t k • z k) =
      (1 / 2 * (t k) ^ 2) • D2h (z k) (z k) := by
    simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
  have htk := (ht_pos k).ne'; have hrk := (hr_pos k).ne'
  dsimp only [Function.comp_apply, Function.uncurry]
  rw [add_right_comm, smul_smul, show 2 * (t k / r k) * (t k)⁻¹ ^ 2 = 2 / (t k * r k) by
    field_simp [htk, hrk], hpt, hDh, hD2h]
  have hdiff : h (xBar + t k • u + (1 / 2 * t k * r k) • w k) - h xBar -
      (t k • Dh u + (1 / 2 * t k * r k) • Dh (w k)) - (1 / 2 * (t k) ^ 2) • D2h (z k) (z k) =
      (h (xBar + t k • u + (1 / 2 * t k * r k) • w k) - h xBar - t k • Dh u) -
        ((1 / 2 * t k * r k) • Dh (w k) + (1 / 2 * (t k) ^ 2) • D2h (z k) (z k)) := by abel
  rw [hdiff, smul_sub, smul_add, smul_smul, smul_smul,
    show 2 / (t k * r k) * (1 / 2 * t k * r k) = 1 by field_simp [htk, hrk],
    show 2 / (t k * r k) * (1 / 2 * (t k) ^ 2) = t k / r k by field_simp [htk, hrk], one_smul]
  abel

private lemma tendsto_parabolic_second_order
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E → G} {xBar u w₀ : E} {t : ℕ → ℝ} {w : ℕ → E}
    (hh : ContDiffAt ℝ 2 h xBar) (ht_pos : ∀ k, 0 < t k)
    (ht₀ : Tendsto t atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun k ↦ (2 / (t k) ^ 2) •
      (h (xBar + t k • u + (1 / 2 * (t k) ^ 2) • w k) - h xBar - t k • fderiv ℝ h xBar u))
      atTop (𝓝 (fderiv ℝ h xBar w₀ + fderiv ℝ (fderiv ℝ h) xBar u u)) := by
  have h1 : Tendsto (fun k ↦ t k / t k) atTop (𝓝 (1 : ℝ)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (div_self (ht_pos k).ne').symm
  simpa [sq, mul_assoc] using tendsto_second_order_quotient hh ht_pos ht_pos ht₀ ht₀ h1 hw

private lemma image_asympSecondOrderTangentCone_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F} {K : Set F} {xBar d w : E}
    (hg : ContDiffAt ℝ 2 g xBar) (hw : w ∈ asympSecondOrderTangentCone (g ⁻¹' K) xBar d) :
    fderiv ℝ g xBar w ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) := by
  rw [mem_asympSecondOrderTangentCone_iff] at hw ⊢
  rcases hw with ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hmem⟩
  refine ⟨t, r, fun k ↦ (2 / (t k * r k)) • (g (xBar + t k • d +
      ((1 / 2 : ℝ) * t k * r k) • wk k) - g xBar - t k • fderiv ℝ g xBar d),
    ht_pos, hr_pos, ht₀, hr₀, htr, ?_, fun k ↦ ?_⟩
  · simpa [mul_assoc] using tendsto_second_order_quotient hg ht_pos hr_pos ht₀ hr₀ htr hwk
  · rw [smul_smul, show ((1 / 2 : ℝ) * t k * r k) * (2 / (t k * r k)) = 1 by
      field_simp [(ht_pos k).ne', (hr_pos k).ne'], one_smul]
    simpa [Set.mem_preimage, add_assoc] using hmem k

private lemma image_secondOrderTangentSet_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F} {K : Set F} {xBar d w : E}
    (hg : ContDiffAt ℝ 2 g xBar)
    (hw : w ∈ VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d) :
    fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d ∈
      VariationalAnalysis.secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d) := by
  rw [VariationalAnalysis.mem_secondOrderTangentSet_iff] at hw ⊢
  rcases hw with ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩
  refine ⟨t, fun k ↦ (2 / (t k) ^ 2) •
    (g (xBar + t k • d + (1 / 2 * (t k) ^ 2) • wk k) - g xBar - t k • fderiv ℝ g xBar d),
    ht_pos, ht₀, tendsto_parabolic_second_order hg ht_pos ht₀ hwk, fun k ↦ ?_⟩
  rw [smul_smul, show (1 / 2 * (t k) ^ 2) * (2 / (t k) ^ 2) = 1 by field_simp [(ht_pos k).ne'],
    one_smul]
  simpa [Set.mem_preimage, add_assoc] using hmem k

end Helpers

section SubsequenceSelection

/-- Counterexample showing that the literal full-sequence statement of the second-order
subsequence selection lemma fails for a closed planar set $S \subseteq \mathbb{R}^2$ without
passing to a subsequence. -/
theorem lemma_li_literal_counterexample :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (xBar d : EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsClosed S ∧ xBar ∈ S ∧ (∀ k, x k ∈ S ∧ x k ≠ xBar) ∧
      Tendsto x atTop (𝓝 xBar) ∧ d ∈ posTangentConeAt S xBar ∧ d ≠ 0 ∧
      Tendsto (fun k ↦ ‖x k - xBar‖⁻¹ • (x k - xBar)) atTop (𝓝 d) ∧
      (¬ ∃ w : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun k ↦ (2 / ‖x k - xBar‖ ^ 2) • (x k - xBar - ‖x k - xBar‖ • d))
          atTop (𝓝 w)) ∧
      (¬ ∃ (r : ℕ → ℝ) (w : EuclideanSpace ℝ (Fin 2)),
        w ≠ 0 ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖x k - xBar‖ / r k) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (2 / (‖x k - xBar‖ * r k)) • (x k - xBar - ‖x k - xBar‖ • d))
          atTop (𝓝 w)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | (p 1) ^ 2 = (p 0) ^ 4 / 4}
  let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ s k • e₀ + ((-1 : ℝ) ^ k * (s k) ^ 2 / 2) • e₁
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; positivity
  have hs₀ : Tendsto s atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx0 : ∀ k, (x k) 0 = s k := fun k ↦ by simp [x, e₀, e₁]
  have hx1 : ∀ k, (x k) 1 = (-1 : ℝ) ^ k * (s k) ^ 2 / 2 := fun k ↦ by simp [x, e₀, e₁]
  have hneg1 : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hS_closed : IsClosed S := by
    have hpre : S = (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1) ^ 2 - (p 0) ^ 4 / 4) ⁻¹' {0} := by
      ext p; simp [S, sub_eq_zero]
    rw [hpre]
    exact isClosed_singleton.preimage (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 4).div_const 4))
  have hxS : ∀ k, x k ∈ S ∧ x k ≠ 0 := fun k ↦ ⟨by
    change ((x k) 1) ^ 2 = ((x k) 0) ^ 4 / 4; rw [hx0, hx1]
    calc ((-1 : ℝ) ^ k * (s k) ^ 2 / 2) ^ 2 = ((-1 : ℝ) ^ k) ^ 2 * (s k) ^ 4 / 4 := by ring
      _ = (s k) ^ 4 / 4 := by rw [hneg1 k, one_mul],
    fun h0 ↦ by have h : (x k) 0 = 0 := by simp [h0]
                rw [hx0] at h; linarith [hs_pos k]⟩
  have hx_tend : Tendsto x atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
    have hc1 : Tendsto (fun k ↦ (-1 : ℝ) ^ k * (s k) ^ 2 / 2) atTop (𝓝 (0 : ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ k, ‖(-1 : ℝ) ^ k * (s k) ^ 2 / 2‖ = (s k) ^ 2 / 2 := fun k ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
      simpa [hnorm] using (hs₀.pow 2).div_const 2
    simpa using (hs₀.smul_const e₀).add (hc1.smul_const e₁)
  have hnorm_sq : ∀ k, ‖x k‖ ^ 2 = (s k) ^ 2 * (1 + (s k) ^ 2 / 4) := fun k ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx0, hx1, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    calc (s k) ^ 2 + ((-1 : ℝ) ^ k * (s k) ^ 2 / 2) ^ 2
        = (s k) ^ 2 + (((-1 : ℝ) ^ k) ^ 2 * (s k) ^ 4 / 4) := by ring
      _ = (s k) ^ 2 * (1 + (s k) ^ 2 / 4) := by rw [hneg1 k]; ring
  have hs_le_norm : ∀ k, s k ≤ ‖x k‖ := fun k ↦ le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [hnorm_sq]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [sq_nonneg (s k)]))
  have hdiff_bd : ∀ k, ‖x k - ‖x k‖ • e₀‖ ≤ ‖x k‖ ^ 2 := fun k ↦ by
    have hc0 : (s k - ‖x k‖) ^ 2 ≤ (s k) ^ 4 / 4 := by
      calc (s k - ‖x k‖) ^ 2 = (‖x k‖ - s k) * (‖x k‖ - s k) := by ring
        _ ≤ (‖x k‖ - s k) * (‖x k‖ + s k) :=
          mul_le_mul_of_nonneg_left (by linarith [hs_pos k]) (sub_nonneg.2 (hs_le_norm k))
        _ = ‖x k‖ ^ 2 - (s k) ^ 2 := by ring
        _ = (s k) ^ 4 / 4 := by rw [hnorm_sq]; ring
    have hpow : (s k) ^ 4 ≤ (‖x k‖ ^ 2) ^ 2 := (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (hs_pos k).le (hs_le_norm k) 2) 2).trans_eq' (by ring)
    have hsq_le : ‖x k - ‖x k‖ • e₀‖ ^ 2 ≤ (‖x k‖ ^ 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        show (x k - ‖x k‖ • e₀) 0 = s k - ‖x k‖ by simp [hx0, e₀],
        show (x k - ‖x k‖ • e₀) 1 = (-1 : ℝ) ^ k * (s k) ^ 2 / 2 by simp [hx1, e₀],
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        show ((-1 : ℝ) ^ k * (s k) ^ 2 / 2) ^ 2 = ((-1 : ℝ) ^ k) ^ 2 * (s k) ^ 4 / 4 by ring,
        hneg1 k, one_mul]
      linarith [pow_nonneg (hs_pos k).le 4]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  have hx_norm₀ : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using tendsto_norm_zero.comp hx_tend
  have hunit_lim : Tendsto (fun k ↦ ‖x k - 0‖⁻¹ • (x k - 0)) atTop (𝓝 e₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hx_norm₀
    have hxk : ‖x k‖ ≠ 0 := norm_ne_zero_iff.2 (hxS k).2
    rw [sub_zero, show ‖x k‖⁻¹ • x k - e₀ = ‖x k‖⁻¹ • (x k - ‖x k‖ • e₀) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hxk, one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hdiff_bd k) (inv_nonneg.2 (norm_nonneg _))).trans_eq
      (by field_simp [hxk])
  have he0_tan : e₀ ∈ posTangentConeAt S 0 := by
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun k ↦ ‖x k‖, fun k ↦ ‖x k‖⁻¹ • x k, fun k ↦ norm_pos_iff.2 (hxS k).2,
      hx_norm₀, by simpa using hunit_lim, fun k ↦ ?_⟩
    rw [zero_add, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hxS k).2), one_smul]
    exact (hxS k).1
  have he0_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h : e₀ 0 = 0 := by simp [h0]
    simp [e₀] at h
  refine ⟨S, 0, e₀, x, hS_closed, by simp [S], hxS, hx_tend, he0_tan, he0_ne, hunit_lim, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    have hw1 : Tendsto (fun k ↦ (-1 : ℝ) ^ k / (1 + (s k) ^ 2 / 4)) atTop (𝓝 (w 1)) := by
      refine (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto w).comp hw).congr
        fun k ↦ ?_
      dsimp only [Function.comp_apply]
      simp only [sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx1,
        show e₀ 1 = 0 by simp [e₀], mul_zero, sub_zero, hnorm_sq]
      have hsk := (hs_pos k).ne'; have hden : 1 + (s k) ^ 2 / 4 ≠ 0 := by positivity
      field_simp [hsk, hden]
    have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      StrictMono.tendsto_atTop fun _ _ h ↦ by omega
    have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      StrictMono.tendsto_atTop fun _ _ h ↦ by omega
    have hinv : Tendsto (fun k ↦ (1 + (s k) ^ 2 / 4)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ((hs₀.pow 2).div_const 4)).inv₀
        (by norm_num)
    have heven : Tendsto (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m) / (1 + (s (2 * m)) ^ 2 / 4))
        atTop (𝓝 (1 : ℝ)) := (hinv.comp h2m).congr fun m ↦ by
      dsimp; rw [pow_mul, neg_one_sq, one_pow, one_div]
    have hodd : Tendsto (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1) / (1 + (s (2 * m + 1)) ^ 2 / 4))
        atTop (𝓝 (-1 : ℝ)) := (hinv.comp h2m1).neg.congr fun m ↦ by
      dsimp; rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_div, one_div]
    exact absurd ((tendsto_nhds_unique (hw1.comp h2m) heven).symm.trans
      (tendsto_nhds_unique (hw1.comp h2m1) hodd)) (by norm_num)
  · rintro ⟨r, w, hw_ne, hr_pos, -, htr, hlim⟩
    have hzero : Tendsto (fun k ↦ (2 / (‖x k - 0‖ * r k)) • (x k - 0 - ‖x k - 0‖ • e₀))
        atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using htr.const_mul 2)
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (by have := hr_pos k; positivity)]
      exact (mul_le_mul_of_nonneg_left (hdiff_bd k)
        (by have := hr_pos k; positivity)).trans_eq (by
          have hxk : ‖x k‖ ≠ 0 := norm_ne_zero_iff.2 (hxS k).2; field_simp [hxk, (hr_pos k).ne'])
    exact hw_ne (tendsto_nhds_unique hlim hzero)

/-- Repaired subsequence selection lemma in a finite-dimensional inner product space: given
$x_k \in S \setminus \{\bar x\}$ with $x_k \to \bar x$ and
$\|x_k - \bar x\|^{-1}(x_k - \bar x) \to d$, some strictly increasing subsequence $\varphi$ has
either converging parabolic quotients in $T_S^2(\bar x; d) \cap \{d\}^\bot$ or converging
asymptotic quotients in $T_S''(\bar x; d) \cap (\{d\}^\bot \setminus \{0\})$. -/
theorem exists_subseq_secondOrderTangent_or_asymp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {xBar d : E} {x : ℕ → E}
    (hxS : ∀ k, x k ∈ S) (hxne : ∀ k, x k ≠ xBar) (hx₀ : Tendsto x atTop (𝓝 xBar))
    (hd_lim : Tendsto (fun k ↦ ‖x k - xBar‖⁻¹ • (x k - xBar)) atTop (𝓝 d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ w ∈ VariationalAnalysis.secondOrderTangentSet S xBar d, ⟪w, d⟫_ℝ = 0 ∧
        Tendsto (fun j ↦ (2 / ‖x (φ j) - xBar‖ ^ 2) •
          (x (φ j) - xBar - ‖x (φ j) - xBar‖ • d)) atTop (𝓝 w)) ∨
       (∃ (r : ℕ → ℝ) (w : E), w ∈ asympSecondOrderTangentCone S xBar d ∧
         w ≠ 0 ∧ ⟪w, d⟫_ℝ = 0 ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
         Tendsto (fun j ↦ ‖x (φ j) - xBar‖ / r j) atTop (𝓝 0) ∧
         Tendsto (fun j ↦ (2 / (‖x (φ j) - xBar‖ * r j)) •
           (x (φ j) - xBar - ‖x (φ j) - xBar‖ • d)) atTop (𝓝 w))) := by
  let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖; let dk : ℕ → E := fun k ↦ (t k)⁻¹ • (x k - xBar)
  let vk : ℕ → E := fun k ↦ (2 / (t k) ^ 2) • (x k - xBar - t k • d)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hxne k))
  have ht₀ : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa [t] using (by simpa only [sub_self] using hx₀.sub_const xBar :
      Tendsto (fun k ↦ x k - xBar) atTop (𝓝 (0 : E))).norm
  have hdk_norm : ∀ k, ‖dk k‖ = 1 := fun k ↦ by
    dsimp only [dk, t]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hxne k)))]
  have hd_norm : ‖d‖ = 1 := tendsto_nhds_unique hd_lim.norm
    (by simpa [Function.comp_def] using
      (by simp only [hdk_norm, tendsto_const_nhds_iff] : Tendsto (fun k ↦ ‖dk k‖) atTop (𝓝 1)))
  have hvk_eq : ∀ k, vk k = (2 / t k) • (dk k - d) := fun k ↦ by
    dsimp only [vk, dk]
    have hx_sub : x k - xBar = t k • ((t k)⁻¹ • (x k - xBar)) := by
      rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]
    conv_lhs => rw [hx_sub, ← smul_sub, smul_smul]
    congr 1; field_simp [(ht_pos k).ne']
  have hvk_norm : ∀ k, ‖vk k‖ = (2 / t k) * ‖dk k - d‖ := fun k ↦ by
    rw [hvk_eq, norm_smul, Real.norm_of_nonneg (by have := ht_pos k; positivity)]
  have hvk_inner : ∀ k, ⟪vk k, d⟫_ℝ = -(1 / 4 : ℝ) * t k * ‖vk k‖ ^ 2 := fun k ↦ by
    have hid : ⟪dk k - d, d⟫_ℝ = -(1 / 2 : ℝ) * ‖dk k - d‖ ^ 2 := by
      have hsq := norm_sub_sq_real (dk k) d; rw [hdk_norm k, hd_norm] at hsq
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hd_norm]; linarith
    rw [hvk_norm k, hvk_eq k, real_inner_smul_left, hid]; field_simp [(ht_pos k).ne']; ring
  have hx_rep : ∀ k, x k = xBar + t k • d + (1 / 2 * (t k) ^ 2) • vk k := fun k ↦ by
    dsimp only [vk]; rw [smul_smul, show (1 / 2 * (t k) ^ 2) * (2 / (t k) ^ 2) = 1 by
      field_simp [(ht_pos k).ne'], one_smul]; abel
  by_cases hbd : ∃ M : ℝ, ∃ᶠ k in atTop, ‖vk k‖ ≤ M
  · obtain ⟨M, hfreq⟩ := hbd
    obtain ⟨ψ, hψ_mono, hψ_bd⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨w, -, θ, hθ_mono, hw_lim⟩ :=
      (isCompact_closedBall (0 : E) M).tendsto_subseq (fun j ↦ mem_closedBall_zero_iff.2 (hψ_bd j))
    let φ : ℕ → ℕ := ψ ∘ θ; have hφ_mono : StrictMono φ := hψ_mono.comp hθ_mono
    have hw_lim' : Tendsto (fun j ↦ vk (φ j)) atTop (𝓝 w) := hw_lim
    refine ⟨φ, hφ_mono, Or.inl ⟨w, ?_, ?_, hw_lim'⟩⟩
    · rw [VariationalAnalysis.mem_secondOrderTangentSet_iff]
      refine ⟨fun j ↦ t (φ j), fun j ↦ vk (φ j), fun j ↦ ht_pos (φ j),
        ht₀.comp hφ_mono.tendsto_atTop, hw_lim', fun j ↦ by rw [← hx_rep (φ j)]; exact hxS (φ j)⟩
    · have hlhs : Tendsto (fun j ↦ ⟪vk (φ j), d⟫_ℝ) atTop (𝓝 ⟪w, d⟫_ℝ) :=
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto w).comp hw_lim'
      have hrhs : Tendsto (fun j ↦ -(1 / 4 : ℝ) * t (φ j) * ‖vk (φ j)‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((ht₀.comp hφ_mono.tendsto_atTop).const_mul (-(1 / 4 : ℝ))).mul
          (hw_lim'.norm.pow 2)
      exact tendsto_nhds_unique hlhs (hrhs.congr fun j ↦ (hvk_inner (φ j)).symm)
  · push Not at hbd
    have hvk_top : Tendsto (fun k ↦ ‖vk k‖) atTop atTop :=
      tendsto_atTop.2 fun M ↦ (hbd M).mono fun _ h ↦ h.le
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hbd 1)
    let ψ : ℕ → ℕ := fun j ↦ j + N
    have hψ_mono : StrictMono ψ := fun _ _ h ↦ by dsimp only [ψ]; omega
    have hψ_gt : ∀ j, 1 < ‖vk (ψ j)‖ := fun j ↦ hN (j + N) (by omega)
    let uk : ℕ → E := fun j ↦ ‖vk (ψ j)‖⁻¹ • vk (ψ j)
    have huk_sph : ∀ j, uk j ∈ Metric.sphere (0 : E) 1 := fun j ↦ by
      rw [mem_sphere_zero_iff_norm]; dsimp only [uk]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (by linarith [hψ_gt j])]
    obtain ⟨w, hw_sph, θ, hθ_mono, hw_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq huk_sph
    let φ : ℕ → ℕ := ψ ∘ θ; have hφ_mono : StrictMono φ := hψ_mono.comp hθ_mono
    have hφ_gt : ∀ j, 1 < ‖vk (φ j)‖ := fun j ↦ hψ_gt (θ j)
    have hφ_ne : ∀ j, ‖vk (φ j)‖ ≠ 0 := fun j ↦ by linarith [hφ_gt j]
    let r : ℕ → ℝ := fun j ↦ t (φ j) * ‖vk (φ j)‖
    have hr_pos : ∀ j, 0 < r j := fun j ↦ mul_pos (ht_pos (φ j)) (by linarith [hφ_gt j])
    have hr_eq : ∀ j, r j = 2 * ‖dk (φ j) - d‖ := fun j ↦ by
      dsimp only [r]; rw [hvk_norm]; field_simp [(ht_pos (φ j)).ne']
    have hr₀ : Tendsto r atTop (𝓝 (0 : ℝ)) := by
      have hd_sub :=
        (tendsto_iff_norm_sub_tendsto_zero.1 (hd_lim.comp hφ_mono.tendsto_atTop)).const_mul 2
      rw [mul_zero] at hd_sub; exact hd_sub.congr fun j ↦ (hr_eq j).symm
    have htr : Tendsto (fun j ↦ t (φ j) / r j) atTop (𝓝 (0 : ℝ)) := by
      refine (tendsto_inv_atTop_zero.comp (hvk_top.comp hφ_mono.tendsto_atTop)).congr fun j ↦ ?_
      dsimp only [r, Function.comp_apply]; field_simp [(ht_pos (φ j)).ne', hφ_ne j]
    have hquot : ∀ j, (2 / (t (φ j) * r j)) • (x (φ j) - xBar - t (φ j) • d) = uk (θ j) :=
      fun j ↦ by
        have hx_sub : x (φ j) - xBar - t (φ j) • d = (1 / 2 * (t (φ j)) ^ 2) • vk (φ j) := by
          rw [hx_rep (φ j)]; abel
        rw [hx_sub, smul_smul]; dsimp only [r, uk, φ, Function.comp_apply]
        congr 1; field_simp [(ht_pos (ψ (θ j))).ne', hφ_ne j]
    have hw_orth : ⟪w, d⟫_ℝ = 0 := by
      have hlhs : Tendsto (fun j ↦ ⟪uk (θ j), d⟫_ℝ) atTop (𝓝 ⟪w, d⟫_ℝ) :=
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto w).comp hw_lim
      have hid : ∀ j, ⟪uk (θ j), d⟫_ℝ = -(1 / 4 : ℝ) * r j := fun j ↦ by
        dsimp only [uk, r, φ, Function.comp_apply]
        rw [real_inner_smul_left, hvk_inner (ψ (θ j))]; field_simp [hφ_ne j]
      have hrhs : Tendsto (fun j ↦ -(1 / 4 : ℝ) * r j) atTop (𝓝 0) := by
        simpa using hr₀.const_mul (-(1 / 4 : ℝ))
      exact tendsto_nhds_unique hlhs (hrhs.congr fun j ↦ (hid j).symm)
    have hw_cone : w ∈ asympSecondOrderTangentCone S xBar d := by
      rw [mem_asympSecondOrderTangentCone_iff]
      refine ⟨fun j ↦ t (φ j), r, fun j ↦ uk (θ j), fun j ↦ ht_pos (φ j), hr_pos,
        ht₀.comp hφ_mono.tendsto_atTop, hr₀, htr, hw_lim, fun j ↦ ?_⟩
      have hpt : xBar + t (φ j) • d + ((1 / 2 : ℝ) * t (φ j) * r j) • uk (θ j) = x (φ j) := by
        rw [← hquot j, smul_smul, show ((1 / 2 : ℝ) * t (φ j) * r j) * (2 / (t (φ j) * r j)) = 1
          by field_simp [(ht_pos (φ j)).ne', (hr_pos j).ne'], one_smul]; abel
      rw [hpt]; exact hxS (φ j)
    refine ⟨φ, hφ_mono, Or.inr ⟨r, w, hw_cone, ?_, hw_orth, hr_pos, hr₀, htr, ?_⟩⟩
    · intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hw_sph; norm_num at hw_sph
    · exact hw_lim.congr fun j ↦ (hquot j).symm

end SubsequenceSelection

section SufficientConditions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Directional second-order sufficient optimality condition: under the multiplier, strict
asymptotic negativity, and strict parabolic curvature conditions at a nonzero direction $d$
with $\langle \nabla f(\bar x), d \rangle = 0$, directional second-order growth holds at
$\bar x$ in direction $d$. -/
theorem second_order_sufficient_dir {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hx : g xBar ∈ K) (hd0 : d ≠ 0) (hf0 : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hlam : ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
      (∀ v ∈ fderiv ℝ g xBar ''
        (asympSecondOrderTangentCone (g ⁻¹' K) xBar d ∩ {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}),
        ⟪lam, v⟫_ℝ < 0) ∧
      (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) - supportFn
        ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
          (VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d ∩
            {u | ⟪u, d⟫_ℝ = 0})) lam) :
    HasDirSecondOrderGrowth f (g ⁻¹' K) xBar d := by
  obtain ⟨lam, hstat, hasymp, hhess⟩ := hlam
  by_contra hnot; rw [hasDirSecondOrderGrowth_iff] at hnot
  have hneg : ∀ k : ℕ, ∃ x ∈ g ⁻¹' K, x - xBar ∈ dirNbhd d (1 / ((k : ℝ) + 1))
      (1 / ((k : ℝ) + 1)) ∧ f x < f xBar + (1 / ((k : ℝ) + 1)) * ‖x - xBar‖ ^ 2 := fun k ↦ by
    have hk : 0 < (1 / ((k : ℝ) + 1) : ℝ) := by positivity
    by_contra hc; apply hnot
    refine ⟨hx, _, hk, _, hk, _, hk, fun x hxC hxnb ↦ not_lt.1 fun hlt ↦ hc ⟨x, hxC, hxnb, hlt⟩⟩
  choose x hx_mem hx_nb hx_lt using hneg
  let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖
  have hxne : ∀ k, x k ≠ xBar := fun k h0 ↦ by
    have := hx_lt k; simp only [h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, lt_self_iff_false] at this
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hxne k))
  let u₀ : E := ‖d‖⁻¹ • d
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hd_eq : d = ‖d‖ • u₀ := by
    dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
  have hnb_bd : ∀ k, t k ≤ 1 / ((k : ℝ) + 1) ∧ ‖(t k)⁻¹ • (x k - xBar) - u₀‖ ≤ 1 / ((k : ℝ) + 1) :=
    fun k ↦ (mem_dirNbhd_iff_unit hd0 (sub_ne_zero.2 (hxne k))).1 (hx_nb k)
  have ht₀ : Tendsto t atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun k ↦ (ht_pos k).le)
    (fun k ↦ (hnb_bd k).1) tendsto_one_div_add_atTop_nhds_zero_nat
  have hx₀ : Tendsto x atTop (𝓝 xBar) := tendsto_iff_norm_sub_tendsto_zero.2 ht₀
  have hu₀_lim : Tendsto (fun k ↦ (t k)⁻¹ • (x k - xBar)) atTop (𝓝 u₀) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hnb_bd k).2) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hfu₀ : fderiv ℝ f xBar u₀ = 0 := by
    rw [← inner_gradient_eq_fderiv]; dsimp only [u₀]; rw [real_inner_smul_right, hf0, mul_zero]
  have hf_adj : ∀ v : E, fderiv ℝ f xBar v + ⟪lam, fderiv ℝ g xBar v⟫_ℝ = 0 := fun v ↦ by
    rw [← inner_gradient_eq_fderiv, ← ContinuousLinearMap.adjoint_inner_left, ← inner_add_left,
      hstat, inner_zero_left]
  obtain ⟨φ, hφ_mono, hcase⟩ := exists_subseq_secondOrderTangent_or_asymp hx_mem hxne hx₀ hu₀_lim
  have h2_lim : Tendsto (fun j : ℕ ↦ 2 / ((φ j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).const_mul (2 : ℝ)
  rcases hcase with ⟨w, hw_mem, hw_orth, hw_lim⟩ |
      ⟨r, w, hw_mem, hw_ne, hw_orth, hr_pos, hr₀, htr, hw_lim⟩
  · have hlim_f : Tendsto (fun j ↦ (2 / (t (φ j)) ^ 2) * (f (x (φ j)) - f xBar)) atTop
        (𝓝 (fderiv ℝ f xBar w + fderiv ℝ (fderiv ℝ f) xBar u₀ u₀)) := by
      refine (tendsto_parabolic_second_order (u := u₀) hf (fun j ↦ ht_pos (φ j))
        (ht₀.comp hφ_mono.tendsto_atTop) hw_lim).congr fun j ↦ ?_
      have hx_eq : xBar + t (φ j) • u₀ + (1 / 2 * (t (φ j)) ^ 2) •
          ((2 / (t (φ j)) ^ 2) • (x (φ j) - xBar - t (φ j) • u₀)) = x (φ j) := by
        rw [smul_smul (1 / 2 * (t (φ j)) ^ 2), show (1 / 2 * (t (φ j)) ^ 2) *
          (2 / (t (φ j)) ^ 2) = 1 by field_simp [(ht_pos (φ j)).ne'], one_smul]; abel
      change (2 / (t (φ j)) ^ 2) • (f (xBar + t (φ j) • u₀ + (1 / 2 * (t (φ j)) ^ 2) •
        ((2 / (t (φ j)) ^ 2) • (x (φ j) - xBar - t (φ j) • u₀))) -
        f xBar - t (φ j) • fderiv ℝ f xBar u₀) = _
      rw [hx_eq, hfu₀, smul_zero, sub_zero, smul_eq_mul]
    have hle_j : ∀ j, (2 / (t (φ j)) ^ 2) * (f (x (φ j)) - f xBar) ≤ 2 / ((φ j : ℝ) + 1) :=
      fun j ↦ (mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.2 (hx_lt (φ j))).le
        (by have := ht_pos (φ j); positivity)).trans_eq (by
          change (2 / (t (φ j)) ^ 2) * ((1 / ((φ j : ℝ) + 1)) * (t (φ j)) ^ 2) = _
          field_simp [(ht_pos (φ j)).ne'])
    have hquad_le : fderiv ℝ f xBar w + fderiv ℝ (fderiv ℝ f) xBar u₀ u₀ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_f h2_lim (Eventually.of_forall hle_j)
    let w' : E := (‖d‖ ^ 2) • w
    have hw'_tan : w' ∈ VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d := by
      have hsm := VariationalAnalysis.smul_sq_mem_secondOrderTangentSet_smul hw_mem (norm_nonneg d)
      rwa [← hd_eq] at hsm
    have hw'_orth : ⟪w', d⟫_ℝ = 0 := by
      dsimp only [w']; rw [real_inner_smul_left, hd_eq, real_inner_smul_right, hw_orth]; ring
    let v : F := fderiv ℝ g xBar w' + fderiv ℝ (fderiv ℝ g) xBar d d
    have hv_mem : v ∈ (fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
        (VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d ∩ {u | ⟪u, d⟫_ℝ = 0}) :=
      ⟨w', ⟨hw'_tan, hw'_orth⟩, rfl⟩
    have hpos_real : (0 : ℝ) < lagrangianHess f g xBar lam d - ⟪lam, v⟫_ℝ := EReal.coe_pos.1 (by
      rw [EReal.coe_sub]; exact hhess.trans_le (EReal.sub_le_sub le_rfl (le_supportFn hv_mem lam)))
    have hval : lagrangianHess f g xBar lam d - ⟪lam, v⟫_ℝ =
        ‖d‖ ^ 2 * (fderiv ℝ f xBar w + fderiv ℝ (fderiv ℝ f) xBar u₀ u₀) := by
      have hg_f := hf_adj w'
      have hw'_f : fderiv ℝ f xBar w' = ‖d‖ ^ 2 * fderiv ℝ f xBar w := by
        dsimp only [w']; rw [map_smul, smul_eq_mul]
      have hd_f : fderiv ℝ (fderiv ℝ f) xBar d d = ‖d‖ ^ 2 * fderiv ℝ (fderiv ℝ f) xBar u₀ u₀ := by
        conv_lhs => rw [hd_eq]; simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      dsimp only [v]; rw [lagrangianHess_apply, inner_add_right]; linarith
    linarith [show lagrangianHess f g xBar lam d - ⟪lam, v⟫_ℝ ≤ 0 from
      hval ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hquad_le]
  · have hlim_f : Tendsto (fun j ↦ (2 / (t (φ j) * r j)) * (f (x (φ j)) - f xBar)) atTop
        (𝓝 (fderiv ℝ f xBar w)) := by
      have htnd : Tendsto (fun j ↦ (2 / (t (φ j) * r j)) •
          (f (xBar + t (φ j) • u₀ + (1 / 2 * t (φ j) * r j) • ((2 / (t (φ j) * r j)) •
            (x (φ j) - xBar - t (φ j) • u₀))) - f xBar - t (φ j) • fderiv ℝ f xBar u₀))
          atTop (𝓝 (fderiv ℝ f xBar w)) := by
        simpa using tendsto_second_order_quotient (u := u₀) hf (fun j ↦ ht_pos (φ j)) hr_pos
          (ht₀.comp hφ_mono.tendsto_atTop) hr₀ htr hw_lim
      refine htnd.congr fun j ↦ ?_
      have hx_eq : xBar + t (φ j) • u₀ + (1 / 2 * t (φ j) * r j) •
          ((2 / (t (φ j) * r j)) • (x (φ j) - xBar - t (φ j) • u₀)) = x (φ j) := by
        rw [smul_smul (1 / 2 * t (φ j) * r j), show (1 / 2 * t (φ j) * r j) *
          (2 / (t (φ j) * r j)) = 1 by field_simp [(ht_pos (φ j)).ne', (hr_pos j).ne'], one_smul]
        abel
      rw [hx_eq, hfu₀, smul_zero, sub_zero, smul_eq_mul]
    have hle_j : ∀ j, (2 / (t (φ j) * r j)) * (f (x (φ j)) - f xBar) ≤
        (2 / ((φ j : ℝ) + 1)) * (t (φ j) / r j) := fun j ↦
      (mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.2 (hx_lt (φ j))).le
        (by have := ht_pos (φ j); have := hr_pos j; positivity)).trans_eq (by
          change (2 / (t (φ j) * r j)) * ((1 / ((φ j : ℝ) + 1)) * (t (φ j)) ^ 2) = _
          field_simp [(ht_pos (φ j)).ne', (hr_pos j).ne'])
    have hf_le : fderiv ℝ f xBar w ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_f (by simpa using h2_lim.mul htr) (Eventually.of_forall hle_j)
    have hw_cone : w ∈ asympSecondOrderTangentCone (g ⁻¹' K) xBar d := by
      have hsm := asympSecondOrderTangentCone_smul_pos hd_pos hw_mem; rwa [← hd_eq] at hsm
    have hw_orth : ⟪w, d⟫_ℝ = 0 := by rw [hd_eq, real_inner_smul_right, hw_orth, mul_zero]
    linarith [hasymp (fderiv ℝ g xBar w) ⟨w, ⟨hw_cone, hw_orth, hw_ne⟩, rfl⟩, hf_adj w]

/-- Directional second-order sufficient condition implies directional local optimality. -/
theorem isDirLocalMinOn_of_second_order_sufficient_dir
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hx : g xBar ∈ K) (hd0 : d ≠ 0) (hf0 : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hlam : ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
      (∀ v ∈ fderiv ℝ g xBar ''
        (asympSecondOrderTangentCone (g ⁻¹' K) xBar d ∩ {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}),
        ⟪lam, v⟫_ℝ < 0) ∧
      (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) - supportFn
        ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
          (VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d ∩
            {u | ⟪u, d⟫_ℝ = 0})) lam) :
    IsDirLocalMinOn f (g ⁻¹' K) xBar d :=
  (second_order_sufficient_dir hf hx hd0 hf0 hlam).isDirLocalMinOn

/-- Global second-order sufficient optimality condition: if there is no feasible first-order
descent direction and the directional second-order sufficient conditions hold along every nonzero
critical direction, then the non-directional second-order growth condition holds at $\bar x$. -/
theorem second_order_sufficient_global {f : E → ℝ} {g : E → F} {K : Set F} {xBar : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hx : g xBar ∈ K)
    (hf1 : ∀ d ∈ posTangentConeAt (g ⁻¹' K) xBar, 0 ≤ ⟪gradient f xBar, d⟫_ℝ)
    (hcrit : ∀ d ∈ criticalCone f g K xBar, d ≠ 0 →
      ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
        (∀ v ∈ fderiv ℝ g xBar ''
          (asympSecondOrderTangentCone (g ⁻¹' K) xBar d ∩ {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}),
          ⟪lam, v⟫_ℝ < 0) ∧
        (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) - supportFn
          ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
            (VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d ∩
              {u | ⟪u, d⟫_ℝ = 0})) lam) :
    HasSecondOrderGrowth f (g ⁻¹' K) xBar := by
  by_contra hnot; rw [hasSecondOrderGrowth_iff] at hnot
  have hneg : ∀ k : ℕ, ∃ x ∈ g ⁻¹' K,
      ‖x - xBar‖ ≤ 1 / ((k : ℝ) + 1) ∧ f x < f xBar + (1 / ((k : ℝ) + 1)) * ‖x - xBar‖ ^ 2 :=
    fun k ↦ by
      have hk : 0 < (1 / ((k : ℝ) + 1) : ℝ) := by positivity
      by_contra hc; apply hnot
      refine ⟨hx, _, hk, _, hk, fun x hxC hle ↦ not_lt.1 fun hlt ↦ hc ⟨x, hxC, hle, hlt⟩⟩
  choose x hx_mem hx_bd hx_lt using hneg
  let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖
  have hxne : ∀ k, x k ≠ xBar := fun k h0 ↦ by
    have := hx_lt k; simp only [h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, lt_self_iff_false] at this
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hxne k))
  have ht₀ : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun k ↦ (ht_pos k).le) hx_bd tendsto_one_div_add_atTop_nhds_zero_nat
  let dk : ℕ → E := fun k ↦ (t k)⁻¹ • (x k - xBar)
  have hdk_sph : ∀ k, dk k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm]; dsimp only [dk, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hxne k)))]
  obtain ⟨d, hd_sph, φ, hφ_mono, hd_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hdk_sph
  have hd0 : d ≠ 0 := fun h0 ↦ by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hd_sph; norm_num at hd_sph
  have hdT : d ∈ posTangentConeAt (g ⁻¹' K) xBar := by
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun j ↦ t (φ j), fun j ↦ dk (φ j), fun j ↦ ht_pos (φ j),
      ht₀.comp hφ_mono.tendsto_atTop, hd_lim, fun j ↦ ?_⟩
    dsimp only [dk]; rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ j)).ne', one_smul, add_sub_cancel]
    exact hx_mem (φ j)
  have hKg : fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) :=
    mem_posTangentConeAt_fderiv_of_mem_preimage (hg.differentiableAt (by norm_num)) hdT
  have hf_le : ⟪gradient f xBar, d⟫_ℝ ≤ 0 := by
    have hf_lim : Tendsto (fun j ↦ (t (φ j))⁻¹ * (f (x (φ j)) - f xBar)) atTop
        (𝓝 ⟪gradient f xBar, d⟫_ℝ) := by
      have htnd := tendsto_inv_smul_sub_fderiv (hf.differentiableAt (by norm_num))
        (fun j ↦ ht_pos (φ j)) (ht₀.comp hφ_mono.tendsto_atTop) hd_lim
      rw [inner_gradient_eq_fderiv]; refine htnd.congr fun j ↦ ?_
      have hpt : xBar + t (φ j) • dk (φ j) = x (φ j) := by
        dsimp only [dk]
        rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ j)).ne', one_smul, add_sub_cancel]
      dsimp only [Function.comp_apply]; rw [hpt, smul_eq_mul]
    have hup : Tendsto (fun j ↦ (1 / ((φ j : ℝ) + 1)) * t (φ j)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).mul
        (ht₀.comp hφ_mono.tendsto_atTop)
    have hle_j : ∀ j, (t (φ j))⁻¹ * (f (x (φ j)) - f xBar) ≤ (1 / ((φ j : ℝ) + 1)) * t (φ j) :=
      fun j ↦ (mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.2 (hx_lt (φ j))).le
        (inv_pos.2 (ht_pos (φ j))).le).trans_eq (by
          change (t (φ j))⁻¹ * ((1 / ((φ j : ℝ) + 1)) * (t (φ j)) ^ 2) = _
          field_simp [(ht_pos (φ j)).ne'])
    exact le_of_tendsto_of_tendsto hf_lim hup (Eventually.of_forall hle_j)
  have hf0 : ⟪gradient f xBar, d⟫_ℝ = 0 := le_antisymm hf_le (hf1 d hdT)
  have hd_crit : d ∈ criticalCone f g K xBar := by rw [mem_criticalCone_iff]; exact ⟨hKg, hf_le⟩
  obtain ⟨_, κ, hκ, ρ, hρ, δ, hδ, hgrowth⟩ := hasDirSecondOrderGrowth_iff.1
    (second_order_sufficient_dir hf hx hd0 hf0 (hcrit d hd_crit hd0))
  obtain ⟨j, hj_nb, hj_kap⟩ := ((eventually_sub_mem_dirNbhd hρ hδ (fun j ↦ ht_pos (φ j))
    (ht₀.comp hφ_mono.tendsto_atTop) hd_lim).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (Iio_mem_nhds hκ))).exists
  have h1 := hgrowth (x (φ j)) (hx_mem (φ j)) hj_nb; have h2 := hx_lt (φ j)
  have hmul : (1 / ((φ j : ℝ) + 1)) * ‖x (φ j) - xBar‖ ^ 2 < κ * ‖x (φ j) - xBar‖ ^ 2 :=
    mul_lt_mul_of_pos_right hj_kap (sq_pos_of_pos (ht_pos (φ j)))
  linarith

/-- Global second-order sufficient condition implies local optimality on $g^{-1}(K)$. -/
theorem isLocalMinOn_of_second_order_sufficient_global
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hx : g xBar ∈ K)
    (hf1 : ∀ d ∈ posTangentConeAt (g ⁻¹' K) xBar, 0 ≤ ⟪gradient f xBar, d⟫_ℝ)
    (hcrit : ∀ d ∈ criticalCone f g K xBar, d ≠ 0 →
      ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
        (∀ v ∈ fderiv ℝ g xBar ''
          (asympSecondOrderTangentCone (g ⁻¹' K) xBar d ∩ {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}),
          ⟪lam, v⟫_ℝ < 0) ∧
        (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) - supportFn
          ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
            (VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d ∩
              {u | ⟪u, d⟫_ℝ = 0})) lam) :
    IsLocalMinOn f (g ⁻¹' K) xBar :=
  (second_order_sufficient_global hf hg hx hf1 hcrit).isLocalMinOn

private lemma sufficient_cond_of_explicit {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContDiffAt ℝ 2 g xBar)
    (hlam : ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
      (∀ v ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) ∩
        fderiv ℝ g xBar '' {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}, ⟪lam, v⟫_ℝ < 0) ∧
      (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) -
        supportFn (VariationalAnalysis.secondOrderTangentSet K (g xBar)
          (fderiv ℝ g xBar d)) lam) :
    ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
      (∀ v ∈ fderiv ℝ g xBar ''
        (asympSecondOrderTangentCone (g ⁻¹' K) xBar d ∩ {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}),
        ⟪lam, v⟫_ℝ < 0) ∧
      (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) - supportFn
        ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
          (VariationalAnalysis.secondOrderTangentSet (g ⁻¹' K) xBar d ∩
            {u | ⟪u, d⟫_ℝ = 0})) lam := by
  obtain ⟨lam, hstat, hasymp, hhess⟩ := hlam; refine ⟨lam, hstat, ?_, ?_⟩
  · rintro v ⟨u, ⟨hu_cone, hu_orth, hu_ne⟩, rfl⟩
    exact hasymp _ ⟨image_asympSecondOrderTangentCone_preimage_subset hg hu_cone,
      ⟨u, ⟨hu_orth, hu_ne⟩, rfl⟩⟩
  · refine hhess.trans_le (EReal.sub_le_sub le_rfl (supportFn_mono ?_ lam))
    rintro _ ⟨w, ⟨hw_tan, -⟩, rfl⟩; exact image_secondOrderTangentSet_preimage_subset hg hw_tan

/-- Explicit directional second-order sufficient condition expressed directly in terms of the
outer and asymptotic second-order tangent sets $T_K^2$ and $T_K''$. -/
theorem second_order_sufficient_dir_explicit {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hx : g xBar ∈ K)
    (hd0 : d ≠ 0) (hf0 : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hlam : ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
      (∀ v ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) ∩
        fderiv ℝ g xBar '' {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}, ⟪lam, v⟫_ℝ < 0) ∧
      (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) -
        supportFn (VariationalAnalysis.secondOrderTangentSet K (g xBar)
          (fderiv ℝ g xBar d)) lam) :
    HasDirSecondOrderGrowth f (g ⁻¹' K) xBar d :=
  second_order_sufficient_dir hf hx hd0 hf0 (sufficient_cond_of_explicit hg hlam)

/-- Explicit global second-order sufficient condition expressed directly in terms of $T_K^2$ and
$T_K''$. -/
theorem second_order_sufficient_global_explicit {f : E → ℝ} {g : E → F} {K : Set F} {xBar : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hx : g xBar ∈ K)
    (hf1 : ∀ d ∈ posTangentConeAt (g ⁻¹' K) xBar, 0 ≤ ⟪gradient f xBar, d⟫_ℝ)
    (hcrit : ∀ d ∈ criticalCone f g K xBar, d ≠ 0 →
      ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
        (∀ v ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) ∩
          fderiv ℝ g xBar '' {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}, ⟪lam, v⟫_ℝ < 0) ∧
        (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) -
          supportFn (VariationalAnalysis.secondOrderTangentSet K (g xBar)
            (fderiv ℝ g xBar d)) lam) :
    HasSecondOrderGrowth f (g ⁻¹' K) xBar :=
  second_order_sufficient_global hf hg hx hf1 fun d hd hd0 ↦
    sufficient_cond_of_explicit hg (hcrit d hd hd0)

/-- Explicit global second-order sufficient condition implies local optimality on $g^{-1}(K)$. -/
theorem isLocalMinOn_of_second_order_sufficient_global_explicit
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hx : g xBar ∈ K)
    (hf1 : ∀ d ∈ posTangentConeAt (g ⁻¹' K) xBar, 0 ≤ ⟪gradient f xBar, d⟫_ℝ)
    (hcrit : ∀ d ∈ criticalCone f g K xBar, d ≠ 0 →
      ∃ lam : F, gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 ∧
        (∀ v ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) ∩
          fderiv ℝ g xBar '' {u | ⟪u, d⟫_ℝ = 0 ∧ u ≠ 0}, ⟪lam, v⟫_ℝ < 0) ∧
        (0 : EReal) < (lagrangianHess f g xBar lam d : EReal) -
          supportFn (VariationalAnalysis.secondOrderTangentSet K (g xBar)
            (fderiv ℝ g xBar d)) lam) :
    IsLocalMinOn f (g ⁻¹' K) xBar :=
  (second_order_sufficient_global_explicit hf hg hx hf1 hcrit).isLocalMinOn

end SufficientConditions

end Papers.arxiv_2404_17696
