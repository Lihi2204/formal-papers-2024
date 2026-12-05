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

public import Papers.arxiv_2404_17696.Defs

import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2404_17696.SecondOrderGeometry
import Papers.arxiv_2404_17696.Subregularity

/-!
# First- and Second-Order Chain Rules under Directional MSCQ

Formalizes Section 2.2 (`\label{qc}`, `\eqref{2cb}`–`\eqref{2cb1b}`) and the
first-order tangent cone characterization (`main.tex:686`) of Ouyang, Ye, and Zhang
(`arXiv:2404.17696`) for the constraint system $C = g^{-1}(K)$. All proofs use standard Lean
axioms only.

## Main declarations

- `Papers.arxiv_2404_17696.mem_posTangentConeAt_fderiv_of_mem_preimage`: unconditional forward
  tangent cone inclusion $d \in T_{g^{-1}(K)}(\bar x) \implies Dg(\bar x) d \in T_K(g(\bar x))$.
- `Papers.arxiv_2404_17696.mem_posTangentConeAt_preimage_iff_of_hasDirMSCQ`: tangent cone
  equivalence $d \in T_{g^{-1}(K)}(\bar x) \iff Dg(\bar x) d \in T_K(g(\bar x))$ under
  directional MSCQ (`main.tex:686`).
- `Papers.arxiv_2404_17696.secondOrderTangentSet_preimage_subset`,
  `Papers.arxiv_2404_17696.asympSecondOrderTangentCone_preimage_subset`: unconditional inclusions
  `\eqref{2cb}` and `\eqref{2cb1}` of Proposition 2.7.
- `Papers.arxiv_2404_17696.infDist_secondOrderTangentSet_preimage_le`,
  `Papers.arxiv_2404_17696.infDist_asympSecondOrderTangentCone_preimage_le`: distance bounds
  `\eqref{2cbb}` and `\eqref{2cb1b}` of Proposition 2.7.
- `Papers.arxiv_2404_17696.secondOrderTangentSet_preimage_eq_of_hasDirMSCQ`,
  `Papers.arxiv_2404_17696.asympSecondOrderTangentCone_preimage_eq_of_hasDirMSCQ`: equalities
  in Proposition 2.7.
- `Papers.arxiv_2404_17696.innerLimitingNormalCone_asympSecondOrderTangentCone_preimage_subset`,
  `Papers.arxiv_2404_17696.innerLimitingNormalCone_secondOrderTangentSet_preimage_subset`:
  upper bounds on limiting normals to $T_C''(\bar x; d)$ and $T_C^2(\bar x; d)$ in Proposition 2.8.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.17696`, §2.2, lines 435–518,
and §4, line 686).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2404_17696

section Helpers

private lemma tendsto_inv_smul_sub_fderiv_pre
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

private lemma tendsto_second_order_quotient_pre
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

private lemma exists_secondOrder_approx_of_hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {K : Set F} {xBar d w : E} {u : F} {κ κ' c : ℝ}
    {t r : ℕ → ℝ} {uk : ℕ → F}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQWith g K xBar d κ) (hκ' : κ < κ')
    (ht_pos : ∀ k, 0 < t k) (hr_pos : ∀ k, 0 < r k)
    (ht₀ : Tendsto t atTop (𝓝 0)) (hr₀ : Tendsto r atTop (𝓝 0))
    (htr : Tendsto (fun k ↦ t k / r k) atTop (𝓝 c)) (huk : Tendsto uk atTop (𝓝 u))
    (hK_mem : ∀ k, g xBar + t k • fderiv ℝ g xBar d + ((1 / 2 : ℝ) * t k * r k) • uk k ∈ K) :
    ∃ (φ : ℕ → ℕ) (wk : ℕ → E) (w' : E),
      StrictMono φ ∧ Tendsto wk atTop (𝓝 w') ∧
      (∀ m, xBar + t (φ m) • d + ((1 / 2 : ℝ) * t (φ m) * r (φ m)) • wk m ∈ g ⁻¹' K) ∧
      ‖w - w'‖ ≤ κ' * ‖fderiv ℝ g xBar w + c • fderiv ℝ (fderiv ℝ g) xBar d d - u‖ := by
  have hx : g xBar ∈ K := (hasDirMSCQWith_iff.1 hmscq).1
  have hκ'_pos : 0 < κ' := lt_of_le_of_lt (hasDirMSCQWith_iff.1 hmscq).2.1 hκ'
  obtain ⟨ρ, hρ, δ, hδ, hdist⟩ := hmscq.exists_dist_bound hκ'
  let xTilde : ℕ → E := fun k ↦ xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • w
  let yk : ℕ → F := fun k ↦ g xBar + t k • fderiv ℝ g xBar d +
    ((1 / 2 : ℝ) * t k * r k) • uk k
  have hdir_lim : Tendsto (fun k ↦ (t k)⁻¹ • (xTilde k - xBar)) atTop (𝓝 d) := by
    have heq : (fun k ↦ (t k)⁻¹ • (xTilde k - xBar)) = fun k ↦ d + ((1 / 2 : ℝ) * r k) • w := by
      ext k; dsimp only [xTilde]
      rw [add_assoc, add_sub_cancel_left, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ (ht_pos k).ne', one_smul]
      congr 2; field_simp [(ht_pos k).ne']
    rw [heq]
    simpa using (tendsto_const_nhds (x := d)).add ((hr₀.const_mul (1 / 2 : ℝ)).smul_const w)
  have hsub : ∀ᶠ k in atTop,
      Metric.infDist (xTilde k) (g ⁻¹' K) ≤ κ' * Metric.infDist (g (xTilde k)) K :=
    (eventually_sub_mem_dirNbhd hρ hδ ht_pos ht₀ hdir_lim).mono fun k hk ↦ hdist _ hk
  let q : ℕ → F := fun k ↦ (2 / (t k * r k)) • (g (xTilde k) - yk k)
  have hq_lim : Tendsto q atTop
      (𝓝 (fderiv ℝ g xBar w + c • fderiv ℝ (fderiv ℝ g) xBar d d - u)) := by
    have h1 := tendsto_second_order_quotient_pre (u := d) (w := fun _ ↦ w) hg ht_pos hr_pos
      ht₀ hr₀ htr tendsto_const_nhds
    refine (h1.sub huk).congr fun k ↦ ?_
    dsimp only [q, xTilde, yk]
    conv_rhs =>
      rw [show g (xBar + t k • d + (1 / 2 * t k * r k) • w) -
          (g xBar + t k • fderiv ℝ g xBar d + ((1 / 2 : ℝ) * t k * r k) • uk k) =
          (g (xBar + t k • d + (1 / 2 * t k * r k) • w) - g xBar - t k • fderiv ℝ g xBar d) -
            ((1 / 2 : ℝ) * t k * r k) • uk k by abel,
        smul_sub, smul_smul, show (2 / (t k * r k)) * ((1 / 2 : ℝ) * t k * r k) = 1 by
          field_simp [(ht_pos k).ne', (hr_pos k).ne'], one_smul]
  have htail : ∃ K₀ : ℕ, ∀ k ≥ K₀,
      Metric.infDist (xTilde k) (g ⁻¹' K) ≤ κ' * (((1 / 2 : ℝ) * t k * r k) * ‖q k‖) := by
    rcases eventually_atTop.1 hsub with ⟨K₀, hK₀⟩
    refine ⟨K₀, fun k hk ↦ (hK₀ k hk).trans (mul_le_mul_of_nonneg_left ?_ hκ'_pos.le)⟩
    calc Metric.infDist (g (xTilde k)) K
        ≤ dist (g (xTilde k)) (yk k) := Metric.infDist_le_dist_of_mem (hK_mem k)
      _ = ((1 / 2 : ℝ) * t k * r k) * ‖q k‖ := by
          rw [dist_eq_norm]
          have hsc : g (xTilde k) - yk k = ((1 / 2 : ℝ) * t k * r k) • q k := by
            dsimp [q]; rw [smul_smul, show ((1 / 2 : ℝ) * t k * r k) * (2 / (t k * r k)) = 1 by
              field_simp [(ht_pos k).ne', (hr_pos k).ne'], one_smul]
          rw [hsc, norm_smul, Real.norm_of_nonneg (by
            have := ht_pos k; have := hr_pos k; positivity)]
  rcases htail with ⟨K₀, hK₀⟩
  let τ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * t (k + K₀) * r (k + K₀)
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦
    mul_pos (mul_pos (by norm_num) (ht_pos (k + K₀))) (hr_pos (k + K₀))
  choose x' hx'K hx'dist using fun k : ℕ ↦
    (Metric.infDist_lt_iff ⟨xBar, hx⟩).1 (show Metric.infDist (xTilde (k + K₀)) (g ⁻¹' K) <
      Metric.infDist (xTilde (k + K₀)) (g ⁻¹' K) + τ k / ((k : ℝ) + 1) by
      linarith [div_pos (hτ_pos k) (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
  let w0 : ℕ → E := fun k ↦ (τ k)⁻¹ • (x' k - (xBar + t (k + K₀) • d))
  have hw0_diff : ∀ k, ‖w - w0 k‖ ≤ κ' * ‖q (k + K₀)‖ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hrew : w - w0 k = (τ k)⁻¹ • (xTilde (k + K₀) - x' k) := by
      have hw_eq : (τ k)⁻¹ • (xTilde (k + K₀) - (xBar + t (k + K₀) • d)) = w := by
        dsimp [xTilde, τ]
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hτ_pos k).ne', one_smul]
      calc w - w0 k
          = (τ k)⁻¹ • (xTilde (k + K₀) - (xBar + t (k + K₀) • d)) -
              (τ k)⁻¹ • (x' k - (xBar + t (k + K₀) • d)) := by rw [hw_eq]
        _ = (τ k)⁻¹ • (xTilde (k + K₀) - x' k) := by rw [← smul_sub]; congr 1; abel
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hτ_pos k).le), ← dist_eq_norm]
    have hlt : dist (xTilde (k + K₀)) (x' k) ≤
        κ' * (τ k * ‖q (k + K₀)‖) + τ k / ((k : ℝ) + 1) := by
      have hk := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      change Metric.infDist (xTilde (k + K₀)) (g ⁻¹' K) ≤ κ' * (τ k * ‖q (k + K₀)‖) at hk
      linarith [hx'dist k]
    calc (τ k)⁻¹ * dist (xTilde (k + K₀)) (x' k)
        ≤ (τ k)⁻¹ * (κ' * (τ k * ‖q (k + K₀)‖) + τ k / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlt (inv_nonneg.2 (hτ_pos k).le)
      _ = κ' * ‖q (k + K₀)‖ + 1 / ((k : ℝ) + 1) := by field_simp [(hτ_pos k).ne']
  have hbd : ∃ M : ℝ, ∀ k, ‖w0 k‖ ≤ M := by
    obtain ⟨B, hB⟩ := (hq_lim.norm.comp (tendsto_add_atTop_nat K₀)).isBoundedUnder_le
    rcases eventually_atTop.1 hB with ⟨K₁, hK₁⟩
    let M₁ : ℝ := ‖w‖ + κ' * max B 0 + 1
    let S_fin : Finset ℝ := (Finset.range (K₁ + 1)).image fun k ↦ ‖w0 k‖
    have hS_ne : S_fin.Nonempty :=
      ⟨‖w0 0‖, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos K₁), rfl⟩⟩
    refine ⟨max M₁ (S_fin.sup' hS_ne id), fun k ↦ ?_⟩
    by_cases hk : k < K₁ + 1
    · exact le_max_of_le_right (Finset.le_sup' (f := id) (s := S_fin)
        (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩))
    · have hk1 : K₁ ≤ k := by omega
      have hqk : ‖q (k + K₀)‖ ≤ max B 0 := (hK₁ k hk1).trans (le_max_left _ _)
      have h1k : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have hnorm : ‖w0 k‖ ≤ ‖w‖ + ‖w - w0 k‖ := by
        calc ‖w0 k‖ = ‖w - (w - w0 k)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖w‖ + ‖w - w0 k‖ := norm_sub_le _ _
      have hmul : κ' * ‖q (k + K₀)‖ ≤ κ' * max B 0 :=
        mul_le_mul_of_nonneg_left hqk hκ'_pos.le
      have htail_le : ‖w0 k‖ ≤ M₁ := by
        have := hw0_diff k
        dsimp [M₁]; linarith
      exact htail_le.trans (le_max_left _ _)
  rcases hbd with ⟨M, hM⟩
  obtain ⟨w', -, ψ, hψ, hw'_lim⟩ := (isCompact_closedBall (0 : E) M).tendsto_subseq
    fun k ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hM k)
  refine ⟨fun m ↦ ψ m + K₀, fun m ↦ w0 (ψ m), w',
    fun _ _ h ↦ Nat.add_lt_add_right (hψ h) K₀, hw'_lim, fun m ↦ ?_, ?_⟩
  · have hrew : xBar + t (ψ m + K₀) • d + ((1 / 2 : ℝ) * t (ψ m + K₀) * r (ψ m + K₀)) • w0 (ψ m) =
        x' (ψ m) := by
      dsimp [w0, τ]
      rw [smul_inv_smul₀ (hτ_pos (ψ m)).ne', add_sub_cancel]
    rw [hrew]; exact hx'K (ψ m)
  · have hlhs : Tendsto (fun m ↦ ‖w - w0 (ψ m)‖) atTop (𝓝 ‖w - w'‖) :=
      (tendsto_const_nhds.sub hw'_lim).norm
    have hq_sub : Tendsto (fun m ↦ q (ψ m + K₀)) atTop
        (𝓝 (fderiv ℝ g xBar w + c • fderiv ℝ (fderiv ℝ g) xBar d d - u)) :=
      hq_lim.comp ((tendsto_add_atTop_nat K₀).comp hψ.tendsto_atTop)
    have hrhs : Tendsto (fun m ↦ κ' * ‖q (ψ m + K₀)‖ + 1 / ((ψ m : ℝ) + 1)) atTop
        (𝓝 (κ' * ‖fderiv ℝ g xBar w + c • fderiv ℝ (fderiv ℝ g) xBar d d - u‖)) := by
      simpa using (hq_sub.norm.const_mul κ').add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦ hw0_diff (ψ m))

private lemma infDist_le_of_approx_gt
    {E : Type*} [PseudoMetricSpace E] {S : Set E} {w : E} {D κ : ℝ}
    (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (happrox : ∀ κ' > κ, ∀ ε > (0 : ℝ), Metric.infDist w S ≤ κ' * (D + ε)) :
    Metric.infDist w S ≤ κ * D := by
  have h1 : ∀ κ' > κ, Metric.infDist w S ≤ κ' * D := fun κ' hκ' ↦ by
    have hκ'_pos : 0 < κ' := lt_of_le_of_lt hκ hκ'
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have h := happrox κ' hκ' (η / κ') (div_pos hη hκ'_pos)
    linarith [show κ' * (D + η / κ') = κ' * D + η by field_simp [hκ'_pos.ne']]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have h := h1 (κ + η / (D + 1)) (by linarith [div_pos hη (by positivity : (0 : ℝ) < D + 1)])
  have hmul : (κ + η / (D + 1)) * D ≤ κ * D + η := by
    rw [add_mul]
    have : (η / (D + 1)) * D ≤ η := by
      calc (η / (D + 1)) * D = η * (D / (D + 1)) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left
            (div_le_one_of_le₀ (by linarith) (by positivity)) hη.le
        _ = η := mul_one η
    linarith
  exact h.trans hmul

end Helpers

/-! ### First-Order Tangent Cone Chain Rule -/

section FirstOrderTangent

/-- Unconditional forward tangent inclusion (`main.tex:686`): if $g$ is differentiable at $\bar x$
and $d \in T_{g^{-1}(K)}(\bar x)$, then $Dg(\bar x) d \in T_K(g(\bar x))$. -/
theorem mem_posTangentConeAt_fderiv_of_mem_preimage
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {K : Set F} {xBar d : E}
    (hg : DifferentiableAt ℝ g xBar) (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar) :
    fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) := by
  rw [mem_posTangentConeAt_iff_exists_seq_pos] at hd ⊢
  rcases hd with ⟨t, dk, ht_pos, ht₀, hdk, hmem⟩
  refine ⟨t, fun k ↦ (t k)⁻¹ • (g (xBar + t k • dk k) - g xBar), ht_pos, ht₀,
    tendsto_inv_smul_sub_fderiv_pre hg ht_pos ht₀ hdk, fun k ↦ ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]
  exact hmem k

/-- First-order tangent cone chain rule under directional MSCQ (`main.tex:686`): if $g$ is
differentiable at $\bar x$ and directional MSCQ holds for $g(x) \in K$ at $\bar x$ in direction
$d$, then $d \in T_{g^{-1}(K)}(\bar x) \iff Dg(\bar x) d \in T_K(g(\bar x))$. -/
theorem mem_posTangentConeAt_preimage_iff_of_hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F} {K : Set F} {xBar d : E}
    (hg : DifferentiableAt ℝ g xBar) (hmscq : HasDirMSCQ g K xBar d) :
    d ∈ posTangentConeAt (g ⁻¹' K) xBar ↔ fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) := by
  refine ⟨mem_posTangentConeAt_fderiv_of_mem_preimage hg, fun hd ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := hasDirMSCQ_iff.1 hmscq
  have hx : g xBar ∈ K := (hasDirMSCQWith_iff.1 hκ).1
  have hκ1_nonneg : 0 ≤ κ + 1 := by linarith [(hasDirMSCQWith_iff.1 hκ).2.1]
  obtain ⟨ρ, hρ, δ, hδ, hdist⟩ := hκ.exists_dist_bound (lt_add_one κ)
  rcases mem_posTangentConeAt_iff_exists_seq_pos.1 hd with ⟨t, uk, ht_pos, ht₀, huk, hyK⟩
  let xTilde : ℕ → E := fun k ↦ xBar + t k • d
  have hdir : Tendsto (fun k ↦ (t k)⁻¹ • (xTilde k - xBar)) atTop (𝓝 d) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    dsimp [xTilde]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
  have hev_dist : ∀ᶠ k in atTop,
      Metric.infDist (xTilde k) (g ⁻¹' K) ≤ (κ + 1) * Metric.infDist (g (xTilde k)) K :=
    (eventually_sub_mem_dirNbhd hρ hδ ht_pos ht₀ hdir).mono fun k hk ↦ hdist _ hk
  choose x' hx'K hx'dist using fun k : ℕ ↦
    (Metric.infDist_lt_iff ⟨xBar, hx⟩).1 (show Metric.infDist (xTilde k) (g ⁻¹' K) <
      Metric.infDist (xTilde k) (g ⁻¹' K) + t k / ((k : ℝ) + 1) by
      linarith [div_pos (ht_pos k) (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
  let dk : ℕ → E := fun k ↦ (t k)⁻¹ • (x' k - xBar)
  have hdk_diff : Tendsto (fun k ↦ ‖dk k - d‖) atTop (𝓝 0) := by
    have hq : Tendsto (fun k ↦ (t k)⁻¹ • (g (xTilde k) - g xBar) - uk k) atTop (𝓝 (0 : F)) := by
      have h1 := tendsto_inv_smul_sub_fderiv_pre hg ht_pos ht₀ (tendsto_const_nhds (x := d))
      simpa using h1.sub huk
    have hbd : Tendsto (fun k ↦ (κ + 1) * ‖(t k)⁻¹ • (g (xTilde k) - g xBar) - uk k‖ +
        1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa using ((hq.norm).const_mul (κ + 1)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hev_dist.mono fun k hk ↦ ?_)
    have htk := ht_pos k
    have hrew : dk k - d = (t k)⁻¹ • (x' k - xTilde k) := by
      have hd_eq : (t k)⁻¹ • (t k • d) = d := by
        rw [smul_smul, inv_mul_cancel₀ htk.ne', one_smul]
      calc dk k - d = (t k)⁻¹ • (x' k - xBar) - (t k)⁻¹ • (t k • d) := by rw [hd_eq]
        _ = (t k)⁻¹ • (x' k - xTilde k) := by
          rw [← smul_sub]; dsimp [xTilde]; congr 1; abel
    have hq_eq : (t k)⁻¹ * ‖g (xTilde k) - (g xBar + t k • uk k)‖ =
        ‖(t k)⁻¹ • (g (xTilde k) - g xBar) - uk k‖ := by
      have heq : (t k)⁻¹ • (g (xTilde k) - (g xBar + t k • uk k)) =
          (t k)⁻¹ • (g (xTilde k) - g xBar) - uk k := by
        rw [show g (xTilde k) - (g xBar + t k • uk k) = (g (xTilde k) - g xBar) - t k • uk k by
          abel, smul_sub, smul_smul, inv_mul_cancel₀ htk.ne', one_smul]
      rw [← heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htk.le)]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htk.le), ← dist_eq_norm, dist_comm]
    calc (t k)⁻¹ * dist (xTilde k) (x' k)
        ≤ (t k)⁻¹ * (Metric.infDist (xTilde k) (g ⁻¹' K) + t k / ((k : ℝ) + 1)) := by
          gcongr; exact (hx'dist k).le
      _ ≤ (t k)⁻¹ * ((κ + 1) * Metric.infDist (g (xTilde k)) K + t k / ((k : ℝ) + 1)) := by
          gcongr
      _ ≤ (t k)⁻¹ * ((κ + 1) * dist (g (xTilde k)) (g xBar + t k • uk k) +
            t k / ((k : ℝ) + 1)) := by
          gcongr; exact Metric.infDist_le_dist_of_mem (hyK k)
      _ = (κ + 1) * ‖(t k)⁻¹ • (g (xTilde k) - g xBar) - uk k‖ + 1 / ((k : ℝ) + 1) := by
          rw [dist_eq_norm, mul_add, ← mul_assoc, mul_comm (t k)⁻¹ (κ + 1), mul_assoc, hq_eq,
            ← mul_div_assoc, inv_mul_cancel₀ htk.ne']
  refine mem_posTangentConeAt_iff_exists_seq_pos.2
    ⟨t, dk, ht_pos, ht₀, tendsto_iff_norm_sub_tendsto_zero.2 hdk_diff, fun k ↦ ?_⟩
  dsimp [dk]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]
  exact hx'K k

end FirstOrderTangent

/-! ### Second-Order Tangent Set Calculus under Directional MSCQ (Propositions 2.7 & 2.8) -/

section SecondOrderMSCQ

/-- **Proposition 2.7, Inclusion `\eqref{2cb}`**: unconditionally for any $C^2$ map
$g$ at $\bar x$, if $w \in T_{g^{-1}(K)}^2(\bar x; d)$, then
$Dg(\bar x) w + D^2 g(\bar x)(d, d) \in T_K^2(g(\bar x); Dg(\bar x) d)$. -/
theorem secondOrderTangentSet_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F} {K : Set F} {xBar d w : E}
    (hg : ContDiffAt ℝ 2 g xBar)
    (hw : w ∈ secondOrderTangentSet (g ⁻¹' K) xBar d) :
    fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d ∈
      secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d) := by
  rw [mem_secondOrderTangentSet_iff] at hw ⊢
  rcases hw with ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩
  refine ⟨t, fun k ↦ (2 / (t k) ^ 2) •
    (g (xBar + t k • d + (1 / 2 * (t k) ^ 2) • wk k) - g xBar - t k • fderiv ℝ g xBar d),
    ht_pos, ht₀, ?_, fun k ↦ ?_⟩
  · have h1 : Tendsto (fun k ↦ t k / t k) atTop (𝓝 (1 : ℝ)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (div_self (ht_pos k).ne').symm
    simpa [sq, mul_assoc] using tendsto_second_order_quotient_pre hg ht_pos ht_pos ht₀ ht₀ h1 hwk
  · rw [smul_smul, show (1 / 2 * (t k) ^ 2) * (2 / (t k) ^ 2) = 1 by field_simp [(ht_pos k).ne'],
      one_smul]
    simpa [Set.mem_preimage, add_assoc] using hmem k

/-- **Proposition 2.7, Inclusion `\eqref{2cb1}`**: unconditionally for any $C^2$ map
$g$ at $\bar x$, if $w \in T_{g^{-1}(K)}''(\bar x; d)$, then
$Dg(\bar x) w \in T_K''(g(\bar x); Dg(\bar x) d)$. -/
theorem asympSecondOrderTangentCone_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F} {K : Set F} {xBar d w : E}
    (hg : ContDiffAt ℝ 2 g xBar)
    (hw : w ∈ asympSecondOrderTangentCone (g ⁻¹' K) xBar d) :
    fderiv ℝ g xBar w ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) := by
  rw [mem_asympSecondOrderTangentCone_iff] at hw ⊢
  rcases hw with ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hmem⟩
  refine ⟨t, r, fun k ↦ (2 / (t k * r k)) • (g (xBar + t k • d +
      ((1 / 2 : ℝ) * t k * r k) • wk k) - g xBar - t k • fderiv ℝ g xBar d),
    ht_pos, hr_pos, ht₀, hr₀, htr, ?_, fun k ↦ ?_⟩
  · simpa [mul_assoc] using tendsto_second_order_quotient_pre hg ht_pos hr_pos ht₀ hr₀ htr hwk
  · rw [smul_smul, show ((1 / 2 : ℝ) * t k * r k) * (2 / (t k * r k)) = 1 by
      field_simp [(ht_pos k).ne', (hr_pos k).ne'], one_smul]
    simpa [Set.mem_preimage, add_assoc] using hmem k

/-- **Proposition 2.7, Estimate `\eqref{2cbb}`**: under directional MSCQ with
modulus $\kappa$,
$d(w, T_{g^{-1}(K)}^2(\bar x; d)) \le \kappa\, d(Dg(\bar x) w + D^2 g(\bar x)(d, d),
T_K^2(g(\bar x); Dg(\bar x) d))$ for all $w \in E$. -/
theorem infDist_secondOrderTangentSet_preimage_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQWith g K xBar d κ) (w : E) :
    Metric.infDist w (secondOrderTangentSet (g ⁻¹' K) xBar d) ≤
      κ * Metric.infDist (fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d)
        (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)) := by
  let TK2 := secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)
  let TC2 := secondOrderTangentSet (g ⁻¹' K) xBar d
  by_cases hne : TK2.Nonempty
  · have hκ : 0 ≤ κ := (hasDirMSCQWith_iff.1 hmscq).2.1
    refine infDist_le_of_approx_gt Metric.infDist_nonneg hκ fun κ' hκ' ε hε ↦ ?_
    obtain ⟨u, huTK, hudist⟩ := (Metric.infDist_lt_iff hne).1
      (lt_add_of_pos_right _ hε :
        Metric.infDist (fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) TK2 <
          Metric.infDist (fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) TK2 + ε)
    obtain ⟨t, uk, ht_pos, ht₀, huk, hK_mem⟩ := mem_secondOrderTangentSet_iff.1 huTK
    have htr : Tendsto (fun k ↦ t k / t k) atTop (𝓝 (1 : ℝ)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (div_self (ht_pos k).ne').symm
    obtain ⟨φ, wk, w', hφ, hwk_lim, hmem, hw_bound⟩ :=
      exists_secondOrder_approx_of_hasDirMSCQ hg hmscq hκ' ht_pos ht_pos ht₀ ht₀ htr huk
        fun k ↦ by simpa [sq, mul_assoc] using hK_mem k
    have hw'_mem : w' ∈ TC2 := mem_secondOrderTangentSet_iff.2
      ⟨t ∘ φ, wk, fun m ↦ ht_pos (φ m), ht₀.comp hφ.tendsto_atTop, hwk_lim,
        fun m ↦ by simpa [sq, mul_assoc] using hmem m⟩
    have hdist_le : Metric.infDist w TC2 ≤ ‖w - w'‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw'_mem
    rw [one_smul] at hw_bound
    rw [dist_eq_norm] at hudist
    exact hdist_le.trans (hw_bound.trans
      (mul_le_mul_of_nonneg_left hudist.le (lt_of_le_of_lt hκ hκ').le))
  · have hTC_empty : TC2 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      exact fun v hv ↦ hne ⟨_, secondOrderTangentSet_preimage_subset hg hv⟩
    have hTK_empty : TK2 = ∅ := not_nonempty_iff_eq_empty.1 hne
    simp [TC2, TK2, hTC_empty, hTK_empty]

/-- Under directional MSCQ, nonemptiness of $T_K^2(g(\bar x); Dg(\bar x) d)$ implies
nonemptiness of $T_{g^{-1}(K)}^2(\bar x; d)$. -/
theorem secondOrderTangentSet_preimage_nonempty_of_hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQ g K xBar d)
    (hne : (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)).Nonempty) :
    (secondOrderTangentSet (g ⁻¹' K) xBar d).Nonempty := by
  obtain ⟨κ, hκ⟩ := hasDirMSCQ_iff.1 hmscq
  obtain ⟨u, hw⟩ := hne
  obtain ⟨t, uk, ht_pos, ht₀, huk, hK_mem⟩ := mem_secondOrderTangentSet_iff.1 hw
  have htr : Tendsto (fun k ↦ t k / t k) atTop (𝓝 (1 : ℝ)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (div_self (ht_pos k).ne').symm
  obtain ⟨φ, wk, w', hφ, hwk_lim, hmem', -⟩ :=
    exists_secondOrder_approx_of_hasDirMSCQ (w := (0 : E)) hg hκ (lt_add_one κ) ht_pos ht_pos
      ht₀ ht₀ htr huk fun k ↦ by simpa [sq, mul_assoc] using hK_mem k
  exact ⟨w', mem_secondOrderTangentSet_iff.2
    ⟨t ∘ φ, wk, fun m ↦ ht_pos (φ m), ht₀.comp hφ.tendsto_atTop, hwk_lim,
      fun m ↦ by simpa [sq, mul_assoc] using hmem' m⟩⟩

/-- **Proposition 2.7, Equality for $T_C^2$**: under directional MSCQ,
$T_{g^{-1}(K)}^2(\bar x; d) = \{w \in E \mid Dg(\bar x) w + D^2 g(\bar x)(d, d) \in
T_K^2(g(\bar x); Dg(\bar x) d)\}$. -/
theorem secondOrderTangentSet_preimage_eq_of_hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQ g K xBar d) :
    secondOrderTangentSet (g ⁻¹' K) xBar d =
      {w : E | fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d ∈
        secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)} := by
  obtain ⟨κ, hκ⟩ := hasDirMSCQ_iff.1 hmscq
  refine subset_antisymm (fun _ hw ↦ secondOrderTangentSet_preimage_subset hg hw) fun w hw ↦ ?_
  have hw' : fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d ∈
      secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d) := hw
  have h0 := infDist_secondOrderTangentSet_preimage_le hg hκ w
  have hTK_nonempty : (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)).Nonempty := ⟨_, hw'⟩
  rw [Metric.infDist_zero_of_mem hw', mul_zero] at h0
  have hinf0 : Metric.infDist w (secondOrderTangentSet (g ⁻¹' K) xBar d) = 0 :=
    le_antisymm h0 Metric.infDist_nonneg
  have hTC_ne : (secondOrderTangentSet (g ⁻¹' K) xBar d).Nonempty :=
    secondOrderTangentSet_preimage_nonempty_of_hasDirMSCQ hg hmscq hTK_nonempty
  exact ((isClosed_secondOrderTangentSet _ _ _).mem_iff_infDist_zero hTC_ne).2 hinf0

/-- **Proposition 2.7, Estimate `\eqref{2cb1b}`**: under directional MSCQ with
modulus $\kappa$,
$d(w, T_{g^{-1}(K)}''(\bar x; d)) \le \kappa\, d(Dg(\bar x) w,
T_K''(g(\bar x); Dg(\bar x) d))$ for all $w \in E$. -/
theorem infDist_asympSecondOrderTangentCone_preimage_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQWith g K xBar d κ) (w : E) :
    Metric.infDist w (asympSecondOrderTangentCone (g ⁻¹' K) xBar d) ≤
      κ * Metric.infDist (fderiv ℝ g xBar w)
        (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) := by
  let TK'' := asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)
  let TC'' := asympSecondOrderTangentCone (g ⁻¹' K) xBar d
  by_cases hne : TK''.Nonempty
  · have hκ : 0 ≤ κ := (hasDirMSCQWith_iff.1 hmscq).2.1
    refine infDist_le_of_approx_gt Metric.infDist_nonneg hκ fun κ' hκ' ε hε ↦ ?_
    obtain ⟨u, huTK, hudist⟩ := (Metric.infDist_lt_iff hne).1
      (lt_add_of_pos_right _ hε :
        Metric.infDist (fderiv ℝ g xBar w) TK'' < Metric.infDist (fderiv ℝ g xBar w) TK'' + ε)
    obtain ⟨t, r, uk, ht_pos, hr_pos, ht₀, hr₀, htr, huk, hK_mem⟩ :=
      mem_asympSecondOrderTangentCone_iff.1 huTK
    obtain ⟨φ, wk, w', hφ, hwk_lim, hmem, hw_bound⟩ :=
      exists_secondOrder_approx_of_hasDirMSCQ hg hmscq hκ' ht_pos hr_pos ht₀ hr₀ htr huk hK_mem
    have hw'_mem : w' ∈ TC'' := mem_asympSecondOrderTangentCone_iff.2
      ⟨t ∘ φ, r ∘ φ, wk, fun m ↦ ht_pos (φ m), fun m ↦ hr_pos (φ m),
        ht₀.comp hφ.tendsto_atTop, hr₀.comp hφ.tendsto_atTop, htr.comp hφ.tendsto_atTop,
        hwk_lim, hmem⟩
    have hdist_le : Metric.infDist w TC'' ≤ ‖w - w'‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw'_mem
    simp only [zero_smul, add_zero] at hw_bound
    rw [dist_eq_norm] at hudist
    exact hdist_le.trans (hw_bound.trans
      (mul_le_mul_of_nonneg_left hudist.le (lt_of_le_of_lt hκ hκ').le))
  · have hTC_empty : TC'' = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      exact fun v hv ↦ hne ⟨_, asympSecondOrderTangentCone_preimage_subset hg hv⟩
    have hTK_empty : TK'' = ∅ := not_nonempty_iff_eq_empty.1 hne
    simp [TC'', TK'', hTC_empty, hTK_empty]

/-- **Proposition 2.7, Equality for $T_C''$**: under directional MSCQ,
$T_{g^{-1}(K)}''(\bar x; d) = \{w \in E \mid Dg(\bar x) w \in
T_K''(g(\bar x); Dg(\bar x) d)\}$. -/
theorem asympSecondOrderTangentCone_preimage_eq_of_hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQ g K xBar d) :
    asympSecondOrderTangentCone (g ⁻¹' K) xBar d =
      {w : E | fderiv ℝ g xBar w ∈
        asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)} := by
  obtain ⟨κ, hκ⟩ := hasDirMSCQ_iff.1 hmscq
  refine subset_antisymm (fun _ hw ↦ asympSecondOrderTangentCone_preimage_subset hg hw)
    fun w hw ↦ ?_
  have hw' : fderiv ℝ g xBar w ∈
      asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) := hw
  have h0 := infDist_asympSecondOrderTangentCone_preimage_le hg hκ w
  rw [Metric.infDist_zero_of_mem hw', mul_zero] at h0
  have hinf0 : Metric.infDist w (asympSecondOrderTangentCone (g ⁻¹' K) xBar d) = 0 :=
    le_antisymm h0 Metric.infDist_nonneg
  have hTC_ne : (asympSecondOrderTangentCone (g ⁻¹' K) xBar d).Nonempty := by
    obtain ⟨t, r, uk, ht_pos, hr_pos, ht₀, hr₀, htr, huk, hK_mem⟩ :=
      mem_asympSecondOrderTangentCone_iff.1 hw'
    obtain ⟨φ, wk, w', hφ, hwk_lim, hmem', -⟩ :=
      exists_secondOrder_approx_of_hasDirMSCQ (w := (0 : E)) hg hκ (lt_add_one κ) ht_pos hr_pos
        ht₀ hr₀ htr huk hK_mem
    exact ⟨w', mem_asympSecondOrderTangentCone_iff.2
      ⟨t ∘ φ, r ∘ φ, wk, fun m ↦ ht_pos (φ m), fun m ↦ hr_pos (φ m),
        ht₀.comp hφ.tendsto_atTop, hr₀.comp hφ.tendsto_atTop, htr.comp hφ.tendsto_atTop,
        hwk_lim, hmem'⟩⟩
  exact ((isClosed_asympSecondOrderTangentCone _ _ _).mem_iff_infDist_zero hTC_ne).2 hinf0

private lemma infDist_zero_sub_image_eq' {F : Type*} [NormedAddCommGroup F]
    {K : Set F} (hK : K.Nonempty) (y : F) :
    Metric.infDist (0 : F) ((fun z ↦ y - z) '' K) = Metric.infDist y K := by
  have hne : ((fun z ↦ y - z) '' K).Nonempty := hK.image _
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hK).2 fun z hz ↦ ?_
    calc Metric.infDist (0 : F) ((fun z ↦ y - z) '' K)
        ≤ dist (0 : F) (y - z) := Metric.infDist_le_dist_of_mem ⟨z, hz, rfl⟩
      _ = dist y z := by rw [dist_zero_left, norm_sub_rev, ← dist_eq_norm, dist_comm]
  · refine (Metric.le_infDist hne).2 fun w hw ↦ ?_
    rcases hw with ⟨z, hz, rfl⟩
    calc Metric.infDist y K
        ≤ dist y z := Metric.infDist_le_dist_of_mem hz
      _ = dist (0 : F) (y - z) := by rw [dist_zero_left, dist_eq_norm]

private lemma innerLimitingNormalCone_affine_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} {c : F} {S : Set F} {v : E} {κ : ℝ}
    (hS : IsClosed S) (hκ : 0 ≤ κ) (hv : L v + c ∈ S)
    (hdist : ∀ w : E, Metric.infDist w {z : E | L z + c ∈ S} ≤ κ * Metric.infDist (L w + c) S) :
    innerLimitingNormalCone {z : E | L z + c ∈ S} v ⊆
      {z : E | ∃ lam ∈ innerLimitingNormalCone S (L v + c),
        ‖lam‖ ≤ κ * ‖z‖ ∧ z = L.adjoint lam} := by
  let g₂ : E → F := fun u ↦ L u + c
  have hg₂ : ContDiffAt ℝ 1 g₂ v := (L.contDiff.add contDiff_const).contDiffAt
  have hfd : fderiv ℝ g₂ v = L := ((L.hasFDerivAt).add_const c).fderiv
  have hpre : g₂ ⁻¹' S = {z : E | L z + c ∈ S} := rfl
  have hmscq₂ : HasDirMSCQWith g₂ S v 0 κ := by
    refine hasDirMSCQWith_iff.2 ⟨hv, hκ, fun κ' hκ' ↦ ?_⟩
    have hκ'_pos : 0 < κ' := lt_of_le_of_lt hκ hκ'
    refine isDirMetricallySubregularWith_iff.2
      ⟨⟨g₂ v, hv, sub_self _⟩, hκ'_pos, 1, zero_lt_one, 1, zero_lt_one, fun w _ _ ↦ ?_⟩
    have hpre0 : {z : E | (0 : F) ∈ (fun y ↦ g₂ z - y) '' S} = g₂ ⁻¹' S := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, hzy⟩; rwa [sub_eq_zero.1 hzy]
      · intro hz; exact ⟨g₂ z, hz, sub_self _⟩
    rw [hpre0, infDist_zero_sub_image_eq' ⟨g₂ v, hv⟩]
    exact (hdist w).trans (mul_le_mul_of_nonneg_right hκ'.le Metric.infDist_nonneg)
  intro z hz
  have hz' : z ∈ dirLimitingNormalCone (g₂ ⁻¹' S) v 0 := by
    rwa [dirLimitingNormalCone_zero, hpre]
  obtain ⟨lam, hlam_mem, hlam_norm, hlam_eq⟩ :=
    dirLimitingNormalCone_preimage_subset hg₂ hS hmscq₂ hz'
  rw [hfd] at hlam_mem hlam_eq
  rw [map_zero, dirLimitingNormalCone_zero] at hlam_mem
  exact ⟨lam, hlam_mem, hlam_norm, hlam_eq⟩

/-- **Proposition 2.8, First Part**: under directional MSCQ with modulus $\kappa$,
for every $v \in T_{g^{-1}(K)}''(\bar x; d)$,
$N_{T_{g^{-1}(K)}''(\bar x; d)}(v) \subseteq \{Dg(\bar x)^T \lambda \mid
\lambda \in N_{T_K''(g(\bar x); Dg(\bar x) d)}(Dg(\bar x) v),\;
\|\lambda\| \le \kappa \|Dg(\bar x)^T \lambda\|\}$. -/
theorem innerLimitingNormalCone_asympSecondOrderTangentCone_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQWith g K xBar d κ)
    {v : E} (hv : v ∈ asympSecondOrderTangentCone (g ⁻¹' K) xBar d) :
    innerLimitingNormalCone (asympSecondOrderTangentCone (g ⁻¹' K) xBar d) v ⊆
      {z : E | ∃ lam ∈ innerLimitingNormalCone
          (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) (fderiv ℝ g xBar v),
        ‖lam‖ ≤ κ * ‖z‖ ∧ z = (fderiv ℝ g xBar).adjoint lam} := by
  have hTC_eq : asympSecondOrderTangentCone (g ⁻¹' K) xBar d =
      {u : E | fderiv ℝ g xBar u + (0 : F) ∈
        asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)} := by
    simpa [add_zero] using asympSecondOrderTangentCone_preimage_eq_of_hasDirMSCQ hg
      (hasDirMSCQ_iff.2 ⟨κ, hmscq⟩)
  have hsub := innerLimitingNormalCone_affine_preimage_subset
    (L := fderiv ℝ g xBar) (c := (0 : F))
    (S := asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) (v := v)
    (isClosed_asympSecondOrderTangentCone _ _ _) (hasDirMSCQWith_iff.1 hmscq).2.1
    (by simpa [add_zero] using asympSecondOrderTangentCone_preimage_subset hg hv)
    (fun w ↦ by
      rw [← hTC_eq, add_zero]
      exact infDist_asympSecondOrderTangentCone_preimage_le hg hmscq w)
  rw [← hTC_eq] at hsub
  simpa only [add_zero] using hsub

/-- **Proposition 2.8, Second Part**: under directional MSCQ with modulus $\kappa$,
for every $w \in T_{g^{-1}(K)}^2(\bar x; d)$,
$N_{T_{g^{-1}(K)}^2(\bar x; d)}(w) \subseteq \{Dg(\bar x)^T \lambda \mid
\lambda \in N_{T_K^2(g(\bar x); Dg(\bar x) d)}(Dg(\bar x) w + D^2 g(\bar x)(d, d)),\;
\|\lambda\| \le \kappa \|Dg(\bar x)^T \lambda\|\}$. -/
theorem innerLimitingNormalCone_secondOrderTangentSet_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (hg : ContDiffAt ℝ 2 g xBar) (hmscq : HasDirMSCQWith g K xBar d κ)
    {w : E} (hw : w ∈ secondOrderTangentSet (g ⁻¹' K) xBar d) :
    innerLimitingNormalCone (secondOrderTangentSet (g ⁻¹' K) xBar d) w ⊆
      {z : E | ∃ lam ∈ innerLimitingNormalCone
          (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d))
          (fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d),
        ‖lam‖ ≤ κ * ‖z‖ ∧ z = (fderiv ℝ g xBar).adjoint lam} := by
  have hTC_eq := secondOrderTangentSet_preimage_eq_of_hasDirMSCQ hg
    (hasDirMSCQ_iff.2 ⟨κ, hmscq⟩)
  have hsub := innerLimitingNormalCone_affine_preimage_subset
    (L := fderiv ℝ g xBar) (c := fderiv ℝ (fderiv ℝ g) xBar d d)
    (S := secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)) (v := w)
    (isClosed_secondOrderTangentSet _ _ _) (hasDirMSCQWith_iff.1 hmscq).2.1
    (secondOrderTangentSet_preimage_subset hg hw)
    (fun u ↦ by
      rw [← hTC_eq]
      exact infDist_secondOrderTangentSet_preimage_le hg hmscq u)
  rwa [← hTC_eq] at hsub

end SecondOrderMSCQ

end Papers.arxiv_2404_17696
