module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Papers.arxiv_2403_09356.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Boundary Regularity Obstruction and Counterexamples

Counterexamples for source discrepancies in `arXiv:2403.09356`:

1. **Boundary regularity obstruction (Theorem `\ref{mainthm}`)**: demonstrates that the literal
   boundary-regularity hypothesis `g \in C^{0,\kappa}(\partial\Omega)` in Theorem `\ref{mainthm}`
   is insufficient for the existence of `C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet
   solutions for any `\alpha \ge 0`. On the unit ball `B_1(0) \subset \mathbb{R}^n` (`n \ge 2`),
   the boundary datum `g(x) = |x_0|` is Lipschitz (hence `C^{0,\kappa}` for every `\kappa \le 1`),
   yet admits no `C^1(\overline{B_1(0)})` extension and therefore no
   `C^{1,\alpha}(\overline{B_1(0)})` very weak Dirichlet solution of `\sigma_2(\nabla^2 v) = 1`
   for any `\alpha \ge 0`.
2. **Outer cut-off region values in Proposition `\ref{prop2}`**: on `B_1(0)` (`n \ge 2`) with
   harmonic boundary potential `v^b(x) = x_0^2 - x_1^2`, level-set weight `\psi(x) = 1 - ‖x‖^2`,
   and `\delta_1 = 1/3`, condition `\eqref{prop2.a4}` sets `V_q = v^b` on
   `\Omega \setminus \tilde{\Omega}_{q+1}`, which cannot vanish identically as asserted at lines
   1330–1332 of `main.tex`.

## Main declarations

* `Papers.«arxiv-2403.09356».holderOnWith_abs_coord`: `g(x) = |x_0|` is `C^{0,\kappa}` on
  `\overline{B_1(0)}` for every `n \ge 2` and `\kappa \le 1`.
* `Papers.«arxiv-2403.09356».no_c1_extension_abs_first_coord_on_unitBall`: no function
  `v \in C^1(\overline{B_1(0)})` agrees with `x \mapsto |x_0|` on `\partial B_1(0)`.
* `Papers.«arxiv-2403.09356».not_exists_c1alpha_veryWeakDirichletSolution_abs_coord`:
  non-existence of a `C^{1,\alpha}(\overline{B_1(0)})` very weak Dirichlet solution of
  `\sigma_2(\nabla^2 v) = 1` with boundary datum `g(x) = |x_0|` for `\alpha \ge 0`.
* `Papers.«arxiv-2403.09356».counterexample_mainthm_holder_boundary`: packaged counterexample to
  the literal statement of Theorem `\ref{mainthm}` with `C^{0,\kappa}` boundary data.
* `Papers.«arxiv-2403.09356».counterexample_prop2_outer_nonvanishing`: counterexample showing that
  `V_q = v^b` on `\Omega \setminus \tilde{\Omega}_{q+1}` in Proposition `\ref{prop2}` need not
  vanish identically.

## Source correspondence

* `main.tex` (`arXiv:2403.09356`):
  - Section 1, Theorem `\ref{mainthm}` (lines 160–166):
    `Papers.«arxiv-2403.09356».counterexample_mainthm_holder_boundary`.
  - Section 4, proof of Proposition `\ref{prop2}` (lines 1054, 1330–1332):
    `Papers.«arxiv-2403.09356».counterexample_prop2_outer_nonvanishing`.

## Formalization notes

See `README.md#formalization-notes` for full details on both source discrepancies and their
repaired statements (`Papers.«arxiv-2403.09356».mainthm` and
`Papers.«arxiv-2403.09356».cutoffStep_next_deficit_bound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open InnerProductSpace Laplacian TopologicalSpace
open scoped ContDiff NNReal Topology

section BoundaryObstruction

private lemma norm_sq_smul_single_add_smul_single {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b : ℝ) :
    ‖a • EuclideanSpace.single i (1 : ℝ) + b • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
  have hinner :
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_left, hij]
  rw [norm_add_sq_real, norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, norm_one,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, hinner]
  ring

private lemma abs_sub_sub_fderiv_le_of_segment {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {q₀ q : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hv_diff : DifferentiableOn ℝ v (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hq₀ : q₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hC : ∀ z ∈ segment ℝ q₀ q, ‖fderiv ℝ v z - fderiv ℝ v q₀‖ ≤ C) :
    |(v q - v q₀) - fderiv ℝ v q₀ (q - q₀)| ≤ C * ‖q - q₀‖ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fderiv ℝ v q₀
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v x - L (x - q₀)
  have hseg_sub : segment ℝ q₀ q ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).segment_subset hq₀ hq
  have hh_fderiv : ∀ z ∈ segment ℝ q₀ q, HasFDerivAt h (fderiv ℝ v z - L) z := fun z hz ↦ by
    have hvz : HasFDerivAt v (fderiv ℝ v z) z :=
      (hv_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hseg_sub hz))).hasFDerivAt
    have hLz : HasFDerivAt (fun x ↦ L (x - q₀)) L z := by
      have h1 := L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const q₀)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1
    exact hvz.sub hLz
  have hbound := (convex_segment q₀ q).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hh_fderiv z hz).differentiableAt)
    (fun z hz ↦ by rw [(hh_fderiv z hz).fderiv]; exact hC z hz)
    (left_mem_segment ℝ q₀ q) (right_mem_segment ℝ q₀ q)
  have hval : h q - h q₀ = (v q - v q₀) - L (q - q₀) := by
    simp only [h, sub_self, map_zero, sub_zero]
    ring
  simpa only [Real.norm_eq_abs, hval] using hbound

/-- For every `n ≥ 2` and `κ ≤ 1`, the first-coordinate absolute value `x ↦ |x₀|` is `κ`-Hölder
with constant `2` on the closed unit ball `\overline{B_1(0)} \subset \mathbb{R}^n`. -/
theorem holderOnWith_abs_coord {n : ℕ} (hn : 2 ≤ n) {κ : ℝ≥0} (hκ : κ ≤ 1) :
    HolderOnWith (2 : ℝ≥0) κ (fun x : EuclideanSpace ℝ (Fin n) ↦ |x ⟨0, by omega⟩|)
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ |x ⟨0, by omega⟩|) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    calc |(|x ⟨0, by omega⟩| - |y ⟨0, by omega⟩|)|
        ≤ |x ⟨0, by omega⟩ - y ⟨0, by omega⟩| := abs_abs_sub_abs_le _ _
      _ = ‖(x - y) ⟨0, by omega⟩‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) ⟨0, by omega⟩
  have hholder := (hlip.lipschitzOnWith
    (s := closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))).holderOnWith.of_le (D := 2)
    (fun x hx y hy ↦ by
      rw [closure_ball _ one_ne_zero] at hx hy
      rw [edist_dist]
      have hdist : dist x y ≤ 2 := by
        calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
          _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
          _ ≤ 1 + 1 := add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy)
          _ = 2 := by norm_num
      exact (ENNReal.ofReal_le_ofReal hdist).trans (by norm_num)) hκ
  refine hholder.mono_const ?_
  rw [one_mul, ← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_ofNat]
  calc (2 : ℝ) ^ ((1 : ℝ≥0) - κ : ℝ)
      ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        simp only [NNReal.coe_one]
        linarith [κ.coe_nonneg])
    _ = 2 := Real.rpow_one 2

/-- For every `n ≥ 2`, there is no function `v ∈ C^1(\overline{B_1(0)})` (continuous on
`\overline{B_1(0)}`, differentiable on `B_1(0)` with uniformly continuous Fréchet derivative on
`B_1(0)`) agreeing with `g(x) = |x₀|` on the unit sphere `\partial B_1(0)`. -/
theorem no_c1_extension_abs_first_coord_on_unitBall {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : ContinuousOn v (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hv_diff : DifferentiableOn ℝ v (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hv_uc : UniformContinuousOn (fderiv ℝ v) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hv_bdry : Set.EqOn v (fun x ↦ |x ⟨0, by omega⟩|)
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    False := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ B, ‖fderiv ℝ v x‖ ≤ M := by
    have htb : TotallyBounded B :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).totallyBounded.subset
        Metric.ball_subset_closedBall
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hv_uc 1 one_pos
    obtain ⟨T, hTB, hT_fin, hcov⟩ := Metric.finite_approx_of_totallyBounded htb δ₁ hδ₁_pos
    refine ⟨(∑ c ∈ hT_fin.toFinset, ‖fderiv ℝ v c‖) + 1, by positivity, fun x hx ↦ ?_⟩
    obtain ⟨c, hcT, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
    have hdx : ‖fderiv ℝ v x - fderiv ℝ v c‖ < 1 := by
      simpa [dist_eq_norm] using hδ₁ x hx c (hTB hcT) (Metric.mem_ball.mp hxc)
    have hle_sum : ‖fderiv ℝ v c‖ ≤ ∑ y ∈ hT_fin.toFinset, ‖fderiv ℝ v y‖ :=
      Finset.single_le_sum (fun y _ ↦ norm_nonneg _) (hT_fin.mem_toFinset.mpr hcT)
    linarith [norm_sub_norm_le (fderiv ℝ v x) (fderiv ℝ v c)]
  obtain ⟨M, hM0, hM⟩ := hbdd
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (1 / 2) (by norm_num)
  let t : ℝ := min (1 / 4) (min (δ / 2) (1 / (4 * (M + 1))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ_pos) (by positivity))
  have ht_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_lt_δ : t < δ :=
    (min_le_right _ _ |>.trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
  have ht_M : t ≤ 1 / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have hts_sq : t ^ 2 + s ^ 2 = 1 := by
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
    simp only [s, Real.sq_sqrt h1]
    ring
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_le_one : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have h1ms : 1 - s ≤ t ^ 2 := by nlinarith
  let pPos : EuclideanSpace ℝ (Fin n) := t • e₀ + s • e₁
  let pNeg : EuclideanSpace ℝ (Fin n) := (-t) • e₀ + s • e₁
  have hpPos_norm : ‖pPos‖ = 1 := by
    have hsq : ‖pPos‖ ^ 2 = 1 := by
      simpa [pPos, e₀, e₁, hts_sq] using norm_sq_smul_single_add_smul_single hne t s
    nlinarith [norm_nonneg pPos]
  have hpNeg_norm : ‖pNeg‖ = 1 := by
    have hsq : ‖pNeg‖ ^ 2 = 1 := by
      simpa [pNeg, e₀, e₁, hts_sq] using norm_sq_smul_single_add_smul_single hne (-t) s
    nlinarith [norm_nonneg pNeg]
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr hk
    dsimp [r]; linarith
  have hr_lt_one : ∀ k : ℕ, r k < 1 := fun k ↦ by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    dsimp [r]; linarith
  have hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun k ↦ by dsimp; push_cast; ring
    simpa [r] using tendsto_const_nhds.sub h0
  have hbound_k : ∀ k : ℕ,
      |v (r k • pPos) + v (r k • pNeg) - 2 * v (r k • e₁)| ≤ t + 2 * M * t ^ 2 := by
    intro k
    have hsmul_mem : ∀ {p : EuclideanSpace ℝ (Fin n)}, ‖p‖ ≤ 1 → r k • p ∈ B := fun {p} hp ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos k)]
      nlinarith [hr_pos k, hr_lt_one k, norm_nonneg p]
    let q₀ : EuclideanSpace ℝ (Fin n) := (r k * s) • e₁
    let qPos : EuclideanSpace ℝ (Fin n) := r k • pPos
    let qNeg : EuclideanSpace ℝ (Fin n) := r k • pNeg
    let q₁ : EuclideanSpace ℝ (Fin n) := r k • e₁
    have hq₀_mem : q₀ ∈ B := by
      have : q₀ = r k • (s • e₁) := by simp [q₀, smul_smul]
      rw [this]
      refine hsmul_mem ?_
      rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact hs_le_one
    have hqPos_mem : qPos ∈ B := hsmul_mem hpPos_norm.le
    have hqNeg_mem : qNeg ∈ B := hsmul_mem hpNeg_norm.le
    have hq₁_mem : q₁ ∈ B := hsmul_mem he₁_norm.le
    have hdiff_p : qPos - q₀ = (r k * t) • e₀ := by
      simp only [qPos, q₀, pPos, smul_add, smul_smul, add_sub_cancel_right]
    have hdiff_m : qNeg - q₀ = (-(r k * t)) • e₀ := by
      simp only [qNeg, q₀, pNeg, smul_add, smul_smul, add_sub_cancel_right, mul_neg]
    have hnorm_p : ‖qPos - q₀‖ = r k * t := by
      rw [hdiff_p, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (mul_pos (hr_pos k) ht_pos)]
    have hnorm_m : ‖qNeg - q₀‖ = r k * t := by
      rw [hdiff_m, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos (hr_pos k) ht_pos)]
    have hseg_dist : ∀ {q : EuclideanSpace ℝ (Fin n)}, q ∈ B → ‖q - q₀‖ = r k * t →
        ∀ z ∈ segment ℝ q₀ q, ‖fderiv ℝ v z - fderiv ℝ v q₀‖ ≤ 1 / 2 := by
      intro q hq hnq z hz
      have hz_mem : z ∈ B := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).segment_subset
        hq₀_mem hq hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hsub : a • q₀ + b • q - q₀ = b • (q - q₀) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq, sub_smul, one_smul]
        module
      have hdz : dist (a • q₀ + b • q) q₀ < δ := by
        rw [dist_eq_norm, hsub, norm_smul, hnq, Real.norm_eq_abs, abs_of_nonneg hb]
        have hb1 : b ≤ 1 := by linarith
        have hle : b * (r k * t) ≤ t := by
          calc b * (r k * t) ≤ 1 * (1 * t) := by
                gcongr
                · exact (mul_pos (hr_pos k) ht_pos).le
                · exact (hr_lt_one k).le
            _ = t := by ring
        exact hle.trans_lt ht_lt_δ
      simpa only [dist_eq_norm] using (hδ _ hz_mem _ hq₀_mem hdz).le
    have h1 := abs_sub_sub_fderiv_le_of_segment hv_diff hq₀_mem hqPos_mem
      (hseg_dist hqPos_mem hnorm_p)
    have h2 := abs_sub_sub_fderiv_le_of_segment hv_diff hq₀_mem hqNeg_mem
      (hseg_dist hqNeg_mem hnorm_m)
    have hcancel : fderiv ℝ v q₀ (qPos - q₀) + fderiv ℝ v q₀ (qNeg - q₀) = 0 := by
      rw [← map_add, hdiff_p, hdiff_m, ← add_smul, add_neg_cancel, zero_smul, map_zero]
    have hhoriz : |v qPos + v qNeg - 2 * v q₀| ≤ t := by
      have halg : v qPos + v qNeg - 2 * v q₀ =
          ((v qPos - v q₀) - fderiv ℝ v q₀ (qPos - q₀)) +
            ((v qNeg - v q₀) - fderiv ℝ v q₀ (qNeg - q₀)) := by
        linarith [hcancel]
      rw [halg]
      calc |((v qPos - v q₀) - fderiv ℝ v q₀ (qPos - q₀)) +
              ((v qNeg - v q₀) - fderiv ℝ v q₀ (qNeg - q₀))|
          ≤ |(v qPos - v q₀) - fderiv ℝ v q₀ (qPos - q₀)| +
              |(v qNeg - v q₀) - fderiv ℝ v q₀ (qNeg - q₀)| := abs_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖qPos - q₀‖ + (1 / 2 : ℝ) * ‖qNeg - q₀‖ := add_le_add h1 h2
        _ = r k * t := by rw [hnorm_p, hnorm_m]; ring
        _ ≤ t := by nlinarith [hr_lt_one k, ht_pos]
    have hvert : |v q₀ - v q₁| ≤ M * t ^ 2 := by
      have hmvt :=
        (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ hv_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
          hM hq₁_mem hq₀_mem
      have hnq01 : ‖q₀ - q₁‖ = r k * (1 - s) := by
        have hsub : q₀ - q₁ = (-(r k * (1 - s))) • e₁ := by
          simp only [q₀, q₁]
          rw [← sub_smul]
          congr 1
          ring
        rw [hsub, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg (hr_pos k).le (by linarith))]
      rw [Real.norm_eq_abs, hnq01] at hmvt
      have hle : r k * (1 - s) ≤ t ^ 2 := by nlinarith [hr_pos k, hr_lt_one k, h1ms]
      exact hmvt.trans (mul_le_mul_of_nonneg_left hle hM0)
    have htri : v qPos + v qNeg - 2 * v q₁ = (v qPos + v qNeg - 2 * v q₀) + 2 * (v q₀ - v q₁) := by
      ring
    calc |v qPos + v qNeg - 2 * v q₁|
        = |(v qPos + v qNeg - 2 * v q₀) + 2 * (v q₀ - v q₁)| := by rw [htri]
      _ ≤ |v qPos + v qNeg - 2 * v q₀| + |2 * (v q₀ - v q₁)| := abs_add_le _ _
      _ = |v qPos + v qNeg - 2 * v q₀| + 2 * |v q₀ - v q₁| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ t + 2 * M * t ^ 2 := by linarith
  have htend_pt : ∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ = 1 →
      Filter.Tendsto (fun k ↦ v (r k • p)) Filter.atTop (𝓝 |p ⟨0, by omega⟩|) := by
    intro p hp
    have hp_fr : p ∈ frontier B := by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, Metric.mem_sphere,
        dist_zero_right]
      exact hp
    have hseq_tend : Filter.Tendsto (fun k ↦ r k • p) Filter.atTop (𝓝[closure B] p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using hr_tendsto.smul_const p
      · refine Filter.Eventually.of_forall fun k ↦ subset_closure ?_
        rw [Metric.mem_ball, dist_zero_right, norm_smul, hp, mul_one, Real.norm_eq_abs,
          abs_of_pos (hr_pos k)]
        exact hr_lt_one k
    have hv_eq : v p = |p ⟨0, by omega⟩| := hv_bdry hp_fr
    rw [← hv_eq]
    exact (hv_cont.continuousWithinAt (frontier_subset_closure hp_fr)).tendsto.comp hseq_tend
  have hpPos_0 : |pPos ⟨0, by omega⟩| = t := by
    simp [pPos, e₀, e₁, abs_of_pos ht_pos]
  have hpNeg_0 : |pNeg ⟨0, by omega⟩| = t := by
    simp [pNeg, e₀, e₁, abs_of_pos ht_pos]
  have he₁_0 : |e₁ ⟨0, by omega⟩| = 0 := by
    simp [e₁]
  have hlim : Filter.Tendsto
      (fun k ↦ |v (r k • pPos) + v (r k • pNeg) - 2 * v (r k • e₁)|) Filter.atTop (𝓝 (2 * t)) := by
    have h1 := htend_pt pPos hpPos_norm
    have h2 := htend_pt pNeg hpNeg_norm
    have h3 := htend_pt e₁ he₁_norm
    rw [hpPos_0] at h1
    rw [hpNeg_0] at h2
    rw [he₁_0] at h3
    have hcomb := ((h1.add h2).sub (h3.const_mul (2 : ℝ))).abs
    have hval : |t + t - 2 * (0 : ℝ)| = 2 * t := by
      rw [mul_zero, sub_zero, ← two_mul, abs_of_pos (by positivity)]
    rwa [hval] at hcomb
  have hineq : 2 * t ≤ t + 2 * M * t ^ 2 :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hbound_k)
  have hMt : 2 * M * t ≤ 1 / 2 := by
    have h1 : 2 * M * t ≤ 2 * M * (1 / (4 * (M + 1))) :=
      mul_le_mul_of_nonneg_left ht_M (by positivity)
    have h2 : 2 * M * (1 / (4 * (M + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))]
      linarith
    exact h1.trans h2
  nlinarith

/-- For every `n ≥ 2` and `\alpha ≥ 0`, the Dirichlet problem `\sigma_2(\nabla^2 v) = 1` on
`B_1(0) \subset \mathbb{R}^n` with boundary datum `g(x) = |x₀|` admits no `C^{1,\alpha}` very weak
solution. -/
theorem not_exists_c1alpha_veryWeakDirichletSolution_abs_coord {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ≥0} :
    ¬ ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      IsVeryWeakDirichletSolution
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Metric.isOpen_ball⟩
        (fun _ ↦ (1 : ℝ)) (fun x ↦ |x ⟨0, by omega⟩|) v ∧
      IsC1AlphaOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) α v := by
  rintro ⟨v, hsol, hc1a⟩
  rw [isVeryWeakDirichletSolution_iff] at hsol
  rw [isC1AlphaOn_iff] at hc1a
  obtain ⟨_, hv_cont, hv_bdry⟩ := hsol
  obtain ⟨_, hv_c1, hv_uc, -⟩ := hc1a
  exact no_c1_extension_abs_first_coord_on_unitBall hn hv_cont
    (hv_c1.differentiableOn one_ne_zero) hv_uc hv_bdry

/-- Counterexample to the literal statement of Theorem `\ref{mainthm}` in `arXiv:2403.09356`:
for `n ≥ 2`, `κ ≤ 1`, and `α ≥ 0`, the unit ball `\Omega = B_1(0)` is a bounded `C^{2,\kappa}`
domain, `f \equiv 1` is strictly positive and `C^{0,\kappa}` on `\overline{\Omega}`, and
`g(x) = |x₀|` is `C^{0,\kappa}` on `\overline{\Omega}` and `\partial\Omega`, yet no
`C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet solution exists. -/
theorem counterexample_mainthm_holder_boundary {n : ℕ} (hn : 2 ≤ n)
    {κ α : ℝ≥0} (hκ : κ ≤ 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 1
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |x ⟨0, by omega⟩|
    TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ ∧
      (∀ x ∈ closure Ω, 0 < f x) ∧
      HolderOnWith 0 κ f (closure Ω) ∧
      HolderOnWith 2 κ g (closure Ω) ∧
      HolderOnWith 2 κ g (frontier Ω) ∧
      ¬ ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        IsVeryWeakDirichletSolution ⟨Ω, Metric.isOpen_ball⟩ f g v ∧
        IsC1AlphaOn Ω α v := by
  refine ⟨TauCeti.PDE.isC2AlphaDomain_ball (by omega) 0 one_pos hκ,
    fun _ _ ↦ one_pos, fun _ _ _ _ ↦ by simp, holderOnWith_abs_coord hn hκ,
    (holderOnWith_abs_coord hn hκ).mono frontier_subset_closure,
    not_exists_c1alpha_veryWeakDirichletSolution_abs_coord hn⟩

private lemma laplacian_quad_diff_obstruction {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ y ⟨0, by omega⟩ ^ 2 - y ⟨1, by omega⟩ ^ 2) x = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hcoord : ∀ k : Fin n, ∀ i : Fin n,
      secondPartialDeriv i i (fun y : EuclideanSpace ℝ (Fin n) ↦ y k ^ 2) x =
        if i = k then 2 else 0 := fun k i ↦ by
    let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hfd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2) =
        fun y ↦ (2 * p y) • p := funext fun y ↦ by
      have h1 : HasFDerivAt (fun z ↦ p z * p z) (p y • p + p y • p) y :=
        p.hasFDerivAt.mul p.hasFDerivAt
      rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2) = fun z ↦ p z * p z from
          funext fun z ↦ sq (p z), h1.fderiv]
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have h2p : HasFDerivAt (fun y ↦ 2 * p y) ((2 : ℝ) • p) x := by
      simpa using p.hasFDerivAt.const_mul (2 : ℝ)
    rw [secondPartialDeriv_apply, hfd1, (h2p.smul_const p).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, p]
    have hpi : EuclideanSpace.proj (𝕜 := ℝ) k (EuclideanSpace.single i (1 : ℝ)) =
        if i = k then 1 else 0 := by simp [EuclideanSpace.proj, PiLp.single_apply, eq_comm]
    rw [hpi]; split_ifs <;> norm_num
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i₀ ^ 2
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i₁ ^ 2
  have hf₀ : ContDiffAt ℝ 2 f₀ x := ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2).contDiffAt
  have hf₁ : ContDiffAt ℝ 2 f₁ x := ((EuclideanSpace.proj (𝕜 := ℝ) i₁).contDiff.pow 2).contDiffAt
  have hf₁_neg : ContDiffAt ℝ 2 (-f₁) x := hf₁.neg
  rw [laplacian_eq_sum_secondPartialDeriv]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
      y ⟨0, by omega⟩ ^ 2 - y ⟨1, by omega⟩ ^ 2) = f₀ + (-f₁) :=
    funext fun y ↦ by simp [f₀, f₁, i₀, i₁, sub_eq_add_neg]
  have hsp : ∀ i : Fin n,
      secondPartialDeriv i i (fun y : EuclideanSpace ℝ (Fin n) ↦
        y ⟨0, by omega⟩ ^ 2 - y ⟨1, by omega⟩ ^ 2) x =
        (if i = i₀ then 2 else 0) - (if i = i₁ then 2 else 0) := fun i ↦ by
    rw [hfun, secondPartialDeriv_add i i hf₀ hf₁_neg, secondPartialDeriv_neg,
      hcoord i₀ i, hcoord i₁ i]; ring
  simp_rw [hsp, Finset.sum_sub_distrib]
  simp

/-- Counterexample to the assertion at lines 1330–1332 of `main.tex`
that `V_q = 0` on `\Omega \setminus \tilde{\Omega}_{q+1}`: on `\Omega = B_1(0)` (`n \ge 2`) with
the harmonic datum `v^b(x) = x_0^2 - x_1^2`, barrier `\psi(x) = 1 - ‖x‖^2`, and `\delta_1 = 1/3`,
any function `V_q` satisfying `\eqref{prop2.a4}` (`V_q = v^b` on `\Omega \setminus
\tilde{\Omega}_{q+1}`) fails to vanish identically on `\Omega \setminus \tilde{\Omega}_{q+1}`. -/
theorem counterexample_prop2_outer_nonvanishing {n : ℕ} (hn : 2 ≤ n) {κ : ℝ≥0} (hκ : κ ≤ 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let vb : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x ⟨0, by omega⟩ ^ 2 - x ⟨1, by omega⟩ ^ 2
    let δ₁ : ℝ := 1 / 3
    TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ ∧
      (∀ x ∈ Ω, 0 < ψ x) ∧
      (∀ z ∈ frontier Ω, ψ z = 0) ∧
      (∀ x ∈ Ω, Δ vb x = 0) ∧
      (∀ Vq : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₁ → Vq x = vb x) →
        ∃ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₁ ∧ Vq x ≠ 0) := by
  intro Ω ψ vb δ₁
  refine ⟨TauCeti.PDE.isC2AlphaDomain_ball (by omega) 0 one_pos hκ, fun x hx ↦ ?_,
    fun z hz ↦ ?_, fun x _ ↦ laplacian_quad_diff_obstruction hn x, fun Vq hVq ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hx
    dsimp only [ψ]
    nlinarith [norm_nonneg x]
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right] at hz
    dsimp only [ψ]
    rw [hz]; norm_num
  · let x₀ : EuclideanSpace ℝ (Fin n) := (3 / 4 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hx₀_norm : ‖x₀‖ = 3 / 4 := by
      simp [x₀, norm_smul, PiLp.norm_single]
    have hx₀_mem : x₀ ∈ Ω := by
      rw [Metric.mem_ball, dist_zero_right, hx₀_norm]; norm_num
    have hx₀_ψ : ψ x₀ ≤ (3 / 2 : ℝ) * δ₁ := by
      dsimp only [ψ, δ₁]; rw [hx₀_norm]; norm_num
    have hvb_ne : vb x₀ ≠ 0 := by
      have h0 : x₀ ⟨0, by omega⟩ = 3 / 4 := by simp [x₀]
      have h1 : x₀ ⟨1, by omega⟩ = 0 := by simp [x₀, hne.symm]
      dsimp only [vb]; rw [h0, h1]; norm_num
    exact ⟨x₀, hx₀_mem, hx₀_ψ, (hVq x₀ hx₀_mem hx₀_ψ).symm ▸ hvb_ne⟩

end BoundaryObstruction

end Papers.arxiv_2403_09356

end
