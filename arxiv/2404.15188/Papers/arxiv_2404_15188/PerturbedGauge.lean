module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15188.CurvatureConvexity
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Two-Parameter Radial Perturbation Family and Rotational Invariance

This module defines the two-parameter radial perturbation `perturbedRadialProfile` and Minkowski
gauge `perturbedGauge`, proves uniform $C^2$ coercivity stability across
`(ε, λ) ∈ [0, α] × [0, 1]` (`exists_alpha_perturbedGauge_coerciveHalfSqHessian`), and establishes
preservation under linear isometries (`perturbedGauge_rot_inv`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_15188.perturbedRadialProfile`
- `Papers.arxiv_2404_15188.perturbedRadialProfile_def`
- `Papers.arxiv_2404_15188.perturbedRadialProfile_of_ne_zero`
- `Papers.arxiv_2404_15188.perturbedGauge`
- `Papers.arxiv_2404_15188.perturbedGauge_def`
- `Papers.arxiv_2404_15188.perturbedGauge_zero`
- `Papers.arxiv_2404_15188.perturbedGauge_of_ne_zero`
- `Papers.arxiv_2404_15188.perturbedGauge_smul_pos`
- `Papers.arxiv_2404_15188.perturbedGauge_rot_inv`
- `Papers.arxiv_2404_15188.exists_alpha_perturbedGauge_coerciveHalfSqHessian`

## Source correspondence

- `main.tex`, Section 4 (`Main result`, lines 295–298):
  definition of the perturbed body $K_{\lambda, \varepsilon}$ via
  $\rho_K(\xi) = (\rho_M^n(\xi) + \varepsilon \phi_\lambda(\xi))^{1/n}$, convexity for small
  $\varepsilon \in [0, \alpha]$ uniformly in $\lambda \in [0, 1]$, and rotational invariance about
  the $x_n$-axis.
-/

namespace Papers.arxiv_2404_15188

open Set Metric Filter
open scoped RealInnerProductSpace Topology ContDiff

public section

section PerturbedGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-parameter perturbed radial profile on `{0}ᶜ`:
`ρ_{λ, ε}(x) = (g₀(x / ‖x‖)⁻ⁿ + ε * ((1 - λ) * φ₀(x / ‖x‖) + λ * φ₁(x / ‖x‖))) ^ (1 / n)`. -/
noncomputable def perturbedRadialProfile (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0 else
    (g₀ (‖x‖⁻¹ • x) ^ (-(n : ℝ)) +
      ε * ((1 - lam) * φ₀ (‖x‖⁻¹ • x) + lam * φ₁ (‖x‖⁻¹ • x))) ^ (1 / (n : ℝ))

/-- Definitional unfolding of `perturbedRadialProfile`. -/
theorem perturbedRadialProfile_def (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ) (x : E) :
    perturbedRadialProfile n g₀ φ₀ φ₁ lam ε x =
      if ‖x‖ = 0 then 0 else
        (g₀ (‖x‖⁻¹ • x) ^ (-(n : ℝ)) +
          ε * ((1 - lam) * φ₀ (‖x‖⁻¹ • x) + lam * φ₁ (‖x‖⁻¹ • x))) ^ (1 / (n : ℝ)) := by rfl

theorem perturbedRadialProfile_of_ne_zero (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ)
    {x : E} (hx : x ≠ 0) :
    perturbedRadialProfile n g₀ φ₀ φ₁ lam ε x =
      (g₀ (‖x‖⁻¹ • x) ^ (-(n : ℝ)) +
        ε * ((1 - lam) * φ₀ (‖x‖⁻¹ • x) + lam * φ₁ (‖x‖⁻¹ • x))) ^ (1 / (n : ℝ)) := by
  simp [perturbedRadialProfile_def, hx]

/-- The two-parameter perturbed Minkowski gauge `g_{λ, ε}(x) = ‖x‖ * ρ_{λ, ε}(x)⁻¹`. -/
noncomputable def perturbedGauge (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0 else ‖x‖ * (perturbedRadialProfile n g₀ φ₀ φ₁ lam ε x)⁻¹

/-- Definitional unfolding of `perturbedGauge`. -/
theorem perturbedGauge_def (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ) (x : E) :
    perturbedGauge n g₀ φ₀ φ₁ lam ε x =
      if ‖x‖ = 0 then 0 else ‖x‖ * (perturbedRadialProfile n g₀ φ₀ φ₁ lam ε x)⁻¹ := by rfl

@[simp]
theorem perturbedGauge_zero (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ) :
    perturbedGauge n g₀ φ₀ φ₁ lam ε (0 : E) = 0 := by simp [perturbedGauge_def]

theorem perturbedGauge_of_ne_zero (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ) {x : E} (hx : x ≠ 0) :
    perturbedGauge n g₀ φ₀ φ₁ lam ε x =
      ‖x‖ * (perturbedRadialProfile n g₀ φ₀ φ₁ lam ε x)⁻¹ := by
  simp [perturbedGauge_def, hx]

theorem perturbedGauge_smul_pos (n : ℕ) (g₀ φ₀ φ₁ : E → ℝ) (lam ε : ℝ) {t : ℝ} (ht : 0 < t)
    {x : E} (hx : x ≠ 0) :
    perturbedGauge n g₀ φ₀ φ₁ lam ε (t • x) = t * perturbedGauge n g₀ φ₀ φ₁ lam ε x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have hunit : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]; congr 1; field_simp [ht.ne']
  rw [perturbedGauge_of_ne_zero _ _ _ _ _ _ htx, perturbedGauge_of_ne_zero _ _ _ _ _ _ hx,
    perturbedRadialProfile_of_ne_zero _ _ _ _ _ _ htx,
    perturbedRadialProfile_of_ne_zero _ _ _ _ _ _ hx, hunit, norm_smul,
    Real.norm_of_nonneg ht.le, mul_assoc]

/-- Rotational/isometry invariance of `perturbedGauge` when `g₀`, `φ₀`, and `φ₁` are invariant. -/
theorem perturbedGauge_rot_inv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) {g₀ φ₀ φ₁ : F → ℝ} (T : F ≃ₗᵢ[ℝ] F)
    (hg₀ : ∀ x, g₀ (T x) = g₀ x) (hφ₀ : ∀ x, φ₀ (T x) = φ₀ x)
    (hφ₁ : ∀ x, φ₁ (T x) = φ₁ x) (lam ε : ℝ) (x : F) :
    perturbedGauge n g₀ φ₀ φ₁ lam ε (T x) = perturbedGauge n g₀ φ₀ φ₁ lam ε x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hTx : T x ≠ 0 := fun h0 ↦ hx (T.injective (h0.trans (map_zero T).symm))
    have hunit : ‖T x‖⁻¹ • T x = T (‖x‖⁻¹ • x) := by rw [T.norm_map, map_smul]
    rw [perturbedGauge_of_ne_zero _ _ _ _ _ _ hTx, perturbedGauge_of_ne_zero _ _ _ _ _ _ hx,
      perturbedRadialProfile_of_ne_zero _ _ _ _ _ _ hTx,
      perturbedRadialProfile_of_ne_zero _ _ _ _ _ _ hx, hunit, T.norm_map, hg₀, hφ₀, hφ₁]

/-- Uniform two-parameter radial perturbation stability (`main.tex` lines 295–298). -/
theorem exists_alpha_perturbedGauge_coerciveHalfSqHessian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [ProperSpace F] {n : ℕ} (hn : 1 ≤ n) {g₀ φ₀ φ₁ : F → ℝ} {c : ℝ}
    (hg₀_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g₀ (t • x) = t * g₀ x)
    (hg₀_pos : ∀ x ∈ sphere (0 : F) 1, 0 < g₀ x)
    (hg₀_coerc : HasCoerciveHalfSqHessian g₀ c)
    (hφ₀_c2 : ContDiffOn ℝ 2 φ₀ ({0}ᶜ : Set F))
    (hφ₁_c2 : ContDiffOn ℝ 2 φ₁ ({0}ᶜ : Set F)) :
    ∃ α > 0, ∀ ε ∈ Icc (0 : ℝ) α, ∀ lam ∈ Icc (0 : ℝ) 1,
      (∀ u ∈ sphere (0 : F) 1,
        0 < g₀ u ^ (-(n : ℝ)) + ε * ((1 - lam) * φ₀ u + lam * φ₁ u)) ∧
      (∀ x ≠ 0, 0 < perturbedGauge n g₀ φ₀ φ₁ lam ε x) ∧
      HasCoerciveHalfSqHessian (perturbedGauge n g₀ φ₀ φ₁ lam ε) (c / 2) := by
  obtain ⟨hc_pos, hg₀_c2, _⟩ := (hasCoerciveHalfSqHessian_def g₀ c).mp hg₀_coerc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg₀_pos_ne : ∀ x ≠ 0, 0 < g₀ x := fun x hx ↦ by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : F) 1 := by simp [norm_smul, hxpos.ne']
    have heq := hg₀_hom hxpos (‖x‖⁻¹ • x) (fun h0 ↦ by rw [h0] at hu; simp at hu)
    rw [smul_inv_smul₀ hxpos.ne' x] at heq; rw [heq]; exact mul_pos hxpos (hg₀_pos _ hu)
  let P := ℝ × ℝ
  set V : Set (P × F) := {q : P × F | q.2 ≠ 0}
  have hV_open : IsOpen V := isOpen_ne.preimage continuous_snd
  set unitSnd : P × F → F := fun q ↦ ‖q.2‖⁻¹ • q.2
  have hunitSnd_c2 : ContDiffOn ℝ 2 unitSnd V := by
    have hnorm_c2 : ContDiffOn ℝ 2 (norm : F → ℝ) ({0}ᶜ : Set F) :=
      fun y hy ↦ (contDiffAt_norm ℝ hy).contDiffWithinAt
    exact ((hnorm_c2.inv fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul contDiffOn_id).comp
      contDiffOn_snd fun _ hq ↦ hq
  have hunitSnd_ne : ∀ q ∈ V, unitSnd q ≠ 0 := fun _ hq ↦
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hq)) hq
  set Ψ : P × F → ℝ := fun q ↦
    1 + q.1.1 * (g₀ (unitSnd q) ^ (n : ℝ) *
      ((1 - q.1.2) * φ₀ (unitSnd q) + q.1.2 * φ₁ (unitSnd q)))
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ V := by
    have hg0_pow : ContDiffOn ℝ 2 (fun q : P × F ↦ g₀ (unitSnd q) ^ (n : ℝ)) V :=
      (hg₀_c2.comp hunitSnd_c2 hunitSnd_ne).rpow_const_of_ne
        (p := (n : ℝ)) fun q hq ↦ (hg₀_pos_ne _ (hunitSnd_ne q hq)).ne'
    have hlam : ContDiffOn ℝ 2 (fun q : P × F ↦ q.1.2) V :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    exact contDiffOn_const.add ((contDiff_fst.comp contDiff_fst).contDiffOn.mul (hg0_pow.mul
      (((contDiffOn_const.sub hlam).mul (hφ₀_c2.comp hunitSnd_c2 hunitSnd_ne)).add
        (hlam.mul (hφ₁_c2.comp hunitSnd_c2 hunitSnd_ne)))))
  set W : Set (P × F) := {q : P × F | q.2 ≠ 0 ∧ 0 < Ψ q}
  have hW_open : IsOpen W := hΨ_c2.continuousOn.isOpen_inter_preimage hV_open isOpen_Ioi
  set G : P × F → ℝ := fun q ↦ g₀ q.2 * (Ψ q) ^ (-(1 / (n : ℝ)))
  have hG_c2 : ContDiffOn ℝ 2 G W :=
    (hg₀_c2.comp contDiffOn_snd fun _ (hq : _ ∈ W) ↦ hq.1).mul
      ((hΨ_c2.mono fun _ (hq : _ ∈ W) ↦ hq.1).rpow_const_of_ne
        fun _ (hq : _ ∈ W) ↦ hq.2.ne')
  have hG_eq_gauge : ∀ (ε lam : ℝ) {x : F}, x ≠ 0 → 0 < Ψ ((ε, lam), x) →
      perturbedGauge n g₀ φ₀ φ₁ lam ε x = G ((ε, lam), x) := fun ε lam x hx hΨpos ↦ by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : F := ‖x‖⁻¹ • x
    have hu_sphere : u ∈ sphere (0 : F) 1 := by simp [u, norm_smul, hxpos.ne']
    have hg0u_pos : 0 < g₀ u := hg₀_pos u hu_sphere
    have hg0x : g₀ x = ‖x‖ * g₀ u := by
      have := hg₀_hom hxpos u (fun h0 ↦ by rw [h0] at hu_sphere; simp at hu_sphere)
      rwa [smul_inv_smul₀ hxpos.ne' x] at this
    have hrad : g₀ u ^ (-(n : ℝ)) + ε * ((1 - lam) * φ₀ u + lam * φ₁ u) =
        g₀ u ^ (-(n : ℝ)) * Ψ ((ε, lam), x) := by
      dsimp [Ψ, unitSnd, u]
      have hmul : g₀ u ^ (-(n : ℝ)) * g₀ u ^ (n : ℝ) = 1 := by
        rw [← Real.rpow_add hg0u_pos, neg_add_cancel, Real.rpow_zero]
      calc _ = g₀ u ^ (-(n : ℝ)) * 1 + (g₀ u ^ (-(n : ℝ)) * g₀ u ^ (n : ℝ)) *
              (ε * ((1 - lam) * φ₀ u + lam * φ₁ u)) := by rw [hmul, mul_one, one_mul]
        _ = _ := by ring
    have hpow_g0 : (g₀ u ^ (-(n : ℝ))) ^ (1 / (n : ℝ)) = (g₀ u)⁻¹ := by
      rw [← Real.rpow_mul hg0u_pos.le,
        show -(n : ℝ) * (1 / (n : ℝ)) = -1 by field_simp [hn_pos.ne'], Real.rpow_neg_one]
    rw [perturbedGauge_of_ne_zero _ _ _ _ _ _ hx,
      perturbedRadialProfile_of_ne_zero _ _ _ _ _ _ hx]
    change ‖x‖ * ((g₀ u ^ (-(n : ℝ)) + ε * ((1 - lam) * φ₀ u + lam * φ₁ u)) ^ (1 / (n : ℝ)))⁻¹ =
      g₀ x * Ψ ((ε, lam), x) ^ (-(1 / (n : ℝ)))
    rw [hrad, Real.mul_rpow (Real.rpow_nonneg hg0u_pos.le _) hΨpos.le, hpow_g0, mul_inv, inv_inv,
      hg0x, Real.rpow_neg hΨpos.le, mul_assoc]
  obtain ⟨δ, hδ_pos, hδ_coerc⟩ := exists_coerciveHalfSqHessian_of_c2_close hg₀_coerc
  set inrCLM : F →L[ℝ] P × F := ContinuousLinearMap.inr ℝ P F
  set d1G : P × F → F →L[ℝ] ℝ := fun q ↦ (fderiv ℝ G q).comp inrCLM
  set precompCLM : ((P × F) →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ F (P × F) ℝ).flip inrCLM
  set d2G : P × F → F →L[ℝ] (F →L[ℝ] ℝ) :=
    fun q ↦ precompCLM.comp ((fderiv ℝ (fderiv ℝ G) q).comp inrCLM)
  have hd1G_cont : ∀ q ∈ W, ContinuousAt d1G q := fun q hq ↦
    ((ContinuousLinearMap.compL ℝ F (P × F) ℝ).flip inrCLM).continuous.continuousAt.comp
      ((hG_c2.contDiffAt (hW_open.mem_nhds hq)).continuousAt_fderiv (by norm_num))
  have hd2G_cont : ∀ q ∈ W, ContinuousAt d2G q := fun q hq ↦
    ((ContinuousLinearMap.compL ℝ F ((P × F) →L[ℝ] ℝ) (F →L[ℝ] ℝ))
      precompCLM).continuous.continuousAt.comp
      (((ContinuousLinearMap.compL ℝ F (P × F) ((P × F) →L[ℝ] ℝ)).flip
        inrCLM).continuous.continuousAt.comp
        (((hG_c2.contDiffAt (hW_open.mem_nhds hq)).fderiv_right (m := 1)
          (by norm_num)).continuousAt_fderiv one_ne_zero))
  set proj0 : P × F → P × F := fun q ↦ ((0, q.1.2), q.2)
  have hproj0_cont : Continuous proj0 :=
    (continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  set W₀ : Set (P × F) := W ∩ proj0 ⁻¹' W
  set errFun : P × F → ℝ := fun q ↦
    |G q - G (proj0 q)| + ‖d1G q - d1G (proj0 q)‖ + ‖d2G q - d2G (proj0 q)‖
  have herr_cont : ContinuousOn errFun W₀ := fun q hq ↦
    ((((hG_c2.contDiffAt (hW_open.mem_nhds hq.1)).continuousAt.sub
      ((hG_c2.contDiffAt (hW_open.mem_nhds hq.2)).continuousAt.comp
        hproj0_cont.continuousAt)).abs.add
      ((hd1G_cont q hq.1).sub
        ((hd1G_cont (proj0 q) hq.2).comp hproj0_cont.continuousAt)).norm).add
      ((hd2G_cont q hq.1).sub
        ((hd2G_cont (proj0 q) hq.2).comp hproj0_cont.continuousAt)).norm).continuousWithinAt
  set O : Set (P × F) := W₀ ∩ errFun ⁻¹' Iio δ
  have hO_open : IsOpen O :=
    herr_cont.isOpen_inter_preimage (hW_open.inter (hW_open.preimage hproj0_cont)) isOpen_Iio
  by_cases hsphere_ne : (sphere (0 : F) 1).Nonempty
  · have hsub : ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) ×ˢ sphere (0 : F) 1 ⊆ O := by
      rintro ⟨⟨ε, lam⟩, u⟩ ⟨⟨hε, _⟩, hu⟩
      rw [mem_singleton_iff] at hε; subst hε
      have hmemW : (((0 : ℝ), lam), u) ∈ W := ⟨fun h0 ↦ by rw [h0] at hu; simp at hu, by simp [Ψ]⟩
      refine ⟨⟨hmemW, hmemW⟩, ?_⟩
      change errFun (((0 : ℝ), lam), u) < δ; simpa [errFun, proj0] using hδ_pos
    obtain ⟨U, V', hU_open, -, hKU, hSV', hprod⟩ := generalized_tube_lemma
      ((isCompact_singleton (x := (0 : ℝ))).prod isCompact_Icc)
      (isCompact_sphere (0 : F) 1) hO_open hsub
    obtain ⟨U₁, U₂, hU₁_open, -, h0U₁, hIccU₂, hprodP⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_Icc hU_open hKU
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU₁_open 0 (h0U₁ rfl)
    refine ⟨r / 2, half_pos hr_pos, fun ε hε lam hlam ↦ ?_⟩
    have hpU : (ε, lam) ∈ U := hprodP (mk_mem_prod (hball (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
      have hε_le : ε ≤ r / 2 := hε.2; linarith)) (hIccU₂ hlam))
    have hΨ_pos_sph : ∀ u ∈ sphere (0 : F) 1, 0 < Ψ ((ε, lam), u) := fun u hu ↦
      (hprod (mk_mem_prod hpU (hSV' hu))).1.1.2
    have hΨ_pos_ne : ∀ x ≠ 0, 0 < Ψ ((ε, lam), x) := fun x hx ↦ by
      have hu : ‖x‖⁻¹ • x ∈ sphere (0 : F) 1 := by simp [norm_smul, (norm_pos_iff.mpr hx).ne']
      have hunit_idem : ‖‖x‖⁻¹ • x‖⁻¹ • (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x := by
        rw [mem_sphere_zero_iff_norm.mp hu, inv_one, one_smul]
      simpa only [Ψ, unitSnd, hunit_idem] using hΨ_pos_sph _ hu
    have hrad_pos : ∀ u ∈ sphere (0 : F) 1,
        0 < g₀ u ^ (-(n : ℝ)) + ε * ((1 - lam) * φ₀ u + lam * φ₁ u) := fun u hu ↦ by
      have hg0u : 0 < g₀ u := hg₀_pos u hu
      have hmul : g₀ u ^ (-(n : ℝ)) * g₀ u ^ (n : ℝ) = 1 := by
        rw [← Real.rpow_add hg0u, neg_add_cancel, Real.rpow_zero]
      have hident : g₀ u ^ (-(n : ℝ)) + ε * ((1 - lam) * φ₀ u + lam * φ₁ u) =
          g₀ u ^ (-(n : ℝ)) * Ψ ((ε, lam), u) := by
        dsimp [Ψ, unitSnd]; rw [mem_sphere_zero_iff_norm.mp hu, inv_one, one_smul]
        calc _ = g₀ u ^ (-(n : ℝ)) * 1 + (g₀ u ^ (-(n : ℝ)) * g₀ u ^ (n : ℝ)) *
                (ε * ((1 - lam) * φ₀ u + lam * φ₁ u)) := by rw [hmul, mul_one, one_mul]
          _ = _ := by ring
      rw [hident]; exact mul_pos (Real.rpow_pos_of_pos hg0u _) (hΨ_pos_sph u hu)
    have hgauge_pos : ∀ x ≠ 0, 0 < perturbedGauge n g₀ φ₀ φ₁ lam ε x := fun x hx ↦ by
      rw [hG_eq_gauge ε lam hx (hΨ_pos_ne x hx)]
      exact mul_pos (hg₀_pos_ne x hx) (Real.rpow_pos_of_pos (hΨ_pos_ne x hx) _)
    have hslice_derivs : ∀ (ε' : ℝ) {x : F}, x ≠ 0 → ((ε', lam), x) ∈ W →
        ContDiffAt ℝ 2 (perturbedGauge n g₀ φ₀ φ₁ lam ε') x ∧
        fderiv ℝ (perturbedGauge n g₀ φ₀ φ₁ lam ε') x = d1G ((ε', lam), x) ∧
        fderiv ℝ (fderiv ℝ (perturbedGauge n g₀ φ₀ φ₁ lam ε')) x = d2G ((ε', lam), x) := by
      intro ε' x _ hW_mem
      set p' : P := (ε', lam)
      have hι : ∀ z : F, HasFDerivAt (fun y : F ↦ (p', y)) inrCLM z := fun z ↦
        (hasFDerivAt_const p' z).prodMk (hasFDerivAt_id z)
      have hW_nhds : {z : F | (p', z) ∈ W} ∈ 𝓝 x :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hW_open.mem_nhds hW_mem)
      have heq_loc : perturbedGauge n g₀ φ₀ φ₁ lam ε' =ᶠ[𝓝 x] (fun z ↦ G (p', z)) :=
        eventually_of_mem hW_nhds fun z hz ↦ hG_eq_gauge ε' lam hz.1 hz.2
      have hfd1_loc : ∀ᶠ z in 𝓝 x,
          fderiv ℝ (perturbedGauge n g₀ φ₀ φ₁ lam ε') z = d1G (p', z) := by
        filter_upwards [heq_loc.fderiv (𝕜 := ℝ), hW_nhds] with z hfd_eq hz
        rw [hfd_eq]
        exact (((hG_c2.contDiffAt (hW_open.mem_nhds hz)).differentiableAt
          (by norm_num)).hasFDerivAt.comp z (hι z)).fderiv
      have hd1_has : HasFDerivAt (fun z ↦ d1G (p', z)) (d2G (p', x)) x :=
        precompCLM.hasFDerivAt.comp x ((((hG_c2.contDiffAt (hW_open.mem_nhds hW_mem)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp x (hι x))
      exact ⟨((hG_c2.contDiffAt (hW_open.mem_nhds hW_mem)).comp x
        (contDiff_const.prodMk contDiff_id).contDiffAt).congr_of_eventuallyEq heq_loc,
        hfd1_loc.self_of_nhds, (hd1_has.congr_of_eventuallyEq hfd1_loc).fderiv⟩
    refine ⟨hrad_pos, hgauge_pos, hδ_coerc (perturbedGauge n g₀ φ₀ φ₁ lam ε)
      (fun x hx ↦ (hslice_derivs ε hx ⟨hx, hΨ_pos_ne x hx⟩).1.contDiffWithinAt) ?_⟩
    intro u hu
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0] at hu; simp at hu
    have hO_u : ((ε, lam), u) ∈ O := hprod (mk_mem_prod hpU (hSV' hu))
    obtain ⟨_, hfd1_eps, hfd2_eps⟩ := hslice_derivs ε hu_ne hO_u.1.1
    obtain ⟨_, hfd1_0, hfd2_0⟩ := hslice_derivs 0 hu_ne hO_u.1.2
    have heq_nhds : perturbedGauge n g₀ φ₀ φ₁ lam 0 =ᶠ[𝓝 u] g₀ :=
      eventually_of_mem (isOpen_ne.mem_nhds hu_ne) fun z hz ↦ by
        rw [hG_eq_gauge 0 lam hz (by simp [Ψ])]; simp [G, Ψ]
    have herr_lt : errFun ((ε, lam), u) < δ := hO_u.2
    dsimp [errFun, proj0] at herr_lt
    rw [hG_eq_gauge ε lam hu_ne hO_u.1.1.2, hfd1_eps, hfd2_eps]
    rw [show G ((0, lam), u) = g₀ u by simp [G, Ψ],
      show d1G ((0, lam), u) = fderiv ℝ g₀ u by rw [← hfd1_0, heq_nhds.fderiv_eq],
      show d2G ((0, lam), u) = fderiv ℝ (fderiv ℝ g₀) u by
        rw [← hfd2_0, (heq_nhds.fderiv (𝕜 := ℝ)).fderiv_eq]] at herr_lt
    have h1 := abs_nonneg (G ((ε, lam), u) - g₀ u)
    have h2 := norm_nonneg (d1G ((ε, lam), u) - fderiv ℝ g₀ u)
    have h3 := norm_nonneg (d2G ((ε, lam), u) - fderiv ℝ (fderiv ℝ g₀) u)
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hall0 : ∀ x : F, x = 0 := fun x ↦ by
      by_contra hx; exact hsphere_ne ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩
    exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ ⟨fun u hu ↦ (hsphere_ne ⟨u, hu⟩).elim,
      fun x hx ↦ (hx (hall0 x)).elim, (hasCoerciveHalfSqHessian_def _ _).mpr
        ⟨half_pos hc_pos, fun x hx ↦ (hx (hall0 x)).elim,
          fun u hu ↦ (hsphere_ne ⟨u, hu⟩).elim⟩⟩⟩

end PerturbedGauge

end

end Papers.arxiv_2404_15188
