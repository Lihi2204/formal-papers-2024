module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PoleBoundary

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Asymptotic and Exterior Pole Duality for Thickness

Formalizes the asymptotic and exterior pole bounds toward Proposition 10 of Section 3 (*Dual
approach to $\omega_K$*) of Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and
diameter functions of convex bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* `poleThickness_le_poleAsymptoticInf`: $\varepsilon_K \le \tilde{\varepsilon}_K$.
* `poleAsymptoticInf_le_thickness`: $\tilde{\varepsilon}_K \le \omega_K$.
* `thickness_le_poleDiam_of_not_mem`: $\omega_K \le e_K(O)$ for every $O \notin K$.

## Main declarations

* `Papers.arxiv_2406_12537.poleThickness_le_poleAsymptoticInf`
* `Papers.arxiv_2406_12537.poleAsymptoticInf_le_thickness`
* `Papers.arxiv_2406_12537.thickness_le_poleDiam_of_not_mem`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 472–480):
  - Proposition 10 (lines 472–474): asymptotic and exterior bounds
    (`poleThickness_le_poleAsymptoticInf`, `poleAsymptoticInf_le_thickness`,
    `thickness_le_poleDiam_of_not_mem`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Proposition 10: Asymptotic and exterior pole duality bounds -/

section Proposition10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma unit_smul_norm_pd {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

/-- The infimum $\varepsilon_K$ of $e_K$ over $E$ is at most its cobounded limit inferior
$\tilde{\varepsilon}_K$. -/
theorem poleThickness_le_poleAsymptoticInf [Nontrivial E] (K : ConvexBody E) :
    poleThickness K ≤ poleAsymptoticInf K := by
  have : Filter.NeBot (Bornology.cobounded E) := NormedSpace.cobounded_neBot ℝ E
  rw [poleAsymptoticInf_def]
  refine Filter.le_liminf_of_le ?_ (Filter.Eventually.of_forall fun O : E ↦
    poleThickness_le_poleDiam K O)
  refine ⟨maxDiam K, fun b hb ↦ ?_⟩
  obtain ⟨P, hP⟩ := (Filter.eventually_map.mp hb).exists
  exact hP.trans (poleDiam_le_maxDiam K P)

/-- Moving $O \to \infty$ along a chord realizing the thickness $\omega_K$ shows that
$\tilde{\varepsilon}_K \le \omega_K$. -/
theorem poleAsymptoticInf_le_thickness [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    poleAsymptoticInf K ≤ thickness K := by
  have : Filter.NeBot (Bornology.cobounded E) := NormedSpace.cobounded_neBot ℝ E
  have hω_pos : 0 < thickness K := thickness_pos hK
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne
    (continuousOn_sphere_dirDiam hK)
  have hu₁_eq : dirDiam K u₁ = thickness K := by
    rw [thickness_eq_sInf_dirDiam hK]
    have hbdd : BddBelow (dirDiam K '' sphere (0 : E) 1) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact dirDiam_nonneg K v⟩
    exact le_antisymm (le_csInf (hs_ne.image (dirDiam K)) fun _ ⟨v, hv, h⟩ ↦ h ▸ hmin hv)
      (csInf_le hbdd ⟨u₁, hu₁, rfl⟩)
  have hu₁_norm : ‖u₁‖ = 1 := mem_sphere_zero_iff_norm.mp hu₁
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁_norm
  obtain ⟨A, hA, hB⟩ := exists_chord_eq_dirDiam K hu₁_ne
  let B : E := A + (dirDiam K u₁) • u₁
  have hBA : B - A = (thickness K) • u₁ := by simp [B, hu₁_eq]
  rw [poleAsymptoticInf_def]
  refine le_of_forall_gt fun c hc ↦ ?_
  let c' : ℝ := (c + thickness K) / 2
  have hc'_lt : c' < c := by dsimp only [c']; linarith
  have hc_sub : 0 < c' - thickness K := by dsimp only [c']; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (continuousOn_sphere_dirDiam hK)
    u₁ hu₁ (c' - thickness K) hc_sub
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) (Bornology.cobounded E) (poleDiam K) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun P : E ↦ poleDiam_nonneg K P)⟩
  refine lt_of_le_of_lt (Filter.liminf_le_of_frequently_le ?_ hbdd_below) hc'_lt
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨R, hR⟩ := (Bornology.isBounded_compl_iff.mpr hU).subset_closedBall (0 : E)
  let t : ℝ := max 2 (max ((max R 0 + ‖A‖ + 3 * maxDiam K + 2) / thickness K)
    ((3 * (maxDiam K + 1)) / (δ * thickness K) + 2))
  have ht_ge2 : 2 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  let O : E := (1 - t) • A + t • B
  have hO_eq : O = A + (t * thickness K) • u₁ := by
    calc O = A + t • (B - A) := by dsimp only [O]; module
      _ = A + t • ((thickness K) • u₁) := by rw [hBA]
      _ = A + (t * thickness K) • u₁ := by rw [smul_smul]
  have hO_norm : R < ‖O‖ := by
    have h1 : t * thickness K ≤ ‖A‖ + ‖O‖ := by
      calc t * thickness K = ‖(t * thickness K) • u₁‖ := by
            rw [norm_smul, hu₁_norm, mul_one, Real.norm_of_nonneg (by positivity)]
        _ = ‖O - A‖ := by rw [hO_eq, add_sub_cancel_left]
        _ ≤ ‖O‖ + ‖A‖ := norm_sub_le O A
        _ = ‖A‖ + ‖O‖ := add_comm _ _
    have h2 : (max R 0 + ‖A‖ + 3 * maxDiam K + 2) / thickness K ≤ t :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 : max R 0 + ‖A‖ + 3 * maxDiam K + 2 ≤ t * thickness K := (div_le_iff₀ hω_pos).mp h2
    linarith [le_max_left R 0, maxDiam_nonneg K]
  have hO_memU : O ∈ U := by
    by_contra hnot
    linarith [mem_closedBall_zero_iff.mp (hR hnot)]
  have hO_notK : O ∉ (K : Set E) := by
    intro hOK
    have h1 : t * thickness K ≤ maxDiam K := by
      calc t * thickness K = ‖(t * thickness K) • u₁‖ := by
            rw [norm_smul, hu₁_norm, mul_one, Real.norm_of_nonneg (by positivity)]
        _ = dist O A := by rw [dist_eq_norm, hO_eq, add_sub_cancel_left]
        _ ≤ maxDiam K := by
          rw [maxDiam_def]
          exact Metric.dist_le_diam_of_mem K.isBounded hOK hA
    have h2 : (max R 0 + ‖A‖ + 3 * maxDiam K + 2) / thickness K ≤ t :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 : max R 0 + ‖A‖ + 3 * maxDiam K + 2 ≤ t * thickness K := (div_le_iff₀ hω_pos).mp h2
    linarith [le_max_right R 0, norm_nonneg A, maxDiam_nonneg K]
  refine ⟨O, hO_memU, ?_⟩
  rw [poleDiam_def]
  refine csSup_le ⟨‖A - B‖, A, hA, B, hB, ⟨t, rfl⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, ⟨s, hs⟩, rfl⟩
  have hxy : x ≠ y := by
    intro heq
    subst heq
    have : O = x := by rw [hs]; module
    exact hO_notK (this ▸ hx)
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hs
    exact hO_notK (hs ▸ hx)
  let w : E := O - x
  have hw_eq : w = s • (y - x) := by dsimp only [w]; rw [hs]; module
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    exact smul_ne_zero hs0 (sub_ne_zero.mpr (Ne.symm hxy))
  let v : E := ‖w‖⁻¹ • w
  have hv_sph : v ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr (unit_smul_norm_pd hw_ne)
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hAx_le : ‖A - x‖ ≤ maxDiam K := by
    rw [← dist_eq_norm, maxDiam_def]
    exact Metric.dist_le_diam_of_mem K.isBounded hA hx
  let α : ℝ := t * thickness K
  have hα_pos : 0 < α := mul_pos ht_pos hω_pos
  have hw_sub_α : w - α • u₁ = A - x := by
    dsimp only [w, α]
    rw [hO_eq]
    abel
  have hα_sub_w : |α - ‖w‖| ≤ maxDiam K := by
    have h1 := abs_norm_sub_norm_le (α • u₁) w
    rw [norm_smul, hu₁_norm, mul_one, Real.norm_of_nonneg hα_pos.le,
      norm_sub_rev (α • u₁) w, hw_sub_α] at h1
    exact h1.trans hAx_le
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hv_close : dist v u₁ < δ := by
    rw [dist_eq_norm]
    have hrew : v - u₁ = ‖w‖⁻¹ • ((w - α • u₁) + (α - ‖w‖) • u₁) := by
      have hvec : (w - α • u₁) + (α - ‖w‖) • u₁ = w - ‖w‖ • u₁ := by module
      rw [hvec]
      calc v - u₁ = ‖w‖⁻¹ • w - ‖w‖⁻¹ • (‖w‖ • u₁) := by
            dsimp only [v]
            rw [smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
        _ = ‖w‖⁻¹ • (w - ‖w‖ • u₁) := (smul_sub _ _ _).symm
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
    have hnum : ‖(w - α • u₁) + (α - ‖w‖) • u₁‖ ≤ 2 * maxDiam K := by
      calc ‖(w - α • u₁) + (α - ‖w‖) • u₁‖
          ≤ ‖w - α • u₁‖ + ‖(α - ‖w‖) • u₁‖ := norm_add_le _ _
        _ = ‖A - x‖ + |α - ‖w‖| * ‖u₁‖ := by rw [hw_sub_α, norm_smul, Real.norm_eq_abs]
        _ ≤ maxDiam K + maxDiam K * 1 := by
              rw [hu₁_norm]
              linarith [abs_nonneg (α - ‖w‖)]
        _ = 2 * maxDiam K := by ring
    have hw_lower : α - maxDiam K ≤ ‖w‖ := by
      have h1 := (abs_le.mp hα_sub_w).2
      simp only [sub_eq_add_neg] at h1 ⊢
      linarith
    have h2 : (3 * (maxDiam K + 1)) / (δ * thickness K) + 2 ≤ t :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h3 : 3 * (maxDiam K + 1) ≤ (t - 2) * (δ * thickness K) := by
      have := (div_le_iff₀ (mul_pos hδ_pos hω_pos)).mp (by linarith :
        (3 * (maxDiam K + 1)) / (δ * thickness K) ≤ t - 2)
      linarith
    have h4 : (t - 2) * (δ * thickness K) < δ * α := by
      dsimp only [α]
      nlinarith [mul_pos hδ_pos hω_pos]
    have hα_big : 3 * (maxDiam K + 1) < δ * α := lt_of_le_of_lt h3 h4
    have h2' : (max R 0 + ‖A‖ + 3 * maxDiam K + 2) / thickness K ≤ t :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3' : max R 0 + ‖A‖ + 3 * maxDiam K + 2 ≤ t * thickness K := (div_le_iff₀ hω_pos).mp h2'
    have hα_ge : 3 * maxDiam K + 2 ≤ α := by
      dsimp only [α]
      linarith [le_max_right R 0, norm_nonneg A]
    have hdenom : 0 < α - maxDiam K := by
      simp only [sub_eq_add_neg] at hα_ge ⊢
      linarith [maxDiam_nonneg K]
    rw [inv_mul_lt_iff₀ hw_pos]
    have hstep1 : 2 * maxDiam K < δ * (α - maxDiam K) := by
      by_cases hδ1 : δ ≤ 1
      · have hprod : δ * maxDiam K ≤ maxDiam K :=
          mul_le_of_le_one_left (maxDiam_nonneg K) hδ1
        have hdist : δ * (α - maxDiam K) = δ * α - δ * maxDiam K := mul_sub _ _ _
        simp only [sub_eq_add_neg] at hdist ⊢
        linarith
      · push Not at hδ1
        have hprod : α - maxDiam K < δ * (α - maxDiam K) := by
          simpa using mul_lt_mul_of_pos_right hδ1 hdenom
        simp only [sub_eq_add_neg] at hα_ge hprod ⊢
        linarith
    have hprod2 : δ * (α - maxDiam K) ≤ δ * ‖w‖ :=
      mul_le_mul_of_nonneg_left hw_lower hδ_pos.le
    linarith
  have hdir_lt : dirDiam K v < c' := by
    have hd := hδ v hv_sph hv_close
    rw [Real.dist_eq, hu₁_eq, abs_lt] at hd
    linarith
  have hxy_le_dir : ‖x - y‖ ≤ dirDiam K v := by
    rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
    · have hx_eq : x = y + ‖x - y‖ • v := by
        have hw_norm : ‖w‖ = (-s) * ‖x - y‖ := by
          rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_neg hs_neg, norm_sub_rev]
        dsimp only [v]
        rw [hw_norm, hw_eq, smul_smul, smul_smul]
        have h1 : ‖x - y‖ * ((-s * ‖x - y‖)⁻¹ * s) = -1 := by
          have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          field_simp [hxy_pos.ne', hs_neg.ne]
        rw [← mul_assoc] at h1
        rw [h1, neg_one_smul]
        abel_nf
      exact le_dirDiam_of_mem hv_ne (norm_nonneg _) hy (hx_eq ▸ hx)
    · have hy_eq : y = x + ‖y - x‖ • v := by
        have hw_norm : ‖w‖ = s * ‖y - x‖ := by
          rw [hw_eq, norm_smul, Real.norm_of_nonneg hs_pos.le]
        dsimp only [v]
        rw [hw_norm, hw_eq, smul_smul, smul_smul]
        have h1 : ‖y - x‖ * ((s * ‖y - x‖)⁻¹ * s) = 1 := by
          have hxy_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
          field_simp [hxy_pos.ne', hs_pos.ne']
        rw [← mul_assoc] at h1
        rw [h1, one_smul]
        abel_nf
      rw [norm_sub_rev]
      exact le_dirDiam_of_mem hv_ne (norm_nonneg _) hx (hy_eq ▸ hy)
  exact hxy_le_dir.trans hdir_lt.le

/-- For every point $O \notin K$, the pole diameter $e_K(O)$ is at least the thickness
$\omega_K$. -/
theorem thickness_le_poleDiam_of_not_mem [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) {O : E} (hO : O ∉ (K : Set E)) :
    thickness K ≤ poleDiam K O := by
  let C : Set E := (fun x ↦ x - O) '' (K : Set E)
  have hC_ne : C.Nonempty := K.nonempty.image _
  have hC_comp : IsCompact C := K.isCompact.image (continuous_id.sub continuous_const)
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, K.convex hx₁ hx₂ ha hb hab, ?_⟩
    calc a • x₁ + b • x₂ - O = a • x₁ + b • x₂ - (a + b) • O := by rw [hab, one_smul]
      _ = a • (x₁ - O) + b • (x₂ - O) := by module
  have h0_notC : (0 : E) ∉ C := by
    rintro ⟨x, hx, hx0⟩
    exact hO (sub_eq_zero.mp hx0 ▸ hx)
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp.isComplete hC_conv (0 : E)
  have hx₀_inner : ∀ z ∈ C, inner ℝ ((0 : E) - x₀) (z - x₀) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_conv hx₀_mem).mp hx₀_eq
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ h0_notC (h0 ▸ hx₀_mem)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  let e₀ : E := ‖x₀‖⁻¹ • x₀
  have he₀_norm : ‖e₀‖ = 1 := unit_smul_norm_pd hx₀_ne
  have he₀_sep : ∀ z ∈ C, ‖x₀‖ ≤ inner ℝ z e₀ := by
    intro z hz
    have h1 := hx₀_inner z hz
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm] at h1
    have h2 : ‖x₀‖ ^ 2 ≤ inner ℝ z x₀ := by linarith
    dsimp only [e₀]
    rw [real_inner_smul_right, le_inv_mul_iff₀ hx₀_pos]
    nlinarith
  let M : ℝ := maxDiam K + ‖x₀‖ + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [maxDiam_nonneg K, hx₀_pos]
  have hM_bound : ∀ z ∈ C, ‖z‖ ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := hx₀_mem
    dsimp only at hy₀_eq
    have h1 : ‖x - O‖ ≤ ‖x - y₀‖ + ‖y₀ - O‖ := by
      have := norm_sub_le (x - y₀) (O - y₀)
      rw [show (x - y₀) - (O - y₀) = x - O by abel, norm_sub_rev O y₀] at this
      linarith
    have h2 : ‖x - y₀‖ ≤ maxDiam K := by
      rw [← dist_eq_norm, maxDiam_def]
      exact Metric.dist_le_diam_of_mem K.isBounded hx hy₀
    rw [hy₀_eq] at h1
    dsimp only [M]
    linarith
  refine le_of_forall_sub_le fun ε hε ↦ ?_
  let ε' : ℝ := ε / (2 * M ^ 2)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hex_max : ∀ u : E, ∃ p ∈ C, ∀ z ∈ C,
      inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ p u - ε' * ‖p‖ ^ 2 := by
    intro u
    have hcont : Continuous (fun z : E ↦ inner ℝ z u - ε' * ‖z‖ ^ 2) :=
      (continuous_id.inner continuous_const).sub (continuous_const.mul (continuous_norm.pow 2))
    obtain ⟨p, hp_mem, hp_max⟩ := hC_comp.exists_isMaxOn hC_ne hcont.continuousOn
    exact ⟨p, hp_mem, fun z hz ↦ hp_max hz⟩
  choose p hp_mem hp_max using hex_max
  have hp_unique : ∀ u : E, ∀ z₁ ∈ C, ∀ z₂ ∈ C,
      (∀ z ∈ C, inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ z₁ u - ε' * ‖z₁‖ ^ 2) →
      (∀ z ∈ C, inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ z₂ u - ε' * ‖z₂‖ ^ 2) →
      z₁ = z₂ := by
    intro u z₁ hz₁ z₂ hz₂ h1 h2
    let m : E := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
    have hm_mem : m ∈ C := hC_conv hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
    have hmid_le := h1 m hm_mem
    have h12 : inner ℝ z₁ u - ε' * ‖z₁‖ ^ 2 = inner ℝ z₂ u - ε' * ‖z₂‖ ^ 2 :=
      le_antisymm (h2 z₁ hz₁) (h1 z₂ hz₂)
    have hpara : ‖z₁ + z₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 = 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    have hm_norm : ‖m‖ ^ 2 = (1 / 4 : ℝ) * ‖z₁ + z₂‖ ^ 2 := by
      have : m = (1 / 2 : ℝ) • (z₁ + z₂) := by dsimp only [m]; module
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    have hm_inner : inner ℝ m u = (1 / 2 : ℝ) * (inner ℝ z₁ u + inner ℝ z₂ u) := by
      dsimp only [m]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    have hsq_le : ε' * ‖z₁ - z₂‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖z₁ - z₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hε'
    have hnorm_eq0 : ‖z₁ - z₂‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (z₁ - z₂)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq0)
  have hp_cont : Continuous p := by
    rw [continuous_iff_seqContinuous]
    intro useq u hu_lim
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨η, hη_pos, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨zstar, hzstar_mem, ψ, hψ_mono, hz_lim⟩ :=
      hC_comp.tendsto_subseq (fun k ↦ hp_mem (useq (φ k)))
    have hsub_u : Tendsto (fun j ↦ useq (φ (ψ j))) atTop (nhds u) :=
      hu_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hzstar_max : ∀ z ∈ C,
        inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ zstar u - ε' * ‖zstar‖ ^ 2 := by
      intro z hz
      have hlhs : Tendsto (fun j ↦ inner ℝ z (useq (φ (ψ j))) - ε' * ‖z‖ ^ 2) atTop
          (nhds (inner ℝ z u - ε' * ‖z‖ ^ 2)) :=
        (tendsto_const_nhds.inner hsub_u).sub tendsto_const_nhds
      have hrhs : Tendsto (fun j ↦ inner ℝ (p (useq (φ (ψ j)))) (useq (φ (ψ j))) -
          ε' * ‖p (useq (φ (ψ j)))‖ ^ 2) atTop
          (nhds (inner ℝ zstar u - ε' * ‖zstar‖ ^ 2)) :=
        (hz_lim.inner hsub_u).sub (tendsto_const_nhds.mul (hz_lim.norm.pow 2))
      exact le_of_tendsto_of_tendsto hlhs hrhs
        (Filter.Eventually.of_forall fun j ↦ hp_max (useq (φ (ψ j))) z hz)
    have heq_z : zstar = p u :=
      hp_unique u zstar hzstar_mem (p u) (hp_mem u) hzstar_max (hp_max u)
    rw [heq_z] at hz_lim
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hz_lim) η hη_pos)
    have h1 := hJ J le_rfl
    have h2 := hφ_ge (ψ J)
    dsimp only [Function.comp] at h1 h2
    linarith
  let m : ℕ := Module.finrank ℝ E - 1
  have hm_succ : m + 1 = Module.finrank ℝ E :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := E)))
  let Vperp : Submodule ℝ E := (Submodule.span ℝ {e₀})ᗮ
  have hV_fin : Module.finrank ℝ Vperp = m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e₀})
    have hspan1 : Module.finrank ℝ (Submodule.span ℝ ({e₀} : Set E)) = 1 :=
      finrank_span_singleton (fun h0 ↦ by simp [h0] at he₀_norm)
    dsimp only [Vperp, m]
    omega
  let bV : OrthonormalBasis (Fin m) ℝ Vperp :=
    (stdOrthonormalBasis ℝ Vperp).reindex (finCongr hV_fin)
  have hex_u : ∃ u ∈ sphere (0 : E) 1, ∀ i : Fin m,
      inner ℝ (‖p u‖⁻¹ • p u - ‖p (-u)‖⁻¹ • p (-u)) (bV i : E) = 0 := by
    by_contra hno
    push Not at hno
    let emb : EuclideanSpace ℝ (Fin (m + 1)) → E := fun s ↦
      (∑ i : Fin m, s (Fin.castSucc i) • (bV i : E)) + s (Fin.last m) • e₀
    have hcoord_cont : ∀ j : Fin (m + 1),
        Continuous (fun s : EuclideanSpace ℝ (Fin (m + 1)) ↦ s j) := fun j ↦
      (continuous_apply j).comp
        (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toContinuousLinearEquiv.continuous
    have hemb_cont : Continuous emb := by
      have hsum_cont : Continuous (fun s : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∑ i : Fin m, s (Fin.castSucc i) • (bV i : E)) := by
        classical
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((hcoord_cont (Fin.castSucc a)).smul continuous_const).add ih
      exact hsum_cont.add ((hcoord_cont (Fin.last m)).smul continuous_const)
    have hemb_neg : ∀ s, emb (-s) = -emb s := by
      intro s
      dsimp only [emb]
      simp [Finset.sum_neg_distrib, neg_smul, add_comm]
    have hemb_norm : ∀ s : EuclideanSpace ℝ (Fin (m + 1)), ‖emb s‖ = ‖s‖ := by
      intro s
      have horth_each : ∀ i : Fin m, inner ℝ (bV i : E) e₀ = 0 := by
        intro i
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bV i).2
      have horth_sum : inner ℝ (∑ i : Fin m, s (Fin.castSucc i) • (bV i : E))
          (s (Fin.last m) • e₀) = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_left, real_inner_smul_right, horth_each i, mul_zero, mul_zero]
      have hsq : ‖emb s‖ ^ 2 = ‖s‖ ^ 2 := by
        dsimp only [emb]
        rw [norm_add_sq_real, horth_sum, mul_zero, add_zero, norm_smul, he₀_norm, mul_one,
          Real.norm_eq_abs, sq_abs]
        have hsum_sq : ∀ F : Finset (Fin m),
            ‖∑ i ∈ F, s (Fin.castSucc i) • (bV i : E)‖ ^ 2 =
              ∑ i ∈ F, (s (Fin.castSucc i)) ^ 2 := by
          intro F
          classical
          induction F using Finset.induction_on with
          | empty => simp
          | insert a F ha ih =>
            have horth_a : inner ℝ (s (Fin.castSucc a) • (bV a : E))
                (∑ i ∈ F, s (Fin.castSucc i) • (bV i : E)) = 0 := by
              rw [inner_sum]
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
              rw [real_inner_smul_left, real_inner_smul_right]
              have hb_orth : inner ℝ (bV a : E) (bV i : E) = 0 :=
                bV.orthonormal.2 hne
              rw [hb_orth, mul_zero, mul_zero]
            rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, horth_a, mul_zero,
              add_zero, norm_smul, show ‖(bV a : E)‖ = 1 from bV.orthonormal.1 a, mul_one,
              Real.norm_eq_abs, sq_abs, ih]
        rw [hsum_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (emb s), norm_nonneg s]
    let g : AntipodalSphere (m + 1) → EuclideanSpace ℝ (Fin m) := fun s ↦
      WithLp.toLp 2 fun i : Fin m ↦
        inner ℝ (‖p (emb s.1)‖⁻¹ • p (emb s.1) - ‖p (-emb s.1)‖⁻¹ • p (-emb s.1)) (bV i : E)
    have hg_cont : Continuous g := by
      have hp1 : Continuous
          (fun s : AntipodalSphere (m + 1) ↦ ‖p (emb s.1)‖⁻¹ • p (emb s.1)) := by
        refine Continuous.smul ?_ (hp_cont.comp (hemb_cont.comp continuous_subtype_val))
        refine Continuous.inv₀
          (hp_cont.comp (hemb_cont.comp continuous_subtype_val)).norm fun s ↦ ?_
        have h2 := le_trans (he₀_sep _ (hp_mem (emb s.1)))
          (real_inner_le_norm (p (emb s.1)) e₀)
        rw [he₀_norm, mul_one] at h2
        linarith
      have hp2 : Continuous (fun s : AntipodalSphere (m + 1) ↦
          ‖p (-emb s.1)‖⁻¹ • p (-emb s.1)) := by
        refine Continuous.smul ?_
          (hp_cont.comp (hemb_cont.comp continuous_subtype_val).neg)
        refine Continuous.inv₀
          (hp_cont.comp (hemb_cont.comp continuous_subtype_val).neg).norm fun s ↦ ?_
        have h2 := le_trans (he₀_sep _ (hp_mem (-emb s.1)))
          (real_inner_le_norm (p (-emb s.1)) e₀)
        rw [he₀_norm, mul_one] at h2
        linarith
      have hcoord : ∀ i : Fin m, Continuous (fun s : AntipodalSphere (m + 1) ↦ g s i) :=
        fun i ↦ (hp1.sub hp2).inner continuous_const
      exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi hcoord)
    have hg_ne : ∀ s : AntipodalSphere (m + 1), g s ≠ 0 := by
      intro s h0
      have hs_sph : emb s.1 ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, hemb_norm]
        exact mem_sphere_zero_iff_norm.mp s.2
      obtain ⟨i, hi_ne⟩ := hno (emb s.1) hs_sph
      refine hi_ne ?_
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h0
      simp only [g] at hi
      exact hi
    let f : AntipodalSphere (m + 1) → AntipodalSphere m := fun s ↦
      ⟨‖g s‖⁻¹ • g s, mem_sphere_zero_iff_norm.mpr (unit_smul_norm_pd (hg_ne s))⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk
        ((hg_cont.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hg_ne s)).smul hg_cont) _
    have hf_anti : ∀ (γ : Multiplicative (ZMod 2)) (s : AntipodalSphere (m + 1)),
        f (γ • s) = γ • f s := by
      intro γ s
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective γ
      match a with
      | 0 =>
        change f ((1 : Multiplicative (ZMod 2)) • s) = (1 : Multiplicative (ZMod 2)) • f s
        rw [one_smul, one_smul]
      | 1 =>
        apply Subtype.ext
        have hs_neg : ((Multiplicative.ofAdd (1 : ZMod 2)) • s).1 = -s.1 := by simp
        have hneg_g : g ((Multiplicative.ofAdd (1 : ZMod 2)) • s) = -g s := by
          ext i
          simp only [g, hs_neg, hemb_neg, neg_neg]
          change inner ℝ (‖p (-emb s.1)‖⁻¹ • p (-emb s.1) - ‖p (emb s.1)‖⁻¹ • p (emb s.1))
            (bV i : E) = -(inner ℝ (‖p (emb s.1)‖⁻¹ • p (emb s.1) -
            ‖p (-emb s.1)‖⁻¹ • p (-emb s.1)) (bV i : E))
          rw [inner_sub_left, inner_sub_left]
          ring
        have hfs_neg : ((Multiplicative.ofAdd (1 : ZMod 2)) • f s).1 = -(f s).1 := by simp
        change ‖g ((Multiplicative.ofAdd (1 : ZMod 2)) • s)‖⁻¹ •
            g ((Multiplicative.ofAdd (1 : ZMod 2)) • s) =
            ((Multiplicative.ofAdd (1 : ZMod 2)) • f s).1
        rw [hneg_g, norm_neg, smul_neg, hfs_neg]
    exact no_antipodal_map_sphere_succ m f hf_cont hf_anti
  obtain ⟨u, hu_sph, hu_orth⟩ := hex_u
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  let a₁ : E := ‖p u‖⁻¹ • p u
  let a₂ : E := ‖p (-u)‖⁻¹ • p (-u)
  have hp1_pos : 0 < ‖p u‖ := by
    have := le_trans (he₀_sep _ (hp_mem u)) (real_inner_le_norm (p u) e₀)
    rw [he₀_norm, mul_one] at this
    linarith
  have hp2_pos : 0 < ‖p (-u)‖ := by
    have := le_trans (he₀_sep _ (hp_mem (-u))) (real_inner_le_norm (p (-u)) e₀)
    rw [he₀_norm, mul_one] at this
    linarith
  have ha1_norm : ‖a₁‖ = 1 := unit_smul_norm_pd (norm_pos_iff.mp hp1_pos)
  have ha2_norm : ‖a₂‖ = 1 := unit_smul_norm_pd (norm_pos_iff.mp hp2_pos)
  have ha_eq : a₁ = a₂ := by
    have hdiff_perp : ∀ w ∈ Vperp, inner ℝ (a₁ - a₂) w = 0 := by
      intro w hw
      have hw_eq : w = ∑ i : Fin m, inner ℝ w (bV i : E) • (bV i : E) := by
        have := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul,
          OrthonormalBasis.repr_apply_apply, real_inner_comm] at this
        exact this.symm
      rw [hw_eq, inner_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_right, hu_orth i, mul_zero]
    have hproj1 : a₁ - (inner ℝ a₁ e₀) • e₀ ∈ Vperp := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
      ring
    have hproj2 : a₂ - (inner ℝ a₂ e₀) • e₀ ∈ Vperp := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
      ring
    have hproj_eq : a₁ - (inner ℝ a₁ e₀) • e₀ = a₂ - (inner ℝ a₂ e₀) • e₀ := by
      have hmem_v : (a₁ - (inner ℝ a₁ e₀) • e₀) - (a₂ - (inner ℝ a₂ e₀) • e₀) ∈ Vperp :=
        Vperp.sub_mem hproj1 hproj2
      have h0 := hdiff_perp _ hmem_v
      have hinner_e₀ : inner ℝ ((inner ℝ a₁ e₀ - inner ℝ a₂ e₀) • e₀)
          ((a₁ - (inner ℝ a₁ e₀) • e₀) - (a₂ - (inner ℝ a₂ e₀) • e₀)) = 0 := by
        rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem_v,
          mul_zero]
      have hself : inner ℝ ((a₁ - (inner ℝ a₁ e₀) • e₀) - (a₂ - (inner ℝ a₂ e₀) • e₀))
          ((a₁ - (inner ℝ a₁ e₀) • e₀) - (a₂ - (inner ℝ a₂ e₀) • e₀)) = 0 := by
        have hrew : (a₁ - (inner ℝ a₁ e₀) • e₀) - (a₂ - (inner ℝ a₂ e₀) • e₀) =
            (a₁ - a₂) - (inner ℝ a₁ e₀ - inner ℝ a₂ e₀) • e₀ := by module
        have hsub0 : inner ℝ (a₁ - a₂)
            ((a₁ - a₂) - (inner ℝ a₁ e₀ - inner ℝ a₂ e₀) • e₀) = 0 := by
          rw [← hrew]
          exact h0
        rw [hrew] at hinner_e₀
        rw [hrew, inner_sub_left]
        linarith [hsub0, hinner_e₀]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
    have hpyth1 : ‖a₁ - (inner ℝ a₁ e₀) • e₀‖ ^ 2 + (inner ℝ a₁ e₀) ^ 2 = 1 := by
      have horth : inner ℝ (a₁ - (inner ℝ a₁ e₀) • e₀) ((inner ℝ a₁ e₀) • e₀) = 0 := by
        rw [real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hproj1, mul_zero]
      have hsum : (a₁ - (inner ℝ a₁ e₀) • e₀) + (inner ℝ a₁ e₀) • e₀ = a₁ := sub_add_cancel _ _
      have := norm_add_sq_real (a₁ - (inner ℝ a₁ e₀) • e₀) ((inner ℝ a₁ e₀) • e₀)
      rw [hsum, ha1_norm, horth, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs] at this
      linarith
    have hpyth2 : ‖a₂ - (inner ℝ a₂ e₀) • e₀‖ ^ 2 + (inner ℝ a₂ e₀) ^ 2 = 1 := by
      have horth : inner ℝ (a₂ - (inner ℝ a₂ e₀) • e₀) ((inner ℝ a₂ e₀) • e₀) = 0 := by
        rw [real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hproj2, mul_zero]
      have hsum : (a₂ - (inner ℝ a₂ e₀) • e₀) + (inner ℝ a₂ e₀) • e₀ = a₂ := sub_add_cancel _ _
      have := norm_add_sq_real (a₂ - (inner ℝ a₂ e₀) • e₀) ((inner ℝ a₂ e₀) • e₀)
      rw [hsum, ha2_norm, horth, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs] at this
      linarith
    have hc1_pos : 0 < inner ℝ a₁ e₀ := by
      dsimp only [a₁]
      rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hp1_pos) (lt_of_lt_of_le hx₀_pos (he₀_sep _ (hp_mem u)))
    have hc2_pos : 0 < inner ℝ a₂ e₀ := by
      dsimp only [a₂]
      rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hp2_pos) (lt_of_lt_of_le hx₀_pos (he₀_sep _ (hp_mem (-u))))
    have hsq_c : (inner ℝ a₁ e₀) ^ 2 = (inner ℝ a₂ e₀) ^ 2 := by
      rw [hproj_eq] at hpyth1
      linarith
    have hc_eq : inner ℝ a₁ e₀ = inner ℝ a₂ e₀ := by nlinarith
    calc a₁ = (a₁ - (inner ℝ a₁ e₀) • e₀) + (inner ℝ a₁ e₀) • e₀ := (sub_add_cancel _ _).symm
      _ = (a₂ - (inner ℝ a₂ e₀) • e₀) + (inner ℝ a₂ e₀) • e₀ := by rw [hproj_eq, hc_eq]
      _ = a₂ := sub_add_cancel _ _
  have hwid_pos : thickness K - ε ≤ inner ℝ (p u - p (-u)) u := by
    have hs1 : K.innerSupportFun u ≤ inner ℝ (p u) u + inner ℝ O u + ε' * M ^ 2 := by
      rw [K.innerSupportFun_def]
      refine csSup_le (K.nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hmem_z : x - O ∈ C := ⟨x, hx, rfl⟩
      have hm1 := hp_max u (x - O) hmem_z
      have hnorm_z : ‖x - O‖ ≤ M := hM_bound (x - O) hmem_z
      have hsq_z : ‖x - O‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (x - O)]
      rw [inner_sub_left] at hm1
      nlinarith [norm_nonneg (p u)]
    have hs2 : K.innerSupportFun (-u) ≤ inner ℝ (p (-u)) (-u) + inner ℝ O (-u) + ε' * M ^ 2 := by
      rw [K.innerSupportFun_def]
      refine csSup_le (K.nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hmem_z : x - O ∈ C := ⟨x, hx, rfl⟩
      have hm2 := hp_max (-u) (x - O) hmem_z
      have hnorm_z : ‖x - O‖ ≤ M := hM_bound (x - O) hmem_z
      have hsq_z : ‖x - O‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (x - O)]
      rw [inner_sub_left] at hm2
      nlinarith [norm_nonneg (p (-u))]
    have hdir : thickness K ≤ K.innerSupportFun u + K.innerSupportFun (-u) := by
      rw [← K.innerWidth_def, ← dirWidth_def]
      exact thickness_le_dirWidth K hu_sph
    rw [inner_sub_left]
    rw [inner_neg_right, inner_neg_right] at hs2
    have hM_pos : 0 < M := by dsimp only [M]; linarith [maxDiam_nonneg K, hx₀_pos]
    have h2ε : 2 * (ε' * M ^ 2) = ε := by
      dsimp only [ε']
      field_simp [hM_pos.ne']
    linarith
  obtain ⟨x₁, hx₁K, hx₁_eq⟩ := hp_mem u
  obtain ⟨x₂, hx₂K, hx₂_eq⟩ := hp_mem (-u)
  have ha1_mul : ‖p u‖ • a₁ = p u := by
    dsimp only [a₁]
    rw [smul_smul, mul_inv_cancel₀ hp1_pos.ne', one_smul]
  have ha2_mul : ‖p (-u)‖ • a₂ = p (-u) := by
    dsimp only [a₂]
    rw [smul_smul, mul_inv_cancel₀ hp2_pos.ne', one_smul]
  have hp_rel : ‖p (-u)‖ • p u = ‖p u‖ • p (-u) := by
    calc ‖p (-u)‖ • p u = ‖p (-u)‖ • (‖p u‖ • a₁) := by rw [ha1_mul]
      _ = ‖p u‖ • (‖p (-u)‖ • a₂) := by rw [ha_eq]; module
      _ = ‖p u‖ • p (-u) := by rw [ha2_mul]
  by_cases hε_big : thickness K ≤ ε
  · exact (sub_nonpos.mpr hε_big).trans (poleDiam_nonneg K O)
  · push Not at hε_big
    have hnorm_ne' : ‖p (-u)‖ - ‖p u‖ ≠ 0 := by
      intro h0
      have hneq : ‖p (-u)‖ = ‖p u‖ := sub_eq_zero.mp h0
      have hpu_eq : p u = p (-u) := by
        calc p u = ‖p u‖ • a₁ := ha1_mul.symm
          _ = ‖p (-u)‖ • a₂ := by rw [← hneq, ha_eq]
          _ = p (-u) := ha2_mul
      have hwid2 : thickness K - ε ≤ ‖p u - p (-u)‖ :=
        hwid_pos.trans ((real_inner_le_norm _ _).trans_eq (by rw [hu_norm, mul_one]))
      rw [hpu_eq, sub_self, norm_zero] at hwid2
      linarith
    let s : ℝ := -‖p u‖ / (‖p (-u)‖ - ‖p u‖)
    have hO_line : O = (1 - s) • x₁ + s • x₂ := by
      have h1s : 1 - s = ‖p (-u)‖ / (‖p (-u)‖ - ‖p u‖) := by
        dsimp only [s]; field_simp [hnorm_ne']; ring
      have hx₁ : x₁ = p u + O := sub_eq_iff_eq_add.mp hx₁_eq
      have hx₂ : x₂ = p (-u) + O := sub_eq_iff_eq_add.mp hx₂_eq
      rw [h1s, hx₁, hx₂]
      dsimp only [s]
      have hsum1 : (‖p (-u)‖ / (‖p (-u)‖ - ‖p u‖)) + (-‖p u‖ / (‖p (-u)‖ - ‖p u‖)) = 1 := by
        field_simp [hnorm_ne']; ring
      symm
      calc (‖p (-u)‖ / (‖p (-u)‖ - ‖p u‖)) • (p u + O) +
            (-‖p u‖ / (‖p (-u)‖ - ‖p u‖)) • (p (-u) + O)
          = (‖p (-u)‖ - ‖p u‖)⁻¹ • (‖p (-u)‖ • p u - ‖p u‖ • p (-u)) +
              ((‖p (-u)‖ / (‖p (-u)‖ - ‖p u‖)) + (-‖p u‖ / (‖p (-u)‖ - ‖p u‖))) • O := by
            rw [div_eq_inv_mul, div_eq_inv_mul]
            module
        _ = O := by rw [hp_rel, sub_self, smul_zero, zero_add, hsum1, one_smul]
    have hdiff_x : x₁ - x₂ = p u - p (-u) := by
      rw [sub_eq_iff_eq_add.mp hx₁_eq, sub_eq_iff_eq_add.mp hx₂_eq]
      abel
    have hlen_ge : thickness K - ε ≤ ‖x₁ - x₂‖ := by
      rw [hdiff_x]
      exact hwid_pos.trans ((real_inner_le_norm _ _).trans_eq (by rw [hu_norm, mul_one]))
    exact hlen_ge.trans (le_poleDiam_of_mem K hx₁K hx₂K hO_line)

end Proposition10

end Papers.arxiv_2406_12537
