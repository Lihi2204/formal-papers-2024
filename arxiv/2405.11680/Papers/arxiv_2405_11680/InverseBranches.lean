module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_11680/README.md. -/

public import Papers.arxiv_2405_11680.FixedPointBranches

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unforced Inverse Map, Auxiliary Contractions, and Backward Limits (`arXiv:2405.11680v1`)

This module formalizes the inverse map $f_\beta^{-1}(y) = \tan((y - \beta)/\alpha)$, the
autonomous upper-branch and repeller-branch modulus contractions $\varphi$ and $\psi$, and the
backward iteration limits $(f_\beta^{-1})^n(y) \to r_\beta$ on $[-x^*, x^*]$ from Appendix A of
Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `fiberInv`: $f_\beta^{-1}(y) = \tan\bigl(\frac{y - \beta}{\alpha}\bigr)$ on the range
  $(\beta - \alpha\pi/2, \beta + \alpha\pi/2)$.
* `fiberInv_unforcedMap`, `unforcedMap_fiberInv`, `strictMonoOn_fiberInv`,
  `strictAnti_fiberInv_beta`, `continuousOn_fiberInv`: inversion, monotonicity, and joint
  continuity of $f_\beta^{-1}$.
* `auxPhi_step_bound`: $\varphi$-modulus bound $f_\beta(v) - f_\beta(u) \le \varphi(v - u)$ for
  $x^* \le u \le v$.
* `auxPsi`, `auxPsi_zero`, `strictMonoOn_auxPsi`, `auxPsi_step_bound`,
  `tendsto_iterate_auxPsi_zero`: auxiliary contraction $\psi(y) = x^* - f_{-\beta^*}^{-1}(x^* - y)$
  and convergence $\psi^n(y) \to 0$ on $[0, x^* - a^-_{-\beta^*})$.
* `tendsto_iterate_fiberInv_repeller`: backward convergence $(f_\beta^{-1})^n(y) \to r_\beta$ for
  $\beta \in [-\beta^*, \beta^*]$ and $y \in [-x^*, x^*]$.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2405_11680

/-! ### Inverse map $f_\beta^{-1}(y) = \tan((y - \beta) / \alpha)$ -/

/-- Inverse of the unforced bistable map $f_\beta$, given by
$f_\beta^{-1}(y) = \tan\bigl(\frac{y - \beta}{\alpha}\bigr)$ on
$(\beta - \alpha\frac{\pi}{2}, \beta + \alpha\frac{\pi}{2})$. -/
noncomputable def fiberInv (α β y : ℝ) : ℝ :=
  Real.tan ((y - β) / α)

/-- Definitional unfolding of `fiberInv`. -/
lemma fiberInv_def (α β y : ℝ) :
    fiberInv α β y = Real.tan ((y - β) / α) := rfl

lemma unforcedMap_mem_rangeIoo {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    unforcedMap α β x ∈ Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2)) := by
  rw [mem_Ioo, unforcedMap_def]
  have h1 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan x) hα
  have h2 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) hα
  exact ⟨by linarith, by linarith⟩

private lemma div_alpha_mem_Ioo_pi_div_two {α β y : ℝ} (hα : 0 < α)
    (hy : y ∈ Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2))) :
    (y - β) / α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [mem_Ioo] at hy ⊢
  rw [lt_div_iff₀ hα, div_lt_iff₀ hα]
  exact ⟨by linarith, by linarith⟩

/-- Left inverse identity $f_\beta^{-1}(f_\beta(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp]
lemma fiberInv_unforcedMap {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    fiberInv α β (unforcedMap α β x) = x := by
  rw [fiberInv_def, unforcedMap_def]
  have harg : (α * Real.arctan x + β - β) / α = Real.arctan x := by
    field_simp [hα.ne']
    ring
  rw [harg, Real.tan_arctan]

/-- Right inverse identity $f_\beta(f_\beta^{-1}(y)) = y$ on the open range
$(\beta - \alpha\pi/2, \beta + \alpha\pi/2)$. -/
lemma unforcedMap_fiberInv {α β y : ℝ} (hα : 0 < α)
    (hy : y ∈ Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2))) :
    unforcedMap α β (fiberInv α β y) = y := by
  have harg := div_alpha_mem_Ioo_pi_div_two hα hy
  rw [unforcedMap_def, fiberInv_def, Real.arctan_tan harg.1 harg.2]
  field_simp [hα.ne']
  ring

/-- Odd-reflection symmetry $f_\beta^{-1}(-y) = -f_{-\beta}^{-1}(y)$. -/
lemma fiberInv_neg (α β y : ℝ) :
    fiberInv α β (-y) = -fiberInv α (-β) y := by
  simp only [fiberInv_def]
  have harg : (-y - β) / α = -((y - -β) / α) := by ring
  rw [harg, Real.tan_neg]

/-- `fiberInv α β` is strictly increasing on $(\beta - \alpha\pi/2, \beta + \alpha\pi/2)$. -/
lemma strictMonoOn_fiberInv {α : ℝ} (hα : 0 < α) (β : ℝ) :
    StrictMonoOn (fiberInv α β)
      (Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2))) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 := div_alpha_mem_Ioo_pi_div_two hα hy₁
  have h2 := div_alpha_mem_Ioo_pi_div_two hα hy₂
  rw [fiberInv_def, fiberInv_def]
  exact Real.strictMonoOn_tan h1 h2 (div_lt_div_of_pos_right (sub_lt_sub_right hlt β) hα)

/-- Decreasing dependence of $f_\beta^{-1}(y)$ on $\beta$ when both arguments lie in range. -/
lemma fiberInv_lt_fiberInv_of_beta_lt {α β₁ β₂ y : ℝ} (hα : 0 < α) (hβ : β₁ < β₂)
    (hy₁ : y ∈ Set.Ioo (β₁ - α * (Real.pi / 2)) (β₁ + α * (Real.pi / 2)))
    (hy₂ : y ∈ Set.Ioo (β₂ - α * (Real.pi / 2)) (β₂ + α * (Real.pi / 2))) :
    fiberInv α β₂ y < fiberInv α β₁ y := by
  have h1 := div_alpha_mem_Ioo_pi_div_two hα hy₁
  have h2 := div_alpha_mem_Ioo_pi_div_two hα hy₂
  rw [fiberInv_def, fiberInv_def]
  exact Real.strictMonoOn_tan h2 h1 (div_lt_div_of_pos_right (sub_lt_sub_left hβ y) hα)

/-- Non-strict decreasing dependence of $f_\beta^{-1}(y)$ on $\beta$. -/
lemma fiberInv_le_fiberInv_of_beta_le {α β₁ β₂ y : ℝ} (hα : 0 < α) (hβ : β₁ ≤ β₂)
    (hy₁ : y ∈ Set.Ioo (β₁ - α * (Real.pi / 2)) (β₁ + α * (Real.pi / 2)))
    (hy₂ : y ∈ Set.Ioo (β₂ - α * (Real.pi / 2)) (β₂ + α * (Real.pi / 2))) :
    fiberInv α β₂ y ≤ fiberInv α β₁ y := by
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · exact le_rfl
  · exact (fiberInv_lt_fiberInv_of_beta_lt hα hlt hy₁ hy₂).le

/-- Joint continuity of $(\beta, y) \mapsto f_\beta^{-1}(y)$ on the range domain
$\{(\beta, y) \mid y \in (\beta - \alpha\pi/2, \beta + \alpha\pi/2)\}$. -/
theorem continuousOn_fiberInv {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fiberInv α p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Ioo (p.1 - α * (Real.pi / 2)) (p.1 + α * (Real.pi / 2))} := by
  intro p hp
  have harg : (p.2 - p.1) / α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    div_alpha_mem_Ioo_pi_div_two hα hp
  have hcos : Real.cos ((p.2 - p.1) / α) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo harg).ne'
  have htan : ContinuousAt Real.tan ((p.2 - p.1) / α) :=
    Real.continuousAt_tan.mpr hcos
  have hinner : Continuous (fun q : ℝ × ℝ ↦ (q.2 - q.1) / α) :=
    (continuous_snd.sub continuous_fst).div_const α
  exact (ContinuousAt.comp (x := p) htan hinner.continuousAt).continuousWithinAt

/-- Continuous dependence of $f_\beta^{-1}$ for fixed $\beta$ on its range. -/
lemma continuousOn_fiberInv_const {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ContinuousOn (fiberInv α β)
      (Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2))) := by
  intro y hy
  have harg : (y - β) / α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    div_alpha_mem_Ioo_pi_div_two hα hy
  have hcos : Real.cos ((y - β) / α) ≠ 0 := (Real.cos_pos_of_mem_Ioo harg).ne'
  have htan : ContinuousAt Real.tan ((y - β) / α) := Real.continuousAt_tan.mpr hcos
  have hinner : Continuous (fun s : ℝ ↦ (s - β) / α) :=
    (continuous_id.sub continuous_const).div_const α
  exact (ContinuousAt.comp (x := y) htan hinner.continuousAt).continuousWithinAt

/-- On $[-\beta^*, \beta^*]$, $r_\beta$ is a fixed point of $f_\beta^{-1}$. -/
@[simp]
lemma fiberInv_unforcedRepeller {α β : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    fiberInv α β (unforcedRepeller α β) = unforcedRepeller α β := by
  conv_lhs => rw [← unforcedMap_unforcedRepeller hα hβ]
  exact fiberInv_unforcedMap (by linarith) β (unforcedRepeller α β)

/-- On $[-\beta^*, \infty)$, $a^+_\beta$ is a fixed point of $f_\beta^{-1}$. -/
@[simp]
lemma fiberInv_unforcedAttrPlus {α β : ℝ} (hα : 1 < α) (hβ : -critParam α ≤ β) :
    fiberInv α β (unforcedAttrPlus α β) = unforcedAttrPlus α β := by
  conv_lhs => rw [← unforcedMap_unforcedAttrPlus hα hβ]
  exact fiberInv_unforcedMap (by linarith) β (unforcedAttrPlus α β)

/-- On $(-\infty, \beta^*]$, $a^-_\beta$ is a fixed point of $f_\beta^{-1}$. -/
@[simp]
lemma fiberInv_unforcedAttrMinus {α β : ℝ} (hα : 1 < α) (hβ : β ≤ critParam α) :
    fiberInv α β (unforcedAttrMinus α β) = unforcedAttrMinus α β := by
  conv_lhs => rw [← unforcedMap_unforcedAttrMinus hα hβ]
  exact fiberInv_unforcedMap (by linarith) β (unforcedAttrMinus α β)

/-- For $\beta \in [-\beta^*, \beta^*]$, $f_\beta([-x^*, x^*])$ contains $[-x^*, x^*]$. -/
lemma Icc_critPt_subset_image_unforcedMap {α β : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    Set.Icc (-critPt α) (critPt α) ⊆
      unforcedMap α β '' Set.Icc (-critPt α) (critPt α) := by
  have h1 : unforcedMap α β (-critPt α) ≤ -critPt α := by
    calc unforcedMap α β (-critPt α) ≤ unforcedMap α (critParam α) (-critPt α) :=
          monotone_unforcedMap_beta α (-critPt α) hβ.2
      _ = -critPt α := by
          simpa [unforcedAttrMinus_critParam hα] using unforcedMap_unforcedAttrMinus hα le_rfl
  have h2 : critPt α ≤ unforcedMap α β (critPt α) := by
    calc critPt α = unforcedMap α (-critParam α) (critPt α) :=
          (unforcedMap_neg_critParam_critPt hα).symm
      _ ≤ unforcedMap α β (critPt α) := monotone_unforcedMap_beta α (critPt α) hβ.1
  intro y hy
  have hle : -critPt α ≤ critPt α := by linarith [critPt_pos hα]
  have hy' : y ∈ Set.Icc (unforcedMap α β (-critPt α)) (unforcedMap α β (critPt α)) :=
    ⟨h1.trans hy.1, hy.2.trans h2⟩
  exact intermediate_value_Icc hle
    ((continuous_unforcedMap α).comp (continuous_id.prodMk continuous_const)).continuousOn hy'

/-- For $\beta \in [-\beta^*, \beta^*]$, $[-x^*, x^*]$ lies in the open range of $f_\beta$. -/
lemma Icc_critPt_subset_rangeIoo {α β : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    Set.Icc (-critPt α) (critPt α) ⊆
      Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2)) := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := Icc_critPt_subset_image_unforcedMap hα hβ hy
  exact unforcedMap_mem_rangeIoo (by linarith) β x

/-- For $\beta \in [-\beta^*, \beta^*]$, $f_\beta^{-1}([-x^*, x^*]) \subseteq [-x^*, x^*]$. -/
lemma fiberInv_Icc_critPt_subset {α β : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    fiberInv α β '' Set.Icc (-critPt α) (critPt α) ⊆
      Set.Icc (-critPt α) (critPt α) := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨x', hx', rfl⟩ := Icc_critPt_subset_image_unforcedMap hα hβ hy
  rwa [fiberInv_unforcedMap (by linarith) β x']

/-! ### Modulus-of-continuity contraction bounds for $\varphi$ and $\psi$ -/

private lemma hasDerivAt_arctan_increment (h t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan (s + h) - Real.arctan s)
      (1 / (1 + (t + h) ^ 2) - 1 / (1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + h) 1 t := (hasDerivAt_id t).add_const h
  have h2 := (Real.hasDerivAt_arctan (t + h)).comp t h1
  convert h2.sub (Real.hasDerivAt_arctan t) using 1
  all_goals first | (ext; rfl) | ring

private lemma arctan_sub_le_at_left_of_ge {x₀ h u : ℝ} (hx₀ : 0 ≤ x₀) (hh : 0 ≤ h)
    (hu : x₀ ≤ u) :
    Real.arctan (u + h) - Real.arctan u ≤ Real.arctan (x₀ + h) - Real.arctan x₀ := by
  let g : ℝ → ℝ := fun s ↦ Real.arctan (s + h) - Real.arctan s
  have hg_anti : AntitoneOn g (Set.Ici x₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ fun s hs ↦ ?_
    · exact ((Real.continuous_arctan.comp (continuous_id.add continuous_const)).sub
        Real.continuous_arctan).continuousOn
    · exact fun s _ ↦ (hasDerivAt_arctan_increment h s).differentiableAt.differentiableWithinAt
    · rw [(hasDerivAt_arctan_increment h s).deriv, sub_nonpos]
      rw [interior_Ici] at hs
      have hden : (0 : ℝ) < 1 + s ^ 2 := by positivity
      have hsq : s ^ 2 ≤ (s + h) ^ 2 := by nlinarith [hs.le]
      exact one_div_le_one_div_of_le hden (by linarith)
  exact hg_anti le_rfl hu hu

private lemma arctan_sub_ge_at_endpoint_of_Icc {x₀ h a : ℝ} (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (-x₀) (x₀ - h)) :
    Real.arctan x₀ - Real.arctan (x₀ - h) ≤ Real.arctan (a + h) - Real.arctan a := by
  let g : ℝ → ℝ := fun s ↦ Real.arctan (s + h) - Real.arctan s
  have hg_cont : Continuous g :=
    (Real.continuous_arctan.comp (continuous_id.add continuous_const)).sub Real.continuous_arctan
  have hg_left : g (-x₀) = Real.arctan x₀ - Real.arctan (x₀ - h) := by
    simp only [g, Real.arctan_neg]
    have heq : -x₀ + h = -(x₀ - h) := by ring
    rw [heq, Real.arctan_neg]
    ring
  have hg_right : g (x₀ - h) = Real.arctan x₀ - Real.arctan (x₀ - h) := by
    simp only [g, sub_add_cancel]
  rcases le_or_gt a (-(h / 2)) with hle | hgt
  · have hmono : MonotoneOn g (Set.Icc (-x₀) (-(h / 2))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-x₀) (-(h / 2))) hg_cont.continuousOn
        (fun s _ ↦ (hasDerivAt_arctan_increment h s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hasDerivAt_arctan_increment h s).deriv, sub_nonneg]
      have hden : (0 : ℝ) < 1 + (s + h) ^ 2 := by positivity
      have hsq : (s + h) ^ 2 ≤ s ^ 2 := by nlinarith [hs.2]
      exact one_div_le_one_div_of_le hden (by linarith)
    rw [← hg_left]
    exact hmono ⟨le_rfl, by linarith [ha.1]⟩ ⟨ha.1, hle⟩ ha.1
  · have hanti : AntitoneOn g (Set.Icc (-(h / 2)) (x₀ - h)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-(h / 2)) (x₀ - h)) hg_cont.continuousOn
        (fun s _ ↦ (hasDerivAt_arctan_increment h s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hasDerivAt_arctan_increment h s).deriv, sub_nonpos]
      have hden : (0 : ℝ) < 1 + s ^ 2 := by positivity
      have hsq : s ^ 2 ≤ (s + h) ^ 2 := by nlinarith [hs.1]
      exact one_div_le_one_div_of_le hden (by linarith)
    rw [← hg_right]
    exact hanti ⟨hgt.le, ha.2⟩ ⟨by linarith [ha.2], le_rfl⟩ ha.2

/-- Contraction bound for $\varphi$: for $x^* \le u \le v$,
$f_\beta(v) - f_\beta(u) \le \varphi(v - u)$. -/
lemma auxPhi_step_bound {α : ℝ} (hα : 1 < α) (β : ℝ) {u v : ℝ}
    (hu : critPt α ≤ u) (huv : u ≤ v) :
    unforcedMap α β v - unforcedMap α β u ≤ auxPhi α (v - u) := by
  have h := arctan_sub_le_at_left_of_ge (critPt_pos hα).le (sub_nonneg.mpr huv) hu
  rw [add_sub_cancel] at h
  rw [unforcedMap_def, unforcedMap_def, auxPhi_def]
  have hmul := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ α)
  linarith

/-- Extended-real contraction bound for $\varphi$: for $x^* \le u$,
$f_\beta(+\infty) - f_\beta(u) \le \varphi(\infty)$. -/
lemma auxPhiTop_step_bound {α : ℝ} (hα : 1 < α) (β : ℝ) {u : ℝ} (hu : critPt α ≤ u) :
    extFiberMap α β ⊤ - unforcedMap α β u ≤ auxPhiTop α := by
  rw [extFiberMap_top, unforcedMap_def, auxPhiTop_def]
  have h := mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone hu) (by linarith : 0 ≤ α)
  linarith

/-! ### Auxiliary contracting map $\psi$ on $[0, x^* - a^-_{-\beta^*}]$ -/

/-- Auxiliary contracting map $\psi(y) = x^* - f_{-\beta^*}^{-1}(x^* - y)
= x^* - \tan(\arctan(x^*) - y/\alpha)$. -/
noncomputable def auxPsi (α y : ℝ) : ℝ :=
  critPt α - Real.tan (Real.arctan (critPt α) - y / α)

/-- Definitional unfolding of `auxPsi`. -/
lemma auxPsi_def (α y : ℝ) :
    auxPsi α y = critPt α - Real.tan (Real.arctan (critPt α) - y / α) := rfl

lemma auxPsi_eq_critPt_sub_fiberInv {α : ℝ} (hα : 0 < α) (β y : ℝ) :
    auxPsi α y = critPt α - fiberInv α β (unforcedMap α β (critPt α) - y) := by
  rw [auxPsi_def, fiberInv_def, unforcedMap_def]
  have harg : (α * Real.arctan (critPt α) + β - y - β) / α = Real.arctan (critPt α) - y / α := by
    field_simp [hα.ne']
    ring
  rw [harg]

@[simp]
lemma auxPsi_zero (α : ℝ) : auxPsi α 0 = 0 := by
  simp [auxPsi_def, Real.tan_arctan]

private lemma unforcedMap_neg_critParam_eq_self_add {α : ℝ} (hα : 1 < α) :
    unforcedMap α (-critParam α) (critPt α) = critPt α :=
  unforcedMap_neg_critParam_critPt hα

private lemma neg_critPt_sub_Ioo_pi_div_two {α : ℝ} (hα : 1 < α) {y : ℝ}
    (hy1 : 0 ≤ y) (hy2 : y ≤ critPt α - unforcedAttrMinus α (-critParam α)) :
    Real.arctan (critPt α) - y / α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hα0 : 0 < α := by linarith
  have ha_fix : unforcedMap α (-critParam α) (unforcedAttrMinus α (-critParam α)) =
      unforcedAttrMinus α (-critParam α) :=
    unforcedMap_unforcedAttrMinus hα (by linarith [critParam_pos hα])
  have ha_range : unforcedAttrMinus α (-critParam α) ∈
      Set.Ioo (-critParam α - α * (Real.pi / 2)) (-critParam α + α * (Real.pi / 2)) := by
    rw [← ha_fix]
    exact unforcedMap_mem_rangeIoo hα0 (-critParam α) _
  have hxc_range : critPt α ∈
      Set.Ioo (-critParam α - α * (Real.pi / 2)) (-critParam α + α * (Real.pi / 2)) := by
    rw [← unforcedMap_neg_critParam_critPt hα]
    exact unforcedMap_mem_rangeIoo hα0 (-critParam α) (critPt α)
  have hy_range : critPt α - y ∈
      Set.Ioo (-critParam α - α * (Real.pi / 2)) (-critParam α + α * (Real.pi / 2)) :=
    ⟨by linarith [ha_range.1], by linarith [hxc_range.2]⟩
  have hdiv := div_alpha_mem_Ioo_pi_div_two hα0 hy_range
  have heq : (critPt α - y - -critParam α) / α = Real.arctan (critPt α) - y / α := by
    rw [critParam_def]
    field_simp [hα0.ne']
    ring
  rwa [heq] at hdiv

/-- On $[0, x^* - a^-_{-\beta^*}]$, $\psi(y)$ is strictly increasing. -/
lemma strictMonoOn_auxPsi {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (auxPsi α) (Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α))) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hα0 : 0 < α := by linarith
  have h1 := neg_critPt_sub_Ioo_pi_div_two hα hy₁.1 hy₁.2
  have h2 := neg_critPt_sub_Ioo_pi_div_two hα hy₂.1 hy₂.2
  rw [auxPsi_def, auxPsi_def, sub_lt_sub_iff_left]
  exact Real.strictMonoOn_tan h2 h1
    (sub_lt_sub_left (div_lt_div_of_pos_right hlt hα0) (Real.arctan (critPt α)))

lemma monotoneOn_auxPsi {α : ℝ} (hα : 1 < α) :
    MonotoneOn (auxPsi α) (Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α))) :=
  (strictMonoOn_auxPsi hα).monotoneOn

/-- At the upper endpoint $x^* - a^-_{-\beta^*}$, $\psi$ fixes $x^* - a^-_{-\beta^*}$. -/
@[simp]
lemma auxPsi_upper_endpoint {α : ℝ} (hα : 1 < α) :
    auxPsi α (critPt α - unforcedAttrMinus α (-critParam α)) =
      critPt α - unforcedAttrMinus α (-critParam α) := by
  have hα0 : 0 < α := by linarith
  rw [auxPsi_eq_critPt_sub_fiberInv hα0 (-critParam α), unforcedMap_neg_critParam_critPt hα]
  have heq : critPt α - (critPt α - unforcedAttrMinus α (-critParam α)) =
      unforcedAttrMinus α (-critParam α) := by ring
  rw [heq, fiberInv_unforcedAttrMinus hα (by linarith [critParam_pos hα])]

/-- On $[0, x^* - a^-_{-\beta^*}]$, $\psi$ maps $[0, x^* - a^-_{-\beta^*}]$ into itself. -/
lemma mapsTo_auxPsi_Icc {α : ℝ} (hα : 1 < α) :
    MapsTo (auxPsi α) (Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α)))
      (Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α))) := by
  intro y hy
  have hmax : 0 ≤ critPt α - unforcedAttrMinus α (-critParam α) := by
    linarith [critPt_pos hα,
      unforcedAttrMinus_lt_neg_critPt (β := -critParam α) hα (by linarith [critParam_pos hα])]
  refine ⟨?_, ?_⟩
  · rw [← auxPsi_zero α]
    exact (monotoneOn_auxPsi hα) ⟨le_rfl, hmax⟩ hy hy.1
  · rw [← auxPsi_upper_endpoint hα]
    exact (monotoneOn_auxPsi hα) hy ⟨hmax, le_rfl⟩ hy.2

/-- Exact relation between iterates of $\psi$ and iterates of $f_{-\beta^*}^{-1}$. -/
lemma iterate_auxPsi_eq {α : ℝ} (hα : 1 < α) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α))) (n : ℕ) :
    (auxPsi α)^[n] y = critPt α - (fiberInv α (-critParam α))^[n] (critPt α - y) := by
  have hα0 : 0 < α := by linarith
  induction n with
  | zero => simp
  | succ k ih =>
    have hmem : (auxPsi α)^[k] y ∈ Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α)) :=
      (mapsTo_auxPsi_Icc hα).iterate k hy
    rw [iterate_succ_apply', iterate_succ_apply',
      auxPsi_eq_critPt_sub_fiberInv hα0 (-critParam α), unforcedMap_neg_critParam_critPt hα, ih]
    ring_nf

/-- Contraction step for $f_\beta^{-1}$: for any $\beta \in \mathbb{R}$ and any $a \le b$ in
$[-x^*, x^*]$ with $u = f_\beta(a)$ and $v = f_\beta(b)$, $b - a \le \psi(v - u)$, i.e., for any
$u \le v$ in $f_\beta([-x^*, x^*])$, $f_\beta^{-1}(v) - f_\beta^{-1}(u) \le \psi(v - u)$. -/
lemma auxPsi_step_bound {α : ℝ} (hα : 1 < α) (β : ℝ) {u v : ℝ}
    (hu : fiberInv α β u ∈ Set.Icc (-critPt α) (critPt α))
    (hv : fiberInv α β v ∈ Set.Icc (-critPt α) (critPt α))
    (hu_rng : u ∈ Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2)))
    (hv_rng : v ∈ Set.Ioo (β - α * (Real.pi / 2)) (β + α * (Real.pi / 2)))
    (huv : u ≤ v) :
    fiberInv α β v - fiberInv α β u ≤ auxPsi α (v - u) := by
  have hα0 : 0 < α := by linarith
  set a := fiberInv α β u
  set b := fiberInv α β v
  have hab : a ≤ b := (strictMonoOn_fiberInv hα0 β).monotoneOn hu_rng hv_rng huv
  have ha_le : a ≤ critPt α - (b - a) := by linarith [hv.2]
  have hdiff_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hge := arctan_sub_ge_at_endpoint_of_Icc (x₀ := critPt α) hdiff_nn ⟨hu.1, ha_le⟩
  rw [add_sub_cancel] at hge
  have hu_eq : u = unforcedMap α β a := (unforcedMap_fiberInv hα0 hu_rng).symm
  have hv_eq : v = unforcedMap α β b := (unforcedMap_fiberInv hα0 hv_rng).symm
  have hvu_alpha : Real.arctan (critPt α) - (v - u) / α ≤ Real.arctan (critPt α - (b - a)) := by
    have hsub : (v - u) / α = Real.arctan b - Real.arctan a := by
      rw [hv_eq, hu_eq, unforcedMap_def, unforcedMap_def]
      field_simp [hα0.ne']
      ring
    linarith
  have hlow : -(Real.pi / 2) < Real.arctan (critPt α) - (v - u) / α := by
    have hv_le_diff : v - u ≤ α * (Real.arctan (critPt α) - Real.arctan (-critPt α)) := by
      have hsub : v - u = α * (Real.arctan b - Real.arctan a) := by
        rw [hv_eq, hu_eq, unforcedMap_def, unforcedMap_def]; ring
      rw [hsub]
      refine mul_le_mul_of_nonneg_left (sub_le_sub (Real.arctan_strictMono.monotone hv.2)
        (Real.arctan_strictMono.monotone hu.1)) hα0.le
    have h2 : (v - u) / α ≤ 2 * Real.arctan (critPt α) := by
      rw [Real.arctan_neg] at hv_le_diff
      rw [div_le_iff₀ hα0]
      linarith
    have h3 := Real.arctan_lt_pi_div_two (critPt α)
    linarith [Real.arctan_pos.mpr (critPt_pos hα)]
  have hhigh : Real.arctan (critPt α - (b - a)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have htan : Real.tan (Real.arctan (critPt α) - (v - u) / α) ≤ critPt α - (b - a) := by
    calc Real.tan (Real.arctan (critPt α) - (v - u) / α)
        ≤ Real.tan (Real.arctan (critPt α - (b - a))) :=
          Real.strictMonoOn_tan.monotoneOn ⟨hlow, hvu_alpha.trans_lt hhigh⟩
            ⟨Real.neg_pi_div_two_lt_arctan _, hhigh⟩ hvu_alpha
      _ = critPt α - (b - a) := Real.tan_arctan _
  rw [auxPsi_def]
  linarith

/-- On $(a^-_{-\beta^*}, x^*]$, $(f_{-\beta^*}^{-1})^n(x) \to x^*$ monotonically from below. -/
theorem tendsto_iterate_fiberInv_neg_critParam {α x : ℝ} (hα : 1 < α)
    (hx1 : unforcedAttrMinus α (-critParam α) < x) (hx2 : x ≤ critPt α) :
    Tendsto (fun n : ℕ ↦ (fiberInv α (-critParam α))^[n] x) atTop (𝓝 (critPt α)) := by
  have hα0 : 0 < α := by linarith
  have hb_le : -critParam α ≤ critParam α := by linarith [critParam_pos hα]
  have ha_fix : unforcedMap α (-critParam α) (unforcedAttrMinus α (-critParam α)) =
      unforcedAttrMinus α (-critParam α) :=
    unforcedMap_unforcedAttrMinus hα hb_le
  have ha_lt_neg : unforcedAttrMinus α (-critParam α) < -critPt α :=
    unforcedAttrMinus_lt_neg_critPt (β := -critParam α) hα (by linarith [critParam_pos hα])
  have hxc_fix : unforcedMap α (-critParam α) (critPt α) = critPt α :=
    unforcedMap_neg_critParam_critPt hα
  have hrange : ∀ y ∈ Set.Icc (unforcedAttrMinus α (-critParam α)) (critPt α),
      y ∈ Set.Ioo (-critParam α - α * (Real.pi / 2)) (-critParam α + α * (Real.pi / 2)) := by
    intro y hy
    have h1 := unforcedMap_mem_rangeIoo hα0 (-critParam α) (unforcedAttrMinus α (-critParam α))
    have h2 := unforcedMap_mem_rangeIoo hα0 (-critParam α) (critPt α)
    rw [ha_fix] at h1
    rw [hxc_fix] at h2
    exact ⟨by linarith [h1.1, hy.1], by linarith [h2.2, hy.2]⟩
  have hstep : ∀ y ∈ Set.Ioo (unforcedAttrMinus α (-critParam α)) (critPt α),
      unforcedMap α (-critParam α) y < y := by
    intro y hy
    have hgap : -critParam α < fixedGap α y := by
      rcases le_or_gt y (-critPt α) with hy_le | hy_gt
      · have ha_gap : fixedGap α (unforcedAttrMinus α (-critParam α)) = -critParam α := by
          rw [unforcedMap_def] at ha_fix
          rw [fixedGap_def]
          linarith
        rw [← ha_gap]
        exact strictMonoOn_fixedGap_Iic hα (unforcedAttrMinus_le_neg_critPt hα _) hy_le hy.1
      · rw [← fixedGap_critPt α]
        exact strictAntiOn_fixedGap_Icc hα ⟨hy_gt.le, hy.2.le⟩
          ⟨by linarith [critPt_pos hα], le_rfl⟩ hy.2
    linarith [sub_self_eq_beta_sub_fixedGap α (-critParam α) y]
  have hinv_step : ∀ y ∈ Set.Ioc (unforcedAttrMinus α (-critParam α)) (critPt α),
      y ≤ fiberInv α (-critParam α) y ∧ fiberInv α (-critParam α) y ≤ critPt α := by
    intro y hy
    have hy_rng := hrange y ⟨hy.1.le, hy.2⟩
    have hle_crit : fiberInv α (-critParam α) y ≤ critPt α := by
      calc fiberInv α (-critParam α) y
          ≤ fiberInv α (-critParam α) (critPt α) :=
            (strictMonoOn_fiberInv hα0 (-critParam α)).monotoneOn hy_rng
              (hrange (critPt α) ⟨ha_lt_neg.le.trans (by linarith [critPt_pos hα]), le_rfl⟩) hy.2
        _ = critPt α := by
            conv_lhs => rw [← hxc_fix]
            exact fiberInv_unforcedMap hα0 _ _
    have hy_le : y ≤ fiberInv α (-critParam α) y := by
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · conv_rhs => rw [← hxc_fix]
        rw [fiberInv_unforcedMap hα0]
      · have hf_lt : unforcedMap α (-critParam α) y < y := hstep y ⟨hy.1, hlt⟩
        calc y = fiberInv α (-critParam α) (unforcedMap α (-critParam α) y) :=
              (fiberInv_unforcedMap hα0 _ _).symm
          _ ≤ fiberInv α (-critParam α) y :=
              (strictMonoOn_fiberInv hα0 (-critParam α)).monotoneOn
                (unforcedMap_mem_rangeIoo hα0 (-critParam α) y) hy_rng hf_lt.le
    exact ⟨hy_le, hle_crit⟩
  have hstay : ∀ n : ℕ,
      (fiberInv α (-critParam α))^[n] x ∈
        Set.Ioc (unforcedAttrMinus α (-critParam α)) (critPt α) := by
    intro n
    induction n with
    | zero => exact ⟨hx1, hx2⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      have hs := hinv_step _ ih
      exact ⟨lt_of_lt_of_le ih.1 hs.1, hs.2⟩
  have hmono : Monotone (fun n : ℕ ↦ (fiberInv α (-critParam α))^[n] x) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [iterate_succ_apply']
    exact (hinv_step _ (hstay n)).1
  have hbdd : BddAbove (Set.range (fun n : ℕ ↦ (fiberInv α (-critParam α))^[n] x)) :=
    ⟨critPt α, by rintro _ ⟨n, rfl⟩; exact (hstay n).2⟩
  set L := ⨆ n : ℕ, (fiberInv α (-critParam α))^[n] x
  have hL : Tendsto (fun n : ℕ ↦ (fiberInv α (-critParam α))^[n] x) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono hbdd
  have hL_gt : unforcedAttrMinus α (-critParam α) < L := lt_of_lt_of_le hx1 (le_ciSup hbdd 0)
  have hL_le : L ≤ critPt α := ciSup_le fun n ↦ (hstay n).2
  have hL_rng := hrange L ⟨hL_gt.le, hL_le⟩
  have hshift : Tendsto (fun n : ℕ ↦ (fiberInv α (-critParam α))^[n + 1] x) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL
  have hcont : Tendsto (fun n : ℕ ↦ fiberInv α (-critParam α) ((fiberInv α (-critParam α))^[n] x))
      atTop (𝓝 (fiberInv α (-critParam α) L)) := by
    have hca := ((continuousOn_fiberInv_const hα0 (-critParam α)).continuousAt
      (isOpen_Ioo.mem_nhds hL_rng)).tendsto
    exact hca.comp hL
  have hL_inv_fix : fiberInv α (-critParam α) L = L :=
    tendsto_nhds_unique hcont
      (hshift.congr fun n ↦ iterate_succ_apply' (fiberInv α (-critParam α)) n x)
  have hL_fix : unforcedMap α (-critParam α) L = L := by
    calc unforcedMap α (-critParam α) L
        = unforcedMap α (-critParam α) (fiberInv α (-critParam α) L) := by rw [hL_inv_fix]
      _ = L := unforcedMap_fiberInv hα0 hL_rng
  have hL_eq : L = critPt α := by
    by_contra hne
    have hlt : L < critPt α := lt_of_le_of_ne hL_le hne
    exact absurd hL_fix (hstep L ⟨hL_gt, hlt⟩).ne
  rwa [hL_eq] at hL

/-- For every $y \in [0, x^* - a^-_{-\beta^*})$, $\psi^n(y) \to 0$ as $n \to \infty$. -/
theorem tendsto_iterate_auxPsi_zero {α y : ℝ} (hα : 1 < α)
    (hy : y ∈ Set.Ico 0 (critPt α - unforcedAttrMinus α (-critParam α))) :
    Tendsto (fun n : ℕ ↦ (auxPsi α)^[n] y) atTop (𝓝 0) := by
  have hy_icc : y ∈ Set.Icc 0 (critPt α - unforcedAttrMinus α (-critParam α)) :=
    ⟨hy.1, hy.2.le⟩
  simp_rw [iterate_auxPsi_eq hα hy_icc]
  have ht := tendsto_iterate_fiberInv_neg_critParam hα (x := critPt α - y)
    (by linarith [hy.2]) (by linarith [hy.1])
  simpa using ht.const_sub (critPt α)

/-- Since $a^-_{-\beta^*} < -x^*$, $\psi^n(2x^*) \to 0$ as $n \to \infty$. -/
theorem tendsto_iterate_auxPsi_two_critPt_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ (auxPsi α)^[n] (2 * critPt α)) atTop (𝓝 0) := by
  have ha := unforcedAttrMinus_lt_neg_critPt (β := -critParam α) hα (by linarith [critParam_pos hα])
  exact tendsto_iterate_auxPsi_zero hα ⟨by linarith [critPt_pos hα], by linarith⟩

/-- For $\beta \in [-\beta^*, \beta^*]$ and every $x \in [-x^*, x^*]$,
$(f_\beta^{-1})^n(x) \to r_\beta$ as $n \to \infty$. -/
theorem tendsto_iterate_fiberInv_repeller {α β x : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α))
    (hx : x ∈ Set.Icc (-critPt α) (critPt α)) :
    Tendsto (fun n : ℕ ↦ (fiberInv α β)^[n] x) atTop (𝓝 (unforcedRepeller α β)) := by
  have hα0 : 0 < α := by linarith
  have hstay : ∀ n : ℕ, (fiberInv α β)^[n] x ∈ Set.Icc (-critPt α) (critPt α) := by
    intro n
    induction n with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply']
      exact fiberInv_Icc_critPt_subset hα hβ ⟨_, ih, rfl⟩
  have hcont_fix : ∀ L ∈ Set.Icc (-critPt α) (critPt α),
      Tendsto (fun n : ℕ ↦ (fiberInv α β)^[n] x) atTop (𝓝 L) →
      L = unforcedRepeller α β := by
    intro L hL_icc hL
    have hL_rng := Icc_critPt_subset_rangeIoo hα hβ hL_icc
    have hshift : Tendsto (fun n : ℕ ↦ (fiberInv α β)^[n + 1] x) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    have hcont : Tendsto (fun n : ℕ ↦ fiberInv α β ((fiberInv α β)^[n] x))
        atTop (𝓝 (fiberInv α β L)) := by
      have hca := ((continuousOn_fiberInv_const hα0 β).continuousAt
        (isOpen_Ioo.mem_nhds hL_rng)).tendsto
      exact hca.comp hL
    have hL_inv_fix : fiberInv α β L = L :=
      tendsto_nhds_unique hcont (hshift.congr fun n ↦ iterate_succ_apply' (fiberInv α β) n x)
    have hL_fix : unforcedMap α β L = L := by
      calc unforcedMap α β L = unforcedMap α β (fiberInv α β L) := by rw [hL_inv_fix]
        _ = L := unforcedMap_fiberInv hα0 hL_rng
    exact unforcedRepeller_unique hα hβ hL_icc hL_fix
  have hr_icc := unforcedRepeller_mem_Icc hα β
  rcases le_or_gt (unforcedRepeller α β) x with hrx | hxr
  · have hinv_ge : ∀ n : ℕ, unforcedRepeller α β ≤ (fiberInv α β)^[n] x := by
      intro n
      induction n with
      | zero => exact hrx
      | succ k ih =>
        rw [iterate_succ_apply', ← fiberInv_unforcedRepeller hα hβ]
        exact (strictMonoOn_fiberInv hα0 β).monotoneOn
          (Icc_critPt_subset_rangeIoo hα hβ hr_icc)
          (Icc_critPt_subset_rangeIoo hα hβ (hstay k)) ih
    have hanti : Antitone (fun n : ℕ ↦ (fiberInv α β)^[n] x) := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      rw [iterate_succ_apply']
      have hn_icc := hstay n
      have hgap : fixedGap α ((fiberInv α β)^[n] x) ≤ β := by
        have hr_fix := unforcedMap_unforcedRepeller hα hβ
        have hr_gap : fixedGap α (unforcedRepeller α β) = β := by
          rw [unforcedMap_def] at hr_fix; rw [fixedGap_def]; linarith
        have hgap_le := (strictAntiOn_fixedGap_Icc hα).antitoneOn hr_icc hn_icc (hinv_ge n)
        linarith
      have hle_map : (fiberInv α β)^[n] x ≤ unforcedMap α β ((fiberInv α β)^[n] x) := by
        linarith [sub_self_eq_beta_sub_fixedGap α β ((fiberInv α β)^[n] x)]
      calc fiberInv α β ((fiberInv α β)^[n] x)
          ≤ fiberInv α β (unforcedMap α β ((fiberInv α β)^[n] x)) :=
            (strictMonoOn_fiberInv hα0 β).monotoneOn
              (Icc_critPt_subset_rangeIoo hα hβ hn_icc)
              (unforcedMap_mem_rangeIoo hα0 β _) hle_map
        _ = (fiberInv α β)^[n] x := fiberInv_unforcedMap hα0 _ _
    have hbdd : BddBelow (Set.range (fun n : ℕ ↦ (fiberInv α β)^[n] x)) :=
      ⟨-critPt α, by rintro _ ⟨n, rfl⟩; exact (hstay n).1⟩
    set L := ⨅ n : ℕ, (fiberInv α β)^[n] x
    have hL : Tendsto (fun n : ℕ ↦ (fiberInv α β)^[n] x) atTop (𝓝 L) :=
      tendsto_atTop_ciInf hanti hbdd
    have hL_icc : L ∈ Set.Icc (-critPt α) (critPt α) :=
      ⟨le_ciInf fun n ↦ (hstay n).1, ciInf_le hbdd 0 |>.trans hx.2⟩
    rwa [hcont_fix L hL_icc hL] at hL
  · have hinv_le : ∀ n : ℕ, (fiberInv α β)^[n] x ≤ unforcedRepeller α β := by
      intro n
      induction n with
      | zero => exact hxr.le
      | succ k ih =>
        rw [iterate_succ_apply', ← fiberInv_unforcedRepeller hα hβ]
        exact (strictMonoOn_fiberInv hα0 β).monotoneOn
          (Icc_critPt_subset_rangeIoo hα hβ (hstay k))
          (Icc_critPt_subset_rangeIoo hα hβ hr_icc) ih
    have hmono : Monotone (fun n : ℕ ↦ (fiberInv α β)^[n] x) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rw [iterate_succ_apply']
      have hn_icc := hstay n
      have hgap : β ≤ fixedGap α ((fiberInv α β)^[n] x) := by
        have hr_fix := unforcedMap_unforcedRepeller hα hβ
        have hr_gap : fixedGap α (unforcedRepeller α β) = β := by
          rw [unforcedMap_def] at hr_fix; rw [fixedGap_def]; linarith
        have hgap_le := (strictAntiOn_fixedGap_Icc hα).antitoneOn hn_icc hr_icc (hinv_le n)
        linarith
      have hmap_le : unforcedMap α β ((fiberInv α β)^[n] x) ≤ (fiberInv α β)^[n] x := by
        linarith [sub_self_eq_beta_sub_fixedGap α β ((fiberInv α β)^[n] x)]
      calc (fiberInv α β)^[n] x
          = fiberInv α β (unforcedMap α β ((fiberInv α β)^[n] x)) :=
            (fiberInv_unforcedMap hα0 _ _).symm
        _ ≤ fiberInv α β ((fiberInv α β)^[n] x) :=
            (strictMonoOn_fiberInv hα0 β).monotoneOn
              (unforcedMap_mem_rangeIoo hα0 β _)
              (Icc_critPt_subset_rangeIoo hα hβ hn_icc) hmap_le
    have hbdd : BddAbove (Set.range (fun n : ℕ ↦ (fiberInv α β)^[n] x)) :=
      ⟨critPt α, by rintro _ ⟨n, rfl⟩; exact (hstay n).2⟩
    set L := ⨆ n : ℕ, (fiberInv α β)^[n] x
    have hL : Tendsto (fun n : ℕ ↦ (fiberInv α β)^[n] x) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hmono hbdd
    have hL_icc : L ∈ Set.Icc (-critPt α) (critPt α) :=
      ⟨hx.1.trans (le_ciSup hbdd 0), ciSup_le fun n ↦ (hstay n).2⟩
    rwa [hcont_fix L hL_icc hL] at hL

end Papers.arxiv_2405_11680
