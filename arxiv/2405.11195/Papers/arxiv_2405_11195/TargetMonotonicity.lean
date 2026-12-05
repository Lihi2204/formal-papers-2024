module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11195.TargetDifferentiability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-!
# Monotonicity of Statistical Target Distances

Secant-line monotonicity for binary single-class target distances, partial-derivative sign bounds
for `closedForm2DPartialW` and `closedForm2DPartialU`, coordinate-wise monotonicity of
`closedFormDist`, mass monotonicity across `StdSimplex` (including KL), and `Fin 3` witnesses.
Corresponds to `main.tex` (`arXiv:2405.11195v1`), Appendix
`\label{APP:stat_dist}` (`\label{lemma_nondecreasing}` and `\label{general_properties}`).
Errata: None.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2405_11195

/-! ### 1. Binary Secant-Line Representation and Single-Class Monotonicity -/

section SecantLineAndBinary

/-- Secant line $S_g(\alpha, \beta; \gamma)$ through $(\alpha, g(\alpha))$ and
$(\beta, g(\beta))$ evaluated at $\gamma$, written in point-slope form around $\beta$. -/
def secantLine (g : ℝ → ℝ) (α β γ : ℝ) : ℝ :=
  (γ - β) * ((g β - g α) / (β - α)) + g β

/-- Definitional expansion of `secantLine`. -/
theorem secantLine_def (g : ℝ → ℝ) (α β γ : ℝ) :
    secantLine g α β γ = (γ - β) * ((g β - g α) / (β - α)) + g β := by rfl

/-- Degenerate secant line when both endpoints coincide. -/
@[simp]
theorem secantLine_diag (g : ℝ → ℝ) (a γ : ℝ) : secantLine g a a γ = g a := by simp [secantLine_def]

/-- Point-slope representation of `secantLine` centered at the left endpoint `α` when `α ≠ β`. -/
theorem secantLine_eq_pointSlope_alpha (g : ℝ → ℝ) {α β : ℝ} (hne : α ≠ β) (γ : ℝ) :
    secantLine g α β γ = (γ - α) * ((g β - g α) / (β - α)) + g α := by
  rw [secantLine_def]; field_simp [sub_ne_zero.mpr hne.symm]; ring

/-- Binary $f$-divergence secant-line identity: for `0 < a < 1` and `b < a`,
`b / a < 1 < (1 - b) / (1 - a)` and `a * f (b / a) + (1 - a) * f ((1 - b) / (1 - a))` equals
`secantLine f (b / a) ((1 - b) / (1 - a)) 1`. -/
theorem binaryDiv_eq_secantLine (f : ℝ → ℝ) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hba : b < a) :
    (b / a < 1 ∧ 1 < (1 - b) / (1 - a)) ∧
      a * f (b / a) + (1 - a) * f ((1 - b) / (1 - a)) =
        secantLine f (b / a) ((1 - b) / (1 - a)) 1 := by
  have ha1' : 0 < 1 - a := sub_pos.mpr ha1
  refine ⟨⟨(div_lt_one ha0).mpr hba, (one_lt_div ha1').mpr (by linarith)⟩, ?_⟩
  rw [secantLine_def, show (1 - b) / (1 - a) - b / a = (a - b) / (a * (1 - a)) by
    field_simp [ha0.ne', ha1'.ne']; ring,
    show 1 - (1 - b) / (1 - a) = -(a - b) / (1 - a) by field_simp [ha1'.ne']; ring]
  field_simp [ha0.ne', ha1'.ne', sub_ne_zero.mpr hba.ne']; ring

/-- Monotonicity of `secantLine g α β γ` in `β` when `g` is convex on `s`, `α < β ≤ β'`, and
`α ≤ γ`. -/
theorem secantLine_mono_right {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {α β β' γ : ℝ} (hα : α ∈ s) (hβ : β ∈ s) (hβ' : β' ∈ s)
    (hαβ : α < β) (hββ' : β ≤ β') (hαγ : α ≤ γ) :
    secantLine g α β γ ≤ secantLine g α β' γ := by
  rw [secantLine_eq_pointSlope_alpha g hαβ.ne,
    secantLine_eq_pointSlope_alpha g (hαβ.trans_le hββ').ne]
  linarith [mul_le_mul_of_nonneg_left
    (hg.secant_mono hα hβ hβ' hαβ.ne' (hαβ.trans_le hββ').ne' hββ') (sub_nonneg.mpr hαγ)]

/-- Antitonicity of `secantLine g α β γ` in `α` when `g` is convex on `s`, `α ≤ α' < β`, and
`γ ≤ β`. -/
theorem secantLine_anti_left {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {α α' β γ : ℝ} (hα : α ∈ s) (hα' : α' ∈ s) (hβ : β ∈ s)
    (hαα' : α ≤ α') (hα'β : α' < β) (hγβ : γ ≤ β) :
    secantLine g α' β γ ≤ secantLine g α β γ := by
  have h := hg.secant_mono hβ hα hα' (hαα'.trans_lt hα'β).ne hα'β.ne hαα'
  rw [show (g α - g β) / (α - β) = (g β - g α) / (β - α) by rw [← neg_div_neg_eq, neg_sub,
    neg_sub], show (g α' - g β) / (α' - β) = (g β - g α') / (β - α') by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]] at h
  rw [secantLine_def, secantLine_def]
  linarith [mul_le_mul_of_nonpos_left h (sub_nonpos.mpr hγβ)]

private lemma binary_pmfFDiv_eq_ofReal {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {y z : StdSimplex ℝ (Fin 2)} (hz0 : 0 < z.weights 0) (hz1 : z.weights 0 < 1) :
    pmfFDiv f (simplexToPMF y) (simplexToPMF z) =
      ENNReal.ofReal (z.weights 0 * f (y.weights 0 / z.weights 0) +
        (1 - z.weights 0) * f ((1 - y.weights 0) / (1 - z.weights 0))) := by
  have hz1_pos : 0 < z.weights 1 := by linarith [show z.weights 0 + z.weights 1 = 1 by simp]
  have hsub : (simplexToPMF y).support ⊆ (simplexToPMF z).support := fun i _ ↦ by
    rw [mem_support_simplexToPMF_iff]; fin_cases i <;> [exact hz0; exact hz1_pos]
  rw [pmfFDiv_eq_ofReal_sum (hf_cvx.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf1 hf0 hsub]
  congr 1; rw [Fin.sum_univ_two,
    ite_eq_right_iff.mpr fun h ↦ absurd h
      ((PMF.mem_support_iff _ 0).mp ((mem_support_simplexToPMF_iff z 0).mpr hz0)),
    ite_eq_right_iff.mpr fun h ↦ absurd h
      ((PMF.mem_support_iff _ 1).mp ((mem_support_simplexToPMF_iff z 1).mpr hz1_pos))]
  simp only [toReal_simplexToPMF_apply]
  rw [show z.weights 1 = 1 - z.weights 0 by linarith [show z.weights 0 + z.weights 1 = 1 by simp],
    show y.weights 1 = 1 - y.weights 0 by linarith [show y.weights 0 + y.weights 1 = 1 by simp]]

private lemma secantLine_binary_threshold_mono {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hd0 : 0 < d) (hd1 : d < 1)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    secantLine f (b / c) ((1 - b) / (1 - c)) 1 ≤ secantLine f (a / d) ((1 - a) / (1 - d)) 1 := by
  have hc1' : 0 < 1 - c := sub_pos.mpr hc1
  have hd1' : 0 < 1 - d := sub_pos.mpr hd1
  have hsc := (binaryDiv_eq_secantLine f hc0 hc1 hbc).1
  have hsd := (binaryDiv_eq_secantLine f hd0 hd1 (hab.trans_lt (hbc.trans_le hcd))).1
  exact (secantLine_anti_left hf_cvx (mem_Ici.mpr (div_nonneg ha0 hd0.le))
      (mem_Ici.mpr (div_nonneg hb0 hc0.le)) (mem_Ici.mpr (div_nonneg (by linarith) hc1'.le))
      ((div_le_div_of_nonneg_left ha0 hc0 hcd).trans (div_le_div_of_nonneg_right hab hc0.le))
      (hsc.1.trans hsc.2) hsc.2.le).trans
    (secantLine_mono_right hf_cvx (mem_Ici.mpr (div_nonneg ha0 hd0.le))
      (mem_Ici.mpr (div_nonneg (by linarith) hc1'.le))
      (mem_Ici.mpr (div_nonneg (by linarith) hd1'.le)) (hsd.1.trans hsc.2)
      ((div_le_div_of_nonneg_right (by linarith) hc1'.le).trans
        (div_le_div_of_nonneg_left (by linarith) hd1' (by linarith))) hsd.1.le)

/-- Secant-line lower bound in the binary setting: when `y.weights 0 < p < 1`, the secant line
through `(y.weights 0 / p, (1 - y.weights 0) / (1 - p))` at `1` lower-bounds
`pmfFDiv f (simplexToPMF y) (simplexToPMF z)` for every `z ∈ desirableClassTarget 0 p`. -/
theorem binary_pmfFDiv_ge_secantLine_at_threshold {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y z : StdSimplex ℝ (Fin 2)} (hy : y.weights 0 < p)
    (hz : z ∈ desirableClassTarget (0 : Fin 2) p) :
    ENNReal.ofReal (secantLine f (y.weights 0 / p) ((1 - y.weights 0) / (1 - p)) 1) ≤
      pmfFDiv f (simplexToPMF y) (simplexToPMF z) := by
  rw [mem_desirableClassTarget_iff] at hz
  rcases eq_or_lt_of_le (z.weights_apply_le_one 0) with hz_top | hz_lt
  · have hnot : ¬ (simplexToPMF y).support ⊆ (simplexToPMF z).support := fun hsub ↦ by
      linarith [(mem_support_simplexToPMF_iff z 1).mp (hsub ((mem_support_simplexToPMF_iff y 1).mpr
        (by linarith [show y.weights 0 + y.weights 1 = 1 by simp]))),
        show z.weights 0 + z.weights 1 = 1 by simp]
    rw [pmfFDiv_of_not_support_subset f hnot]; exact le_top
  · have hz0_pos : 0 < z.weights 0 := hp0.trans_le hz
    rw [binary_pmfFDiv_eq_ofReal hf_cvx hf1 hf0 hz0_pos hz_lt,
      (binaryDiv_eq_secantLine f hz0_pos hz_lt (hy.trans_le hz)).2]
    exact ENNReal.ofReal_le_ofReal (secantLine_binary_threshold_mono hf_cvx
      (y.weights_nonneg 0) (y.weights_apply_le_one 0) (y.weights_nonneg 0)
      (y.weights_apply_le_one 0) hp0 hp1 hz0_pos hz_lt le_rfl hy hz)

/-- Secant-line closed form of `realTargetDistance` for `desirableClassTarget w p`. -/
theorem binary_desirable_closedForm_eq_secantLine {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : ι) (y : StdSimplex ℝ ι) :
    realTargetDistance f y (desirableClassTarget w p) =
      if p ≤ y.weights w then 0
      else secantLine f (y.weights w / p) ((1 - y.weights w) / (1 - p)) 1 := by
  rw [realTargetDistance_desirableClassTarget hf_cvx hf1 hf0 hp0 hp1 w y]
  split_ifs with hpw
  · rfl
  · exact (binaryDiv_eq_secantLine f hp0 hp1 (lt_of_not_ge hpw)).2

/-- Antitonicity of `realTargetDistance` to `desirableClassTarget w p` with respect to
`y.weights w`, proved via secant-line monotonicity. -/
theorem realTargetDistance_desirableClassTarget_antitone {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : ι) {y₁ y₂ : StdSimplex ℝ ι} (hle : y₁.weights w ≤ y₂.weights w) :
    realTargetDistance f y₂ (desirableClassTarget w p) ≤
      realTargetDistance f y₁ (desirableClassTarget w p) := by
  by_cases h₂ : p ≤ y₂.weights w
  · rw [realTargetDistance_desirableClassTarget hf_cvx hf1 hf0 hp0 hp1 w y₂,
      ite_eq_left_iff.mpr fun h ↦ absurd h₂ h, realTargetDistance_def]
    exact ENNReal.toReal_nonneg
  · rw [binary_desirable_closedForm_eq_secantLine hf_cvx hf1 hf0 hp0 hp1 w y₁,
      binary_desirable_closedForm_eq_secantLine hf_cvx hf1 hf0 hp0 hp1 w y₂,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hle.trans_lt (lt_of_not_ge h₂))),
      ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
    exact secantLine_binary_threshold_mono hf_cvx (y₁.weights_nonneg w)
      (y₁.weights_apply_le_one w) (y₂.weights_nonneg w) (y₂.weights_apply_le_one w)
      hp0 hp1 hp0 hp1 hle (lt_of_not_ge h₂) le_rfl

/-- Extended-real antitonicity of `targetDistance` to `desirableClassTarget w p` with respect
to `y.weights w`. -/
theorem targetDistance_desirableClassTarget_antitone {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : ι) {y₁ y₂ : StdSimplex ℝ ι} (hle : y₁.weights w ≤ y₂.weights w) :
    targetDistance f y₂ (desirableClassTarget w p) ≤
      targetDistance f y₁ (desirableClassTarget w p) := by
  rw [targetDistance_desirableClassTarget hf_cvx hf1 hf0 hp0 hp1 w y₁,
    targetDistance_desirableClassTarget hf_cvx hf1 hf0 hp0 hp1 w y₂]
  have hle' := realTargetDistance_desirableClassTarget_antitone hf_cvx hf1 hf0 hp0 hp1 w hle
  rw [realTargetDistance_desirableClassTarget hf_cvx hf1 hf0 hp0 hp1 w y₁,
    realTargetDistance_desirableClassTarget hf_cvx hf1 hf0 hp0 hp1 w y₂] at hle'
  exact ENNReal.ofReal_le_ofReal hle'

/-- Binary (`Fin 2`) specialization of single-class target-distance antitonicity. -/
theorem binary_targetDistance_antitone {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y₁ y₂ : StdSimplex ℝ (Fin 2)} (hle : y₁.weights 0 ≤ y₂.weights 0) :
    realTargetDistance f y₂ (desirableClassTarget (0 : Fin 2) p) ≤
        realTargetDistance f y₁ (desirableClassTarget (0 : Fin 2) p) ∧
      targetDistance f y₂ (desirableClassTarget (0 : Fin 2) p) ≤
        targetDistance f y₁ (desirableClassTarget (0 : Fin 2) p) :=
  ⟨realTargetDistance_desirableClassTarget_antitone hf_cvx hf1 hf0 hp0 hp1 0 hle,
    targetDistance_desirableClassTarget_antitone hf_cvx hf1 hf0 hp0 hp1 0 hle⟩

end SecantLineAndBinary

/-! ### 2. Partial Derivative Sign Bounds, Coordinate Monotonicity, and Simplex Monotonicity -/

section PartialSignBounds

private lemma regionD_w_ineq_of_not_cases {q sw su : ℝ} (hq0 : 0 < q) {p : ℝ} (hp1 : p < 1)
    (hnA : ¬ (p ≤ sw ∧ su ≤ q)) (hnB : ¬ (sw < p ∧ su ≤ (1 - sw) * (q / (1 - p))))
    (hnC : ¬ (q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw)) : sw < (1 - su) * (p / (1 - q)) := by
  refine lt_of_not_ge fun hle ↦ hnC ⟨?_, hle⟩
  by_contra hsu_le
  rcases lt_or_ge sw p with hsw | hsw
  · exact hnB ⟨hsw, (not_lt.mp hsu_le).trans (le_of_lt (by
      simpa [div_mul_eq_mul_div, mul_div_assoc] using
        mul_lt_mul_of_pos_right ((one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)) hq0))⟩
  · exact hnA ⟨hsw, not_lt.mp hsu_le⟩

private lemma regionD_u_ineq_of_not_cases {p q sw su : ℝ} (hq0 : 0 < q) (hp1 : p < 1)
    (hnA : ¬ (p ≤ sw ∧ su ≤ q)) (hnB : ¬ (sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)))) :
    (1 - sw) * (q / (1 - p)) < su := by
  by_contra hle
  rcases lt_or_ge sw p with hsw | hsw
  · exact hnB ⟨hsw, not_lt.mp hle⟩
  · have hp1' : 0 < 1 - p := sub_pos.mpr hp1
    exact hnA ⟨hsw, (not_lt.mp hle).trans ((mul_le_mul_of_nonneg_right (by linarith)
      (div_pos hq0 hp1').le).trans_eq (mul_div_cancel₀ q hp1'.ne'))⟩

private lemma closedForm2DPartialW_nonpos_on {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : MonotoneOn (deriv f) s) {p q sw su : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hmw : sw / p ∈ s)
    (hmB : sw < p → su ≤ (1 - sw) * (q / (1 - p)) → (1 - sw) / (1 - p) ∈ s)
    (hmD : ¬ (p ≤ sw ∧ su ≤ q) → ¬ (sw < p ∧ su ≤ (1 - sw) * (q / (1 - p))) →
      ¬ (q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw) → (1 - sw - su) / (1 - p - q) ∈ s) :
    closedForm2DPartialW f p q sw su ≤ 0 := by
  rw [closedForm2DPartialW_def]; split_ifs with hA hB hC
  · exact le_rfl
  · exact sub_nonpos.mpr (hmono hmw (hmB hB.1 hB.2) (le_of_lt (((div_lt_one hp0).mpr hB.1).trans
      ((one_lt_div (by linarith : 0 < 1 - p)).mpr (by linarith [hB.1])))))
  · exact le_rfl
  · refine sub_nonpos.mpr (hmono hmw (hmD hA hB hC) ?_)
    have hlt := regionD_w_ineq_of_not_cases hq0 (by linarith) hA hB hC
    have hmul : sw * (1 - q) < (1 - su) * p :=
      (lt_div_iff₀ (by linarith [hp0, hpq] : 0 < 1 - q)).mp (by simpa [mul_div_assoc] using hlt)
    rw [div_le_div_iff₀ hp0 (by linarith : 0 < 1 - p - q)]; linarith

private lemma closedForm2DPartialU_nonneg_on {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : MonotoneOn (deriv f) s) {p q sw su : ℝ} (hq0 : 0 < q)
    (hpq : p + q < 1) (hmu : su / q ∈ s)
    (hq1C : q < su → (1 - su) * (p / (1 - q)) ≤ sw → q < 1)
    (hmC : q < su → (1 - su) * (p / (1 - q)) ≤ sw → (1 - su) / (1 - q) ∈ s)
    (hmD : ¬ (p ≤ sw ∧ su ≤ q) → ¬ (sw < p ∧ su ≤ (1 - sw) * (q / (1 - p))) →
      ¬ (q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw) → (1 - sw - su) / (1 - p - q) ∈ s) :
    0 ≤ closedForm2DPartialU f p q sw su := by
  rw [closedForm2DPartialU_def]; split_ifs with hA hB hC
  · exact le_rfl
  · exact le_rfl
  · exact sub_nonneg.mpr (hmono (hmC hC.1 hC.2) hmu (le_of_lt (((div_lt_one (sub_pos.mpr
      (hq1C hC.1 hC.2))).mpr (by linarith [hC.1])).trans ((one_lt_div hq0).mpr hC.1))))
  · refine sub_nonneg.mpr (hmono (hmD hA hB hC) hmu ?_)
    have hlt := regionD_u_ineq_of_not_cases hq0 (by linarith) hA hB
    have hmul : (1 - sw) * q < su * (1 - p) :=
      (div_lt_iff₀ (by linarith : 0 < 1 - p)).mp (by simpa [mul_div_assoc] using hlt)
    rw [div_le_div_iff₀ (by linarith : 0 < 1 - p - q) hq0]; linarith

/-- Global nonpositivity of `closedForm2DPartialW` for convex differentiable `f : ℝ → ℝ`. -/
theorem closedForm2DPartialW_nonpos {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (sw su : ℝ) : closedForm2DPartialW f p q sw su ≤ 0 :=
  closedForm2DPartialW_nonpos_on (hf_cvx.monotoneOn_deriv fun z _ ↦ hf_diff z)
    hp0 hq0 hpq (mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ _ ↦ mem_univ _)

/-- Global nonnegativity of `closedForm2DPartialU` for convex differentiable `f : ℝ → ℝ`. -/
theorem closedForm2DPartialU_nonneg {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (sw su : ℝ) : 0 ≤ closedForm2DPartialU f p q sw su :=
  closedForm2DPartialU_nonneg_on (hf_cvx.monotoneOn_deriv fun z _ ↦ hf_diff z)
    hq0 hpq (mem_univ _) (fun _ _ ↦ by linarith) (fun _ _ ↦ mem_univ _) (fun _ _ _ ↦ mem_univ _)

/-- Nonpositivity of `closedForm2DPartialW` on `posMass2D` when `f` is convex and
differentiable on `(0, ∞)`. -/
theorem closedForm2DPartialW_nonpos_of_pos {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) {v : ℝ × ℝ} (hv : v ∈ posMass2D) :
    closedForm2DPartialW f p q v.1 v.2 ≤ 0 := by
  rw [posMass2D_def] at hv
  exact closedForm2DPartialW_nonpos_on
    (hf_cvx.monotoneOn_deriv fun z hz ↦ (hf_diff z hz).differentiableAt (isOpen_Ioi.mem_nhds hz))
    hp0 hq0 hpq (mem_Ioi.mpr (div_pos hv.1 hp0))
    (fun _ _ ↦ mem_Ioi.mpr (div_pos (by linarith [hv.2.1, hv.2.2]) (by linarith)))
    (fun _ _ _ ↦ mem_Ioi.mpr (div_pos (by linarith [hv.2.2]) (by linarith)))

/-- Nonnegativity of `closedForm2DPartialU` on `posMass2D` when `f` is convex and
differentiable on `(0, ∞)`. -/
theorem closedForm2DPartialU_nonneg_of_pos {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {p q : ℝ} (hq0 : 0 < q)
    (hpq : p + q < 1) {v : ℝ × ℝ} (hv : v ∈ posMass2D) :
    0 ≤ closedForm2DPartialU f p q v.1 v.2 := by
  rw [posMass2D_def] at hv
  exact closedForm2DPartialU_nonneg_on
    (hf_cvx.monotoneOn_deriv fun z hz ↦ (hf_diff z hz).differentiableAt (isOpen_Ioi.mem_nhds hz))
    hq0 hpq (mem_Ioi.mpr (div_pos hv.2.1 hq0)) (fun h _ ↦ by linarith [hv.1, hv.2.2, h])
    (fun h _ ↦ mem_Ioi.mpr (div_pos (by linarith [hv.1, hv.2.2]) (by linarith [hv.1, hv.2.2, h])))
    (fun _ _ _ ↦ mem_Ioi.mpr (div_pos (by linarith [hv.2.2]) (by linarith)))

private lemma convexOn_mul_log_Ioi : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t) :=
  Real.convexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi 0)

private lemma differentiableOn_mul_log_Ioi :
    DifferentiableOn ℝ (fun t : ℝ ↦ t * Real.log t) (Set.Ioi 0) :=
  differentiableOn_id.mul (Real.differentiableOn_log.mono fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))

/-- Nonpositivity of `closedForm2DPartialW` on `posMass2D` for KL divergence `t * Real.log t`. -/
theorem closedForm2DPartialW_kl_nonpos_of_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) {v : ℝ × ℝ} (hv : v ∈ posMass2D) :
    closedForm2DPartialW (fun t : ℝ ↦ t * Real.log t) p q v.1 v.2 ≤ 0 :=
  closedForm2DPartialW_nonpos_of_pos convexOn_mul_log_Ioi differentiableOn_mul_log_Ioi
    hp0 hq0 hpq hv

/-- Nonnegativity of `closedForm2DPartialU` on `posMass2D` for KL divergence `t * Real.log t`. -/
theorem closedForm2DPartialU_kl_nonneg_of_pos {p q : ℝ} (hq0 : 0 < q) (hpq : p + q < 1)
    {v : ℝ × ℝ} (hv : v ∈ posMass2D) :
    0 ≤ closedForm2DPartialU (fun t : ℝ ↦ t * Real.log t) p q v.1 v.2 :=
  closedForm2DPartialU_nonneg_of_pos convexOn_mul_log_Ioi differentiableOn_mul_log_Ioi hq0 hpq hv

end PartialSignBounds

section CoordinateAndSimplexMonotonicity

private lemma classMass_update_notMem {ι : Type*} [DecidableEq ι] (S : Finset ι) (y : ι → ℝ)
    {i : ι} (hi : i ∉ S) (t : ℝ) : classMass S (Function.update y i t) = classMass S y := by
  rw [classMass_def, classMass_def]
  exact Finset.sum_congr rfl fun j hj ↦
    Function.update_of_ne (fun hji ↦ by subst hji; exact hi hj) t y

private lemma update_update_self {ι : Type*} [DecidableEq ι] (y : ι → ℝ) (i : ι) (t s : ℝ) :
    Function.update (Function.update y i t) i s = Function.update y i s := by
  ext j; by_cases hji : j = i <;> simp [hji]

private lemma classMass_update_affine {ι : Type*} [DecidableEq ι] (S : Finset ι) (y : ι → ℝ)
    (i : ι) {a b x z : ℝ} (hab : a + b = 1) :
    classMass S (Function.update y i (a * x + b * z)) =
      a * classMass S (Function.update y i x) + b * classMass S (Function.update y i z) := by
  simp only [classMass_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp only [Function.update_of_ne hji]
    calc y j = (a + b) * y j := by rw [hab, one_mul]
      _ = a * y j + b * y j := by ring

private lemma convex_update_valid2D {ι : Type*} [DecidableEq ι] (W U : Finset ι)
    (y : ι → ℝ) (i : ι) :
    Convex ℝ {t : ℝ | 0 ≤ classMass W (Function.update y i t) ∧
      0 ≤ classMass U (Function.update y i t) ∧
      classMass W (Function.update y i t) + classMass U (Function.update y i t) ≤ 1} :=
  fun _ hx _ hz _ _ ha hb hab ↦ by
    simp only [mem_ofPred_eq, smul_eq_mul, classMass_update_affine _ y i hab] at hx hz ⊢
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hz.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hz.2.1), by nlinarith [hx.2.2, hz.2.2]⟩

/-- Coordinate antitonicity of `closedFormDist` on the valid two-dimensional simplex locus in
any desirable class `i ∈ W` when `f` is convex and differentiable on `ℝ`. -/
theorem closedFormDist_antitone_desirable_coord {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hf1 : f 1 = 0) {W U : Finset ι} (hWU : ∀ j, j ∈ W → j ∈ U → False)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : ι → ℝ) {i : ι} (hi : i ∈ W)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ classMass W (Function.update y i t₁) ∧
      0 ≤ classMass U (Function.update y i t₁) ∧
      classMass W (Function.update y i t₁) + classMass U (Function.update y i t₁) ≤ 1)
    (ht₂ : 0 ≤ classMass W (Function.update y i t₂) ∧
      0 ≤ classMass U (Function.update y i t₂) ∧
      classMass W (Function.update y i t₂) + classMass U (Function.update y i t₂) ≤ 1)
    (hle : t₁ ≤ t₂) :
    closedFormDist f W U p q (Function.update y i t₂) ≤
      closedFormDist f W U p q (Function.update y i t₁) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun s ↦ closedFormDist f W U p q (Function.update y i s))
      (closedForm2DPartialW f p q (classMass W (Function.update y i t))
        (classMass U (Function.update y i t))) t := fun t ↦ by
    have hd := hasDerivAt_closedFormDist_desirable hf_diff hf1 hWU hp0 hq0 hpq
      (Function.update y i t) hi
    rwa [show (fun s ↦ closedFormDist f W U p q (Function.update (Function.update y i t) i s)) =
      fun s ↦ closedFormDist f W U p q (Function.update y i s) from
      funext fun s ↦ congrArg _ (update_update_self y i t s), Function.update_self] at hd
  exact (antitoneOn_of_deriv_nonpos (convex_update_valid2D W U y i)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hg t).deriv ▸ closedForm2DPartialW_nonpos hf_cvx hf_diff hp0 hq0 hpq _ _))
    ht₁ ht₂ hle

/-- Coordinate monotonicity of `closedFormDist` on the valid two-dimensional simplex locus in any
undesirable class `i ∈ U` when `f` is convex and differentiable on `ℝ`. -/
theorem closedFormDist_mono_undesirable_coord {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hf1 : f 1 = 0) {W U : Finset ι} (hWU : ∀ j, j ∈ W → j ∈ U → False)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : ι → ℝ) {i : ι} (hi : i ∈ U)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ classMass W (Function.update y i t₁) ∧
      0 ≤ classMass U (Function.update y i t₁) ∧
      classMass W (Function.update y i t₁) + classMass U (Function.update y i t₁) ≤ 1)
    (ht₂ : 0 ≤ classMass W (Function.update y i t₂) ∧
      0 ≤ classMass U (Function.update y i t₂) ∧
      classMass W (Function.update y i t₂) + classMass U (Function.update y i t₂) ≤ 1)
    (hle : t₁ ≤ t₂) :
    closedFormDist f W U p q (Function.update y i t₁) ≤
      closedFormDist f W U p q (Function.update y i t₂) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun s ↦ closedFormDist f W U p q (Function.update y i s))
      (closedForm2DPartialU f p q (classMass W (Function.update y i t))
        (classMass U (Function.update y i t))) t := fun t ↦ by
    have hd := hasDerivAt_closedFormDist_undesirable hf_diff hf1 hWU hp0 hq0 hpq
      (Function.update y i t) hi
    rwa [show (fun s ↦ closedFormDist f W U p q (Function.update (Function.update y i t) i s)) =
      fun s ↦ closedFormDist f W U p q (Function.update y i s) from
      funext fun s ↦ congrArg _ (update_update_self y i t s), Function.update_self] at hd
  exact (monotoneOn_of_deriv_nonneg (convex_update_valid2D W U y i)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hg t).deriv ▸ closedForm2DPartialU_nonneg hf_cvx hf_diff hp0 hq0 hpq _ _))
    ht₁ ht₂ hle

/-- Neutral-coordinate invariance: updating any neutral class `i ∈ neutralClasses W U` leaves
`closedFormDist f W U p q` unchanged. -/
theorem closedFormDist_update_neutral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (W U : Finset ι) (p q : ℝ) (y : ι → ℝ) {i : ι}
    (hi : i ∈ neutralClasses W U) (t : ℝ) :
    closedFormDist f W U p q (Function.update y i t) = closedFormDist f W U p q y := by
  obtain ⟨hiW, hiU⟩ := mem_neutralClasses_iff.mp hi
  rw [closedFormDist_def, closedFormDist_def, classMass_update_notMem W y hiW,
    classMass_update_notMem U y hiU]

private lemma closedForm2D_antitone_sw_pos {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {sw₁ sw₂ su : ℝ} (h1 : (sw₁, su) ∈ posMass2D) (h2 : (sw₂, su) ∈ posMass2D)
    (hle : sw₁ ≤ sw₂) : closedForm2D f p q sw₂ su ≤ closedForm2D f p q sw₁ su := by
  rw [posMass2D_def] at h1 h2
  have hv : ∀ t ∈ Set.Ioo 0 (1 - su), (t, su) ∈ posMass2D := fun t ht ↦ by
    rw [posMass2D_def]; exact ⟨ht.1, h1.2.1, by linarith [ht.2]⟩
  have hd : ∀ t ∈ Set.Ioo 0 (1 - su), HasDerivAt (fun s ↦ closedForm2D f p q s su)
      (closedForm2DPartialW f p q t su) t := fun t ht ↦ by
    simpa [Function.comp_def] using (hasFDerivAt_closedForm2D_of_pos hf_diff hf1 hp0 hq0 hpq
      (hv t ht)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t su))
  exact (antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 - su))
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ closedForm2DPartialW_nonpos_of_pos hf_cvx
      hf_diff hp0 hq0 hpq (hv t (interior_subset ht))))
    ⟨h1.1, by linarith [h1.2.2]⟩ ⟨h2.1, by linarith [h2.2.2]⟩ hle

private lemma closedForm2D_mono_su_pos {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {sw su₁ su₂ : ℝ} (h1 : (sw, su₁) ∈ posMass2D) (h2 : (sw, su₂) ∈ posMass2D)
    (hle : su₁ ≤ su₂) : closedForm2D f p q sw su₁ ≤ closedForm2D f p q sw su₂ := by
  rw [posMass2D_def] at h1 h2
  have hv : ∀ t ∈ Set.Ioo 0 (1 - sw), (sw, t) ∈ posMass2D := fun t ht ↦ by
    rw [posMass2D_def]; exact ⟨h1.1, ht.1, by linarith [ht.2]⟩
  have hd : ∀ t ∈ Set.Ioo 0 (1 - sw), HasDerivAt (fun s ↦ closedForm2D f p q sw s)
      (closedForm2DPartialU f p q sw t) t := fun t ht ↦ by
    simpa [Function.comp_def] using (hasFDerivAt_closedForm2D_of_pos hf_diff hf1 hp0 hq0 hpq
      (hv t ht)).comp_hasDerivAt t ((hasDerivAt_const t sw).prodMk (hasDerivAt_id t))
  exact (monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 - sw))
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ closedForm2DPartialU_nonneg_of_pos hf_cvx
      hf_diff hq0 hpq (hv t (interior_subset ht))))
    ⟨h1.2.1, by linarith [h1.2.2]⟩ ⟨h2.2.1, by linarith [h2.2.2]⟩ hle

/-- Global antitonicity of `closedForm2D f p q sw su` in `sw` when `f` is convex and
differentiable on `ℝ` with `f 1 = 0`. -/
theorem closedForm2D_antitone_sw_univ {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) {sw₁ sw₂ : ℝ} (hle : sw₁ ≤ sw₂) (su : ℝ) :
    closedForm2D f p q sw₂ su ≤ closedForm2D f p q sw₁ su :=
  antitone_of_hasDerivAt_nonpos
    (fun t ↦ by
      simpa [Function.comp_def] using (hasFDerivAt_closedForm2D hf_diff hf1 hp0 hq0 hpq
        (t, su)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t su)))
    (fun t ↦ closedForm2DPartialW_nonpos hf_cvx hf_diff hp0 hq0 hpq t su) hle

/-- Global monotonicity of `closedForm2D f p q sw su` in `su` when `f` is convex and
differentiable on `ℝ` with `f 1 = 0`. -/
theorem closedForm2D_mono_su_univ {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (sw : ℝ) {su₁ su₂ : ℝ} (hle : su₁ ≤ su₂) :
    closedForm2D f p q sw su₁ ≤ closedForm2D f p q sw su₂ :=
  monotone_of_hasDerivAt_nonneg
    (fun t ↦ by
      simpa [Function.comp_def] using (hasFDerivAt_closedForm2D hf_diff hf1 hp0 hq0 hpq
        (sw, t)).comp_hasDerivAt t ((hasDerivAt_const t sw).prodMk (hasDerivAt_id t)))
    (fun t ↦ closedForm2DPartialU_nonneg hf_cvx hf_diff hp0 hq0 hpq sw t) hle

private lemma eventually_Ioo_nhdsWithin_zero : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
  eventually_mem_nhdsWithin.and ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)

private lemma interior_ray_posMass2D {sw su t : ℝ} (h0 : 0 ≤ sw) (h1 : 0 ≤ su)
    (hsum : sw + su ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * sw + t * (1 / 3), (1 - t) * su + t * (1 / 3)) ∈ posMass2D := by
  rw [posMass2D_def]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma tendsto_closedForm2D_interior_ray {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) {sw su : ℝ} (hmem : 0 ≤ sw ∧ 0 ≤ su ∧ sw + su ≤ 1) :
    Tendsto (fun t : ℝ ↦ closedForm2D f p q ((1 - t) * sw + t * (1 / 3))
      ((1 - t) * su + t * (1 / 3))) (𝓝[>] 0) (𝓝 (closedForm2D f p q sw su)) := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * sw + t * (1 / 3), (1 - t) * su + t * (1 / 3))
  have hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 (sw, su)) := by
    simpa [show γ 0 = (sw, su) by simp [γ]] using
      ((by fun_prop : Continuous γ).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact (continuousOn_closedForm2D_simplex hf_cont hf1 hp0 hq0 hpq (sw, su) hmem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_lim
      (eventually_Ioo_nhdsWithin_zero.mono fun t ⟨ht0, ht1⟩ ↦ by
        have hp := interior_ray_posMass2D hmem.1 hmem.2.1 hmem.2.2 ht0 ht1
        rw [posMass2D_def] at hp; exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩))

/-- Antitonicity of `closedForm2D f p q sw su` in `sw` across the closed two-dimensional simplex
`{(sw, su) | 0 ≤ sw ∧ 0 ≤ su ∧ sw + su ≤ 1}` when `f` is convex and continuous on `[0, ∞)` and
differentiable on `(0, ∞)` with `f 1 = 0`. -/
theorem closedForm2D_antitone_sw {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {sw₁ sw₂ su : ℝ} (h1 : 0 ≤ sw₁ ∧ 0 ≤ su ∧ sw₁ + su ≤ 1)
    (h2 : 0 ≤ sw₂ ∧ 0 ≤ su ∧ sw₂ + su ≤ 1) (hle : sw₁ ≤ sw₂) :
    closedForm2D f p q sw₂ su ≤ closedForm2D f p q sw₁ su :=
  le_of_tendsto_of_tendsto (tendsto_closedForm2D_interior_ray hf_cont hf1 hp0 hq0 hpq h2)
    (tendsto_closedForm2D_interior_ray hf_cont hf1 hp0 hq0 hpq h1)
    (eventually_Ioo_nhdsWithin_zero.mono fun _ ⟨ht0, ht1⟩ ↦
      closedForm2D_antitone_sw_pos (hf_cvx.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf_diff hf1
        hp0 hq0 hpq (interior_ray_posMass2D h1.1 h1.2.1 h1.2.2 ht0 ht1)
        (interior_ray_posMass2D h2.1 h2.2.1 h2.2.2 ht0 ht1) (by nlinarith))

/-- Monotonicity of `closedForm2D f p q sw su` in `su` across the closed two-dimensional simplex
`{(sw, su) | 0 ≤ sw ∧ 0 ≤ su ∧ sw + su ≤ 1}` when `f` is convex and continuous on `[0, ∞)` and
differentiable on `(0, ∞)` with `f 1 = 0`. -/
theorem closedForm2D_mono_su {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {sw su₁ su₂ : ℝ} (h1 : 0 ≤ sw ∧ 0 ≤ su₁ ∧ sw + su₁ ≤ 1)
    (h2 : 0 ≤ sw ∧ 0 ≤ su₂ ∧ sw + su₂ ≤ 1) (hle : su₁ ≤ su₂) :
    closedForm2D f p q sw su₁ ≤ closedForm2D f p q sw su₂ :=
  le_of_tendsto_of_tendsto (tendsto_closedForm2D_interior_ray hf_cont hf1 hp0 hq0 hpq h1)
    (tendsto_closedForm2D_interior_ray hf_cont hf1 hp0 hq0 hpq h2)
    (eventually_Ioo_nhdsWithin_zero.mono fun _ ⟨ht0, ht1⟩ ↦
      closedForm2D_mono_su_pos (hf_cvx.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf_diff hf1
        hp0 hq0 hpq (interior_ray_posMass2D h1.1 h1.2.1 h1.2.2 ht0 ht1)
        (interior_ray_posMass2D h2.1 h2.2.1 h2.2.2 ht0 ht1) (by nlinarith))

private lemma simplex_mass_sum_le_one {ι : Type*} [Finite ι] {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (y : StdSimplex ℝ ι) :
    classMass W y.weights + classMass U y.weights ≤ 1 := by
  cases nonempty_fintype ι
  linarith [simplex_mass_partition hWU y,
    classMass_nonneg_of_simplex (neutralClasses W U) y, neutralMass_def W U y.weights]

/-- Mass-monotonicity of `closedFormDist` on `Convexity.StdSimplex ℝ ι`. -/
theorem closedFormDist_antitone_mass {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {W U : Finset ι} (hWU : ∀ i, i ∈ W → i ∈ U → False)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y₁ y₂ : StdSimplex ℝ ι}
    (hW_le : classMass W y₁.weights ≤ classMass W y₂.weights)
    (hU_le : classMass U y₂.weights ≤ classMass U y₁.weights) :
    closedFormDist f W U p q y₂.weights ≤ closedFormDist f W U p q y₁.weights := by
  cases nonempty_fintype ι
  rw [closedFormDist_def, closedFormDist_def]
  have hmem : ∀ y : StdSimplex ℝ ι, 0 ≤ classMass W y.weights ∧ 0 ≤ classMass U y.weights ∧
      classMass W y.weights + classMass U y.weights ≤ 1 := fun y ↦ ⟨classMass_nonneg_of_simplex W y,
    classMass_nonneg_of_simplex U y, simplex_mass_sum_le_one hWU y⟩
  have hmid : 0 ≤ classMass W y₁.weights ∧ 0 ≤ classMass U y₂.weights ∧
      classMass W y₁.weights + classMass U y₂.weights ≤ 1 :=
    ⟨(hmem y₁).1, (hmem y₂).2.1, by linarith [(hmem y₁).2.2]⟩
  exact (closedForm2D_antitone_sw hf_cvx hf_diff hf_cont hf1 hp0 hq0 hpq hmid (hmem y₂)
      hW_le).trans (closedForm2D_mono_su hf_cvx hf_diff hf_cont hf1 hp0 hq0 hpq hmid (hmem y₁)
      hU_le)

/-- Mass-monotonicity of real-valued statistical target distance `realTargetDistance` on
`Convexity.StdSimplex ℝ ι`. -/
theorem realTargetDistance_targetSet_antitone_mass {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {W U : Finset ι} (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y₁ y₂ : StdSimplex ℝ ι}
    (hW_le : classMass W y₁.weights ≤ classMass W y₂.weights)
    (hU_le : classMass U y₂.weights ≤ classMass U y₁.weights) :
    realTargetDistance f y₂ (targetSet W U p q) ≤ realTargetDistance f y₁ (targetSet W U p q) := by
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  rw [realTargetDistance_eq_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y₁,
    realTargetDistance_eq_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y₂]
  exact closedFormDist_antitone_mass hf_cvx hf_diff hf_cont hf1 hWU hp0 hq0 hpq hW_le hU_le

/-- Mass-monotonicity of extended-real statistical target distance `targetDistance` on
`Convexity.StdSimplex ℝ ι`. -/
theorem targetDistance_targetSet_antitone_mass {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {W U : Finset ι} (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y₁ y₂ : StdSimplex ℝ ι}
    (hW_le : classMass W y₁.weights ≤ classMass W y₂.weights)
    (hU_le : classMass U y₂.weights ≤ classMass U y₁.weights) :
    targetDistance f y₂ (targetSet W U p q) ≤ targetDistance f y₁ (targetSet W U p q) := by
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  rw [targetDistance_eq_ofReal_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y₁,
    targetDistance_eq_ofReal_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y₂]
  exact ENNReal.ofReal_le_ofReal
    (closedFormDist_antitone_mass hf_cvx hf_diff hf_cont hf1 hWU hp0 hq0 hpq hW_le hU_le)

/-- Mass-monotonicity of real-valued KL target distance on `Convexity.StdSimplex ℝ ι`. -/
theorem realTargetDistance_targetSet_kl_antitone_mass {ι : Type*} [Fintype ι]
    {W U : Finset ι} (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y₁ y₂ : StdSimplex ℝ ι}
    (hW_le : classMass W y₁.weights ≤ classMass W y₂.weights)
    (hU_le : classMass U y₂.weights ≤ classMass U y₁.weights) :
    realTargetDistance (fun t : ℝ ↦ t * Real.log t) y₂ (targetSet W U p q) ≤
      realTargetDistance (fun t : ℝ ↦ t * Real.log t) y₁ (targetSet W U p q) :=
  realTargetDistance_targetSet_antitone_mass Real.convexOn_mul_log differentiableOn_mul_log_Ioi
    Real.continuous_mul_log.continuousOn (by norm_num) hWU hW hp0 hq0 hpq hW_le hU_le

/-- Mass-monotonicity of extended-real KL target distance on `Convexity.StdSimplex ℝ ι`. -/
theorem targetDistance_targetSet_kl_antitone_mass {ι : Type*} [Fintype ι]
    {W U : Finset ι} (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y₁ y₂ : StdSimplex ℝ ι}
    (hW_le : classMass W y₁.weights ≤ classMass W y₂.weights)
    (hU_le : classMass U y₂.weights ≤ classMass U y₁.weights) :
    targetDistance (fun t : ℝ ↦ t * Real.log t) y₂ (targetSet W U p q) ≤
      targetDistance (fun t : ℝ ↦ t * Real.log t) y₁ (targetSet W U p q) :=
  targetDistance_targetSet_antitone_mass Real.convexOn_mul_log differentiableOn_mul_log_Ioi
    Real.continuous_mul_log.continuousOn (by norm_num) hWU hW hp0 hq0 hpq hW_le hU_le

end CoordinateAndSimplexMonotonicity

/-! ### 3. Concrete Three-Class Strict-Monotonicity Witnesses -/

section NonVacuityWitnesses

private lemma isProbDist_fin_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : IsProbDist ![a, b, c] := by
  rw [isProbDist_iff, Fin.sum_univ_three]; exact ⟨fun i ↦ by fin_cases i <;> assumption, hsum⟩

private lemma disjoint_fin_three_0_1 :
    ∀ i : Fin 3, i ∈ ({0} : Finset (Fin 3)) → i ∈ ({1} : Finset (Fin 3)) → False := by
  intro i hi0 hi1; rw [Finset.mem_singleton] at hi0 hi1; subst hi0; exact absurd hi1 (by decide)

private lemma exists_fin_three_witness_pair :
    ∃ y₁ y₂ : StdSimplex ℝ (Fin 3),
      classMass ({0} : Finset (Fin 3)) y₁.weights < classMass ({0} : Finset (Fin 3)) y₂.weights ∧
      classMass ({1} : Finset (Fin 3)) y₂.weights = classMass ({1} : Finset (Fin 3)) y₁.weights ∧
      (∀ {f : ℝ → ℝ}, ConvexOn ℝ (Set.Ici 0) f → f 1 = 0 → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) →
        realTargetDistance f y₁ (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) =
          1 / 2 * f (1 / 4) + 1 / 4 * f 2 + 1 / 4 * f (3 / 2) ∧
        realTargetDistance f y₂ (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) =
          1 / 2 * f (1 / 2) + 1 / 4 * f 2 + 1 / 4 * f 1) := by
  let y₁ := probDistToSimplex (isProbDist_fin_three (1 / 8) (1 / 2) (3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let y₂ := probDistToSimplex (isProbDist_fin_three (1 / 4) (1 / 2) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hD₁ : (y₁.weights : Fin 3 → ℝ) ∈ regionD ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4) := by
    rw [mem_regionD_iff, coe_weights_probDistToSimplex, classMass_singleton, classMass_singleton]
    norm_num
  have hD₂ : (y₂.weights : Fin 3 → ℝ) ∈ regionD ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4) := by
    rw [mem_regionD_iff, coe_weights_probDistToSimplex, classMass_singleton, classMass_singleton]
    norm_num
  refine ⟨y₁, y₂, by simp [y₁, y₂]; norm_num, by simp [y₁, y₂], fun hcvx hf1 hf0 ↦ ⟨?_, ?_⟩⟩ <;>
    · rw [realTargetDistance_eq_closedFormDist hcvx hf1 hf0 disjoint_fin_three_0_1
        (Finset.singleton_nonempty 0) (by norm_num) (by norm_num) (by norm_num),
        closedFormDist_of_mem_regionD _ (by norm_num) (by norm_num) (by norm_num)
          (by first | exact hD₁ | exact hD₂),
        coe_weights_probDistToSimplex, classMass_singleton, classMass_singleton]
      norm_num

/-- Concrete three-class strict-monotonicity witness for KL divergence `t ↦ t * Real.log t`
on `Convexity.StdSimplex ℝ (Fin 3)`. -/
theorem exists_fin_three_targetDistance_kl_strict_lt :
    ∃ y₁ y₂ : StdSimplex ℝ (Fin 3),
      classMass ({0} : Finset (Fin 3)) y₁.weights < classMass ({0} : Finset (Fin 3)) y₂.weights ∧
      classMass ({1} : Finset (Fin 3)) y₂.weights = classMass ({1} : Finset (Fin 3)) y₁.weights ∧
      0 < realTargetDistance (fun t : ℝ ↦ t * Real.log t) y₂
        (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) ∧
      realTargetDistance (fun t : ℝ ↦ t * Real.log t) y₂
        (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) <
        realTargetDistance (fun t : ℝ ↦ t * Real.log t) y₁
          (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) := by
  obtain ⟨y₁, y₂, hltW, heqU, heval⟩ := exists_fin_three_witness_pair
  obtain ⟨h1, h2⟩ := heval Real.convexOn_mul_log (by norm_num)
    ((Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have h2' : realTargetDistance (fun t : ℝ ↦ t * Real.log t) y₂
      (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) = 1 / 4 * Real.log 2 := by
    rw [h2]; norm_num; rw [one_div, Real.log_inv]; ring
  refine ⟨y₁, y₂, hltW, heqU, h2' ▸ mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h1, h2']; norm_num [hlog4]
  linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 8) (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))]

/-- Concrete three-class strict-monotonicity witness for the global $C^2$ Pearson $\chi^2$
generator `t ↦ (t - 1) ^ 2` on `Convexity.StdSimplex ℝ (Fin 3)`. -/
theorem exists_fin_three_targetDistance_sq_strict_lt :
    ∃ y₁ y₂ : StdSimplex ℝ (Fin 3),
      ContDiff ℝ 2 (fun t : ℝ ↦ (t - 1) ^ 2) ∧
      classMass ({0} : Finset (Fin 3)) y₁.weights < classMass ({0} : Finset (Fin 3)) y₂.weights ∧
      classMass ({1} : Finset (Fin 3)) y₂.weights = classMass ({1} : Finset (Fin 3)) y₁.weights ∧
      0 < realTargetDistance (fun t : ℝ ↦ (t - 1) ^ 2) y₂
        (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) ∧
      realTargetDistance (fun t : ℝ ↦ (t - 1) ^ 2) y₂
        (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) <
        realTargetDistance (fun t : ℝ ↦ (t - 1) ^ 2) y₁
          (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) := by
  obtain ⟨y₁, y₂, hltW, heqU, heval⟩ := exists_fin_three_witness_pair
  have hcvx : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (t - 1) ^ 2) := ⟨convex_Ici 0,
    fun u _ v _ a b ha _ hab ↦ by
      simp only [smul_eq_mul]; have hb : b = 1 - a := by linarith
      subst hb
      linarith [mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1 - a)) (sq_nonneg (u - v)),
        show a * (u - 1) ^ 2 + (1 - a) * (v - 1) ^ 2 - (a * u + (1 - a) * v - 1) ^ 2 =
          a * (1 - a) * (u - v) ^ 2 by ring]⟩
  obtain ⟨h1, h2⟩ := heval hcvx (by norm_num)
    (((by fun_prop : Continuous (fun t : ℝ ↦ (t - 1) ^ 2)).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds)
  refine ⟨y₁, y₂, by fun_prop, hltW, heqU, by rw [h2]; norm_num, by rw [h1, h2]; norm_num⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_11195
