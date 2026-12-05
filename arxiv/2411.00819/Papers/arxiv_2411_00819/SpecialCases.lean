module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, J. M. Calabuig, L. M. García
   Raffi, E. A. Sánchez Pérez, S. Sanjuan, "A Bellman-Ford algorithm for the
   path-length-weighted distance in graphs", arXiv:2411.00819, https://arxiv.org/abs/2411.00819,
   DOI: https://doi.org/10.3390/math12162590. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00819.Pareto
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Cases: Inverse-Power Weights and Monotone-Edge Pareto Filters

Formalizes Section 5 of R. Arnau, J. M. Calabuig, L. M. García Raffi, E. A. Sánchez Pérez, and
S. Sanjuan, *"A Bellman-Ford algorithm for the path-length-weighted distance in graphs"*
(`arXiv:2411.00819`, `main.tex`).

## Main definitions

* `Papers.arxiv_2411_00819.pathLe1R`, `Papers.arxiv_2411_00819.pathLe2R`,
  `Papers.arxiv_2411_00819.pathLe1`, `Papers.arxiv_2411_00819.pathLe2`: the specialized
  distance-based path orders `≼_R^1`, `≼_R^2`, `≼^1`, `≼^2` (`main.tex:603-645`).
* `Papers.arxiv_2411_00819.pathPareto1` and `Papers.arxiv_2411_00819.pathPareto2`:
  the sharpened Pareto fronts `𝒫_1*(a, b)` and `𝒫_2*(a, b)` (`set:filter_path2`,
  `set:filter_path3`, `main.tex:631, 643`).
* `Papers.arxiv_2411_00819.Condition2`, `Papers.arxiv_2411_00819.Condition2Edge`,
  `Papers.arxiv_2411_00819.Condition3`, and `Papers.arxiv_2411_00819.Condition3Edge`:
  Equations (5.2), (5.3), (5.5), and the decreasing-edge condition (`main.tex:618-641`).

## Main results

* `Papers.arxiv_2411_00819.proposition_pareto2_counterexample` and
  `Papers.arxiv_2411_00819.proposition_pareto3_counterexample`: for every real `k > 1`, the
  literal statements of Propositions 5.1 (`prop:Pareto2`) and 5.2 (`prop:Pareto3`) fail on
  finite acyclic digraphs with strictly positive edge weights.
* `Papers.arxiv_2411_00819.proposition_pareto2_k_eq_one`,
  `Papers.arxiv_2411_00819.proposition_pareto2_repaired`,
  `Papers.arxiv_2411_00819.proposition_pareto3_k_eq_one`, and
  `Papers.arxiv_2411_00819.proposition_pareto3_repaired` (plus their left-concatenation
  Remarks, `main.tex:599-600`): exact proofs at `k = 1` and sharp repairs for all `k ≥ 1`.
* `Papers.arxiv_2411_00819.condition2_of_condition2Edge`,
  `Papers.arxiv_2411_00819.condition3_of_condition3Edge_k_eq_one`, and
  `Papers.arxiv_2411_00819.condition3Edge_not_imp_condition3`: implications between edge
  monotonicity and path bounds (plus the `k > 1` counterexample to the line-640 implication).
* `Papers.arxiv_2411_00819.pareto1_append_mono_of_condition2Edge`,
  `Papers.arxiv_2411_00819.pareto1_append_mono_of_condition2_k_eq_one`,
  `Papers.arxiv_2411_00819.pareto2_append_mono_of_condition3`, and the corresponding
  optimality-preservation theorems for `𝒫_1*` and `𝒫_2*`.
-/

public section

namespace Papers.arxiv_2411_00819

open scoped NNReal ENNReal

section AnalyticHelpers

private theorem hasDerivAt_ratio (k c r : ℝ) {x : ℝ} (hx : 0 < x) (hxr : 0 < x + r) :
    HasDerivAt (fun t : ℝ ↦ (t ^ k + c) / (t + r) ^ k)
      (k * (r * x ^ (k - 1) - c) / (x + r) ^ (k + 1)) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ k + c) (k * x ^ (k - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).add_const c
  have hden : HasDerivAt (fun t : ℝ ↦ (t + r) ^ k) (k * (x + r) ^ (k - 1)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + r) 1 x := (hasDerivAt_id x).add_const r
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ k) (k * (x + r) ^ (k - 1)) (x + r) :=
      Real.hasDerivAt_rpow_const (Or.inl hxr.ne')
    simpa [Function.comp_def] using h2.comp x h1
  have hdiv := hnum.div hden (Real.rpow_pos_of_pos hxr k).ne'
  convert hdiv using 1
  have hxk : x ^ (k - 1) * x = x ^ k := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hxrk : (x + r) ^ k = (x + r) ^ (k - 1) * (x + r) := by
    rw [← Real.rpow_add_one hxr.ne', sub_add_cancel]
  have hxrkp1 : (x + r) ^ (k + 1) = (x + r) ^ k * (x + r) := by
    rw [Real.rpow_add_one hxr.ne']
  have hden_ne : (x + r) ^ k ≠ 0 := (Real.rpow_pos_of_pos hxr k).ne'
  have hxr_ne : x + r ≠ 0 := hxr.ne'
  rw [hxrkp1]
  field_simp [hden_ne, hxr_ne]
  rw [hxrk, ← hxk]
  ring

private theorem prop51_ratio_lt {k : ℝ} (hk : 1 < k) :
    (2 : ℝ) / (2 : ℝ) ^ k < ((2 : ℝ) ^ k + 1) / (3 : ℝ) ^ k := by
  let f : ℝ → ℝ := fun t ↦ (t ^ k + 1) / (t + 1) ^ k
  have hcont : ContinuousOn f (Set.Icc 1 2) := by
    intro x hx
    exact (hasDerivAt_ratio k 1 1 (by linarith [hx.1]) (by linarith [hx.1])).continuousAt
      |>.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc (1 : ℝ) 2), 0 < deriv f x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hxr : 0 < x + 1 := by linarith [hx.1]
    rw [(hasDerivAt_ratio k 1 1 hxpos hxr).deriv]
    have h1 : (1 : ℝ) < x ^ (k - 1) := by
      simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hx.1 (by linarith : 0 < k - 1)
    have hnum : 0 < k * (1 * x ^ (k - 1) - 1) := by nlinarith
    exact div_pos hnum (Real.rpow_pos_of_pos hxr (k + 1))
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) 2) hcont hderiv
  have hlt := hmono (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num)
  simpa [f, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num] using hlt

private theorem prop52_ratio_lt {k : ℝ} (hk : 1 < k) :
    ((2 : ℝ) ^ k + (3 : ℝ) ^ k) / (5 : ℝ) ^ k < (1 + (3 : ℝ) ^ k) / (4 : ℝ) ^ k := by
  let g : ℝ → ℝ := fun t ↦ (t ^ k + (3 : ℝ) ^ k) / (t + 3) ^ k
  have hcont : ContinuousOn g (Set.Icc 1 2) := by
    intro x hx
    exact (hasDerivAt_ratio k ((3 : ℝ) ^ k) 3 (by linarith [hx.1])
      (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc (1 : ℝ) 2), deriv g x < 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hxr : 0 < x + 3 := by linarith [hx.1]
    rw [(hasDerivAt_ratio k ((3 : ℝ) ^ k) 3 hxpos hxr).deriv]
    have hx3 : x < 3 := by linarith [hx.2]
    have hpow : x ^ (k - 1) < (3 : ℝ) ^ (k - 1) :=
      Real.rpow_lt_rpow hxpos.le hx3 (by linarith : 0 < k - 1)
    have h3k : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
    have hnum : k * (3 * x ^ (k - 1) - (3 : ℝ) ^ k) < 0 := by
      rw [h3k]
      nlinarith
    exact div_neg_of_neg_of_pos hnum (Real.rpow_pos_of_pos hxr (k + 1))
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc (1 : ℝ) 2) hcont hderiv
  have hlt := hanti (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num)
  simpa [g, show (1 : ℝ) + 3 = 4 by norm_num, show (2 : ℝ) + 3 = 5 by norm_num] using hlt

private theorem prop52_repaired_ratio_le {k n m r : ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hr : 0 ≤ r) :
    (n ^ k + r) / (n + r) ^ k ≤ (m ^ k + r) / (m + r) ^ k := by
  let h : ℝ → ℝ := fun t ↦ (t ^ k + r) / (t + r) ^ k
  have hcont : ContinuousOn h (Set.Icc n m) := by
    intro x hx
    exact (hasDerivAt_ratio k r r (by linarith [hx.1]) (by linarith [hx.1])).continuousAt
      |>.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc n m)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_ratio k r r (by linarith [hx.1]) (by linarith [hx.1])).differentiableAt
      |>.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc n m), 0 ≤ deriv h x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hxr : 0 < x + r := by linarith [hx.1]
    rw [(hasDerivAt_ratio k r r hxpos hxr).deriv]
    have h1 : (1 : ℝ) ≤ x ^ (k - 1) := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (by linarith [hx.1] : (1 : ℝ) ≤ x)
        (by linarith : 0 ≤ k - 1)
    have hnum : 0 ≤ k * (r * x ^ (k - 1) - r) := by
      have heq : k * (r * x ^ (k - 1) - r) = k * (r * (x ^ (k - 1) - 1)) := by ring
      rw [heq]
      exact mul_nonneg (by linarith) (mul_nonneg hr (sub_nonneg.mpr h1))
    exact div_nonneg hnum (Real.rpow_pos_of_pos hxr (k + 1)).le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc n m) hcont hdiff hderiv
  exact hmono (Set.left_mem_Icc.mpr hnm) (Set.right_mem_Icc.mpr hnm) hnm

private theorem convexOn_neg_rpow {p : ℝ} (hp : 0 ≤ p) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (-p)) := by
  have hderiv1 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ (-p)) (-p * t ^ (-p - 1)) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')
  have hderiv1_eq : Set.EqOn (deriv (fun x : ℝ ↦ x ^ (-p)))
      (fun t : ℝ ↦ -p * t ^ (-p - 1)) (Set.Ioi 0) :=
    fun t ht ↦ (hderiv1 t ht).deriv
  have hderiv2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -p * x ^ (-p - 1)) (-p * ((-p - 1) * t ^ (-p - 1 - 1))) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).const_mul (-p)
  refine convexOn_of_deriv2_nonneg' (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
  · intro t ht
    exact (hderiv1 t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    exact ((hderiv2 t ht).differentiableAt.differentiableWithinAt).congr hderiv1_eq
      (hderiv1_eq ht)
  · intro t ht
    have hcongr : deriv (deriv (fun x : ℝ ↦ x ^ (-p))) t =
        deriv (fun x : ℝ ↦ -p * x ^ (-p - 1)) t := by
      have hev : deriv (fun x : ℝ ↦ x ^ (-p)) =ᶠ[nhds t] fun x : ℝ ↦ -p * x ^ (-p - 1) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hderiv1_eq
      exact hev.deriv_eq
    change 0 ≤ deriv (deriv (fun x : ℝ ↦ x ^ (-p))) t
    rw [hcongr, (hderiv2 t ht).deriv]
    have hpow : 0 ≤ t ^ (-p - 1 - 1) := (Real.rpow_pos_of_pos ht _).le
    have hfac : -p * ((-p - 1) * t ^ (-p - 1 - 1)) = p * (p + 1) * t ^ (-p - 1 - 1) := by ring
    rw [hfac]
    positivity

private theorem harmonic_power_ineq {k m n r : ℝ} (hk : 1 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 ≤ r) :
    (m + r) ^ k * n ^ (k - 1) ≤ (n + r) ^ (k - 1) * (m ^ k + r * n ^ (k - 1)) := by
  set p : ℝ := k - 1
  have hp : 0 ≤ p := by linarith
  have hmr : 0 < m + r := by linarith
  have hnr : 0 < n + r := by linarith
  have hconv := convexOn_neg_rpow hp
  have ht1 : m⁻¹ ∈ Set.Ioi (0 : ℝ) := inv_pos.mpr hm
  have ht2 : n⁻¹ ∈ Set.Ioi (0 : ℝ) := inv_pos.mpr hn
  have ha : 0 ≤ m / (m + r) := div_nonneg hm.le hmr.le
  have hb : 0 ≤ r / (m + r) := div_nonneg hr hmr.le
  have hab : m / (m + r) + r / (m + r) = 1 := by field_simp [hmr.ne']
  have hjensen := hconv.2 ht1 ht2 ha hb hab
  simp only [smul_eq_mul] at hjensen
  have harg : m / (m + r) * m⁻¹ + r / (m + r) * n⁻¹ = (n + r) / (n * (m + r)) := by
    field_simp [hm.ne', hn.ne', hmr.ne']
  have hpow1 : (m⁻¹) ^ (-p) = m ^ p := by
    rw [Real.inv_rpow hm.le, ← Real.rpow_neg hm.le, neg_neg]
  have hpow2 : (n⁻¹) ^ (-p) = n ^ p := by
    rw [Real.inv_rpow hn.le, ← Real.rpow_neg hn.le, neg_neg]
  have hlhs : ((n + r) / (n * (m + r))) ^ (-p) = (n * (m + r)) ^ p / (n + r) ^ p := by
    rw [Real.div_rpow hnr.le (mul_pos hn hmr).le, Real.rpow_neg hnr.le,
      Real.rpow_neg (mul_pos hn hmr).le, div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  rw [harg, hpow1, hpow2, hlhs] at hjensen
  have hrhs : m / (m + r) * m ^ p + r / (m + r) * n ^ p = (m ^ k + r * n ^ p) / (m + r) := by
    have hmk : m * m ^ p = m ^ k := by
      rw [mul_comm, ← Real.rpow_add_one hm.ne']
      simp [p]
    field_simp [hmr.ne']
    linarith [hmk]
  rw [hrhs] at hjensen
  have hmul := (div_le_div_iff₀ (Real.rpow_pos_of_pos hnr p) hmr).mp hjensen
  rw [Real.mul_rpow hn.le hmr.le] at hmul
  have hmrk : (m + r) ^ p * (m + r) = (m + r) ^ k := by
    rw [← Real.rpow_add_one hmr.ne']
    simp [p]
  calc
    (m + r) ^ k * n ^ p = n ^ p * (m + r) ^ p * (m + r) := by
      rw [← hmrk]; ring
    _ ≤ (m ^ k + r * n ^ p) * (n + r) ^ p := hmul
    _ = (n + r) ^ p * (m ^ k + r * n ^ p) := mul_comm _ _

/-- Core algebraic inequality for Proposition 5.1 at `k = 1` (used for both right and left
concatenation). -/
private theorem pareto2_k1_algebra {n m r : ℕ} {sp sp' sr : ℝ≥0}
    (hlen : m ≤ n)
    (hdp : sp / (n : ℝ≥0) ≤ sp' / (m : ℝ≥0))
    (hdr : sp' / (m : ℝ≥0) ≤ sr / (r : ℝ≥0))
    (h0n : n = 0 → sp = 0) (h0m : m = 0 → sp' = 0) (h0r : r = 0 → sr = 0) :
    (sp + sr) / ((n + r : ℕ) : ℝ≥0) ≤ (sp' + sr) / ((m + r : ℕ) : ℝ≥0) := by
  rw [← NNReal.coe_le_coe]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [h0r rfl, add_zero]
    exact NNReal.coe_le_coe.mpr hdp
  · rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hdp0 : sp / (n : ℝ≥0) = 0 := by
        simp only [h0m rfl, CharP.cast_eq_zero, div_zero] at hdp
        exact le_antisymm hdp zero_le
      have hsp0 : sp = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · exact h0n rfl
        · have hn_ne : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hnpos.ne'
          exact (div_eq_zero_iff.mp hdp0).resolve_right hn_ne
      simp only [hsp0, h0m rfl, zero_add, NNReal.coe_div, NNReal.coe_natCast]
      have hrposR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrpos
      exact div_le_div_of_nonneg_left (NNReal.coe_nonneg _) hrposR
        (Nat.cast_le.mpr (Nat.le_add_left r n))
    · have hnpos : 0 < n := lt_of_lt_of_le hmpos hlen
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
      have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrpos
      have hnmR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlen
      set A : ℝ := (sp : ℝ) / (n : ℝ)
      set A' : ℝ := (sp' : ℝ) / (m : ℝ)
      set B : ℝ := (sr : ℝ) / (r : ℝ)
      have hAA' : A ≤ A' := by simpa [A, A'] using NNReal.coe_le_coe.mpr hdp
      have hA'B : A' ≤ B := by simpa [A', B] using NNReal.coe_le_coe.mpr hdr
      have hsp : (sp : ℝ) = (n : ℝ) * A := (mul_div_cancel₀ _ hnR.ne').symm
      have hsp' : (sp' : ℝ) = (m : ℝ) * A' := (mul_div_cancel₀ _ hmR.ne').symm
      have hsr : (sr : ℝ) = (r : ℝ) * B := (mul_div_cancel₀ _ hrR.ne').symm
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
      rw [div_le_div_iff₀ (by positivity) (by positivity), hsp, hsp', hsr]
      have hid : ((n : ℝ) * A + (r : ℝ) * B) * ((m : ℝ) + (r : ℝ)) -
          ((m : ℝ) * A' + (r : ℝ) * B) * ((n : ℝ) + (r : ℝ)) =
          ((n : ℝ) * (m : ℝ) + (n : ℝ) * (r : ℝ)) * (A - A') +
          (r : ℝ) * ((m : ℝ) - (n : ℝ)) * (B - A') := by ring
      have ht1 : ((n : ℝ) * (m : ℝ) + (n : ℝ) * (r : ℝ)) * (A - A') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hAA')
      have ht2 : (r : ℝ) * ((m : ℝ) - (n : ℝ)) * (B - A') ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hrR.le (sub_nonpos.mpr hnmR))
          (sub_nonneg.mpr hA'B)
      linarith

/-- Core algebraic inequality for repaired Proposition 5.1 (all `k ≥ 1`). -/
private theorem pareto2_repaired_algebra {k : ℝ} {n m r : ℕ} {sp sp' sr : ℝ≥0}
    (hk : 1 ≤ k) (hmpos : 1 ≤ m) (hlen : m ≤ n) (hrpos : 1 ≤ r)
    (hdp : sp / (n : ℝ≥0) ≤ sp' / (m : ℝ≥0))
    (hdr : sp' / (m : ℝ≥0) ≤ sr / (r : ℝ≥0)) :
    (sp + sr) / (((n + r : ℕ) : ℝ≥0) ^ k) ≤ (sp' + sr) / (((m + r : ℕ) : ℝ≥0) ^ k) := by
  have hk1 := pareto2_k1_algebra hlen hdp hdr (by omega) (by omega) (by omega)
  rw [← NNReal.coe_le_coe] at hk1 ⊢
  have hmR : (0 : ℝ) < ((m + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn : ((m + r : ℕ) : ℝ) ≤ ((n + r : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right hlen r)
  have hnR : (0 : ℝ) < ((n + r : ℕ) : ℝ) := lt_of_lt_of_le hmR hmn
  have hpow : ((m + r : ℕ) : ℝ) ^ (k - 1) ≤ ((n + r : ℕ) : ℝ) ^ (k - 1) :=
    Real.rpow_le_rpow hmR.le hmn (by linarith)
  have hsplit1 : ((n + r : ℕ) : ℝ) ^ k = ((n + r : ℕ) : ℝ) * ((n + r : ℕ) : ℝ) ^ (k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hnR.ne', sub_add_cancel]
  have hsplit2 : ((m + r : ℕ) : ℝ) ^ k = ((m + r : ℕ) : ℝ) * ((m + r : ℕ) : ℝ) ^ (k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hmR.ne', sub_add_cancel]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_natCast] at hk1 ⊢
  rw [hsplit1, hsplit2, ← div_div, ← div_div]
  calc
    ((sp : ℝ) + (sr : ℝ)) / ((n + r : ℕ) : ℝ) / ((n + r : ℕ) : ℝ) ^ (k - 1)
      ≤ ((sp' : ℝ) + (sr : ℝ)) / ((m + r : ℕ) : ℝ) / ((n + r : ℕ) : ℝ) ^ (k - 1) :=
        div_le_div_of_nonneg_right hk1 (Real.rpow_pos_of_pos hnR _).le
    _ ≤ ((sp' : ℝ) + (sr : ℝ)) / ((m + r : ℕ) : ℝ) / ((m + r : ℕ) : ℝ) ^ (k - 1) :=
        div_le_div_of_nonneg_left (div_nonneg (by positivity) hmR.le)
          (Real.rpow_pos_of_pos hmR _) hpow

/-- Core algebraic inequality for Proposition 5.2 at `k = 1` (used for both right and left
concatenation). -/
private theorem pareto3_k1_algebra {n m r : ℕ} {sp sp' sr : ℝ≥0}
    (hlen : n ≤ m)
    (hdp : sp / (n : ℝ≥0) ≤ sp' / (m : ℝ≥0))
    (hdr : sr / (r : ℝ≥0) ≤ sp / (n : ℝ≥0))
    (h0n : n = 0 → sp = 0) (h0r : r = 0 → sr = 0) :
    (sp + sr) / ((n + r : ℕ) : ℝ≥0) ≤ (sp' + sr) / ((m + r : ℕ) : ℝ≥0) := by
  rw [← NNReal.coe_le_coe]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [h0r rfl, add_zero]
    exact NNReal.coe_le_coe.mpr hdp
  · rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have hdr0 : sr / (r : ℝ≥0) = 0 := by
        simp only [h0n rfl, CharP.cast_eq_zero, div_zero] at hdr
        exact le_antisymm hdr zero_le
      have hsr0 : sr = 0 :=
        (div_eq_zero_iff.mp hdr0).resolve_right (by exact_mod_cast hrpos.ne')
      simp only [h0n rfl, hsr0, add_zero, zero_div, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
    · have hmpos : 0 < m := lt_of_lt_of_le hnpos hlen
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
      have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrpos
      have hnmR : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlen
      set A : ℝ := (sp : ℝ) / (n : ℝ)
      set A' : ℝ := (sp' : ℝ) / (m : ℝ)
      set B : ℝ := (sr : ℝ) / (r : ℝ)
      have hAA' : A ≤ A' := by simpa [A, A'] using NNReal.coe_le_coe.mpr hdp
      have hBA : B ≤ A := by simpa [A, B] using NNReal.coe_le_coe.mpr hdr
      have hBA' : B ≤ A' := le_trans hBA hAA'
      have hsp : (sp : ℝ) = (n : ℝ) * A := (mul_div_cancel₀ _ hnR.ne').symm
      have hsp' : (sp' : ℝ) = (m : ℝ) * A' := (mul_div_cancel₀ _ hmR.ne').symm
      have hsr : (sr : ℝ) = (r : ℝ) * B := (mul_div_cancel₀ _ hrR.ne').symm
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
      rw [div_le_div_iff₀ (by positivity) (by positivity), hsp, hsp', hsr]
      have hid : ((n : ℝ) * A + (r : ℝ) * B) * ((m : ℝ) + (r : ℝ)) -
          ((m : ℝ) * A' + (r : ℝ) * B) * ((n : ℝ) + (r : ℝ)) =
          ((n : ℝ) * (m : ℝ) + (n : ℝ) * (r : ℝ)) * (A - A') +
          (r : ℝ) * ((m : ℝ) - (n : ℝ)) * (B - A') := by ring
      have ht1 : ((n : ℝ) * (m : ℝ) + (n : ℝ) * (r : ℝ)) * (A - A') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hAA')
      have ht2 : (r : ℝ) * ((m : ℝ) - (n : ℝ)) * (B - A') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hrR.le (sub_nonneg.mpr hnmR))
          (sub_nonpos.mpr hBA')
      linarith

/-- Core algebraic inequality for repaired Proposition 5.2 (all `k ≥ 1`). -/
private theorem pareto3_repaired_algebra {k : ℝ} {n m r : ℕ} {sp sp' sr : ℝ≥0}
    (hk : 1 ≤ k) (hnpos : 1 ≤ n) (hlen : n ≤ m) (hrpos : 1 ≤ r)
    (hdp : sp / ((n : ℝ≥0) ^ k) ≤ sp' / ((m : ℝ≥0) ^ k))
    (hdr : sr / (r : ℝ≥0) ≤ sp / ((n : ℝ≥0) ^ k)) :
    (sp + sr) / (((n + r : ℕ) : ℝ≥0) ^ k) ≤ (sp' + sr) / (((m + r : ℕ) : ℝ≥0) ^ k) := by
  rw [← NNReal.coe_le_coe]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hnpos
  have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlen
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hrpos
  set A : ℝ := (sp : ℝ) / (n : ℝ) ^ k
  set B : ℝ := (sr : ℝ) / (r : ℝ)
  have hnr : (0 : ℝ) < (n : ℝ) + (r : ℝ) := by linarith
  have hmr : (0 : ℝ) < (m : ℝ) + (r : ℝ) := by linarith
  have hA0 : 0 ≤ A := div_nonneg (NNReal.coe_nonneg _) (Real.rpow_pos_of_pos (by linarith) k).le
  have hBA : B ≤ A := by simpa [A, B] using NNReal.coe_le_coe.mpr hdr
  have hsp : (sp : ℝ) = (n : ℝ) ^ k * A := by
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) k).ne']
  have hsp' : (m : ℝ) ^ k * A ≤ (sp' : ℝ) := by
    have hdpR : A ≤ (sp' : ℝ) / (m : ℝ) ^ k := by simpa [A] using NNReal.coe_le_coe.mpr hdp
    have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) k)).mp hdpR
    linarith
  have hsr : (sr : ℝ) = (r : ℝ) * B := by
    rw [mul_div_cancel₀ _ (by linarith : (r : ℝ) ≠ 0)]
  have hratio := prop52_repaired_ratio_le (r := (r : ℝ)) hk hn1 hnm (by linarith)
  have hpow_le : ((n : ℝ) + (r : ℝ)) ^ k ≤ ((m : ℝ) + (r : ℝ)) ^ k :=
    Real.rpow_le_rpow hnr.le (by linarith) (by linarith)
  have hinv_le : (((m : ℝ) + (r : ℝ)) ^ k)⁻¹ ≤ (((n : ℝ) + (r : ℝ)) ^ k)⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hnr k) hpow_le
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_natCast, Nat.cast_add]
  have hstep1 : ((m : ℝ) ^ k * A + (r : ℝ) * B) / ((m : ℝ) + (r : ℝ)) ^ k ≤
      ((sp' : ℝ) + (sr : ℝ)) / ((m : ℝ) + (r : ℝ)) ^ k := by
    rw [hsr]
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hmr k).le
  refine le_trans ?_ hstep1
  rw [hsp, hsr]
  have hdiff : ((n : ℝ) ^ k * A + (r : ℝ) * B) / ((n : ℝ) + (r : ℝ)) ^ k -
      ((m : ℝ) ^ k * A + (r : ℝ) * B) / ((m : ℝ) + (r : ℝ)) ^ k ≤ 0 := by
    have h1 : ((n : ℝ) ^ k * A + (r : ℝ) * B) / ((n : ℝ) + (r : ℝ)) ^ k -
        ((m : ℝ) ^ k * A + (r : ℝ) * B) / ((m : ℝ) + (r : ℝ)) ^ k =
        A * (((n : ℝ) ^ k + (r : ℝ)) / ((n : ℝ) + (r : ℝ)) ^ k -
          ((m : ℝ) ^ k + (r : ℝ)) / ((m : ℝ) + (r : ℝ)) ^ k) -
        (r : ℝ) * (A - B) *
          ((((n : ℝ) + (r : ℝ)) ^ k)⁻¹ - (((m : ℝ) + (r : ℝ)) ^ k)⁻¹) := by
      field_simp [(Real.rpow_pos_of_pos hnr k).ne', (Real.rpow_pos_of_pos hmr k).ne']
      ring
    rw [h1]
    have ht1 : A * (((n : ℝ) ^ k + (r : ℝ)) / ((n : ℝ) + (r : ℝ)) ^ k -
        ((m : ℝ) ^ k + (r : ℝ)) / ((m : ℝ) + (r : ℝ)) ^ k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA0 (sub_nonpos.mpr hratio)
    have ht2 : 0 ≤ (r : ℝ) * (A - B) *
        ((((n : ℝ) + (r : ℝ)) ^ k)⁻¹ - (((m : ℝ) + (r : ℝ)) ^ k)⁻¹) := by
      have hsub1 : 0 ≤ A - B := sub_nonneg.mpr hBA
      have hsub2 : 0 ≤ (((n : ℝ) + (r : ℝ)) ^ k)⁻¹ - (((m : ℝ) + (r : ℝ)) ^ k)⁻¹ :=
        sub_nonneg.mpr hinv_le
      positivity
    linarith
  linarith

end AnalyticHelpers

section Proposition51

/-- **Counterexample to Proposition 5.1 (`prop:Pareto2`, `main.tex:557-561`) for every `k > 1`**:
on a 4-vertex acyclic digraph with strictly positive edge weights, `P = (0, 1, 2)`, `P' = (0, 2)`,
and `R = (2, 3)` satisfy `l(P) = 2 ≥ 1 = l(P')` and `d(P) = d(P') = d(R) = 1`, yet
`d(P ⊔ R) = (2^k + 1) / 3^k > 2 / 2^k = d(P' ⊔ R)`. -/
theorem proposition_pareto2_counterexample {k : ℝ} (hk : 1 < k) :
    ∃ (G : Digraph (Fin 4)) (φ : Fin 4 → Fin 4 → ℝ≥0)
      (p p' : Walk G 0 2) (r : Walk G 2 3),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      p'.length ≤ p.length ∧
      p.totalDist (invPowWeight k) φ ≤ p'.totalDist (invPowWeight k) φ ∧
      p'.totalDist (invPowWeight k) φ ≤ r.totalDist (invPowWeight k) φ ∧
      (p'.append r).totalDist (invPowWeight k) φ < (p.append r).totalDist (invPowWeight k) φ := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3)⟩
  let w : ℝ≥0 := (2 : ℝ≥0) ^ (k - 1)
  let φ : Fin 4 → Fin 4 → ℝ≥0 := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then w else 1
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : G.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : G.Adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let p : Walk G 0 2 := .cons h01 (.single h12)
  let p' : Walk G 0 2 := .single h02
  let r : Walk G 2 3 := .single h23
  have hwpos : 0 < w := NNReal.rpow_pos (by norm_num)
  have hw2 : w + w = (2 : ℝ≥0) ^ k := by
    apply NNReal.coe_injective
    push_cast [w]
    have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    linarith
  have hdp : p.totalDist (invPowWeight k) φ = 1 := by
    rw [totalDist_invPowWeight]
    simp only [p, Walk.weightSum_cons, Walk.weightSum_single, Walk.length_cons, Walk.length_single,
      φ]
    simp only [true_and, or_true, true_or, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    norm_num
    rw [hw2, div_self (NNReal.rpow_pos (by norm_num : (0 : ℝ≥0) < 2)).ne']
  have hdp' : p'.totalDist (invPowWeight k) φ = 1 := by
    rw [totalDist_invPowWeight]; simp [p', φ]
  have hdr : r.totalDist (invPowWeight k) φ = 1 := by
    rw [totalDist_invPowWeight]; simp [r, φ]
  refine ⟨G, φ, p, p', r, ⟨fun x hx ↦ ?_⟩, ?_, by simp [p, p'], by rw [hdp, hdp'],
    by rw [hdp', hdr], ?_⟩
  · have hlt : ∀ a b : Fin 4, Relation.TransGen G.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact Nat.lt_irrefl x.val (hlt x x hx)
  · intro u v _
    dsimp only [φ]
    split_ifs
    · exact hwpos
    · exact zero_lt_one
  · rw [← NNReal.coe_lt_coe, totalDist_invPowWeight, totalDist_invPowWeight]
    have hq_sum : (p.append r).weightSum φ = (2 : ℝ≥0) ^ k + 1 := by
      simp only [p, r, Walk.weightSum_append, Walk.weightSum_cons, Walk.weightSum_single, φ,
        true_and, or_true, true_or, ↓reduceIte]
      have h23f : ¬ ((2 : Fin 4) = 0 ∧ (3 : Fin 4) = 1 ∨ (2 : Fin 4) = 1 ∧ (3 : Fin 4) = 2) := by
        decide
      simp only [h23f, ↓reduceIte, hw2]
    have hq'_sum : (p'.append r).weightSum φ = 2 := by
      simp [p', r, φ]; norm_num
    have hq_len : (p.append r).length = 3 := by simp [p, r]
    have hq'_len : (p'.append r).length = 2 := by simp [p', r]
    rw [hq_sum, hq'_sum, hq_len, hq'_len]
    push_cast
    exact prop51_ratio_lt hk

/-- **Proposition 5.1 (`prop:Pareto2`, `main.tex:557-587`) for `k = 1` (`W_t = 1 / t`)**:
if `l(P) ≥ l(P')` and `d(P) ≤ d(P') ≤ d(R)`, then `d(P ⊔ R) ≤ d(P' ⊔ R)`. -/
theorem proposition_pareto2_k_eq_one {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0}
    {a b c : V} {p p' : Walk G a b} {r : Walk G b c}
    (hlen : p'.length ≤ p.length)
    (hdp : p.totalDist invLengthWeight φ ≤ p'.totalDist invLengthWeight φ)
    (hdr : p'.totalDist invLengthWeight φ ≤ r.totalDist invLengthWeight φ) :
    (p.append r).totalDist invLengthWeight φ ≤ (p'.append r).totalDist invLengthWeight φ := by
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  simp only [Walk.weightSum_append, Walk.length_append]
  exact pareto2_k1_algebra hlen hdp hdr
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p h0; simp)
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p' h0; simp)
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero r h0; simp)

/-- **Remark after Proposition 5.1 (`main.tex:599-600`) for `k = 1`**: left-concatenation form. -/
theorem proposition_pareto2_k_eq_one_left {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0}
    {a b c : V} {r : Walk G a b} {p p' : Walk G b c}
    (hlen : p'.length ≤ p.length)
    (hdp : p.totalDist invLengthWeight φ ≤ p'.totalDist invLengthWeight φ)
    (hdr : p'.totalDist invLengthWeight φ ≤ r.totalDist invLengthWeight φ) :
    (r.append p).totalDist invLengthWeight φ ≤ (r.append p').totalDist invLengthWeight φ := by
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  simp only [Walk.weightSum_append, Walk.length_append, add_comm (r.weightSum φ),
    Nat.add_comm r.length]
  exact pareto2_k1_algebra hlen hdp hdr
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p h0; simp)
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p' h0; simp)
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero r h0; simp)

/-- **Repaired Proposition 5.1 for all `k ≥ 1`**: replacing `d` by `meanEdgeWeight` in the
hypotheses (matching the algebraic proof in `main.tex:570-586`), if `1 ≤ l(P') ≤ l(P)`,
`1 ≤ l(R)`, and `meanEdgeWeight φ P ≤ meanEdgeWeight φ P' ≤ meanEdgeWeight φ R`, then
`d_k(P ⊔ R) ≤ d_k(P' ⊔ R)`. -/
theorem proposition_pareto2_repaired {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0} {k : ℝ}
    (hk : 1 ≤ k) {a b c : V} {p p' : Walk G a b} {r : Walk G b c}
    (hmpos : 1 ≤ p'.length) (hlen : p'.length ≤ p.length) (hrpos : 1 ≤ r.length)
    (hdp : p.meanEdgeWeight φ ≤ p'.meanEdgeWeight φ)
    (hdr : p'.meanEdgeWeight φ ≤ r.meanEdgeWeight φ) :
    (p.append r).totalDist (invPowWeight k) φ ≤ (p'.append r).totalDist (invPowWeight k) φ := by
  rw [totalDist_invPowWeight, totalDist_invPowWeight, Walk.weightSum_append, Walk.weightSum_append,
    Walk.length_append, Walk.length_append]
  rw [Walk.meanEdgeWeight_eq, Walk.meanEdgeWeight_eq] at hdp hdr
  exact pareto2_repaired_algebra hk hmpos hlen hrpos hdp hdr

/-- Left-concatenation Remark for `proposition_pareto2_repaired` (`main.tex:599-600`). -/
theorem proposition_pareto2_repaired_left {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0} {k : ℝ}
    (hk : 1 ≤ k) {a b c : V} {r : Walk G a b} {p p' : Walk G b c}
    (hmpos : 1 ≤ p'.length) (hlen : p'.length ≤ p.length) (hrpos : 1 ≤ r.length)
    (hdp : p.meanEdgeWeight φ ≤ p'.meanEdgeWeight φ)
    (hdr : p'.meanEdgeWeight φ ≤ r.meanEdgeWeight φ) :
    (r.append p).totalDist (invPowWeight k) φ ≤ (r.append p').totalDist (invPowWeight k) φ := by
  rw [totalDist_invPowWeight, totalDist_invPowWeight, Walk.weightSum_append, Walk.weightSum_append,
    Walk.length_append, Walk.length_append, add_comm (r.weightSum φ), add_comm (r.weightSum φ),
    Nat.add_comm r.length, Nat.add_comm r.length]
  rw [Walk.meanEdgeWeight_eq, Walk.meanEdgeWeight_eq] at hdp hdr
  exact pareto2_repaired_algebra hk hmpos hlen hrpos hdp hdr

end Proposition51

section Proposition52

/-- **Counterexample to Proposition 5.2 (`prop:Pareto3`, `main.tex:590-594`) for every `k > 1`**:
on a 6-vertex acyclic digraph with strictly positive edge weights, `P = (0, 2)`, `P' = (0, 1, 2)`,
and `R = (2, 3, 4, 5)` satisfy `l(P) = 1 ≤ 2 = l(P')` and `d(R) = d(P) = d(P') = 1`, yet
`d(P ⊔ R) = (1 + 3^k) / 4^k > (2^k + 3^k) / 5^k = d(P' ⊔ R)`. -/
theorem proposition_pareto3_counterexample {k : ℝ} (hk : 1 < k) :
    ∃ (G : Digraph (Fin 6)) (φ : Fin 6 → Fin 6 → ℝ≥0)
      (p p' : Walk G 0 2) (r : Walk G 2 5),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      p.length ≤ p'.length ∧
      p.totalDist (invPowWeight k) φ ≤ p'.totalDist (invPowWeight k) φ ∧
      r.totalDist (invPowWeight k) φ ≤ p.totalDist (invPowWeight k) φ ∧
      (p'.append r).totalDist (invPowWeight k) φ < (p.append r).totalDist (invPowWeight k) φ := by
  let G : Digraph (Fin 6) := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)⟩
  let w2 : ℝ≥0 := (2 : ℝ≥0) ^ (k - 1)
  let w3 : ℝ≥0 := (3 : ℝ≥0) ^ (k - 1)
  let φ : Fin 6 → Fin 6 → ℝ≥0 := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then w2
    else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) then w3
    else 1
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : G.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : G.Adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h34 : G.Adj 3 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h45 : G.Adj 4 5 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  let p : Walk G 0 2 := .single h02
  let p' : Walk G 0 2 := .cons h01 (.single h12)
  let r : Walk G 2 5 := .cons h23 (.cons h34 (.single h45))
  have hw2pos : 0 < w2 := NNReal.rpow_pos (by norm_num)
  have hw3pos : 0 < w3 := NNReal.rpow_pos (by norm_num)
  have hw2sum : w2 + w2 = (2 : ℝ≥0) ^ k := by
    apply NNReal.coe_injective
    push_cast [w2]
    have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    linarith
  have hw3sum : w3 + (w3 + w3) = (3 : ℝ≥0) ^ k := by
    apply NNReal.coe_injective
    push_cast [w3]
    have h3 : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1) * 3 := by
      rw [← Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
    linarith
  have h23f : ¬ ((2 : Fin 6) = 0 ∧ (3 : Fin 6) = 1 ∨ (2 : Fin 6) = 1 ∧ (3 : Fin 6) = 2) := by
    decide
  have h34f : ¬ ((3 : Fin 6) = 0 ∧ (4 : Fin 6) = 1 ∨ (3 : Fin 6) = 1 ∧ (4 : Fin 6) = 2) := by
    decide
  have h45f : ¬ ((4 : Fin 6) = 0 ∧ (5 : Fin 6) = 1 ∨ (4 : Fin 6) = 1 ∧ (5 : Fin 6) = 2) := by
    decide
  have hdp : p.totalDist (invPowWeight k) φ = 1 := by
    rw [totalDist_invPowWeight]; simp [p, φ]
  have hdp' : p'.totalDist (invPowWeight k) φ = 1 := by
    rw [totalDist_invPowWeight]
    simp only [p', Walk.weightSum_cons, Walk.weightSum_single, Walk.length_cons, Walk.length_single,
      φ]
    simp only [true_and, or_true, true_or, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    norm_num
    rw [hw2sum, div_self (NNReal.rpow_pos (by norm_num : (0 : ℝ≥0) < 2)).ne']
  have hdr : r.totalDist (invPowWeight k) φ = 1 := by
    rw [totalDist_invPowWeight]
    simp only [r, Walk.weightSum_cons, Walk.weightSum_single, Walk.length_cons, Walk.length_single,
      φ, h23f, h34f, h45f, ↓reduceIte, true_and, true_or, or_true]
    rw [hw3sum]
    norm_num
  refine ⟨G, φ, p, p', r, ⟨fun x hx ↦ ?_⟩, ?_, by simp [p, p'], by rw [hdp, hdp'],
    by rw [hdr, hdp], ?_⟩
  · have hlt : ∀ a b : Fin 6, Relation.TransGen G.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> omega
    exact Nat.lt_irrefl x.val (hlt x x hx)
  · intro u v _
    dsimp only [φ]
    split_ifs
    · exact hw2pos
    · exact hw3pos
    · exact zero_lt_one
  · rw [← NNReal.coe_lt_coe, totalDist_invPowWeight, totalDist_invPowWeight]
    have hr_sum : r.weightSum φ = (3 : ℝ≥0) ^ k := by
      simp only [r, Walk.weightSum_cons, Walk.weightSum_single, φ, h23f, h34f, h45f, ↓reduceIte,
        true_and, true_or, or_true]
      exact hw3sum
    have hp'_sum : p'.weightSum φ = (2 : ℝ≥0) ^ k := by
      simp only [p', Walk.weightSum_cons, Walk.weightSum_single, φ, true_and, true_or, or_true,
        ↓reduceIte]
      exact hw2sum
    have hp_sum : p.weightSum φ = 1 := by simp [p, φ]
    have hq_len : (p.append r).length = 4 := by simp [p, r]
    have hq'_len : (p'.append r).length = 5 := by simp [p', r]
    rw [Walk.weightSum_append, Walk.weightSum_append, hp_sum, hp'_sum, hr_sum, hq_len, hq'_len]
    push_cast
    exact prop52_ratio_lt hk

/-- **Proposition 5.2 (`prop:Pareto3`, `main.tex:590-594`) for `k = 1` (`W_t = 1 / t`)**:
if `l(P) ≤ l(P')` and `d(R) ≤ d(P) ≤ d(P')`, then `d(P ⊔ R) ≤ d(P' ⊔ R)`. -/
theorem proposition_pareto3_k_eq_one {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0}
    {a b c : V} {p p' : Walk G a b} {r : Walk G b c}
    (hlen : p.length ≤ p'.length)
    (hdp : p.totalDist invLengthWeight φ ≤ p'.totalDist invLengthWeight φ)
    (hdr : r.totalDist invLengthWeight φ ≤ p.totalDist invLengthWeight φ) :
    (p.append r).totalDist invLengthWeight φ ≤ (p'.append r).totalDist invLengthWeight φ := by
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  simp only [Walk.weightSum_append, Walk.length_append]
  exact pareto3_k1_algebra hlen hdp hdr
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p h0; simp)
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero r h0; simp)

/-- Left-concatenation Remark for `proposition_pareto3_k_eq_one` (`main.tex:599-600`). -/
theorem proposition_pareto3_k_eq_one_left {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0}
    {a b c : V} {r : Walk G a b} {p p' : Walk G b c}
    (hlen : p.length ≤ p'.length)
    (hdp : p.totalDist invLengthWeight φ ≤ p'.totalDist invLengthWeight φ)
    (hdr : r.totalDist invLengthWeight φ ≤ p.totalDist invLengthWeight φ) :
    (r.append p).totalDist invLengthWeight φ ≤ (r.append p').totalDist invLengthWeight φ := by
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq] at hdp hdr ⊢
  simp only [Walk.weightSum_append, Walk.length_append, add_comm (r.weightSum φ),
    Nat.add_comm r.length]
  exact pareto3_k1_algebra hlen hdp hdr
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p h0; simp)
    (fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero r h0; simp)

/-- **Repaired Proposition 5.2 for all `k ≥ 1`**: if `1 ≤ l(P) ≤ l(P')`, `1 ≤ l(R)`,
`d_k(P) ≤ d_k(P')`, and `meanEdgeWeight φ R ≤ d_k(P)`, then `d_k(P ⊔ R) ≤ d_k(P' ⊔ R)`. -/
theorem proposition_pareto3_repaired {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0} {k : ℝ}
    (hk : 1 ≤ k) {a b c : V} {p p' : Walk G a b} {r : Walk G b c}
    (hnpos : 1 ≤ p.length) (hlen : p.length ≤ p'.length) (hrpos : 1 ≤ r.length)
    (hdp : p.totalDist (invPowWeight k) φ ≤ p'.totalDist (invPowWeight k) φ)
    (hdr : r.meanEdgeWeight φ ≤ p.totalDist (invPowWeight k) φ) :
    (p.append r).totalDist (invPowWeight k) φ ≤ (p'.append r).totalDist (invPowWeight k) φ := by
  simp only [totalDist_invPowWeight, Walk.meanEdgeWeight_eq, Walk.weightSum_append,
    Walk.length_append] at hdp hdr ⊢
  exact pareto3_repaired_algebra hk hnpos hlen hrpos hdp hdr

/-- Left-concatenation Remark for `proposition_pareto3_repaired` (`main.tex:599-600`). -/
theorem proposition_pareto3_repaired_left {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0} {k : ℝ}
    (hk : 1 ≤ k) {a b c : V} {r : Walk G a b} {p p' : Walk G b c}
    (hnpos : 1 ≤ p.length) (hlen : p.length ≤ p'.length) (hrpos : 1 ≤ r.length)
    (hdp : p.totalDist (invPowWeight k) φ ≤ p'.totalDist (invPowWeight k) φ)
    (hdr : r.meanEdgeWeight φ ≤ p.totalDist (invPowWeight k) φ) :
    (r.append p).totalDist (invPowWeight k) φ ≤ (r.append p').totalDist (invPowWeight k) φ := by
  simp only [totalDist_invPowWeight, Walk.meanEdgeWeight_eq, Walk.weightSum_append,
    Walk.length_append, add_comm (r.weightSum φ), Nat.add_comm r.length] at hdp hdr ⊢
  exact pareto3_repaired_algebra hk hnpos hlen hrpos hdp hdr

end Proposition52

section MonotoneConditionsAndParetoFilters

variable {V : Type*} {G : Digraph V}

/-- The `R`-dependent relation `P ≼_R^1 Q` (`main.tex:603-606`):
`l(P) ≥ l(Q)` and `d(P) ≤ d(Q) ≤ d(R)`. -/
def pathLe1R (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b c : V} (r : Walk G b c) (p q : Walk G a b) :
    Prop :=
  q.length ≤ p.length ∧ p.totalDist W φ ≤ q.totalDist W φ ∧ q.totalDist W φ ≤ r.totalDist W φ

/-- The `R`-dependent relation `P ≼_R^2 Q` (`main.tex:607-611`):
`l(P) ≤ l(Q)` and `d(R) ≤ d(P) ≤ d(Q)`. -/
def pathLe2R (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b c : V} (r : Walk G b c) (p q : Walk G a b) :
    Prop :=
  p.length ≤ q.length ∧ r.totalDist W φ ≤ p.totalDist W φ ∧ p.totalDist W φ ≤ q.totalDist W φ

/-- The `R`-independent preorder `P ≼^1 Q` (`main.tex:623`): `l(P) ≥ l(Q)` and `d(P) ≤ d(Q)`. -/
def pathLe1 (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p q : Walk G a b) : Prop :=
  q.length ≤ p.length ∧ p.totalDist W φ ≤ q.totalDist W φ

/-- Strict dominance under `pathLe1`. -/
def pathLt1 (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p q : Walk G a b) : Prop :=
  pathLe1 W φ p q ∧ ¬ pathLe1 W φ q p

/-- The `R`-independent preorder `P ≼^2 Q` (`main.tex:643`): `l(P) ≤ l(Q)` and `d(P) ≤ d(Q)`. -/
def pathLe2 (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p q : Walk G a b) : Prop :=
  p.length ≤ q.length ∧ p.totalDist W φ ≤ q.totalDist W φ

/-- Strict dominance under `pathLe2`. -/
def pathLt2 (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p q : Walk G a b) : Prop :=
  pathLe2 W φ p q ∧ ¬ pathLe2 W φ q p

/-- Sharpened Pareto front `𝒫_1*(a, b)` under `≼^1` (`set:filter_path2`, `main.tex:631`). -/
def pathPareto1 (G : Digraph V) (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) (a b : V) : Set (Walk G a b) :=
  { p | ∀ p' : Walk G a b, ¬ pathLt1 W φ p' p }

/-- Sharpened Pareto front `𝒫_2*(a, b)` under `≼^2` (`set:filter_path3`, `main.tex:643`). -/
def pathPareto2 (G : Digraph V) (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) (a b : V) : Set (Walk G a b) :=
  { p | ∀ p' : Walk G a b, ¬ pathLt2 W φ p' p }

/-- Equation (5.2) (`eq:condition2`, `main.tex:618-622`): `d(P) ≤ φ(b, c)` for all `P ∈ 𝒫(a, b)`
and `(b, c) ∈ E`. -/
def Condition2 (G : Digraph V) (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) : Prop :=
  ∀ a b c : V, ∀ p : Walk G a b, G.Adj b c → p.totalDist W φ ≤ φ b c

/-- Equation (5.3) (`eq:condition2_2`, `main.tex:624-627`): `φ(a, b) ≤ φ(b, c)` for all
consecutive edges `(a, b), (b, c) ∈ E`. -/
def Condition2Edge (G : Digraph V) (φ : V → V → ℝ≥0) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → φ a b ≤ φ b c

/-- Equation (5.5) (`eq:condition3`, `main.tex:635-639`): `φ(b, c) ≤ d(P)` for all positive-length
paths `P ∈ 𝒫(a, b)` and `(b, c) ∈ E`. -/
def Condition3 (G : Digraph V) (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) : Prop :=
  ∀ a b c : V, ∀ p : Walk G a b, 1 ≤ p.length → G.Adj b c → φ b c ≤ p.totalDist W φ

/-- Non-increasing edge weight condition (`main.tex:640`): `φ(b, c) ≤ φ(a, b)` for all
consecutive edges `(a, b), (b, c) ∈ E`. -/
def Condition3Edge (G : Digraph V) (φ : V → V → ℝ≥0) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → φ b c ≤ φ a b

/-- Characterization of `pathLe1`. -/
theorem pathLe1_iff {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {a b : V} {p q : Walk G a b} :
    pathLe1 W φ p q ↔ q.length ≤ p.length ∧ p.totalDist W φ ≤ q.totalDist W φ := by
  rfl

/-- Characterization of `pathLe2`. -/
theorem pathLe2_iff {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {a b : V} {p q : Walk G a b} :
    pathLe2 W φ p q ↔ p.length ≤ q.length ∧ p.totalDist W φ ≤ q.totalDist W φ := by
  rfl

/-- Membership characterization for `pathPareto1`. -/
theorem mem_pathPareto1_iff {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {a b : V} {p : Walk G a b} :
    p ∈ pathPareto1 G W φ a b ↔ ∀ p' : Walk G a b, ¬ pathLt1 W φ p' p := by
  rfl

/-- Characterization of `pathLt1`. -/
theorem pathLt1_iff {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {a b : V} {p q : Walk G a b} :
    pathLt1 W φ p q ↔ pathLe1 W φ p q ∧ ¬ pathLe1 W φ q p := by
  rfl

/-- Characterization of `Condition2Edge`. -/
theorem condition2Edge_iff {φ : V → V → ℝ≥0} :
    Condition2Edge G φ ↔ ∀ a b c : V, G.Adj a b → G.Adj b c → φ a b ≤ φ b c := by
  rfl

/-- Characterization of `Condition3Edge`. -/
theorem condition3Edge_iff {φ : V → V → ℝ≥0} :
    Condition3Edge G φ ↔ ∀ a b c : V, G.Adj a b → G.Adj b c → φ b c ≤ φ a b := by
  rfl

/-- Characterization of `Condition3`. -/
theorem condition3_iff {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} :
    Condition3 G W φ ↔
      ∀ a b c : V, ∀ p : Walk G a b, 1 ≤ p.length → G.Adj b c → φ b c ≤ p.totalDist W φ := by
  rfl

private theorem weightSum_le_length_mul_of_condition2Edge {φ : V → V → ℝ≥0}
    (hcond : Condition2Edge G φ) :
    ∀ {a b c : V} (p : Walk G a b), G.Adj b c → p.weightSum φ ≤ (p.length : ℝ≥0) * φ b c := by
  intro a b c p hbc
  induction p with
  | nil => simp
  | cons hab q ih =>
    rename_i u v w
    have hq := ih hbc
    have hchain : ∀ {x y z : V} (r : Walk G y z), G.Adj x y → G.Adj z c → φ x y ≤ φ z c := by
      intro x y z r
      induction r generalizing x with
      | nil => intro hxy hzc; exact hcond _ _ _ hxy hzc
      | cons hyu r' ihr =>
        intro hxy hzc
        exact le_trans (hcond _ _ _ hxy hyu) (ihr hyu hzc)
    have hfirst : φ u v ≤ φ w c := hchain q hab hbc
    simp only [Walk.weightSum_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm ((q.length : ℝ≥0) * φ w c)]
    exact add_le_add hfirst hq

private theorem length_mul_le_weightSum_of_condition2Edge {φ : V → V → ℝ≥0}
    (hcond : Condition2Edge G φ) {b y c : V} (hby : G.Adj b y) (q : Walk G y c) :
    ((Walk.cons hby q).length : ℝ≥0) * φ b y ≤ (Walk.cons hby q).weightSum φ := by
  induction q generalizing b with
  | nil => simp
  | cons hyz q' ih =>
    rename_i y' z' w'
    have h1 : φ b y' ≤ φ y' z' := hcond _ _ _ hby hyz
    have h2 := ih hyz
    have h3 : ((Walk.cons hyz q').length : ℝ≥0) * φ b y' ≤
        ((Walk.cons hyz q').length : ℝ≥0) * φ y' z' :=
      mul_le_mul_right h1 _
    have h4 : ((Walk.cons hyz q').length : ℝ≥0) * φ b y' ≤ (Walk.cons hyz q').weightSum φ :=
      le_trans h3 h2
    rw [Walk.length_cons (h := hby), Walk.weightSum_cons (h := hby), Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ (φ b y')]
    exact add_le_add_right h4 (φ b y')

/-- **Section 5 Item 1 implication (`main.tex:628`)**: `Condition2Edge` (Eq. (5.3)) implies
`Condition2` (Eq. (5.2)) for ALL inverse-power exponents `k ≥ 1`. -/
theorem condition2_of_condition2Edge {φ : V → V → ℝ≥0} {k : ℝ} (hk : 1 ≤ k)
    (hcond : Condition2Edge G φ) : Condition2 G (invPowWeight k) φ := by
  intro a b c p hbc
  rcases Nat.eq_zero_or_pos p.length with hp0 | hppos
  · obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p hp0
    simp
  · rw [totalDist_invPowWeight]
    have hsum := weightSum_le_length_mul_of_condition2Edge hcond p hbc
    have hlen_pos : (0 : ℝ≥0) < (p.length : ℝ≥0) := by exact_mod_cast hppos
    have hlen_ge1 : (1 : ℝ≥0) ≤ (p.length : ℝ≥0) := by exact_mod_cast hppos
    have hpow_ge : (p.length : ℝ≥0) ≤ (p.length : ℝ≥0) ^ k := by
      simpa using NNReal.rpow_le_rpow_of_exponent_le hlen_ge1 hk
    rw [div_le_iff₀ (NNReal.rpow_pos hlen_pos)]
    calc
      p.weightSum φ ≤ (p.length : ℝ≥0) * φ b c := hsum
      _ ≤ (p.length : ℝ≥0) ^ k * φ b c := mul_le_mul_left hpow_ge _
      _ = φ b c * (p.length : ℝ≥0) ^ k := mul_comm _ _

private theorem length_mul_le_weightSum_of_condition3Edge {φ : V → V → ℝ≥0}
    (hcond : Condition3Edge G φ) :
    ∀ {a b c : V} (p : Walk G a b), G.Adj b c → (p.length : ℝ≥0) * φ b c ≤ p.weightSum φ := by
  intro a b c p hbc
  induction p with
  | nil => simp
  | cons hab q ih =>
    rename_i u v w
    have hq := ih hbc
    have hchain : ∀ {x y z : V} (r : Walk G y z), G.Adj x y → G.Adj z c → φ z c ≤ φ x y := by
      intro x y z r
      induction r generalizing x with
      | nil => intro hxy hzc; exact hcond _ _ _ hxy hzc
      | cons hyu r' ihr =>
        intro hxy hzc
        exact le_trans (ihr hyu hzc) (hcond _ _ _ hxy hyu)
    have hfirst : φ w c ≤ φ u v := hchain q hab hbc
    simp only [Walk.weightSum_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm ((q.length : ℝ≥0) * φ w c)]
    exact add_le_add hfirst hq

/-- **Section 5 Item 2 implication (`main.tex:640`) for `k = 1`**: `Condition3Edge` implies
`Condition3` (Eq. (5.5)) when `W_t = 1 / t`. -/
theorem condition3_of_condition3Edge_k_eq_one {φ : V → V → ℝ≥0}
    (hcond : Condition3Edge G φ) : Condition3 G invLengthWeight φ := by
  intro a b c p hp hbc
  rw [totalDist_invLengthWeight, Walk.meanEdgeWeight_eq]
  have hlen_pos : (0 : ℝ≥0) < (p.length : ℝ≥0) := by exact_mod_cast hp
  rw [le_div_iff₀ hlen_pos, mul_comm]
  exact length_mul_le_weightSum_of_condition3Edge hcond p hbc

/-- **Counterexample to the Section 5 Item 2 edge-condition implication (`main.tex:640`) for every
`k > 1`**: on the 4-vertex acyclic chain `0 → 1 → 2 → 3` with constant weight `φ = 1`,
`Condition3Edge` holds, yet `d((0, 1, 2)) = 2 / 2^k < 1 = φ(2, 3)`, violating Eq. (5.5). -/
theorem condition3Edge_not_imp_condition3 {k : ℝ} (hk : 1 < k) :
    ∃ (G : Digraph (Fin 4)) (φ : Fin 4 → Fin 4 → ℝ≥0),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      Condition3Edge G φ ∧ ¬ Condition3 G (invPowWeight k) φ := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦ u.val + 1 = v.val⟩
  let φ : Fin 4 → Fin 4 → ℝ≥0 := fun _ _ ↦ 1
  have h01 : G.Adj 0 1 := rfl
  have h12 : G.Adj 1 2 := rfl
  have h23 : G.Adj 2 3 := rfl
  refine ⟨G, φ, ⟨fun x hx ↦ ?_⟩, fun _ _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl, fun h3 ↦ ?_⟩
  · have hlt : ∀ a b : Fin 4, Relation.TransGen G.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => omega
      | tail _ h ih => omega
    exact Nat.lt_irrefl x.val (hlt x x hx)
  · let p : Walk G 0 2 := .cons h01 (.single h12)
    have hle := h3 0 2 3 p (by simp [p]) h23
    rw [totalDist_invPowWeight, ← NNReal.coe_le_coe] at hle
    have hsum : p.weightSum φ = 2 := by simp [p, φ]; norm_num
    have hlen : p.length = 2 := by simp [p]
    rw [hsum, hlen] at hle
    push_cast [φ] at hle
    have hlt : (2 : ℝ) < (2 : ℝ) ^ k := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ k < 1 :=
      (div_lt_one (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) k)).mpr hlt
    linarith

private theorem totalDist_append_single_ge_of_le {φ : V → V → ℝ≥0} {a b c : V}
    (p : Walk G a b) (hbc : G.Adj b c)
    (hle : p.totalDist invLengthWeight φ ≤ φ b c) :
    p.totalDist invLengthWeight φ ≤ (p.append (Walk.single hbc)).totalDist invLengthWeight φ := by
  rw [← NNReal.coe_le_coe, totalDist_invLengthWeight, totalDist_invLengthWeight]
  rcases Nat.eq_zero_or_pos p.length with hp0 | hppos
  · obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p hp0
    simp [Walk.meanEdgeWeight_eq]
  · rw [Walk.meanEdgeWeight_eq, Walk.meanEdgeWeight_eq, Walk.weightSum_append,
      Walk.length_append, Walk.weightSum_single, Walk.length_single]
    have hsp : (p.weightSum φ : ℝ) = (p.length : ℝ) * (p.meanEdgeWeight φ : ℝ) := by
      exact_mod_cast Walk.weightSum_eq_length_mul_meanEdgeWeight φ p hppos
    have h1R : (p.meanEdgeWeight φ : ℝ) ≤ (φ b c : ℝ) := by
      simpa [totalDist_invLengthWeight] using (NNReal.coe_le_coe.mpr hle)
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one,
      NNReal.coe_one]
    have hpR : (0 : ℝ) < (p.length : ℝ) := Nat.cast_pos.mpr hppos
    rw [div_le_div_iff₀ hpR (by linarith), hsp]
    nlinarith [hsp]

private theorem totalDist_le_of_condition2_k_eq_one {φ : V → V → ℝ≥0}
    (hcond : Condition2 G invLengthWeight φ) {a b c : V} (p : Walk G a b) (r : Walk G b c)
    (hr : 1 ≤ r.length) :
    p.totalDist invLengthWeight φ ≤ r.totalDist invLengthWeight φ ∧
      p.totalDist invLengthWeight φ ≤ (p.append r).totalDist invLengthWeight φ := by
  induction r generalizing a with
  | nil => simp at hr
  | cons hby q ih =>
    rename_i u v w
    cases q with
    | nil =>
      have h1 : p.totalDist invLengthWeight φ ≤ φ u v := hcond _ _ _ p hby
      have hsingle : (Walk.cons hby Walk.nil).totalDist invLengthWeight φ = φ u v := by
        rw [← Walk.single_eq_cons, Walk.totalDist_single, invLengthWeight_eq]
        simp
      refine ⟨hsingle ▸ h1, ?_⟩
      rw [← Walk.single_eq_cons]
      exact totalDist_append_single_ge_of_le p hby h1
    | cons hyz q' =>
      rename_i z'
      have h1 : p.totalDist invLengthWeight φ ≤ φ u v := hcond _ _ _ p hby
      have hstep := totalDist_append_single_ge_of_le p hby h1
      have hih := ih (p.append (Walk.single hby)) (by simp)
      have h2 : p.totalDist invLengthWeight φ ≤
          (Walk.cons hyz q').totalDist invLengthWeight φ := le_trans hstep hih.1
      have h3 : p.totalDist invLengthWeight φ ≤
          (p.append (Walk.cons hby (Walk.cons hyz q'))).totalDist invLengthWeight φ := by
        have hassoc : p.append (Walk.cons hby (Walk.cons hyz q')) =
            (p.append (Walk.single hby)).append (Walk.cons hyz q') := by
          rw [Walk.append_assoc, Walk.single_append]
        rw [hassoc]
        exact le_trans hstep hih.2
      refine ⟨?_, h3⟩
      rw [← NNReal.coe_le_coe,
        totalDist_invLengthWeight (p := Walk.cons hby (Walk.cons hyz q')),
        Walk.meanEdgeWeight_eq, Walk.weightSum_cons (h := hby), Walk.length_cons (h := hby)]
      have hqlen : 1 ≤ (Walk.cons hyz q').length := by simp
      have hsq : ((Walk.cons hyz q').weightSum φ : ℝ) =
          ((Walk.cons hyz q').length : ℝ) * ((Walk.cons hyz q').meanEdgeWeight φ : ℝ) := by
        exact_mod_cast Walk.weightSum_eq_length_mul_meanEdgeWeight φ (Walk.cons hyz q') hqlen
      have h1R : (p.totalDist invLengthWeight φ : ℝ) ≤ (φ u v : ℝ) := NNReal.coe_le_coe.mpr h1
      have h2R : (p.totalDist invLengthWeight φ : ℝ) ≤
          ((Walk.cons hyz q').meanEdgeWeight φ : ℝ) := by
        simpa [totalDist_invLengthWeight] using (NNReal.coe_le_coe.mpr h2)
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one,
        NNReal.coe_one]
      have hqR : (0 : ℝ) < ((Walk.cons hyz q').length : ℝ) := Nat.cast_pos.mpr hqlen
      rw [le_div_iff₀ (by linarith), hsq]
      nlinarith

/-- **Section 5 Item 1 (`k = 1`, under Condition (5.2))**: if `Condition2 G invLengthWeight φ`
holds and `P ≼^1 P'`, then `d(P ⊔ R) ≤ d(P' ⊔ R)` for every continuation `R : Walk G b c`. -/
theorem pareto1_append_mono_of_condition2_k_eq_one {φ : V → V → ℝ≥0}
    (hcond : Condition2 G invLengthWeight φ) {a b c : V} {p p' : Walk G a b}
    (h : pathLe1 invLengthWeight φ p p') (r : Walk G b c) :
    (p.append r).totalDist invLengthWeight φ ≤ (p'.append r).totalDist invLengthWeight φ := by
  rcases Nat.eq_zero_or_pos r.length with hr0 | hrpos
  · obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero r hr0
    simpa using (pathLe1_iff.mp h).2
  · have hdr := (totalDist_le_of_condition2_k_eq_one hcond p' r hrpos).1
    exact proposition_pareto2_k_eq_one (pathLe1_iff.mp h).1 (pathLe1_iff.mp h).2 hdr

/-- **Section 5 Item 1 (ALL `k ≥ 1`, under Condition (5.3))**: if edge weights are non-decreasing
along consecutive edges (`Condition2Edge G φ`), then `P ≼^1 P'` implies `d_k(P ⊔ R) ≤ d_k(P' ⊔ R)`
for every real `k ≥ 1` and every continuation `R : Walk G b c` (via Jensen's inequality on
`t ↦ t^{-(k-1)}`). -/
theorem pareto1_append_mono_of_condition2Edge {φ : V → V → ℝ≥0} {k : ℝ} (hk : 1 ≤ k)
    (hcond : Condition2Edge G φ) {a b c : V} {p p' : Walk G a b}
    (h : pathLe1 (invPowWeight k) φ p p') (r : Walk G b c) :
    (p.append r).totalDist (invPowWeight k) φ ≤ (p'.append r).totalDist (invPowWeight k) φ := by
  rcases Nat.eq_zero_or_pos r.length with hr0 | hrpos
  · obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero r hr0
    simpa using (pathLe1_iff.mp h).2
  · rcases Nat.eq_zero_or_pos p'.length with hm0 | hmpos
    · obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p' hm0
      have hdp0 : p.totalDist (invPowWeight k) φ = 0 := by
        have hle := (pathLe1_iff.mp h).2
        simp only [Walk.totalDist_nil] at hle
        exact le_antisymm hle zero_le
      have hpsum : p.weightSum φ = 0 := by
        rcases Nat.eq_zero_or_pos p.length with hp0 | hppos
        · obtain ⟨_, rfl⟩ := Walk.eq_nil_of_length_eq_zero p hp0; simp
        · rw [Walk.totalDist_eq] at hdp0
          exact (mul_eq_zero.mp hdp0).resolve_left (invPowWeight_ne_zero k hppos)
      rw [totalDist_invPowWeight, totalDist_invPowWeight, ← NNReal.coe_le_coe]
      simp only [Walk.weightSum_append, Walk.length_append, hpsum, Walk.weightSum_nil,
        Walk.length_nil, zero_add, NNReal.coe_div, NNReal.coe_rpow, NNReal.coe_natCast]
      have hrR : (0 : ℝ) < (r.length : ℝ) := by exact_mod_cast hrpos
      have hpow : ((r.length : ℝ) ^ k) ≤ (((p.length + r.length : ℕ) : ℝ) ^ k) :=
        Real.rpow_le_rpow hrR.le (by exact_mod_cast Nat.le_add_left _ _) (by linarith)
      exact div_le_div_of_nonneg_left (NNReal.coe_nonneg _) (Real.rpow_pos_of_pos hrR k) hpow
    · have hnpos : 1 ≤ p.length := le_trans hmpos (pathLe1_iff.mp h).1
      cases r with
      | nil => simp at hrpos
      | cons hby q =>
        rename_i y'
        have hple : p.weightSum φ ≤ (p.length : ℝ≥0) * φ b y' :=
          weightSum_le_length_mul_of_condition2Edge hcond p hby
        have hrge : ((Walk.cons hby q).length : ℝ≥0) * φ b y' ≤ (Walk.cons hby q).weightSum φ :=
          length_mul_le_weightSum_of_condition2Edge hcond hby q
        rw [← NNReal.coe_le_coe, totalDist_invPowWeight, totalDist_invPowWeight]
        set n : ℝ := (p.length : ℝ)
        set m : ℝ := (p'.length : ℝ)
        set rl : ℝ := ((Walk.cons hby q).length : ℝ)
        set A : ℝ := (p.meanEdgeWeight φ : ℝ)
        set C : ℝ := ((Walk.cons hby q).meanEdgeWeight φ : ℝ)
        have hmR : 0 < m := Nat.cast_pos.mpr hmpos
        have hnR : 0 < n := Nat.cast_pos.mpr hnpos
        have hrR : 0 < rl := Nat.cast_pos.mpr hrpos
        have hnm : m ≤ n := Nat.cast_le.mpr (pathLe1_iff.mp h).1
        have hA0 : 0 ≤ A := NNReal.coe_nonneg _
        have hAC : A ≤ C := by
          have h1 : A ≤ (φ b y' : ℝ) := by
            have h' : (p.weightSum φ : ℝ) ≤ n * (φ b y' : ℝ) := by
              simpa [n] using NNReal.coe_le_coe.mpr hple
            have hAeq : A = (p.weightSum φ : ℝ) / n := by
              simp [A, n, Walk.meanEdgeWeight_eq]
            rw [hAeq, div_le_iff₀ hnR]
            linarith
          have h2 : (φ b y' : ℝ) ≤ C := by
            have h' : rl * (φ b y' : ℝ) ≤ ((Walk.cons hby q).weightSum φ : ℝ) := by
              simpa [rl] using NNReal.coe_le_coe.mpr hrge
            have hCeq : C = ((Walk.cons hby q).weightSum φ : ℝ) / rl := by
              simp [C, rl, Walk.meanEdgeWeight_eq]
            rw [hCeq, le_div_iff₀ hrR]
            linarith
          exact le_trans h1 h2
        have hsp : (p.weightSum φ : ℝ) = n * A := by
          simpa [n, A] using congrArg NNReal.toReal
            (Walk.weightSum_eq_length_mul_meanEdgeWeight φ p hnpos)
        have hsr : ((Walk.cons hby q).weightSum φ : ℝ) = rl * C := by
          simpa [rl, C] using congrArg NNReal.toReal
            (Walk.weightSum_eq_length_mul_meanEdgeWeight φ (Walk.cons hby q) hrpos)
        have hsp' : m ^ k * A / n ^ (k - 1) ≤ (p'.weightSum φ : ℝ) := by
          have hdpR : (p.weightSum φ : ℝ) / n ^ k ≤ (p'.weightSum φ : ℝ) / m ^ k := by
            have := NNReal.coe_le_coe.mpr (pathLe1_iff.mp h).2
            simpa [n, m, totalDist_invPowWeight] using this
          rw [hsp] at hdpR
          have hnk : n ^ k = n * n ^ (k - 1) := by
            rw [mul_comm, ← Real.rpow_add_one hnR.ne', sub_add_cancel]
          rw [hnk, mul_div_mul_left _ _ hnR.ne'] at hdpR
          have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hmR k)).mp hdpR
          simpa [mul_div_assoc, mul_comm] using hmul
        have hharm := harmonic_power_ineq hk hmR hnR hrR.le
        have hmain : (n * A + rl * A) / (n + rl) ^ k ≤
            (m ^ k * A / n ^ (k - 1) + rl * A) / (m + rl) ^ k := by
          have hnr_pos : 0 < n + rl := by linarith
          have hmr_pos : 0 < m + rl := by linarith
          have hnk1 : (n + rl) ^ k = (n + rl) * (n + rl) ^ (k - 1) := by
            rw [mul_comm, ← Real.rpow_add_one hnr_pos.ne', sub_add_cancel]
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hnr_pos k) (Real.rpow_pos_of_pos hmr_pos k)]
          have hlhs : (n * A + rl * A) * (m + rl) ^ k = A * ((n + rl) * (m + rl) ^ k) := by ring
          have hrhs : (m ^ k * A / n ^ (k - 1) + rl * A) * (n + rl) ^ k =
              A * ((n + rl) * ((n + rl) ^ (k - 1) * (m ^ k + rl * n ^ (k - 1)) /
                n ^ (k - 1))) := by
            rw [hnk1]
            field_simp [(Real.rpow_pos_of_pos hnR (k - 1)).ne']
          rw [hlhs, hrhs]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hnr_pos.le) hA0
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hnR (k - 1))).mpr hharm
        have hdelta : rl * (C - A) / (n + rl) ^ k ≤ rl * (C - A) / (m + rl) ^ k := by
          have hpow : (m + rl) ^ k ≤ (n + rl) ^ k :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          exact div_le_div_of_nonneg_left (mul_nonneg hrR.le (sub_nonneg.mpr hAC))
            (Real.rpow_pos_of_pos (by linarith) k) hpow
        simp only [Walk.weightSum_append, Walk.length_append, NNReal.coe_div, NNReal.coe_add,
          NNReal.coe_rpow, NNReal.coe_natCast, Nat.cast_add]
        change ((p.weightSum φ : ℝ) + ((Walk.cons hby q).weightSum φ : ℝ)) / (n + rl) ^ k ≤
          ((p'.weightSum φ : ℝ) + ((Walk.cons hby q).weightSum φ : ℝ)) / (m + rl) ^ k
        rw [hsp, hsr]
        have h1 : (n * A + rl * C) / (n + rl) ^ k =
            (n * A + rl * A) / (n + rl) ^ k + rl * (C - A) / (n + rl) ^ k := by
          rw [← add_div]; congr 1; ring
        have h2 : (m ^ k * A / n ^ (k - 1) + rl * C) / (m + rl) ^ k =
            (m ^ k * A / n ^ (k - 1) + rl * A) / (m + rl) ^ k + rl * (C - A) / (m + rl) ^ k := by
          rw [← add_div]; congr 1; ring
        have h3 : (m ^ k * A / n ^ (k - 1) + rl * C) / (m + rl) ^ k ≤
            ((p'.weightSum φ : ℝ) + rl * C) / (m + rl) ^ k :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos (by linarith) k).le
        linarith

private theorem meanEdgeWeight_le_of_condition3 {φ : V → V → ℝ≥0} {k : ℝ} (hk : 1 ≤ k)
    (hcond : Condition3 G (invPowWeight k) φ) {a b c : V} (p : Walk G a b) (hp : 1 ≤ p.length)
    (r : Walk G b c) (hr : 1 ≤ r.length) :
    r.meanEdgeWeight φ ≤ p.totalDist (invPowWeight k) φ := by
  have hsum : ∀ {x y : V} (q : Walk G x y) (p0 : Walk G a x), 1 ≤ p0.length →
      q.weightSum φ ≤ (q.length : ℝ≥0) * p0.totalDist (invPowWeight k) φ := by
    intro x y q
    induction q with
    | nil => intro _ _; simp
    | cons hxy q' ih =>
      rename_i u v w
      intro p0 hp0
      have hedge : φ u v ≤ p0.totalDist (invPowWeight k) φ := hcond _ _ _ p0 hp0 hxy
      have hstep : (p0.append (Walk.single hxy)).totalDist (invPowWeight k) φ ≤
          p0.totalDist (invPowWeight k) φ := by
        rw [← NNReal.coe_le_coe, totalDist_invPowWeight]
        set n : ℝ := (p0.length : ℝ)
        set A : ℝ := (p0.totalDist (invPowWeight k) φ : ℝ)
        have hn1 : 1 ≤ n := Nat.one_le_cast.mpr hp0
        have hA0 : 0 ≤ A := NNReal.coe_nonneg _
        have hsp0 : (p0.weightSum φ : ℝ) = n ^ k * A := by
          have h1 : A = (p0.weightSum φ : ℝ) / n ^ k := by simp [A, n, totalDist_invPowWeight]
          rw [h1, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) k).ne']
        have hedgeR : (φ u v : ℝ) ≤ A := by exact_mod_cast hedge
        have hpow_ge : n ^ k + 1 ≤ (n + 1) ^ k := by
          have h1 : n ^ (k - 1) ≤ (n + 1) ^ (k - 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have h2 : (1 : ℝ) ≤ (n + 1) ^ (k - 1) := by
            simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
              (by linarith : (1 : ℝ) ≤ n + 1) (by linarith : 0 ≤ k - 1)
          have hnk : n ^ k = n * n ^ (k - 1) := by
            rw [mul_comm, ← Real.rpow_add_one (by linarith : n ≠ 0), sub_add_cancel]
          have hn1k : (n + 1) ^ k = (n + 1) * (n + 1) ^ (k - 1) := by
            rw [mul_comm, ← Real.rpow_add_one (by linarith : n + 1 ≠ 0), sub_add_cancel]
          rw [hnk, hn1k]
          nlinarith
        simp only [Walk.weightSum_append, Walk.weightSum_single, Walk.length_append,
          Walk.length_single, NNReal.coe_div, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_natCast,
          Nat.cast_add, Nat.cast_one]
        change ((p0.weightSum φ : ℝ) + (φ u v : ℝ)) / (n + 1) ^ k ≤ A
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) k), hsp0]
        nlinarith
      have hq' := ih (p0.append (Walk.single hxy)) (by simp)
      have hq'le : q'.weightSum φ ≤ (q'.length : ℝ≥0) * p0.totalDist (invPowWeight k) φ :=
        le_trans hq' (mul_le_mul_right hstep _)
      simp only [Walk.weightSum_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul]
      rw [add_comm ((q'.length : ℝ≥0) * p0.totalDist (invPowWeight k) φ)]
      exact add_le_add hedge hq'le
  have hrpos : (0 : ℝ≥0) < (r.length : ℝ≥0) := by exact_mod_cast hr
  rw [Walk.meanEdgeWeight_eq, div_le_iff₀ hrpos, mul_comm]
  exact hsum r p hp

/-- **Section 5 Item 2 (ALL `k ≥ 1`, under Condition (5.5))**: if `Condition3 G (invPowWeight k) φ`
holds, then `P ≼^2 P'` (for `l(P) ≥ 1`) implies `d_k(P ⊔ R) ≤ d_k(P' ⊔ R)` for every
continuation `R : Walk G b c`. -/
theorem pareto2_append_mono_of_condition3 {φ : V → V → ℝ≥0} {k : ℝ} (hk : 1 ≤ k)
    (hcond : Condition3 G (invPowWeight k) φ) {a b c : V} {p p' : Walk G a b}
    (hp : 1 ≤ p.length) (h : pathLe2 (invPowWeight k) φ p p') (r : Walk G b c) :
    (p.append r).totalDist (invPowWeight k) φ ≤ (p'.append r).totalDist (invPowWeight k) φ := by
  rcases Nat.eq_zero_or_pos r.length with hr0 | hrpos
  · obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero r hr0
    simpa using (pathLe2_iff.mp h).2
  · have hmean := meanEdgeWeight_le_of_condition3 hk hcond p hp r hrpos
    exact proposition_pareto3_repaired hk hp (pathLe2_iff.mp h).1 hrpos (pathLe2_iff.mp h).2 hmean

private theorem exists_minimal_in_finite_preorder {α : Type*} [Finite α]
    (R : α → α → Prop) (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (x : α) : ∃ y, R y x ∧ ∀ z, ¬ (R z y ∧ ¬ R y z) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S : Finset α := Finset.univ.filter fun q ↦ R q x
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrefl x⟩
  have haux : ∀ (n : ℕ) (T : Finset α), T.card = n → T.Nonempty →
      ∃ q ∈ T, ∀ r ∈ T, ¬ (R r q ∧ ¬ R q r) := by
    intro n
    refine Nat.strong_induction_on n fun n ih T hcard hne ↦ ?_
    obtain ⟨u, hu⟩ := hne
    by_cases hmin : ∀ r ∈ T, ¬ (R r u ∧ ¬ R u r)
    · exact ⟨u, hu, hmin⟩
    · push Not at hmin
      obtain ⟨v, hvT, hvu, huv⟩ := hmin
      let T' : Finset α := T.filter fun r ↦ R r u ∧ ¬ R u r
      have hvT' : v ∈ T' := Finset.mem_filter.mpr ⟨hvT, hvu, huv⟩
      have hsub : T' ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ T, fun heq ↦ ?_⟩
        exact (Finset.mem_filter.mp (heq ▸ hu)).2.2 (hrefl u)
      have hlt : T'.card < n := hcard ▸ Finset.card_lt_card hsub
      obtain ⟨q, hqT', hqmin⟩ := ih T'.card hlt T' rfl ⟨v, hvT'⟩
      have hqT : q ∈ T := (Finset.mem_filter.mp hqT').1
      have hqu : R q u := (Finset.mem_filter.mp hqT').2.1
      have huq : ¬ R u q := (Finset.mem_filter.mp hqT').2.2
      refine ⟨q, hqT, fun r hrT ⟨hrq, hqr⟩ ↦ ?_⟩
      have hru : R r u := htrans hrq hqu
      have hur : ¬ R u r := fun hur ↦ huq (htrans hur hrq)
      exact hqmin r (Finset.mem_filter.mpr ⟨hrT, hru, hur⟩) ⟨hrq, hqr⟩
  obtain ⟨q, hqS, hqmin⟩ := haux S.card S rfl ⟨x, hxS⟩
  have hqx : R q x := (Finset.mem_filter.mp hqS).2
  refine ⟨q, hqx, fun z ⟨hzq, hqz⟩ ↦ ?_⟩
  exact hqmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, htrans hzq hqx⟩) ⟨hzq, hqz⟩

/-- In a finite acyclic digraph, every walk `p : Walk G a b` is dominated under `≼^1` by some
walk in `pathPareto1 G W φ a b`. -/
theorem exists_mem_pathPareto1_le_of_acyclic [Finite V] (hacyc : Relation.Acyclic G.Adj)
    (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) :
    ∃ p' ∈ pathPareto1 G W φ a b, pathLe1 W φ p' p := by
  have : Finite (Walk G a b) := Walk.finite_of_acyclic hacyc a b
  obtain ⟨q, hqp, hmin⟩ := exists_minimal_in_finite_preorder (pathLe1 W φ)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun h1 h2 ↦ ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩) p
  exact ⟨q, hmin, hqp⟩

/-- In a finite acyclic digraph, every walk `p : Walk G a b` is dominated under `≼^2` by some
walk in `pathPareto2 G W φ a b`. -/
theorem exists_mem_pathPareto2_le_of_acyclic [Finite V] (hacyc : Relation.Acyclic G.Adj)
    (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) :
    ∃ p' ∈ pathPareto2 G W φ a b, pathLe2 W φ p' p := by
  have : Finite (Walk G a b) := Walk.finite_of_acyclic hacyc a b
  obtain ⟨q, hqp, hmin⟩ := exists_minimal_in_finite_preorder (pathLe2 W φ)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun h1 h2 ↦ ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩) p
  exact ⟨q, hmin, hqp⟩

/-- **Optimality of `𝒫_1*` under `Condition2Edge` for all `k ≥ 1` (`main.tex:629-632`)**:
restricting prefixes to `pathPareto1 G (invPowWeight k) φ a b` preserves the minimum extended
distance `⨅ P, d_k(P ⊔ R)`. -/
theorem iInf_append_eq_iInf_pathPareto1_of_condition2Edge [Finite V]
    (hacyc : Relation.Acyclic G.Adj) {φ : V → V → ℝ≥0} {k : ℝ} (hk : 1 ≤ k)
    (hcond : Condition2Edge G φ) {a b c : V} (r : Walk G b c) :
    (⨅ p : Walk G a b, ((p.append r).totalDist (invPowWeight k) φ : ℝ≥0∞)) =
      ⨅ p ∈ pathPareto1 G (invPowWeight k) φ a b,
        ((p.append r).totalDist (invPowWeight k) φ : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf fun p ↦ le_iInf fun _ ↦ iInf_le _ p
  · refine le_iInf fun p ↦ ?_
    obtain ⟨q, hqmem, hqp⟩ := exists_mem_pathPareto1_le_of_acyclic hacyc (invPowWeight k) φ p
    calc
      (⨅ u ∈ pathPareto1 G (invPowWeight k) φ a b,
          ((u.append r).totalDist (invPowWeight k) φ : ℝ≥0∞))
        ≤ ((q.append r).totalDist (invPowWeight k) φ : ℝ≥0∞) :=
          biInf_le (fun u : Walk G a b ↦ ((u.append r).totalDist (invPowWeight k) φ : ℝ≥0∞)) hqmem
      _ ≤ ((p.append r).totalDist (invPowWeight k) φ : ℝ≥0∞) := by
        exact_mod_cast pareto1_append_mono_of_condition2Edge hk hcond hqp r

/-- **Optimality of `𝒫_1*` under `Condition2` at `k = 1` (`main.tex:629-632`)**. -/
theorem iInf_append_eq_iInf_pathPareto1_of_condition2_k_eq_one [Finite V]
    (hacyc : Relation.Acyclic G.Adj) {φ : V → V → ℝ≥0}
    (hcond : Condition2 G invLengthWeight φ) {a b c : V} (r : Walk G b c) :
    (⨅ p : Walk G a b, ((p.append r).totalDist invLengthWeight φ : ℝ≥0∞)) =
      ⨅ p ∈ pathPareto1 G invLengthWeight φ a b,
        ((p.append r).totalDist invLengthWeight φ : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf fun p ↦ le_iInf fun _ ↦ iInf_le _ p
  · refine le_iInf fun p ↦ ?_
    obtain ⟨q, hqmem, hqp⟩ := exists_mem_pathPareto1_le_of_acyclic hacyc invLengthWeight φ p
    calc
      (⨅ u ∈ pathPareto1 G invLengthWeight φ a b,
          ((u.append r).totalDist invLengthWeight φ : ℝ≥0∞))
        ≤ ((q.append r).totalDist invLengthWeight φ : ℝ≥0∞) :=
          biInf_le (fun u : Walk G a b ↦ ((u.append r).totalDist invLengthWeight φ : ℝ≥0∞)) hqmem
      _ ≤ ((p.append r).totalDist invLengthWeight φ : ℝ≥0∞) := by
        exact_mod_cast pareto1_append_mono_of_condition2_k_eq_one hcond hqp r

/-- **Optimality of `𝒫_2*` under `Condition3` for all `k ≥ 1` (`main.tex:641-644`)**:
restricting prefixes to `pathPareto2 G (invPowWeight k) φ a b` preserves `⨅ P, d_k(P ⊔ R)`. -/
theorem iInf_append_eq_iInf_pathPareto2_of_condition3 [Finite V]
    (hacyc : Relation.Acyclic G.Adj) {φ : V → V → ℝ≥0} {k : ℝ} (hk : 1 ≤ k)
    (hcond : Condition3 G (invPowWeight k) φ) {a b c : V} (r : Walk G b c) :
    (⨅ p : Walk G a b, ((p.append r).totalDist (invPowWeight k) φ : ℝ≥0∞)) =
      ⨅ p ∈ pathPareto2 G (invPowWeight k) φ a b,
        ((p.append r).totalDist (invPowWeight k) φ : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf fun p ↦ le_iInf fun _ ↦ iInf_le _ p
  · refine le_iInf fun p ↦ ?_
    obtain ⟨q, hqmem, hqp⟩ := exists_mem_pathPareto2_le_of_acyclic hacyc (invPowWeight k) φ p
    calc
      (⨅ u ∈ pathPareto2 G (invPowWeight k) φ a b,
          ((u.append r).totalDist (invPowWeight k) φ : ℝ≥0∞))
        ≤ ((q.append r).totalDist (invPowWeight k) φ : ℝ≥0∞) :=
          biInf_le (fun u : Walk G a b ↦ ((u.append r).totalDist (invPowWeight k) φ : ℝ≥0∞)) hqmem
      _ ≤ ((p.append r).totalDist (invPowWeight k) φ : ℝ≥0∞) := by
        by_cases hab : a = b
        · subst hab
          rw [Walk.eq_nil_of_acyclic hacyc q, Walk.eq_nil_of_acyclic hacyc p]
        · have hqpos : 1 ≤ q.length := by
            cases q with
            | nil => exact absurd rfl hab
            | cons _ _ => simp
          exact_mod_cast pareto2_append_mono_of_condition3 hk hcond hqpos hqp r

end MonotoneConditionsAndParetoFilters

end Papers.arxiv_2411_00819
