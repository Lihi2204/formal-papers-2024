module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Section 4 (Base): Circular Arc Parameters, Smooth Bridges, and Upper Graph

Graph and bounded-variation foundations for Section 4 (`Example 19`, `arXiv:2403.14529v1`,
`main.tex:603–682`): explicit radii $r_n = \frac{1}{2n^2}$, gap angles $\alpha_n =
\frac{\pi}{2(n+1)}$, horizontal projections $l_n, r_n^+$, smooth bridging arcs $\gamma_n^+$ via
`Real.smoothTransition`, the global upper graph `upperGraph` on $[0, r_1^+]$, its continuity,
endpoint and interior $C^\infty$ smoothness, and bounded variation.

## Main declarations

* `Papers.arxiv_2403_14529.arcRadius`, `Papers.arxiv_2403_14529.arcGapAngle`,
  `Papers.arxiv_2403_14529.arcLeftX`, `Papers.arxiv_2403_14529.arcRightX`: circle radii
  $r_n = \frac{1}{2n^2}$, half-gap angles $\alpha_n = \frac{\pi}{2(n+1)}$, and horizontal
  endpoints $l_n, r_n^+$ of the $n$-th circular arc $K_n$.
* `Papers.arxiv_2403_14529.arcRightX_succ_lt_arcLeftX`: uniform separation $r_{n+1}^+ < l_n$
  for all $n \ge 1$.
* `Papers.arxiv_2403_14529.upperCircle`, `Papers.arxiv_2403_14529.bridgeMargin`,
  `Papers.arxiv_2403_14529.upperBridge`, `Papers.arxiv_2403_14529.upperGraph`: upper
  semicircular graphs, smooth collar transitions, and global upper graph on $[0, r_1^+]$.
* `Papers.arxiv_2403_14529.continuousOn_upperGraph`,
  `Papers.arxiv_2403_14529.contDiffWithinAt_upperGraph`,
  `Papers.arxiv_2403_14529.eVariationOn_upperGraph_le`: continuity, $C^\infty$ regularity away
  from $0$ (up to and including $r_1^+$), and finite variation on $[0, r_1^+]$.
-/

public section

namespace Papers.arxiv_2403_14529

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Real

/-! ### Section 4.1: Circle Arc Parameters and Uniform Separation -/

/-- Radius $r_n = \frac{1}{2n^2}$ of the $n$-th circular arc pair $K_n$ (`main.tex:603`). -/
@[expose] noncomputable def arcRadius (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ) ^ 2)

theorem arcRadius_def (n : ℕ) : arcRadius n = 1 / (2 * (n : ℝ) ^ 2) := rfl

/-- Half-gap angle $\alpha_n = \frac{\pi}{2(n+1)}$ removed on each side of $K_n$
(`main.tex:603`). -/
@[expose] noncomputable def arcGapAngle (n : ℕ) : ℝ :=
  π / (2 * ((n : ℝ) + 1))

theorem arcGapAngle_def (n : ℕ) : arcGapAngle n = π / (2 * ((n : ℝ) + 1)) := rfl

/-- Left horizontal projection $l_n = \frac{1}{n} - r_n \cos \alpha_n$ of $K_n$. -/
@[expose] noncomputable def arcLeftX (n : ℕ) : ℝ :=
  1 / (n : ℝ) - arcRadius n * Real.cos (arcGapAngle n)

theorem arcLeftX_def (n : ℕ) :
    arcLeftX n = 1 / (n : ℝ) - arcRadius n * Real.cos (arcGapAngle n) := rfl

/-- Right horizontal projection $r_n^+ = \frac{1}{n} + r_n \cos \alpha_n$ of $K_n$. -/
@[expose] noncomputable def arcRightX (n : ℕ) : ℝ :=
  1 / (n : ℝ) + arcRadius n * Real.cos (arcGapAngle n)

theorem arcRightX_def (n : ℕ) :
    arcRightX n = 1 / (n : ℝ) + arcRadius n * Real.cos (arcGapAngle n) := rfl

theorem arcRadius_pos {n : ℕ} (hn : 1 ≤ n) : 0 < arcRadius n := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; rw [arcRadius_def]; positivity

private lemma arcRadius_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    arcRadius n ≤ arcRadius m := by
  have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  rw [arcRadius_def, arcRadius_def]; gcongr

theorem arcGapAngle_pos (n : ℕ) : 0 < arcGapAngle n := by
  rw [arcGapAngle_def]; positivity

theorem arcGapAngle_le_pi_div_four {n : ℕ} (hn : 1 ≤ n) : arcGapAngle n ≤ π / 4 := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; rw [arcGapAngle_def]; gcongr; linarith

private lemma arcGapAngle_lt_one {n : ℕ} (hn : 1 ≤ n) : arcGapAngle n < 1 :=
  (arcGapAngle_le_pi_div_four hn).trans_lt (by linarith [Real.pi_lt_four])

private lemma cos_arcGapAngle_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.cos (arcGapAngle n) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [arcGapAngle_pos n, Real.pi_pos],
    by linarith [arcGapAngle_le_pi_div_four hn, Real.pi_pos]⟩

private lemma cos_le_one_sub_nine_twentieths_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos x ≤ 1 - (9 / 20 : ℝ) * x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Real.sin t + t - t ^ 3 / 6) t := fun t ↦ by
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hp4 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (t ^ 3 / 6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
    convert (Real.hasDerivAt_cos t).sub (((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4) using 1
    ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]
    linarith [Real.sin_ge_sub_cube ht.le]
  have hfx := hanti (Set.mem_Ici.mpr le_rfl) hx0 hx0
  simp only [f, Real.cos_zero] at hfx; norm_num at hfx
  have hxsq : x ^ 2 ≤ 1 := by nlinarith
  have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  linarith [sq_nonneg x]

private lemma cos_arcGapAngle_lt_one {n : ℕ} (hn : 1 ≤ n) : Real.cos (arcGapAngle n) < 1 := by
  have hbd := cos_le_one_sub_nine_twentieths_sq (arcGapAngle_pos n).le (arcGapAngle_lt_one hn).le
  linarith [mul_pos (by norm_num : (0 : ℝ) < 9 / 20) (sq_pos_of_pos (arcGapAngle_pos n))]

/-- Uniform separation between consecutive circular arcs: $r_{n+1}^+ < l_n$ for all $n \ge 1$. -/
theorem arcRightX_succ_lt_arcLeftX {n : ℕ} (hn : 1 ≤ n) :
    arcRightX (n + 1) < arcLeftX n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcos_n := cos_le_one_sub_nine_twentieths_sq (arcGapAngle_pos n).le
    (arcGapAngle_lt_one hn).le
  have hgap_lb : (3 : ℝ) / (2 * ((n : ℝ) + 1)) < arcGapAngle n := by
    rw [arcGapAngle_def]; gcongr; exact Real.pi_gt_three
  have hsq : (9 / 4 : ℝ) / ((n : ℝ) + 1) ^ 2 < arcGapAngle n ^ 2 := by
    rw [show (9 / 4 : ℝ) / ((n : ℝ) + 1) ^ 2 = ((3 : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 by
      field_simp; ring]
    exact pow_lt_pow_left₀ hgap_lb (by positivity) (by norm_num)
  have hone_sub : (81 / 80 : ℝ) / ((n : ℝ) + 1) ^ 2 < 1 - Real.cos (arcGapAngle n) := by
    have : (81 / 80 : ℝ) / ((n : ℝ) + 1) ^ 2 =
        (9 / 20 : ℝ) * ((9 / 4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
    nlinarith
  have hterm1 : (81 / 160 : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) <
      arcRadius n * (1 - Real.cos (arcGapAngle n)) := by
    rw [show (81 / 160 : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) =
        arcRadius n * ((81 / 80 : ℝ) / ((n : ℝ) + 1) ^ 2) by
      rw [arcRadius_def]; field_simp; ring]
    exact mul_lt_mul_of_pos_left hone_sub (arcRadius_pos hn)
  have hterm2 : 0 ≤ arcRadius (n + 1) * (1 - Real.cos (arcGapAngle (n + 1))) :=
    mul_nonneg (arcRadius_pos (by omega)).le (sub_nonneg.mpr (Real.cos_le_one _))
  have halg : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) - arcRadius n - arcRadius (n + 1) =
      -(1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) := by
    rw [arcRadius_def, arcRadius_def]; push_cast; field_simp; ring
  have hdiff : arcLeftX n - arcRightX (n + 1) =
      (1 / (n : ℝ) - 1 / ((n : ℝ) + 1) - arcRadius n - arcRadius (n + 1)) +
        arcRadius n * (1 - Real.cos (arcGapAngle n)) +
        arcRadius (n + 1) * (1 - Real.cos (arcGapAngle (n + 1))) := by
    rw [arcLeftX_def, arcRightX_def]; push_cast; ring
  have hpos : (1 / 160 : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) =
      -(1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) +
        (81 / 160 : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
  linarith [show (0 : ℝ) < (1 / 160 : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) by positivity]

private lemma arcLeftX_lt_one_div {n : ℕ} (hn : 1 ≤ n) : arcLeftX n < 1 / (n : ℝ) := by
  rw [arcLeftX_def]; linarith [mul_pos (arcRadius_pos hn) (cos_arcGapAngle_pos hn)]

private lemma one_div_lt_arcRightX {n : ℕ} (hn : 1 ≤ n) : 1 / (n : ℝ) < arcRightX n := by
  rw [arcRightX_def]; linarith [mul_pos (arcRadius_pos hn) (cos_arcGapAngle_pos hn)]

theorem arcLeftX_lt_arcRightX {n : ℕ} (hn : 1 ≤ n) : arcLeftX n < arcRightX n :=
  (arcLeftX_lt_one_div hn).trans (one_div_lt_arcRightX hn)

theorem arcRightX_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    arcRightX n ≤ arcRightX m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ m + k := by omega
    exact ((arcRightX_succ_lt_arcLeftX h1).trans (arcLeftX_lt_arcRightX h1)).le.trans ih

private lemma arcRadius_le_one_div_two_mul {n : ℕ} (hn : 1 ≤ n) :
    arcRadius n ≤ 1 / (2 * (n : ℝ)) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [arcRadius_def]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem arcLeftX_pos {n : ℕ} (hn : 1 ≤ n) : 0 < arcLeftX n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := mul_lt_of_lt_one_right (arcRadius_pos hn) (cos_arcGapAngle_lt_one hn)
  have h2 := arcRadius_le_one_div_two_mul hn
  have h3 : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) :=
    (div_lt_div_iff₀ (by positivity) hn').mpr (by linarith)
  rw [arcLeftX_def]; linarith

theorem arcRightX_pos {n : ℕ} (hn : 1 ≤ n) : 0 < arcRightX n :=
  (arcLeftX_pos hn).trans (arcLeftX_lt_arcRightX hn)

private lemma arcRightX_le_three_div_two_mul {n : ℕ} (hn : 1 ≤ n) :
    arcRightX n ≤ 3 / (2 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := mul_le_of_le_one_right (arcRadius_pos hn).le (Real.cos_le_one (arcGapAngle n))
  have h2 := arcRadius_le_one_div_two_mul hn
  rw [arcRightX_def, show 3 / (2 * (n : ℝ)) = 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) by field_simp; ring]
  linarith

/-! ### Section 4.2: Circular Upper Graphs and Smooth Bridging Arcs -/

/-- Upper semicircular graph function $u_n(x) = \sqrt{r_n^2 - (x - 1/n)^2}$ for $K_n^+$. -/
@[expose] noncomputable def upperCircle (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (arcRadius n ^ 2 - (x - 1 / (n : ℝ)) ^ 2)

theorem upperCircle_def (n : ℕ) (x : ℝ) :
    upperCircle n x = Real.sqrt (arcRadius n ^ 2 - (x - 1 / (n : ℝ)) ^ 2) := rfl

theorem arcLeftX_gt_sub_radius {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) - arcRadius n < arcLeftX n := by
  rw [arcLeftX_def]
  linarith [mul_lt_of_lt_one_right (arcRadius_pos hn) (cos_arcGapAngle_lt_one hn)]

theorem arcRightX_lt_add_radius {n : ℕ} (hn : 1 ≤ n) :
    arcRightX n < 1 / (n : ℝ) + arcRadius n := by
  rw [arcRightX_def]
  linarith [mul_lt_of_lt_one_right (arcRadius_pos hn) (cos_arcGapAngle_lt_one hn)]

private lemma sq_sub_lt_arcRadius_sq {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (n : ℝ) - arcRadius n) (1 / (n : ℝ) + arcRadius n)) :
    (x - 1 / (n : ℝ)) ^ 2 < arcRadius n ^ 2 := by
  have habs : |x - 1 / (n : ℝ)| < arcRadius n :=
    abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (x - 1 / (n : ℝ))]) habs

private lemma upperCircle_pos_on {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (n : ℝ) - arcRadius n) (1 / (n : ℝ) + arcRadius n)) :
    0 < upperCircle n x := by
  rw [upperCircle_def, Real.sqrt_pos]; linarith [sq_sub_lt_arcRadius_sq hx]

theorem contDiffOn_upperCircle_omega (n : ℕ) :
    ContDiffOn ℝ ⊤ (upperCircle n)
      (Set.Ioo (1 / (n : ℝ) - arcRadius n) (1 / (n : ℝ) + arcRadius n)) := by
  refine (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).contDiffOn.sqrt ?_
  intro x hx; dsimp; linarith [sq_sub_lt_arcRadius_sq hx]

theorem contDiffOn_upperCircle (n : ℕ) :
    ContDiffOn ℝ ∞ (upperCircle n)
      (Set.Ioo (1 / (n : ℝ) - arcRadius n) (1 / (n : ℝ) + arcRadius n)) :=
  (contDiffOn_upperCircle_omega n).of_le le_top

private lemma upperCircle_le_arcRadius {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    upperCircle n x ≤ arcRadius n := by
  rw [upperCircle_def]
  exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - 1 / (n : ℝ))])).trans_eq
    (Real.sqrt_sq (arcRadius_pos hn).le)

theorem upperCircle_eq_sin {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    upperCircle n (1 / (n : ℝ) + arcRadius n * Real.cos θ) = arcRadius n * Real.sin θ := by
  rw [upperCircle_def, add_sub_cancel_left]
  have hsq : arcRadius n ^ 2 - (arcRadius n * Real.cos θ) ^ 2 =
      (arcRadius n * Real.sin θ) ^ 2 := by have := Real.sin_sq_add_cos_sq θ; nlinarith
  rw [hsq, Real.sqrt_sq (mul_nonneg (arcRadius_pos hn).le (Real.sin_nonneg_of_mem_Icc hθ))]

private lemma monotoneOn_upperCircle_left (n : ℕ) :
    MonotoneOn (upperCircle n) (Set.Iic (1 / (n : ℝ))) := fun x hx y hy hxy ↦ by
  rw [upperCircle_def, upperCircle_def]
  exact Real.sqrt_le_sqrt (by nlinarith [Set.mem_Iic.mp hx, Set.mem_Iic.mp hy])

private lemma antitoneOn_upperCircle_right (n : ℕ) :
    AntitoneOn (upperCircle n) (Set.Ici (1 / (n : ℝ))) := fun x hx y hy hxy ↦ by
  rw [upperCircle_def, upperCircle_def]
  exact Real.sqrt_le_sqrt (by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy])

private lemma eVariationOn_monotone_unit_le {f : ℝ → ℝ} {a b C : ℝ}
    (hf : MonotoneOn f (Set.Icc a b)) (hbnd : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ f x ≤ C) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal C := by
  rcases le_or_gt a b with hab | hab
  · have heq := hf.eVariationOn_eq (a := a) (b := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at heq; rw [heq]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [(hbnd b ⟨hab, le_rfl⟩).2, (hbnd a ⟨le_rfl, hab⟩).1])
  · rw [Set.Icc_eq_empty_of_lt hab, eVariationOn.subsingleton _ Set.subsingleton_empty]
    exact bot_le

private lemma eVariationOn_antitone_unit_le {f : ℝ → ℝ} {a b C : ℝ}
    (hf : AntitoneOn f (Set.Icc a b)) (hbnd : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ f x ≤ C) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal C := by
  have hed :
      eVariationOn ((fun y : ℝ ↦ C - y) ∘ f) (Set.Icc a b) = eVariationOn f (Set.Icc a b) :=
    eVariationOn.comp_eq_of_edist_eq fun x _ y _ ↦ by
      simp only [edist_dist, Real.dist_eq]
      rw [show C - f x - (C - f y) = -(f x - f y) by ring, abs_neg]
  rw [← hed]
  exact eVariationOn_monotone_unit_le (fun x hx y hy hxy ↦ sub_le_sub_left (hf hx hy hxy) C)
    fun x hx ↦ ⟨sub_nonneg.mpr (hbnd x hx).2, sub_le_self _ (hbnd x hx).1⟩

private lemma eVariationOn_upperCircle_le {n : ℕ} (hn : 1 ≤ n) :
    eVariationOn (upperCircle n) (Set.Icc (arcLeftX n) (arcRightX n)) ≤
      ENNReal.ofReal (2 * arcRadius n) := by
  rw [← Set.univ_inter (Set.Icc (arcLeftX n) (arcRightX n)),
    ← eVariationOn.Icc_add_Icc (upperCircle n) (s := Set.univ)
      (arcLeftX_lt_one_div hn).le (one_div_lt_arcRightX hn).le (Set.mem_univ _)]
  simp only [Set.univ_inter]
  have hleft : eVariationOn (upperCircle n) (Set.Icc (arcLeftX n) (1 / (n : ℝ))) ≤
      ENNReal.ofReal (arcRadius n) :=
    eVariationOn_monotone_unit_le ((monotoneOn_upperCircle_left n).mono Set.Icc_subset_Iic_self)
      fun x _ ↦ ⟨Real.sqrt_nonneg _, upperCircle_le_arcRadius hn x⟩
  have hright : eVariationOn (upperCircle n) (Set.Icc (1 / (n : ℝ)) (arcRightX n)) ≤
      ENNReal.ofReal (arcRadius n) :=
    eVariationOn_antitone_unit_le ((antitoneOn_upperCircle_right n).mono Set.Icc_subset_Ici_self)
      fun x _ ↦ ⟨Real.sqrt_nonneg _, upperCircle_le_arcRadius hn x⟩
  exact (add_le_add hleft hright).trans_eq
    (by rw [← ENNReal.ofReal_add (arcRadius_pos hn).le (arcRadius_pos hn).le, two_mul])

/-- Collar half-width $\delta_n > 0$ used to glue $K_{n+1}^+$ and $K_n^+$ cleanly via
`Real.smoothTransition`. -/
@[expose] noncomputable def bridgeMargin (n : ℕ) : ℝ :=
  min ((arcLeftX n - arcRightX (n + 1)) / 4)
    (min (min (arcRadius (n + 1) * (1 - Real.cos (arcGapAngle (n + 1))) / 4)
              (arcRadius n * (1 - Real.cos (arcGapAngle n)) / 4))
         (min (arcRadius (n + 1) * Real.cos (arcGapAngle (n + 1)) / 2)
              (arcRadius n * Real.cos (arcGapAngle n) / 2)))

theorem bridgeMargin_def (n : ℕ) :
    bridgeMargin n =
      min ((arcLeftX n - arcRightX (n + 1)) / 4)
        (min (min (arcRadius (n + 1) * (1 - Real.cos (arcGapAngle (n + 1))) / 4)
                  (arcRadius n * (1 - Real.cos (arcGapAngle n)) / 4))
             (min (arcRadius (n + 1) * Real.cos (arcGapAngle (n + 1)) / 2)
                  (arcRadius n * Real.cos (arcGapAngle n) / 2))) := rfl

theorem bridgeMargin_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bridgeMargin n := by
  have hn1 : 1 ≤ n + 1 := by omega
  rw [bridgeMargin_def]
  refine lt_min (div_pos (sub_pos.mpr (arcRightX_succ_lt_arcLeftX hn)) (by norm_num))
    (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
  · exact div_pos (mul_pos (arcRadius_pos hn1) (sub_pos.mpr (cos_arcGapAngle_lt_one hn1)))
      (by norm_num)
  · exact div_pos (mul_pos (arcRadius_pos hn) (sub_pos.mpr (cos_arcGapAngle_lt_one hn)))
      (by norm_num)
  · exact div_pos (mul_pos (arcRadius_pos hn1) (cos_arcGapAngle_pos hn1)) (by norm_num)
  · exact div_pos (mul_pos (arcRadius_pos hn) (cos_arcGapAngle_pos hn)) (by norm_num)

private lemma four_mul_bridgeMargin_le_gap (n : ℕ) :
    4 * bridgeMargin n ≤ arcLeftX n - arcRightX (n + 1) := by
  rw [bridgeMargin_def]; linarith [min_le_left ((arcLeftX n - arcRightX (n + 1)) / 4)
    (min (min (arcRadius (n + 1) * (1 - Real.cos (arcGapAngle (n + 1))) / 4)
              (arcRadius n * (1 - Real.cos (arcGapAngle n)) / 4))
         (min (arcRadius (n + 1) * Real.cos (arcGapAngle (n + 1)) / 2)
              (arcRadius n * Real.cos (arcGapAngle n) / 2)))]

private lemma bridgeMargin_bounds {n : ℕ} (hn : 1 ≤ n) :
    arcRightX (n + 1) + 2 * bridgeMargin n < 1 / ((n + 1 : ℕ) : ℝ) + arcRadius (n + 1) ∧
    1 / (n : ℝ) - arcRadius n < arcLeftX n - 2 * bridgeMargin n ∧
    1 / ((n + 1 : ℕ) : ℝ) < arcRightX (n + 1) - bridgeMargin n ∧
    arcLeftX n + bridgeMargin n < 1 / (n : ℝ) := by
  have hδ := bridgeMargin_pos hn
  have hbm := le_of_eq (bridgeMargin_def n)
  have hsr : bridgeMargin n ≤ arcRadius (n + 1) * (1 - Real.cos (arcGapAngle (n + 1))) / 4 :=
    hbm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hsl : bridgeMargin n ≤ arcRadius n * (1 - Real.cos (arcGapAngle n)) / 4 :=
    hbm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hcr : bridgeMargin n ≤ arcRadius (n + 1) * Real.cos (arcGapAngle (n + 1)) / 2 :=
    hbm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcl : bridgeMargin n ≤ arcRadius n * Real.cos (arcGapAngle n) / 2 :=
    hbm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [arcRightX_def, arcLeftX_def]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem zero_lt_arcLeftX_sub_bridgeMargin {n : ℕ} (hn : 1 ≤ n) :
    0 < arcLeftX n - bridgeMargin n := by
  have := four_mul_bridgeMargin_le_gap n
  have := bridgeMargin_pos hn
  linarith [arcRightX_pos (by omega : 1 ≤ n + 1)]

theorem sub_arcRadius_lt_arcLeftX_sub_bridgeMargin {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) - arcRadius n < arcLeftX n - bridgeMargin n := by
  linarith [(bridgeMargin_bounds hn).2.1, bridgeMargin_pos hn]

private noncomputable def bridgeChiL (n : ℕ) (x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x - (arcRightX (n + 1) + bridgeMargin n)) / bridgeMargin n)

private noncomputable def bridgeChiR (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (arcLeftX n - 2 * bridgeMargin n)) / bridgeMargin n)

private noncomputable def bridgeMid (n : ℕ) : ℝ :=
  arcRadius (n + 1) * Real.sin (arcGapAngle (n + 1))

/-- Smooth connecting graph function for $\gamma_n^+$ on $[r_{n+1}^+, l_n]$, agreeing with
$u_{n+1}$ near $r_{n+1}^+$ and with $u_n$ near $l_n$. -/
noncomputable def upperBridge (n : ℕ) (x : ℝ) : ℝ :=
  bridgeChiL n x * upperCircle (n + 1) x +
    bridgeChiR n x * upperCircle n x +
    (1 - bridgeChiL n x - bridgeChiR n x) * bridgeMid n

private lemma bridgeMid_pos (n : ℕ) : 0 < bridgeMid n :=
  mul_pos (arcRadius_pos (by omega)) (Real.sin_pos_of_pos_of_lt_pi (arcGapAngle_pos (n + 1))
    ((arcGapAngle_le_pi_div_four (by omega)).trans_lt (by linarith [Real.pi_pos])))

private lemma bridgeMid_le_arcRadius (n : ℕ) : bridgeMid n ≤ arcRadius (n + 1) :=
  mul_le_of_le_one_right (arcRadius_pos (by omega)).le (Real.sin_le_one _)

private lemma bridgeChiL_bd (n : ℕ) (x : ℝ) : 0 ≤ bridgeChiL n x ∧ bridgeChiL n x ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private lemma bridgeChiR_bd (n : ℕ) (x : ℝ) : 0 ≤ bridgeChiR n x ∧ bridgeChiR n x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma bridgeChiL_eq_one_of_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≤ arcRightX (n + 1) + bridgeMargin n) : bridgeChiL n x = 1 := by
  rw [bridgeChiL, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (bridgeMargin_pos hn).le), sub_zero]

private lemma bridgeChiL_eq_zero_of_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : arcRightX (n + 1) + 2 * bridgeMargin n ≤ x) : bridgeChiL n x = 0 := by
  rw [bridgeChiL, Real.smoothTransition.one_of_one_le
    ((one_le_div (bridgeMargin_pos hn)).mpr (by linarith)), sub_self]

private lemma bridgeChiR_eq_zero_of_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≤ arcLeftX n - 2 * bridgeMargin n) : bridgeChiR n x = 0 := by
  rw [bridgeChiR, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (bridgeMargin_pos hn).le)]

private lemma bridgeChiR_eq_one_of_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : arcLeftX n - bridgeMargin n ≤ x) : bridgeChiR n x = 1 := by
  rw [bridgeChiR, Real.smoothTransition.one_of_one_le
    ((one_le_div (bridgeMargin_pos hn)).mpr (by linarith))]

private lemma bridgeChi_sum_le_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bridgeChiL n x + bridgeChiR n x ≤ 1 := by
  have hgap := four_mul_bridgeMargin_le_gap n
  rcases le_total x (arcRightX (n + 1) + 2 * bridgeMargin n) with hx | hx
  · rw [bridgeChiR_eq_zero_of_le hn (by linarith), add_zero]; exact (bridgeChiL_bd n x).2
  · rw [bridgeChiL_eq_zero_of_le hn hx, zero_add]; exact (bridgeChiR_bd n x).2

private lemma upperBridge_eq_left {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≤ arcRightX (n + 1) + bridgeMargin n) :
    upperBridge n x = upperCircle (n + 1) x := by
  have hgap := four_mul_bridgeMargin_le_gap n; have hδ := bridgeMargin_pos hn
  have hl1 := bridgeChiL_eq_one_of_le hn hx
  have hr0 := bridgeChiR_eq_zero_of_le hn (x := x) (by linarith)
  simp [upperBridge, hl1, hr0]

private lemma upperBridge_eq_right {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : arcLeftX n - bridgeMargin n ≤ x) :
    upperBridge n x = upperCircle n x := by
  have hgap := four_mul_bridgeMargin_le_gap n; have hδ := bridgeMargin_pos hn
  have hl0 := bridgeChiL_eq_zero_of_le hn (x := x) (by linarith)
  have hr1 := bridgeChiR_eq_one_of_le hn hx
  simp [upperBridge, hl0, hr1]

private lemma upperBridge_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (arcRightX (n + 1) - bridgeMargin n) (arcLeftX n + bridgeMargin n)) :
    0 < upperBridge n x := by
  have hn1 : 1 ≤ n + 1 := by omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bridgeMargin_bounds hn
  have hL0 := (bridgeChiL_bd n x).1; have hR0 := (bridgeChiR_bd n x).1
  have hM0 : 0 ≤ 1 - bridgeChiL n x - bridgeChiR n x := by linarith [bridgeChi_sum_le_one hn x]
  have hMpos := bridgeMid_pos n; have hgap := four_mul_bridgeMargin_le_gap n
  have hcL : 0 ≤ bridgeChiL n x * upperCircle (n + 1) x := mul_nonneg hL0 (Real.sqrt_nonneg _)
  have hcR : 0 ≤ bridgeChiR n x * upperCircle n x := mul_nonneg hR0 (Real.sqrt_nonneg _)
  have hcM : 0 ≤ (1 - bridgeChiL n x - bridgeChiR n x) * bridgeMid n := mul_nonneg hM0 hMpos.le
  rw [upperBridge]
  rcases lt_or_ge x (arcRightX (n + 1) + 2 * bridgeMargin n) with h1 | h1
  · have huL := upperCircle_pos_on (n := n + 1)
      ⟨by linarith [hx.1, hb3, arcRadius_pos hn1], h1.trans hb1⟩
    rcases eq_or_lt_of_le hL0 with hL | hL
    · rw [← hL, bridgeChiR_eq_zero_of_le hn (by linarith)]; simpa using hMpos
    · linarith [mul_pos hL huL]
  · have hl0 := bridgeChiL_eq_zero_of_le hn h1
    rcases lt_or_ge (arcLeftX n - 2 * bridgeMargin n) x with h2 | h2
    · have huR := upperCircle_pos_on (n := n)
        ⟨hb2.trans h2, by linarith [hx.2, hb4, arcRadius_pos hn]⟩
      rcases eq_or_lt_of_le hR0 with hR | hR
      · rw [hl0, ← hR]; simpa using hMpos
      · linarith [mul_pos hR huR]
    · rw [hl0, bridgeChiR_eq_zero_of_le hn h2]; simpa using hMpos

private lemma upperBridge_le_arcRadius {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    upperBridge n x ≤ arcRadius n := by
  have hL0 := (bridgeChiL_bd n x).1; have hR0 := (bridgeChiR_bd n x).1
  have hM0 : 0 ≤ 1 - bridgeChiL n x - bridgeChiR n x := by linarith [bridgeChi_sum_le_one hn x]
  have h1 := (upperCircle_le_arcRadius (n := n + 1) (by omega) x).trans
    (arcRadius_anti hn (by omega))
  have h2 := upperCircle_le_arcRadius hn x
  have h3 := (bridgeMid_le_arcRadius n).trans (arcRadius_anti hn (by omega))
  rw [upperBridge]; nlinarith

private lemma contDiffOn_upperBridge {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ∞ (upperBridge n)
      (Set.Ioo (arcRightX (n + 1) - bridgeMargin n) (arcLeftX n + bridgeMargin n)) := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bridgeMargin_bounds hn
  have hcdL : ContDiff ℝ ∞ (bridgeChiL n) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hcdR : ContDiff ℝ ∞ (bridgeChiR n) := Real.smoothTransition.contDiff.comp (by fun_prop)
  intro x hx; refine ContDiffAt.contDiffWithinAt ?_
  have hL : ContDiffAt ℝ ∞ (fun y ↦ bridgeChiL n y * upperCircle (n + 1) y) x := by
    rcases lt_or_ge x (1 / ((n + 1 : ℕ) : ℝ) + arcRadius (n + 1)) with hlt | hle
    · exact hcdL.contDiffAt.mul ((contDiffOn_upperCircle (n + 1)).contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by linarith [hx.1, hb3, arcRadius_pos (by omega : 1 ≤ n + 1)], hlt⟩))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (hb1.trans_le hle)] with y hy
      simp [bridgeChiL_eq_zero_of_le hn (le_of_lt hy)]
  have hR : ContDiffAt ℝ ∞ (fun y ↦ bridgeChiR n y * upperCircle n y) x := by
    rcases lt_or_ge (1 / (n : ℝ) - arcRadius n) x with hgt | hle
    · exact hcdR.contDiffAt.mul ((contDiffOn_upperCircle n).contDiffAt
        (isOpen_Ioo.mem_nhds ⟨hgt, by linarith [hx.2, hb4, arcRadius_pos hn]⟩))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (hle.trans_lt hb2)] with y hy
      simp [bridgeChiR_eq_zero_of_le hn (le_of_lt hy)]
  exact (hL.add hR).add ((((contDiff_const.sub hcdL).sub hcdR).mul contDiff_const).contDiffAt)

private lemma eVariationOn_unit_mul_le {χ u : ℝ → ℝ} {s : Set ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hχ_bd : ∀ x ∈ s, 0 ≤ χ x ∧ χ x ≤ 1) (hχ_var : eVariationOn χ s ≤ ENNReal.ofReal 1)
    (hu_bd : ∀ x ∈ s, 0 ≤ u x ∧ u x ≤ r) (hu_var : eVariationOn u s ≤ ENNReal.ofReal r) :
    eVariationOn (fun x ↦ χ x * u x) s ≤ ENNReal.ofReal (2 * r) := by
  have hmul := eVariation_mul_le (s := s) (f := χ) (g := u) (C := ENNReal.ofReal 1)
    (D := ENNReal.ofReal r)
    (fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hχ_bd x hx).1]
      exact ENNReal.ofReal_le_ofReal (hχ_bd x hx).2)
    (fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_bd x hx).1]
      exact ENNReal.ofReal_le_ofReal (hu_bd x hx).2)
  calc eVariationOn (fun x ↦ χ x * u x) s
      ≤ ENNReal.ofReal 1 * eVariationOn u s + ENNReal.ofReal r * eVariationOn χ s := hmul
    _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal r + ENNReal.ofReal r * ENNReal.ofReal 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu_var (by positivity))
          (mul_le_mul_of_nonneg_left hχ_var (by positivity))
    _ = ENNReal.ofReal (2 * r) := by
        rw [ENNReal.ofReal_one, one_mul, mul_one, ← ENNReal.ofReal_add hr hr, two_mul]

private lemma eVariationOn_upperBridge_le {n : ℕ} (hn : 1 ≤ n) :
    eVariationOn (upperBridge n) (Set.Icc (arcRightX (n + 1)) (arcLeftX n)) ≤
      ENNReal.ofReal (6 * arcRadius n) := by
  have hn1 : 1 ≤ n + 1 := by omega
  let a := arcRightX (n + 1); let b := arcLeftX n; let δ := bridgeMargin n
  have hδ : 0 < δ := bridgeMargin_pos hn; have h4δ := four_mul_bridgeMargin_le_gap n
  have hantiL : Antitone (bridgeChiL n) := fun x y hxy ↦ by
    dsimp [bridgeChiL]; gcongr
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hmonoR : Monotone (bridgeChiR n) := fun x y hxy ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h1 : eVariationOn (fun x ↦ bridgeChiL n x * upperCircle (n + 1) x) (Set.Icc a b) ≤
      ENNReal.ofReal (2 * arcRadius (n + 1)) := by
    rw [← Set.univ_inter (Set.Icc a b), ← eVariationOn.Icc_add_Icc
      (fun x ↦ bridgeChiL n x * upperCircle (n + 1) x) (s := Set.univ)
      (a := a) (b := a + 2 * δ) (c := b) (by linarith) (by linarith) (Set.mem_univ _)]
    simp only [Set.univ_inter]
    rw [show eVariationOn (fun x ↦ bridgeChiL n x * upperCircle (n + 1) x)
        (Set.Icc (a + 2 * δ) b) = 0 from eVariationOn.constant_on (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp [bridgeChiL_eq_zero_of_le hn hx.1, bridgeChiL_eq_zero_of_le hn hy.1]), add_zero]
    refine eVariationOn_unit_mul_le (arcRadius_pos hn1).le (fun x _ ↦ bridgeChiL_bd n x)
      (eVariationOn_antitone_unit_le (hantiL.antitoneOn _) fun x _ ↦ bridgeChiL_bd n x)
      (fun x _ ↦ ⟨Real.sqrt_nonneg _, upperCircle_le_arcRadius hn1 _⟩)
      (eVariationOn_antitone_unit_le ((antitoneOn_upperCircle_right (n + 1)).mono fun x hx ↦ by
        change 1 / ((n + 1 : ℕ) : ℝ) ≤ x; linarith [hx.1, one_div_lt_arcRightX hn1])
        fun x _ ↦ ⟨Real.sqrt_nonneg _, upperCircle_le_arcRadius hn1 _⟩)
  have h2 : eVariationOn (fun x ↦ bridgeChiR n x * upperCircle n x) (Set.Icc a b) ≤
      ENNReal.ofReal (2 * arcRadius n) := by
    rw [← Set.univ_inter (Set.Icc a b), ← eVariationOn.Icc_add_Icc
      (fun x ↦ bridgeChiR n x * upperCircle n x) (s := Set.univ)
      (a := a) (b := b - 2 * δ) (c := b) (by linarith) (by linarith) (Set.mem_univ _)]
    simp only [Set.univ_inter]
    rw [show eVariationOn (fun x ↦ bridgeChiR n x * upperCircle n x)
        (Set.Icc a (b - 2 * δ)) = 0 from eVariationOn.constant_on (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp [bridgeChiR_eq_zero_of_le hn hx.2, bridgeChiR_eq_zero_of_le hn hy.2]), zero_add]
    refine eVariationOn_unit_mul_le (arcRadius_pos hn).le (fun x _ ↦ bridgeChiR_bd n x)
      (eVariationOn_monotone_unit_le (hmonoR.monotoneOn _) fun x _ ↦ bridgeChiR_bd n x)
      (fun x _ ↦ ⟨Real.sqrt_nonneg _, upperCircle_le_arcRadius hn _⟩)
      (eVariationOn_monotone_unit_le ((monotoneOn_upperCircle_left n).mono fun x hx ↦ by
        change x ≤ 1 / (n : ℝ); linarith [hx.2, arcLeftX_lt_one_div hn])
        fun x _ ↦ ⟨Real.sqrt_nonneg _, upperCircle_le_arcRadius hn _⟩)
  have h3 : eVariationOn (fun x ↦ (1 - bridgeChiL n x - bridgeChiR n x) * bridgeMid n)
      (Set.Icc a b) ≤ ENNReal.ofReal (2 * arcRadius (n + 1)) := by
    let φ : ℝ → ℝ := fun x ↦ 1 - bridgeChiL n x
    have hφ : eVariationOn φ (Set.Icc a b) ≤ ENNReal.ofReal 1 :=
      eVariationOn_monotone_unit_le (fun x _ y _ hxy ↦ sub_le_sub_left (hantiL hxy) 1)
        fun x _ ↦ ⟨sub_nonneg.mpr (bridgeChiL_bd n x).2, sub_le_self _ (bridgeChiL_bd n x).1⟩
    have hR : eVariationOn (bridgeChiR n) (Set.Icc a b) ≤ ENNReal.ofReal 1 :=
      eVariationOn_monotone_unit_le (hmonoR.monotoneOn _) fun x _ ↦ bridgeChiR_bd n x
    have hsub : eVariationOn (fun x ↦ φ x - bridgeChiR n x) (Set.Icc a b) ≤ ENNReal.ofReal 2 :=
      eVariationOn.sub_le.trans ((add_le_add hφ hR).trans_eq
        (by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num))
    have hmul := eVariation_mul_le (s := Set.Icc a b) (f := fun x ↦ φ x - bridgeChiR n x)
      (g := fun _ ↦ bridgeMid n) (C := ENNReal.ofReal 1) (D := ENNReal.ofReal (bridgeMid n))
      (fun x _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (by dsimp [φ]; linarith [bridgeChi_sum_le_one hn x])]
        exact ENNReal.ofReal_le_ofReal
          (by dsimp [φ]; linarith [(bridgeChiL_bd n x).1, (bridgeChiR_bd n x).1]))
      (fun _ _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (bridgeMid_pos n).le])
    rw [show eVariationOn (fun _ : ℝ ↦ bridgeMid n) (Set.Icc a b) = 0 from
      eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl),
      mul_zero, zero_add] at hmul
    refine hmul.trans ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans ?_)
    rw [← ENNReal.ofReal_mul (bridgeMid_pos n).le, mul_comm]
    exact ENNReal.ofReal_le_ofReal (by linarith [bridgeMid_le_arcRadius n])
  have h2r1 : 0 ≤ 2 * arcRadius (n + 1) := (mul_pos (by norm_num) (arcRadius_pos hn1)).le
  have h2r : 0 ≤ 2 * arcRadius n := (mul_pos (by norm_num) (arcRadius_pos hn)).le
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (by linarith [arcRadius_anti hn (Nat.le_succ n)] :
      2 * arcRadius (n + 1) + 2 * arcRadius n + 2 * arcRadius (n + 1) ≤ 6 * arcRadius n))
  rw [show upperBridge n = (fun x ↦ bridgeChiL n x * upperCircle (n + 1) x) +
      (fun x ↦ bridgeChiR n x * upperCircle n x) +
      (fun x ↦ (1 - bridgeChiL n x - bridgeChiR n x) * bridgeMid n) from rfl,
    ENNReal.ofReal_add (add_nonneg h2r1 h2r) h2r1, ENNReal.ofReal_add h2r1 h2r]
  exact (eVariationOn.add_le.trans (add_le_add eVariationOn.add_le le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)

/-! ### Section 4.3: Global Graph, Continuity, Smoothness, and Bounded Variation -/

private lemma exists_upperSlot {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, 1 ≤ n ∧ arcRightX (n + 1) < x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * x))
  refine ⟨max N 1, le_max_right _ _, (arcRightX_le_three_div_two_mul (by omega)).trans_lt ?_⟩
  have h2 : 3 / (2 * x) < ((max N 1 + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ (max N 1 : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
    push_cast at this ⊢; linarith
  rw [div_lt_iff₀ (by positivity)] at h2 ⊢; linarith

private noncomputable def upperSlot (x : ℝ) (hx : 0 < x) : ℕ := Nat.find (exists_upperSlot hx)

private lemma upperSlot_spec {x : ℝ} (hx : 0 < x) :
    1 ≤ upperSlot x hx ∧ arcRightX (upperSlot x hx + 1) < x := Nat.find_spec (exists_upperSlot hx)

private lemma le_arcRightX_upperSlot {x : ℝ} (hx : 0 < x) (hx1 : x ≤ arcRightX 1) :
    x ≤ arcRightX (upperSlot x hx) := by
  rcases eq_or_lt_of_le (upperSlot_spec hx).1 with h1 | hgt
  · rwa [← h1]
  · by_contra! hlt
    exact Nat.find_min (exists_upperSlot hx) (by omega : upperSlot x hx - 1 < upperSlot x hx)
      ⟨by omega, by rwa [show upperSlot x hx - 1 + 1 = upperSlot x hx by omega]⟩

private lemma upperSlot_eq_of_mem_Ioc {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hmem : x ∈ Set.Ioc (arcRightX (n + 1)) (arcRightX n)) : upperSlot x hx = n := by
  have hspec := upperSlot_spec hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [arcRightX_anti (by omega : 1 ≤ upperSlot x hx + 1) hlt, hmem.2, hspec.2]
  · exact Nat.find_min (exists_upperSlot hx) hgt ⟨hn, hmem.1⟩

private lemma upperSlot_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ arcRightX 1) :
    x ∈ Set.Ioc (arcRightX (upperSlot x hx0 + 1)) (arcRightX (upperSlot x hx0)) :=
  ⟨(upperSlot_spec hx0).2, le_arcRightX_upperSlot hx0 hx1⟩

/-- Every $x \in (0, r_1^+]$ lies in a unique dyadic-like slot $(r_{n+1}^+, r_n^+]$ for some
$n \ge 1$. -/
theorem exists_upperSlot_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 (arcRightX 1)) :
    ∃ n : ℕ, 1 ≤ n ∧ x ∈ Set.Ioc (arcRightX (n + 1)) (arcRightX n) :=
  ⟨upperSlot x hx.1, (upperSlot_spec hx.1).1, upperSlot_mem_Ioc hx.1 hx.2⟩

/-- Nonnegative graph function $y = \mathrm{upperGraph}(x)$ on $[0, r_1^+]$ tracing the upper
half of the Jordan arc $K$. -/
noncomputable def upperGraph (x : ℝ) : ℝ :=
  if hx : 0 < x ∧ x ≤ arcRightX 1 then
    let n := upperSlot x hx.1
    if arcLeftX n ≤ x then upperCircle n x else upperBridge n x
  else 0

theorem upperGraph_zero : upperGraph 0 = 0 := by simp [upperGraph]

private lemma upperGraph_eq_on_Ioc {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hmem : x ∈ Set.Ioc (arcRightX (n + 1)) (arcRightX n)) :
    upperGraph x = if arcLeftX n ≤ x then upperCircle n x else upperBridge n x := by
  have hx0 : 0 < x := (arcRightX_pos (by omega)).trans hmem.1
  have hx1 : x ≤ arcRightX 1 := hmem.2.trans (arcRightX_anti (by omega) hn)
  simp [upperGraph, hx0, hx1, upperSlot_eq_of_mem_Ioc hn hx0 hmem]

theorem upperGraph_eq_upperCircle_Icc {n : ℕ} (hn : 1 ≤ n) :
    Set.EqOn upperGraph (upperCircle n) (Set.Icc (arcLeftX n) (arcRightX n)) := by
  intro x hx
  rw [upperGraph_eq_on_Ioc hn ⟨(arcRightX_succ_lt_arcLeftX hn).trans_le hx.1, hx.2⟩,
    ite_eq_left_iff.mpr fun h ↦ absurd hx.1 h]

private lemma upperGraph_eq_upperBridge_Icc {n : ℕ} (hn : 1 ≤ n) :
    Set.EqOn upperGraph (upperBridge n) (Set.Icc (arcRightX (n + 1)) (arcLeftX n)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · have hn1 : 1 ≤ n + 1 := by omega
    exact (upperGraph_eq_upperCircle_Icc hn1 ⟨(arcLeftX_lt_arcRightX hn1).le, le_rfl⟩).trans
      (upperBridge_eq_left hn (by linarith [bridgeMargin_pos hn])).symm
  · rw [upperGraph_eq_on_Ioc hn ⟨hgt, hx.2.trans (arcLeftX_lt_arcRightX hn).le⟩]
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact (upperBridge_eq_right hn (by linarith [bridgeMargin_pos hn])).symm
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)

theorem upperGraph_eq_upperCircle_Ioo {n : ℕ} (hn : 1 ≤ n) :
    Set.EqOn upperGraph (upperCircle n)
      (Set.Ioo (arcLeftX n - bridgeMargin n) (arcRightX n)) := fun _ hx ↦ by
  have := four_mul_bridgeMargin_le_gap n; have := bridgeMargin_pos hn
  rcases le_or_gt (arcLeftX n) _ with hge | hlt
  · exact upperGraph_eq_upperCircle_Icc hn ⟨hge, hx.2.le⟩
  · exact (upperGraph_eq_upperBridge_Icc hn ⟨by linarith [hx.1], hlt.le⟩).trans
      (upperBridge_eq_right hn hx.1.le)

/-- On `(l₁ - δ₁, r₁⁺]`, `upperGraph` agrees with the first upper semicircle `upperCircle 1`. -/
theorem upperGraph_eq_upperCircle_Ioc_one :
    Set.EqOn upperGraph (upperCircle 1)
      (Set.Ioc (arcLeftX 1 - bridgeMargin 1) (arcRightX 1)) := fun _ hx ↦ by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact upperGraph_eq_upperCircle_Ioo le_rfl ⟨hx.1, hlt⟩
  · exact upperGraph_eq_upperCircle_Icc le_rfl ⟨(arcLeftX_lt_arcRightX le_rfl).le, le_rfl⟩

private lemma upperGraph_eq_upperBridge_Ioo {n : ℕ} (hn : 1 ≤ n) :
    Set.EqOn upperGraph (upperBridge n)
      (Set.Ioo (arcRightX (n + 1) - bridgeMargin n) (arcLeftX n + bridgeMargin n)) :=
  fun x hx ↦ by
    have hn1 : 1 ≤ n + 1 := by omega
    obtain ⟨_, _, _, _⟩ := bridgeMargin_bounds hn
    rcases lt_or_ge x (arcRightX (n + 1)) with hlt | hge
    · exact (upperGraph_eq_upperCircle_Icc hn1
        ⟨by linarith [hx.1, arcLeftX_lt_one_div hn1], hlt.le⟩).trans
        (upperBridge_eq_left hn (by linarith [bridgeMargin_pos hn])).symm
    · rcases le_or_gt x (arcLeftX n) with hle | hgt
      · exact upperGraph_eq_upperBridge_Icc hn ⟨hge, hle⟩
      · exact (upperGraph_eq_upperCircle_Icc hn
          ⟨hgt.le, by linarith [hx.2, one_div_lt_arcRightX hn]⟩).trans
          (upperBridge_eq_right hn (by linarith [bridgeMargin_pos hn])).symm

theorem upperGraph_pos {x : ℝ} (hx : x ∈ Set.Ioc 0 (arcRightX 1)) : 0 < upperGraph x := by
  set n := upperSlot x hx.1; have hn : 1 ≤ n := (upperSlot_spec hx.1).1
  have hmem := upperSlot_mem_Ioc hx.1 hx.2
  rw [upperGraph_eq_on_Ioc hn hmem]
  split_ifs with hleft
  · exact upperCircle_pos_on ⟨(arcLeftX_gt_sub_radius hn).trans_le hleft,
      hmem.2.trans_lt (arcRightX_lt_add_radius hn)⟩
  · exact upperBridge_pos hn ⟨(sub_le_self _ (bridgeMargin_pos hn).le).trans hmem.1.le,
      (le_of_not_ge hleft).trans (le_add_of_nonneg_right (bridgeMargin_pos hn).le)⟩

theorem upperGraph_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 (arcRightX 1)) :
    0 ≤ upperGraph x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact upperGraph_zero.ge
  · exact (upperGraph_pos ⟨hgt, hx.2⟩).le

private lemma upperGraph_le_arcRadius {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (arcRightX N)) : upperGraph x ≤ arcRadius N := by
  have hx1 : x ≤ arcRightX 1 := hx.2.trans (arcRightX_anti (by omega) hN)
  set n := upperSlot x hx.1; have hn : 1 ≤ n := (upperSlot_spec hx.1).1
  have hmem := upperSlot_mem_Ioc hx.1 hx1
  have hNn : N ≤ n := by
    by_contra! hlt
    linarith [arcRightX_anti (by omega : 1 ≤ n + 1) hlt, hmem.1, hx.2]
  have hrad := arcRadius_anti hN hNn
  rw [upperGraph_eq_on_Ioc hn hmem]
  split_ifs
  · exact (upperCircle_le_arcRadius hn x).trans hrad
  · exact (upperBridge_le_arcRadius hn x).trans hrad

theorem upperGraph_local_contDiffOn {x : ℝ} (hx : x ∈ Set.Ioo 0 (arcRightX 1)) :
    ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ W ⊆ Set.Ioo 0 (arcRightX 1) ∧
      ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g W ∧ Set.EqOn upperGraph g W := by
  have bridgePatch : ∀ {k : ℕ}, 1 ≤ k →
      x ∈ Set.Ioo (arcRightX (k + 1) - bridgeMargin k) (arcLeftX k + bridgeMargin k) →
      ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ W ⊆ Set.Ioo 0 (arcRightX 1) ∧
        ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g W ∧ Set.EqOn upperGraph g W := fun {k} hk hkx ↦ by
    obtain ⟨_, _, hb3, hb4⟩ := bridgeMargin_bounds hk
    exact ⟨Set.Ioo (arcRightX (k + 1) - bridgeMargin k) (arcLeftX k + bridgeMargin k),
      isOpen_Ioo, hkx,
      fun y hy ↦ ⟨by linarith [hy.1, hb3, show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity],
        by linarith [hy.2, hb4, one_div_lt_arcRightX hk, arcRightX_anti le_rfl hk]⟩,
      upperBridge k, contDiffOn_upperBridge hk, upperGraph_eq_upperBridge_Ioo hk⟩
  set n := upperSlot x hx.1; have hn : 1 ≤ n := (upperSlot_spec hx.1).1
  have hmem := upperSlot_mem_Ioc hx.1 hx.2.le
  rcases lt_or_eq_of_le hmem.2 with hlt | heq
  · rcases le_or_gt x (arcLeftX n) with hle | hgt
    · exact bridgePatch hn ⟨by linarith [hmem.1, bridgeMargin_pos hn],
        by linarith [bridgeMargin_pos hn]⟩
    · refine ⟨Set.Ioo (arcLeftX n - bridgeMargin n) (arcRightX n), isOpen_Ioo,
        ⟨by linarith [bridgeMargin_pos hn], hlt⟩, fun y hy ↦ ⟨?_, ?_⟩,
        upperCircle n, ?_, upperGraph_eq_upperCircle_Ioo hn⟩
      · have := four_mul_bridgeMargin_le_gap n; have := bridgeMargin_pos hn
        linarith [hy.1, arcRightX_pos (by omega : 1 ≤ n + 1)]
      · exact hy.2.trans_le (arcRightX_anti le_rfl hn)
      · refine (contDiffOn_upperCircle n).mono fun y hy ↦
          ⟨?_, hy.2.trans (arcRightX_lt_add_radius hn)⟩
        linarith [hy.1, (bridgeMargin_bounds hn).2.1, bridgeMargin_pos hn]
  · have hn2 : 2 ≤ n := by
      by_contra! hlt
      have hn1 : n = 1 := by omega
      linarith [heq, congrArg arcRightX hn1, hx.2]
    let m := n - 1
    have hm : 1 ≤ m := by omega
    have hxm : x = arcRightX (m + 1) := by rw [show m + 1 = n by omega]; exact heq
    exact bridgePatch hm ⟨by rw [← hxm]; linarith [bridgeMargin_pos hm],
      by rw [hxm]; linarith [arcRightX_succ_lt_arcLeftX hm, bridgeMargin_pos hm]⟩

/-- Right-endpoint smoothness of `upperGraph` at `r₁⁺` inside `[0, r₁⁺]`. -/
theorem contDiffWithinAt_upperGraph_arcRightX :
    ContDiffWithinAt ℝ ∞ upperGraph (Set.Icc 0 (arcRightX 1)) (arcRightX 1) := by
  have hlt : arcLeftX 1 - bridgeMargin 1 < arcRightX 1 :=
    (sub_lt_self (arcLeftX 1) (bridgeMargin_pos le_rfl)).trans (arcLeftX_lt_arcRightX le_rfl)
  have hmem : arcRightX 1 ∈
      Set.Ioo (1 / ((1 : ℕ) : ℝ) - arcRadius 1) (1 / ((1 : ℕ) : ℝ) + arcRadius 1) :=
    ⟨(arcLeftX_gt_sub_radius le_rfl).trans (arcLeftX_lt_arcRightX le_rfl),
      arcRightX_lt_add_radius le_rfl⟩
  have hcd : ContDiffWithinAt ℝ ∞ (upperCircle 1) (Set.Icc 0 (arcRightX 1)) (arcRightX 1) :=
    ((contDiffOn_upperCircle 1).contDiffAt (isOpen_Ioo.mem_nhds hmem)).contDiffWithinAt
  have hnhds : Set.Ioc (arcLeftX 1 - bridgeMargin 1) (arcRightX 1) ∈
      𝓝[Set.Icc 0 (arcRightX 1)] (arcRightX 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi (arcLeftX 1 - bridgeMargin 1), isOpen_Ioi, hlt,
      fun _ hy ↦ ⟨hy.1, hy.2.2⟩⟩
  refine hcd.congr_of_eventuallyEq ?_ (upperGraph_eq_upperCircle_Ioc_one ⟨hlt, le_rfl⟩)
  filter_upwards [hnhds] with _ hy
  exact upperGraph_eq_upperCircle_Ioc_one hy

/-- $C^\infty$ smoothness of `upperGraph` on $(0, r_1^+]$ within $[0, r_1^+]$. -/
theorem contDiffWithinAt_upperGraph {x : ℝ} (hx : x ∈ Set.Ioc 0 (arcRightX 1)) :
    ContDiffWithinAt ℝ ∞ upperGraph (Set.Icc 0 (arcRightX 1)) x := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · obtain ⟨W, hW_open, hxW, -, g, hg_cd, heq⟩ := upperGraph_local_contDiffOn ⟨hx.1, hlt⟩
    exact (((hg_cd.contDiffAt (hW_open.mem_nhds hxW)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW_open.mem_nhds hxW) heq)).contDiffWithinAt)
  · exact contDiffWithinAt_upperGraph_arcRightX

private lemma continuousWithinAt_upperGraph_Ici_zero :
    ContinuousWithinAt upperGraph (Set.Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε))
  let M := max N 1; have hM : 1 ≤ M := le_max_right _ _
  have hrad : arcRadius M < ε := by
    have hM2 : 1 / (2 * ε) < (M : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have h1 : 1 / (2 * (M : ℝ)) < ε := by rw [div_lt_iff₀ (by positivity)] at hM2 ⊢; linarith
    exact (arcRadius_le_one_div_two_mul hM).trans_lt h1
  refine ⟨min (arcRightX M) (arcRightX 1),
    lt_min (arcRightX_pos hM) (arcRightX_pos le_rfl), fun y hy_ici hy_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hy_ici] at hy_dist
  rw [upperGraph_zero, Real.dist_eq, sub_zero]
  rcases eq_or_lt_of_le hy_ici with rfl | hy_pos
  · simpa [upperGraph_zero] using hε
  · rw [abs_of_nonneg (upperGraph_nonneg ⟨hy_pos.le, (hy_dist.trans_le (min_le_right _ _)).le⟩)]
    exact (upperGraph_le_arcRadius hM
      ⟨hy_pos, (hy_dist.trans_le (min_le_left _ _)).le⟩).trans_lt hrad

theorem continuousOn_upperGraph : ContinuousOn upperGraph (Set.Icc 0 (arcRightX 1)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact continuousWithinAt_upperGraph_Ici_zero.mono Set.Icc_subset_Ici_self
  rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
  · obtain ⟨W, hW_open, hxW, -, g, hg_cd, heq⟩ := upperGraph_local_contDiffOn ⟨hx_pos, hx_lt⟩
    have hev : upperGraph =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hW_open.mem_nhds hxW) heq
    exact ((hg_cd.continuousOn.continuousAt (hW_open.mem_nhds hxW)).congr
      hev.symm).continuousWithinAt
  · have hc : ContinuousOn (upperCircle 1) (Set.Icc (arcLeftX 1) (arcRightX 1)) :=
      (contDiffOn_upperCircle 1).continuousOn.mono fun y hy ↦
        ⟨(arcLeftX_gt_sub_radius le_rfl).trans_le hy.1,
          hy.2.trans_lt (arcRightX_lt_add_radius le_rfl)⟩
    have hc' : ContinuousWithinAt upperGraph (Set.Icc (arcLeftX 1) (arcRightX 1)) (arcRightX 1) :=
      (hc _ ⟨(arcLeftX_lt_arcRightX le_rfl).le, le_rfl⟩).congr
        (fun y hy ↦ upperGraph_eq_upperCircle_Icc le_rfl hy)
        (upperGraph_eq_upperCircle_Icc le_rfl ⟨(arcLeftX_lt_arcRightX le_rfl).le, le_rfl⟩)
    refine hc'.mono_left (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
      ⟨Set.Ioi (arcLeftX 1), isOpen_Ioi, arcLeftX_lt_arcRightX le_rfl,
        fun y ⟨hy1, hy2⟩ ↦ ⟨hy1.le, hy2.2⟩⟩))

private lemma sum_one_div_sq_le (M : ℕ) :
    ∑ k ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  cases M with
  | zero => simp
  | succ M =>
    suffices h : ∑ k ∈ Finset.Ico 1 (M + 2), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / ((M : ℝ) + 1) by
      linarith [show (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) by positivity]
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 2)]
      have hterm : (1 : ℝ) / ((M + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2) := by
        push_cast
        rw [show 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2) =
            1 / (((M : ℝ) + 1) * ((M : ℝ) + 2)) by field_simp; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      rw [show ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 by push_cast; ring]; linarith

private lemma eVariationOn_upperGraph_Icc_arcRightX_le (M : ℕ) :
    eVariationOn upperGraph (Set.Icc (arcRightX (M + 1)) (arcRightX 1)) ≤
      ENNReal.ofReal (4 * ∑ k ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (k : ℝ) ^ 2) := by
  induction M with
  | zero =>
    rw [eVariationOn.subsingleton _ fun x hx y hy ↦ by linarith [hx.1, hx.2, hy.1, hy.2]]; simp
  | succ M ih =>
    let n := M + 1; have hn : 1 ≤ n := by omega
    have h1 := (arcRightX_succ_lt_arcLeftX hn).le
    have h2 := (arcLeftX_lt_arcRightX hn).le
    rw [← Set.univ_inter (Set.Icc (arcRightX (n + 1)) (arcRightX 1)),
      ← eVariationOn.Icc_add_Icc upperGraph (s := Set.univ) (h1.trans h2)
        (arcRightX_anti le_rfl hn) (Set.mem_univ _),
      ← eVariationOn.Icc_add_Icc upperGraph (s := Set.univ) h1 h2 (Set.mem_univ _)]
    simp only [Set.univ_inter]
    have hbridge : eVariationOn upperGraph (Set.Icc (arcRightX (n + 1)) (arcLeftX n)) ≤
        ENNReal.ofReal (6 * arcRadius n) :=
      (eVariationOn.congr (upperGraph_eq_upperBridge_Icc hn)).trans_le
        (eVariationOn_upperBridge_le hn)
    have hcircle : eVariationOn upperGraph (Set.Icc (arcLeftX n) (arcRightX n)) ≤
        ENNReal.ofReal (2 * arcRadius n) :=
      (eVariationOn.congr (upperGraph_eq_upperCircle_Icc hn)).trans_le
        (eVariationOn_upperCircle_le hn)
    have hnn1 : 0 ≤ 4 * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have h6r : 0 ≤ 6 * arcRadius n := (mul_pos (by norm_num) (arcRadius_pos hn)).le
    have h2r : 0 ≤ 2 * arcRadius n := (mul_pos (by norm_num) (arcRadius_pos hn)).le
    refine (add_le_add (add_le_add hbridge hcircle) ih).trans_eq ?_
    rw [← ENNReal.ofReal_add h6r h2r,
      show 6 * arcRadius n + 2 * arcRadius n = 4 * ((1 : ℝ) / (n : ℝ) ^ 2) by
        rw [arcRadius_def]; ring,
      ← ENNReal.ofReal_add (by positivity) hnn1, add_comm (4 * ((1 : ℝ) / (n : ℝ) ^ 2)),
      Finset.sum_Ico_succ_top hn, mul_add]

theorem eVariationOn_upperGraph_le :
    eVariationOn upperGraph (Set.Icc 0 (arcRightX 1)) ≤ ENNReal.ofReal 8 := by
  rw [← eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt
    continuousWithinAt_upperGraph_Ici_zero]
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  obtain ⟨M, -, hM_lt⟩ := exists_upperSlot (hu_mem 0).1
  exact (eVariationOn.sum_le (s := Set.Icc (arcRightX (M + 1)) (arcRightX 1)) hu_mono fun i ↦
      ⟨hM_lt.le.trans (hu_mono (Nat.zero_le i)), (hu_mem i).2⟩).trans
    ((eVariationOn_upperGraph_Icc_arcRightX_le M).trans
      (ENNReal.ofReal_le_ofReal (by linarith [sum_one_div_sq_le M])))

end Papers.arxiv_2403_14529
