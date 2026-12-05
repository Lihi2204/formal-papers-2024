module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2410.00530/README.md. -/

public import Papers.arxiv_2410_00530.SemiglobalApprox
import PaperLib.Geometry.Metric.HopfRinow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Spindle Counterexample for Non-Uniformly Continuous Local Slope Limits

Formalizes `(Spindle, spindlePotential)` in Section 6.1 (`\label{subsec: local-global}`,
lines 1805–1880) of Lê and Tapia-García (`arXiv:2410.00530v1`) under standard Lean axioms:
Example 6.7 (`\label{thm: counterexample}`) and Proposition 6.8 (`\label{prop: uniqueness local}`).

## Main declarations & erratum
- `Spindle`, `spindleCoord`, `spindleSeg`, `spindleDist`, `instMetricSpaceSpindle`,
  `instCompleteSpaceSpindle`, `not_compactSpace_spindle`, `instIsGeodesicSpaceSpindle`,
  `spindlePotential`, `spindleNet`, `not_uniformContinuous_spindlePotential`, `spindleV0`,
  `existsUnique_continuous_nonneg_isLocalEikonalSolution_spindle`,
  `exists_discontinuous_nonneg_isLocalEikonalSolution_spindle`,
  `not_isLocalEikonalSolution_spindleV0`,
  `exists_complete_bounded_geodesic_not_isLocalEikonalSolution`.
- Erratum (`arXiv:2410.00530v1`, Prop. 6.8, lines 1844–1846): omits continuity when citing
  `[DLS_2023, Theorem 3.6]` on `(Spindle, spindlePotential)`; uniqueness fails for LSC solutions
  (`exists_discontinuous_nonneg_isLocalEikonalSolution_spindle`) and holds for continuous ones. -/
public section
open Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Real
namespace Papers.arxiv_2410_00530
/-- Countable metric spindle gluing countably many `(0, 1)` branches at `zero` and `one`. -/
inductive Spindle : Type | zero | one | branch (x : Ioo (0 : ℝ) 1) (n : ℕ)
/-- `Spindle` is inhabited by its basepoint `.zero`. -/
instance instNonemptySpindle : Nonempty Spindle := ⟨.zero⟩
/-- Longitudinal coordinate projecting `Spindle` onto `[0, 1]`. -/
def spindleCoord : Spindle → ℝ | .zero => 0 | .one => 1 | .branch x _ => x.1
@[simp] theorem spindleCoord_zero : spindleCoord .zero = 0 := by rfl
@[simp] theorem spindleCoord_one : spindleCoord .one = 1 := by rfl
@[simp] theorem spindleCoord_branch (x : Ioo (0 : ℝ) 1) (n : ℕ) :
    spindleCoord (.branch x n) = x.1 := by rfl
theorem spindleCoord_mem_Icc (z : Spindle) : spindleCoord z ∈ Icc (0 : ℝ) 1 := by
  cases z with | zero => simp | one => simp | branch x _ => exact ⟨x.2.1.le, x.2.2.le⟩
/-- Clamped parametrization `ℝ → Spindle` of the `n`-th unit branch joining `zero` and `one`. -/
noncomputable def spindleSeg (n : ℕ) (t : ℝ) : Spindle :=
  if ht0 : t ≤ 0 then .zero else if ht1 : 1 ≤ t then .one
  else .branch ⟨t, lt_of_not_ge ht0, lt_of_not_ge ht1⟩ n
theorem spindleSeg_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    spindleSeg n t = .zero := by simp [spindleSeg, ht]
theorem spindleSeg_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    spindleSeg n t = .one := by simp [spindleSeg, show ¬ t ≤ 0 by linarith, ht]
@[simp] theorem spindleSeg_zero (n : ℕ) : spindleSeg n 0 = .zero := spindleSeg_of_nonpos n le_rfl
@[simp] theorem spindleSeg_one (n : ℕ) : spindleSeg n 1 = .one := spindleSeg_of_one_le n le_rfl
theorem spindleSeg_of_mem_Ioo (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    spindleSeg n t = .branch ⟨t, ht⟩ n := by simp [spindleSeg, not_le.2 ht.1, not_le.2 ht.2]
private def brIdx : Spindle → ℕ | .branch _ n => n | _ => 0
private lemma seg_brIdx_coord (z : Spindle) : spindleSeg (brIdx z) (spindleCoord z) = z := by
  cases z with | zero => simp | one => simp | branch x n => exact spindleSeg_of_mem_Ioo n x.2
/-- Intrinsic path metric on `Spindle` across shared endpoints `zero` and `one`. -/
noncomputable def spindleDist : Spindle → Spindle → ℝ
  | .zero, .zero => 0 | .zero, .one => 1 | .zero, .branch x _ => x.1
  | .one, .zero => 1 | .one, .one => 0 | .one, .branch x _ => 1 - x.1
  | .branch x _, .zero => x.1 | .branch x _, .one => 1 - x.1
  | .branch x n, .branch y m => if n = m then |x.1 - y.1| else min (x.1 + y.1) (2 - x.1 - y.1)
theorem spindleDist_def (z₁ z₂ : Spindle) : spindleDist z₁ z₂ = match z₁, z₂ with
    | .zero, .zero => 0 | .zero, .one => 1 | .zero, .branch x _ => x.1
    | .one, .zero => 1 | .one, .one => 0 | .one, .branch x _ => 1 - x.1
    | .branch x _, .zero => x.1 | .branch x _, .one => 1 - x.1 | .branch x n, .branch y m =>
        if n = m then |x.1 - y.1| else min (x.1 + y.1) (2 - x.1 - y.1) := by rfl
private lemma spindleDist_seg (n m : ℕ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : spindleDist (spindleSeg n s) (spindleSeg m t) =
      if n = m then |s - t| else min (s + t) (2 - s - t) := by
  have h0 (a : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : spindleDist .zero (spindleSeg a u) = u := by
    rcases eq_or_lt_of_le hu.1 with rfl | a0; · simp [spindleDist]
    rcases eq_or_lt_of_le hu.2 with rfl | a1 <;> simp [spindleSeg_of_mem_Ioo, spindleDist, *]
  have h1 (a : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) : spindleDist .one (spindleSeg a u) = 1 - u := by
    rcases eq_or_lt_of_le hu.1 with rfl | a0; · norm_num [spindleDist]
    rcases eq_or_lt_of_le hu.2 with rfl | a1; · norm_num [spindleDist]
    simp [spindleSeg_of_mem_Ioo a ⟨a0, a1⟩, spindleDist]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [spindleSeg_zero, h0 m ht]; split_ifs <;>
      simp [abs_of_nonneg ht.1, min_eq_left (by linarith [ht.2] : t ≤ 2 - t)]
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [spindleSeg_one, h1 m ht]; split_ifs <;>
      [simp [abs_of_nonneg (sub_nonneg.2 ht.2)]; (rw [min_eq_right (by linarith [ht.1])]; ring)]
  rw [spindleSeg_of_mem_Ioo n ⟨hs0, hs1⟩]; rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [spindleSeg_zero]; simp only [spindleDist]; split_ifs <;>
      simp [abs_of_pos hs0, min_eq_left (by linarith [hs1] : s ≤ 2 - s)]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [spindleSeg_one]; simp only [spindleDist]; split_ifs <;>
      [simp [abs_of_neg (sub_lt_zero.2 hs1)]; (rw [min_eq_right (by linarith [hs0])]; ring)]
  simp [spindleSeg_of_mem_Ioo m ⟨ht0, ht1⟩, spindleDist]
private lemma spindleDist_eq (z₁ z₂ : Spindle) : spindleDist z₁ z₂ =
    if brIdx z₁ = brIdx z₂ then |spindleCoord z₁ - spindleCoord z₂|
    else min (spindleCoord z₁ + spindleCoord z₂) (2 - spindleCoord z₁ - spindleCoord z₂) := by
  conv_lhs => rw [← seg_brIdx_coord z₁, ← seg_brIdx_coord z₂]
  exact spindleDist_seg _ _ (spindleCoord_mem_Icc z₁) (spindleCoord_mem_Icc z₂)
private lemma dist_triangle_aux {n₁ n₂ n₃ : ℕ} {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hs₃ : s₃ ∈ Icc (0 : ℝ) 1) :
    (if n₁ = n₃ then |s₁ - s₃| else min (s₁ + s₃) (2 - s₁ - s₃)) ≤
      (if n₁ = n₂ then |s₁ - s₂| else min (s₁ + s₂) (2 - s₁ - s₂)) +
        (if n₂ = n₃ then |s₂ - s₃| else min (s₂ + s₃) (2 - s₂ - s₃)) := by
  have hM {a b c : ℝ} : min (a + c) (2 - a - c) ≤ |a - b| + min (b + c) (2 - b - c) := by
    rcases le_total (b + c) (2 - b - c) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]]
    exacts [(min_le_left _ _).trans (by linarith [le_abs_self (a - b)]),
      (min_le_right _ _).trans (by linarith [neg_le_abs (a - b)])]
  by_cases h12 : n₁ = n₂
  · subst h12; by_cases h23 : n₁ = n₃; · subst h23; simpa using abs_sub_le s₁ s₂ s₃
    simpa [h23] using hM (a := s₁) (b := s₂) (c := s₃)
  by_cases h23 : n₂ = n₃
  · subst h23; simp only [h12, ↓reduceIte]
    have := abs_sub_comm s₃ s₂ ▸ hM (a := s₃) (b := s₂) (c := s₁)
    linarith [show min (s₃ + s₁) (2 - s₃ - s₁) = min (s₁ + s₃) (2 - s₁ - s₃) by congr 1 <;> ring,
      show min (s₂ + s₁) (2 - s₂ - s₁) = min (s₁ + s₂) (2 - s₁ - s₂) by congr 1 <;> ring]
  simp only [h12, h23, ↓reduceIte]; refine (?_ : _ ≤ min (s₁ + s₃) (2 - s₁ - s₃)).trans ?_
  · split_ifs; exacts [le_min (abs_le.2 ⟨by linarith [hs₁.1, hs₃.1], by linarith [hs₁.1, hs₃.1]⟩)
      (abs_le.2 ⟨by linarith [hs₁.2, hs₃.2], by linarith [hs₁.2, hs₃.2]⟩), le_rfl]
  · rcases le_total (s₁ + s₂) (2 - s₁ - s₂) with c₁ | c₁ <;> rcases le_total (s₂ + s₃)
      (2 - s₂ - s₃) with c₂ | c₂ <;> simp only [min_eq_left, min_eq_right, *]
    exacts [(min_le_left _ _).trans (by linarith [hs₂.1]),
      (min_le_left _ _).trans (by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hs₃.1, hs₃.2]),
      (min_le_left _ _).trans (by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hs₃.1, hs₃.2]),
      (min_le_right _ _).trans (by linarith [hs₂.2])]
/-- Metric space structure on `Spindle` induced by `spindleDist`. -/
noncomputable instance instMetricSpaceSpindle : MetricSpace Spindle where
  dist := spindleDist; dist_self z := by cases z <;> simp [spindleDist]
  dist_comm z₁ z₂ := by
    rw [spindleDist_eq z₁ z₂, spindleDist_eq z₂ z₁]; by_cases h : brIdx z₁ = brIdx z₂
    · simp [h, abs_sub_comm]
    simp only [h, Ne.symm h, ↓reduceIte]; congr 1 <;> ring
  dist_triangle z₁ z₂ z₃ := by
    rw [spindleDist_eq z₁ z₃, spindleDist_eq z₁ z₂, spindleDist_eq]
    exact dist_triangle_aux (spindleCoord_mem_Icc z₁)
      (spindleCoord_mem_Icc z₂) (spindleCoord_mem_Icc z₃)
  eq_of_dist_eq_zero {z₁ z₂} h := by
    rw [spindleDist_eq] at h; rw [← seg_brIdx_coord z₁, ← seg_brIdx_coord z₂]
    have ⟨_, _⟩ := spindleCoord_mem_Icc z₁; have ⟨_, _⟩ := spindleCoord_mem_Icc z₂
    by_cases hb : brIdx z₁ = brIdx z₂
    · simp only [hb, ↓reduceIte, abs_eq_zero, sub_eq_zero] at h; rw [hb, h]
    simp only [hb, ↓reduceIte] at h
    rcases le_total (spindleCoord z₁ + spindleCoord z₂) (2 - spindleCoord z₁ - spindleCoord z₂)
      with hm | hm <;> [rw [min_eq_left hm] at h; rw [min_eq_right hm] at h] <;>
      [rw [show spindleCoord z₁ = 0 by linarith, show spindleCoord z₂ = 0 by linarith];
       rw [show spindleCoord z₁ = 1 by linarith, show spindleCoord z₂ = 1 by linarith]] <;> simp
@[simp] theorem dist_spindle_zero_right (z : Spindle) : dist z .zero = spindleCoord z := by
  cases z <;> rfl
@[simp] theorem dist_spindle_zero_left (z : Spindle) : dist .zero z = spindleCoord z :=
  (dist_comm .zero z).trans (dist_spindle_zero_right z)
@[simp] theorem dist_spindle_one_right (z : Spindle) : dist z .one = 1 - spindleCoord z := by
  cases z <;> simp [dist, spindleDist, spindleCoord]
theorem lipschitzWith_spindleCoord : LipschitzWith 1 spindleCoord := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]; change _ ≤ spindleDist z₁ z₂; rw [spindleDist_eq]
  have ⟨a₁, b₁⟩ := spindleCoord_mem_Icc z₁; have ⟨a₂, b₂⟩ := spindleCoord_mem_Icc z₂
  split_ifs; · exact le_rfl
  exact le_min (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
theorem dist_spindle_le_one (z₁ z₂ : Spindle) : dist z₁ z₂ ≤ 1 := by
  change spindleDist z₁ z₂ ≤ 1; rw [spindleDist_eq]
  have ⟨a₁, b₁⟩ := spindleCoord_mem_Icc z₁; have ⟨a₂, b₂⟩ := spindleCoord_mem_Icc z₂
  split_ifs; · exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total (spindleCoord z₁ + spindleCoord z₂) 1 with c | c
  exacts [(min_le_left _ _).trans c, (min_le_right _ _).trans (by linarith)]
theorem isBounded_spindle_univ : Bornology.IsBounded (univ : Set Spindle) :=
  (Metric.isBounded_iff_subset_closedBall .zero).2
    ⟨1, fun z _ ↦ Metric.mem_closedBall.2 (dist_spindle_le_one z .zero)⟩
theorem diam_spindle_univ : Metric.diam (univ : Set Spindle) = 1 :=
  le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ dist_spindle_le_one x y)
    (by simpa [dist, spindleDist] using
      Metric.dist_le_diam_of_mem isBounded_spindle_univ (mem_univ .zero) (mem_univ .one))
theorem dist_spindleSeg_eq (n : ℕ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (spindleSeg n s) (spindleSeg n t) = |s - t| := by
  simpa [dist] using spindleDist_seg n n hs ht
theorem lipschitzWith_spindleSeg (n : ℕ) : LipschitzWith 1 (spindleSeg n) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    have hc (u : ℝ) : spindleSeg n u = spindleSeg n (max (min u 1) 0) := by
      rcases le_total u 0 with h0 | h0
      · rw [min_eq_left (h0.trans zero_le_one), max_eq_right h0, spindleSeg_of_nonpos n h0]; simp
      rcases le_total 1 u with h1 | h1
      · rw [min_eq_right h1, max_eq_left zero_le_one, spindleSeg_of_one_le n h1]; simp
      rw [min_eq_left h1, max_eq_left h0]
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hc s, hc t, dist_spindleSeg_eq n
      ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
      ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩]
    exact (abs_max_sub_max_le_abs (min s 1) (min t 1) 0).trans
      (by simpa using abs_min_sub_min_le_max s 1 t 1)
private lemma eq_seg_of_dist_lt {x₀ : Ioo (0 : ℝ) 1} {n₀ : ℕ} {w : Spindle}
    (hw : dist w (.branch x₀ n₀) < min x₀.1 (1 - x₀.1)) :
    w = spindleSeg n₀ (spindleCoord w) ∧ spindleCoord w ∈ Ioo (0 : ℝ) 1 := by
  cases w with
  | zero => exact (not_lt_of_ge (min_le_left _ _) (dist_spindle_zero_left _ ▸ hw)).elim
  | one =>
    rw [dist_comm, dist_spindle_one_right] at hw; exact (not_lt_of_ge (min_le_right _ _) hw).elim
  | branch y m =>
    by_cases hmn : m = n₀; · subst hmn; exact ⟨(spindleSeg_of_mem_Ioo m y.2).symm, y.2⟩
    simp only [dist, spindleDist, hmn, ↓reduceIte] at hw
    exact (not_lt_of_ge (le_min ((min_le_left _ _).trans (by linarith [y.2.1]))
      ((min_le_right _ _).trans (by linarith [y.2.2]))) hw).elim
/-- `Spindle` is a complete metric space. -/
instance instCompleteSpaceSpindle : CompleteSpace Spindle := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (lipschitzWith_spindleCoord.uniformContinuous.comp_cauchySeq hu)
  have hcm := isClosed_Icc.mem_of_tendsto hc (.of_forall fun _ ↦ spindleCoord_mem_Icc _)
  rcases eq_or_lt_of_le hcm.1 with rfl | hc0
  · exact ⟨.zero, tendsto_iff_dist_tendsto_zero.2 (by simpa [Function.comp_def] using hc)⟩
  rcases eq_or_lt_of_le hcm.2 with rfl | hc1
  · exact ⟨.one, tendsto_iff_dist_tendsto_zero.2
      (by simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc)⟩
  let r := min c (1 - c); have hr : 0 < r := lt_min hc0 (sub_pos.2 hc1)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hc (r / 2) (half_pos hr)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hu (r / 2) (half_pos hr); let N := max N₁ N₂
  have hN : spindleCoord (u N) ∈ Ioo (r / 2) (1 - r / 2) := by
    have := abs_lt.1 (by simpa [Real.dist_eq] using hN₁ N (le_max_left _ _))
    exact ⟨by linarith [min_le_left c (1 - c)], by linarith [min_le_right c (1 - c)]⟩
  have h01 : spindleCoord (u N) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hN.1], by linarith [hN.2]⟩
  refine ⟨spindleSeg (brIdx (u N)) c, (((lipschitzWith_spindleSeg (brIdx (u N))).continuous.tendsto
    c).comp hc).congr' (eventually_atTop.2 ⟨N, fun k hk ↦ (eq_seg_of_dist_lt
      (x₀ := ⟨spindleCoord (u N), h01⟩) (n₀ := brIdx (u N)) (by
        rw [← spindleSeg_of_mem_Ioo (brIdx (u N)) h01, seg_brIdx_coord, dist_comm]
        exact (hN₂ N (le_max_right _ _) k ((le_max_right _ _).trans hk)).trans_le
          (le_min hN.1.le (by linarith [hN.2])))).1.symm⟩)⟩
theorem not_compactSpace_spindle : ¬ CompactSpace Spindle := fun _ ↦ by
  obtain ⟨_, _, φ, hφ, hz⟩ := isCompact_univ.tendsto_subseq
    fun n : ℕ ↦ mem_univ (Spindle.branch ⟨1 / 2, by norm_num, by norm_num⟩ n)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hz.cauchySeq 1 one_pos
  have hd := hN N le_rfl (N + 1) (Nat.le_succ N)
  norm_num [Function.comp_apply, dist, spindleDist, (hφ (Nat.lt_succ_self N)).ne] at hd
private lemma midpoint_seg_ne {n m : ℕ} (hnm : n ≠ m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hts : t ≤ s) :
    ∃ w : Spindle, Metric.IsMetricMidpoint (spindleSeg n s) w (spindleSeg m t) := by
  have hd {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      dist (spindleSeg n a) (spindleSeg m b) = min (a + b) (2 - a - b) := by
    simpa [dist, hnm] using spindleDist_seg n m ha hb
  rcases le_or_gt (s + t) 1 with hsum | hsum
  · have hu : (s - t) / 2 ∈ Icc 0 1 := ⟨by linarith, by linarith [hs.2, ht.1]⟩
    refine ⟨spindleSeg n ((s - t) / 2), Metric.isMetricMidpoint_iff.2 ?_⟩
    rw [dist_spindleSeg_eq n hs hu, hd hu ht, hd hs ht, abs_of_nonneg (by linarith [ht.1]),
      min_eq_left (by linarith), min_eq_left (by linarith)]; constructor <;> ring
  · have hu : 1 - (s - t) / 2 ∈ Icc 0 1 := ⟨by linarith [hs.2, ht.1], by linarith⟩
    refine ⟨spindleSeg m (1 - (s - t) / 2), Metric.isMetricMidpoint_iff.2 ?_⟩
    rw [hd hs hu, dist_spindleSeg_eq m hu ht, hd hs ht, abs_of_nonneg (by linarith [hs.2]),
      min_eq_right (by linarith), min_eq_right (by linarith)]; constructor <;> ring
/-- `Spindle` is a geodesic metric space. -/
instance instIsGeodesicSpaceSpindle : TauCeti.IsGeodesicSpace Spindle := by
  refine TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint.2 fun z₁ z₂ ↦ ?_
  rw [← seg_brIdx_coord z₁, ← seg_brIdx_coord z₂]
  have hs := spindleCoord_mem_Icc z₁; have ht := spindleCoord_mem_Icc z₂
  generalize brIdx z₁ = n, brIdx z₂ = m, spindleCoord z₁ = s, spindleCoord z₂ = t at hs ht ⊢
  by_cases hnm : n = m
  · subst hnm; refine ⟨spindleSeg n ((s + t) / 2), Metric.isMetricMidpoint_iff.2 ?_⟩
    have hm : (s + t) / 2 ∈ Icc 0 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    rw [dist_spindleSeg_eq n hs hm, dist_spindleSeg_eq n hm ht, dist_spindleSeg_eq n hs ht,
      show s - (s + t) / 2 = (s - t) / 2 by ring, show (s + t) / 2 - t = (s - t) / 2 by ring,
      abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; exact ⟨rfl, rfl⟩
  rcases le_total t s with hts | hst; · exact midpoint_seg_ne hnm hs ht hts
  obtain ⟨w, hw⟩ := midpoint_seg_ne (Ne.symm hnm) ht hs hst; exact ⟨w, hw.symm⟩
/-- `Spindle` is a length metric space. -/
instance instIsLengthSpaceSpindle : TauCeti.IsLengthSpace Spindle := by infer_instance
/-- Cosine-polynomial bump vanishing to order `2` at integers and integrating to `3 / 2` per
period. -/
private noncomputable def spindleBump (u : ℝ) : ℝ :=
  3 / 2 - Real.cos (2 * π * u) - (1 / 2) * Real.cos (4 * π * u)
private lemma spindleBump_mem_Icc (u : ℝ) : spindleBump u ∈ Icc (0 : ℝ) (9 / 4) := by
  have hc1 := Real.neg_one_le_cos (2 * π * u); have hc2 := Real.cos_le_one (2 * π * u)
  dsimp [spindleBump]; rw [show 4 * π * u = 2 * (2 * π * u) by ring, Real.cos_two_mul]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (Real.cos (2 * π * u) + 1 / 2)]⟩
private lemma spindleBump_intCast (k : ℤ) : spindleBump k = 0 := by
  dsimp [spindleBump]; rw [show 2 * π * (k : ℝ) = (k : ℤ) * (2 * π) by ring,
    Real.cos_int_mul_two_pi, show 4 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Real.cos_int_mul_two_pi]; norm_num
private lemma integral_spindleBump_nat (m : ℕ) :
    (∫ u in (0 : ℝ)..(m : ℝ), spindleBump u) = (m : ℝ) * (3 / 2) := by
  have hcos (k : ℕ) (hk : k ≠ 0) : (∫ u in (0 : ℝ)..(m : ℝ), Real.cos ((k : ℝ) * π * u)) = 0 := by
    rw [integral_comp_mul_left Real.cos (mul_ne_zero (Nat.cast_ne_zero.2 hk) Real.pi_ne_zero),
      mul_zero, integral_cos, Real.sin_zero, sub_zero, show (k : ℝ) * π * (m : ℝ) =
        ((k * m : ℕ) : ℤ) * π by push_cast; ring, Real.sin_int_mul_pi, smul_zero]
  have hc (k : ℕ) : IntervalIntegrable (fun u : ℝ ↦ Real.cos ((k : ℝ) * π * u))
      MeasureTheory.volume 0 m := (by fun_prop : Continuous _).intervalIntegrable 0 m
  dsimp only [spindleBump]
  rw [integral_sub (intervalIntegrable_const.sub (by simpa using hc 2))
      ((by simpa using hc 4 : IntervalIntegrable _ _ _ _).const_mul (1 / 2)),
    integral_sub intervalIntegrable_const (by simpa using hc 2), integral_const, sub_zero,
    smul_eq_mul, integral_const_mul, show (∫ u in (0 : ℝ)..(m : ℝ), Real.cos (2 * π * u)) = 0 by
      simpa using hcos 2 (by decide), show (∫ u in (0 : ℝ)..(m : ℝ), Real.cos (4 * π * u)) = 0 by
      simpa using hcos 4 (by decide)]; ring
private noncomputable def bumpTerm (n : ℕ) (t : ℝ) : ℝ :=
  spindleBump (3 * ((n : ℝ) + 1) * (max (1 / 3) (min (2 / 3) t) - 1 / 3))
private lemma bumpTerm_of_le (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 3) : bumpTerm n t = 0 := by
  dsimp [bumpTerm]; rw [min_eq_right (ht.trans (by norm_num)), max_eq_left ht, sub_self, mul_zero]
  simpa using spindleBump_intCast 0
private lemma bumpTerm_of_ge (n : ℕ) {t : ℝ} (ht : 2 / 3 ≤ t) : bumpTerm n t = 0 := by
  dsimp [bumpTerm]; rw [min_eq_left ht, max_eq_right (by norm_num), show 3 * ((n : ℝ) + 1) *
    (2 / 3 - 1 / 3) = Int.cast (n + 1) by push_cast; ring, spindleBump_intCast]
/-- Continuous bounded potential on `Spindle` oscillating with frequency `3 (n + 1)` on
`[1 / 3, 2 / 3]` along branch `n`. -/
noncomputable def spindlePotential : Spindle → ℝ
  | .zero => 0 | .one => 1 | .branch x n => x.1 + bumpTerm n x.1
theorem spindlePotential_def (z : Spindle) : spindlePotential z = match z with
    | .zero => 0 | .one => 1 | .branch x n => x.1 +
        (3 / 2 - Real.cos (2 * π * (3 * ((n : ℝ) + 1) * (max (1 / 3) (min (2 / 3) x.1) - 1 / 3))) -
          (1 / 2) * Real.cos (4 * π *
            (3 * ((n : ℝ) + 1) * (max (1 / 3) (min (2 / 3) x.1) - 1 / 3)))) := by rfl
@[simp] theorem spindlePotential_zero : spindlePotential .zero = 0 := by rfl
@[simp] theorem spindlePotential_one : spindlePotential .one = 1 := by rfl
private lemma pot_seg (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spindlePotential (spindleSeg n t) = t + bumpTerm n t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [bumpTerm_of_le n (t := 0) (by norm_num)]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp [bumpTerm_of_ge n (t := 1) (by norm_num)]
  rw [spindleSeg_of_mem_Ioo n ⟨ht0, ht1⟩]; rfl
theorem spindlePotential_branch_outside_Icc (x : Ioo (0 : ℝ) 1) (n : ℕ)
    (hx : x.1 ∉ Icc (1 / 3 : ℝ) (2 / 3)) : spindlePotential (.branch x n) = x.1 := by
  change x.1 + bumpTerm n x.1 = x.1; rcases lt_or_ge x.1 (1 / 3) with h1 | h1
  · rw [bumpTerm_of_le n h1.le, add_zero]
  rw [bumpTerm_of_ge n (lt_of_not_ge fun h2 ↦ hx ⟨h1, h2⟩).le, add_zero]
theorem spindlePotential_eq_spindleCoord_of_lt {z : Spindle} (hz : spindleCoord z < 1 / 3) :
    spindlePotential z = spindleCoord z := by cases z with
  | zero => rfl | one => norm_num at hz | branch x n =>
    exact spindlePotential_branch_outside_Icc x n fun h ↦ not_le_of_gt hz h.1
theorem spindlePotential_eq_spindleCoord_of_gt {z : Spindle} (hz : 2 / 3 < spindleCoord z) :
    spindlePotential z = spindleCoord z := by cases z with
  | zero => norm_num at hz | one => rfl | branch x n =>
    exact spindlePotential_branch_outside_Icc x n fun h ↦ not_lt_of_ge h.2 hz
theorem continuous_spindlePotential : Continuous spindlePotential := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_; have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  cases z₀ with
  | zero => exact (lipschitzWith_spindleCoord.continuous.tendsto .zero).congr'
              (by filter_upwards [Metric.ball_mem_nhds Spindle.zero h13] with z hz
                  exact (spindlePotential_eq_spindleCoord_of_lt (by simpa using hz)).symm)
  | one => refine (lipschitzWith_spindleCoord.continuous.tendsto .one).congr' ?_
           filter_upwards [Metric.ball_mem_nhds Spindle.one h13] with z hz
           rw [Metric.mem_ball, dist_spindle_one_right] at hz
           exact (spindlePotential_eq_spindleCoord_of_gt (by linarith)).symm
  | branch x₀ n₀ =>
    have hb : Continuous (bumpTerm n₀) := by unfold bumpTerm spindleBump; fun_prop
    exact ((continuous_id.add hb).comp lipschitzWith_spindleCoord.continuous).continuousAt.congr
      (by filter_upwards [Metric.ball_mem_nhds _ (lt_min x₀.2.1 (sub_pos.2 x₀.2.2))] with w hw
          obtain ⟨hw_eq, hw_Ioo⟩ := eq_seg_of_dist_lt hw
          simpa [← hw_eq] using (pot_seg n₀ ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩).symm)
theorem spindleCoord_le_spindlePotential (z : Spindle) : spindleCoord z ≤ spindlePotential z := by
  cases z with
  | zero => rfl | one => rfl | branch _ _ => exact le_add_of_nonneg_right (spindleBump_mem_Icc _).1
theorem dist_zero_le_spindlePotential (z : Spindle) : dist .zero z ≤ spindlePotential z :=
  (dist_spindle_zero_left z).trans_le (spindleCoord_le_spindlePotential z)
theorem spindlePotential_bounds (z : Spindle) :
    0 ≤ spindlePotential z ∧ spindlePotential z ≤ 3 := by
  refine ⟨(spindleCoord_mem_Icc z).1.trans (spindleCoord_le_spindlePotential z), ?_⟩
  cases z with | zero => norm_num | one => norm_num | branch x n =>
    rcases le_or_gt x.1 (2 / 3) with h | h
    · exact (add_le_add h (spindleBump_mem_Icc _).2).trans (by norm_num)
    · rw [spindlePotential_branch_outside_Icc x n fun m ↦ not_lt_of_ge m.2 h]; linarith [x.2.2]
@[simp] theorem spindlePotential_eq_zero_iff {z : Spindle} : spindlePotential z = 0 ↔ z = .zero :=
  ⟨fun h ↦ dist_eq_zero.1 (le_antisymm (dist_comm z .zero ▸
    (dist_zero_le_spindlePotential z).trans_eq h) dist_nonneg), fun h ↦ h ▸ spindlePotential_zero⟩
theorem integral_spindlePotential_spindleSeg (n : ℕ) :
    (∫ t in (0 : ℝ)..1, spindlePotential (spindleSeg n t)) = 1 := by
  have hb : Continuous (bumpTerm n) := by unfold bumpTerm spindleBump; fun_prop
  let c : ℝ := 3 * ((n : ℝ) + 1); have hc : 0 < c := by positivity
  rw [integral_congr (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ pot_seg n ht),
    integral_add (f := fun t ↦ t) (continuous_id.intervalIntegrable 0 1)
      (hb.intervalIntegrable 0 1), integral_id]
  have hz {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, bumpTerm n t = 0) :
      (∫ t in a..b, bumpTerm n t) = 0 :=
    (integral_congr (by rw [uIcc_of_le hab]; exact h)).trans integral_zero
  have h1 : (∫ t in (1 / 3 : ℝ)..(2 / 3), bumpTerm n t) = 1 / 2 := by
    rw [integral_congr (g := fun t ↦ spindleBump (c * t - ((n : ℝ) + 1))) (by
          rw [uIcc_of_le (by norm_num)]; exact fun t ht ↦ by
            dsimp [bumpTerm, c]; rw [min_eq_right ht.2, max_eq_right ht.1]; congr 1; ring),
      integral_comp_mul_sub spindleBump hc.ne' ((n : ℝ) + 1),
      show c * (1 / 3) - ((n : ℝ) + 1) = 0 by dsimp [c]; ring,
      show c * (2 / 3) - ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by dsimp [c]; push_cast; ring,
      integral_spindleBump_nat (n + 1), smul_eq_mul]; dsimp [c]; push_cast; field_simp [hc.ne']
  rw [← integral_add_adjacent_intervals (hb.intervalIntegrable 0 (2 / 3))
    (hb.intervalIntegrable (2 / 3) 1), ← integral_add_adjacent_intervals
    (hb.intervalIntegrable 0 (1 / 3)) (hb.intervalIntegrable (1 / 3) (2 / 3)),
    hz (by norm_num) (fun _ ht ↦ bumpTerm_of_le n ht.2), h1,
    hz (by norm_num) (fun _ ht ↦ bumpTerm_of_ge n ht.1)]; norm_num
private lemma pot_grid (n j : ℕ) (hj : j ≤ 3 * (n + 1)) :
    spindlePotential (spindleSeg n ((j : ℝ) / (3 * ((n : ℝ) + 1)))) =
      (j : ℝ) / (3 * ((n : ℝ) + 1)) := by
  let N : ℕ := 3 * (n + 1); have hN : (0 : ℝ) < N := by positivity
  have hc : (N : ℝ) = 3 * ((n : ℝ) + 1) := by dsimp [N]; push_cast; ring
  let t : ℝ := (j : ℝ) / N
  rw [← hc, pot_seg n ⟨by positivity, (div_le_one hN).2 (by exact_mod_cast hj)⟩]
  rcases le_or_gt t (1 / 3) with h1 | h1; · rw [bumpTerm_of_le n h1, add_zero]
  rcases le_or_gt (2 / 3) t with h2 | h2; · rw [bumpTerm_of_ge n h2, add_zero]
  dsimp [bumpTerm]; rw [min_eq_right h2.le, max_eq_right h1.le, show 3 * ((n : ℝ) + 1) *
    (t - 1 / 3) = Int.cast ((j : ℤ) - (n + 1)) by
      dsimp [t]; rw [← hc, mul_sub, mul_div_cancel₀ _ hN.ne', hc]; push_cast; ring,
    spindleBump_intCast, add_zero]
/-- Branch contact set along branch `n` where `spindlePotential` equals `spindleCoord`. -/
def spindleNet (n : ℕ) : Set Spindle :=
  {z | ∃ x : Ioo (0 : ℝ) 1, z = .branch x n ∧ spindlePotential z = x.1}
theorem isNet_spindleNet (n : ℕ) {w : Spindle} (hw : w ∈ spindleSeg n '' Icc (0 : ℝ) 1) :
    ∃ z ∈ spindleNet n, dist w z < 1 / ((n : ℝ) + 1) := by
  obtain ⟨t, ht, rfl⟩ := hw; let N : ℕ := 3 * (n + 1); have hN : (0 : ℝ) < N := by positivity
  have hc : (N : ℝ) = 3 * ((n : ℝ) + 1) := by dsimp [N]; push_cast; ring
  let f := Nat.floor (t * N); let j := min (max 1 f) (N - 1)
  have hs : (j : ℝ) / N ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast (le_min (le_max_left 1 f) (by omega) : 1 ≤ j)) hN,
      (div_lt_one hN).2 (by exact_mod_cast Nat.lt_of_le_of_lt (min_le_right _ _) (by omega))⟩
  refine ⟨.branch ⟨(j : ℝ) / N, hs⟩ n, ⟨⟨_, hs⟩, rfl, by
    rw [← spindleSeg_of_mem_Ioo n hs]; simpa [hc] using pot_grid n j (by omega)⟩, ?_⟩
  rw [← spindleSeg_of_mem_Ioo n hs, dist_spindleSeg_eq n ht ⟨hs.1.le, hs.2.le⟩,
    show t - (j : ℝ) / N = (t * N - j) / N by field_simp [hN.ne'], abs_div, abs_of_pos hN]
  refine ((div_le_div_iff_of_pos_right hN).2 ?_).trans_lt (one_div_lt_one_div_of_lt
    (by positivity) (by rw [hc]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hf1 : (f : ℝ) ≤ t * N := Nat.floor_le (mul_nonneg ht.1 hN.le)
  have hf2 : t * N < (f : ℝ) + 1 := Nat.lt_floor_add_one (t * N); by_cases hf0 : f = 0
  · rw [show j = 1 by simp [j, hf0]; omega, Nat.cast_one, abs_le]; simp [hf0] at hf2
    exact ⟨by nlinarith [ht.1, hN], by linarith⟩
  by_cases hfn : f ≤ N - 1; · rw [show j = f by simp [j, show 1 ≤ f by omega, hfn],
      abs_of_nonneg (by linarith)]; linarith
  have hfN : (f : ℝ) = N := congrArg Nat.cast
    (le_antisymm (Nat.floor_le_of_le (by exact_mod_cast by nlinarith [ht.2, hN])) (by omega))
  rw [show j = N - 1 by dsimp [j]; omega, Nat.cast_sub (by omega), Nat.cast_one, abs_le]
  exact ⟨by nlinarith [hf1, hfN], by nlinarith [ht.2, hN, hfN]⟩
theorem not_uniformContinuous_spindlePotential : ¬ UniformContinuous spindlePotential := by
  intro huc; obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.1 huc 1 one_pos
  let n : ℕ := Nat.floor (1 / δ) + 1; let h : ℝ := 1 / (6 * ((n : ℝ) + 1))
  have hh_δ : h < δ := by
    have hn : 1 / δ < (n : ℝ) := by dsimp [n]; exact_mod_cast Nat.lt_floor_add_one (1 / δ)
    dsimp [h]; rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hδ_pos).1 hn]
  have hh12 : h ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num)
    (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊1 / δ⌋₊])
  let x : Ioo (0 : ℝ) 1 := ⟨1 / 3 + h, by positivity, by linarith⟩
  have hx : spindlePotential (.branch x n) = 1 / 3 + h + 2 := by
    dsimp [spindlePotential, bumpTerm, x, spindleBump]
    rw [min_eq_right (by linarith [hh12]), max_eq_right (by linarith [show 0 < h by positivity]),
      show 3 * ((n : ℝ) + 1) * (1 / 3 + h - 1 / 3) = 1 / 2 by
        dsimp [h]; field_simp [(show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne']; ring,
      show 2 * π * (1 / 2 : ℝ) = π by ring, show 4 * π * (1 / 2 : ℝ) = 2 * π by ring,
      Real.cos_pi, Real.cos_two_pi]; norm_num
  have hlt := hδ (show dist (Spindle.branch x n)
      (Spindle.branch ⟨1 / 3, by norm_num, by norm_num⟩ n) < δ by
    simp [dist, spindleDist, x, abs_of_pos (by positivity : 0 < h), hh_δ])
  rw [Real.dist_eq, hx, show spindlePotential (.branch ⟨1 / 3, by norm_num, by norm_num⟩ n) = 1 / 3
    by change 1 / 3 + bumpTerm n (1 / 3) = 1 / 3; rw [bumpTerm_of_le n le_rfl, add_zero]] at hlt
  linarith [le_abs_self ((1 / 3 + h + 2) - 1 / 3), show (0 : ℝ) < h by positivity]
/-- Uniqueness of `localEikonalValue spindlePotential` among continuous nonnegative solutions. -/
theorem existsUnique_continuous_nonneg_isLocalEikonalSolution_spindle : ∃! W : Spindle → ℝ,
    Continuous W ∧ (∀ z, 0 ≤ W z) ∧ IsLocalEikonalSolution spindlePotential W :=
  have hℓ : ∀ z, 0 ≤ spindlePotential z := fun z ↦ (spindlePotential_bounds z).1
  ⟨localEikonalValue spindlePotential, ⟨continuous_localEikonalValue continuous_spindlePotential hℓ
    ⟨.zero, rfl⟩, localEikonalValue_nonneg hℓ ⟨.zero, rfl⟩,
    isLocalEikonalSolution_localEikonalValue continuous_spindlePotential hℓ ⟨.zero, rfl⟩⟩,
    fun _ ⟨hWc, hWn, hWs⟩ ↦ eq_localEikonalValue_of_continuous_isLocalEikonalSolution
      continuous_spindlePotential hℓ ⟨.zero, rfl⟩ hWc hWn hWs fun z hz ↦ ⟨id, strictMono_id, .zero,
      rfl, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ dist_comm (z k) _ ▸ dist_zero_le_spindlePotential (z k)) hz⟩⟩
private lemma cont_pot_seg (n : ℕ) : Continuous fun u ↦ spindlePotential (spindleSeg n u) :=
  continuous_spindlePotential.comp (lipschitzWith_spindleSeg n).continuous
private noncomputable def antideriv (z : Spindle) : ℝ :=
  ∫ u in (0 : ℝ)..(spindleCoord z), spindlePotential (spindleSeg (brIdx z) u)
private lemma antideriv_seg (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    antideriv (spindleSeg n t) = ∫ u in (0 : ℝ)..t, spindlePotential (spindleSeg n u) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [antideriv]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [antideriv, integral_spindlePotential_spindleSeg]
  rw [spindleSeg_of_mem_Ioo n ⟨ht0, ht1⟩]; rfl
private lemma antideriv_eq_of_lt {z : Spindle} (hz : spindleCoord z ≤ 1 / 3) :
    antideriv z = (spindleCoord z) ^ 2 / 2 := by
  have hr := spindleCoord_mem_Icc z
  rw [antideriv, (integral_congr fun u hu ↦ by
    rw [uIcc_of_le hr.1] at hu
    rw [pot_seg _ ⟨hu.1, hu.2.trans hr.2⟩, bumpTerm_of_le _ (hu.2.trans hz), add_zero] :
      (∫ u in (0 : ℝ)..(spindleCoord z), spindlePotential (spindleSeg (brIdx z) u)) =
        ∫ u in (0 : ℝ)..(spindleCoord z), u), integral_id]; ring
private lemma antideriv_eq_of_gt {z : Spindle} (hz : 2 / 3 ≤ spindleCoord z) :
    antideriv z = (1 + (spindleCoord z) ^ 2) / 2 := by
  have hr := spindleCoord_mem_Icc z; set r := spindleCoord z; set m := brIdx z
  have htot := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((cont_pot_seg m).intervalIntegrable 0 r) ((cont_pot_seg m).intervalIntegrable r 1)
  have hr1 : (∫ u in r..1, spindlePotential (spindleSeg m u)) = (1 - r ^ 2) / 2 := by
    rw [(integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr.2] at hu
      rw [pot_seg m ⟨hr.1.trans hu.1, hu.2⟩, bumpTerm_of_ge m (hz.trans hu.1), add_zero] :
        (∫ u in r..1, spindlePotential (spindleSeg m u)) = ∫ u in r..1, u), integral_id]; ring
  rw [integral_spindlePotential_spindleSeg m, hr1] at htot
  change (∫ u in (0 : ℝ)..r, _) = _; linarith
private lemma antideriv_sub_le (n : ℕ) {a b M : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hle : ∀ u ∈ Icc b a, spindlePotential (spindleSeg n u) ≤ M) :
    antideriv (spindleSeg n a) - antideriv (spindleSeg n b) ≤ M * |a - b| := by
  let f : ℝ → ℝ := fun u ↦ spindlePotential (spindleSeg n u)
  have hint : (∫ u in (0 : ℝ)..b, f u) + ∫ u in b..a, f u = ∫ u in (0 : ℝ)..a, f u :=
    integral_add_adjacent_intervals ((cont_pot_seg n).intervalIntegrable 0 b)
      ((cont_pot_seg n).intervalIntegrable b a)
  rw [antideriv_seg n ha, antideriv_seg n hb,
    show (∫ u in (0 : ℝ)..a, f u) - (∫ u in (0 : ℝ)..b, f u) = ∫ u in b..a, f u by linarith]
  rcases le_total a b with hab | hba'
  · have h0 : 0 ≤ ∫ u in a..b, f u :=
      integral_nonneg hab fun u _ ↦ (spindlePotential_bounds (spindleSeg n u)).1
    rw [integral_symm]; linarith [mul_nonneg hM (abs_nonneg (a - b))]
  rw [abs_of_nonneg (sub_nonneg.2 hba')]
  exact (integral_mono_on hba' ((cont_pot_seg n).intervalIntegrable b a)
    intervalIntegrable_const hle).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
private lemma continuous_antideriv : Continuous antideriv := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_; have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  cases z₀ with
  | zero => refine ((lipschitzWith_spindleCoord.continuous.pow 2).div_const 2).continuousAt.congr
              (by filter_upwards [Metric.ball_mem_nhds Spindle.zero h13] with z hz
                  exact (antideriv_eq_of_lt (by simpa using (Metric.mem_ball.1 hz).le)).symm)
  | one => refine ((continuous_const (y := (1 : ℝ))).add
             (lipschitzWith_spindleCoord.continuous.pow 2) |>.div_const 2).continuousAt.congr ?_
           filter_upwards [Metric.ball_mem_nhds Spindle.one h13] with z hz
           rw [Metric.mem_ball, dist_spindle_one_right] at hz
           exact (antideriv_eq_of_gt (by linarith)).symm
  | branch x₀ n₀ =>
    have hprim := uIcc_of_le (zero_le_one' ℝ) ▸ continuousOn_primitive_interval'
      (μ := MeasureTheory.volume) ((cont_pot_seg n₀).intervalIntegrable 0 1) left_mem_uIcc
    refine (hprim.comp_continuous lipschitzWith_spindleCoord.continuous
      spindleCoord_mem_Icc).continuousAt.congr ?_
    filter_upwards [Metric.ball_mem_nhds _ (lt_min x₀.2.1 (sub_pos.2 x₀.2.2))] with w hw
    obtain ⟨hw_eq, hw_Ioo⟩ := eq_seg_of_dist_lt hw
    simpa [← hw_eq] using (antideriv_seg n₀ ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩).symm
private lemma slope_antideriv_le (z : Spindle) :
    TauCeti.descendingSlope (fun w ↦ (antideriv w : EReal)) z ≤
      ENNReal.ofReal (spindlePotential z) := by
  have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  cases z with
  | zero => refine (IsLocalMin.descendingSlope_eq_zero ?_).trans_le bot_le
            filter_upwards [Metric.ball_mem_nhds Spindle.zero h13] with w hw
            rw [show antideriv .zero = 0 by simp [antideriv], EReal.coe_le_coe_iff,
              antideriv_eq_of_lt (by simpa using (Metric.mem_ball.1 hw).le)]; positivity
  | one => refine TauCeti.descendingSlope_le_of_eventually_le ?_
           filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds Spindle.one h13)] with w hw
           rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, spindlePotential_one,
             ← ENNReal.ofReal_mul zero_le_one]; refine ENNReal.ofReal_le_ofReal ?_
           rw [Metric.mem_ball, dist_spindle_one_right] at hw
           rw [show antideriv .one = 1 from integral_spindlePotential_spindleSeg 0,
             antideriv_eq_of_gt (z := w) (by linarith), dist_comm, dist_spindle_one_right]
           nlinarith [(spindleCoord_mem_Icc w).2]
  | branch x₀ n₀ =>
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (spindlePotential_bounds (.branch x₀ n₀)).1 ε.coe_nonneg]
    have hε_pos : (0 : ℝ) < ε := ε.coe_pos.2 hε; obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousAt_iff.1 ((cont_pot_seg n₀).continuousAt (x := x₀.1)) ε hε_pos
    refine TauCeti.descendingSlope_le_of_eventually_le ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (Spindle.branch x₀ n₀)
      (lt_min (lt_min x₀.2.1 (sub_pos.2 x₀.2.2)) hδ₁_pos))] with w hw
    obtain ⟨hw_eq, hw_Ioo⟩ := eq_seg_of_dist_lt ((Metric.mem_ball.1 hw).trans_le (min_le_left _ _))
    have hdzw : dist (Spindle.branch x₀ n₀) w = |x₀.1 - spindleCoord w| := by
      conv_lhs => rw [hw_eq, ← spindleSeg_of_mem_Ioo n₀ x₀.2]
      exact dist_spindleSeg_eq n₀ ⟨x₀.2.1.le, x₀.2.2.le⟩ ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul
      (add_nonneg (spindlePotential_bounds _).1 hε_pos.le)]; refine ENNReal.ofReal_le_ofReal ?_
    rw [hdzw]; conv_lhs => rw [hw_eq, ← spindleSeg_of_mem_Ioo n₀ x₀.2]
    refine antideriv_sub_le n₀ ⟨x₀.2.1.le, x₀.2.2.le⟩ ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩
      (add_nonneg (spindlePotential_bounds _).1 hε_pos.le) fun u hu ↦ ?_
    have hgu := (abs_lt.1 (by simpa [Real.dist_eq] using hδ₁ (show dist u x₀.1 < δ₁ by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.2), neg_sub]
      linarith [le_abs_self (x₀.1 - spindleCoord w), hu.1, show |x₀.1 - spindleCoord w| < δ₁ from
        hdzw ▸ dist_comm w _ ▸ (Metric.mem_ball.1 hw).trans_le (min_le_right _ _)]))).2
    rw [spindleSeg_of_mem_Ioo n₀ x₀.2] at hgu; linarith
private lemma localEikonalValue_eq_antideriv (z : Spindle) :
    localEikonalValue spindlePotential z = antideriv z := by
  have hℓ : ∀ w, 0 ≤ spindlePotential w := fun w ↦ (spindlePotential_bounds w).1
  refine le_antisymm ?_ (le_localEikonalValue_of_continuous_descendingSlope_le
    continuous_spindlePotential hℓ ⟨.zero, spindlePotential_zero⟩ continuous_antideriv
    slope_antideriv_le (fun w hw ↦ by rw [spindlePotential_eq_zero_iff.1 hw]; simp [antideriv]) z)
  set r := spindleCoord z; set n := brIdx z; have hr := spindleCoord_mem_Icc z
  have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ spindleSeg n (r - t)) (Icc 0 r) :=
    LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ by
      have hd := (lipschitzWith_spindleSeg n).dist_le_mul (r - s) (r - t)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, show (r - s) - (r - t) = -(s - t) by ring,
        abs_neg] at hd; simpa [Real.dist_eq] using hd
  have hsub := integral_comp_sub_left (a := 0) (b := r) (spindlePotential ∘ spindleSeg n) r
  simp only [Function.comp_def, sub_self, sub_zero] at hsub
  exact (localEikonalValue_le_integral hℓ (p := (r, fun t ↦ spindleSeg n (r - t)))
    (admissibleLipCurve_iff.2 ⟨hr.1, hlip, by simp [r, n, seg_brIdx_coord], by simp⟩)).trans_eq hsub
theorem localEikonalValue_spindlePotential_one : localEikonalValue spindlePotential .one = 1 :=
  (localEikonalValue_eq_antideriv .one).trans (integral_spindlePotential_spindleSeg 0)
/-- Discontinuous nonnegative LSC solution of `IsLocalEikonalSolution spindlePotential`. -/
theorem exists_discontinuous_nonneg_isLocalEikonalSolution_spindle :
    ∃ W : Spindle → ℝ, LowerSemicontinuous W ∧ ¬ Continuous W ∧ (∀ z, 0 ≤ W z) ∧
      IsLocalEikonalSolution spindlePotential W ∧ W ≠ localEikonalValue spindlePotential := by
  have hℓ : ∀ z, 0 ≤ spindlePotential z := fun z ↦ (spindlePotential_bounds z).1
  let V := localEikonalValue spindlePotential; let U : Set Spindle := {z | 1 / 6 < spindleCoord z}
  have hVc := continuous_localEikonalValue continuous_spindlePotential hℓ ⟨.zero, rfl⟩
  have hV0 := localEikonalValue_nonneg hℓ ⟨.zero, rfl⟩
  have hVs := isLocalEikonalSolution_localEikonalValue continuous_spindlePotential hℓ ⟨.zero, rfl⟩
  have hU : IsOpen U := isOpen_lt continuous_const lipschitzWith_spindleCoord.continuous
  let W : Spindle → ℝ := fun z ↦ V z + U.indicator 1 z
  have hWn (z) : 0 ≤ W z := add_nonneg (hV0 z) (indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  have hW_ne : W ≠ V := fun h ↦ by
    simpa [W, indicator_of_mem (show .one ∈ U by simp [U]; norm_num)] using congrFun h .one
  have hWs : IsLocalEikonalSolution spindlePotential W := isLocalEikonalSolution_iff.2 ⟨fun z ↦ by
    rw [TauCeti.descendingSlope_coe, ← (isLocalEikonalSolution_iff.1 hVs).1 z,
      TauCeti.descendingSlope_coe]; refine Filter.limsup_congr ?_; by_cases hz : z ∈ U
    · filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz)] with y hy
      simp [W, V, indicator_of_mem hz, indicator_of_mem hy]
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 6))]
        with y hy; by_cases hyU : y ∈ U
      · have hz_le : spindleCoord z ≤ 1 / 6 := not_lt.1 (by simpa [U] using hz)
        have hle : V z ≤ V y := by
          have hd := lipschitzWith_spindleCoord.dist_le_mul y z
          rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
          dsimp only [V]; rw [localEikonalValue_eq_antideriv, localEikonalValue_eq_antideriv,
            antideriv_eq_of_lt (hz_le.trans (by norm_num)), antideriv_eq_of_lt
              (by linarith [le_abs_self (spindleCoord y - spindleCoord z), Metric.mem_ball.1 hy])]
          nlinarith [(spindleCoord_mem_Icc z).1, hz_le, show (1 / 6 : ℝ) < _ from hyU]
        rw [show W z - W y = V z - (V y + 1) by simp [W, indicator_of_notMem hz,
            indicator_of_mem hyU], ENNReal.ofReal_of_nonpos (by linarith),
          ENNReal.ofReal_of_nonpos (sub_nonpos.2 hle)]
      · simp [W, V, indicator_of_notMem hz, indicator_of_notMem hyU], fun z hz ↦ by
    rw [spindlePotential_eq_zero_iff.1 hz]
    simp [W, V, (isLocalEikonalSolution_iff.1 hVs).2 .zero rfl, U]⟩
  exact ⟨W, hVc.lowerSemicontinuous.add (hU.lowerSemicontinuous_indicator zero_le_one), fun hWc ↦
    hW_ne (existsUnique_continuous_nonneg_isLocalEikonalSolution_spindle.unique
      ⟨hWc, hWn, hWs⟩ ⟨hVc, hV0, hVs⟩), hWn, hWs, hW_ne⟩
/-- Pointwise `R → 0⁺` supremum `⨆ R > 0, semiglobalApprox R spindlePotential z` on `Spindle`. -/
noncomputable def spindleV0 (z : Spindle) : ℝ :=
  ⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 spindlePotential z
theorem spindleV0_def (z : Spindle) :
    spindleV0 z = ⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 spindlePotential z := by rfl
private lemma sq_coord_le_chain_sum : ∀ (k : ℕ) (q : ℕ → Spindle), q k = .zero →
    (spindleCoord (q 0)) ^ 2 / 2 ≤
      ∑ i ∈ Finset.range k, spindlePotential (q i) * dist (q i) (q (i + 1))
  | 0, q, hk => by rw [hk]; simp
  | k + 1, q, hk => by
    have ih := sq_coord_le_chain_sum k (fun j ↦ q (j + 1)) hk
    have ⟨a₀, _⟩ := spindleCoord_mem_Icc (q 0)
    have hd : |spindleCoord (q 0) - spindleCoord (q 1)| ≤ dist (q 0) (q 1) := by
      simpa [Real.dist_eq] using lipschitzWith_spindleCoord.dist_le_mul (q 0) (q 1)
    have hp := spindleCoord_le_spindlePotential (q 0); rw [Finset.sum_range_succ']
    rcases le_total (spindleCoord (q 1)) (spindleCoord (q 0)) with h | h
    · have := (by nlinarith : (spindleCoord (q 0)) ^ 2 / 2 - (spindleCoord (q 1)) ^ 2 / 2 ≤
        spindleCoord (q 0) * (spindleCoord (q 0) - spindleCoord (q 1))).trans
        (mul_le_mul hp ((le_abs_self _).trans hd) (sub_nonneg.2 h) (a₀.trans hp)); linarith
    have := (by nlinarith : (spindleCoord (q 0)) ^ 2 / 2 - (spindleCoord (q 1)) ^ 2 / 2 ≤ 0).trans
      (mul_nonneg (a₀.trans hp) (dist_nonneg : 0 ≤ dist (q 0) (q 1))); linarith
theorem semiglobalApprox_spindlePotential_one {R : ℝ} (hR : 0 < R) :
    semiglobalApprox R spindlePotential .one = 1 / 2 := by
  have hℓ : ∀ z, 0 ≤ spindlePotential z := fun z ↦ (spindlePotential_bounds z).1
  have : PathConnectedSpace Spindle := TauCeti.IsLengthSpace.pathConnectedSpace
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) ?_
  · let rMin := min R ε; have hrMin_pos : 0 < rMin := lt_min hR hε
    let n : ℕ := Nat.floor (1 / rMin) + 1; let N : ℕ := 3 * (n + 1)
    have hN_pos : (0 : ℝ) < N := by positivity
    have hcast : (N : ℝ) = 3 * ((n : ℝ) + 1) := by dsimp [N]; push_cast; ring
    have hinv_lt : 1 / (N : ℝ) < rMin := (one_div_lt hrMin_pos hN_pos).1 <|
      (show 1 / rMin < (n : ℝ) by dsimp [n]; exact_mod_cast Nat.lt_floor_add_one (1 / rMin)).trans
        (by rw [hcast]; linarith [Nat.cast_nonneg (α := ℝ) n])
    let q : ℕ → Spindle := fun i ↦ spindleSeg n (((N - i : ℕ) : ℝ) / (N : ℝ))
    have hstep_dist {i : ℕ} (hi : i < N) : dist (q i) (q (i + 1)) = 1 / (N : ℝ) := by
      have hsub (m : ℕ) : ((N - m : ℕ) : ℝ) / (N : ℝ) ∈ Icc 0 1 :=
        ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast Nat.sub_le N m)⟩
      rw [dist_spindleSeg_eq n (hsub i) (hsub (i + 1)), ← sub_div, Nat.cast_sub hi.le, Nat.cast_sub
        (Nat.succ_le_of_lt hi), show ((N : ℝ) - i - ((N : ℝ) - ((i + 1 : ℕ) : ℝ))) / N = 1 / N by
          push_cast; ring, abs_of_pos (by positivity)]
    have hchain : RStepChain R {y | spindlePotential y = 0} .one (N, q) :=
      rStepChain_iff.2 ⟨by simp [q], by simp [q],
        fun i hi ↦ (hstep_dist hi).trans_lt (hinv_lt.trans_le (min_le_left _ _))⟩
    have hterm (i : ℕ) (hi : i ∈ Finset.range N) :
        spindlePotential (q i) * dist (q i) (q (i + 1)) = ((N : ℝ) - (i : ℝ)) / ((N : ℝ) ^ 2) := by
      have hi_lt := Finset.mem_range.1 hi; rw [hstep_dist hi_lt, show spindlePotential (q i) = _
        from hcast ▸ pot_grid n (N - i) (by dsimp [N]; omega), Nat.cast_sub hi_lt.le]
      field_simp [hN_pos.ne']
    have hid (m : ℕ) : (∑ i ∈ Finset.range m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 :=
      Nat.rec (by simp) (fun d ih ↦ by rw [Finset.sum_range_succ, ih]; push_cast; ring) m
    have hsum : (∑ i ∈ Finset.range N, spindlePotential (q i) * dist (q i) (q (i + 1))) =
        1 / 2 + 1 / (2 * (N : ℝ)) := by
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hid N]; field_simp [hN_pos.ne']; ring
    linarith [semiglobalApprox_le_sum hℓ hchain, (one_div_lt_one_div_of_lt hN_pos
      (by linarith : (N : ℝ) < 2 * N)).trans (hinv_lt.trans_le (min_le_right _ _))]
  · obtain ⟨p₀, hp₀⟩ := exists_rStepChain_of_connectedSpace hR
      (Y := {y : Spindle | spindlePotential y = 0}) ⟨.zero, spindlePotential_zero⟩ .one
    rw [semiglobalApprox_def]; refine le_csInf ⟨_, p₀, hp₀, rfl⟩ ?_; rintro _ ⟨⟨k, q⟩, hp, rfl⟩
    rw [Set.mem_ofPred_eq, rStepChain_iff] at hp; dsimp at hp ⊢
    have hsq := sq_coord_le_chain_sum k q (spindlePotential_eq_zero_iff.1 hp.2.1)
    rw [hp.1, spindleCoord_one] at hsq; linarith
theorem spindleV0_one : spindleV0 .one = 1 / 2 := by
  have : Nonempty {R : ℝ // 0 < R} := ⟨⟨1, one_pos⟩⟩; rw [spindleV0_def]
  simp_rw [fun R : {R : ℝ // 0 < R} ↦ semiglobalApprox_spindlePotential_one R.2, ciSup_const]
theorem spindleV0_ne_localEikonalValue : spindleV0 ≠ localEikonalValue spindlePotential := fun h ↦
  by simpa [spindleV0_one, localEikonalValue_spindlePotential_one] using congrFun h .one
private lemma const_mul_le_chain_sum (q : ℕ → Spindle) {c : ℝ} {b : ℕ}
    (hc : ∀ i < b, c ≤ spindleCoord (q i)) : c * ∑ i ∈ Finset.range b, dist (q i) (q (i + 1)) ≤
      ∑ i ∈ Finset.range b, spindlePotential (q i) * dist (q i) (q (i + 1)) := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
    ((hc i (Finset.mem_range.1 hi)).trans (spindleCoord_le_spindlePotential _)) dist_nonneg
private lemma abs_coord_sub_le_sum_dist (q : ℕ → Spindle) (b : ℕ) :
    |spindleCoord (q 0) - spindleCoord (q b)| ≤ ∑ i ∈ Finset.range b, dist (q i) (q (i + 1)) := by
  induction b with | zero => simp | succ b ih =>
    rw [Finset.sum_range_succ]; have := lipschitzWith_spindleCoord.dist_le_mul (q b) (q (b + 1))
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    linarith [abs_sub_le (spindleCoord (q 0)) (spindleCoord (q b)) (spindleCoord (q (b + 1)))]
theorem isLocalMin_spindleV0_one : IsLocalMin spindleV0 .one := by
  have hℓ : ∀ z, 0 ≤ spindlePotential z := fun z ↦ (spindlePotential_bounds z).1
  have : PathConnectedSpace Spindle := TauCeti.IsLengthSpace.pathConnectedSpace
  filter_upwards [Metric.ball_mem_nhds Spindle.one (by norm_num : (0 : ℝ) < 1 / 12)] with z hz
  rw [spindleV0_one]; cases z with
  | zero => rw [Metric.mem_ball, dist_spindle_zero_left, spindleCoord_one] at hz; norm_num at hz
  | one => rw [spindleV0_one]
  | branch x n =>
    rw [Metric.mem_ball, dist_spindle_one_right, spindleCoord_branch] at hz
    have hx_gt : 11 / 12 < x.1 := by linarith
    obtain ⟨r₀, hr₀_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
        (cont_pot_seg n).continuousOn) (1 / 72) (by norm_num)
    let R : ℝ := min (min ((1 - x.1) / 4) (1 / 24)) (r₀ / 2)
    have hR_pos : 0 < R := lt_min (lt_min (by linarith [x.2.2]) (by norm_num)) (by positivity)
    have hR_24 : R ≤ 1 / 24 := (min_le_left _ _).trans (min_le_right _ _)
    refine (le_ciSup ⟨localEikonalValue spindlePotential (.branch x n), by
      rintro _ ⟨r, rfl⟩; exact semiglobalApprox_le_localEikonalValue r.2
        continuous_spindlePotential hℓ ⟨.zero, rfl⟩ _⟩ ⟨R, hR_pos⟩).trans' ?_
    obtain ⟨p₀, hp₀⟩ := exists_rStepChain_of_connectedSpace hR_pos
      (Y := {y | spindlePotential y = 0}) ⟨.zero, rfl⟩ (.branch x n)
    rw [semiglobalApprox_def]; refine le_csInf ⟨_, p₀, hp₀, rfl⟩ ?_; rintro _ ⟨⟨k, q⟩, hp, rfl⟩
    rw [Set.mem_ofPred_eq, rStepChain_iff] at hp; dsimp at hp ⊢
    have hk0 : q k = .zero := spindlePotential_eq_zero_iff.1 hp.2.1
    let w : ℕ → ℝ := fun i ↦ spindlePotential (q i) * dist (q i) (q (i + 1))
    have hmono {b m : ℕ} (hbm : b ≤ m) : ∑ i ∈ Finset.range b, w i ≤ ∑ i ∈ Finset.range m, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hbm)
        fun i _ _ ↦ mul_nonneg (hℓ (q i)) dist_nonneg
    by_cases hex_top : ∃ m ≤ k, 1 - R ≤ spindleCoord (q m)
    · obtain ⟨m, hm_le, hm_coord⟩ := hex_top
      have hsplit := Finset.sum_range_add w m (k - m); rw [Nat.add_sub_of_le hm_le] at hsplit
      have hsuf := (by rw [Nat.add_zero]; nlinarith [hm_coord, hR_24] : (1 - R) ^ 2 / 2 ≤
          (spindleCoord (q (m + 0))) ^ 2 / 2).trans (sq_coord_le_chain_sum (k - m)
        (fun j ↦ q (m + j)) (by rw [Nat.add_sub_of_le hm_le, hk0]))
      simp_rw [← Nat.add_assoc] at hsuf
      have ⟨b, hb_le, hb_ge, hb_dist⟩ : ∃ b ≤ m, (∀ i < b, 5 / 6 ≤ spindleCoord (q i)) ∧
          2 * R ≤ |spindleCoord (q 0) - spindleCoord (q b)| := by
        by_cases hlow : ∃ i, i < m ∧ spindleCoord (q i) < 5 / 6
        · let b := Nat.find hlow; have hb := Nat.find_spec hlow
          refine ⟨b, hb.1.le, fun i hi ↦ not_lt.1 fun h ↦ Nat.find_min hlow hi ⟨hi.trans hb.1, h⟩,
            (by linarith [hb.2, hx_gt, hR_24] : 2 * R ≤ x.1 - spindleCoord (q b)).trans
              (by rw [hp.1]; exact le_abs_self _)⟩
        · push Not at hlow; refine ⟨m, le_rfl, hlow, ?_⟩
          rw [hp.1, spindleCoord_branch, abs_sub_comm]
          have hR1 : R ≤ (1 - x.1) / 4 := (min_le_left _ _).trans (min_le_left _ _)
          exact (by linarith : 2 * R ≤ spindleCoord (q m) - x.1).trans (le_abs_self _)
      have hb_sum := (mul_le_mul_of_nonneg_left (hb_dist.trans (abs_coord_sub_le_sum_dist q b))
        (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (const_mul_le_chain_sum q hb_ge)
      change _ ≤ ∑ i ∈ Finset.range k, w i; rw [hsplit]; nlinarith [sq_nonneg R, hmono hb_le]
    push Not at hex_top
    have hex_low : ∃ m, m ≤ k ∧ spindleCoord (q m) ≤ 1 / 12 := ⟨k, le_rfl, by rw [hk0]; norm_num⟩
    let b := Nat.find hex_low; have hb := Nat.find_spec hex_low
    have hb_gt (i : ℕ) (hi : i < b) : 1 / 12 < spindleCoord (q i) :=
      not_le.1 fun hle ↦ Nat.find_min hex_low hi ⟨hi.le.trans hb.1, hle⟩
    have hbranch : ∀ i ≤ b, q i = spindleSeg n (spindleCoord (q i)) := fun i hi ↦ by
      induction i with
      | zero => rw [hp.1, spindleCoord_branch, spindleSeg_of_mem_Ioo n x.2]
      | succ j ih =>
        have hj := Nat.lt_of_succ_le hi; have h1 := hb_gt j hj
        have h2 := hex_top j (hj.le.trans hb.1)
        refine (eq_seg_of_dist_lt (x₀ := ⟨spindleCoord (q j), by linarith, by linarith [hR_pos]⟩)
          (n₀ := n) ?_).1
        rw [← spindleSeg_of_mem_Ioo n ⟨by linarith, by linarith [hR_pos]⟩, ← ih hj.le, dist_comm]
        exact (hp.2.2 j (hj.trans_le hb.1)).trans_le (le_min (by linarith) (by linarith))
    by_cases hlen : 6 ≤ ∑ i ∈ Finset.range b, dist (q i) (q (i + 1))
    · linarith [(mul_le_mul_of_nonneg_left hlen (by norm_num : (0 : ℝ) ≤ 1 / 12)).trans
        (const_mul_le_chain_sum q fun i hi ↦ (hb_gt i hi).le), hmono hb.1]
    push Not at hlen
    have hstep_le (i : ℕ) (hi : i ∈ Finset.range b) : antideriv (q i) - antideriv (q (i + 1)) ≤
        (spindlePotential (q i) + 1 / 72) * dist (q i) (q (i + 1)) := by
      have hi_lt := Finset.mem_range.1 hi
      have hdi : dist (q i) (q (i + 1)) = |spindleCoord (q i) - spindleCoord (q (i + 1))| := by
        conv_lhs => rw [hbranch i hi_lt.le, hbranch (i + 1) hi_lt]
        exact dist_spindleSeg_eq n (spindleCoord_mem_Icc _) (spindleCoord_mem_Icc _)
      rw [hdi]; conv_lhs => rw [hbranch i hi_lt.le, hbranch (i + 1) hi_lt]
      refine antideriv_sub_le n (spindleCoord_mem_Icc _) (spindleCoord_mem_Icc _)
        (by linarith [hℓ (q i)]) fun u hu ↦ ?_
      have hc := spindleCoord_mem_Icc
      have huc_i := huc u ⟨(hc _).1.trans hu.1, hu.2.trans (hc _).2⟩ (spindleCoord (q i)) (hc _)
        (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.2), neg_sub]
            have hiR := (hp.2.2 i (hi_lt.trans_le hb.1)).trans
              ((min_le_right _ _).trans_lt (half_lt_self hr₀_pos))
            linarith [hu.1, le_abs_self (spindleCoord (q i) - spindleCoord (q (i + 1))), hdi ▸ hiR])
      rw [Real.dist_eq, ← hbranch i hi_lt.le] at huc_i; linarith [(abs_lt.1 huc_i).2]
    have htel := (Finset.sum_range_sub' (fun i ↦ antideriv (q i)) b).symm ▸
      Finset.sum_le_sum hstep_le
    rw [antideriv_eq_of_gt (z := q 0) (by rw [hp.1]; simp; linarith),
      antideriv_eq_of_lt (z := q b) (hb.2.trans (by norm_num)), hp.1, spindleCoord_branch] at htel
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at htel
    nlinarith [hx_gt, (spindleCoord_mem_Icc (q b)).1, hb.2, hmono hb.1, hlen]
theorem descendingSlope_spindleV0_one :
    TauCeti.descendingSlope (fun z ↦ (spindleV0 z : EReal)) .one = 0 :=
  IsLocalMin.descendingSlope_eq_zero (isLocalMin_spindleV0_one.mono fun _ ↦ EReal.coe_le_coe_iff.2)
theorem not_isLocalEikonalSolution_spindleV0 :
    ¬ IsLocalEikonalSolution spindlePotential spindleV0 := fun hsol ↦ zero_ne_one (α := ℝ≥0∞)
  (by simpa [descendingSlope_spindleV0_one] using (isLocalEikonalSolution_iff.1 hsol).1 .one)
/-- Complete bounded geodesic counterexample for the `R → 0⁺` semiglobal limit. -/
theorem exists_complete_bounded_geodesic_not_isLocalEikonalSolution :
    ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧ Bornology.IsBounded (univ : Set X) ∧
      TauCeti.IsGeodesicSpace X ∧ ∃ ℓ : X → ℝ, Continuous ℓ ∧ Bornology.IsBounded (range ℓ) ∧
        (∀ x, 0 ≤ ℓ x) ∧ (∃ z, ℓ z = 0) ∧
        ¬ IsLocalEikonalSolution ℓ (fun x ↦ ⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 ℓ x) :=
  ⟨Spindle, inferInstance, inferInstance, isBounded_spindle_univ, inferInstance, spindlePotential,
    continuous_spindlePotential, (Metric.isBounded_Icc (0 : ℝ) 3).subset fun _ ⟨_, h⟩ ↦
      h ▸ spindlePotential_bounds _, fun z ↦ (spindlePotential_bounds z).1,
    ⟨.zero, spindlePotential_zero⟩, not_isLocalEikonalSolution_spindleV0⟩
end Papers.arxiv_2410_00530
