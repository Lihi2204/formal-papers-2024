module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Páles and Amr Zakaria, "On the equality of generalized Bajraktarević means under first-order
differentiability assumptions", arXiv:2410.16074 (v1), https://arxiv.org/abs/2410.16074v1. Original
paper copyright (c) 2024 Zsolt Páles and Amr Zakaria, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Real.OpenInterval

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Generalized Left Inverses and Generalized Bajraktarević Means

Foundational definitions and preliminary theorems for $n$-variable generalized Bajraktarević means
on a nonempty open real interval $I \subseteq \mathbb{R}$: two-sided monotonicity, Darboux and
interval-image helpers, the generalized left inverse `genInv` on `convexHull ℝ (f '' I)`, positive
weights, `weightedRatio`, `bajraktarevicMean`, local/global equality, partial derivatives,
`IsCanonicalRelOn`, and mean internality, sign-separation, implicit zero-sum, and canonical
sufficiency theorems.

## Main declarations

* `Papers.arxiv_2410_16074.IsStrictMonoOn`, `Papers.arxiv_2410_16074.IsMonoOn`,
  `Papers.arxiv_2410_16074.isStrictMonoOn_of_differentiableOn_deriv_ne_zero`,
  `Papers.arxiv_2410_16074.isOpenInterval_image_of_continuousOn_isStrictMonoOn`,
  `Papers.arxiv_2410_16074.convexHull_image_eq_of_continuousOn`.
* `Papers.arxiv_2410_16074.genInv`, `Papers.arxiv_2410_16074.genInv_mem`,
  `Papers.arxiv_2410_16074.genInv_apply_self`,
  `Papers.arxiv_2410_16074.continuousOn_genInv`,
  `Papers.arxiv_2410_16074.eqOn_genInv_of_isMonoOn_leftInv`,
  `Papers.arxiv_2410_16074.liminf_nhdsNE_le_and_le_limsup_nhdsNE_genInv`,
  `Papers.arxiv_2410_16074.existsUnique_monotone_leftInv`,
  `Papers.arxiv_2410_16074.jumpLinearBenchmark`.
* `Papers.arxiv_2410_16074.IsPosWeightOn`, `Papers.arxiv_2410_16074.weightSum`,
  `Papers.arxiv_2410_16074.weightRatio`, `Papers.arxiv_2410_16074.weightedRatio`,
  `Papers.arxiv_2410_16074.bajraktarevicMean`, `Papers.arxiv_2410_16074.boxSet`,
  `Papers.arxiv_2410_16074.diagVec`, `Papers.arxiv_2410_16074.diagSet`,
  `Papers.arxiv_2410_16074.diagOf`, `Papers.arxiv_2410_16074.LocallyEqualOn`,
  `Papers.arxiv_2410_16074.GloballyEqualOn`, `Papers.arxiv_2410_16074.HasPartialDerivAt`,
  `Papers.arxiv_2410_16074.partialDeriv`, `Papers.arxiv_2410_16074.IsCanonicalRelOn`.
* `Papers.arxiv_2410_16074.bajraktarevicMean_mem`,
  `Papers.arxiv_2410_16074.inf_le_bajraktarevicMean_and_le_sup`,
  `Papers.arxiv_2410_16074.eq_bajraktarevicMean_iff_of_strictMonoOn`,
  `Papers.arxiv_2410_16074.eq_bajraktarevicMean_iff_of_strictAntiOn`,
  `Papers.arxiv_2410_16074.existsUnique_mem_sum_mul_sub_eq_zero`,
  `Papers.arxiv_2410_16074.globallyEqualOn_of_isCanonicalRelOn`.

## Source correspondence

* `\label{LSMF}` (`\label{ESMF1}`–`\label{ESMF3}`): `genInv`, `genInv_mem`, `genInv_apply_self`,
  `apply_genInv_of_mem_image`, `monotoneOn_genInv`, `antitoneOn_genInv`, `isMonoOn_genInv`,
  `continuousOn_genInv`, `eqOn_genInv_of_isMonoOn_leftInv`,
  `liminf_nhdsNE_le_and_le_limsup_nhdsNE_genInv`, `liminf_nhds_le_and_le_limsup_nhds_genInv`,
  `apply_genInv_le_of_lowerSemicontinuousAt`, `le_apply_genInv_of_upperSemicontinuousAt`,
  `existsUnique_monotone_leftInv`.
* `\label{EBM}`, `\label{ERfp}`: `bajraktarevicMean`, `weightedRatio`.
* `\label{TBM1}`: `weightedRatio_mem_convexHull`, `bajraktarevicMean_mem`,
  `inf_le_bajraktarevicMean_and_le_sup`, `bajraktarevicMean_diagVec`, `bajraktarevicMean_id`,
  `bajraktarevicMean_subinterval_eq`.
* `\label{TBM2}`: `eq_bajraktarevicMean_iff_of_strictMonoOn`,
  `eq_bajraktarevicMean_iff_of_strictAntiOn`.
* `\label{CBM2}`: `sum_mul_sub_bajraktarevicMean_eq_zero`,
  `eq_bajraktarevicMean_iff_sum_eq_zero`, `existsUnique_mem_sum_mul_sub_eq_zero`.
* `\label{TBM3}`: `IsCanonicalRelOn`, `globallyEqualOn_of_isCanonicalRelOn`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2410_16074

/-! ### 1. Two-Sided Monotonicity and Open-Interval Helpers -/

private lemma exists_Icc_subset_of_mem {I : Set ℝ} (hI : Real.IsOpenInterval I) {x : ℝ}
    (hx : x ∈ I) : ∃ a ∈ I, ∃ b ∈ I, a < x ∧ x < b ∧ Set.Icc a b ⊆ I := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI.isOpen x hx
  have ha : x - ε / 2 ∈ I := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hb : x + ε / 2 ∈ I := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact ⟨x - ε / 2, ha, x + ε / 2, hb, by linarith, by linarith, hI.ordConnected.out ha hb⟩

/-- Two-sided strict monotonicity on `I`: strictly increasing or strictly decreasing on `I`. -/
def IsStrictMonoOn (I : Set ℝ) (f : ℝ → ℝ) : Prop := StrictMonoOn f I ∨ StrictAntiOn f I
theorem isStrictMonoOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsStrictMonoOn I f = (StrictMonoOn f I ∨ StrictAntiOn f I) := rfl
@[simp, grind =] theorem isStrictMonoOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsStrictMonoOn I f ↔ StrictMonoOn f I ∨ StrictAntiOn f I := Iff.rfl
theorem IsStrictMonoOn.mono {I J : Set ℝ} {f : ℝ → ℝ} (hf : IsStrictMonoOn I f) (hJI : J ⊆ I) :
    IsStrictMonoOn J f := hf.imp (fun h ↦ h.mono hJI) (fun h ↦ h.mono hJI)
theorem IsStrictMonoOn.injOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsStrictMonoOn I f) : Set.InjOn f I :=
  hf.elim StrictMonoOn.injOn StrictAntiOn.injOn
theorem IsStrictMonoOn.neg {I : Set ℝ} {f : ℝ → ℝ} (hf : IsStrictMonoOn I f) :
    IsStrictMonoOn I (-f) := hf.elim (fun h ↦ Or.inr h.neg) (fun h ↦ Or.inl h.neg)
theorem IsStrictMonoOn.neg_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsStrictMonoOn I (-f) ↔ IsStrictMonoOn I f :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsStrictMonoOn.neg⟩
/-- On a nonempty open interval `I`, `f` cannot be both `StrictMonoOn` and `StrictAntiOn`. -/
theorem not_strictMonoOn_and_strictAntiOn {I : Set ℝ} {f : ℝ → ℝ} (hI : Real.IsOpenInterval I) :
    ¬ (StrictMonoOn f I ∧ StrictAntiOn f I) := fun ⟨hm, ha⟩ ↦
  let ⟨_, hx⟩ := hI.nonempty; let ⟨_, _, _, hb, _, hxb, _⟩ := exists_Icc_subset_of_mem hI hx
  lt_asymm (hm hx hb hxb) (ha hx hb hxb)
/-- Two-sided monotonicity on `I`: nondecreasing or nonincreasing on `I`. -/
def IsMonoOn (I : Set ℝ) (f : ℝ → ℝ) : Prop := MonotoneOn f I ∨ AntitoneOn f I
theorem isMonoOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsMonoOn I f = (MonotoneOn f I ∨ AntitoneOn f I) := rfl
@[simp, grind =] theorem isMonoOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsMonoOn I f ↔ MonotoneOn f I ∨ AntitoneOn f I := Iff.rfl
theorem IsStrictMonoOn.isMonoOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsStrictMonoOn I f) : IsMonoOn I f :=
  hf.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn

/-- Differentiability on a nonempty open interval `I` with nonvanishing derivative implies
`IsStrictMonoOn I f`. -/
theorem isStrictMonoOn_of_differentiableOn_deriv_ne_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : DifferentiableOn ℝ f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) : IsStrictMonoOn I f := by
  have hDarb : Real.IsDarbouxOn (deriv f) I :=
    Real.isDarbouxOn_of_hasDerivWithinAt hI.convex fun x hx ↦
      ((hf x hx).differentiableAt (hI.isOpen.mem_nhds hx)).hasDerivAt.hasDerivWithinAt
  have hsign : (∀ x ∈ I, 0 < deriv f x) ∨ (∀ x ∈ I, deriv f x < 0) := by
    by_contra! h; obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := h
    have hfa' : deriv f a < 0 := hfa.lt_of_ne (hf' a ha)
    have hfb' : 0 < deriv f b := hfb.lt_of_ne' (hf' b hb)
    have hmin : min a b ∈ I := by rcases min_choice a b with h | h <;> simp [h, ha, hb]
    have hmax : max a b ∈ I := by rcases max_choice a b with h | h <;> simp [h, ha, hb]
    have h0 : (0 : ℝ) ∈ Set.uIcc (deriv f (min a b)) (deriv f (max a b)) := by
      rcases le_total a b with hle | hle <;> simp only [min_eq_left, min_eq_right, max_eq_left,
        max_eq_right, hle]
      · rw [Set.uIcc_of_le (hfa'.trans hfb').le]; exact ⟨hfa'.le, hfb'.le⟩
      · rw [Set.uIcc_of_ge (hfa'.trans hfb').le]; exact ⟨hfa'.le, hfb'.le⟩
    obtain ⟨c, hc, hfc⟩ := hDarb hmin hmax min_le_max h0
    exact hf' c (hI.ordConnected.out hmin hmax hc) hfc
  exact hsign.imp (fun hp ↦ strictMonoOn_of_deriv_pos hI.convex hf.continuousOn fun x hx ↦
    hp x (interior_subset hx)) (fun hn ↦ strictAntiOn_of_deriv_neg hI.convex hf.continuousOn
    fun x hx ↦ hn x (interior_subset hx))

/-- Continuous strictly monotone image of a nonempty open interval is a nonempty open interval. -/
theorem isOpenInterval_image_of_continuousOn_isStrictMonoOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I) (hfm : IsStrictMonoOn I f) :
    Real.IsOpenInterval (f '' I) := by
  refine ⟨hI.nonempty.image f, isOpen_iff_mem_nhds.mpr ?_,
    isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image f hfc)⟩
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨a, ha, b, hb, hax, hxb, hIcc⟩ := exists_Icc_subset_of_mem hI hx
  exact hfm.elim (fun hm ↦ Filter.mem_of_superset (Ioo_mem_nhds (hm ha hx hax) (hm hx hb hxb))
    ((Set.Ioo_subset_Icc_self.trans (intermediate_value_Icc (hax.trans hxb).le
      (hfc.mono hIcc))).trans (Set.image_mono hIcc))) (fun hanti ↦ Filter.mem_of_superset
    (Ioo_mem_nhds (hanti hx hb hxb) (hanti ha hx hax)) ((Set.Ioo_subset_Icc_self.trans
      (intermediate_value_Icc' (hax.trans hxb).le (hfc.mono hIcc))).trans (Set.image_mono hIcc)))
/-- For `f` continuous on a nonempty open interval `I`, `convexHull ℝ (f '' I) = f '' I`. -/
theorem convexHull_image_eq_of_continuousOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I) : convexHull ℝ (f '' I) = f '' I :=
  (convex_iff_ordConnected.mpr
    (isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image f hfc))).convexHull_eq

/-! ### 2. Generalized Left Inverse -/

/-- Generalized left inverse $f^{(-1)}$ of $f$ on $I$, given by $\sup \{x \in I \mid f(x) \le y\}$
when $f$ is strictly increasing on $I$ and $\sup \{x \in I \mid y \le f(x)\}$ otherwise. -/
noncomputable def genInv (I : Set ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical exact if StrictMonoOn f I then sSup {x ∈ I | f x ≤ y} else sSup {x ∈ I | y ≤ f x}
theorem genInv_def (I : Set ℝ) (f : ℝ → ℝ) (y : ℝ) : genInv I f y = by
    classical exact if StrictMonoOn f I then sSup {x ∈ I | f x ≤ y} else sSup {x ∈ I | y ≤ f x} :=
  rfl
theorem genInv_eq_of_strictMonoOn {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I) (y : ℝ) :
    genInv I f y = sSup {x ∈ I | f x ≤ y} := by simp only [genInv_def, hf, ↓reduceIte]
theorem genInv_eq_of_strictAntiOn {I : Set ℝ} {f : ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hf : StrictAntiOn f I) (y : ℝ) : genInv I f y = sSup {x ∈ I | y ≤ f x} := by
  have hnot : ¬ StrictMonoOn f I := fun hm ↦ not_strictMonoOn_and_strictAntiOn hI ⟨hm, hf⟩
  simp only [genInv_def, hnot, ↓reduceIte]
theorem genInv_neg {I : Set ℝ} {f : ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (y : ℝ) : genInv I (-f) (-y) = genInv I f y := by
  rcases hf with hm | ha
  · have hneg : StrictAntiOn (-f) I := hm.neg
    rw [genInv_eq_of_strictAntiOn hI hneg, genInv_eq_of_strictMonoOn hm]
    congr 1; ext x; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]
  · have hneg : StrictMonoOn (-f) I := ha.neg
    rw [genInv_eq_of_strictMonoOn hneg, genInv_eq_of_strictAntiOn hI ha]
    congr 1; ext x; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]
/-- Order-sandwich characterization of membership in `convexHull ℝ (f '' I)`. -/
theorem mem_convexHull_image_iff {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} :
    y ∈ convexHull ℝ (f '' I) ↔ ∃ x₁ ∈ I, ∃ x₂ ∈ I, f x₁ ≤ y ∧ y ≤ f x₂ := by
  refine ⟨fun hy ↦ ?_, fun ⟨x₁, hx₁, x₂, hx₂, hfx₁, hyx₂⟩ ↦
    (convex_convexHull ℝ (f '' I)).ordConnected.out (subset_convexHull ℝ _ ⟨x₁, hx₁, rfl⟩)
      (subset_convexHull ℝ _ ⟨x₂, hx₂, rfl⟩) ⟨hfx₁, hyx₂⟩⟩
  let T : Set ℝ := {z : ℝ | ∃ x₁ ∈ I, ∃ x₂ ∈ I, f x₁ ≤ z ∧ z ≤ f x₂}
  have hsub : f '' I ⊆ T := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, x, hx, le_rfl, le_rfl⟩
  exact convexHull_min hsub (convex_iff_ordConnected.mpr
    ⟨fun _ ⟨a₁, ha₁, _, _, hfa₁, _⟩ _ ⟨_, _, b₂, hb₂, _, hfb₂⟩ _ hw ↦
      ⟨a₁, ha₁, b₂, hb₂, hfa₁.trans hw.1, hw.2.trans hfb₂⟩⟩) hy
private lemma neg_mem_convexHull_image_neg {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ convexHull ℝ (f '' I)) : -y ∈ convexHull ℝ ((-f) '' I) :=
  let ⟨x₁, hx₁, x₂, hx₂, h1, h2⟩ := mem_convexHull_image_iff.mp hy
  mem_convexHull_image_iff.mpr ⟨x₂, hx₂, x₁, hx₁, neg_le_neg h2, neg_le_neg h1⟩

section GenInvProps
variable {I : Set ℝ} {f : ℝ → ℝ}
private lemma genInv_mem_of_strictMonoOn (hI : Real.IsOpenInterval I) (hf : StrictMonoOn f I)
    {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) : genInv I f y ∈ I := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hgx₁, hzx₂⟩ := mem_convexHull_image_iff.mp hy
  have hup : ∀ x ∈ {x ∈ I | f x ≤ y}, x ≤ x₂ :=
    fun x hx ↦ (hf.le_iff_le hx.1 hx₂).mp (hx.2.trans hzx₂)
  rw [genInv_eq_of_strictMonoOn hf]
  exact hI.ordConnected.out hx₁ hx₂ ⟨le_csSup ⟨x₂, hup⟩ ⟨hx₁, hgx₁⟩, csSup_le ⟨x₁, hx₁, hgx₁⟩ hup⟩
/-- `genInv I f` maps `convexHull ℝ (f '' I)` into `I`. -/
theorem genInv_mem (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) {y : ℝ}
    (hy : y ∈ convexHull ℝ (f '' I)) : genInv I f y ∈ I :=
  hf.elim (fun hm ↦ genInv_mem_of_strictMonoOn hI hm hy) fun ha ↦ by
    rw [← genInv_neg hI (Or.inr ha)]
    exact genInv_mem_of_strictMonoOn hI ha.neg (neg_mem_convexHull_image_neg hy)
/-- Left-inverse identity `genInv I f (f x) = x` for `x ∈ I`. -/
theorem genInv_apply_self (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) {x : ℝ}
    (hx : x ∈ I) : genInv I f (f x) = x := by
  have hmono : ∀ (g : ℝ → ℝ), StrictMonoOn g I → genInv I g (g x) = x := fun g hgm ↦ by
    have hup : ∀ z ∈ {z ∈ I | g z ≤ g x}, z ≤ x := fun z hz ↦ (hgm.le_iff_le hz.1 hx).mp hz.2
    rw [genInv_eq_of_strictMonoOn hgm]
    exact le_antisymm (csSup_le ⟨x, hx, le_rfl⟩ hup) (le_csSup ⟨x, hup⟩ ⟨hx, le_rfl⟩)
  exact hf.elim (hmono f) fun ha ↦ (genInv_neg hI (Or.inr ha) (f x)).symm.trans (hmono (-f) ha.neg)
/-- Right-inverse identity `f (genInv I f y) = y` on the range `f '' I`. -/
theorem apply_genInv_of_mem_image (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) {y : ℝ}
    (hy : y ∈ f '' I) : f (genInv I f y) = y :=
  let ⟨_, hx, hxy⟩ := hy; hxy ▸ congrArg f (genInv_apply_self hI hf hx)
theorem apply_lt_of_lt_genInv_of_strictMonoOn (hf : StrictMonoOn f I) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ convexHull ℝ (f '' I)) (hxy : x < genInv I f y) : f x < y := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hfx₁, hyx₂⟩ := mem_convexHull_image_iff.mp hy
  have hbdd : BddAbove {z ∈ I | f z ≤ y} :=
    ⟨x₂, fun z hz ↦ (hf.le_iff_le hz.1 hx₂).mp (hz.2.trans hyx₂)⟩
  have hne : {z ∈ I | f z ≤ y}.Nonempty := ⟨x₁, hx₁, hfx₁⟩
  rw [genInv_eq_of_strictMonoOn hf] at hxy
  obtain ⟨z, ⟨hzI, hfzy⟩, hxz⟩ := (lt_csSup_iff hbdd hne).mp hxy
  exact (hf hx hzI hxz).trans_le hfzy
theorem lt_apply_of_genInv_lt_of_strictMonoOn (hf : StrictMonoOn f I) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ convexHull ℝ (f '' I)) (hyx : genInv I f y < x) : y < f x := by
  obtain ⟨_, _, x₂, hx₂, _, hyx₂⟩ := mem_convexHull_image_iff.mp hy
  rw [genInv_eq_of_strictMonoOn hf] at hyx; by_contra! hle
  exact hyx.not_ge (le_csSup ⟨x₂, fun z hz ↦ (hf.le_iff_le hz.1 hx₂).mp (hz.2.trans hyx₂)⟩
    ⟨hx, hle⟩)
theorem lt_apply_of_lt_genInv_of_strictAntiOn (hI : Real.IsOpenInterval I) (hf : StrictAntiOn f I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ convexHull ℝ (f '' I)) (hxy : x < genInv I f y) : y < f x := by
  rw [← genInv_neg hI (Or.inr hf)] at hxy
  exact neg_lt_neg_iff.mp
    (apply_lt_of_lt_genInv_of_strictMonoOn hf.neg hx (neg_mem_convexHull_image_neg hy) hxy)
theorem apply_lt_of_genInv_lt_of_strictAntiOn (hI : Real.IsOpenInterval I) (hf : StrictAntiOn f I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ convexHull ℝ (f '' I)) (hyx : genInv I f y < x) : f x < y := by
  rw [← genInv_neg hI (Or.inr hf)] at hyx
  exact neg_lt_neg_iff.mp
    (lt_apply_of_genInv_lt_of_strictMonoOn hf.neg hx (neg_mem_convexHull_image_neg hy) hyx)
/-- If `StrictMonoOn f I`, then `genInv I f` is monotone on `convexHull ℝ (f '' I)`. -/
theorem monotoneOn_genInv (hf : StrictMonoOn f I) :
    MonotoneOn (genInv I f) (convexHull ℝ (f '' I)) := fun _ hy₁ _ hy₂ hy₁₂ ↦ by
  obtain ⟨x₁, hx₁, _, _, hfx₁, _⟩ := mem_convexHull_image_iff.mp hy₁
  obtain ⟨_, _, x₂, hx₂, _, hy₂x₂⟩ := mem_convexHull_image_iff.mp hy₂
  rw [genInv_eq_of_strictMonoOn hf, genInv_eq_of_strictMonoOn hf]
  exact csSup_le_csSup ⟨x₂, fun z hz ↦ (hf.le_iff_le hz.1 hx₂).mp (hz.2.trans hy₂x₂)⟩
    ⟨x₁, hx₁, hfx₁⟩ fun z hz ↦ ⟨hz.1, hz.2.trans hy₁₂⟩
/-- If `StrictAntiOn f I`, then `genInv I f` is antitone on `convexHull ℝ (f '' I)`. -/
theorem antitoneOn_genInv (hI : Real.IsOpenInterval I) (hf : StrictAntiOn f I) :
    AntitoneOn (genInv I f) (convexHull ℝ (f '' I)) := fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
  rw [← genInv_neg hI (Or.inr hf) y₁, ← genInv_neg hI (Or.inr hf) y₂]
  exact monotoneOn_genInv hf.neg (neg_mem_convexHull_image_neg hy₂)
    (neg_mem_convexHull_image_neg hy₁) (neg_le_neg hy₁₂)
/-- Two-sided monotonicity of `genInv I f` on `convexHull ℝ (f '' I)`. -/
theorem isMonoOn_genInv (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) :
    IsMonoOn (convexHull ℝ (f '' I)) (genInv I f) :=
  hf.imp monotoneOn_genInv (antitoneOn_genInv hI)
/-- Continuity of `genInv I f` on `convexHull ℝ (f '' I)`. -/
theorem continuousOn_genInv (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) :
    ContinuousOn (genInv I f) (convexHull ℝ (f '' I)) := by
  have hmono_cont : ∀ (g : ℝ → ℝ), StrictMonoOn g I →
      ContinuousOn (genInv I g) (convexHull ℝ (g '' I)) := fun g hgm ↦ by
    rw [(monotoneOn_genInv hgm).continuousOn_iff_isDarbouxOn (convex_convexHull ℝ _)]
    intro y₁ hy₁ y₂ hy₂ hy₁₂ x hx; rw [Set.uIcc_of_le (monotoneOn_genInv hgm hy₁ hy₂ hy₁₂)] at hx
    rcases hx.1.eq_or_lt with hxeq1 | hxgt1
    · exact ⟨y₁, ⟨le_rfl, hy₁₂⟩, hxeq1⟩
    · rcases hx.2.eq_or_lt with hxeq2 | hxlt2
      · exact ⟨y₂, ⟨hy₁₂, le_rfl⟩, hxeq2.symm⟩
      · have hxI : x ∈ I := hI.ordConnected.out (genInv_mem hI (Or.inl hgm) hy₁)
          (genInv_mem hI (Or.inl hgm) hy₂) hx
        exact ⟨g x, ⟨(lt_apply_of_genInv_lt_of_strictMonoOn hgm hxI hy₁ hxgt1).le,
          (apply_lt_of_lt_genInv_of_strictMonoOn hgm hxI hy₂ hxlt2).le⟩,
          genInv_apply_self hI (Or.inl hgm) hxI⟩
  exact hf.elim (hmono_cont f) fun ha ↦ ((hmono_cont (-f) ha.neg).comp continuous_neg.continuousOn
    fun _ hy ↦ neg_mem_convexHull_image_neg hy).congr fun y _ ↦ (genInv_neg hI (Or.inr ha) y).symm
/-- Uniqueness of `genInv I f` among monotone functions `convexHull ℝ (f '' I) → I` satisfying
`g (f x) = x` on `I`. -/
theorem eqOn_genInv_of_isMonoOn_leftInv {g : ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) (hg_maps : Set.MapsTo g (convexHull ℝ (f '' I)) I)
    (hg_mono : IsMonoOn (convexHull ℝ (f '' I)) g) (hg_left : ∀ x ∈ I, g (f x) = x) :
    Set.EqOn g (genInv I f) (convexHull ℝ (f '' I)) := by
  have hcase : ∀ (f₁ g₁ : ℝ → ℝ), StrictMonoOn f₁ I → Set.MapsTo g₁ (convexHull ℝ (f₁ '' I)) I →
      IsMonoOn (convexHull ℝ (f₁ '' I)) g₁ → (∀ x ∈ I, g₁ (f₁ x) = x) →
      Set.EqOn g₁ (genInv I f₁) (convexHull ℝ (f₁ '' I)) := by
    intro f₁ g₁ hfm₁ hgm₁ hgmono₁ hgleft₁
    have hg_inc : MonotoneOn g₁ (convexHull ℝ (f₁ '' I)) := hgmono₁.resolve_right fun hdec ↦ by
      obtain ⟨x, hx⟩ := hI.nonempty
      obtain ⟨_, _, b, hb, _, hxb, _⟩ := exists_Icc_subset_of_mem hI hx
      have hle := hdec (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
        (subset_convexHull ℝ _ ⟨b, hb, rfl⟩) (hfm₁ hx hb hxb).le
      rw [hgleft₁ x hx, hgleft₁ b hb] at hle; linarith
    intro y hy; let z : ℝ := (g₁ y + genInv I f₁ y) / 2
    rcases lt_trichotomy (g₁ y) (genInv I f₁ y) with hlt | heq | hgt
    · have hzI : z ∈ I := hI.ordConnected.out (hgm₁ hy) (genInv_mem hI (Or.inl hfm₁) hy)
        ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hle := hg_inc (subset_convexHull ℝ _ ⟨z, hzI, rfl⟩) hy
        (apply_lt_of_lt_genInv_of_strictMonoOn hfm₁ hzI hy (by dsimp [z]; linarith)).le
      rw [hgleft₁ z hzI] at hle; dsimp [z] at hle; linarith
    · exact heq
    · have hzI : z ∈ I := hI.ordConnected.out (genInv_mem hI (Or.inl hfm₁) hy) (hgm₁ hy)
        ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hle := hg_inc hy (subset_convexHull ℝ _ ⟨z, hzI, rfl⟩)
        (lt_apply_of_genInv_lt_of_strictMonoOn hfm₁ hzI hy (by dsimp [z]; linarith)).le
      rw [hgleft₁ z hzI] at hle; dsimp [z] at hle; linarith
  rcases hf with hm | ha
  · exact hcase f g hm hg_maps hg_mono hg_left
  · intro y hy
    have hsub : ∀ u ∈ convexHull ℝ ((-f) '' I), -u ∈ convexHull ℝ (f '' I) :=
      fun u hu ↦ by simpa only [neg_neg] using neg_mem_convexHull_image_neg hu
    have hg'_mono : IsMonoOn (convexHull ℝ ((-f) '' I)) (fun u ↦ g (-u)) :=
      hg_mono.elim (fun hinc ↦ Or.inr fun u hu v hv huv ↦ hinc (hsub v hv) (hsub u hu)
        (neg_le_neg huv)) (fun hdec ↦ Or.inl fun u hu v hv huv ↦ hdec (hsub v hv) (hsub u hu)
        (neg_le_neg huv))
    have heq : g (- -y) = genInv I (-f) (-y) :=
      hcase (-f) (fun u ↦ g (-u)) ha.neg (fun u hu ↦ hg_maps (hsub u hu)) hg'_mono
        (fun x hx ↦ by simp only [Pi.neg_apply, neg_neg, hg_left x hx])
        (neg_mem_convexHull_image_neg hy)
    rwa [neg_neg, genInv_neg hI (Or.inr ha) y] at heq
theorem isBoundedUnder_le_nhds_genInv (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝 (genInv I f y)) f := by
  obtain ⟨a, ha, b, hb, hax, hxb, hIcc⟩ := exists_Icc_subset_of_mem hI (genInv_mem hI hf hy)
  refine ⟨max (f a) (f b), Filter.eventually_map.mpr ?_⟩
  filter_upwards [Ioo_mem_nhds hax hxb] with x hx
  exact hf.elim (fun hm ↦ (hm.monotoneOn (hIcc ⟨hx.1.le, hx.2.le⟩) hb hx.2.le).trans
    (le_max_right _ _)) (fun hanti ↦ (hanti.antitoneOn ha (hIcc ⟨hx.1.le, hx.2.le⟩)
    hx.1.le).trans (le_max_left _ _))
theorem isBoundedUnder_ge_nhds_genInv (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) :
    Filter.IsBoundedUnder (· ≥ ·) (𝓝 (genInv I f y)) f := by
  obtain ⟨B, hB⟩ := isBoundedUnder_le_nhds_genInv hI hf.neg (neg_mem_convexHull_image_neg hy)
  rw [genInv_neg hI hf y] at hB
  exact ⟨-B, Filter.eventually_map.mpr ((Filter.eventually_map.mp hB).mono fun _ hx ↦ neg_le.mp hx)⟩
theorem isBoundedUnder_le_nhdsNE_genInv (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] (genInv I f y)) f :=
  let ⟨b, hb⟩ := isBoundedUnder_le_nhds_genInv hI hf hy
  ⟨b, hb.filter_mono (Filter.map_mono nhdsWithin_le_nhds)⟩
theorem isBoundedUnder_ge_nhdsNE_genInv (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) :
    Filter.IsBoundedUnder (· ≥ ·) (𝓝[≠] (genInv I f y)) f :=
  let ⟨b, hb⟩ := isBoundedUnder_ge_nhds_genInv hI hf hy
  ⟨b, hb.filter_mono (Filter.map_mono nhdsWithin_le_nhds)⟩
private lemma frequently_nhdsNE_genInv_le_and_ge (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) :
    (∃ᶠ x in 𝓝[≠] (genInv I f y), f x ≤ y) ∧ (∃ᶠ x in 𝓝[≠] (genInv I f y), y ≤ f x) := by
  obtain ⟨a, _, b, _, hax, hxb, hIcc⟩ := exists_Icc_subset_of_mem hI (genInv_mem hI hf hy)
  have hL : ∀ᶠ x in 𝓝[<] (genInv I f y), x ∈ I ∧ x < genInv I f y := by
    filter_upwards [Ioo_mem_nhdsLT hax] with x hx using ⟨hIcc ⟨hx.1.le, hx.2.le.trans hxb.le⟩, hx.2⟩
  have hR : ∀ᶠ x in 𝓝[>] (genInv I f y), x ∈ I ∧ genInv I f y < x := by
    filter_upwards [Ioo_mem_nhdsGT hxb] with x hx using ⟨hIcc ⟨hax.le.trans hx.1.le, hx.2.le⟩, hx.1⟩
  have hGT_le : 𝓝[>] (genInv I f y) ≤ 𝓝[≠] (genInv I f y) := by
    rw [← nhdsLT_sup_nhdsGT]; exact le_sup_right
  rcases hf with hm | ha
  · exact ⟨((hL.mono fun _ ⟨hxI, hlt⟩ ↦
        (apply_lt_of_lt_genInv_of_strictMonoOn hm hxI hy hlt).le).frequently).filter_mono
        (nhdsLT_le_nhdsNE _), ((hR.mono fun _ ⟨hxI, hgt⟩ ↦
        (lt_apply_of_genInv_lt_of_strictMonoOn hm hxI hy hgt).le).frequently).filter_mono hGT_le⟩
  · exact ⟨((hR.mono fun _ ⟨hxI, hgt⟩ ↦
        (apply_lt_of_genInv_lt_of_strictAntiOn hI ha hxI hy hgt).le).frequently).filter_mono hGT_le,
      ((hL.mono fun _ ⟨hxI, hlt⟩ ↦
        (lt_apply_of_lt_genInv_of_strictAntiOn hI ha hxI hy hlt).le).frequently).filter_mono
        (nhdsLT_le_nhdsNE _)⟩
/-- Punctured `liminf`/`limsup` sandwich at `genInv I f y`. -/
theorem liminf_nhdsNE_le_and_le_limsup_nhdsNE_genInv (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) :
    Filter.liminf f (𝓝[≠] (genInv I f y)) ≤ y ∧ y ≤ Filter.limsup f (𝓝[≠] (genInv I f y)) :=
  let ⟨h1, h2⟩ := frequently_nhdsNE_genInv_le_and_ge hI hf hy
  ⟨Filter.liminf_le_of_frequently_le h1 (isBoundedUnder_ge_nhdsNE_genInv hI hf hy),
    Filter.le_limsup_of_frequently_le h2 (isBoundedUnder_le_nhdsNE_genInv hI hf hy)⟩
/-- Unpunctured `liminf`/`limsup` sandwich at `genInv I f y`. -/
theorem liminf_nhds_le_and_le_limsup_nhds_genInv (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I)) :
    Filter.liminf f (𝓝 (genInv I f y)) ≤ y ∧ y ≤ Filter.limsup f (𝓝 (genInv I f y)) :=
  let ⟨h1, h2⟩ := frequently_nhdsNE_genInv_le_and_ge hI hf hy
  ⟨Filter.liminf_le_of_frequently_le (h1.filter_mono nhdsWithin_le_nhds)
      (isBoundedUnder_ge_nhds_genInv hI hf hy),
    Filter.le_limsup_of_frequently_le (h2.filter_mono nhdsWithin_le_nhds)
      (isBoundedUnder_le_nhds_genInv hI hf hy)⟩
theorem apply_genInv_le_of_lowerSemicontinuousWithinAt (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I))
    (hsc : LowerSemicontinuousWithinAt f I (genInv I f y)) : f (genInv I f y) ≤ y := by
  by_contra! hlt
  have hev : ∀ᶠ x in 𝓝[≠] (genInv I f y), y < f x := (hsc y hlt).filter_mono <| by
    rw [nhdsWithin_eq_nhds.mpr (hI.isOpen.mem_nhds (genInv_mem hI hf hy))]; exact nhdsWithin_le_nhds
  exact ((frequently_nhdsNE_genInv_le_and_ge hI hf hy).1.and_eventually hev).exists.elim
    fun _ ⟨h1, h2⟩ ↦ h1.not_gt h2
/-- Lower semicontinuity at `genInv I f y` gives `f (genInv I f y) ≤ y`. -/
theorem apply_genInv_le_of_lowerSemicontinuousAt (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I))
    (hsc : LowerSemicontinuousAt f (genInv I f y)) : f (genInv I f y) ≤ y :=
  apply_genInv_le_of_lowerSemicontinuousWithinAt hI hf hy (hsc.lowerSemicontinuousWithinAt I)
theorem le_apply_genInv_of_upperSemicontinuousWithinAt (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I))
    (hsc : UpperSemicontinuousWithinAt f I (genInv I f y)) : y ≤ f (genInv I f y) := by
  by_contra! hlt
  have hev : ∀ᶠ x in 𝓝[≠] (genInv I f y), f x < y := (hsc y hlt).filter_mono <| by
    rw [nhdsWithin_eq_nhds.mpr (hI.isOpen.mem_nhds (genInv_mem hI hf hy))]; exact nhdsWithin_le_nhds
  exact ((frequently_nhdsNE_genInv_le_and_ge hI hf hy).2.and_eventually hev).exists.elim
    fun _ ⟨h1, h2⟩ ↦ h1.not_gt h2
/-- Upper semicontinuity at `genInv I f y` gives `y ≤ f (genInv I f y)`. -/
theorem le_apply_genInv_of_upperSemicontinuousAt (hI : Real.IsOpenInterval I)
    (hf : IsStrictMonoOn I f) {y : ℝ} (hy : y ∈ convexHull ℝ (f '' I))
    (hsc : UpperSemicontinuousAt f (genInv I f y)) : y ≤ f (genInv I f y) :=
  le_apply_genInv_of_upperSemicontinuousWithinAt hI hf hy (hsc.upperSemicontinuousWithinAt I)
/-- Existence, uniqueness, continuity, same-sense monotonicity, range right-inverse property,
bounded `liminf`/`limsup` sandwich, and semicontinuity bounds for the generalized left inverse. -/
theorem existsUnique_monotone_leftInv (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) :
    ∃ g : ℝ → ℝ, Set.MapsTo g (convexHull ℝ (f '' I)) I ∧
      IsMonoOn (convexHull ℝ (f '' I)) g ∧ (∀ x ∈ I, g (f x) = x) ∧
      (StrictMonoOn f I → MonotoneOn g (convexHull ℝ (f '' I))) ∧
      (StrictAntiOn f I → AntitoneOn g (convexHull ℝ (f '' I))) ∧
      ContinuousOn g (convexHull ℝ (f '' I)) ∧ (∀ y ∈ f '' I, f (g y) = y) ∧
      (∀ y ∈ convexHull ℝ (f '' I), Filter.IsBoundedUnder (· ≥ ·) (𝓝[≠] (g y)) f ∧
        Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] (g y)) f ∧
        Filter.liminf f (𝓝[≠] (g y)) ≤ y ∧ y ≤ Filter.limsup f (𝓝[≠] (g y))) ∧
      (∀ y ∈ convexHull ℝ (f '' I), LowerSemicontinuousAt f (g y) → f (g y) ≤ y) ∧
      (∀ y ∈ convexHull ℝ (f '' I), UpperSemicontinuousAt f (g y) → y ≤ f (g y)) ∧
      ∀ g' : ℝ → ℝ, Set.MapsTo g' (convexHull ℝ (f '' I)) I →
        IsMonoOn (convexHull ℝ (f '' I)) g' → (∀ x ∈ I, g' (f x) = x) →
        Set.EqOn g' g (convexHull ℝ (f '' I)) :=
  ⟨genInv I f, fun _ hy ↦ genInv_mem hI hf hy, isMonoOn_genInv hI hf,
    fun _ hx ↦ genInv_apply_self hI hf hx, monotoneOn_genInv, antitoneOn_genInv hI,
    continuousOn_genInv hI hf, fun _ hy ↦ apply_genInv_of_mem_image hI hf hy,
    fun _ hy ↦ ⟨isBoundedUnder_ge_nhdsNE_genInv hI hf hy,
      isBoundedUnder_le_nhdsNE_genInv hI hf hy,
      liminf_nhdsNE_le_and_le_limsup_nhdsNE_genInv hI hf hy⟩,
    fun _ hy hsc ↦ apply_genInv_le_of_lowerSemicontinuousAt hI hf hy hsc,
    fun _ hy hsc ↦ le_apply_genInv_of_upperSemicontinuousAt hI hf hy hsc,
    fun _ hmaps hmono hleft ↦ eqOn_genInv_of_isMonoOn_leftInv hI hf hmaps hmono hleft⟩
theorem genInv_subinterval_eq_of_mem_convexHull {I₀ : Set ℝ} (hI : Real.IsOpenInterval I)
    (hI₀ : Real.IsOpenInterval I₀) (hsub : I₀ ⊆ I) (hf : IsStrictMonoOn I f) {y : ℝ}
    (hy : y ∈ convexHull ℝ (f '' I₀)) : genInv I₀ f y = genInv I f y := by
  have hch_sub : convexHull ℝ (f '' I₀) ⊆ convexHull ℝ (f '' I) :=
    convexHull_mono (Set.image_mono hsub)
  have hmaps : Set.MapsTo (genInv I f) (convexHull ℝ (f '' I₀)) I₀ := fun z hz ↦ by
    obtain ⟨x₁, hx₁, x₂, hx₂, hfx₁, hzx₂⟩ := mem_convexHull_image_iff.mp hz
    have h1I := subset_convexHull ℝ (f '' I) ⟨x₁, hsub hx₁, rfl⟩
    have h2I := subset_convexHull ℝ (f '' I) ⟨x₂, hsub hx₂, rfl⟩
    rcases hf with hm | ha
    · have hle1 := monotoneOn_genInv hm h1I (hch_sub hz) hfx₁
      have hle2 := monotoneOn_genInv hm (hch_sub hz) h2I hzx₂
      rw [genInv_apply_self hI (Or.inl hm) (hsub hx₁)] at hle1
      rw [genInv_apply_self hI (Or.inl hm) (hsub hx₂)] at hle2
      exact hI₀.ordConnected.out hx₁ hx₂ ⟨hle1, hle2⟩
    · have hle1 := antitoneOn_genInv hI ha (hch_sub hz) h2I hzx₂
      have hle2 := antitoneOn_genInv hI ha h1I (hch_sub hz) hfx₁
      rw [genInv_apply_self hI (Or.inr ha) (hsub hx₂)] at hle1
      rw [genInv_apply_self hI (Or.inr ha) (hsub hx₁)] at hle2
      exact hI₀.ordConnected.out hx₂ hx₁ ⟨hle1, hle2⟩
  exact (eqOn_genInv_of_isMonoOn_leftInv hI₀ (hf.mono hsub) hmaps
    ((isMonoOn_genInv hI hf).imp (fun h ↦ h.mono hch_sub) (fun h ↦ h.mono hch_sub))
    (fun x hx ↦ genInv_apply_self hI hf (hsub hx)) hy).symm
theorem genInv_subinterval_eq {I₀ : Set ℝ} (hI : Real.IsOpenInterval I)
    (hI₀ : Real.IsOpenInterval I₀) (hsub : I₀ ⊆ I) (hf : IsStrictMonoOn I f) {y : ℝ}
    (hy : y ∈ f '' I₀) : genInv I₀ f y = genInv I f y :=
  genInv_subinterval_eq_of_mem_convexHull hI hI₀ hsub hf (subset_convexHull ℝ (f '' I₀) hy)
end GenInvProps
@[simp] theorem genInv_id {I : Set ℝ} {y : ℝ} (hy : y ∈ I) : genInv I id y = y := by
  have hm : StrictMonoOn id I := fun _ _ _ _ h ↦ h; rw [genInv_eq_of_strictMonoOn hm]
  exact le_antisymm (csSup_le ⟨y, hy, le_rfl⟩ fun _ hz ↦ hz.2)
    (le_csSup ⟨y, fun _ hz ↦ hz.2⟩ ⟨hy, le_rfl⟩)
/-- Discontinuous strictly increasing jump-linear benchmark `x ↦ if x < 0 then x else x + 1`. -/
noncomputable def jumpLinearBenchmark (x : ℝ) : ℝ := if x < 0 then x else x + 1
theorem jumpLinearBenchmark_def (x : ℝ) :
    jumpLinearBenchmark x = if x < 0 then x else x + 1 := rfl
/-- `jumpLinearBenchmark` is strictly increasing on `(-1, 1)`, discontinuous at `0`, takes gap
value `1 / 2 ∈ convexHull ℝ (f '' (-1, 1)) \ (f '' (-1, 1))`, and maps `1 / 2` to `0`. -/
theorem jumpLinearBenchmark_spec :
    StrictMonoOn jumpLinearBenchmark (Set.Ioo (-1 : ℝ) 1) ∧
    ¬ ContinuousAt jumpLinearBenchmark 0 ∧
    (1 / 2 : ℝ) ∈ convexHull ℝ (jumpLinearBenchmark '' Set.Ioo (-1 : ℝ) 1) ∧
    (1 / 2 : ℝ) ∉ jumpLinearBenchmark '' Set.Ioo (-1 : ℝ) 1 ∧
    genInv (Set.Ioo (-1 : ℝ) 1) jumpLinearBenchmark (1 / 2) = 0 := by
  have hmono : StrictMonoOn jumpLinearBenchmark (Set.Ioo (-1 : ℝ) 1) := by
    intro a _ b _ hab; simp only [jumpLinearBenchmark_def]; split_ifs <;> linarith
  refine ⟨hmono, fun hcont ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
    let x : ℝ := -(min δ 1 / 2)
    have hx_neg : x < 0 := neg_lt_zero.mpr (half_pos (lt_min hδ zero_lt_one))
    have hlt := hdist <| by
      rw [Real.dist_eq, sub_zero, abs_of_neg hx_neg]; dsimp [x]; rw [neg_neg]
      exact (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
    simp only [jumpLinearBenchmark_def, hx_neg, ↓reduceIte, lt_irrefl, zero_add,
      Real.dist_eq] at hlt
    rw [abs_of_neg (by linarith)] at hlt; linarith
  · refine mem_convexHull_image_iff.mpr ⟨-1 / 2, ⟨by norm_num, by norm_num⟩,
      1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp [jumpLinearBenchmark_def] <;> norm_num
  · rintro ⟨x, _, hfx⟩; simp only [jumpLinearBenchmark_def] at hfx; split_ifs at hfx <;> linarith
  · rw [genInv_eq_of_strictMonoOn hmono]
    have hset : {x ∈ Set.Ioo (-1 : ℝ) 1 | jumpLinearBenchmark x ≤ 1 / 2} = Set.Ioo (-1 : ℝ) 0 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, jumpLinearBenchmark_def]
      refine ⟨fun ⟨⟨hx1, _⟩, hle⟩ ↦ ?_, fun ⟨hx1, hx0⟩ ↦ ⟨⟨hx1, by linarith⟩, ?_⟩⟩
      · split_ifs at hle with hx0; exacts [⟨hx1, hx0⟩, by linarith]
      · simp only [hx0, ↓reduceIte]; linarith
    rw [hset, csSup_Ioo (by norm_num : (-1 : ℝ) < 0)]

/-! ### 3. Generalized Bajraktarević Means and Equality Predicates -/

/-- Strict positivity `0 < p i x` for all `i` and all `x ∈ I`. -/
def IsPosWeightOn {n : ℕ} (I : Set ℝ) (p : Fin n → ℝ → ℝ) : Prop := ∀ i, ∀ x ∈ I, 0 < p i x
theorem isPosWeightOn_def {n : ℕ} (I : Set ℝ) (p : Fin n → ℝ → ℝ) :
    IsPosWeightOn I p = (∀ i, ∀ x ∈ I, 0 < p i x) := rfl
@[simp, grind =] theorem isPosWeightOn_iff {n : ℕ} {I : Set ℝ} {p : Fin n → ℝ → ℝ} :
    IsPosWeightOn I p ↔ ∀ i, ∀ x ∈ I, 0 < p i x := Iff.rfl
theorem IsPosWeightOn.mono {n : ℕ} {I J : Set ℝ} {p : Fin n → ℝ → ℝ} (hp : IsPosWeightOn I p)
    (hJI : J ⊆ I) : IsPosWeightOn J p := fun i x hx ↦ hp i x (hJI hx)
/-- Total weight sum $p_0(x) = \sum_{i} p_i(x)$. -/
def weightSum {n : ℕ} (p : Fin n → ℝ → ℝ) (x : ℝ) : ℝ := ∑ i, p i x
theorem weightSum_def {n : ℕ} (p : Fin n → ℝ → ℝ) (x : ℝ) : weightSum p x = ∑ i, p i x := rfl
@[simp, grind =] theorem weightSum_apply {n : ℕ} (p : Fin n → ℝ → ℝ) (x : ℝ) :
    weightSum p x = ∑ i, p i x := rfl
theorem weightSum_pos {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {p : Fin n → ℝ → ℝ}
    (hp : IsPosWeightOn I p) {x : ℝ} (hx : x ∈ I) : 0 < weightSum p x :=
  Finset.sum_pos (fun i _ ↦ hp i x hx) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
/-- Ratio $r_0(x) = q_0(x) / p_0(x)$ of the total weight sums of `q` and `p`. -/
noncomputable def weightRatio {n : ℕ} (p q : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  weightSum q x / weightSum p x
theorem weightRatio_def {n : ℕ} (p q : Fin n → ℝ → ℝ) (x : ℝ) :
    weightRatio p q x = weightSum q x / weightSum p x := rfl
@[simp, grind =] theorem weightRatio_apply {n : ℕ} (p q : Fin n → ℝ → ℝ) (x : ℝ) :
    weightRatio p q x = weightSum q x / weightSum p x := rfl
theorem weightRatio_pos {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {p q : Fin n → ℝ → ℝ}
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q) {x : ℝ} (hx : x ∈ I) :
    0 < weightRatio p q x := div_pos (weightSum_pos hn hq hx) (weightSum_pos hn hp hx)
/-- Weighted generator average $R_{f,p}(x) = (\sum_i p_i(x_i) f(x_i)) / \sum_i p_i(x_i)$. -/
noncomputable def weightedRatio {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i)
theorem weightedRatio_def {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    weightedRatio f p x = (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) := rfl
@[simp, grind =] theorem weightedRatio_apply {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    (x : Fin n → ℝ) : weightedRatio f p x = (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) := rfl
/-- The $n$-variable generalized Bajraktarević mean $A_{f,p}(x) = f^{(-1)}(R_{f,p}(x))$ on $I$. -/
noncomputable def bajraktarevicMean {n : ℕ} (I : Set ℝ) (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    (x : Fin n → ℝ) : ℝ := genInv I f (weightedRatio f p x)
theorem bajraktarevicMean_def {n : ℕ} (I : Set ℝ) (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    (x : Fin n → ℝ) : bajraktarevicMean I f p x = genInv I f (weightedRatio f p x) := rfl
@[simp, grind =] theorem bajraktarevicMean_apply {n : ℕ} (I : Set ℝ) (f : ℝ → ℝ)
    (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    bajraktarevicMean I f p x = genInv I f (weightedRatio f p x) := rfl
/-- The $n$-fold Cartesian power $I^n \subseteq \mathbb{R}^n$. -/
def boxSet (n : ℕ) (I : Set ℝ) : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ I
theorem boxSet_def (n : ℕ) (I : Set ℝ) : boxSet n I = Set.univ.pi fun _ ↦ I := rfl
@[simp, grind =] theorem mem_boxSet {n : ℕ} {I : Set ℝ} {x : Fin n → ℝ} :
    x ∈ boxSet n I ↔ ∀ i, x i ∈ I := by simp [boxSet_def]
theorem isOpen_boxSet {n : ℕ} {I : Set ℝ} (hI : IsOpen I) : IsOpen (boxSet n I) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ hI
/-- Constant diagonal vector $(x, \dots, x) \in \mathbb{R}^n$. -/
def diagVec (n : ℕ) (x : ℝ) : Fin n → ℝ := fun _ ↦ x
theorem diagVec_def (n : ℕ) (x : ℝ) : diagVec n x = fun _ ↦ x := rfl
@[simp, grind =] theorem diagVec_apply (n : ℕ) (x : ℝ) (i : Fin n) : diagVec n x i = x := rfl
theorem diagVec_mem_boxSet {n : ℕ} {I : Set ℝ} {x : ℝ} (hx : x ∈ I) :
    diagVec n x ∈ boxSet n I := mem_boxSet.mpr fun _ ↦ hx
/-- Diagonal $\mathrm{diag}(I^n) = \{(x, \dots, x) \in \mathbb{R}^n \mid x \in I\}$. -/
def diagSet (n : ℕ) (I : Set ℝ) : Set (Fin n → ℝ) := diagVec n '' I
theorem diagSet_def (n : ℕ) (I : Set ℝ) : diagSet n I = diagVec n '' I := rfl
@[simp, grind =] theorem mem_diagSet {n : ℕ} {I : Set ℝ} {v : Fin n → ℝ} :
    v ∈ diagSet n I ↔ ∃ x ∈ I, diagVec n x = v := Iff.rfl
theorem diagSet_subset_boxSet {n : ℕ} (I : Set ℝ) : diagSet n I ⊆ boxSet n I := by
  rintro _ ⟨x, hx, rfl⟩; exact diagVec_mem_boxSet hx
/-- Diagonalization $F^\Delta(x) = F(x, \dots, x)$ of $F : \mathbb{R}^n \to \mathbb{R}$. -/
def diagOf {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : ℝ) : ℝ := F (diagVec n x)
theorem diagOf_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : ℝ) : diagOf F x = F (diagVec n x) := rfl
@[simp, grind =] theorem diagOf_apply {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : ℝ) :
    diagOf F x = F (diagVec n x) := rfl
/-- Agreement of `F` and `G` on an open subset `U ⊆ boxSet n I` containing `diagSet n I`. -/
def LocallyEqualOn {n : ℕ} (I : Set ℝ) (F G : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ boxSet n I ∧ diagSet n I ⊆ U ∧ Set.EqOn F G U
theorem locallyEqualOn_def {n : ℕ} (I : Set ℝ) (F G : (Fin n → ℝ) → ℝ) : LocallyEqualOn I F G =
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ boxSet n I ∧ diagSet n I ⊆ U ∧ Set.EqOn F G U := rfl
@[simp, grind =] theorem locallyEqualOn_iff {n : ℕ} {I : Set ℝ} {F G : (Fin n → ℝ) → ℝ} :
    LocallyEqualOn I F G ↔
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ boxSet n I ∧ diagSet n I ⊆ U ∧ Set.EqOn F G U :=
  Iff.rfl
theorem LocallyEqualOn.symm {n : ℕ} {I : Set ℝ} {F G : (Fin n → ℝ) → ℝ}
    (h : LocallyEqualOn I F G) : LocallyEqualOn I G F :=
  let ⟨U, hUo, hUb, hd, heq⟩ := h; ⟨U, hUo, hUb, hd, heq.symm⟩
theorem LocallyEqualOn.trans {n : ℕ} {I : Set ℝ} {F G H : (Fin n → ℝ) → ℝ}
    (hFG : LocallyEqualOn I F G) (hGH : LocallyEqualOn I G H) : LocallyEqualOn I F H :=
  let ⟨U₁, hU₁o, hU₁b, hd₁, heq₁⟩ := hFG; let ⟨U₂, hU₂o, _, hd₂, heq₂⟩ := hGH
  ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, Set.inter_subset_left.trans hU₁b,
    Set.subset_inter hd₁ hd₂, fun _ hx ↦ (heq₁ hx.1).trans (heq₂ hx.2)⟩
/-- Agreement of `F` and `G` on all of `boxSet n I`. -/
def GloballyEqualOn {n : ℕ} (I : Set ℝ) (F G : (Fin n → ℝ) → ℝ) : Prop := Set.EqOn F G (boxSet n I)
theorem globallyEqualOn_def {n : ℕ} (I : Set ℝ) (F G : (Fin n → ℝ) → ℝ) :
    GloballyEqualOn I F G = Set.EqOn F G (boxSet n I) := rfl
@[simp, grind =] theorem globallyEqualOn_iff {n : ℕ} {I : Set ℝ} {F G : (Fin n → ℝ) → ℝ} :
    GloballyEqualOn I F G ↔ Set.EqOn F G (boxSet n I) := Iff.rfl
theorem GloballyEqualOn.symm {n : ℕ} {I : Set ℝ} {F G : (Fin n → ℝ) → ℝ}
    (h : GloballyEqualOn I F G) : GloballyEqualOn I G F := Set.EqOn.symm h
theorem GloballyEqualOn.locallyEqualOn {n : ℕ} {I : Set ℝ} {F G : (Fin n → ℝ) → ℝ}
    (hFG : GloballyEqualOn I F G) (hI : IsOpen I) : LocallyEqualOn I F G :=
  ⟨boxSet n I, isOpen_boxSet hI, Subset.rfl, diagSet_subset_boxSet I, hFG⟩
/-- `F` has `i`th first-order partial derivative `d` at `x : Fin n → ℝ`. -/
def HasPartialDerivAt {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (d : ℝ) (x : Fin n → ℝ) : Prop :=
  HasDerivAt (fun t ↦ F (Function.update x i t)) d (x i)
theorem hasPartialDerivAt_def {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (d : ℝ) (x : Fin n → ℝ) :
    HasPartialDerivAt i F d x = HasDerivAt (fun t ↦ F (Function.update x i t)) d (x i) := rfl
@[simp, grind =] theorem hasPartialDerivAt_iff {n : ℕ} {i : Fin n} {F : (Fin n → ℝ) → ℝ} {d : ℝ}
    {x : Fin n → ℝ} :
    HasPartialDerivAt i F d x ↔ HasDerivAt (fun t ↦ F (Function.update x i t)) d (x i) := Iff.rfl
/-- Value of the `i`th first-order partial derivative $\partial_i F(x)$. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t ↦ F (Function.update x i t)) (x i)
theorem partialDeriv_def {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i F x = deriv (fun t ↦ F (Function.update x i t)) (x i) := rfl
@[simp, grind =] theorem partialDeriv_apply {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : partialDeriv i F x = deriv (fun t ↦ F (Function.update x i t)) (x i) := rfl
theorem HasPartialDerivAt.partialDeriv_eq {n : ℕ} {i : Fin n} {F : (Fin n → ℝ) → ℝ} {d : ℝ}
    {x : Fin n → ℝ} (h : HasPartialDerivAt i F d x) : partialDeriv i F x = d := h.deriv
/-- Canonical relation `0 < c * f x + d`, `g x = (a * f x + b) / (c * f x + d)`, and
`q i x = (c * f x + d) * p i x` on `I`. -/
def IsCanonicalRelOn {n : ℕ} (I : Set ℝ) (f g : ℝ → ℝ) (p q : Fin n → ℝ → ℝ) (a b c d : ℝ) : Prop :=
  (∀ x ∈ I, 0 < c * f x + d) ∧ (∀ x ∈ I, g x = (a * f x + b) / (c * f x + d)) ∧
    ∀ i, ∀ x ∈ I, q i x = (c * f x + d) * p i x
theorem isCanonicalRelOn_def {n : ℕ} (I : Set ℝ) (f g : ℝ → ℝ) (p q : Fin n → ℝ → ℝ)
    (a b c d : ℝ) : IsCanonicalRelOn I f g p q a b c d = ((∀ x ∈ I, 0 < c * f x + d) ∧
      (∀ x ∈ I, g x = (a * f x + b) / (c * f x + d)) ∧
      ∀ i, ∀ x ∈ I, q i x = (c * f x + d) * p i x) := rfl
@[simp, grind =] theorem isCanonicalRelOn_iff {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} {a b c d : ℝ} : IsCanonicalRelOn I f g p q a b c d ↔
      (∀ x ∈ I, 0 < c * f x + d) ∧ (∀ x ∈ I, g x = (a * f x + b) / (c * f x + d)) ∧
      ∀ i, ∀ x ∈ I, q i x = (c * f x + d) * p i x := Iff.rfl
theorem IsCanonicalRelOn.mono {n : ℕ} {I J : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    {a b c d : ℝ} (h : IsCanonicalRelOn I f g p q a b c d) (hJI : J ⊆ I) :
    IsCanonicalRelOn J f g p q a b c d :=
  ⟨fun x hx ↦ h.1 x (hJI hx), fun x hx ↦ h.2.1 x (hJI hx), fun i x hx ↦ h.2.2 i x (hJI hx)⟩
theorem IsCanonicalRelOn.isPosWeightOn {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    {a b c d : ℝ} (h : IsCanonicalRelOn I f g p q a b c d) (hp : IsPosWeightOn I p) :
    IsPosWeightOn I q :=
  fun i x hx ↦ h.2.2 i x hx ▸ mul_pos (h.1 x hx) (hp i x hx)

/-! ### 4. Preliminary Theorems on Generalized Bajraktarević Means -/

section MeanProps
variable {n : ℕ}
private lemma sum_eval_pos (hn : 1 ≤ n) {I : Set ℝ} {p : Fin n → ℝ → ℝ} (hp : IsPosWeightOn I p)
    {x : Fin n → ℝ} (hx : x ∈ boxSet n I) : 0 < ∑ i, p i (x i) :=
  Finset.sum_pos (fun i _ ↦ hp i (x i) (mem_boxSet.mp hx i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
private lemma sum_mul_sub_eq (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (w : ℝ) :
    ∑ i, p i (x i) * (w - f (x i)) = (∑ i, p i (x i)) * w - ∑ i, p i (x i) * f (x i) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
private lemma le_weightedRatio_of_forall_le (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) {c : ℝ}
    (hc : ∀ i, c ≤ f (x i)) : c ≤ weightedRatio f p x := by
  rw [weightedRatio_def, le_div_iff₀ (sum_eval_pos hn hp hx), mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc i)
    (hp i (x i) (mem_boxSet.mp hx i)).le
private lemma weightedRatio_le_of_forall_le (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) {c : ℝ}
    (hc : ∀ i, f (x i) ≤ c) : weightedRatio f p x ≤ c := by
  rw [weightedRatio_def, div_le_iff₀ (sum_eval_pos hn hp hx), mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc i)
    (hp i (x i) (mem_boxSet.mp hx i)).le
/-- For `1 ≤ n`, positive weights `p` on `I`, and `x ∈ boxSet n I`, `weightedRatio f p x` belongs
to `convexHull ℝ (f '' I)`. -/
theorem weightedRatio_mem_convexHull (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ} {p : Fin n → ℝ → ℝ}
    (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) :
    weightedRatio f p x ∈ convexHull ℝ (f '' I) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_min_image Finset.univ (fun i ↦ f (x i)) hne
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_max_image Finset.univ (fun i ↦ f (x i)) hne
  exact mem_convexHull_image_iff.mpr ⟨x i₁, mem_boxSet.mp hx i₁, x i₂, mem_boxSet.mp hx i₂,
    le_weightedRatio_of_forall_le hn hp hx fun i ↦ hi₁ i (Finset.mem_univ i),
    weightedRatio_le_of_forall_le hn hp hx fun i ↦ hi₂ i (Finset.mem_univ i)⟩
/-- Well-definedness: for `x ∈ boxSet n I`, `bajraktarevicMean I f p x ∈ I`. -/
theorem bajraktarevicMean_mem (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ} {p : Fin n → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) (hp : IsPosWeightOn I p)
    {x : Fin n → ℝ} (hx : x ∈ boxSet n I) : bajraktarevicMean I f p x ∈ I :=
  genInv_mem hI hf (weightedRatio_mem_convexHull hn hp hx)
/-- Internality: `min x ≤ bajraktarevicMean I f p x ≤ max x` for all `x ∈ boxSet n I`. -/
theorem inf_le_bajraktarevicMean_and_le_sup (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤ bajraktarevicMean I f p x ∧
      bajraktarevicMean I f p x ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne x; let M : ℝ := Finset.univ.sup' hne x
  obtain ⟨i₁, _, hm_eq⟩ := Finset.exists_mem_eq_inf' hne x
  obtain ⟨i₂, _, hM_eq⟩ := Finset.exists_mem_eq_sup' hne x
  have hmI : m ∈ I := by dsimp [m]; rw [hm_eq]; exact mem_boxSet.mp hx i₁
  have hMI : M ∈ I := by dsimp [M]; rw [hM_eq]; exact mem_boxSet.mp hx i₂
  have hR_ch := weightedRatio_mem_convexHull (f := f) hn hp hx
  have hfm_ch := subset_convexHull ℝ (f '' I) ⟨m, hmI, rfl⟩
  have hfM_ch := subset_convexHull ℝ (f '' I) ⟨M, hMI, rfl⟩
  rcases hf with hinc | hdec
  · have h1 := monotoneOn_genInv hinc hfm_ch hR_ch (le_weightedRatio_of_forall_le hn hp hx
      fun i ↦ hinc.monotoneOn hmI (mem_boxSet.mp hx i) (Finset.inf'_le x (Finset.mem_univ i)))
    have h2 := monotoneOn_genInv hinc hR_ch hfM_ch (weightedRatio_le_of_forall_le hn hp hx
      fun i ↦ hinc.monotoneOn (mem_boxSet.mp hx i) hMI (Finset.le_sup' x (Finset.mem_univ i)))
    rw [genInv_apply_self hI (Or.inl hinc) hmI] at h1
    rw [genInv_apply_self hI (Or.inl hinc) hMI] at h2; exact ⟨h1, h2⟩
  · have h1 := antitoneOn_genInv hI hdec hR_ch hfm_ch (weightedRatio_le_of_forall_le hn hp hx
      fun i ↦ hdec.antitoneOn hmI (mem_boxSet.mp hx i) (Finset.inf'_le x (Finset.mem_univ i)))
    have h2 := antitoneOn_genInv hI hdec hfM_ch hR_ch (le_weightedRatio_of_forall_le hn hp hx
      fun i ↦ hdec.antitoneOn (mem_boxSet.mp hx i) hMI (Finset.le_sup' x (Finset.mem_univ i)))
    rw [genInv_apply_self hI (Or.inr hdec) hmI] at h1
    rw [genInv_apply_self hI (Or.inr hdec) hMI] at h2; exact ⟨h1, h2⟩
/-- Reflexivity on the diagonal: `bajraktarevicMean I f p (diagVec n x) = x` for `x ∈ I`. -/
theorem bajraktarevicMean_diagVec (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ} {p : Fin n → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) {x : ℝ}
    (hx : x ∈ I) : bajraktarevicMean I f p (diagVec n x) = x := by
  have hR : weightedRatio f p (diagVec n x) = f x := by
    simp only [weightedRatio_def, diagVec_apply, ← Finset.sum_mul]
    exact mul_div_cancel_left₀ (f x) (weightSum_pos hn hp hx).ne'
  rw [bajraktarevicMean_def, hR, genInv_apply_self hI hf hx]
/-- With `f = id`, `bajraktarevicMean I id p x` equals `weightedRatio id p x` on `boxSet n I`. -/
theorem bajraktarevicMean_id (hn : 1 ≤ n) {I : Set ℝ} {p : Fin n → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) :
    bajraktarevicMean I id p x = weightedRatio id p x := by
  have hch := weightedRatio_mem_convexHull (f := id) hn hp hx
  rw [Set.image_id, hI.convex.convexHull_eq] at hch; exact genInv_id hch
/-- Subinterval invariance of `bajraktarevicMean` on `boxSet n I₀` for `I₀ ⊆ I`. -/
theorem bajraktarevicMean_subinterval_eq (hn : 1 ≤ n) {I I₀ : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hI₀ : Real.IsOpenInterval I₀) (hsub : I₀ ⊆ I)
    (hf : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I₀) :
    bajraktarevicMean I₀ f p x = bajraktarevicMean I f p x :=
  genInv_subinterval_eq_of_mem_convexHull hI hI₀ hsub hf
    (weightedRatio_mem_convexHull hn (hp.mono hsub) hx)
/-- Order-separation characterization of `y = bajraktarevicMean I f p x` for `StrictMonoOn f I`. -/
theorem eq_bajraktarevicMean_iff_of_strictMonoOn (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : StrictMonoOn f I)
    (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) {y : ℝ} :
    y = bajraktarevicMean I f p x ↔
      (∀ z ∈ I, z < y → ∑ i, p i (x i) * (f z - f (x i)) < 0) ∧
      (∀ z ∈ I, y < z → 0 < ∑ i, p i (x i) * (f z - f (x i))) := by
  have hpos : 0 < ∑ i, p i (x i) := sum_eval_pos hn hp hx
  have hR_ch := weightedRatio_mem_convexHull (f := f) hn hp hx
  have hlt_sum : ∀ {z : ℝ}, z ∈ I → z < bajraktarevicMean I f p x →
      ∑ i, p i (x i) * (f z - f (x i)) < 0 := fun {z} hzI hlt ↦ by
    have := (lt_div_iff₀ hpos).mp (apply_lt_of_lt_genInv_of_strictMonoOn hf hzI hR_ch hlt)
    rw [sum_mul_sub_eq]; linarith [mul_comm (f z) (∑ i, p i (x i))]
  have hgt_sum : ∀ {z : ℝ}, z ∈ I → bajraktarevicMean I f p x < z →
      0 < ∑ i, p i (x i) * (f z - f (x i)) := fun {z} hzI hgt ↦ by
    have := (div_lt_iff₀ hpos).mp (lt_apply_of_genInv_lt_of_strictMonoOn hf hzI hR_ch hgt)
    rw [sum_mul_sub_eq]; linarith [mul_comm (f z) (∑ i, p i (x i))]
  refine ⟨by rintro rfl; exact ⟨fun _ hz hlt ↦ hlt_sum hz hlt, fun _ hz hgt ↦ hgt_sum hz hgt⟩, ?_⟩
  rintro ⟨hleft, hright⟩; let m : ℝ := bajraktarevicMean I f p x
  obtain ⟨a, _, b, _, ham, hmb, hIcc⟩ :=
    exists_Icc_subset_of_mem hI (bajraktarevicMean_mem hn hI (Or.inl hf) hp hx)
  rcases lt_trichotomy y m with hlt | heq | hgt
  · let z : ℝ := max a ((y + m) / 2)
    have hzI : z ∈ I := hIcc ⟨le_max_left _ _, (max_lt ham (by linarith)).le.trans hmb.le⟩
    exact False.elim (lt_asymm (hright z hzI (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
      (hlt_sum hzI (max_lt ham (by linarith))))
  · exact heq
  · let z : ℝ := min b ((m + y) / 2)
    have hzI : z ∈ I := hIcc ⟨ham.le.trans (lt_min hmb (by linarith)).le, min_le_left _ _⟩
    exact False.elim (lt_asymm (hleft z hzI (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
      (hgt_sum hzI (lt_min hmb (by linarith))))
theorem bajraktarevicMean_neg_gen {I : Set ℝ} {f : ℝ → ℝ} {p : Fin n → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) :
    Set.EqOn (bajraktarevicMean I (-f) p) (bajraktarevicMean I f p) (boxSet n I) := fun x _ ↦ by
  have hR : weightedRatio (-f) p x = -weightedRatio f p x := by
    simp only [weightedRatio_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div]
  rw [bajraktarevicMean_def, hR, genInv_neg hI hf, bajraktarevicMean_def]
/-- Order-separation characterization of `y = bajraktarevicMean I f p x` for `StrictAntiOn f I`. -/
theorem eq_bajraktarevicMean_iff_of_strictAntiOn (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : StrictAntiOn f I)
    (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) {y : ℝ} :
    y = bajraktarevicMean I f p x ↔
      (∀ z ∈ I, z < y → 0 < ∑ i, p i (x i) * (f z - f (x i))) ∧
      (∀ z ∈ I, y < z → ∑ i, p i (x i) * (f z - f (x i)) < 0) := by
  have hneg : StrictMonoOn (-f) I := hf.neg
  rw [← bajraktarevicMean_neg_gen hI (Or.inr hf) hx,
    eq_bajraktarevicMean_iff_of_strictMonoOn hn hI hneg hp hx]
  have hneg_sum : ∀ z : ℝ, ∑ i, p i (x i) * ((-f) z - (-f) (x i)) =
      -(∑ i, p i (x i) * (f z - f (x i))) := fun z ↦ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
  simp only [hneg_sum, neg_lt_zero, neg_pos]
theorem apply_bajraktarevicMean_of_continuousOn (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) :
    f (bajraktarevicMean I f p x) = weightedRatio f p x :=
  apply_genInv_of_mem_image hI hfm
    (convexHull_image_eq_of_continuousOn hI hfc ▸ weightedRatio_mem_convexHull hn hp hx)
/-- Implicit zero-sum identity for `bajraktarevicMean` under continuity of `f` on `I`. -/
theorem sum_mul_sub_bajraktarevicMean_eq_zero (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) :
    ∑ i, p i (x i) * (f (bajraktarevicMean I f p x) - f (x i)) = 0 := by
  rw [sum_mul_sub_eq, apply_bajraktarevicMean_of_continuousOn hn hI hfc hfm hp hx,
    weightedRatio_def, mul_div_cancel₀ _ (sum_eval_pos hn hp hx).ne', sub_self]
/-- For `y ∈ I` and continuous strictly monotone `f`, `y = bajraktarevicMean I f p x` iff
`∑ i, p i (x i) * (f y - f (x i)) = 0`. -/
theorem eq_bajraktarevicMean_iff_sum_eq_zero (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I)
    {y : ℝ} (hy : y ∈ I) :
    y = bajraktarevicMean I f p x ↔ ∑ i, p i (x i) * (f y - f (x i)) = 0 := by
  refine ⟨fun h ↦ h ▸ sum_mul_sub_bajraktarevicMean_eq_zero hn hI hfc hfm hp hx, fun hsum ↦ ?_⟩
  rw [sum_mul_sub_eq, sub_eq_zero] at hsum
  have hfy : f y = weightedRatio f p x := by
    rw [weightedRatio_def, eq_div_iff (sum_eval_pos hn hp hx).ne', mul_comm]; exact hsum
  rw [← genInv_apply_self hI hfm hy, hfy, bajraktarevicMean_def]
/-- Under continuity of `f` on `I`, `bajraktarevicMean I f p x` is the unique `y ∈ I` satisfying
`∑ i, p i (x i) * (f y - f (x i)) = 0`. -/
theorem existsUnique_mem_sum_mul_sub_eq_zero (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) :
    ∃! y, y ∈ I ∧ ∑ i, p i (x i) * (f y - f (x i)) = 0 :=
  ⟨bajraktarevicMean I f p x, ⟨bajraktarevicMean_mem hn hI hfm hp hx,
    sum_mul_sub_bajraktarevicMean_eq_zero hn hI hfc hfm hp hx⟩,
    fun _ ⟨hy, hsum⟩ ↦ (eq_bajraktarevicMean_iff_sum_eq_zero hn hI hfc hfm hp hx hy).mpr hsum⟩
private lemma canonical_sub_eq {I : Set ℝ} {f g : ℝ → ℝ} {a b c d : ℝ}
    (hden : ∀ x ∈ I, 0 < c * f x + d) (hg : ∀ x ∈ I, g x = (a * f x + b) / (c * f x + d))
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    g v - g u = ((a * d - b * c) * (f v - f u)) / ((c * f v + d) * (c * f u + d)) := by
  rw [hg v hv, hg u hu, div_sub_div _ _ (hden v hv).ne' (hden u hu).ne']; congr 1; ring
private lemma strictAntiOn_of_canonical_neg {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    {a b c d : ℝ} (h : IsCanonicalRelOn I f g p q a b c d) (hm : StrictMonoOn f I)
    (hdet : a * d - b * c < 0) : StrictAntiOn g I := by
  intro u hu v hv huv; rw [← sub_neg, canonical_sub_eq h.1 h.2.1 hu hv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdet (sub_pos.mpr (hm hu hv huv)))
    (mul_pos (h.1 v hv) (h.1 u hu))
private lemma strictMonoOn_of_canonical_pos {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    {a b c d : ℝ} (h : IsCanonicalRelOn I f g p q a b c d) (hm : StrictMonoOn f I)
    (hdet : 0 < a * d - b * c) : StrictMonoOn g I := by
  intro u hu v hv huv; rw [← sub_pos, canonical_sub_eq h.1 h.2.1 hu hv]
  exact div_pos (mul_pos hdet (sub_pos.mpr (hm hu hv huv))) (mul_pos (h.1 v hv) (h.1 u hu))
private lemma isCanonicalRelOn_neg_gen {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    {a b c d : ℝ} (h : IsCanonicalRelOn I f g p q a b c d) :
    IsCanonicalRelOn I (-f) g p q (-a) b (-c) d :=
  ⟨fun z hz ↦ by simpa only [Pi.neg_apply, neg_mul_neg] using h.1 z hz,
   fun z hz ↦ by simpa only [Pi.neg_apply, neg_mul_neg] using h.2.1 z hz,
   fun i z hz ↦ by simpa only [Pi.neg_apply, neg_mul_neg] using h.2.2 i z hz⟩
theorem IsCanonicalRelOn.isStrictMonoOn {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    {a b c d : ℝ} (h : IsCanonicalRelOn I f g p q a b c d) (hf : IsStrictMonoOn I f)
    (habcd : a * d ≠ b * c) : IsStrictMonoOn I g := by
  have hneg : -a * d ≠ b * -c := fun heq ↦ habcd (by linarith)
  exact hf.elim (fun hm ↦ (lt_or_gt_of_ne (sub_ne_zero.mpr habcd)).elim
    (fun hdet ↦ Or.inr (strictAntiOn_of_canonical_neg h hm hdet))
    (fun hdet ↦ Or.inl (strictMonoOn_of_canonical_pos h hm hdet))) fun ha ↦
    (lt_or_gt_of_ne (sub_ne_zero.mpr hneg)).elim
      (fun hdet ↦ Or.inr (strictAntiOn_of_canonical_neg (isCanonicalRelOn_neg_gen h) ha.neg hdet))
      (fun hdet ↦ Or.inl (strictMonoOn_of_canonical_pos (isCanonicalRelOn_neg_gen h) ha.neg hdet))
/-- Sufficiency of the canonical relation: if `(f, p)` and `(g, q)` satisfy `IsCanonicalRelOn`
with `a * d ≠ b * c` on `I`, then `bajraktarevicMean I f p` and `bajraktarevicMean I g q` are
globally equal on `I^n`. -/
theorem globallyEqualOn_of_isCanonicalRelOn (hn : 1 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} {a b c d : ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hp : IsPosWeightOn I p) (habcd : a * d ≠ b * c) (hrel : IsCanonicalRelOn I f g p q a b c d) :
    GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) := by
  have hmono_case : ∀ (f₁ : ℝ → ℝ) (a₁ c₁ : ℝ), StrictMonoOn f₁ I → a₁ * d ≠ b * c₁ →
      IsCanonicalRelOn I f₁ g p q a₁ b c₁ d →
      GloballyEqualOn I (bajraktarevicMean I f₁ p) (bajraktarevicMean I g q) := by
    intro f₁ a₁ c₁ hm habcd₁ hrel₁ x hx; have hq : IsPosWeightOn I q := hrel₁.isPosWeightOn hp
    have hsum_rel : ∀ z ∈ I, ∑ i, q i (x i) * (g z - g (x i)) =
        ((a₁ * d - b * c₁) / (c₁ * f₁ z + d)) * ∑ i, p i (x i) * (f₁ z - f₁ (x i)) := by
      intro z hzI; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxi : x i ∈ I := mem_boxSet.mp hx i
      have hd_xi := (hrel₁.1 (x i) hxi).ne'; have hd_z := (hrel₁.1 z hzI).ne'
      rw [hrel₁.2.2 i (x i) hxi, canonical_sub_eq hrel₁.1 hrel₁.2.1 hxi hzI]
      field_simp [hd_xi, hd_z]
    obtain ⟨hl, hr⟩ := (eq_bajraktarevicMean_iff_of_strictMonoOn hn hI hm hp hx).mp rfl
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr habcd₁) with hdet | hdet
    · refine (eq_bajraktarevicMean_iff_of_strictAntiOn hn hI
        (strictAntiOn_of_canonical_neg hrel₁ hm hdet) hq hx).mpr ⟨fun z hzI hlt ↦ ?_,
        fun z hzI hgt ↦ ?_⟩ <;> rw [hsum_rel z hzI]
      · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hdet (hrel₁.1 z hzI)) (hl z hzI hlt)
      · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hdet (hrel₁.1 z hzI)) (hr z hzI hgt)
    · refine (eq_bajraktarevicMean_iff_of_strictMonoOn hn hI
        (strictMonoOn_of_canonical_pos hrel₁ hm hdet) hq hx).mpr ⟨fun z hzI hlt ↦ ?_,
        fun z hzI hgt ↦ ?_⟩ <;> rw [hsum_rel z hzI]
      · exact mul_neg_of_pos_of_neg (div_pos hdet (hrel₁.1 z hzI)) (hl z hzI hlt)
      · exact mul_pos (div_pos hdet (hrel₁.1 z hzI)) (hr z hzI hgt)
  rcases hf with hm | ha
  · exact hmono_case f a c hm habcd hrel
  · intro x hx; rw [← bajraktarevicMean_neg_gen hI (Or.inr ha) hx]
    exact hmono_case (-f) (-a) (-c) ha.neg (fun h ↦ habcd (by linarith))
      (isCanonicalRelOn_neg_gen hrel) hx
end MeanProps
end Papers.arxiv_2410_16074
