module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nira Dyn, Elza Farkhi, and Alona Mokhov,
   "Metrically differentiable set-valued functions and their local linear approximants",
   arXiv:2403.02858 (v1), https://arxiv.org/abs/2403.02858. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2403_02858.LinearApproximant

/-!
# Piecewise Non-Convex Example of Strong Metric Differentiability

This module constructs the piecewise non-convex multifunction $F : [-1, 1] \to \mathcal{K}_1$
given by $F(x) = [0, 2 - x^2]$ for $x \in [-1, 0]$ and $F(x) = [0, 2 + x] \cup \{-x^2\}$ for
$x \in [0, 1]$ (`SetValuedMap.strongPiecewiseSVF` on `TopologicalSpace.NonemptyCompacts ℝ` and
`SetValuedMap.strongPiecewiseEuclideanSVF` on `SetValuedMap.EuclideanCompacts 1`), computes all
one-sided anchored metric divided differences and derivatives at $0$, proves two-sided strong
metric differentiability at $0$, evaluates the local metric linear approximant $L^M F$, and
establishes the exact quadratic Hausdorff approximation error
$\mathrm{haus}(F(h), L^M F(h)) = h^2$ for $|h| \le 1$.

## Main declarations

- `SetValuedMap.strongPiecewiseSVF`, `SetValuedMap.strongPiecewiseEuclideanSVF`,
  `SetValuedMap.coe_strongPiecewiseSVF_of_mem_Icc_neg_one_zero`,
  `SetValuedMap.coe_strongPiecewiseSVF_of_mem_Icc_zero_one`,
  `SetValuedMap.coe_strongPiecewiseSVF_zero`,
  `SetValuedMap.not_convex_strongPiecewiseSVF_of_mem_Ioc`: the piecewise multifunction on
  `NonemptyCompacts ℝ` and `EuclideanCompacts 1`, its closed-form values on $[-1, 0]$ and $[0, 1]$,
  and non-convexity on $(0, 1]$.
- `SetValuedMap.anchoredDividedDiffSet_strongPiecewiseSVF_right_of_mem_Ioo`,
  `SetValuedMap.anchoredDividedDiffSet_strongPiecewiseSVF_right_two`,
  `SetValuedMap.anchoredDividedDiffSet_strongPiecewiseSVF_right_zero`,
  `SetValuedMap.hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_right_zero`,
  `SetValuedMap.isStronglyRightMetricallyDiffAt_strongPiecewiseSVF_zero`,
  `SetValuedMap.coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_of_mem_Ico`,
  `SetValuedMap.coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_two`,
  `SetValuedMap.sSup_hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_right`: right-sided
  anchored divided differences $[0, h]^M F|_y$, strong right metric differentiability at $0$,
  anchored right derivatives $D^M_+ F(0)|_y$, and exact supremum error $h$ on $(0, 1]$.
- `SetValuedMap.anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Icc`,
  `SetValuedMap.anchoredDividedDiffSet_strongPiecewiseSVF_left_of_lt_sqrt`,
  `SetValuedMap.anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioo`,
  `SetValuedMap.anchoredDividedDiffSet_strongPiecewiseSVF_left_two`,
  `SetValuedMap.coe_dividedDiff_strongPiecewiseSVF_neg_zero`,
  `SetValuedMap.isStronglyLeftMetricallyDiffAt_strongPiecewiseSVF_zero`,
  `SetValuedMap.coe_leftMetricDerivAnchored_strongPiecewiseSVF_zero`,
  `SetValuedMap.sSup_hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_left`,
  `SetValuedMap.isStronglyMetricallyDiffAt_strongPiecewiseSVF_zero`,
  `SetValuedMap.isStronglyMetricallyDiffAt_strongPiecewiseEuclideanSVF_zero`: left-sided anchored
  divided differences $[0, -h]^M F|_y$, unanchored symmetry $[-h, 0]^M F = [0, -h]^M F$, strong
  left and two-sided metric differentiability at $0$, and exact supremum error $h$ on $(0, 1]$.
- `SetValuedMap.coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_of_lt_two`,
  `SetValuedMap.coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_two`,
  `SetValuedMap.coe_rightLocalLinearApprox_strongPiecewiseSVF`,
  `SetValuedMap.coe_leftLocalLinearApprox_strongPiecewiseSVF`,
  `SetValuedMap.coe_localLinearApprox_strongPiecewiseSVF_of_nonneg`,
  `SetValuedMap.coe_localLinearApprox_strongPiecewiseSVF_of_neg`,
  `SetValuedMap.dist_strongPiecewiseSVF_localLinearApprox`,
  `SetValuedMap.dist_strongPiecewiseEuclideanSVF_localLinearApprox`,
  `SetValuedMap.strongPiecewiseEuclideanSVF_joint_properties`: explicit formulas for $L^M_\pm F$
  and $L^M F$, exact quadratic Hausdorff error $h^2$ on $[-1, 1]$, and joint non-convex
  boundary-localized quadratic-sharpness properties on `EuclideanCompacts 1`.

## Source correspondence

- `arXiv:2403.02858v1`, Section 4, `\label{example_StronglyMetrDif}` (lines 748--817) and
  `\label{formula_1}` (lines 770--772).

## Formalization notes

- Notation note (lines 788--794): when computing the left metric derivative $D^M_- F(0)|_y$ for
  $y \in F(0) = [0, 2]$ (including $y = 2 \notin F(-h) = [0, 2 - h^2]$), the preprint writes
  $[-h, 0]^M F|_y$ (relying on the unanchored symmetry $[-h, 0]^M F = [0, -h]^M F$) as shorthand
  for the anchored divided difference $[0, -h]^M F|_y$ based at $x_0 = 0$.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2403_02858.SetValuedMap

/-! ### Auxiliary metric-projection and Hausdorff-distance lemmas on `ℝ` -/

private lemma metricProjSet_Icc_of_le_left {a b y : ℝ} (hab : a ≤ b) (hy : y ≤ a) :
    metricProjSet y (Set.Icc a b) = {a} := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hinf : Metric.infDist y (Set.Icc a b) = a - y := le_antisymm
    ((Metric.infDist_le_dist_of_mem ha_mem).trans_eq
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy)]))
    ((Metric.le_infDist ⟨a, ha_mem⟩).mpr fun z hz ↦ by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hz.1])]; linarith [hz.1])
  ext z; rw [mem_metricProjSet_iff, hinf, mem_singleton_iff]
  refine ⟨fun ⟨hz, hd⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hz.1])] at hd; linarith
  · subst hz; exact ⟨ha_mem, by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy)]⟩

private lemma metricProjSet_Icc_of_ge_right {a b y : ℝ} (hab : a ≤ b) (hy : b ≤ y) :
    metricProjSet y (Set.Icc a b) = {b} := by
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hinf : Metric.infDist y (Set.Icc a b) = y - b := le_antisymm
    ((Metric.infDist_le_dist_of_mem hb_mem).trans_eq
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)]))
    ((Metric.le_infDist ⟨b, hb_mem⟩).mpr fun z hz ↦ by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.2])]; linarith [hz.2])
  ext z; rw [mem_metricProjSet_iff, hinf, mem_singleton_iff]
  refine ⟨fun ⟨hz, hd⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.2])] at hd; linarith
  · subst hz; exact ⟨hb_mem, by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)]⟩

private lemma mem_metricPairs_iff_of_subset_right {X : Type*} [MetricSpace X]
    {A B : NonemptyCompacts X} (hAB : (A : Set X) ⊆ B) {y₀ y : X} :
    (y₀, y) ∈ metricPairs A B ↔ y₀ ∈ A ∧ y ∈ B ∧ y₀ ∈ metricProjSet y A := by
  rw [mem_metricPairs_iff_metricProj]; dsimp only
  refine ⟨fun ⟨hy₀, hy, hproj⟩ ↦ ⟨hy₀, hy, ?_⟩, fun ⟨hy₀, hy, hproj⟩ ↦ ⟨hy₀, hy, Or.inl hproj⟩⟩
  rcases hproj with h1 | h2
  · exact h1
  · rw [metricProj_of_mem (hAB hy₀), NonemptyCompacts.mem_singleton] at h2
    rw [h2, metricProjSet_of_mem (hy₀ : y₀ ∈ (A : Set X))]; rfl

private lemma mem_metricPairs_iff_of_subset_left {X : Type*} [MetricSpace X]
    {A B : NonemptyCompacts X} (hBA : (B : Set X) ⊆ A) {y₀ y : X} :
    (y₀, y) ∈ metricPairs A B ↔ y₀ ∈ A ∧ y ∈ B ∧ y ∈ metricProjSet y₀ B := by
  rw [mem_metricPairs_iff_metricProj]; dsimp only
  refine ⟨fun ⟨hy₀, hy, hproj⟩ ↦ ⟨hy₀, hy, ?_⟩, fun ⟨hy₀, hy, hproj⟩ ↦ ⟨hy₀, hy, Or.inr hproj⟩⟩
  rcases hproj with h1 | h2
  · rw [metricProj_of_mem (hBA hy), NonemptyCompacts.mem_singleton] at h1
    rw [h1, metricProjSet_of_mem (hy : y ∈ (B : Set X))]; rfl
  · exact h2

private lemma anchoredDividedDiffSet_eq_singleton_zero_of_subset_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {y₀ : E}
    (hsub : (F x : Set E) ⊆ F x₀) (hy₀ : y₀ ∈ F x) :
    anchoredDividedDiffSet F x₀ x y₀ = {0} := by
  ext v; rw [mem_anchoredDividedDiffSet_iff, mem_singleton_iff]
  refine ⟨?_, fun hv ↦ ⟨y₀, (mem_metricPairs_iff_of_subset_left hsub).mpr
    ⟨hsub hy₀, hy₀, by rw [metricProjSet_of_mem (hy₀ : y₀ ∈ (F x : Set E))]; rfl⟩, by simp [hv]⟩⟩
  rintro ⟨y, hpair, rfl⟩
  have hy : y ∈ metricProjSet y₀ (F x) := ((mem_metricPairs_iff_of_subset_left hsub).mp hpair).2.2
  rw [metricProjSet_of_mem (hy₀ : y₀ ∈ (F x : Set E)), mem_singleton_iff] at hy; simp [hy]

private lemma hausdorffDist_pair_singleton_left (a b : ℝ) :
    Metric.hausdorffDist ({a, b} : Set ℝ) {a} = |b - a| := by
  have hfin : Metric.hausdorffEDist ({a, b} : Set ℝ) {a} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨a, Or.inl rfl⟩ ⟨a, rfl⟩
      (isCompact_singleton.insert a).isBounded isCompact_singleton.isBounded
  refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist (abs_nonneg _) ?_ ?_) ?_
  · rintro x (hx | hx) <;> refine ⟨a, rfl, ?_⟩
    · simp [hx]
    · rw [hx, Real.dist_eq]
  · rintro x hx; rw [mem_singleton_iff] at hx; exact ⟨a, Or.inl rfl, by simp [hx]⟩
  · exact (by rw [Metric.infDist_singleton, Real.dist_eq] : |b - a| = Metric.infDist b {a}).trans_le
      (Metric.infDist_le_hausdorffDist_of_mem (Or.inr rfl) hfin)

/-! ### Piecewise non-convex multifunction $F : [-1, 1] \to \mathcal{K}_1$ -/

/-- The piecewise non-convex multifunction $F : \mathbb{R} \to \mathcal{K}_1$ (clamped outside
$[-1, 1]$ via `t = max (-1) (min 1 x)`) taking `[0, 2 - t ^ 2]` for `t ≤ 0` and
`[0, 2 + t] ∪ {-t ^ 2}` for `t > 0`. -/
def strongPiecewiseSVF (x : ℝ) : NonemptyCompacts ℝ :=
  let t := max (-1) (min 1 x)
  @ite _ (t ≤ 0) (Classical.propDecidable _)
    ⟨⟨Set.Icc 0 (2 - t ^ 2), isCompact_Icc⟩, Set.nonempty_Icc.mpr (by
      nlinarith [le_max_left (-1) (min 1 x),
        max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 x)])⟩
    ⟨⟨Set.Icc 0 (2 + t) ∪ {-t ^ 2}, isCompact_Icc.union isCompact_singleton⟩,
      (Set.nonempty_Icc.mpr (by linarith [le_max_left (-1) (min 1 x)])).mono Set.subset_union_left⟩

/-- Definitional unfolding of `SetValuedMap.strongPiecewiseSVF`. -/
theorem strongPiecewiseSVF_def (x : ℝ) : strongPiecewiseSVF x =
    let t := max (-1) (min 1 x)
    @ite _ (t ≤ 0) (Classical.propDecidable _)
      ⟨⟨Set.Icc 0 (2 - t ^ 2), isCompact_Icc⟩, Set.nonempty_Icc.mpr (by
        nlinarith [le_max_left (-1) (min 1 x),
          max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 x)])⟩
      ⟨⟨Set.Icc 0 (2 + t) ∪ {-t ^ 2}, isCompact_Icc.union isCompact_singleton⟩,
        (Set.nonempty_Icc.mpr (by linarith [le_max_left (-1) (min 1 x)])).mono
          Set.subset_union_left⟩ := rfl

/-- Set coercion of `SetValuedMap.strongPiecewiseSVF` via the clamped argument `max (-1) (min 1 x)`.
-/
theorem coe_strongPiecewiseSVF (x : ℝ) : (strongPiecewiseSVF x : Set ℝ) =
    let t := max (-1) (min 1 x)
    @ite _ (t ≤ 0) (Classical.propDecidable _)
      (Set.Icc 0 (2 - t ^ 2)) (Set.Icc 0 (2 + t) ∪ {-t ^ 2}) := by
  classical dsimp only [strongPiecewiseSVF]; split_ifs <;> rfl

/-- The piecewise non-convex multifunction transported isometrically to `EuclideanCompacts 1` via
`euclideanOneEquiv`. -/
def strongPiecewiseEuclideanSVF (x : ℝ) : EuclideanCompacts 1 :=
  mapLinearIsometryEquiv euclideanOneEquiv (strongPiecewiseSVF x)

/-- Definitional unfolding of `SetValuedMap.strongPiecewiseEuclideanSVF`. -/
theorem strongPiecewiseEuclideanSVF_def : strongPiecewiseEuclideanSVF =
    fun x ↦ mapLinearIsometryEquiv euclideanOneEquiv (strongPiecewiseSVF x) := rfl

/-- Pointwise evaluation of `SetValuedMap.strongPiecewiseEuclideanSVF`. -/
theorem strongPiecewiseEuclideanSVF_apply (x : ℝ) :
    strongPiecewiseEuclideanSVF x =
      mapLinearIsometryEquiv euclideanOneEquiv (strongPiecewiseSVF x) := rfl

/-- On `[-1, 0]`, `strongPiecewiseSVF x` evaluates to the closed interval `[0, 2 - x ^ 2]`. -/
theorem coe_strongPiecewiseSVF_of_mem_Icc_neg_one_zero {x : ℝ} (hx : x ∈ Set.Icc (-1) 0) :
    (strongPiecewiseSVF x : Set ℝ) = Set.Icc 0 (2 - x ^ 2) := by
  have ht : max (-1) (min 1 x) = x := by
    rw [min_eq_right (hx.2.trans zero_le_one), max_eq_right hx.1]
  rw [coe_strongPiecewiseSVF]; dsimp only; rw [ht, ite_eq_left hx.2]

/-- At `0`, `strongPiecewiseSVF 0` equals `[0, 2]`. -/
@[simp]
theorem coe_strongPiecewiseSVF_zero : (strongPiecewiseSVF 0 : Set ℝ) = Set.Icc 0 2 := by
  simpa using coe_strongPiecewiseSVF_of_mem_Icc_neg_one_zero ⟨by norm_num, le_rfl⟩

/-- On `(0, 1]`, `strongPiecewiseSVF x` evaluates to `[0, 2 + x] ∪ {-x ^ 2}`. -/
theorem coe_strongPiecewiseSVF_of_mem_Ioc_zero_one {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    (strongPiecewiseSVF x : Set ℝ) = Set.Icc 0 (2 + x) ∪ {-x ^ 2} := by
  have ht : max (-1) (min 1 x) = x := by rw [min_eq_right hx.2, max_eq_right (by linarith [hx.1])]
  rw [coe_strongPiecewiseSVF]; dsimp only; rw [ht, ite_eq_right hx.1.not_ge]

/-- On `[0, 1]`, `strongPiecewiseSVF x` evaluates to `[0, 2 + x] ∪ {-x ^ 2}`. -/
theorem coe_strongPiecewiseSVF_of_mem_Icc_zero_one {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (strongPiecewiseSVF x : Set ℝ) = Set.Icc 0 (2 + x) ∪ {-x ^ 2} := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [coe_strongPiecewiseSVF_zero]
    ext y; simp only [mem_Icc, add_zero, sq, mul_zero, neg_zero, union_singleton, mem_insert_iff]
    exact ⟨fun hy ↦ Or.inr hy, fun h ↦ h.elim (fun hy ↦ ⟨hy.ge, by norm_num [hy]⟩) id⟩
  · exact coe_strongPiecewiseSVF_of_mem_Ioc_zero_one ⟨hx_pos, hx.2⟩

/-- For every `x ∈ (0, 1]`, the fiber `strongPiecewiseSVF x` is non-convex because `-x ^ 2` and
`0` belong to `strongPiecewiseSVF x` while their midpoint `-x ^ 2 / 2` does not. -/
theorem not_convex_strongPiecewiseSVF_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    ¬ Convex ℝ (strongPiecewiseSVF x : Set ℝ) := by
  intro hconv; rw [coe_strongPiecewiseSVF_of_mem_Ioc_zero_one hx] at hconv
  have hmid := hconv (Or.inr rfl) (Or.inl ⟨le_rfl, by linarith [hx.1]⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hx_sq : 0 < x ^ 2 := sq_pos_of_pos hx.1
  rcases hmid with ⟨hge, _⟩ | heq
  · rw [smul_eq_mul, smul_eq_mul] at hge; linarith
  · rw [mem_singleton_iff, smul_eq_mul, smul_eq_mul] at heq; linarith

/-- For every `x ∈ (0, 1]`, the fiber `strongPiecewiseSVF x` is not preconnected. -/
theorem not_isPreconnected_strongPiecewiseSVF_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    ¬ IsPreconnected (strongPiecewiseSVF x : Set ℝ) := by
  intro hpre; rw [coe_strongPiecewiseSVF_of_mem_Ioc_zero_one hx] at hpre
  have hx_sq : 0 < x ^ 2 := sq_pos_of_pos hx.1
  set c : ℝ := -x ^ 2 / 2
  have hcov : Set.Icc 0 (2 + x) ∪ {-x ^ 2} ⊆ Set.Iio c ∪ Set.Ioi c := fun y hy ↦ hy.elim
    (fun hy ↦ Or.inr (mem_Ioi.mpr (by dsimp only [c]; linarith [hy.1])))
    (fun hy ↦ Or.inl (mem_Iio.mpr (by rw [mem_singleton_iff] at hy; dsimp only [c]; linarith)))
  obtain ⟨y, _, hy_lt, hy_gt⟩ := hpre (Set.Iio c) (Set.Ioi c) isOpen_Iio isOpen_Ioi hcov
    ⟨-x ^ 2, Or.inr rfl, mem_Iio.mpr (by dsimp only [c]; linarith)⟩
    ⟨0, Or.inl ⟨le_rfl, by linarith [hx.1]⟩, mem_Ioi.mpr (by dsimp only [c]; linarith)⟩
  exact lt_asymm (mem_Iio.mp hy_lt) (mem_Ioi.mp hy_gt)

/-- For every `x ∈ (0, 1]`, the Euclidean fiber `strongPiecewiseEuclideanSVF x` is non-convex. -/
theorem not_convex_strongPiecewiseEuclideanSVF_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    ¬ Convex ℝ (strongPiecewiseEuclideanSVF x : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro hconv; apply not_convex_strongPiecewiseSVF_of_mem_Ioc hx
  have himg := hconv.linear_image euclideanOneEquiv.symm.toLinearMap
  rwa [strongPiecewiseEuclideanSVF_apply, coe_mapLinearIsometryEquiv, ← Set.image_comp,
    show (euclideanOneEquiv.symm.toLinearMap : EuclideanSpace ℝ (Fin 1) → ℝ) ∘ euclideanOneEquiv =
      id by ext t; exact euclideanOneEquiv.symm_apply_apply t, Set.image_id] at himg

/-- For every `x ∈ (0, 1]`, `strongPiecewiseEuclideanSVF x` is disconnected (not preconnected). -/
theorem not_isPreconnected_strongPiecewiseEuclideanSVF_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    ¬ IsPreconnected (strongPiecewiseEuclideanSVF x : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro hpre; apply not_isPreconnected_strongPiecewiseSVF_of_mem_Ioc hx
  have himg := hpre.image euclideanOneEquiv.symm euclideanOneEquiv.symm.continuous.continuousOn
  rwa [strongPiecewiseEuclideanSVF_apply, coe_mapLinearIsometryEquiv, ← Set.image_comp,
    show (euclideanOneEquiv.symm : EuclideanSpace ℝ (Fin 1) → ℝ) ∘ euclideanOneEquiv = id by
      ext t; exact euclideanOneEquiv.symm_apply_apply t, Set.image_id] at himg

/-! ### Right-side divided differences and strong right metric differentiability at `0` -/

private lemma subset_strongPiecewiseSVF_right {h : ℝ} (hh : h ∈ Set.Ioc 0 1) :
    (strongPiecewiseSVF 0 : Set ℝ) ⊆ strongPiecewiseSVF h := by
  rw [coe_strongPiecewiseSVF_zero, coe_strongPiecewiseSVF_of_mem_Ioc_zero_one hh]
  exact (Set.Icc_subset_Icc_right (by linarith [hh.1])).trans Set.subset_union_left

private lemma mem_metricPairs_strongPiecewiseSVF_right_iff {h y₀ y : ℝ} (hh : h ∈ Set.Ioc 0 1) :
    (y₀, y) ∈ metricPairs (strongPiecewiseSVF 0) (strongPiecewiseSVF h) ↔
      y₀ ∈ Set.Icc 0 2 ∧ (y ∈ Set.Icc 0 (2 + h) ∪ {-h ^ 2}) ∧
        y₀ ∈ metricProjSet y (Set.Icc 0 2) := by
  rw [mem_metricPairs_iff_of_subset_right (subset_strongPiecewiseSVF_right hh)]
  simp only [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero,
    coe_strongPiecewiseSVF_of_mem_Ioc_zero_one hh]

/-- For `h ∈ (0, 1]` and `y ∈ (0, 2)`, `[0, h]^M F|_y` of `strongPiecewiseSVF` equals `{0}`. -/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_right_of_mem_Ioo {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioo 0 2) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 h y = {0} := by
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) 2 := ⟨hy.1.le, hy.2.le⟩
  ext v; rw [mem_anchoredDividedDiffSet_iff, mem_singleton_iff]
  refine ⟨?_, fun hv ↦ ⟨y, (mem_metricPairs_strongPiecewiseSVF_right_iff hh).mpr
    ⟨hy_Icc, Or.inl ⟨hy.1.le, by linarith [hy.2, hh.1]⟩,
      by rw [metricProjSet_of_mem hy_Icc]; rfl⟩, by simp [hv]⟩⟩
  rintro ⟨z, hpair, rfl⟩
  rcases (mem_metricPairs_strongPiecewiseSVF_right_iff hh).mp hpair with ⟨_, hz_mem, hproj⟩
  have hz_eq : z = y := by
    rcases hz_mem with hz_Icc | rfl
    · by_cases hz2 : z ≤ 2
      · rw [metricProjSet_of_mem (⟨hz_Icc.1, hz2⟩ : z ∈ Set.Icc (0 : ℝ) 2),
          mem_singleton_iff] at hproj
        exact hproj.symm
      · push Not at hz2
        rw [metricProjSet_Icc_of_ge_right (by norm_num) hz2.le, mem_singleton_iff] at hproj
        linarith [hy.2]
    · rw [metricProjSet_Icc_of_le_left (by norm_num) (by nlinarith), mem_singleton_iff] at hproj
      linarith [hy.1]
  simp [hz_eq]

/-- For `h ∈ (0, 1]`, `[0, h]^M F|_2` of `strongPiecewiseSVF` equals `[0, 1]`. -/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_right_two {h : ℝ} (hh : h ∈ Set.Ioc 0 1) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 h 2 = Set.Icc 0 1 := by
  have hh_ne : h ≠ 0 := hh.1.ne'
  ext v; rw [mem_anchoredDividedDiffSet_iff]; refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨z, hpair, rfl⟩
    rcases (mem_metricPairs_strongPiecewiseSVF_right_iff hh).mp hpair with ⟨_, hz_mem, hproj⟩
    have hz_ge : 2 ≤ z := by
      rcases hz_mem with hz_Icc | rfl
      · by_contra hlt; push Not at hlt
        rw [metricProjSet_of_mem (⟨hz_Icc.1, hlt.le⟩ : z ∈ Set.Icc (0 : ℝ) 2),
          mem_singleton_iff] at hproj; linarith
      · rw [metricProjSet_Icc_of_le_left (by norm_num) (by nlinarith), mem_singleton_iff] at hproj
        norm_num at hproj
    have hz_le : z ≤ 2 + h := hz_mem.elim (fun hz_Icc ↦ hz_Icc.2)
      (fun hz_eq ↦ by rw [mem_singleton_iff] at hz_eq; nlinarith)
    rw [sub_zero, smul_eq_mul, inv_mul_eq_div]
    exact ⟨div_nonneg (by linarith) hh.1.le, (div_le_one hh.1).mpr (by linarith)⟩
  · refine ⟨2 + h * v, (mem_metricPairs_strongPiecewiseSVF_right_iff hh).mpr
      ⟨⟨by norm_num, le_rfl⟩, Or.inl ⟨by nlinarith [hv.1, hh.1], by nlinarith [hv.2, hh.1]⟩, ?_⟩,
      by rw [sub_zero, smul_eq_mul]; field_simp; ring⟩
    rw [metricProjSet_Icc_of_ge_right (by norm_num) (by nlinarith [hv.1, hh.1])]; rfl

/-- For `h ∈ (0, 1]`, `[0, h]^M F|_0` of `strongPiecewiseSVF` equals `{0, -h}`. -/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_right_zero {h : ℝ} (hh : h ∈ Set.Ioc 0 1) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 h 0 = {0, -h} := by
  have hh_ne : h ≠ 0 := hh.1.ne'
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  ext v; rw [mem_anchoredDividedDiffSet_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hpair, rfl⟩
    rcases (mem_metricPairs_strongPiecewiseSVF_right_iff hh).mp hpair with ⟨_, hz_mem, hproj⟩
    rcases hz_mem with hz_Icc | rfl
    · by_cases hz2 : z ≤ 2
      · rw [metricProjSet_of_mem (⟨hz_Icc.1, hz2⟩ : z ∈ Set.Icc (0 : ℝ) 2),
          mem_singleton_iff] at hproj
        exact Or.inl (by simp [← hproj])
      · push Not at hz2
        rw [metricProjSet_Icc_of_ge_right (by norm_num) hz2.le, mem_singleton_iff] at hproj
        norm_num at hproj
    · right; rw [sub_zero, sub_zero, smul_eq_mul]; field_simp
  · rintro (rfl | rfl)
    · exact ⟨0, (mem_metricPairs_strongPiecewiseSVF_right_iff hh).mpr
        ⟨h0_mem, Or.inl ⟨le_rfl, by linarith [hh.1]⟩, by rw [metricProjSet_of_mem h0_mem]; rfl⟩,
        by simp⟩
    · refine ⟨-h ^ 2, (mem_metricPairs_strongPiecewiseSVF_right_iff hh).mpr ⟨h0_mem, Or.inr rfl,
        by rw [metricProjSet_Icc_of_le_left (by norm_num) (by nlinarith)]; rfl⟩, ?_⟩
      rw [sub_zero, sub_zero, smul_eq_mul]; field_simp

/-- For `h ∈ (0, 1]`, the Hausdorff distance between `[0, h]^M F|_0` and `{0}` equals `h`. -/
theorem hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_right_zero {h : ℝ}
    (hh : h ∈ Set.Ioc 0 1) :
    Metric.hausdorffDist (anchoredDividedDiffSet strongPiecewiseSVF 0 h 0) ({0} : Set ℝ) = h := by
  rw [anchoredDividedDiffSet_strongPiecewiseSVF_right_zero hh, hausdorffDist_pair_singleton_left,
    sub_zero, abs_neg, abs_of_pos hh.1]

private def strongPiecewiseRightDerivCandidate (y : ℝ) : NonemptyCompacts ℝ :=
  @ite _ (y = 2) (Classical.propDecidable _)
    ⟨⟨Set.Icc 0 1, isCompact_Icc⟩, Set.nonempty_Icc.mpr zero_le_one⟩ {0}

private lemma coe_strongPiecewiseRightDerivCandidate_of_ne {y : ℝ} (hy : y ≠ 2) :
    (strongPiecewiseRightDerivCandidate y : Set ℝ) = {0} := by
  rw [strongPiecewiseRightDerivCandidate, ite_eq_right hy, NonemptyCompacts.coe_singleton]

private lemma coe_strongPiecewiseRightDerivCandidate_two :
    (strongPiecewiseRightDerivCandidate 2 : Set ℝ) = Set.Icc 0 1 := by
  rw [strongPiecewiseRightDerivCandidate, ite_eq_left rfl]; rfl

private lemma hausdorffDist_anchoredDividedDiffSet_right_candidate_of_mem_Ioc {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 2) :
    Metric.hausdorffDist (anchoredDividedDiffSet strongPiecewiseSVF 0 h y)
      (strongPiecewiseRightDerivCandidate y : Set ℝ) = 0 := by
  rcases hy.2.eq_or_lt with rfl | hlt
  · rw [anchoredDividedDiffSet_strongPiecewiseSVF_right_two hh,
      coe_strongPiecewiseRightDerivCandidate_two, Metric.hausdorffDist_self_zero]
  · rw [anchoredDividedDiffSet_strongPiecewiseSVF_right_of_mem_Ioo hh ⟨hy.1, hlt⟩,
      coe_strongPiecewiseRightDerivCandidate_of_ne hlt.ne, Metric.hausdorffDist_self_zero]

private lemma hausdorffDist_anchoredDividedDiffSet_right_candidate_le {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Icc 0 2) :
    Metric.hausdorffDist (anchoredDividedDiffSet strongPiecewiseSVF 0 h y)
      (strongPiecewiseRightDerivCandidate y : Set ℝ) ≤ h := by
  rcases hy.1.eq_or_lt with rfl | hy_pos
  · rw [coe_strongPiecewiseRightDerivCandidate_of_ne (by norm_num),
      hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_right_zero hh]
  · rw [hausdorffDist_anchoredDividedDiffSet_right_candidate_of_mem_Ioc hh ⟨hy_pos, hy.2⟩]
    exact hh.1.le

private lemma hasRightMetricDerivAt_strongPiecewiseSVF_zero :
    HasRightMetricDerivAt strongPiecewiseSVF strongPiecewiseRightDerivCandidate 0 := by
  refine hasRightMetricDerivAt_of_le_mul_rpow (α := 1) (L := 1) (δ := 1) one_pos zero_le_one
    one_pos fun x hxpos hxlt y hy ↦ ?_
  rw [sub_zero] at hxpos hxlt ⊢; rw [Real.rpow_one, one_mul, abs_of_pos hxpos]
  rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero] at hy
  exact hausdorffDist_anchoredDividedDiffSet_right_candidate_le ⟨hxpos, hxlt.le⟩ hy

/-- `strongPiecewiseSVF` is strongly right metrically differentiable at `0`. -/
theorem isStronglyRightMetricallyDiffAt_strongPiecewiseSVF_zero :
    IsStronglyRightMetricallyDiffAt strongPiecewiseSVF 0 := by
  refine isStronglyRightMetricallyDiffAt_of_le_mul (D := strongPiecewiseRightDerivCandidate)
    (L := 1) (δ := 1) zero_le_one one_pos fun x hxpos hxlt y hy ↦ ?_
  rw [sub_zero] at hxpos hxlt ⊢; rw [one_mul, abs_of_pos hxpos]
  rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero] at hy
  exact hausdorffDist_anchoredDividedDiffSet_right_candidate_le ⟨hxpos, hxlt.le⟩ hy

/-- For `y ∈ [0, 2)`, the right metric derivative `D^M_+ F(0)|_y` of `strongPiecewiseSVF` at `0`
anchored at `y` equals `{0}`. -/
theorem coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_of_mem_Ico {y : ℝ}
    (hy : y ∈ Set.Ico 0 2) : (rightMetricDerivAnchored strongPiecewiseSVF 0 y : Set ℝ) = {0} := by
  have hy_mem : y ∈ strongPiecewiseSVF 0 := by
    rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]; exact ⟨hy.1, hy.2.le⟩
  rw [hasRightMetricDerivAt_strongPiecewiseSVF_zero.rightMetricDerivAnchored_eq hy_mem,
    coe_strongPiecewiseRightDerivCandidate_of_ne hy.2.ne]

/-- At `y = 2`, `D^M_+ F(0)|_2` of `strongPiecewiseSVF` equals `[0, 1]`. -/
theorem coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_two :
    (rightMetricDerivAnchored strongPiecewiseSVF 0 2 : Set ℝ) = Set.Icc 0 1 := by
  have h2_mem : (2 : ℝ) ∈ strongPiecewiseSVF 0 := by
    rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]; exact ⟨by norm_num, le_rfl⟩
  rw [hasRightMetricDerivAt_strongPiecewiseSVF_zero.rightMetricDerivAnchored_eq h2_mem,
    coe_strongPiecewiseRightDerivCandidate_two]

/-- For `h ∈ (0, 1]` and `y ∈ (0, 2]`, `[0, h]^M F|_y` coincides with `D^M_+ F(0)|_y`, so their
Hausdorff distance vanishes. -/
theorem hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_right_of_mem_Ioc {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 2) :
    Metric.hausdorffDist (anchoredDividedDiffSet strongPiecewiseSVF 0 h y)
      (rightMetricDerivAnchored strongPiecewiseSVF 0 y : Set ℝ) = 0 := by
  have hy_mem : y ∈ strongPiecewiseSVF 0 := by
    rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]; exact ⟨hy.1.le, hy.2⟩
  rw [hasRightMetricDerivAt_strongPiecewiseSVF_zero.rightMetricDerivAnchored_eq hy_mem]
  exact hausdorffDist_anchoredDividedDiffSet_right_candidate_of_mem_Ioc hh hy

/-- For `h ∈ (0, 1]`, the supremum over `y ∈ [0, 2]` of the Hausdorff distance between
`[0, h]^M F|_y` and `D^M_+ F(0)|_y` equals `h`. -/
theorem sSup_hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_right {h : ℝ}
    (hh : h ∈ Set.Ioc 0 1) :
    sSup ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet strongPiecewiseSVF 0 h y)
      (rightMetricDerivAnchored strongPiecewiseSVF 0 y : Set ℝ)) '' Set.Icc 0 2) = h := by
  refine IsGreatest.csSup_eq ⟨⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_of_mem_Ico ⟨le_rfl, by norm_num⟩,
      hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_right_zero hh]
  · rintro _ ⟨y, hy, rfl⟩; dsimp only
    have hy_mem : y ∈ strongPiecewiseSVF 0 := by
      rwa [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]
    rw [hasRightMetricDerivAt_strongPiecewiseSVF_zero.rightMetricDerivAnchored_eq hy_mem]
    exact hausdorffDist_anchoredDividedDiffSet_right_candidate_le hh hy

/-! ### Left-side divided differences and strong left / two-sided metric differentiability at `0` -/

private lemma subset_strongPiecewiseSVF_left_of_pos {h : ℝ} (hh : 0 < h) :
    (strongPiecewiseSVF (-h) : Set ℝ) ⊆ strongPiecewiseSVF 0 := by
  set t := max (-1 : ℝ) (min 1 (-h))
  have ht_le : t ≤ 0 := max_le (by norm_num) ((min_le_right 1 (-h)).trans (by linarith))
  rw [coe_strongPiecewiseSVF (-h), coe_strongPiecewiseSVF_zero]; dsimp only
  rw [ite_eq_left ht_le]; exact Set.Icc_subset_Icc_right (by nlinarith [sq_nonneg t])

/-- For `h ∈ (0, 1]` and `y ∈ [0, 2 - h ^ 2]`, `[0, -h]^M F|_y` of `strongPiecewiseSVF` is `{0}`.
-/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Icc {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Icc 0 (2 - h ^ 2)) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 (-h) y = {0} := by
  refine anchoredDividedDiffSet_eq_singleton_zero_of_subset_left
    (subset_strongPiecewiseSVF_left_of_pos hh.1) ?_
  rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_of_mem_Icc_neg_one_zero
    ⟨by linarith [hh.2], by linarith [hh.1]⟩]
  exact ⟨hy.1, by simpa only [neg_sq] using hy.2⟩

/-- For `y ∈ [0, 2)` and `0 < h < √(2 - y)`, `[0, -h]^M F|_y` of `strongPiecewiseSVF` is `{0}`. -/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_left_of_lt_sqrt {h y : ℝ}
    (hy : y ∈ Set.Ico 0 2) (hh₀ : 0 < h) (hh : h < Real.sqrt (2 - y)) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 (-h) y = {0} := by
  have hsq : h ^ 2 < 2 - y := (Real.lt_sqrt hh₀.le).mp hh
  refine anchoredDividedDiffSet_eq_singleton_zero_of_subset_left
    (subset_strongPiecewiseSVF_left_of_pos hh₀) ?_
  rw [← SetLike.mem_coe, coe_strongPiecewiseSVF (-h)]; dsimp only
  set t := max (-1 : ℝ) (min 1 (-h))
  have ht_eq : t = max (-1) (-h) := by dsimp only [t]; rw [min_eq_right (by linarith)]
  have ht_le : t ≤ 0 := ht_eq ▸ max_le (by norm_num) (by linarith)
  have ht_sq : t ^ 2 ≤ h ^ 2 := by
    rw [ht_eq]; rcases le_total (-1 : ℝ) (-h) with hle | hle
    · rw [max_eq_right hle, neg_sq]
    · rw [max_eq_left hle]; nlinarith
  rw [ite_eq_left ht_le]; exact ⟨hy.1, by linarith⟩

/-- For `h ∈ (0, 1]` and `y ∈ (2 - h ^ 2, 2]`, `[0, -h]^M F|_y` equals `{(y - (2 - h ^ 2)) / h}`.
-/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioc {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc (2 - h ^ 2) 2) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 (-h) y = {(y - (2 - h ^ 2)) / h} := by
  have hF_neg : (strongPiecewiseSVF (-h) : Set ℝ) = Set.Icc 0 (2 - h ^ 2) := by
    rw [coe_strongPiecewiseSVF_of_mem_Icc_neg_one_zero ⟨by linarith [hh.2], by linarith [hh.1]⟩,
      neg_sq]
  have hnonneg : (0 : ℝ) ≤ 2 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hh_ne : h ≠ 0 := hh.1.ne'
  ext v; rw [mem_anchoredDividedDiffSet_iff, mem_singleton_iff]; refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨z, hpair, rfl⟩
    have hproj := ((mem_metricPairs_iff_of_subset_left
      (subset_strongPiecewiseSVF_left_of_pos hh.1)).mp hpair).2.2
    rw [hF_neg, metricProjSet_Icc_of_ge_right hnonneg hy.1.le, mem_singleton_iff] at hproj
    subst hproj; rw [sub_zero, smul_eq_mul]; field_simp; ring
  · subst hv; refine ⟨2 - h ^ 2, (mem_metricPairs_iff_of_subset_left
      (subset_strongPiecewiseSVF_left_of_pos hh.1)).mpr ?_, ?_⟩
    · rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero, ← SetLike.mem_coe, hF_neg,
        metricProjSet_Icc_of_ge_right hnonneg hy.1.le]
      exact ⟨⟨by linarith [hy.1], hy.2⟩, ⟨hnonneg, le_rfl⟩, rfl⟩
    · rw [sub_zero, smul_eq_mul]; field_simp; ring

/-- For `h ∈ (0, 1]` and `y ∈ (2 - h ^ 2, 2)`, `[0, -h]^M F|_y` equals `{(y - (2 - h ^ 2)) / h}`.
-/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioo {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioo (2 - h ^ 2) 2) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 (-h) y = {(y - (2 - h ^ 2)) / h} :=
  anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioc hh ⟨hy.1, hy.2.le⟩

/-- For `h ∈ (0, 1]`, `[0, -h]^M F|_2` of `strongPiecewiseSVF` equals `{h}`. -/
theorem anchoredDividedDiffSet_strongPiecewiseSVF_left_two {h : ℝ} (hh : h ∈ Set.Ioc 0 1) :
    anchoredDividedDiffSet strongPiecewiseSVF 0 (-h) 2 = {h} := by
  have hh_ne : h ≠ 0 := hh.1.ne'
  rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioc hh ⟨by nlinarith [hh.1], le_rfl⟩]
  congr 1; field_simp; ring

/-- Symmetry and closed-form evaluation of the unanchored left divided difference:
for `h ∈ (0, 1]`, `[-h, 0]^M F` equals `[0, -h]^M F`, whose underlying set is `[0, h]`. -/
theorem coe_dividedDiff_strongPiecewiseSVF_neg_zero {h : ℝ} (hh : h ∈ Set.Ioc 0 1) :
    (dividedDiff strongPiecewiseSVF (-h) 0 : Set ℝ) = Set.Icc 0 h := by
  rw [dividedDiff_comm, coe_dividedDiff, dividedDiffSet_def, coe_strongPiecewiseSVF_zero]
  have hnonneg : (0 : ℝ) ≤ 2 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hh_ne : h ≠ 0 := hh.1.ne'
  ext v; rw [mem_iUnion₂]; refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨y, hy, hv⟩
    by_cases hy_le : y ≤ 2 - h ^ 2
    · rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Icc hh ⟨hy.1, hy_le⟩,
        mem_singleton_iff] at hv
      exact ⟨hv.ge, hv ▸ hh.1.le⟩
    · push Not at hy_le
      rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioc hh ⟨hy_le, hy.2⟩,
        mem_singleton_iff] at hv
      subst hv
      exact ⟨div_nonneg (by linarith) hh.1.le, (div_le_iff₀ hh.1).mpr (by nlinarith [hy.2])⟩
  · rcases hv.1.eq_or_lt with rfl | hv_pos
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by
        rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Icc hh ⟨le_rfl, hnonneg⟩]; rfl⟩
    · refine ⟨2 - h ^ 2 + h * v, ⟨by nlinarith [hh.1], by nlinarith [hv.2, hh.1]⟩, ?_⟩
      rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioc hh
        ⟨by nlinarith [hh.1], by nlinarith [hv.2, hh.1]⟩, mem_singleton_iff]; field_simp; ring

private lemma hausdorffDist_anchoredDividedDiffSet_left_zero_le {h y : ℝ}
    (hh : h ∈ Set.Ioc 0 1) (hy : y ∈ Set.Icc 0 2) :
    Metric.hausdorffDist (anchoredDividedDiffSet strongPiecewiseSVF 0 (-h) y) ({0} : Set ℝ) ≤
      h := by
  by_cases hy_le : y ≤ 2 - h ^ 2
  · rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Icc hh ⟨hy.1, hy_le⟩,
      Metric.hausdorffDist_self_zero]; exact hh.1.le
  · push Not at hy_le
    rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_of_mem_Ioc hh ⟨hy_le, hy.2⟩,
      Metric.hausdorffDist_singleton, Real.dist_eq, sub_zero,
      abs_of_pos (div_pos (by linarith) hh.1), div_le_iff₀ hh.1]; nlinarith [hy.2]

private lemma hasLeftMetricDerivAt_strongPiecewiseSVF_zero :
    HasLeftMetricDerivAt strongPiecewiseSVF (fun _ ↦ {0}) 0 := by
  refine hasLeftMetricDerivAt_of_le_mul_rpow (α := 1) (L := 1) (δ := 1) one_pos zero_le_one
    one_pos fun x hxpos hxlt y hy ↦ ?_
  rw [zero_sub] at hxpos hxlt; rw [sub_zero, Real.rpow_one, one_mul, abs_of_neg (neg_pos.mp hxpos)]
  rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero] at hy
  simpa only [neg_neg, NonemptyCompacts.coe_singleton] using
    hausdorffDist_anchoredDividedDiffSet_left_zero_le ⟨hxpos, hxlt.le⟩ hy

/-- `strongPiecewiseSVF` is strongly left metrically differentiable at `0`. -/
theorem isStronglyLeftMetricallyDiffAt_strongPiecewiseSVF_zero :
    IsStronglyLeftMetricallyDiffAt strongPiecewiseSVF 0 := by
  refine isStronglyLeftMetricallyDiffAt_of_le_mul (D := fun _ ↦ ({0} : NonemptyCompacts ℝ))
    (L := 1) (δ := 1) zero_le_one one_pos fun x hxpos hxlt y hy ↦ ?_
  rw [zero_sub] at hxpos hxlt; rw [sub_zero, one_mul, abs_of_neg (neg_pos.mp hxpos)]
  rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero] at hy
  simpa only [neg_neg, NonemptyCompacts.coe_singleton] using
    hausdorffDist_anchoredDividedDiffSet_left_zero_le ⟨hxpos, hxlt.le⟩ hy

/-- For every `y ∈ [0, 2]`, `D^M_- F(0)|_y` of `strongPiecewiseSVF` equals `{0}`. -/
theorem coe_leftMetricDerivAnchored_strongPiecewiseSVF_zero {y : ℝ} (hy : y ∈ Set.Icc 0 2) :
    (leftMetricDerivAnchored strongPiecewiseSVF 0 y : Set ℝ) = {0} := by
  have hy_mem : y ∈ strongPiecewiseSVF 0 := by
    rwa [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]
  rw [hasLeftMetricDerivAt_strongPiecewiseSVF_zero.leftMetricDerivAnchored_eq hy_mem,
    NonemptyCompacts.coe_singleton]

/-- For `h ∈ (0, 1]`, the supremum over `y ∈ [0, 2]` of the Hausdorff distance between
`[0, -h]^M F|_y` and `D^M_- F(0)|_y` equals `h`. -/
theorem sSup_hausdorffDist_anchoredDividedDiffSet_strongPiecewiseSVF_left {h : ℝ}
    (hh : h ∈ Set.Ioc 0 1) :
    sSup ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet strongPiecewiseSVF 0 (-h) y)
      (leftMetricDerivAnchored strongPiecewiseSVF 0 y : Set ℝ)) '' Set.Icc 0 2) = h := by
  refine IsGreatest.csSup_eq ⟨⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [anchoredDividedDiffSet_strongPiecewiseSVF_left_two hh,
      coe_leftMetricDerivAnchored_strongPiecewiseSVF_zero ⟨by norm_num, le_rfl⟩,
      Metric.hausdorffDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hh.1]
  · rintro _ ⟨y, hy, rfl⟩; dsimp only
    rw [coe_leftMetricDerivAnchored_strongPiecewiseSVF_zero hy]
    exact hausdorffDist_anchoredDividedDiffSet_left_zero_le hh hy

/-- `strongPiecewiseSVF` is strongly metrically differentiable (two-sided) at `0`. -/
theorem isStronglyMetricallyDiffAt_strongPiecewiseSVF_zero :
    IsStronglyMetricallyDiffAt strongPiecewiseSVF 0 :=
  ⟨isStronglyRightMetricallyDiffAt_strongPiecewiseSVF_zero,
    isStronglyLeftMetricallyDiffAt_strongPiecewiseSVF_zero⟩

/-- `strongPiecewiseEuclideanSVF` is strongly metrically differentiable (two-sided) at `0` on
`EuclideanCompacts 1`. -/
theorem isStronglyMetricallyDiffAt_strongPiecewiseEuclideanSVF_zero :
    IsStronglyMetricallyDiffAt strongPiecewiseEuclideanSVF 0 :=
  (isStronglyMetricallyDiffAt_mapLinearIsometryEquiv_iff euclideanOneEquiv).mpr
    isStronglyMetricallyDiffAt_strongPiecewiseSVF_zero

/-! ### Local metric linear approximant and exact quadratic Hausdorff error -/

/-- For `y ∈ [0, 2)`, `L^M_+ F|_y(x)` of `strongPiecewiseSVF` at `0` equals `{y}` for all `x : ℝ`.
-/
theorem coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_of_lt_two {y x : ℝ}
    (hy : y ∈ Set.Ico 0 2) :
    (rightLocalLinearApproxAnchored strongPiecewiseSVF 0 y x : Set ℝ) = {y} := by
  rw [coe_rightLocalLinearApproxAnchored,
    coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_of_mem_Ico hy,
    Set.smul_set_singleton, smul_zero, Set.singleton_add_singleton, add_zero]

/-- For `x ≥ 0`, `L^M_+ F|_2(x)` of `strongPiecewiseSVF` at `0` equals `[2, 2 + x]`. -/
theorem coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_two {x : ℝ} (hx : 0 ≤ x) :
    (rightLocalLinearApproxAnchored strongPiecewiseSVF 0 2 x : Set ℝ) = Set.Icc 2 (2 + x) := by
  rw [coe_rightLocalLinearApproxAnchored,
    coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_two, sub_zero]
  ext z; simp only [Set.mem_add, mem_singleton_iff, Set.mem_smul_set, mem_Icc, smul_eq_mul,
    exists_eq_left]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  · rcases hx.eq_or_lt with rfl | hx_pos
    · rw [add_zero] at hz; exact ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩, by linarith [hz.1, hz.2]⟩
    · exact ⟨z - 2, ⟨(z - 2) / x, ⟨div_nonneg (by linarith [hz.1]) hx_pos.le,
        (div_le_one hx_pos).mpr (by linarith [hz.2])⟩, mul_div_cancel₀ (z - 2) hx_pos.ne'⟩,
        by ring⟩

/-- For `x ≥ 0`, `L^M_+ F(x)` of `strongPiecewiseSVF` at `0` equals `[0, 2 + x]`. -/
theorem coe_rightLocalLinearApprox_strongPiecewiseSVF {x : ℝ} (hx : 0 ≤ x) :
    (rightLocalLinearApprox strongPiecewiseSVF 0 x : Set ℝ) = Set.Icc 0 (2 + x) := by
  rw [coe_rightLocalLinearApprox, rightLocalLinearApproxSet_def, coe_strongPiecewiseSVF_zero]
  ext z; rw [mem_iUnion₂]; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, hy, hz⟩
    rcases hy.2.eq_or_lt with rfl | hlt
    · rw [coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_two hx] at hz
      exact ⟨by linarith [hz.1], hz.2⟩
    · rw [coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_of_lt_two ⟨hy.1, hlt⟩,
        mem_singleton_iff] at hz; subst hz; exact ⟨hy.1, by linarith⟩
  · by_cases hz2 : z < 2
    · exact ⟨z, ⟨hz.1, hz2.le⟩, by
        rw [coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_of_lt_two ⟨hz.1, hz2⟩]; rfl⟩
    · push Not at hz2
      exact ⟨2, ⟨by norm_num, le_rfl⟩,
        (coe_rightLocalLinearApproxAnchored_strongPiecewiseSVF_two hx).symm ▸ ⟨hz2, hz.2⟩⟩

/-- For `x ≥ 0`, `L^M F(x)` of `strongPiecewiseSVF` at `0` equals `[0, 2 + x]`. -/
theorem coe_localLinearApprox_strongPiecewiseSVF_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (localLinearApprox strongPiecewiseSVF 0 x : Set ℝ) = Set.Icc 0 (2 + x) := by
  rw [localLinearApprox_of_le hx, coe_rightLocalLinearApprox_strongPiecewiseSVF hx]

/-- For every `x : ℝ`, `L^M_- F(x)` of `strongPiecewiseSVF` at `0` equals `[0, 2]`. -/
theorem coe_leftLocalLinearApprox_strongPiecewiseSVF (x : ℝ) :
    (leftLocalLinearApprox strongPiecewiseSVF 0 x : Set ℝ) = Set.Icc 0 2 := by
  rw [coe_leftLocalLinearApprox, leftLocalLinearApproxSet_def, coe_strongPiecewiseSVF_zero]
  ext z; rw [mem_iUnion₂]; refine ⟨?_, fun hz ↦ ⟨z, hz, ?_⟩⟩
  · rintro ⟨y, hy, hz⟩
    rw [coe_leftLocalLinearApproxAnchored, coe_leftMetricDerivAnchored_strongPiecewiseSVF_zero hy,
      Set.smul_set_singleton, smul_zero, Set.singleton_add_singleton, add_zero,
      mem_singleton_iff] at hz; exact hz ▸ hy
  · rw [coe_leftLocalLinearApproxAnchored, coe_leftMetricDerivAnchored_strongPiecewiseSVF_zero hz,
      Set.smul_set_singleton, smul_zero, Set.singleton_add_singleton, add_zero, mem_singleton_iff]

/-- For `x < 0`, `L^M F(x)` of `strongPiecewiseSVF` at `0` equals `[0, 2]`. -/
theorem coe_localLinearApprox_strongPiecewiseSVF_of_neg {x : ℝ} (hx : x < 0) :
    (localLinearApprox strongPiecewiseSVF 0 x : Set ℝ) = Set.Icc 0 2 := by
  rw [localLinearApprox_of_lt hx, coe_leftLocalLinearApprox_strongPiecewiseSVF]

/-- Exact quadratic Hausdorff approximation error for `strongPiecewiseSVF`: for every `h` with
`|h| ≤ 1`, `dist (strongPiecewiseSVF h) (localLinearApprox strongPiecewiseSVF 0 h) = h ^ 2`. -/
theorem dist_strongPiecewiseSVF_localLinearApprox {h : ℝ} (hh : |h| ≤ 1) :
    dist (strongPiecewiseSVF h) (localLinearApprox strongPiecewiseSVF 0 h) = h ^ 2 := by
  have hh_bounds : -1 ≤ h ∧ h ≤ 1 := abs_le.mp hh
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have hF := coe_strongPiecewiseSVF_of_mem_Icc_neg_one_zero ⟨hh_bounds.1, hneg.le⟩
    have hL := coe_localLinearApprox_strongPiecewiseSVF_of_neg hneg
    have hfin : Metric.hausdorffEDist (Set.Icc 0 2) (Set.Icc 0 (2 - h ^ 2)) ≠ ⊤ :=
      hL ▸ hF ▸ edist_ne_top (localLinearApprox strongPiecewiseSVF 0 h) (strongPiecewiseSVF h)
    have hnonneg : (0 : ℝ) ≤ 2 - h ^ 2 := by nlinarith
    rw [NonemptyCompacts.dist_eq, hF, hL]
    refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist (sq_nonneg h) ?_ ?_) ?_
    · intro u hu; exact ⟨u, ⟨hu.1, by nlinarith [hu.2]⟩, by simp [sq_nonneg h]⟩
    · intro v hv
      by_cases hv_le : v ≤ 2 - h ^ 2
      · exact ⟨v, ⟨hv.1, hv_le⟩, by simp [sq_nonneg h]⟩
      · push Not at hv_le
        refine ⟨2 - h ^ 2, ⟨hnonneg, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hv.2]
    · rw [Metric.hausdorffDist_comm]
      refine ((Metric.le_infDist (Set.nonempty_Icc.mpr hnonneg)).mpr fun u hu ↦ ?_).trans
        (Metric.infDist_le_hausdorffDist_of_mem ⟨by norm_num, le_rfl⟩ hfin)
      rw [Real.dist_eq, abs_of_nonneg (by nlinarith [hu.2])]; linarith [hu.2]
  · simp
  · have hF := coe_strongPiecewiseSVF_of_mem_Ioc_zero_one ⟨hpos, hh_bounds.2⟩
    have hL := coe_localLinearApprox_strongPiecewiseSVF_of_nonneg hpos.le
    have hfin : Metric.hausdorffEDist (Set.Icc 0 (2 + h) ∪ {-h ^ 2}) (Set.Icc 0 (2 + h)) ≠ ⊤ :=
      hF ▸ hL ▸ edist_ne_top (strongPiecewiseSVF h) (localLinearApprox strongPiecewiseSVF 0 h)
    rw [NonemptyCompacts.dist_eq, hF, hL]
    refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist (sq_nonneg h) ?_ ?_) ?_
    · rintro u (hu | rfl)
      · exact ⟨u, hu, by simp [sq_nonneg h]⟩
      · exact ⟨0, ⟨le_rfl, by linarith⟩,
          by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg (sq_nonneg h)]⟩
    · intro v hv; exact ⟨v, Or.inl hv, by simp [sq_nonneg h]⟩
    · refine ((Metric.le_infDist (Set.nonempty_Icc.mpr (by linarith))).mpr fun v hv ↦ ?_).trans
        (Metric.infDist_le_hausdorffDist_of_mem (Or.inr rfl) hfin)
      rw [Real.dist_eq, abs_sub_comm, sub_neg_eq_add,
        abs_of_nonneg (add_nonneg hv.1 (sq_nonneg h))]; linarith [hv.1]

/-- Exact quadratic Hausdorff approximation error on `EuclideanCompacts 1`: for every `h` with
`|h| ≤ 1`,
`dist (strongPiecewiseEuclideanSVF h) (localLinearApprox strongPiecewiseEuclideanSVF 0 h) = h ^ 2`.
-/
theorem dist_strongPiecewiseEuclideanSVF_localLinearApprox {h : ℝ} (hh : |h| ≤ 1) :
    dist (strongPiecewiseEuclideanSVF h) (localLinearApprox strongPiecewiseEuclideanSVF 0 h) =
      h ^ 2 := by
  rw [strongPiecewiseEuclideanSVF_def, ← mapLinearIsometryEquiv_localLinearApprox]; dsimp only
  rw [(mapLinearIsometryEquiv euclideanOneEquiv).dist_eq,
    dist_strongPiecewiseSVF_localLinearApprox hh]

/-! ### Boundary-point derivative disparity and quadratic sharpness on `EuclideanCompacts 1` -/

/-- At `(0, euclideanOneEquiv 2)`, the right anchored metric derivative of
`strongPiecewiseEuclideanSVF` is nontrivial (`≠ {0}`). -/
theorem rightMetricDerivAnchored_strongPiecewiseEuclideanSVF_zero_two_ne :
    rightMetricDerivAnchored strongPiecewiseEuclideanSVF 0 (euclideanOneEquiv 2) ≠ {0} := by
  have h2_mem : (2 : ℝ) ∈ strongPiecewiseSVF 0 := by
    rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]; exact ⟨by norm_num, le_rfl⟩
  rw [strongPiecewiseEuclideanSVF_def,
    rightMetricDerivAnchored_mapLinearIsometryEquiv euclideanOneEquiv strongPiecewiseSVF 0 h2_mem]
  intro heq
  rw [← map_zero euclideanOneEquiv, ← mapLinearIsometryEquiv_singleton] at heq
  have hR := (mapLinearIsometryEquiv euclideanOneEquiv).injective heq
  have hmem : (1 : ℝ) ∈ (rightMetricDerivAnchored strongPiecewiseSVF 0 2 : Set ℝ) := by
    rw [coe_rightMetricDerivAnchored_strongPiecewiseSVF_zero_two]; exact ⟨zero_le_one, le_rfl⟩
  rw [hR, NonemptyCompacts.coe_singleton, mem_singleton_iff] at hmem; exact one_ne_zero hmem

/-- At `(0, euclideanOneEquiv 2)`, the left anchored metric derivative of
`strongPiecewiseEuclideanSVF` equals `{0}`. -/
theorem leftMetricDerivAnchored_strongPiecewiseEuclideanSVF_zero_two :
    leftMetricDerivAnchored strongPiecewiseEuclideanSVF 0 (euclideanOneEquiv 2) = {0} := by
  have h2_mem : (2 : ℝ) ∈ strongPiecewiseSVF 0 := by
    rw [← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]; exact ⟨by norm_num, le_rfl⟩
  have hL : leftMetricDerivAnchored strongPiecewiseSVF 0 2 = {0} :=
    NonemptyCompacts.ext (coe_leftMetricDerivAnchored_strongPiecewiseSVF_zero ⟨by norm_num, le_rfl⟩)
  rw [strongPiecewiseEuclideanSVF_def,
    leftMetricDerivAnchored_mapLinearIsometryEquiv euclideanOneEquiv strongPiecewiseSVF 0 h2_mem,
    hL, mapLinearIsometryEquiv_singleton, map_zero]

/-- At `(0, euclideanOneEquiv 2)`, the right and left anchored metric derivatives of
`strongPiecewiseEuclideanSVF` are distinct. -/
theorem rightMetricDerivAnchored_ne_leftMetricDerivAnchored_strongPiecewiseEuclideanSVF :
    rightMetricDerivAnchored strongPiecewiseEuclideanSVF 0 (euclideanOneEquiv 2) ≠
      leftMetricDerivAnchored strongPiecewiseEuclideanSVF 0 (euclideanOneEquiv 2) := by
  rw [leftMetricDerivAnchored_strongPiecewiseEuclideanSVF_zero_two]
  exact rightMetricDerivAnchored_strongPiecewiseEuclideanSVF_zero_two_ne

/-- The attachment point `(0, euclideanOneEquiv 2)` lies on the topological frontier of
`graphOn strongPiecewiseEuclideanSVF (Set.Ioo (-1) 1)`. -/
theorem mem_frontier_graphOn_strongPiecewiseEuclideanSVF_zero_two :
    (0, euclideanOneEquiv 2) ∈ frontier (graphOn strongPiecewiseEuclideanSVF (Set.Ioo (-1) 1)) := by
  have h2_mem : euclideanOneEquiv 2 ∈ strongPiecewiseEuclideanSVF 0 := by
    rw [strongPiecewiseEuclideanSVF_apply, mem_mapLinearIsometryEquiv_iff,
      euclideanOneEquiv.symm_apply_apply, ← SetLike.mem_coe, coe_strongPiecewiseSVF_zero]
    exact ⟨by norm_num, le_rfl⟩
  exact mem_frontier_graphOn_of_rightMetricDerivAnchored_ne_singleton_zero
    ⟨by norm_num, by norm_num⟩ h2_mem
    isStronglyMetricallyDiffAt_strongPiecewiseEuclideanSVF_zero.1.isRightMetricallyDiffAt
    rightMetricDerivAnchored_strongPiecewiseEuclideanSVF_zero_two_ne

/-- The Hausdorff approximation error of `localLinearApprox strongPiecewiseEuclideanSVF 0` at `0`
is `O(h ^ 2)` as `h → 0`. -/
theorem isBigO_dist_strongPiecewiseEuclideanSVF_localLinearApprox :
    Asymptotics.IsBigO (nhds 0)
      (fun h ↦ dist (strongPiecewiseEuclideanSVF h)
        (localLinearApprox strongPiecewiseEuclideanSVF 0 h))
      (fun h ↦ h ^ 2) := by
  simpa only [sub_zero, sq_abs] using
    isStronglyMetricallyDiffAt_strongPiecewiseEuclideanSVF_zero.isBigO_dist_localLinearApprox

/-- Sharpness of the quadratic Hausdorff bound: the approximation error of
`localLinearApprox strongPiecewiseEuclideanSVF 0` at `0` is not `o(h ^ 2)` as `h → 0`. -/
theorem not_isLittleO_dist_strongPiecewiseEuclideanSVF_localLinearApprox :
    ¬ Asymptotics.IsLittleO (nhds 0)
      (fun h ↦ dist (strongPiecewiseEuclideanSVF h)
        (localLinearApprox strongPiecewiseEuclideanSVF 0 h))
      (fun h ↦ h ^ 2) := by
  intro ho
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2))
  set h₀ : ℝ := min (δ / 2) (1 / 2)
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hδ) (by norm_num)
  have hh₀_lt_δ : dist h₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hh₀_abs : |h₀| ≤ 1 := by
    rw [abs_of_pos hh₀_pos]; exact (min_le_right _ _).trans (by norm_num)
  have hle := hball hh₀_lt_δ
  rw [dist_strongPiecewiseEuclideanSVF_localLinearApprox hh₀_abs,
    Real.norm_of_nonneg (sq_nonneg h₀)] at hle
  linarith [sq_pos_of_pos hh₀_pos]

/-- Joint non-vacuity and sharpness theorem on `EuclideanCompacts 1`:
`strongPiecewiseEuclideanSVF` is strongly metrically differentiable at `0`, takes non-convex
disconnected values for every `x ∈ (0, 1]`, has distinct right and left anchored metric derivatives
at the graph boundary point `(0, euclideanOneEquiv 2)`, and achieves exact quadratic Hausdorff
approximation error `h ^ 2` (`O(h ^ 2)` and not `o(h ^ 2)`). -/
theorem strongPiecewiseEuclideanSVF_joint_properties :
    IsStronglyMetricallyDiffAt strongPiecewiseEuclideanSVF 0 ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ¬ Convex ℝ (strongPiecewiseEuclideanSVF x : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ¬ IsPreconnected (strongPiecewiseEuclideanSVF x : Set (EuclideanSpace ℝ (Fin 1)))) ∧
    (0, euclideanOneEquiv 2) ∈
      frontier (graphOn strongPiecewiseEuclideanSVF (Set.Ioo (-1) 1)) ∧
    rightMetricDerivAnchored strongPiecewiseEuclideanSVF 0 (euclideanOneEquiv 2) ≠
      leftMetricDerivAnchored strongPiecewiseEuclideanSVF 0 (euclideanOneEquiv 2) ∧
    (∀ h : ℝ, |h| ≤ 1 →
      dist (strongPiecewiseEuclideanSVF h)
        (localLinearApprox strongPiecewiseEuclideanSVF 0 h) = h ^ 2) ∧
    Asymptotics.IsBigO (nhds 0)
      (fun h ↦ dist (strongPiecewiseEuclideanSVF h)
        (localLinearApprox strongPiecewiseEuclideanSVF 0 h))
      (fun h ↦ h ^ 2) ∧
    ¬ Asymptotics.IsLittleO (nhds 0)
      (fun h ↦ dist (strongPiecewiseEuclideanSVF h)
        (localLinearApprox strongPiecewiseEuclideanSVF 0 h))
      (fun h ↦ h ^ 2) :=
  ⟨isStronglyMetricallyDiffAt_strongPiecewiseEuclideanSVF_zero,
    fun _ hx ↦ ⟨not_convex_strongPiecewiseEuclideanSVF_of_mem_Ioc hx,
      not_isPreconnected_strongPiecewiseEuclideanSVF_of_mem_Ioc hx⟩,
    mem_frontier_graphOn_strongPiecewiseEuclideanSVF_zero_two,
    rightMetricDerivAnchored_ne_leftMetricDerivAnchored_strongPiecewiseEuclideanSVF,
    fun _ hh ↦ dist_strongPiecewiseEuclideanSVF_localLinearApprox hh,
    isBigO_dist_strongPiecewiseEuclideanSVF_localLinearApprox,
    not_isLittleO_dist_strongPiecewiseEuclideanSVF_localLinearApprox⟩

end Papers.arxiv_2403_02858.SetValuedMap
