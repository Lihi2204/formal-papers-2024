module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
   "Constrained quantization for the Cantor distribution with a family of constraints",
   arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
"Constrained quantization for the Cantor distribution with a family of constraints",
arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_01958/README.md.
-/

public import Papers.arxiv_2401_01958.Defs

/-!
# Voronoi Preservation and Constrained-to-Unconstrained Bridge

Structural bridge between planar constrained quantization of the Cantor probability measure with
respect to $S_j = \{ (x, y) \in \mathbb{R}^2 : -1/j \le x \le 1 \text{ and } y = x + 1/j \}$ and
one-dimensional unconstrained quantization of the Cantor distribution on $\mathbb{R}$. We prove
Voronoi preservation under $U_n^{-1}$, the parallelogram distortion decomposition along $S_n$,
strict distortion reduction under codebook insertion and clamping onto $U_n^{-1}([0, 1])$,
equivalence of constrained and unconstrained optimality, and the conditional-mean characterization
of constrained optimal points.

## Main declarations

- `preimage_cantorAxisEmbed_planarVoronoiRegion_inv`,
  `planarCantorMeasure_planarVoronoiRegion_inv`,
  `planarCantorMeasure_planarVoronoiRegion_finset_image_inv`
- `planarDistortion_image_cantorConstraintInv`, `cantorClampUnit`
- `exists_insert_realDistortion_lt`, `cantorPlanarSqDist_clamped_lt`,
  `cantorPlanarSqDist_clamped_le`
- `constrainedQuantizationError_eq_unconstrained`, `isConstrainedOptimalSet_image_inv_iff`,
  `card_eq_of_isUnconstrainedOptimalSet`,
  `cantorProbMeasure_realVoronoiRegion_pos_of_isUnconstrainedOptimalSet`,
  `subset_Icc_of_isUnconstrainedOptimalSet`
- `card_eq_of_isConstrainedOptimalSet`,
  `planarCantorMeasure_planarVoronoiRegion_pos_of_isConstrainedOptimalSet`,
  `subset_cantorConstraintSeg_of_isConstrainedOptimalSet`,
  `cantorConstraintFwd_mem_Icc_of_isConstrainedOptimalSet`,
  `fst_mem_Icc_of_isConstrainedOptimalSet`, `image_inv_image_fwd_of_isConstrainedOptimalSet`,
  `isUnconstrainedOptimalSet_image_fwd_of_isConstrainedOptimalSet`
- `eq_cantorCondMean_of_isUnconstrainedOptimalSet`,
  `preimage_cantorAxisEmbed_eq_image_euclideanFst_inter_range`,
  `eq_cantorConstraintInv_condMean_of_isConstrainedOptimalSet`,
  `eq_cantorConstraintInv_condMean_image_of_isConstrainedOptimalSet`
- `image_euclideanFst_planarVoronoiRegion_inv`,
  `image_euclideanFst_planarVoronoiRegion_pair_inv`,
  `image_euclideanFst_planarVoronoiRegion_of_isConstrainedOptimalSet`

## Source correspondence

- Section 2 (`arXiv:2401.01958`): Lemma 2.4 and Remark 2.5.
- Section 3 (`arXiv:2401.01958`): Proposition 3.3 and Theorem 3.4.

## Formalization Notes

- Statement discrepancy in Lemma 2.4 of `arXiv:2401.01958`: the printed
  formula $\pi(M((a_j, b_j) \mid \alpha_n))$ projects the full planar Voronoi region to
  $\mathbb{R}$ whenever $|\alpha_n| \ge 2$ on $S_n$ (and for any codebook on $S_n$; see
  `image_euclideanFst_planarVoronoiRegion_pair_inv` and
  `image_euclideanFst_planarVoronoiRegion_of_isConstrainedOptimalSet`), whereas the proof
  integrates along the horizontal axis
  $\pi(M((a_j, b_j) \mid \alpha_n) \cap (\mathbb{R} \times \{0\})) =
  \{ x \in \mathbb{R} : (x, 0) \in M((a_j, b_j) \mid \alpha_n) \}$ (formalized in
  `eq_cantorConstraintInv_condMean_of_isConstrainedOptimalSet` and
  `eq_cantorConstraintInv_condMean_image_of_isConstrainedOptimalSet`).
-/

@[expose] public section

namespace Papers.arxiv_2401_01958

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Voronoi Preservation under $U_n^{-1}$ -/

section VoronoiPreservation

/-- Preimage under $x \mapsto (x, 0)$ of $M(U_n^{-1}(a) \mid U_n^{-1}(\beta))$ equals
$M(a \mid \beta)$. -/
theorem preimage_cantorAxisEmbed_planarVoronoiRegion_inv (n : ℕ) (β : Set ℝ) (a : ℝ) :
    cantorAxisEmbed ⁻¹' planarVoronoiRegion (cantorConstraintInv n '' β)
      (cantorConstraintInv n a) = realVoronoiRegion β a := by
  ext x; simp only [Set.mem_preimage, mem_planarVoronoiRegion_iff, Set.forall_mem_image,
    mem_realVoronoiRegion_iff]
  refine forall₂_congr fun b _ ↦ ?_
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_cantorAxisEmbed_sq, dist_cantorAxisEmbed_sq,
    cantorPlanarSqDist_cantorConstraintInv, cantorPlanarSqDist_cantorConstraintInv, ← sq_le_sq]
  constructor <;> intro h <;> linarith

/-- The planar Cantor probability of $M(U_n^{-1}(a) \mid U_n^{-1}(\beta))$ equals the Cantor
probability of $M(a \mid \beta)$. -/
theorem planarCantorMeasure_planarVoronoiRegion_inv (n : ℕ) (β : Set ℝ) (a : ℝ) :
    planarCantorMeasure (planarVoronoiRegion (cantorConstraintInv n '' β)
      (cantorConstraintInv n a)) = cantorProbMeasure (realVoronoiRegion β a) := by
  rw [planarCantorMeasure_apply (measurableSet_planarVoronoiRegion _ _),
    preimage_cantorAxisEmbed_planarVoronoiRegion_inv]

/-- Finset-image specialization of Voronoi probability preservation under $U_n^{-1}$. -/
theorem planarCantorMeasure_planarVoronoiRegion_finset_image_inv (n : ℕ) (β : Finset ℝ) (a : ℝ) :
    planarCantorMeasure (planarVoronoiRegion (↑(β.image (cantorConstraintInv n)))
      (cantorConstraintInv n a)) = cantorProbMeasure (realVoronoiRegion (↑β) a) := by
  rw [Finset.coe_image, planarCantorMeasure_planarVoronoiRegion_inv]

end VoronoiPreservation

/-! ### Integrability Helpers and Parallelogram Distortion Decomposition -/

section ParallelogramDistortion

private lemma ae_cantorProbMeasure_of_forall_cantorSet {p : ℝ → Prop}
    (hp : ∀ x ∈ cantorSet, p x) : ∀ᵐ x ∂cantorProbMeasure, p x :=
  ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ) (fun x hx hmem ↦ hx (hp x hmem))
    cantorProbMeasure_compl_cantorSet

private lemma ae_eq_cantorProbMeasure_of_null {s : Set ℝ} (hs : cantorProbMeasure s = 0)
    {f g : ℝ → ℝ} (heq : ∀ x, x ∉ s → f x = g x) : f =ᵐ[cantorProbMeasure] g :=
  ae_iff.mpr <| measure_mono_null (t := s) (fun x hx ↦ by_contra fun hxs ↦ hx (heq x hxs)) hs

private lemma exists_mem_cantorSet_of_cantorProbMeasure_pos {s : Set ℝ}
    (hs : 0 < cantorProbMeasure s) : ∃ x ∈ cantorSet, x ∈ s := by
  by_contra! hdisj
  have hemp : cantorSet ∩ s = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxs⟩ ↦ hdisj x hx hxs
  rw [← cantorProbMeasure_inter_cantorSet s, hemp, measure_empty] at hs; exact lt_irrefl 0 hs

private lemma finset_inf'_mono {ι : Type*} {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s ⊆ t) (f : ι → ℝ) : t.inf' ht f ≤ s.inf' hs f :=
  (Finset.le_inf'_iff hs f).mpr fun _ ha ↦ Finset.inf'_le f (h ha)

private lemma finset_inf'_erase_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {p : ι} (her : (s.erase p).Nonempty) {f : ι → ℝ} (hnot : ¬ ∀ b ∈ s, f p ≤ f b) :
    (s.erase p).inf' her f = s.inf' hs f := by
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_inf' hs f
  have hq_ne : q ≠ p := fun hqp ↦ hnot fun b hb ↦ (hqp ▸ hq_eq) ▸ Finset.inf'_le f hb
  refine le_antisymm ?_ (finset_inf'_mono her hs (Finset.erase_subset p s) f)
  rw [hq_eq]; exact Finset.inf'_le f (Finset.mem_erase.mpr ⟨hq_ne, hq_mem⟩)

private lemma integrable_cantorProbMeasure_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f cantorProbMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C <|
    ae_cantorProbMeasure_of_forall_cantorSet fun x hx ↦ hC x (cantorSet_subset_unitInterval hx)

private lemma integrableOn_sub_sq (c : ℝ) (M : Set ℝ) :
    IntegrableOn (fun x : ℝ ↦ (x - c) ^ 2) M cantorProbMeasure :=
  (integrable_cantorProbMeasure_of_continuous
    ((continuous_id.sub continuous_const).pow 2)).integrableOn

private lemma continuous_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ℝ → ι → ℝ} (hg : ∀ b ∈ s, Continuous fun x ↦ g x b) :
    Continuous fun x ↦ s.inf' hs (g x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have heq : (fun x ↦ ({a} : Finset ι).inf' (Finset.singleton_nonempty a) (g x)) =
        fun x ↦ g x a := funext fun _ ↦ Finset.inf'_singleton _
    exact heq ▸ hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun x ↦ (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (g x)) =
        fun x ↦ min (g x a) (t.inf' ht (g x)) := funext fun _ ↦ Finset.inf'_cons ht _
    exact heq ▸ (hg a (Finset.mem_cons_self a t)).min
      (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))

private lemma continuous_inf'_sq {s : Finset ℝ} (hs : s.Nonempty) :
    Continuous fun x : ℝ ↦ s.inf' hs fun y ↦ (x - y) ^ 2 :=
  continuous_finset_inf' hs fun y _ ↦ (continuous_id.sub (continuous_const (y := y))).pow 2

private lemma integrable_inf'_sq {s : Finset ℝ} (hs : s.Nonempty) :
    Integrable (fun x : ℝ ↦ s.inf' hs fun y ↦ (x - y) ^ 2) cantorProbMeasure :=
  integrable_cantorProbMeasure_of_continuous (continuous_inf'_sq hs)

private lemma continuous_inf'_planarSqDist {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : α.Nonempty) : Continuous fun x : ℝ ↦ α.inf' hα fun p ↦ cantorPlanarSqDist x p :=
  continuous_finset_inf' hα fun p _ ↦
    (funext fun x ↦ cantorPlanarSqDist_def x p) ▸
      ((continuous_id.sub continuous_const).pow 2).add continuous_const

private lemma integrable_inf'_planarSqDist {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : α.Nonempty) :
    Integrable (fun x : ℝ ↦ α.inf' hα fun p ↦ cantorPlanarSqDist x p) cantorProbMeasure :=
  integrable_cantorProbMeasure_of_continuous (continuous_inf'_planarSqDist hα)

private lemma integral_cantorProbMeasure_lt_of_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ x ∈ cantorSet, f x ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ cantorSet) (hlt : f x₀ < g x₀) :
    ∫ x, f x ∂cantorProbMeasure < ∫ x, g x ∂cantorProbMeasure := by
  set ε : ℝ := (g x₀ - f x₀) / 2 with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg.sub hf).continuousAt ε hε
  set r : ℝ := min 1 δ
  have hr₀ : 0 < r := lt_min zero_lt_one hδ
  have hr₃ : r ≤ 3 := (min_le_left 1 δ).trans (by norm_num)
  let ind : ℝ → ℝ := (Metric.ball x₀ r).indicator fun _ ↦ ε
  have hind_le : ind ≤ᵐ[cantorProbMeasure] g - f := by
    refine ae_cantorProbMeasure_of_forall_cantorSet fun x hx ↦ ?_
    by_cases hxB : x ∈ Metric.ball x₀ r
    · simp only [ind, Set.indicator_of_mem hxB, Pi.sub_apply]
      have hxδ : dist x x₀ < δ := (Metric.mem_ball.mp hxB).trans_le (min_le_right 1 δ)
      linarith [(abs_lt.mp (Real.dist_eq (g x - f x) (g x₀ - f x₀) ▸ hball hxδ)).1, hε_def]
    · simp only [ind, Set.indicator_of_notMem hxB, Pi.sub_apply]; linarith [hle x hx]
  have hf_int := integrable_cantorProbMeasure_of_continuous hf
  have hg_int := integrable_cantorProbMeasure_of_continuous hg
  have hmono := integral_mono_ae ((integrable_const ε).indicator measurableSet_ball)
    (hg_int.sub hf_int) hind_le
  rw [integral_indicator_const ε measurableSet_ball, smul_eq_mul, Pi.sub_def,
    integral_sub hg_int hf_int] at hmono
  have hlow : (1 / 2 : ℝ) * r ^ cantorDim ≤ cantorProbMeasure.real (Metric.ball x₀ r) := by
    rw [cantorProbMeasure_def]; exact cantorMeasureReal_ball_lower_bound hx₀ hr₀ hr₃
  linarith [mul_pos ((by positivity : 0 < (1 / 2 : ℝ) * r ^ cantorDim).trans_le hlow) hε]

private lemma inf'_add_div_two {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) (c : ℝ) :
    s.inf' hs (fun y ↦ (g y + c) / 2) = (s.inf' hs g + c) / 2 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton _ => simp
  | cons a t _ ht ih =>
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht, ih]
    rcases le_total (g a) (t.inf' ht g) with hle | hle
    · rw [min_eq_left hle, min_eq_left (by linarith)]
    · rw [min_eq_right hle, min_eq_right (by linarith)]

/-- For any nonempty finite codebook $\beta \subseteq \mathbb{R}$, the planar distortion of
$U_n^{-1}(\beta)$ equals half the distortion of $\beta$ plus $\frac{1}{2}\int (x + 1/n)^2\,dP$. -/
theorem planarDistortion_image_cantorConstraintInv (n : ℕ) {β : Finset ℝ} (hβ : β.Nonempty) :
    planarDistortion planarCantorMeasure (β.image (cantorConstraintInv n)) =
      realDistortion cantorProbMeasure β / 2 +
        (∫ x, (x + 1 / (n : ℝ)) ^ 2 ∂cantorProbMeasure) / 2 := by
  have himg : (β.image (cantorConstraintInv n)).Nonempty := hβ.image _
  rw [planarDistortion_planarCantorMeasure himg, realDistortion_of_nonempty _ hβ]
  have hfun : (fun x : ℝ ↦
        (β.image (cantorConstraintInv n)).inf' himg (fun a ↦ cantorPlanarSqDist x a)) =
      fun x : ℝ ↦ (β.inf' hβ fun y ↦ (x - y) ^ 2) / 2 + (x + 1 / (n : ℝ)) ^ 2 / 2 := by
    funext x; rw [Finset.inf'_image]
    have hinner : (cantorPlanarSqDist x ∘ cantorConstraintInv n) =
        fun y : ℝ ↦ ((x - y) ^ 2 + (x + 1 / (n : ℝ)) ^ 2) / 2 :=
      funext fun y ↦ cantorPlanarSqDist_cantorConstraintInv n x y
    rw [hinner, inf'_add_div_two, add_div]
  have hint₂ : Integrable (fun x : ℝ ↦ (x + 1 / (n : ℝ)) ^ 2 / 2) cantorProbMeasure :=
    integrable_cantorProbMeasure_of_continuous
      (((continuous_id.add continuous_const).pow 2).div_const 2)
  rw [hfun, integral_add ((integrable_inf'_sq hβ).div_const 2) hint₂, integral_div, integral_div]

end ParallelogramDistortion

/-! ### Clamping onto $[0, 1]$ and Strict Codebook Improvement -/

section ClampingAndInsertion

/-- Projection $\mathrm{clamp}_{[0, 1]}(y) = \max(0, \min(1, y))$ of $\mathbb{R}$ onto $[0, 1]$. -/
def cantorClampUnit (y : ℝ) : ℝ := max 0 (min 1 y)

/-- Definitional unfolding of `MeasureTheory.cantorClampUnit`. -/
theorem cantorClampUnit_def (y : ℝ) : cantorClampUnit y = max 0 (min 1 y) := rfl

/-- The clamped value `cantorClampUnit y` always belongs to $[0, 1]$. -/
theorem cantorClampUnit_mem_Icc (y : ℝ) : cantorClampUnit y ∈ Set.Icc 0 1 := by
  rw [cantorClampUnit_def, Set.mem_Icc]
  exact ⟨le_max_left 0 (min 1 y), max_le zero_le_one (min_le_left 1 y)⟩

/-- Clamping acts as the identity on $[0, 1]$. -/
theorem cantorClampUnit_eq_self {y : ℝ} (hy : y ∈ Set.Icc 0 1) : cantorClampUnit y = y := by
  rw [cantorClampUnit_def, min_eq_right hy.2, max_eq_right hy.1]

private lemma sq_sub_cantorClampUnit_lt {x : ℝ} (hx : x ∈ Set.Icc 0 1) {y : ℝ}
    (hy : y ∉ Set.Icc 0 1) : (x - cantorClampUnit y) ^ 2 < (x - y) ^ 2 := by
  rw [Set.mem_Icc, not_and_or] at hy
  rcases hy with hy0 | hy1
  · push Not at hy0
    rw [cantorClampUnit_def, min_eq_right (hy0.le.trans zero_le_one), max_eq_left hy0.le]
    nlinarith [hx.1, sq_pos_of_neg hy0]
  · push Not at hy1
    rw [cantorClampUnit_def, min_eq_left hy1.le, max_eq_right zero_le_one]
    nlinarith [hx.2, sq_pos_of_pos (sub_pos.mpr hy1)]

private lemma sq_sub_cantorClampUnit_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) (y : ℝ) :
    (x - cantorClampUnit y) ^ 2 ≤ (x - y) ^ 2 := by
  by_cases hy : y ∈ Set.Icc 0 1
  · rw [cantorClampUnit_eq_self hy]
  · exact (sq_sub_cantorClampUnit_lt hx hy).le

/-- For every nonempty finite codebook $\beta \subseteq \mathbb{R}$, there exists a point
$x_0 \in \mathrm{cantorSet} \setminus \beta$ whose insertion strictly decreases the Cantor
distortion. -/
theorem exists_insert_realDistortion_lt {β : Finset ℝ} (hβ : β.Nonempty) :
    ∃ x₀ ∈ cantorSet, x₀ ∉ β ∧
      realDistortion cantorProbMeasure (insert x₀ β) < realDistortion cantorProbMeasure β := by
  classical
  let k : ℕ := β.card
  have hinj : Function.Injective (cantorWordVal (n := k)) := fun w₁ w₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_cantorCylinder_of_ne hne)
      (cantorWordVal_mem_cantorCylinder w₁) (heq ▸ cantorWordVal_mem_cantorCylinder w₂)
  have hnot_sub : ¬ Finset.univ.image (cantorWordVal (n := k)) ⊆ β := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool] at hle
    exact (Nat.lt_two_pow_self (n := k)).not_ge hle
  obtain ⟨x₀, hx₀S, hx₀_notMem⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx₀S
  have hx₀C : cantorWordVal w ∈ cantorSet := cantorWordVal_mem_cantorSet w
  have hins_ne : (insert (cantorWordVal w) β).Nonempty := Finset.insert_nonempty _ _
  refine ⟨cantorWordVal w, hx₀C, hx₀_notMem, ?_⟩
  rw [realDistortion_of_nonempty _ hins_ne, realDistortion_of_nonempty _ hβ]
  refine integral_cantorProbMeasure_lt_of_continuous (continuous_inf'_sq hins_ne)
    (continuous_inf'_sq hβ)
    (fun x _ ↦ finset_inf'_mono hβ hins_ne (Finset.subset_insert _ _) _) hx₀C ?_
  have hle := Finset.inf'_le (fun a ↦ (cantorWordVal w - a) ^ 2)
    (Finset.mem_insert_self (cantorWordVal w) β)
  have hpos : 0 < β.inf' hβ (fun a ↦ (cantorWordVal w - a) ^ 2) :=
    (Finset.lt_inf'_iff hβ).mpr fun b hb ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ hx₀_notMem (heq ▸ hb))
  linarith [show (cantorWordVal w - cantorWordVal w) ^ 2 = 0 by ring]

/-- Clamping $q \in S_t$ ($1 \le t \le n$) onto $U_n^{-1}([0, 1])$ strictly decreases its squared
distance to $(x, 0)$ for $x \in [0, 1]$ whenever $t < n$ or $U_t(q) \notin [0, 1]$. -/
theorem cantorPlanarSqDist_clamped_lt {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ cantorConstraintSeg t)
    (hstrict : t < n ∨ cantorConstraintFwd t q ∉ Set.Icc 0 1) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    cantorPlanarSqDist x (cantorConstraintInv n (cantorClampUnit (cantorConstraintFwd t q))) <
      cantorPlanarSqDist x q := by
  have hq_eq : cantorConstraintInv t (cantorConstraintFwd t q) = q := cantorConstraintInv_fwd hq.2.2
  rw [← hq_eq, cantorPlanarSqDist_cantorConstraintInv, cantorPlanarSqDist_cantorConstraintInv,
    hq_eq]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rcases hstrict with hlt_tn | hout
  · have h₁ := sq_sub_cantorClampUnit_le hx (cantorConstraintFwd t q)
    have hdiv_lt := one_div_lt_one_div_of_lt ht_pos (Nat.cast_lt.mpr hlt_tn)
    have hn_pos' : 0 < x + 1 / (n : ℝ) :=
      add_pos_of_nonneg_of_pos hx.1 (one_div_pos.mpr (Nat.cast_pos.mpr (ht.trans hlt_tn.le)))
    linarith [pow_lt_pow_left₀ (by linarith : x + 1 / (n : ℝ) < x + 1 / (t : ℝ))
      hn_pos'.le (by norm_num : 2 ≠ 0)]
  · have h₁ := sq_sub_cantorClampUnit_lt hx hout
    have hdiv_le := one_div_le_one_div_of_le ht_pos (Nat.cast_le.mpr htn)
    linarith [pow_le_pow_left₀ (add_nonneg hx.1 (by positivity))
      (by linarith : x + 1 / (n : ℝ) ≤ x + 1 / (t : ℝ)) 2]

/-- Clamping $q \in S_t$ ($1 \le t \le n$) onto $U_n^{-1}([0, 1])$ does not increase its squared
distance to any $(x, 0)$ with $x \in [0, 1]$. -/
theorem cantorPlanarSqDist_clamped_le {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ cantorConstraintSeg t)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    cantorPlanarSqDist x (cantorConstraintInv n (cantorClampUnit (cantorConstraintFwd t q))) ≤
      cantorPlanarSqDist x q := by
  by_cases hstrict : t < n ∨ cantorConstraintFwd t q ∉ Set.Icc 0 1
  · exact (cantorPlanarSqDist_clamped_lt ht htn hq hstrict hx).le
  · push Not at hstrict; obtain rfl : t = n := le_antisymm htn hstrict.1
    rw [cantorClampUnit_eq_self hstrict.2, cantorConstraintInv_fwd hq.2.2]

end ClampingAndInsertion

/-! ### Constrained-to-Unconstrained Equivalence and Structural Optimality Properties -/

section OptimalityBridge

private def clampPlanarPoint (q : EuclideanSpace ℝ (Fin 2)) : ℝ := cantorClampUnit (q 0 + q 1)

private lemma clampPlanarPoint_eq_of_mem_seg {t : ℕ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ cantorConstraintSeg t) :
    clampPlanarPoint q = cantorClampUnit (cantorConstraintFwd t q) := by
  rw [clampPlanarPoint, cantorConstraintFwd_def, hq.2.2]; ring_nf

private lemma realDistortion_image_cantorClampUnit_le {β : Finset ℝ} (hβ : β.Nonempty) :
    realDistortion cantorProbMeasure (β.image cantorClampUnit) ≤
      realDistortion cantorProbMeasure β := by
  have himg : (β.image cantorClampUnit).Nonempty := hβ.image _
  rw [realDistortion_of_nonempty _ himg, realDistortion_of_nonempty _ hβ]
  refine integral_mono_ae (integrable_inf'_sq himg) (integrable_inf'_sq hβ) ?_
  refine ae_cantorProbMeasure_of_forall_cantorSet fun x hx ↦ ?_
  dsimp only; rw [Finset.inf'_image]
  exact (Finset.le_inf'_iff hβ _).mpr fun y hy ↦
    (Finset.inf'_le _ hy).trans (sq_sub_cantorClampUnit_le (cantorSet_subset_unitInterval hx) y)

private lemma image_cantorConstraintInv_mem_admissible {n : ℕ} (hn : 1 ≤ n) {β : Finset ℝ}
    (hβ_adm : β ∈ unconstrainedAdmissible n) (hβ_sub : (↑β : Set ℝ) ⊆ Set.Icc 0 1) :
    β.image (cantorConstraintInv n) ∈ admissibleCodebooks cantorConstraintSeg n := by
  rw [mem_unconstrainedAdmissible_iff] at hβ_adm
  rw [mem_admissibleCodebooks_iff,
    Finset.card_image_of_injective _ (cantorConstraintInv_injective n)]
  refine ⟨fun p hp ↦ ?_, hβ_adm.1, hβ_adm.2⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
  exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
    (cantorConstraintInv_mem_seg_of_mem_Icc hn (hβ_sub hy))

private lemma inf'_clamped_codebook_le {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : α ∈ admissibleCodebooks cantorConstraintSeg n) {x : ℝ} (hx : x ∈ cantorSet) :
    ((α.image clampPlanarPoint).image (cantorConstraintInv n)).inf'
        (((nonempty_of_mem_admissibleCodebooks hα).image _).image _)
        (fun a ↦ cantorPlanarSqDist x a) ≤
      α.inf' (nonempty_of_mem_admissibleCodebooks hα) (fun a ↦ cantorPlanarSqDist x a) := by
  refine (Finset.le_inf'_iff _ _).mpr fun q hq ↦ ?_
  obtain ⟨t, ht_mem, hqt⟩ := Set.mem_iUnion₂.mp (hα.1 hq)
  obtain ⟨ht₁, htn⟩ := Finset.mem_Icc.mp ht_mem
  have hq'_mem : cantorConstraintInv n (cantorClampUnit (cantorConstraintFwd t q)) ∈
      (α.image clampPlanarPoint).image (cantorConstraintInv n) := by
    rw [← clampPlanarPoint_eq_of_mem_seg hqt]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
  exact (Finset.inf'_le _ hq'_mem).trans
    (cantorPlanarSqDist_clamped_le ht₁ htn hqt (cantorSet_subset_unitInterval hx))

private lemma planarDistortion_clamped_codebook_le {n : ℕ}
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : α ∈ admissibleCodebooks cantorConstraintSeg n) :
    planarDistortion planarCantorMeasure
        ((α.image clampPlanarPoint).image (cantorConstraintInv n)) ≤
      planarDistortion planarCantorMeasure α := by
  have hα_ne : α.Nonempty := nonempty_of_mem_admissibleCodebooks hα
  have hα'_ne := (hα_ne.image clampPlanarPoint).image (cantorConstraintInv n)
  rw [planarDistortion_planarCantorMeasure hα'_ne, planarDistortion_planarCantorMeasure hα_ne]
  exact integral_mono_ae (integrable_inf'_planarSqDist hα'_ne) (integrable_inf'_planarSqDist hα_ne)
    (ae_cantorProbMeasure_of_forall_cantorSet fun _ hx ↦ inf'_clamped_codebook_le hα hx)

/-- For $n \ge 1$, the $n$th constrained quantization error of the planar Cantor measure with
respect to $(S_j)_{j \ge 1}$ equals half the $n$th unconstrained quantization error of the Cantor
distribution plus $\frac{1}{2} \int (x + 1/n)^2 \, dP(x)$. -/
theorem constrainedQuantizationError_eq_unconstrained {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n =
      unconstrainedQuantizationError cantorProbMeasure n / 2 +
        (∫ x, (x + 1 / (n : ℝ)) ^ 2 ∂cantorProbMeasure) / 2 := by
  let c : ℝ := ∫ x, (x + 1 / (n : ℝ)) ^ 2 ∂cantorProbMeasure
  refine le_antisymm ?_ ?_
  · have hbound : 2 * constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - c ≤
        unconstrainedQuantizationError cantorProbMeasure n := by
      refine le_unconstrainedQuantizationError hn fun β hβ ↦ ?_
      have hβ_ne : β.Nonempty := nonempty_of_mem_unconstrainedAdmissible hβ
      let β' : Finset ℝ := β.image cantorClampUnit; have hβ'_ne : β'.Nonempty := hβ_ne.image _
      have hβ'_adm : β' ∈ unconstrainedAdmissible n :=
        ⟨Finset.card_pos.mpr hβ'_ne, Finset.card_image_le.trans hβ.2⟩
      have hβ'_sub : (↑β' : Set ℝ) ⊆ Set.Icc 0 1 := fun y hy ↦ by
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy; exact cantorClampUnit_mem_Icc z
      have hle₁ := constrainedQuantizationError_le_of_mem planarCantorMeasure
        (image_cantorConstraintInv_mem_admissible hn hβ'_adm hβ'_sub)
      rw [planarDistortion_image_cantorConstraintInv n hβ'_ne] at hle₁
      linarith [realDistortion_image_cantorClampUnit_le hβ_ne]
    linarith
  · refine le_constrainedQuantizationError (cantorConstraintSeg_nonempty le_rfl) hn fun α hα ↦ ?_
    have hβ_ne := (nonempty_of_mem_admissibleCodebooks hα).image clampPlanarPoint
    have h₁ := unconstrainedQuantizationError_le_of_mem cantorProbMeasure (n := n)
      ⟨Finset.card_pos.mpr hβ_ne, Finset.card_image_le.trans hα.2.2⟩
    have h₂ := planarDistortion_clamped_codebook_le hα
    rw [planarDistortion_image_cantorConstraintInv n hβ_ne] at h₂; linarith

/-- For $n \ge 1$ and $\beta \subseteq [0, 1]$, $U_n^{-1}(\beta)$ is constrained optimal at level
$n$ if and only if $\beta$ is unconstrained optimal at level $n$. -/
theorem isConstrainedOptimalSet_image_inv_iff {n : ℕ} (hn : 1 ≤ n) {β : Finset ℝ}
    (hβ : (↑β : Set ℝ) ⊆ Set.Icc 0 1) :
    IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n
      (β.image (cantorConstraintInv n)) ↔ IsUnconstrainedOptimalSet cantorProbMeasure n β := by
  rw [isConstrainedOptimalSet_iff, isUnconstrainedOptimalSet_iff]
  have hadm_iff : β.image (cantorConstraintInv n) ∈ admissibleCodebooks cantorConstraintSeg n ↔
      β ∈ unconstrainedAdmissible n := by
    refine ⟨fun h ↦ ?_, fun h ↦ image_cantorConstraintInv_mem_admissible hn h hβ⟩
    rw [mem_admissibleCodebooks_iff,
      Finset.card_image_of_injective _ (cantorConstraintInv_injective n)] at h
    exact ⟨h.2.1, h.2.2⟩
  refine ⟨fun ⟨hadm, herr⟩ ↦ ?_, fun ⟨hadm', herr'⟩ ↦ ⟨hadm_iff.mpr hadm', ?_⟩⟩
  · have hadm' := hadm_iff.mp hadm
    rw [planarDistortion_image_cantorConstraintInv n
        (nonempty_of_mem_unconstrainedAdmissible hadm'),
      constrainedQuantizationError_eq_unconstrained hn] at herr
    exact ⟨hadm', by linarith⟩
  · rw [planarDistortion_image_cantorConstraintInv n
        (nonempty_of_mem_unconstrainedAdmissible hadm'),
      constrainedQuantizationError_eq_unconstrained hn]; linarith

private lemma unconstrainedQuantizationError_lt_of_card_lt {n : ℕ} {β : Finset ℝ}
    (hβ : β.Nonempty) (hcard : β.card < n) :
    unconstrainedQuantizationError cantorProbMeasure n < realDistortion cantorProbMeasure β := by
  classical
  obtain ⟨x₀, -, hx₀_notMem, hlt⟩ := exists_insert_realDistortion_lt hβ
  have hins_adm : insert x₀ β ∈ unconstrainedAdmissible n := by
    rw [mem_unconstrainedAdmissible_iff, Finset.card_insert_of_notMem hx₀_notMem]
    exact ⟨Nat.le_add_left 1 β.card, Nat.succ_le_of_lt hcard⟩
  exact (unconstrainedQuantizationError_le_of_mem cantorProbMeasure hins_adm).trans_lt hlt

/-- Every unconstrained optimal set of $n$-means for the Cantor distribution has cardinality $n$. -/
theorem card_eq_of_isUnconstrainedOptimalSet {n : ℕ} {β : Finset ℝ}
    (hβ : IsUnconstrainedOptimalSet cantorProbMeasure n β) : β.card = n :=
  hβ.1.2.eq_or_lt.resolve_right fun hlt ↦ (unconstrainedQuantizationError_lt_of_card_lt
    (nonempty_of_mem_unconstrainedAdmissible hβ.1) hlt).ne' hβ.2

/-- Every point in an unconstrained optimal set of $n$-means for the Cantor distribution has a
Voronoi region of strictly positive Cantor probability. -/
theorem cantorProbMeasure_realVoronoiRegion_pos_of_isUnconstrainedOptimalSet {n : ℕ}
    {β : Finset ℝ} (hβ : IsUnconstrainedOptimalSet cantorProbMeasure n β)
    {b : ℝ} (hb : b ∈ β) : 0 < cantorProbMeasure (realVoronoiRegion (↑β) b) := by
  classical
  by_contra hle; have hzero := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hcard : β.card = n := card_eq_of_isUnconstrainedOptimalSet hβ
  rcases (hβ.1.1.trans hβ.1.2).eq_or_lt with rfl | hn2
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard; obtain rfl := Finset.mem_singleton.mp hb
    have huniv : realVoronoiRegion (↑({b} : Finset ℝ)) b = Set.univ := by
      ext x; simp [mem_realVoronoiRegion_iff]
    rw [huniv, measure_univ] at hzero; exact one_ne_zero hzero
  · let β' : Finset ℝ := β.erase b
    have hβ'_add : β'.card + 1 = n := (Finset.card_erase_add_one hb).trans hcard
    have hβ'_ne : β'.Nonempty := Finset.card_pos.mp (by omega); have hβ_ne : β.Nonempty := ⟨b, hb⟩
    have heq_dist : realDistortion cantorProbMeasure β' = realDistortion cantorProbMeasure β := by
      rw [realDistortion_of_nonempty _ hβ'_ne, realDistortion_of_nonempty _ hβ_ne]
      exact integral_congr_ae (ae_eq_cantorProbMeasure_of_null hzero fun x hmem ↦
        finset_inf'_erase_eq hβ_ne hβ'_ne fun hall ↦
          hmem (mem_realVoronoiRegion_iff.mpr fun a ha ↦ sq_le_sq.mp (hall a ha)))
    linarith [unconstrainedQuantizationError_lt_of_card_lt (n := n) hβ'_ne (by omega),
      hβ.2, heq_dist]

/-- Every unconstrained optimal set of $n$-means for the Cantor distribution lies in $[0, 1]$. -/
theorem subset_Icc_of_isUnconstrainedOptimalSet {n : ℕ} {β : Finset ℝ}
    (hβ : IsUnconstrainedOptimalSet cantorProbMeasure n β) : (↑β : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro b hb; by_contra hnot
  obtain ⟨x₁, hx₁C, hx₁M⟩ := exists_mem_cantorSet_of_cantorProbMeasure_pos
    (cantorProbMeasure_realVoronoiRegion_pos_of_isUnconstrainedOptimalSet hβ hb)
  have hβ_ne : β.Nonempty := ⟨b, hb⟩
  let β' : Finset ℝ := β.image cantorClampUnit; have hβ'_ne : β'.Nonempty := hβ_ne.image _
  have hβ'_adm : β' ∈ unconstrainedAdmissible n :=
    ⟨Finset.card_pos.mpr hβ'_ne, Finset.card_image_le.trans hβ.1.2⟩
  have hlt : realDistortion cantorProbMeasure β' < realDistortion cantorProbMeasure β := by
    rw [realDistortion_of_nonempty _ hβ'_ne, realDistortion_of_nonempty _ hβ_ne]
    refine integral_cantorProbMeasure_lt_of_continuous (continuous_inf'_sq hβ'_ne)
      (continuous_inf'_sq hβ_ne) (fun x hx ↦ ?_) hx₁C ?_
    · rw [Finset.inf'_image]
      exact (Finset.le_inf'_iff hβ_ne _).mpr fun y hy ↦ (Finset.inf'_le _ hy).trans
        (sq_sub_cantorClampUnit_le (cantorSet_subset_unitInterval hx) y)
    · have hmin_eq : β.inf' hβ_ne (fun a ↦ (x₁ - a) ^ 2) = (x₁ - b) ^ 2 :=
        le_antisymm (Finset.inf'_le _ hb) <| (Finset.le_inf'_iff hβ_ne _).mpr fun a ha ↦
          sq_le_sq.mpr (mem_realVoronoiRegion_iff.mp hx₁M a ha)
      exact hmin_eq ▸ (Finset.inf'_le _ (Finset.mem_image_of_mem cantorClampUnit hb)).trans_lt
        (sq_sub_cantorClampUnit_lt (cantorSet_subset_unitInterval hx₁C) hnot)
  linarith [unconstrainedQuantizationError_le_of_mem cantorProbMeasure hβ'_adm, hβ.2]

private lemma isUnconstrainedOptimalSet_clamped_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α) :
    IsUnconstrainedOptimalSet cantorProbMeasure n (α.image clampPlanarPoint) ∧
      planarDistortion planarCantorMeasure
        ((α.image clampPlanarPoint).image (cantorConstraintInv n)) =
        planarDistortion planarCantorMeasure α := by
  have hβ_ne : (α.image clampPlanarPoint).Nonempty :=
    (nonempty_of_mem_admissibleCodebooks hα.1).image _
  have hβ_adm : α.image clampPlanarPoint ∈ unconstrainedAdmissible n :=
    ⟨Finset.card_pos.mpr hβ_ne, Finset.card_image_le.trans hα.1.2.2⟩
  have h₁ := unconstrainedQuantizationError_le_of_mem cantorProbMeasure hβ_adm
  have h₂ := planarDistortion_clamped_codebook_le hα.1
  have h₃ := planarDistortion_image_cantorConstraintInv n hβ_ne
  have h₄ := constrainedQuantizationError_eq_unconstrained hn
  exact ⟨⟨hβ_adm, by linarith [hα.2]⟩, by linarith [hα.2]⟩

/-- Every constrained optimal set of $n$-points ($n \ge 1$) has cardinality $n$. -/
theorem card_eq_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α) : α.card = n := by
  have hβ_card := card_eq_of_isUnconstrainedOptimalSet
    (isUnconstrainedOptimalSet_clamped_of_isConstrainedOptimalSet hn hα).1
  exact le_antisymm hα.1.2.2 (hβ_card ▸ Finset.card_image_le)

/-- Every point in a constrained optimal set of $n$-points ($n \ge 1$) has a planar Voronoi region
of strictly positive planar Cantor measure. -/
theorem planarCantorMeasure_planarVoronoiRegion_pos_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ α) :
    0 < planarCantorMeasure (planarVoronoiRegion (↑α) p) := by
  classical
  by_contra hle; have hzero := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hzero_pre : cantorProbMeasure (cantorAxisEmbed ⁻¹' planarVoronoiRegion (↑α) p) = 0 := by
    rwa [← planarCantorMeasure_apply (measurableSet_planarVoronoiRegion _ _)]
  have hcard : α.card = n := card_eq_of_isConstrainedOptimalSet hn hα
  rcases hn.eq_or_lt with rfl | hn2
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard; obtain rfl := Finset.mem_singleton.mp hp
    have huniv : planarVoronoiRegion (↑({p} : Finset _)) p = Set.univ := by
      ext z; simp [mem_planarVoronoiRegion_iff]
    rw [huniv, measure_univ] at hzero; exact one_ne_zero hzero
  · let α₁ : Finset (EuclideanSpace ℝ (Fin 2)) := α.erase p
    have hα₁_add : α₁.card + 1 = n := (Finset.card_erase_add_one hp).trans hcard
    have hα₁_ne : α₁.Nonempty := Finset.card_pos.mp (by omega)
    have hα_ne : α.Nonempty := ⟨p, hp⟩
    have hα₁_adm : α₁ ∈ admissibleCodebooks cantorConstraintSeg n :=
      ⟨(Finset.coe_subset.mpr (Finset.erase_subset p α)).trans hα.1.1, by omega, by omega⟩
    have heq_dist :
        planarDistortion planarCantorMeasure α₁ = planarDistortion planarCantorMeasure α := by
      rw [planarDistortion_planarCantorMeasure hα₁_ne, planarDistortion_planarCantorMeasure hα_ne]
      refine integral_congr_ae (ae_eq_cantorProbMeasure_of_null hzero_pre fun x hmem ↦ ?_)
      refine finset_inf'_erase_eq hα_ne hα₁_ne fun hall ↦ hmem ?_
      rw [Set.mem_preimage, mem_planarVoronoiRegion_iff]; intro b hb
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_cantorAxisEmbed_sq, dist_cantorAxisEmbed_sq]
      exact hall b hb
    have hβ₁_ne : (α₁.image clampPlanarPoint).Nonempty := hα₁_ne.image _
    have hlt_err := unconstrainedQuantizationError_lt_of_card_lt (n := n) hβ₁_ne
      (Finset.card_image_le.trans_lt (by omega))
    have hclamp := planarDistortion_clamped_codebook_le hα₁_adm
    rw [planarDistortion_image_cantorConstraintInv n hβ₁_ne] at hclamp
    linarith [hα.2, heq_dist, constrainedQuantizationError_eq_unconstrained hn]

private lemma mem_seg_and_fwd_mem_Icc_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ α) :
    p ∈ cantorConstraintSeg n ∧ cantorConstraintFwd n p ∈ Set.Icc 0 1 := by
  obtain ⟨t, ht_mem, hpt⟩ := Set.mem_iUnion₂.mp (hα.1.1 hp)
  obtain ⟨ht₁, htn⟩ := Finset.mem_Icc.mp ht_mem
  have hnot_strict : ¬ (t < n ∨ cantorConstraintFwd t p ∉ Set.Icc 0 1) := fun hstrict ↦ by
    have hpos := planarCantorMeasure_planarVoronoiRegion_pos_of_isConstrainedOptimalSet hn hα hp
    rw [planarCantorMeasure_apply (measurableSet_planarVoronoiRegion _ _)] at hpos
    obtain ⟨x₁, hx₁C, hx₁M⟩ := exists_mem_cantorSet_of_cantorProbMeasure_pos hpos
    have hα_ne : α.Nonempty := nonempty_of_mem_admissibleCodebooks hα.1
    let α' := (α.image clampPlanarPoint).image (cantorConstraintInv n)
    have hα'_ne : α'.Nonempty := (hα_ne.image _).image _
    have hlt_dist :
        planarDistortion planarCantorMeasure α' < planarDistortion planarCantorMeasure α := by
      rw [planarDistortion_planarCantorMeasure hα'_ne, planarDistortion_planarCantorMeasure hα_ne]
      refine integral_cantorProbMeasure_lt_of_continuous (continuous_inf'_planarSqDist hα'_ne)
        (continuous_inf'_planarSqDist hα_ne) (fun _ hx ↦ inf'_clamped_codebook_le hα.1 hx) hx₁C ?_
      have hmin_eq : α.inf' hα_ne (fun a ↦ cantorPlanarSqDist x₁ a) = cantorPlanarSqDist x₁ p := by
        refine le_antisymm (Finset.inf'_le _ hp) ((Finset.le_inf'_iff hα_ne _).mpr fun b hb ↦ ?_)
        rw [← dist_cantorAxisEmbed_sq, ← dist_cantorAxisEmbed_sq, sq_le_sq₀ dist_nonneg dist_nonneg]
        exact mem_planarVoronoiRegion_iff.mp hx₁M b hb
      have hp'_mem : cantorConstraintInv n (cantorClampUnit (cantorConstraintFwd t p)) ∈ α' := by
        rw [← clampPlanarPoint_eq_of_mem_seg hpt]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)
      exact hmin_eq ▸ (Finset.inf'_le _ hp'_mem).trans_lt
        (cantorPlanarSqDist_clamped_lt ht₁ htn hpt hstrict (cantorSet_subset_unitInterval hx₁C))
    exact hlt_dist.ne (isUnconstrainedOptimalSet_clamped_of_isConstrainedOptimalSet hn hα).2
  push Not at hnot_strict; obtain rfl : t = n := le_antisymm htn hnot_strict.1
  exact ⟨hpt, hnot_strict.2⟩

/-- Every constrained optimal set of $n$-points ($n \ge 1$) lies entirely on $S_n$. -/
theorem subset_cantorConstraintSeg_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α) :
    (↑α : Set (EuclideanSpace ℝ (Fin 2))) ⊆ cantorConstraintSeg n :=
  fun _ hp ↦ (mem_seg_and_fwd_mem_Icc_of_isConstrainedOptimalSet hn hα hp).1

/-- For every $p$ in a constrained optimal set of $n$-points ($n \ge 1$), $U_n(p) \in [0, 1]$. -/
theorem cantorConstraintFwd_mem_Icc_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ α) : cantorConstraintFwd n p ∈ Set.Icc 0 1 :=
  (mem_seg_and_fwd_mem_Icc_of_isConstrainedOptimalSet hn hα hp).2

/-- Every point $p$ in a constrained optimal set of $n$-points ($n \ge 1$) has first coordinate in
$[-1/(2n),\; (n - 1)/(2n)]$. -/
theorem fst_mem_Icc_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ α) :
    p 0 ∈ Set.Icc (-(1 / (2 * (n : ℝ)))) (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
  have hfwd := cantorConstraintFwd_mem_Icc_of_isConstrainedOptimalSet hn hα hp
  rw [cantorConstraintFwd_def, Set.mem_Icc] at hfwd
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hlo_eq : -(1 / (2 * (n : ℝ))) = -(1 / (n : ℝ)) / 2 := by field_simp [hn0]
  have hhi_eq : ((n : ℝ) - 1) / (2 * (n : ℝ)) = (1 - 1 / (n : ℝ)) / 2 := by field_simp [hn0]
  rw [Set.mem_Icc, hlo_eq, hhi_eq]; exact ⟨by linarith [hfwd.1], by linarith [hfwd.2]⟩

/-- For every constrained optimal $\alpha$ at level $n \ge 1$, $U_n^{-1}(U_n(\alpha)) = \alpha$. -/
theorem image_inv_image_fwd_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α) :
    (α.image (cantorConstraintFwd n)).image (cantorConstraintInv n) = α := by
  ext p; simp only [Finset.mem_image]
  refine ⟨?_, fun hp ↦ ⟨cantorConstraintFwd n p, ⟨p, hp, rfl⟩,
    cantorConstraintInv_fwd (subset_cantorConstraintSeg_of_isConstrainedOptimalSet hn hα hp).2.2⟩⟩
  rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rwa [cantorConstraintInv_fwd (subset_cantorConstraintSeg_of_isConstrainedOptimalSet hn hα hq).2.2]

/-- For any constrained optimal set $\alpha$ of $n$-points ($n \ge 1$), its forward image
$U_n(\alpha)$ is an unconstrained optimal set of $n$-means for the Cantor distribution. -/
theorem isUnconstrainedOptimalSet_image_fwd_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α) :
    IsUnconstrainedOptimalSet cantorProbMeasure n (α.image (cantorConstraintFwd n)) := by
  have hsub : (↑(α.image (cantorConstraintFwd n)) : Set ℝ) ⊆ Set.Icc 0 1 := fun y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact cantorConstraintFwd_mem_Icc_of_isConstrainedOptimalSet hn hα hp
  rwa [← isConstrainedOptimalSet_image_inv_iff hn hsub,
    image_inv_image_fwd_of_isConstrainedOptimalSet hn hα]

end OptimalityBridge

/-! ### Conditional-Mean Characterization of Optimal Codebooks -/

section CentroidCondition

/-- Every point $b$ in an unconstrained optimal set $\beta$ of $n$-means for the Cantor
distribution equals the conditional expectation on its Voronoi region $M(b \mid \beta)$. -/
theorem eq_cantorCondMean_of_isUnconstrainedOptimalSet {n : ℕ} {β : Finset ℝ}
    (hβ : IsUnconstrainedOptimalSet cantorProbMeasure n β) {b : ℝ} (hb : b ∈ β) :
    b = cantorCondMean (realVoronoiRegion (↑β) b) := by
  classical
  let M : Set ℝ := realVoronoiRegion (↑β) b
  let m : ℝ := cantorCondMean M
  have hM_meas : MeasurableSet M := measurableSet_realVoronoiRegion (↑β) b
  have hM_real_pos : 0 < cantorProbMeasure.real M := ENNReal.toReal_pos
    (cantorProbMeasure_realVoronoiRegion_pos_of_isUnconstrainedOptimalSet hβ hb).ne'
    (measure_ne_top _ _)
  let γ : Finset ℝ := insert m (β.erase b)
  have hβ_ne : β.Nonempty := ⟨b, hb⟩; have hγ_ne : γ.Nonempty := Finset.insert_nonempty _ _
  have hγ_adm : γ ∈ unconstrainedAdmissible n := by
    have hcard_er := Finset.card_erase_add_one hb
    have hcard_ins : γ.card ≤ (β.erase b).card + 1 := Finset.card_insert_le m (β.erase b)
    have hcard_n : β.card ≤ n := hβ.1.2; exact ⟨Finset.card_pos.mpr hγ_ne, by omega⟩
  have hopt_le := (isUnconstrainedOptimalSet_iff_forall_le hβ.1).mp hβ γ hγ_adm
  let fβ : ℝ → ℝ := fun x ↦ β.inf' hβ_ne fun a ↦ (x - a) ^ 2
  let fγ : ℝ → ℝ := fun x ↦ γ.inf' hγ_ne fun a ↦ (x - a) ^ 2
  have hfβ_int : Integrable fβ cantorProbMeasure := integrable_inf'_sq hβ_ne
  have hfγ_int : Integrable fγ cantorProbMeasure := integrable_inf'_sq hγ_ne
  rw [realDistortion_of_nonempty _ hβ_ne, realDistortion_of_nonempty _ hγ_ne,
    ← integral_add_compl hM_meas hfβ_int, ← integral_add_compl hM_meas hfγ_int] at hopt_le
  have hM_eq : ∫ x in M, fβ x ∂cantorProbMeasure = ∫ x in M, (x - b) ^ 2 ∂cantorProbMeasure :=
    setIntegral_congr_fun hM_meas fun x hx ↦ le_antisymm (Finset.inf'_le _ hb) <|
      (Finset.le_inf'_iff hβ_ne _).mpr fun a ha ↦
        sq_le_sq.mpr (mem_realVoronoiRegion_iff.mp hx a ha)
  have hM_le : ∫ x in M, fγ x ∂cantorProbMeasure ≤ ∫ x in M, (x - m) ^ 2 ∂cantorProbMeasure :=
    setIntegral_mono_on hfγ_int.integrableOn (integrableOn_sub_sq m M) hM_meas
      fun _ _ ↦ Finset.inf'_le _ (Finset.mem_insert_self m _)
  have hMc_le : ∫ x in Mᶜ, fγ x ∂cantorProbMeasure ≤ ∫ x in Mᶜ, fβ x ∂cantorProbMeasure := by
    refine setIntegral_mono_on hfγ_int.integrableOn hfβ_int.integrableOn hM_meas.compl fun x hx ↦ ?_
    obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := Finset.exists_mem_eq_inf' hβ_ne fun a ↦ (x - a) ^ 2
    have hc₀_ne : c₀ ≠ b := fun hcb ↦ hx <| mem_realVoronoiRegion_iff.mpr fun a ha ↦
      sq_le_sq.mp ((hcb ▸ hc₀_eq) ▸ Finset.inf'_le (fun a ↦ (x - a) ^ 2) ha)
    dsimp only [fγ, fβ]; rw [hc₀_eq]
    exact Finset.inf'_le _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hc₀_ne, hc₀_mem⟩))
  have hid_int : IntegrableOn (fun x : ℝ ↦ x) M cantorProbMeasure :=
    (integrable_cantorProbMeasure_of_continuous continuous_id).integrableOn
  have hm_int : IntegrableOn (fun _ : ℝ ↦ m) M cantorProbMeasure :=
    (integrable_const m).integrableOn
  have hmean_zero : ∫ x in M, (x - m) ∂cantorProbMeasure = 0 := by
    rw [integral_sub hid_int hm_int, setIntegral_const, smul_eq_mul]
    have hm_mul : cantorProbMeasure.real M * m = ∫ x in M, x ∂cantorProbMeasure := by
      dsimp only [m]; rw [cantorCondMean_def, mul_inv_cancel_left₀ hM_real_pos.ne']
    linarith
  have hdiff_eq :
      (∫ x in M, (x - b) ^ 2 ∂cantorProbMeasure) - (∫ x in M, (x - m) ^ 2 ∂cantorProbMeasure) =
        cantorProbMeasure.real M * (b - m) ^ 2 := by
    rw [← integral_sub (integrableOn_sub_sq b M) (integrableOn_sub_sq m M)]
    have hpt : (fun x : ℝ ↦ (x - b) ^ 2 - (x - m) ^ 2) =
        fun x : ℝ ↦ (b - m) ^ 2 + (-2 * (b - m)) * (x - m) := funext fun _ ↦ by ring
    have hsub_int : IntegrableOn (fun x : ℝ ↦ x - m) M cantorProbMeasure :=
      (integrable_cantorProbMeasure_of_continuous (continuous_id.sub continuous_const)).integrableOn
    rw [hpt, integral_add (integrable_const _).integrableOn (hsub_int.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul, hmean_zero, mul_zero, add_zero]
  have hbm_zero : (b - m) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hM_real_pos) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hbm_zero)

/-- For any planar set $M \subseteq \mathbb{R}^2$, the preimage of $M$ under $x \mapsto (x, 0)$
coincides with $\pi(M \cap \mathrm{range}(\mathrm{cantorAxisEmbed}))$. -/
theorem preimage_cantorAxisEmbed_eq_image_euclideanFst_inter_range
    (M : Set (EuclideanSpace ℝ (Fin 2))) :
    cantorAxisEmbed ⁻¹' M = euclideanFst '' (M ∩ Set.range cantorAxisEmbed) := by
  ext x; refine ⟨fun hx ↦ ⟨cantorAxisEmbed x, ⟨hx, ⟨x, rfl⟩⟩, rfl⟩, ?_⟩
  rintro ⟨_, ⟨hzM, ⟨y, rfl⟩⟩, hzx⟩
  rw [euclideanFst_apply, cantorAxisEmbed_apply_zero] at hzx; exact hzx ▸ hzM

/-- Conditional-mean characterization of constrained optimal points: for every constrained optimal
set $\alpha$ of $n$-points ($n \ge 1$) and every $p \in \alpha$, $p$ equals $U_n^{-1}$ of the
conditional expectation on $\{ x \in \mathbb{R} : (x, 0) \in M(p \mid \alpha) \}$. -/
theorem eq_cantorConstraintInv_condMean_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ α) :
    p = cantorConstraintInv n
      (cantorCondMean (cantorAxisEmbed ⁻¹' planarVoronoiRegion (↑α) p)) := by
  let β : Finset ℝ := α.image (cantorConstraintFwd n)
  have hβ_opt := isUnconstrainedOptimalSet_image_fwd_of_isConstrainedOptimalSet hn hα
  have hp_inv : cantorConstraintInv n (cantorConstraintFwd n p) = p :=
    cantorConstraintInv_fwd (subset_cantorConstraintSeg_of_isConstrainedOptimalSet hn hα hp).2.2
  have hb_mean :=
    eq_cantorCondMean_of_isUnconstrainedOptimalSet hβ_opt (Finset.mem_image_of_mem _ hp)
  have hpre : realVoronoiRegion (↑β) (cantorConstraintFwd n p) =
      cantorAxisEmbed ⁻¹' planarVoronoiRegion (↑α) p := by
    rw [← preimage_cantorAxisEmbed_planarVoronoiRegion_inv n (↑β) (cantorConstraintFwd n p),
      ← Finset.coe_image, image_inv_image_fwd_of_isConstrainedOptimalSet hn hα, hp_inv]
  exact hp_inv.symm.trans (by rw [hb_mean, hpre])

/-- Projection-restricted conditional-mean characterization of constrained optimal points,
conditioning on $\pi(M(p \mid \alpha) \cap (\mathbb{R} \times \{0\}))$. -/
theorem eq_cantorConstraintInv_condMean_image_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ α) :
    p = cantorConstraintInv n (cantorCondMean
      (euclideanFst '' (planarVoronoiRegion (↑α) p ∩ Set.range cantorAxisEmbed))) := by
  rw [← preimage_cantorAxisEmbed_eq_image_euclideanFst_inter_range]
  exact eq_cantorConstraintInv_condMean_of_isConstrainedOptimalSet hn hα hp

end CentroidCondition

/-! ### Planar Voronoi Projection Geometry on $S_n$ -/

section PlanarProjectionGeometry

private lemma dist_sq_perp_fiber_cantorConstraintInv (n : ℕ) (x y₁ b : ℝ) :
    dist (WithLp.toLp 2 ![x, y₁ - x]) (cantorConstraintInv n b) ^ 2 -
      dist (WithLp.toLp 2 ![x, y₁ - x]) (cantorConstraintInv n y₁) ^ 2 = (b - y₁) ^ 2 / 2 := by
  have hsq : ∀ p q : EuclideanSpace ℝ (Fin 2),
      dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := fun p q ↦ by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rw [hsq, hsq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    cantorConstraintInv_apply_zero, cantorConstraintInv_apply_one]; ring

/-- For every subset $\beta \subseteq \mathbb{R}$ and every $y \in \mathbb{R}$, the unrestricted
first-coordinate projection of $M(U_n^{-1}(y) \mid U_n^{-1}(\beta))$ equals $\mathbb{R}$. -/
theorem image_euclideanFst_planarVoronoiRegion_inv (n : ℕ) (β : Set ℝ) (y : ℝ) :
    euclideanFst '' planarVoronoiRegion (cantorConstraintInv n '' β)
      (cantorConstraintInv n y) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ⟨WithLp.toLp 2 ![x, y - x], ?_, rfl⟩
  rw [mem_planarVoronoiRegion_iff, Set.forall_mem_image]; intro b _
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  nlinarith [dist_sq_perp_fiber_cantorConstraintInv n x y b, sq_nonneg (b - y)]

/-- For any $y_1 \ne y_2$, the first-coordinate projection of the planar Voronoi region of
$U_n^{-1}(y_1)$ with respect to $\{ U_n^{-1}(y_1), U_n^{-1}(y_2) \}$ equals $\mathbb{R}$. -/
theorem image_euclideanFst_planarVoronoiRegion_pair_inv {n : ℕ} {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) :
    euclideanFst '' planarVoronoiRegion
      ({cantorConstraintInv n y₁, cantorConstraintInv n y₂} : Set (EuclideanSpace ℝ (Fin 2)))
      (cantorConstraintInv n y₁) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ⟨WithLp.toLp 2 ![x, y₁ - x], ?_, rfl⟩
  rw [mem_planarVoronoiRegion_iff]; rintro b (rfl | rfl)
  · exact le_rfl
  · refine le_of_lt ((sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_)
    have hpos : 0 < (y₂ - y₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    linarith [dist_sq_perp_fiber_cantorConstraintInv n x y₁ y₂]

/-- For every constrained optimal set $\alpha$ of $n$-points ($n \ge 1$) and every $p \in \alpha$,
the unrestricted first-coordinate projection $\pi(M(p \mid \alpha))$ equals $\mathbb{R}$. -/
theorem image_euclideanFst_planarVoronoiRegion_of_isConstrainedOptimalSet {n : ℕ} (hn : 1 ≤ n)
    {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ α) :
    euclideanFst '' planarVoronoiRegion (↑α) p = Set.univ := by
  have hp_seg := subset_cantorConstraintSeg_of_isConstrainedOptimalSet hn hα hp
  rw [← image_inv_image_fwd_of_isConstrainedOptimalSet hn hα, Finset.coe_image,
    ← cantorConstraintInv_fwd hp_seg.2.2]
  exact image_euclideanFst_planarVoronoiRegion_inv n _ _

end PlanarProjectionGeometry

end Papers.arxiv_2401_01958
