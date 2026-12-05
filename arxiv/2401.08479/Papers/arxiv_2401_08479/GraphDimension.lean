module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ModifiedBoxDimension
public import Papers.arxiv_2401_08479.BoxDimEquiv
public import Papers.arxiv_2401_08479.HolderTimeChange

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Box-Counting Dimensions of Function Graphs and Variation Index Bounds

This module formalizes the graph dimension bounds from Section 5 of Gröger and Troscheit
(*On continuum real trees of circle maps and their graphs*, `arXiv:2401.08479`), relating the
upper and lower box-counting dimensions of $\Gamma(f)$ to Hölder exponents, anti-Hölder
exponents, and the $p$-variation index $I(f)$.

## Main declarations

- `Papers.arxiv_2401_08479.intervalGraph`, `Papers.arxiv_2401_08479.circleGraph`,
  `Papers.arxiv_2401_08479.euclideanIntervalGraph`: the graph $\Gamma(f)$ on $[0, 1]$ and
  $\mathbb{S}^1$.
- `Papers.arxiv_2401_08479.IsAntiHolderOn`: $\alpha$-anti-Hölder condition on $[0, 1]$.
- `Papers.arxiv_2401_08479.diamCoveringNumber_intervalGraph_le_strip_sum`: strip covering
  number upper bound for continuous interval graphs.
- `Papers.arxiv_2401_08479.upperBoxDim_intervalGraph_le_of_holder`,
  `Papers.arxiv_2401_08479.le_lowerBoxDim_intervalGraph_of_antiHolder`: Proposition 5.1,
  showing $\overline{\dim}_{\mathrm{B}}\Gamma(f) \le 2 - \alpha$ for $\alpha$-Hölder maps and
  $\underline{\dim}_{\mathrm{B}}\Gamma(f) \ge 2 - \alpha$ for $\alpha$-anti-Hölder maps.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 5):
  - Graph $\Gamma(f)$ and $\alpha$-anti-Hölder definition (lines 1225–1235):
    `intervalGraph`, `circleGraph`, `IsAntiHolderOn`.
  - Proposition 5.1 (lines 1237–1243): `upperBoxDim_intervalGraph_le_of_holder`,
    `le_lowerBoxDim_intervalGraph_of_antiHolder`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Graphs of Interval and Circle Functions and Anti-Hölder Condition -/

/-- The graph $\Gamma(f) = \{(x, f(x)) : x \in [0, 1]\} \subset \mathbb{R} \times \mathbb{R}$
of a real-valued function on $[0, 1]$. -/
def intervalGraph (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = f p.1}

/-- The graph $\Gamma(f) = \{(x, f(x)) : x \in \mathbb{S}^1\}$
in $\mathbb{S}^1 \times \mathbb{R}$ of a continuous circle map. -/
def circleGraph (f : C(UnitAddCircle, ℝ)) : Set (UnitAddCircle × ℝ) :=
  {p | p.2 = f p.1}

/-- The Euclidean embedding of the graph $\Gamma(f) \subset \mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def euclideanIntervalGraph (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = f (v 0)}

/-- A function $f : [0, 1] \to \mathbb{R}$ is $\alpha$-anti-Hölder if there exists $C > 0$ such
that for every $0 < \delta < 1$ and $x \in [0, 1]$ there exists $y \in [0, 1]$ with
$|x - y| < \delta$ and $|f(x) - f(y)| \ge C \delta^{\alpha}$. -/
def IsAntiHolderOn (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x ∈ Icc (0 : ℝ) 1,
    ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ C * δ ^ α ≤ |f x - f y|

/-- Membership characterization for `intervalGraph`. -/
@[simp]
theorem mem_intervalGraph {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ intervalGraph f ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = f p.1 :=
  Iff.rfl

/-- Membership characterization for `circleGraph`. -/
@[simp]
theorem mem_circleGraph {f : C(UnitAddCircle, ℝ)} {p : UnitAddCircle × ℝ} :
    p ∈ circleGraph f ↔ p.2 = f p.1 :=
  Iff.rfl

/-- Membership characterization for `euclideanIntervalGraph`. -/
@[simp]
theorem mem_euclideanIntervalGraph {f : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ euclideanIntervalGraph f ↔ v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = f (v 0) :=
  Iff.rfl

/-- Characterization of `IsAntiHolderOn`. -/
@[simp]
theorem isAntiHolderOn_iff {α : ℝ} {f : ℝ → ℝ} :
    IsAntiHolderOn α f ↔
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x ∈ Icc (0 : ℝ) 1,
        ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ C * δ ^ α ≤ |f x - f y| :=
  Iff.rfl

theorem intervalGraph_totallyBounded {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    TotallyBounded (intervalGraph f) := by
  have hcomp : IsCompact ((fun x : ℝ ↦ (x, f x)) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf)
  have heq : intervalGraph f = (fun x : ℝ ↦ (x, f x)) '' Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [intervalGraph, mem_ofPred_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨t, ht, rfl, rfl⟩; exact ⟨ht, rfl⟩
  rw [heq]
  exact hcomp.totallyBounded

theorem circleGraph_totallyBounded (f : C(UnitAddCircle, ℝ)) :
    TotallyBounded (circleGraph f) := by
  have hcomp : IsCompact ((fun x : UnitAddCircle ↦ (x, f x)) '' univ) :=
    isCompact_univ.image (continuous_id.prodMk f.continuous)
  have heq : circleGraph f = (fun x : UnitAddCircle ↦ (x, f x)) '' univ := by
    ext ⟨x, y⟩
    simp only [circleGraph, mem_ofPred_eq, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨x, rfl, h.symm⟩
    · rintro ⟨t, rfl, rfl⟩; rfl
  rw [heq]
  exact hcomp.totallyBounded

/-! ### 2. Bi-Lipschitz Graph Equivalences and Box-Counting Asymptotic Lemmas -/

private noncomputable def prodToEuclidean2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.1, p.2]

private lemma prodToEuclidean2_dist (p q : ℝ × ℝ) :
    dist (prodToEuclidean2 p) (prodToEuclidean2 q) =
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [prodToEuclidean2, Real.dist_eq, sq_abs]

private lemma biLipschitzWith_prodToEuclidean2 :
    BiLipschitzWith 1 ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ prodToEuclidean2 := by
  refine ⟨AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_,
    LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  · simp only [NNReal.coe_one, one_mul, prodToEuclidean2_dist]
    change max |p.1 - q.1| |p.2 - q.2| ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
    refine max_le ?_ ?_
    · calc |p.1 - q.1| = Real.sqrt ((p.1 - q.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.2 - q.2)])
    · calc |p.2 - q.2| = Real.sqrt ((p.2 - q.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1 - q.1)])
  · simp only [prodToEuclidean2_dist]
    change Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤
      Real.sqrt 2 * max |p.1 - q.1| |p.2 - q.2|
    have hm : (max |p.1 - q.1| |p.2 - q.2|) ^ 2 = max ((p.1 - q.1) ^ 2) ((p.2 - q.2) ^ 2) := by
      rcases le_total |p.1 - q.1| |p.2 - q.2| with h | h
      · rw [max_eq_right h, max_eq_right (sq_le_sq.mpr (by simpa [abs_abs] using h)), sq_abs]
      · rw [max_eq_left h, max_eq_left (sq_le_sq.mpr (by simpa [abs_abs] using h)), sq_abs]
    calc Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
        ≤ Real.sqrt (2 * (max |p.1 - q.1| |p.2 - q.2|) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [hm]
          linarith [le_max_left ((p.1 - q.1) ^ 2) ((p.2 - q.2) ^ 2),
            le_max_right ((p.1 - q.1) ^ 2) ((p.2 - q.2) ^ 2)]
      _ = Real.sqrt 2 * max |p.1 - q.1| |p.2 - q.2| := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (le_max_of_le_left (abs_nonneg _))]

/-- The upper box-counting dimension of $\Gamma(f)$ in Euclidean $\mathbb{R}^2$ coincides with
that in $\mathbb{R} \times \mathbb{R}$. -/
theorem upperBoxDim_euclideanIntervalGraph_eq (f : ℝ → ℝ) :
    Metric.upperBoxDim (euclideanIntervalGraph f) = Metric.upperBoxDim (intervalGraph f) := by
  have himg : prodToEuclidean2 '' intervalGraph f = euclideanIntervalGraph f := by
    ext v
    simp only [prodToEuclidean2, intervalGraph, euclideanIntervalGraph, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨hx, hy⟩, rfl⟩
      simp [hx, hy]
    · rintro ⟨hv0, hv1⟩
      refine ⟨(v 0, v 1), ⟨hv0, hv1⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [← himg]
  exact biLipschitzWith_prodToEuclidean2.biLipschitzOnWith.upperBoxDim_image

/-- The lower box-counting dimension of $\Gamma(f)$ in Euclidean $\mathbb{R}^2$ coincides with
that in $\mathbb{R} \times \mathbb{R}$. -/
theorem lowerBoxDim_euclideanIntervalGraph_eq (f : ℝ → ℝ) :
    Metric.lowerBoxDim (euclideanIntervalGraph f) = Metric.lowerBoxDim (intervalGraph f) := by
  have himg : prodToEuclidean2 '' intervalGraph f = euclideanIntervalGraph f := by
    ext v
    simp only [prodToEuclidean2, intervalGraph, euclideanIntervalGraph, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨hx, hy⟩, rfl⟩
      simp [hx, hy]
    · rintro ⟨hv0, hv1⟩
      refine ⟨(v 0, v 1), ⟨hv0, hv1⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [← himg]
  exact biLipschitzWith_prodToEuclidean2.biLipschitzOnWith.lowerBoxDim_image

private def intervalToCircleProd (p : ℝ × ℝ) : UnitAddCircle × ℝ :=
  ((p.1 : UnitAddCircle), p.2)

private lemma biLipschitzOnWith_intervalToCircleProd_short {a b : ℝ} (hab : b - a < 1 / 2) :
    BiLipschitzOnWith 1 1 intervalToCircleProd (Icc a b ×ˢ univ) := by
  have hdist : ∀ p ∈ Icc a b ×ˢ (univ : Set ℝ), ∀ q ∈ Icc a b ×ˢ (univ : Set ℝ),
      dist (intervalToCircleProd p) (intervalToCircleProd q) = dist p q := by
    intro p hp q hq
    have h1 : dist (p.1 : UnitAddCircle) (q.1 : UnitAddCircle) = dist p.1 q.1 := by
      rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, Real.dist_eq]
      have hr : round (p.1 - q.1) = 0 := round_eq_zero_iff.mpr
        ⟨by linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2],
         by linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]⟩
      rw [hr, Int.cast_zero, sub_zero]
    change max (dist (p.1 : UnitAddCircle) (q.1 : UnitAddCircle)) (dist p.2 q.2) =
      max (dist p.1 q.1) (dist p.2 q.2)
    rw [h1]
  refine ⟨fun p hp q hq ↦ ?_, fun p hp q hq ↦ ?_⟩
  · rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, hdist p hp q hq]
  · rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, hdist p hp q hq]

private lemma coveringNumber_union_le {X : Type*} [PseudoMetricSpace X] (ε : ℝ≥0)
    (A B : Set X) :
    Metric.coveringNumber ε (A ∪ B) ≤ Metric.coveringNumber ε A + Metric.coveringNumber ε B := by
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · simp [hA]
  by_cases hB : Metric.coveringNumber ε B = ⊤
  · simp [hB]
  obtain ⟨CA, hCA_sub, _, hCA_cov, hCA_card⟩ := Metric.exists_set_encard_eq_coveringNumber hA
  obtain ⟨CB, hCB_sub, _, hCB_cov, hCB_card⟩ := Metric.exists_set_encard_eq_coveringNumber hB
  have hcov : Metric.IsCover ε (A ∪ B) (CA ∪ CB) := by
    intro x hx
    rcases hx with hxA | hxB
    · obtain ⟨y, hy, hxy⟩ := hCA_cov hxA
      exact ⟨y, Or.inl hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := hCB_cov hxB
      exact ⟨y, Or.inr hy, hxy⟩
  calc Metric.coveringNumber ε (A ∪ B)
      ≤ (CA ∪ CB).encard := hcov.coveringNumber_le_encard (Set.union_subset_union hCA_sub hCB_sub)
    _ ≤ CA.encard + CB.encard := Set.encard_union_le CA CB
    _ = Metric.coveringNumber ε A + Metric.coveringNumber ε B := by rw [hCA_card, hCB_card]

private lemma upperBoxDim_union_eq {X : Type*} [MetricSpace X] (A B : Set X) :
    Metric.upperBoxDim (A ∪ B) = max (Metric.upperBoxDim A) (Metric.upperBoxDim B) := by
  refine le_antisymm ?_ (max_le (Metric.upperBoxDim_mono subset_union_left)
    (Metric.upperBoxDim_mono subset_union_right))
  have hpair : ∀ (s₁ : ℝ≥0), (∃ C₁ : ℝ≥0, Metric.HasBoxScaling C₁ s₁ A) →
      ∀ (s₂ : ℝ≥0), (∃ C₂ : ℝ≥0, Metric.HasBoxScaling C₂ s₂ B) →
      Metric.upperBoxDim (A ∪ B) ≤ max (s₁ : ℝ≥0∞) (s₂ : ℝ≥0∞) := by
    rintro s₁ ⟨C₁, hC₁⟩ s₂ ⟨C₂, hC₂⟩
    let s : ℝ≥0 := max s₁ s₂
    let C : ℝ≥0 := C₁ + C₂
    have hscale : Metric.HasBoxScaling C s (A ∪ B) := by
      refine ⟨hC₁.1.union hC₂.1, fun ε hε0 hε1 ↦ ?_⟩
      have hε_ge1 : (1 : ℝ≥0) ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
      calc (Metric.coveringNumber ε (A ∪ B) : ℝ≥0∞)
          ≤ (Metric.coveringNumber ε A : ℝ≥0∞) + (Metric.coveringNumber ε B : ℝ≥0∞) :=
            by exact_mod_cast coveringNumber_union_le ε A B
        _ ≤ ↑(C₁ * ε⁻¹ ^ (s₁ : ℝ)) + ↑(C₂ * ε⁻¹ ^ (s₂ : ℝ)) :=
            add_le_add (hC₁.2 hε0 hε1) (hC₂.2 hε0 hε1)
        _ ≤ ↑(C₁ * ε⁻¹ ^ (s : ℝ)) + ↑(C₂ * ε⁻¹ ^ (s : ℝ)) := by
            refine add_le_add (ENNReal.coe_le_coe.mpr ?_) (ENNReal.coe_le_coe.mpr ?_)
            · exact mul_le_mul_of_nonneg_left
                (NNReal.rpow_le_rpow_of_exponent_le hε_ge1
                  (NNReal.coe_le_coe.mpr (le_max_left _ _)))
                C₁.coe_nonneg
            · exact mul_le_mul_of_nonneg_left
                (NNReal.rpow_le_rpow_of_exponent_le hε_ge1
                  (NNReal.coe_le_coe.mpr (le_max_right _ _)))
                C₂.coe_nonneg
        _ = ↑(C * ε⁻¹ ^ (s : ℝ)) := by
            rw [← ENNReal.coe_add]
            congr 1
            dsimp [C]
            ring
    rw [Metric.upperBoxDim_def]
    calc (⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, Metric.HasBoxScaling C s (A ∪ B)), (s : ℝ≥0∞))
        ≤ (s : ℝ≥0∞) := iInf₂_le s ⟨C, hscale⟩
      _ = max (s₁ : ℝ≥0∞) (s₂ : ℝ≥0∞) := ENNReal.coe_max s₁ s₂
  rcases eq_top_or_lt_top (Metric.upperBoxDim A) with hA | hA
  · simp [hA]
  rcases eq_top_or_lt_top (Metric.upperBoxDim B) with hB | hB
  · simp [hB]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_half : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
  have hltA : Metric.upperBoxDim A < Metric.upperBoxDim A + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hA.ne hε_half.ne'
  have hltB : Metric.upperBoxDim B < Metric.upperBoxDim B + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hB.ne hε_half.ne'
  rw [Metric.upperBoxDim_def] at hltA hltB
  obtain ⟨s₁, hs₁⟩ := iInf_lt_iff.mp hltA
  obtain ⟨hC₁, hs₁_lt⟩ := iInf_lt_iff.mp hs₁
  obtain ⟨s₂, hs₂⟩ := iInf_lt_iff.mp hltB
  obtain ⟨hC₂, hs₂_lt⟩ := iInf_lt_iff.mp hs₂
  refine (hpair s₁ hC₁ s₂ hC₂).trans ?_
  have h_eps : (ε : ℝ≥0∞) / 2 ≤ (ε : ℝ≥0∞) := ENNReal.half_le_self
  refine max_le ?_ ?_
  · calc (s₁ : ℝ≥0∞) ≤ Metric.upperBoxDim A + (ε : ℝ≥0∞) / 2 := hs₁_lt.le
      _ ≤ max (Metric.upperBoxDim A) (Metric.upperBoxDim B) + (ε : ℝ≥0∞) :=
          add_le_add (le_max_left _ _) h_eps
  · calc (s₂ : ℝ≥0∞) ≤ Metric.upperBoxDim B + (ε : ℝ≥0∞) / 2 := hs₂_lt.le
      _ ≤ max (Metric.upperBoxDim A) (Metric.upperBoxDim B) + (ε : ℝ≥0∞) :=
          add_le_add (le_max_right _ _) h_eps

theorem upperBoxDim_circleGraph_eq (f : C(UnitAddCircle, ℝ)) :
    Metric.upperBoxDim (circleGraph f) =
      Metric.upperBoxDim (intervalGraph (fun t : ℝ ↦ f (t : UnitAddCircle))) := by
  let g : ℝ → ℝ := fun t ↦ f (t : UnitAddCircle)
  let G₁ := intervalGraph g ∩ (Icc (0 : ℝ) (1 / 3) ×ˢ univ)
  let G₂ := intervalGraph g ∩ (Icc (1 / 3 : ℝ) (2 / 3) ×ˢ univ)
  let G₃ := intervalGraph g ∩ (Icc (2 / 3 : ℝ) 1 ×ˢ univ)
  have hG_union : intervalGraph g = G₁ ∪ G₂ ∪ G₃ := by
    ext ⟨t, y⟩
    simp only [G₁, G₂, G₃, intervalGraph, mem_union, mem_inter_iff, mem_ofPred_eq, mem_prod,
      mem_Icc, mem_univ, and_true]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hy⟩
      rcases le_total t (1 / 3) with h13 | h13
      · exact Or.inl (Or.inl ⟨⟨⟨ht0, ht1⟩, hy⟩, ht0, h13⟩)
      · rcases le_total t (2 / 3) with h23 | h23
        · exact Or.inl (Or.inr ⟨⟨⟨ht0, ht1⟩, hy⟩, h13, h23⟩)
        · exact Or.inr ⟨⟨⟨ht0, ht1⟩, hy⟩, h23, ht1⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hC_union : circleGraph f = (intervalToCircleProd '' G₁) ∪
      (intervalToCircleProd '' G₂) ∪ (intervalToCircleProd '' G₃) := by
    rw [← image_union, ← image_union, ← hG_union]
    ext ⟨u, y⟩
    simp only [circleGraph, intervalToCircleProd, intervalGraph, g, mem_ofPred_eq, mem_image,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
      exact ⟨(t, f (t : UnitAddCircle)), ⟨Ico_subset_Icc_self ht, rfl⟩, rfl, rfl⟩
    · rintro ⟨p, ⟨_, hp2⟩, rfl, rfl⟩
      exact hp2
  have h1 : Metric.upperBoxDim (intervalToCircleProd '' G₁) = Metric.upperBoxDim G₁ :=
    ((biLipschitzOnWith_intervalToCircleProd_short (by norm_num : (1 / 3 : ℝ) - 0 < 1 / 2)).mono
      inter_subset_right).upperBoxDim_image
  have h2 : Metric.upperBoxDim (intervalToCircleProd '' G₂) = Metric.upperBoxDim G₂ :=
    ((biLipschitzOnWith_intervalToCircleProd_short
      (by norm_num : (2 / 3 : ℝ) - 1 / 3 < 1 / 2)).mono inter_subset_right).upperBoxDim_image
  have h3 : Metric.upperBoxDim (intervalToCircleProd '' G₃) = Metric.upperBoxDim G₃ :=
    ((biLipschitzOnWith_intervalToCircleProd_short
      (by norm_num : (1 : ℝ) - 2 / 3 < 1 / 2)).mono inter_subset_right).upperBoxDim_image
  rw [hC_union, upperBoxDim_union_eq, upperBoxDim_union_eq, h1, h2, h3,
    hG_union, upperBoxDim_union_eq, upperBoxDim_union_eq]

section AsymptoticBounds

variable {X : Type*} [MetricSpace X]

/-- Polynomial upper bound on diameter covering numbers implies
`upperBoxDim S ≤ ENNReal.ofReal α`. -/
lemma upperBoxDim_le_of_diamCoveringNumber_le {S : Set X} (hS : TotallyBounded S)
    {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hcov : ∀ r : ℝ, 0 < r → r < 1 → (Metric.diamCoveringNumber r S : ℝ) ≤ C * r ^ (-α)) :
    Metric.upperBoxDim S ≤ ENNReal.ofReal α := by
  rw [upperBoxDim_eq_limsup_diamCoveringNumber hS]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let s : ℝ := α + (ε : ℝ)
  have hs_pos : 0 < s := by linarith
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (Real.log (Metric.diamCoveringNumber r S : ℝ) / (-Real.log r)) ≤
        ENNReal.ofReal s := by
    let δ₀ : ℝ := min (1 / 2) ((C + 1) ^ (-1 / (ε : ℝ)))
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with r hr
    have hr1 : r < 1 := hr.2.trans_le ((min_le_left _ _).trans (by norm_num))
    have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr1)
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos (Metric.diamCoveringNumber r S) with hN0 | hNpos
    · simp [hN0, hs_pos.le]
    · have hr_le : r ≤ (C + 1) ^ (-1 / (ε : ℝ)) := hr.2.le.trans (min_le_right _ _)
      have hC_le : C ≤ r ^ (-(ε : ℝ)) := by
        calc C ≤ C + 1 := by linarith
          _ = ((C + 1) ^ (-1 / (ε : ℝ))) ^ (-(ε : ℝ)) := by
              rw [← Real.rpow_mul (by linarith)]
              have : -1 / (ε : ℝ) * -(ε : ℝ) = 1 := by field_simp [hε0.ne']
              rw [this, Real.rpow_one]
          _ ≤ r ^ (-(ε : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hr.1 hr_le (by linarith)
      have hN_le : (Metric.diamCoveringNumber r S : ℝ) ≤ r ^ (-s) := by
        calc (Metric.diamCoveringNumber r S : ℝ) ≤ C * r ^ (-α) := hcov r hr.1 hr1
          _ ≤ r ^ (-(ε : ℝ)) * r ^ (-α) :=
              mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hr.1.le _)
          _ = r ^ (-(ε : ℝ) + -α) := (Real.rpow_add hr.1 _ _).symm
          _ = r ^ (-s) := by congr 1; dsimp [s]; ring
      have hlog_le : Real.log (Metric.diamCoveringNumber r S : ℝ) ≤ s * (-Real.log r) := by
        have := (Real.log_le_log (Nat.cast_pos.mpr hNpos) hN_le).trans_eq (Real.log_rpow hr.1 (-s))
        linarith
      exact (div_le_iff₀ hnlog).mpr hlog_le
  calc Filter.limsup
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (Metric.diamCoveringNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0)
      ≤ ENNReal.ofReal s := Filter.limsup_le_of_le (by isBoundedDefault) hev
    _ = ENNReal.ofReal α + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hα (NNReal.coe_nonneg ε)]

private lemma bddAbove_separatedCard {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr0 : 0 < r) :
    BddAbove {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧ IsStrictSeparated r (A : Set X) ∧
      A.card = n} := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hS (r / 2) (half_pos hr0)
  refine ⟨ht_fin.toFinset.card, ?_⟩
  rintro n ⟨A, hAS, hAsep, rfl⟩
  have hex : ∀ x ∈ A, ∃ c ∈ t, x ∈ Metric.ball c (r / 2) := by
    intro x hx
    have hmem := ht_cov (hAS (Finset.mem_coe.mpr hx))
    simp only [mem_iUnion, exists_prop] at hmem
    exact hmem
  choose c hc_mem hx_ball using hex
  let f_map : {x // x ∈ A} → X := fun x ↦ c x.1 x.2
  have hinj : Set.InjOn f_map univ := by
    rintro ⟨x, hx⟩ _ ⟨y, hy⟩ _ hxy
    by_contra hne
    have hne' : x ≠ y := fun h ↦ hne (Subtype.ext h)
    have hgt : r < dist x y := hAsep x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy) hne'
    have h1 : dist x (f_map ⟨x, hx⟩) < r / 2 := Metric.mem_ball.mp (hx_ball x hx)
    have h2 : dist y (f_map ⟨y, hy⟩) < r / 2 := Metric.mem_ball.mp (hx_ball y hy)
    rw [hxy] at h1
    have htri : dist x y ≤ dist x (f_map ⟨y, hy⟩) + dist y (f_map ⟨y, hy⟩) :=
      dist_triangle_right x y (f_map ⟨y, hy⟩)
    linarith
  have hsub : (Finset.univ.image f_map) ⊆ ht_fin.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact ht_fin.mem_toFinset.mpr (hc_mem x.1 x.2)
  calc A.card = Fintype.card {x // x ∈ A} := (Fintype.card_coe A).symm
    _ = (Finset.univ.image f_map).card :=
        (Finset.card_image_of_injOn
          (fun x _ y _ hxy ↦ hinj (mem_univ x) (mem_univ y) hxy)).symm
    _ ≤ ht_fin.toFinset.card := Finset.card_le_card hsub

/-- Polynomial lower bound on separated point counts implies `ENNReal.ofReal α ≤ lowerBoxDim S`. -/
lemma le_lowerBoxDim_of_separatedCardNumber_ge {S : Set X} (hS : TotallyBounded S)
    {α c : ℝ} (hc : 0 < c) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsep : ∀ r : ℝ, 0 < r → r < r₀ → c * r ^ (-α) ≤ (separatedCardNumber r S : ℝ)) :
    ENNReal.ofReal α ≤ Metric.lowerBoxDim S := by
  rw [lowerBoxDim_eq_liminf_separatedCardNumber hS]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  by_cases hαε : α ≤ (ε : ℝ)
  · have hle : ENNReal.ofReal α ≤ (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hαε
    exact hle.trans le_add_self
  · push Not at hαε
    let s : ℝ := α - (ε : ℝ)
    have hs_pos : 0 < s := sub_pos.mpr hαε
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        ENNReal.ofReal s ≤
          ENNReal.ofReal (Real.log (separatedCardNumber r S : ℝ) / (-Real.log r)) := by
      let δ₁ : ℝ := min (min r₀ (1 / 2)) ((min c 1) ^ (1 / (ε : ℝ)))
      have hc1_pos : 0 < min c 1 := lt_min hc zero_lt_one
      have hδ₁_pos : 0 < δ₁ :=
        lt_min (lt_min hr₀ (by norm_num)) (Real.rpow_pos_of_pos hc1_pos _)
      filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with r hr
      have hr_r₀ : r < r₀ := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hr1 : r < 1 :=
        hr.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num)))
      have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr1)
      have hr_le : r ≤ (min c 1) ^ (1 / (ε : ℝ)) := hr.2.le.trans (min_le_right _ _)
      have hr_eps_le : r ^ (ε : ℝ) ≤ c := by
        calc r ^ (ε : ℝ) ≤ ((min c 1) ^ (1 / (ε : ℝ))) ^ (ε : ℝ) :=
              Real.rpow_le_rpow hr.1.le hr_le hε0.le
          _ = min c 1 := by
              rw [← Real.rpow_mul hc1_pos.le, one_div_mul_cancel hε0.ne', Real.rpow_one]
          _ ≤ c := min_le_left _ _
      have hs_le_N : r ^ (-s) ≤ (separatedCardNumber r S : ℝ) := by
        have hpos_rpow : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr.1 _
        calc r ^ (-s) = r ^ (ε : ℝ) * r ^ (-α) := by
              rw [← Real.rpow_add hr.1]; congr 1; ring
          _ ≤ c * r ^ (-α) := mul_le_mul_of_nonneg_right hr_eps_le hpos_rpow.le
          _ ≤ (separatedCardNumber r S : ℝ) := hsep r hr.1 hr_r₀
      have hlog_ge : s * (-Real.log r) ≤ Real.log (separatedCardNumber r S : ℝ) := by
        have h1 : Real.log (r ^ (-s)) ≤ Real.log (separatedCardNumber r S : ℝ) :=
          Real.log_le_log (Real.rpow_pos_of_pos hr.1 _) hs_le_N
        rw [Real.log_rpow hr.1] at h1
        linarith
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hnlog).mpr hlog_ge)
    calc ENNReal.ofReal α = ENNReal.ofReal (s + (ε : ℝ)) := by congr 1; ring
      _ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add hs_pos.le (NNReal.coe_nonneg ε)]
      _ ≤ Filter.liminf
            (fun r : ℝ ↦
              ENNReal.ofReal (Real.log (separatedCardNumber r S : ℝ) / (-Real.log r)))
            (𝓝[>] 0) + (ε : ℝ≥0∞) := by
          gcongr
          exact Filter.le_liminf_of_le (by isBoundedDefault) hev

end AsymptoticBounds

/-! ### 3. Strip Covering Bound for Interval Graphs -/

/-- Strip covering number upper bound for continuous interval graphs. -/
theorem diamCoveringNumber_intervalGraph_le_strip_sum {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let m : ℕ := ⌈1 / r⌉₊
    ∃ ω : Fin m → ℝ,
      (∀ j : Fin m, 0 ≤ ω j) ∧
      (∀ j : Fin m, ∃ a b : ℝ,
        (j.1 : ℝ) / m ≤ a ∧ a ≤ b ∧ b ≤ ((j.1 + 1 : ℕ) : ℝ) / m ∧
        ω j = |f b - f a|) ∧
      (Metric.diamCoveringNumber r (intervalGraph f) : ℝ) ≤
        ∑ j : Fin m, 2 * (ω j / r + 3) := by
  intro m
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hinv_m_le : (1 : ℝ) / m ≤ r := by
    rw [div_le_iff₀ hm_real_pos]
    have h1 : 1 / r ≤ (m : ℝ) := Nat.le_ceil (1 / r)
    have h2 := (div_le_iff₀ hr0).mp h1
    linarith
  let seg : Fin m → Set ℝ := fun j ↦ Icc ((j.1 : ℝ) / m) (((j.1 + 1 : ℕ) : ℝ) / m)
  have hseg_sub : ∀ j : Fin m, seg j ⊆ Icc (0 : ℝ) 1 := by
    intro j
    refine Icc_subset_Icc (by positivity) ?_
    rw [div_le_one hm_real_pos]
    exact_mod_cast Nat.succ_le_of_lt j.2
  have hseg_ne : ∀ j : Fin m, (seg j).Nonempty := by
    intro j
    refine ⟨(j.1 : ℝ) / m, le_rfl, ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) hm_real_pos.le
  have hseg_comp : ∀ j : Fin m, IsCompact (seg j) := fun _ ↦ isCompact_Icc
  let pairSet : Fin m → Set (ℝ × ℝ) := fun j ↦ seg j ×ˢ seg j
  have hpair_comp : ∀ j : Fin m, IsCompact (pairSet j) := fun j ↦ (hseg_comp j).prod (hseg_comp j)
  have hpair_ne : ∀ j : Fin m, (pairSet j).Nonempty := fun j ↦ (hseg_ne j).prod (hseg_ne j)
  have hpair_cont : ∀ j : Fin m, ContinuousOn (fun p : ℝ × ℝ ↦ |f p.2 - f p.1|) (pairSet j) := by
    intro j
    refine ContinuousOn.abs ?_
    exact (hf.comp continuousOn_snd (fun p (hp : p ∈ pairSet j) ↦ hseg_sub j hp.2)).sub
      (hf.comp continuousOn_fst (fun p (hp : p ∈ pairSet j) ↦ hseg_sub j hp.1))
  have hex_max : ∀ j : Fin m, ∃ p ∈ pairSet j,
      ∀ q ∈ pairSet j, |f q.2 - f q.1| ≤ |f p.2 - f p.1| := fun j ↦
    (hpair_comp j).exists_isMaxOn (hpair_ne j) (hpair_cont j)
  choose p_max hp_mem hp_isMax using hex_max
  let ω : Fin m → ℝ := fun j ↦ |f (p_max j).2 - f (p_max j).1|
  refine ⟨ω, fun _ ↦ abs_nonneg _, fun j ↦ ?_, ?_⟩
  · rcases le_total (p_max j).1 (p_max j).2 with hab | hba
    · exact ⟨(p_max j).1, (p_max j).2, (hp_mem j).1.1, hab, (hp_mem j).2.2, rfl⟩
    · exact ⟨(p_max j).2, (p_max j).1, (hp_mem j).2.1, hba, (hp_mem j).1.2,
        abs_sub_comm _ _⟩
  · let y₀ : Fin m → ℝ := fun j ↦ f ((j.1 : ℝ) / m)
    let K : Fin m → ℕ := fun j ↦ ⌈ω j / r⌉₊ + 1
    let idxType := Σ j : Fin m, Fin (2 * K j + 1)
    let box : idxType → Set (ℝ × ℝ) := fun ⟨j, l⟩ ↦
      seg j ×ˢ Icc (y₀ j + ((l.1 : ℤ) - (K j : ℤ) : ℝ) * r)
        (y₀ j + ((l.1 : ℤ) - (K j : ℤ) + 1 : ℝ) * r)
    have hcov : intervalGraph f ⊆ ⋃ idx : idxType, box idx := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy
      subst hy
      let j_nat : ℕ := min (⌊x * (m : ℝ)⌋₊) (m - 1)
      have hj_lt : j_nat < m :=
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm_pos zero_lt_one)
      let j : Fin m := ⟨j_nat, hj_lt⟩
      have hxj : x ∈ seg j := by
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ hm_real_pos]
          have h1 : (j_nat : ℝ) ≤ ⌊x * (m : ℝ)⌋₊ := Nat.cast_le.mpr (Nat.min_le_left _ _)
          exact h1.trans (Nat.floor_le (mul_nonneg hx.1 hm_real_pos.le))
        · rw [le_div_iff₀ hm_real_pos]
          change x * (m : ℝ) ≤ ((j_nat + 1 : ℕ) : ℝ)
          rcases le_or_gt (⌊x * (m : ℝ)⌋₊) (m - 1) with hle | hgt
          · have hj_eq : j_nat = ⌊x * (m : ℝ)⌋₊ := Nat.min_eq_left hle
            rw [hj_eq, Nat.cast_add, Nat.cast_one]
            exact (Nat.lt_floor_add_one (x * (m : ℝ))).le
          · have hj_eq : j_nat = m - 1 := Nat.min_eq_right hgt.le
            have hsucc : j_nat + 1 = m := by omega
            rw [hsucc]
            calc x * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hx.2 hm_real_pos.le
              _ = (m : ℝ) := one_mul _
      have hdiff_le : |f x - y₀ j| ≤ ω j :=
        hp_isMax j ((j.1 : ℝ) / m, x) ⟨⟨le_rfl,
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) hm_real_pos.le⟩, hxj⟩
      let d : ℤ := ⌊(f x - y₀ j) / r⌋
      have hd_lower : (d : ℝ) ≤ (f x - y₀ j) / r := Int.floor_le _
      have hd_upper : (f x - y₀ j) / r < (d : ℝ) + 1 := Int.lt_floor_add_one _
      have hd_abs : |d| ≤ (K j : ℤ) := by
        rw [abs_le]
        have hK_ge : ω j / r + 1 ≤ (K j : ℝ) := by
          dsimp [K]
          rw [Nat.cast_add, Nat.cast_one]
          linarith [Nat.le_ceil (ω j / r)]
        have hdiv_abs : |(f x - y₀ j) / r| ≤ ω j / r := by
          rw [abs_div, abs_of_pos hr0]
          exact div_le_div_of_nonneg_right hdiff_le hr0.le
        have h1 : -((K j : ℤ) : ℝ) ≤ (d : ℝ) := by
          rw [Int.cast_natCast]
          have := (abs_le.mp hdiv_abs).1
          linarith
        have h2 : (d : ℝ) ≤ ((K j : ℤ) : ℝ) := by
          rw [Int.cast_natCast]
          have := (abs_le.mp hdiv_abs).2
          linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      let l_int : ℤ := d + (K j : ℤ)
      have hl_nonneg : 0 ≤ l_int := by linarith [(abs_le.mp hd_abs).1]
      have hl_lt : l_int < (2 * K j + 1 : ℕ) := by
        have : l_int ≤ 2 * (K j : ℤ) := by linarith [(abs_le.mp hd_abs).2]
        exact_mod_cast Int.lt_add_one_iff.mpr this
      let l : Fin (2 * K j + 1) := ⟨l_int.toNat, by omega⟩
      have hl_cast : ((l.1 : ℤ) : ℝ) - ((K j : ℤ) : ℝ) = (d : ℝ) := by
        have h1 : (l.1 : ℤ) = l_int := Int.toNat_of_nonneg hl_nonneg
        have h2 : (l.1 : ℤ) - (K j : ℤ) = d := by dsimp [l_int] at h1; linarith
        exact_mod_cast h2
      refine mem_iUnion.mpr ⟨⟨j, l⟩, ?_⟩
      dsimp only [box]
      refine ⟨hxj, ?_, ?_⟩
      · erw [hl_cast]
        have := (le_div_iff₀ hr0).mp hd_lower
        linarith
      · erw [hl_cast]
        have := (div_lt_iff₀ hr0).mp hd_upper
        linarith
    have hdiam : ∀ idx : idxType, Bornology.IsBounded (box idx) ∧ Metric.diam (box idx) ≤ r := by
      rintro ⟨j, l⟩
      refine ⟨(isCompact_Icc.prod isCompact_Icc).isBounded,
        Metric.diam_le_of_forall_dist_le hr0.le ?_⟩
      rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
      refine max_le ?_ ?_
      · rw [Real.dist_eq, abs_le]
        have hw : ((j.1 + 1 : ℕ) : ℝ) / m - (j.1 : ℝ) / m = 1 / m := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
      · rw [Real.dist_eq, abs_le]
        have hheight : (y₀ j + ((l.1 : ℤ) - (K j : ℤ) + 1 : ℝ) * r) -
            (y₀ j + ((l.1 : ℤ) - (K j : ℤ) : ℝ) * r) = r := by ring
        constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
    let e := Fintype.equivFin idxType
    have hdiam_cov : Metric.HasDiamCover r (intervalGraph f) (Fintype.card idxType) :=
      ⟨fun k ↦ box (e.symm k), fun x hx ↦ by
        obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hcov hx)
        exact mem_iUnion.mpr ⟨e idx, by simpa using hidx⟩,
        fun k ↦ hdiam (e.symm k)⟩
    have hN_le : Metric.diamCoveringNumber r (intervalGraph f) ≤ Fintype.card idxType :=
      csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hdiam_cov
    calc (Metric.diamCoveringNumber r (intervalGraph f) : ℝ)
        ≤ (Fintype.card idxType : ℝ) := Nat.cast_le.mpr hN_le
      _ = ∑ j : Fin m, ((2 * K j + 1 : ℕ) : ℝ) := by
          simp [idxType, Fintype.card_sigma]
      _ ≤ ∑ j : Fin m, 2 * (ω j / r + 3) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp [K]
          have hceil : ((⌈ω j / r⌉₊ : ℕ) : ℝ) < ω j / r + 1 := Nat.ceil_lt_add_one (by positivity)
          push_cast
          linarith

/-! ### 4. Proposition 5.1: Hölder Upper Bound and Anti-Hölder Lower Bound -/

/-- **Proposition 5.1(1)**: if $f : [0, 1] \to \mathbb{R}$ is $\alpha$-Hölder with
$\alpha \in (0, 1]$, then $\overline{\dim}_{\mathrm{B}} \Gamma(f) \le 2 - \alpha$. -/
theorem upperBoxDim_intervalGraph_le_of_holder {C : ℝ≥0} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → ℝ} (hf : HolderOnWith C ⟨α, hα0.le⟩ f (Icc 0 1)) :
    Metric.upperBoxDim (intervalGraph f) ≤ ENNReal.ofReal (2 - α) := by
  have hcont : ContinuousOn f (Icc 0 1) := hf.continuousOn hα0
  have htb : TotallyBounded (intervalGraph f) := intervalGraph_totallyBounded hcont
  refine upperBoxDim_le_of_diamCoveringNumber_le htb (by linarith)
    (by positivity : (0 : ℝ) < 4 * (C : ℝ) + 12) fun r hr0 hr1 ↦ ?_
  obtain ⟨ω, _, hω_att, hcov⟩ := diamCoveringNumber_intervalGraph_le_strip_sum hcont hr0 hr1
  let m : ℕ := ⌈1 / r⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_le : (m : ℝ) ≤ 2 / r := by
    have h1 : (m : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) < 1 / r := (one_lt_div hr0).mpr hr1
    have h2r : 2 / r = 1 / r + 1 / r := by ring
    linarith
  have hinv_m_le : (1 : ℝ) / m ≤ r := by
    rw [div_le_iff₀ hm_real_pos]
    have h1 : 1 / r ≤ (m : ℝ) := Nat.le_ceil (1 / r)
    linarith [(div_le_iff₀ hr0).mp h1]
  have hω_le : ∀ j : Fin m, ω j ≤ (C : ℝ) * r ^ α := by
    intro j
    obtain ⟨a, b, ha, hab, hb, hωj⟩ := hω_att j
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ha, by
      calc a ≤ b := hab
        _ ≤ ((j.1 + 1 : ℕ) : ℝ) / m := hb
        _ ≤ 1 := (div_le_one hm_real_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2)⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hab, by
      calc b ≤ ((j.1 + 1 : ℕ) : ℝ) / m := hb
        _ ≤ 1 := (div_le_one hm_real_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2)⟩
    have hd_le : dist a b ≤ r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      have hwidth : ((j.1 + 1 : ℕ) : ℝ) / m - (j.1 : ℝ) / m = 1 / m := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      linarith
    have hhold := hf.dist_le_of_le ha_mem hb_mem hd_le
    rw [Real.dist_eq, abs_sub_comm] at hhold
    rw [hωj]
    exact hhold
  have hr_mono : r ^ (-1 : ℝ) ≤ r ^ (-(2 - α)) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
  calc (Metric.diamCoveringNumber r (intervalGraph f) : ℝ)
      ≤ ∑ j : Fin m, 2 * (ω j / r + 3) := hcov
    _ ≤ ∑ _j : Fin m, 2 * (((C : ℝ) * r ^ α) / r + 3) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := div_le_div_of_nonneg_right (hω_le j) hr0.le
        linarith
    _ = (m : ℝ) * (2 * (((C : ℝ) * r ^ α) / r + 3)) := by simp
    _ ≤ (2 / r) * (2 * (((C : ℝ) * r ^ α) / r + 3)) := by
        refine mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = 4 * (C : ℝ) * (r ^ α * r ^ (-2 : ℝ)) + 12 * r ^ (-1 : ℝ) := by
        rw [Real.rpow_neg hr0.le, Real.rpow_two, Real.rpow_neg hr0.le, Real.rpow_one]
        field_simp [hr0.ne']
        ring
    _ = 4 * (C : ℝ) * r ^ (-(2 - α)) + 12 * r ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hr0]
        congr 1
        congr 1
        ring_nf
    _ ≤ 4 * (C : ℝ) * r ^ (-(2 - α)) + 12 * r ^ (-(2 - α)) := by
        gcongr
    _ = (4 * (C : ℝ) + 12) * r ^ (-(2 - α)) := by ring

/-- **Proposition 5.1(2)**: if $f : [0, 1] \to \mathbb{R}$ is continuous and $\alpha$-anti-Hölder,
then $\underline{\dim}_{\mathrm{B}} \Gamma(f) \ge 2 - \alpha$. -/
theorem le_lowerBoxDim_intervalGraph_of_antiHolder {α : ℝ}
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1)) (hf_anti : IsAntiHolderOn α f) :
    ENNReal.ofReal (2 - α) ≤ Metric.lowerBoxDim (intervalGraph f) := by
  by_cases hα1 : α ≤ 1
  · obtain ⟨C, hC, hanti⟩ := hf_anti
    have htb : TotallyBounded (intervalGraph f) := intervalGraph_totallyBounded hf_cont
    have h2α_pos : 0 < 2 - α := by linarith
    let c₀ : ℝ := C / 16
    refine le_lowerBoxDim_of_separatedCardNumber_ge htb (by positivity : 0 < c₀)
      (by norm_num : (0 : ℝ) < 1 / 8) fun r hr0 hr1 ↦ ?_
    let δ : ℝ := 2 * r
    have hδ0 : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 4 := by dsimp [δ]; linarith
    let m : ℕ := ⌊1 / (2 * δ)⌋₊
    have hm_ge1 : 1 ≤ m := Nat.le_floor (by
      rw [Nat.cast_one, one_le_div (by positivity)]
      linarith)
    have hm_real : 1 / (4 * δ) ≤ (m : ℝ) := by
      have h1 : 1 / (2 * δ) - 1 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one (1 / (2 * δ))]
      have h2 : 1 / (4 * δ) ≤ 1 / (2 * δ) - 1 := by
        have : 1 ≤ 1 / (4 * δ) := (one_le_div (by positivity)).mpr (by linarith)
        have : 1 / (2 * δ) = 2 * (1 / (4 * δ)) := by ring
        linarith
      linarith
    let L : ℕ := ⌊C * r ^ α / (2 * r)⌋₊
    have hex_pts : ∀ (j : Fin m) (l : Fin (L + 1)),
        ∃ t : ℝ, t ∈ Icc ((2 * (j.1 : ℝ)) * δ) ((2 * (j.1 : ℝ) + 1) * δ) ∧
          f t = min (f ((2 * (j.1 : ℝ) + 1 / 2) * δ))
            (f (Classical.choose (hanti r hr0 (by linarith) ((2 * (j.1 : ℝ) + 1 / 2) * δ)
              ⟨by positivity, by
                have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
                have hm_le : (m : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
                have hprod : (m : ℝ) * (2 * δ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_le
                nlinarith⟩))) + (l.1 : ℝ) * (2 * r) := by
      intro j l
      let xⱼ : ℝ := (2 * (j.1 : ℝ) + 1 / 2) * δ
      have hxⱼ_mem : xⱼ ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
        have hm_le : (m : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
        have hprod : (m : ℝ) * (2 * δ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_le
        dsimp [xⱼ]
        nlinarith
      have hy_ex := hanti r hr0 (by linarith) xⱼ hxⱼ_mem
      let yⱼ : ℝ := Classical.choose hy_ex
      have hyⱼ_spec := Classical.choose_spec hy_ex
      have hyⱼ_in : yⱼ ∈ Icc ((2 * (j.1 : ℝ)) * δ) ((2 * (j.1 : ℝ) + 1) * δ) := by
        have habs := abs_lt.mp hyⱼ_spec.2.1
        dsimp [xⱼ, δ] at habs ⊢
        constructor <;> linarith
      have hxⱼ_in : xⱼ ∈ Icc ((2 * (j.1 : ℝ)) * δ) ((2 * (j.1 : ℝ) + 1) * δ) := by
        dsimp [xⱼ]
        constructor <;> linarith
      have hgap_ge : C * r ^ α ≤ |f xⱼ - f yⱼ| := hyⱼ_spec.2.2
      let lo := min (f xⱼ) (f yⱼ)
      let hi := max (f xⱼ) (f yⱼ)
      have hhi_lo : hi - lo = |f xⱼ - f yⱼ| := by
        rcases le_total (f xⱼ) (f yⱼ) with h | h
        · simp [lo, hi, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        · simp [lo, hi, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      have hval_mem : lo + (l.1 : ℝ) * (2 * r) ∈ Icc lo hi := by
        refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg l.1) (by positivity : 0 ≤ 2 * r)], ?_⟩
        have hl_le : (l.1 : ℝ) ≤ C * r ^ α / (2 * r) :=
          (Nat.cast_le.mpr (Nat.le_of_lt_succ l.2)).trans (Nat.floor_le (by positivity))
        have hl_mul : (l.1 : ℝ) * (2 * r) ≤ C * r ^ α := (le_div_iff₀ (by positivity)).mp hl_le
        linarith
      have hsub_Icc : Icc ((2 * (j.1 : ℝ)) * δ) ((2 * (j.1 : ℝ) + 1) * δ) ⊆ Icc (0 : ℝ) 1 := by
        refine Icc_subset_Icc (by positivity) ?_
        have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
        have hm_le : (m : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
        have hprod : (m : ℝ) * (2 * δ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_le
        nlinarith
      have hf_seg : ContinuousOn f (Icc ((2 * (j.1 : ℝ)) * δ) ((2 * (j.1 : ℝ) + 1) * δ)) :=
        hf_cont.mono hsub_Icc
      rcases le_total (f xⱼ) (f yⱼ) with hxy_val | hyx_val
      · have hval' : f xⱼ + (l.1 : ℝ) * (2 * r) ∈ Icc (f xⱼ) (f yⱼ) := by
          simpa [lo, hi, min_eq_left hxy_val, max_eq_right hxy_val] using hval_mem
        rcases le_total xⱼ yⱼ with hxy | hyx
        · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hxy
            (hf_seg.mono (Icc_subset_Icc hxⱼ_in.1 hyⱼ_in.2)) hval'
          exact ⟨t, ⟨hxⱼ_in.1.trans ht.1, ht.2.trans hyⱼ_in.2⟩,
            hft.trans (by rw [min_eq_left hxy_val])⟩
        · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hyx
            (hf_seg.mono (Icc_subset_Icc hyⱼ_in.1 hxⱼ_in.2)) hval'
          exact ⟨t, ⟨hyⱼ_in.1.trans ht.1, ht.2.trans hxⱼ_in.2⟩,
            hft.trans (by rw [min_eq_left hxy_val])⟩
      · have hval' : f yⱼ + (l.1 : ℝ) * (2 * r) ∈ Icc (f yⱼ) (f xⱼ) := by
          simpa [lo, hi, min_eq_right hyx_val, max_eq_left hyx_val] using hval_mem
        rcases le_total yⱼ xⱼ with hyx | hxy
        · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hyx
            (hf_seg.mono (Icc_subset_Icc hyⱼ_in.1 hxⱼ_in.2)) hval'
          exact ⟨t, ⟨hyⱼ_in.1.trans ht.1, ht.2.trans hxⱼ_in.2⟩,
            hft.trans (by rw [min_eq_right hyx_val])⟩
        · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hxy
            (hf_seg.mono (Icc_subset_Icc hxⱼ_in.1 hyⱼ_in.2)) hval'
          exact ⟨t, ⟨hxⱼ_in.1.trans ht.1, ht.2.trans hyⱼ_in.2⟩,
            hft.trans (by rw [min_eq_right hyx_val])⟩
    choose t_pt ht_mem hft_eq using hex_pts
    let φ : Fin m × Fin (L + 1) → ℝ × ℝ := fun ⟨j, l⟩ ↦ (t_pt j l, f (t_pt j l))
    have hφ_sep : ∀ p q : Fin m × Fin (L + 1), p ≠ q → r < dist (φ p) (φ q) := by
      rintro ⟨j₁, l₁⟩ ⟨j₂, l₂⟩ hne
      by_cases hj : j₁ = j₂
      · subst hj
        have hl_ne : l₁.1 ≠ l₂.1 := fun h ↦ hne (Prod.ext rfl (Fin.ext h))
        refine lt_max_of_lt_right ?_
        dsimp [φ]
        rw [Real.dist_eq]
        have hdiff_eq : f (t_pt j₁ l₁) - f (t_pt j₁ l₂) =
            ((l₁.1 : ℝ) - (l₂.1 : ℝ)) * (2 * r) := by
          rw [hft_eq j₁ l₁, hft_eq j₁ l₂]
          ring
        have hsub : |(l₁.1 : ℝ) - (l₂.1 : ℝ)| * (2 * r) ≤
            |f (t_pt j₁ l₁) - f (t_pt j₁ l₂)| := by
          rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        have hge1 : (1 : ℝ) ≤ |(l₁.1 : ℝ) - (l₂.1 : ℝ)| := by
          have : (1 : ℤ) ≤ |(l₁.1 : ℤ) - (l₂.1 : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hl_ne))
          exact_mod_cast this
        nlinarith
      · refine lt_max_of_lt_left ?_
        rw [Real.dist_eq]
        have hj_ne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hj
        rcases lt_or_gt_of_ne hj_ne with h12 | h21
        · have hle : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h12
          have h1 := (ht_mem j₁ l₁).2
          have h2 := (ht_mem j₂ l₂).1
          rw [abs_of_nonpos (by nlinarith), neg_sub]
          dsimp [δ] at h1 h2 ⊢
          nlinarith
        · have hle : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h21
          have h1 := (ht_mem j₂ l₂).2
          have h2 := (ht_mem j₁ l₁).1
          rw [abs_of_nonneg (by nlinarith)]
          dsimp [δ] at h1 h2 ⊢
          nlinarith
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      by_contra hne
      have := hφ_sep p q hne
      rw [hpq, dist_self] at this
      linarith
    let A : Finset (ℝ × ℝ) := Finset.univ.image φ
    have hAS : (A : Set (ℝ × ℝ)) ⊆ intervalGraph f := by
      dsimp [A]
      rw [Finset.coe_image, Finset.coe_univ, image_univ]
      rintro _ ⟨⟨j, l⟩, rfl⟩
      refine ⟨⟨le_trans (by positivity) (ht_mem j l).1, ?_⟩, rfl⟩
      have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
      have hm_le : (m : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
      have hprod : (m : ℝ) * (2 * δ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_le
      nlinarith [(ht_mem j l).2]
    have hAsep : IsStrictSeparated r (A : Set (ℝ × ℝ)) := by
      dsimp [A]
      rw [Finset.coe_image, Finset.coe_univ, image_univ]
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
      exact hφ_sep p q (fun h ↦ hne (congrArg φ h))
    have hcard_le : A.card ≤ separatedCardNumber r (intervalGraph f) :=
      le_csSup (bddAbove_separatedCard htb hr0) ⟨A, hAS, hAsep, rfl⟩
    have hcard_eq : A.card = m * (L + 1) := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hL1_ge : C * r ^ α / (2 * r) ≤ ((L + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    calc c₀ * r ^ (-(2 - α))
        = (1 / (4 * (2 * r))) * (C * r ^ α / (2 * r)) := by
            have hrpow : r ^ (-(2 - α)) = r ^ α * r ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hr0]; congr 1; ring
            rw [hrpow, Real.rpow_neg hr0.le, Real.rpow_two]
            dsimp [c₀]
            field_simp [hr0.ne']
            ring
      _ ≤ (m : ℝ) * ((L + 1 : ℕ) : ℝ) :=
          mul_le_mul hm_real hL1_ge (by positivity) (Nat.cast_nonneg m)
      _ = (A.card : ℝ) := by exact_mod_cast hcard_eq.symm
      _ ≤ (separatedCardNumber r (intervalGraph f) : ℝ) := Nat.cast_le.mpr hcard_le
  · push Not at hα1
    have hfst_img : Prod.fst '' intervalGraph f = Icc (0 : ℝ) 1 := by
      ext t
      refine ⟨?_, fun ht ↦ ⟨(t, f t), mem_intervalGraph.mpr ⟨ht, rfl⟩, rfl⟩⟩
      rintro ⟨⟨x, _⟩, hx, rfl⟩; exact (mem_intervalGraph.mp hx).1
    have hfst_lip : LipschitzOnWith 1 Prod.fst (intervalGraph f) := fun p _ q _ ↦ by
      rw [ENNReal.coe_one, one_mul]; exact le_max_left (edist p.1 q.1) (edist p.2 q.2)
    have hIcc_le : Metric.lowerBoxDim (Icc (0 : ℝ) 1) ≤ Metric.lowerBoxDim (intervalGraph f) := by
      rw [Metric.lowerBoxDim_def]
      refine le_iInf₂ fun s ⟨C, hC⟩ ↦ Metric.lowerBoxDim_le_of_hasLowerBoxScaling
        (C := C) (s := s) ⟨isBounded_Icc 0 1, fun δ hδ0 ↦ ?_⟩
      obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 hδ0
      refine ⟨ε, hε0, hεδ, ?_⟩
      have hcov_img : Metric.coveringNumber ε (Icc (0 : ℝ) 1) ≤
          Metric.coveringNumber ε (intervalGraph f) := by
        rw [← hfst_img]
        simpa using Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε) hfst_lip
      exact (ENat.toENNReal_mono hcov_img).trans hcov
    calc ENNReal.ofReal (2 - α)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 := ENNReal.ofReal_one
      _ = Metric.lowerBoxDim (Icc (0 : ℝ) 1) := Metric.lowerBoxDim_Icc_zero_one.symm
      _ ≤ Metric.lowerBoxDim (intervalGraph f) := hIcc_le

end Papers.arxiv_2401_08479
