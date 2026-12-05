module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, "One-to-one
   correspondences between discrete multivariate stationary, self-similar and stationary
   increment fields", arXiv:2401.09909 (v1), https://arxiv.org/abs/2401.09909v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09909.Basic

/-!
# Multidimensional Rectangular and Unit-Cube Increments

This module formalizes rectangular increments $\Delta_{s,t} X$, unit-cube increments
$\Delta_t X$, hyperrectangle-to-cube increment decompositions, coordinate-swap sign rules,
the alternating binomial sum identity, and the equivalence of unit-cube and rectangular
stationary increments on $\mathbb{Z}^N$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_09909.rectIncrement`, `Papers.arxiv_2401_09909.unitCubeIncrement`:
  rectangular and unit-cube increments $\Delta_{s,t} X$ and $\Delta_t X$.
* `Papers.arxiv_2401_09909.alternating_sum_choose_eq_zero`,
  `Papers.arxiv_2401_09909.sum_alternating_hypercube_of_fixed`:
  alternating binomial sum identity and constrained hypercube alternating sums.
* `Papers.arxiv_2401_09909.sum_Icc_unitCubeIncrement_eq_rectIncrement`:
  decomposition of $\Delta_{s,t} Z$ into $\sum_{j \in [s + \mathbf{1}, t]} \Delta_j Z$ for
  $s \le t$.
* `Papers.arxiv_2401_09909.HasStationaryIncrements`,
  `Papers.arxiv_2401_09909.hasStationaryIncrements_iff_rectIncrements`:
  strict stationarity of unit-cube increments and equivalence with translation invariance of
  all finite-dimensional distributions of rectangular increments.

## Source correspondence

* Subsection 2.2 (`\label{sec:results}`, lines 214–269): `rectIncrement`, `unitCubeIncrement`,
  Remark
  `\label{rem:properties}`, Lemma `\label{lemma:incrementsum}` (proof in lines 498–525),
  `HasStationaryIncrements`, and the rectangular-increment
  equivalence remark (lines 252–269).
* Section 3 (`\label{sec:proofs}`, lines 490–496): Lemma `\label{binomial}`
  (`alternating_sum_choose_eq_zero`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology

namespace Papers.arxiv_2401_09909

/-- Rectangular increment $\Delta_{s,t} X = \sum_{i \in \{0,1\}^N} (-1)^{\sum_l i_l} X_{t - i(t-s)}$
of an $E$-valued field $X$ over the hyperrectangle $[s, t]$ in $\mathbb{Z}^N$. -/
def rectIncrement {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (s t : Fin N → ℤ) (ω : Ω) : E :=
  ∑ i : Fin N → Fin 2,
    (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ) * (t l - s l)) ω

/-- Unit-cube increment $\Delta_t X = \sum_{i \in \{0,1\}^N} (-1)^{\sum_l i_l} X_{t - i}$ of an
$E$-valued field $X$ at $t \in \mathbb{Z}^N$. -/
def unitCubeIncrement {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) : E :=
  ∑ i : Fin N → Fin 2,
    (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ)) ω

theorem rectIncrement_def {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (s t : Fin N → ℤ) (ω : Ω) :
    rectIncrement X s t ω =
      ∑ i : Fin N → Fin 2,
        (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) •
          X (fun l ↦ t l - (i l : ℤ) * (t l - s l)) ω := by rfl

theorem unitCubeIncrement_def {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement X t ω =
      ∑ i : Fin N → Fin 2,
        (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ)) ω := by rfl

theorem unitCubeIncrement_eq_rectIncrement {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) :
    unitCubeIncrement X t = rectIncrement X (t - 1) t := by
  funext ω; simp [unitCubeIncrement, rectIncrement]

theorem unitCubeIncrement_apply_eq_rectIncrement {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement X t ω = rectIncrement X (t - 1) t ω :=
  congrFun (unitCubeIncrement_eq_rectIncrement X t) ω

@[simp]
theorem rectIncrement_zero {N : ℕ} {Ω E : Type*} [AddCommGroup E] (s t : Fin N → ℤ) (ω : Ω) :
    rectIncrement (0 : (Fin N → ℤ) → Ω → E) s t ω = 0 := by simp [rectIncrement]

@[simp]
theorem unitCubeIncrement_zero {N : ℕ} {Ω E : Type*} [AddCommGroup E] (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (0 : (Fin N → ℤ) → Ω → E) t ω = 0 := by simp [unitCubeIncrement]

theorem rectIncrement_add {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X Y : (Fin N → ℤ) → Ω → E) (s t : Fin N → ℤ) (ω : Ω) :
    rectIncrement (X + Y) s t ω = rectIncrement X s t ω + rectIncrement Y s t ω := by
  simp [rectIncrement, smul_add, Finset.sum_add_distrib]

theorem rectIncrement_neg {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (s t : Fin N → ℤ) (ω : Ω) :
    rectIncrement (-X) s t ω = -rectIncrement X s t ω := by
  simp [rectIncrement, smul_neg, Finset.sum_neg_distrib]

theorem rectIncrement_sub {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X Y : (Fin N → ℤ) → Ω → E) (s t : Fin N → ℤ) (ω : Ω) :
    rectIncrement (X - Y) s t ω = rectIncrement X s t ω - rectIncrement Y s t ω := by
  rw [sub_eq_add_neg, rectIncrement_add, rectIncrement_neg, sub_eq_add_neg]

theorem unitCubeIncrement_add {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X Y : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (X + Y) t ω = unitCubeIncrement X t ω + unitCubeIncrement Y t ω := by
  simp [unitCubeIncrement, smul_add, Finset.sum_add_distrib]

theorem unitCubeIncrement_neg {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (-X) t ω = -unitCubeIncrement X t ω := by
  simp [unitCubeIncrement, smul_neg, Finset.sum_neg_distrib]

theorem unitCubeIncrement_sub {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X Y : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (X - Y) t ω = unitCubeIncrement X t ω - unitCubeIncrement Y t ω := by
  rw [sub_eq_add_neg, unitCubeIncrement_add, unitCubeIncrement_neg, sub_eq_add_neg]

theorem map_rectIncrement {N : ℕ} {Ω E F M : Type*} [AddCommGroup E] [AddCommGroup F]
    [FunLike M E F] [AddMonoidHomClass M E F] (L : M)
    (X : (Fin N → ℤ) → Ω → E) (s t : Fin N → ℤ) (ω : Ω) :
    L (rectIncrement X s t ω) = rectIncrement (fun u ω' ↦ L (X u ω')) s t ω := by
  simp [rectIncrement, map_sum, map_zsmul]

theorem map_unitCubeIncrement {N : ℕ} {Ω E F M : Type*} [AddCommGroup E] [AddCommGroup F]
    [FunLike M E F] [AddMonoidHomClass M E F] (L : M)
    (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    L (unitCubeIncrement X t ω) = unitCubeIncrement (fun u ω' ↦ L (X u ω')) t ω := by
  simp [unitCubeIncrement, map_sum, map_zsmul]

theorem toEuclideanLin_rectIncrement {N m n : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin n) ℝ) (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (s t : Fin N → ℤ) (ω : Ω) :
    A.toEuclideanLin (rectIncrement X s t ω) =
      rectIncrement (fun u ω' ↦ A.toEuclideanLin (X u ω')) s t ω :=
  map_rectIncrement A.toEuclideanLin X s t ω

theorem toEuclideanLin_unitCubeIncrement {N m n : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin n) ℝ) (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) :
    A.toEuclideanLin (unitCubeIncrement X t ω) =
      unitCubeIncrement (fun u ω' ↦ A.toEuclideanLin (X u ω')) t ω :=
  map_unitCubeIncrement A.toEuclideanLin X t ω

theorem rectIncrement_translate {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (h s t : Fin N → ℤ) :
    rectIncrement (fun u ω ↦ X (u + h) ω) s t = rectIncrement X (s + h) (t + h) := by
  funext ω
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : (fun l ↦ t l - (i l : ℤ) * (t l - s l)) + h =
      fun l ↦ (t + h) l - (i l : ℤ) * ((t + h) l - (s + h) l) := by
    funext l; simp only [Pi.add_apply]; ring
  change ((-1 : ℤ) ^ ∑ l, (i l : ℕ)) • X ((fun l ↦ t l - (i l : ℤ) * (t l - s l)) + h) ω = _
  rw [harg]

theorem unitCubeIncrement_translate {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (h t : Fin N → ℤ) :
    unitCubeIncrement (fun u ω ↦ X (u + h) ω) t = unitCubeIncrement X (t + h) := by
  funext ω
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : (fun l ↦ t l - (i l : ℤ)) + h = fun l ↦ (t + h) l - (i l : ℤ) := by
    funext l; simp only [Pi.add_apply]; ring
  change ((-1 : ℤ) ^ ∑ l, (i l : ℕ)) • X ((fun l ↦ t l - (i l : ℤ)) + h) ω = _
  rw [harg]

theorem AEMeasurable.rectIncrement {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {X : (Fin N → ℤ) → Ω → E} (hX : ∀ u, AEMeasurable (X u) P)
    (s t : Fin N → ℤ) : AEMeasurable (Papers.arxiv_2401_09909.rectIncrement X s t) P := by
  have hsum : AEMeasurable (∑ i : Fin N → Fin 2, fun ω ↦
      ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ) * (t l - s l)) ω) P :=
    Finset.aemeasurable_sum Finset.univ fun i _ ↦
      (continuous_zsmul ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ))).measurable.comp_aemeasurable (hX _)
  have heq : (∑ i : Fin N → Fin 2, fun ω ↦
      ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ) * (t l - s l)) ω) =
      Papers.arxiv_2401_09909.rectIncrement X s t := by
    funext ω; rw [Finset.sum_apply, rectIncrement_def]
  rwa [heq] at hsum

theorem AEMeasurable.unitCubeIncrement {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {X : (Fin N → ℤ) → Ω → E} (hX : ∀ u, AEMeasurable (X u) P)
    (t : Fin N → ℤ) : AEMeasurable (Papers.arxiv_2401_09909.unitCubeIncrement X t) P := by
  have hsum : AEMeasurable (∑ i : Fin N → Fin 2, fun ω ↦
      ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ)) ω) P :=
    Finset.aemeasurable_sum Finset.univ fun i _ ↦
      (continuous_zsmul ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ))).measurable.comp_aemeasurable (hX _)
  have heq : (∑ i : Fin N → Fin 2, fun ω ↦
      ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ)) ω) =
      Papers.arxiv_2401_09909.unitCubeIncrement X t := by
    funext ω; rw [Finset.sum_apply, unitCubeIncrement_def]
  rwa [heq] at hsum

theorem AEStronglyMeasurable.rectIncrement {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X : (Fin N → ℤ) → Ω → E}
    (hX : ∀ u, AEStronglyMeasurable (X u) P) (s t : Fin N → ℤ) :
    AEStronglyMeasurable (Papers.arxiv_2401_09909.rectIncrement X s t) P := by
  let g : (Fin N → Fin 2) → Ω → E := fun i ω ↦
    ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ) * (t l - s l)) ω
  change AEStronglyMeasurable (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin N → Fin 2)), g i ω) P
  simpa only [← Finset.sum_apply] using
    Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin N → Fin 2)) fun i _ ↦
      (continuous_zsmul ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ))).comp_aestronglyMeasurable (hX _)

theorem AEStronglyMeasurable.unitCubeIncrement {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X : (Fin N → ℤ) → Ω → E}
    (hX : ∀ u, AEStronglyMeasurable (X u) P) (t : Fin N → ℤ) :
    AEStronglyMeasurable (Papers.arxiv_2401_09909.unitCubeIncrement X t) P := by
  let g : (Fin N → Fin 2) → Ω → E := fun i ω ↦
    ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ)) ω
  change AEStronglyMeasurable (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin N → Fin 2)), g i ω) P
  simpa only [← Finset.sum_apply] using
    Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin N → Fin 2)) fun i _ ↦
      (continuous_zsmul ((-1 : ℤ) ^ ∑ l : Fin N, (i l : ℕ))).comp_aestronglyMeasurable (hX _)

theorem Integrable.rectIncrement {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X : (Fin N → ℤ) → Ω → E}
    (hX : ∀ u, Integrable (X u) P) (s t : Fin N → ℤ) :
    Integrable (Papers.arxiv_2401_09909.rectIncrement X s t) P := by
  refine integrable_finsetSum (Finset.univ : Finset (Fin N → Fin 2)) fun i _ ↦ ?_
  rcases neg_one_pow_eq_or ℤ (∑ l : Fin N, (i l : ℕ)) with hpos | hneg
  · simpa [hpos] using hX (fun l ↦ t l - (i l : ℤ) * (t l - s l))
  · simpa [hneg] using (hX (fun l ↦ t l - (i l : ℤ) * (t l - s l))).neg

theorem Integrable.unitCubeIncrement {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X : (Fin N → ℤ) → Ω → E}
    (hX : ∀ u, Integrable (X u) P) (t : Fin N → ℤ) :
    Integrable (Papers.arxiv_2401_09909.unitCubeIncrement X t) P := by
  refine integrable_finsetSum (Finset.univ : Finset (Fin N → Fin 2)) fun i _ ↦ ?_
  rcases neg_one_pow_eq_or ℤ (∑ l : Fin N, (i l : ℕ)) with hpos | hneg
  · simpa [hpos] using hX (fun l ↦ t l - (i l : ℤ))
  · simpa [hneg] using (hX (fun l ↦ t l - (i l : ℤ))).neg

theorem rectIncrement_ae_eq {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]
    {P : Measure Ω} {X X' : (Fin N → ℤ) → Ω → E} (h : ∀ u, X u =ᵐ[P] X' u)
    (s t : Fin N → ℤ) : rectIncrement X s t =ᵐ[P] rectIncrement X' s t := by
  filter_upwards [ae_all_iff.mpr fun i : Fin N → Fin 2 ↦
    h (fun l ↦ t l - (i l : ℤ) * (t l - s l))] with ω hω
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]

theorem unitCubeIncrement_ae_eq {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]
    {P : Measure Ω} {X X' : (Fin N → ℤ) → Ω → E} (h : ∀ u, X u =ᵐ[P] X' u)
    (t : Fin N → ℤ) : unitCubeIncrement X t =ᵐ[P] unitCubeIncrement X' t := by
  rw [unitCubeIncrement_eq_rectIncrement, unitCubeIncrement_eq_rectIncrement]
  exact rectIncrement_ae_eq h (t - 1) t

/-- If a field $X$ vanishes at $\omega$ whenever at least one coordinate is $0$, then
$\Delta_{\mathbf{1}} X(\omega) = X_{\mathbf{1}}(\omega)$. -/
theorem unitCubeIncrement_one_of_coord_zero {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    {X : (Fin N → ℤ) → Ω → E} {ω : Ω} (h0 : ∀ u, (∃ l, u l = 0) → X u ω = 0) :
    unitCubeIncrement X 1 ω = X 1 ω := by
  classical
  rw [unitCubeIncrement, Fintype.sum_eq_single (0 : Fin N → Fin 2)]
  · have harg : (fun l : Fin N ↦ (1 : Fin N → ℤ) l - ((0 : Fin N → Fin 2) l : ℤ)) = 1 := by
      funext l; simp
    rw [harg]; simp
  · intro i hi
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hi
    have hi1 : ((i l : ℕ) : ℤ) = 1 := by
      have hlt := (i l).isLt
      have hne : (i l : ℕ) ≠ 0 := fun h ↦ hl (Fin.ext h)
      omega
    have hzero : X (fun k ↦ (1 : Fin N → ℤ) k - (i k : ℤ)) ω = 0 :=
      h0 _ ⟨l, by simp [hi1]⟩
    rw [hzero, smul_zero]

/-- If a field $X$ vanishes at $\omega$ whenever at least one coordinate is $0$, then
$\Delta_{\mathbf{0}, t} X(\omega) = X_t(\omega)$ for all $t \in \mathbb{Z}^N$. -/
theorem rectIncrement_zero_left_of_coord_zero {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    {X : (Fin N → ℤ) → Ω → E} {ω : Ω} (h0 : ∀ u, (∃ l, u l = 0) → X u ω = 0)
    (t : Fin N → ℤ) : rectIncrement X 0 t ω = X t ω := by
  classical
  rw [rectIncrement, Fintype.sum_eq_single (0 : Fin N → Fin 2)]
  · have harg : (fun l : Fin N ↦ t l - ((0 : Fin N → Fin 2) l : ℤ) * (t l - (0 : Fin N → ℤ) l)) =
        t := by funext l; simp
    rw [harg]; simp
  · intro i hi
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hi
    have hi1 : ((i l : ℕ) : ℤ) = 1 := by
      have hlt := (i l).isLt
      have hne : (i l : ℕ) ≠ 0 := fun h ↦ hl (Fin.ext h)
      omega
    have hzero : X (fun k ↦ t k - (i k : ℤ) * (t k - (0 : Fin N → ℤ) k)) ω = 0 :=
      h0 _ ⟨l, by simp [hi1]⟩
    rw [hzero, smul_zero]

/-- In dimension $N = 1$, the rectangular increment reduces to the usual difference
$X_t - X_s$. -/
theorem rectIncrement_fin_one {Ω E : Type*} [AddCommGroup E]
    (X : (Fin 1 → ℤ) → Ω → E) (s t : Fin 1 → ℤ) (ω : Ω) :
    rectIncrement X s t ω = X t ω - X s ω := by
  let e := (Equiv.funUnique (Fin 1) (Fin 2)).symm
  rw [rectIncrement, ← Equiv.sum_comp e, Fin.sum_univ_two]
  have ht : (fun l : Fin 1 ↦ t l - (e 0 l : ℤ) * (t l - s l)) = t := by
    funext l; fin_cases l; simp [e]
  have hs : (fun l : Fin 1 ↦ t l - (e 1 l : ℤ) * (t l - s l)) = s := by
    funext l; fin_cases l; simp [e]
  have hs0 : (∑ l : Fin 1, (e 0 l : ℕ)) = 0 := by decide
  have hs1 : (∑ l : Fin 1, (e 1 l : ℕ)) = 1 := by decide
  rw [ht, hs, hs0, hs1]
  simp [sub_eq_add_neg]

/-- In dimension $N = 1$, the unit-cube increment reduces to $X_t - X_{t-1}$. -/
theorem unitCubeIncrement_fin_one {Ω E : Type*} [AddCommGroup E]
    (X : (Fin 1 → ℤ) → Ω → E) (t : Fin 1 → ℤ) (ω : Ω) :
    unitCubeIncrement X t ω = X t ω - X (t - 1) ω := by
  rw [unitCubeIncrement_apply_eq_rectIncrement, rectIncrement_fin_one]

/-- Degenerate rectangular increments vanish: if $t_l = s_l$ for some coordinate $l$, then
$\Delta_{s,t} X = 0$. -/
theorem rectIncrement_eq_zero_of_eq {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) {s t : Fin N → ℤ} (h : ∃ l, t l = s l) (ω : Ω) :
    rectIncrement X s t ω = 0 := by
  classical
  obtain ⟨l₀, hl₀⟩ := h
  rw [rectIncrement, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N → Fin 2 ↦
    i l₀ = 0)]
  have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦ ¬i l₀ = 0),
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ) * (t l - s l)) ω) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N → Fin 2 ↦ j l₀ = 0),
        -((-1 : ℤ) ^ (∑ l : Fin N, (j l : ℕ)) •
          X (fun l ↦ t l - (j l : ℤ) * (t l - s l)) ω) := by
    refine Finset.sum_bij (fun i _ ↦ Function.update i l₀ 0) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      funext l
      by_cases hll : l = l₀
      · subst hll
        have h1 : (i₁ l : ℕ) = 1 := by
          have := (i₁ l).isLt; have hne : (i₁ l : ℕ) ≠ 0 := fun h ↦ hi₁ (Fin.ext h); omega
        have h2 : (i₂ l : ℕ) = 1 := by
          have := (i₂ l).isLt; have hne : (i₂ l : ℕ) ≠ 0 := fun h ↦ hi₂ (Fin.ext h); omega
        exact Fin.ext (h1.trans h2.symm)
      · have hval := congrFun heq l
        simpa [Function.update_of_ne hll] using hval
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨Function.update j l₀ 1, by simp, ?_⟩
      funext l
      by_cases hll : l = l₀
      · subst hll; simp [hj]
      · simp [Function.update_of_ne hll]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi1 : i l₀ = 1 := Fin.ext <| by
        have := (i l₀).isLt; have hne : (i l₀ : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); omega
      have harg : (fun l ↦ t l - (Function.update i l₀ 0 l : ℤ) * (t l - s l)) =
          fun l ↦ t l - (i l : ℤ) * (t l - s l) := by
        funext l
        by_cases hll : l = l₀
        · subst hll; simp [hl₀]
        · simp [Function.update_of_ne hll]
      have hsum : (∑ l : Fin N, (i l : ℕ)) =
          (∑ l : Fin N, (Function.update i l₀ 0 l : ℕ)) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
          ← Finset.add_sum_erase _ (fun l ↦ (Function.update i l₀ 0 l : ℕ)) (Finset.mem_univ l₀)]
        have herase : (∑ x ∈ Finset.univ.erase l₀, (Function.update i l₀ 0 x : ℕ)) =
            ∑ x ∈ Finset.univ.erase l₀, (i x : ℕ) :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [herase, Function.update_self, hi1]
        simp [add_comm]
      rw [harg, hsum, pow_add, pow_one, mul_neg, mul_one, neg_smul]
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Swapping inverted coordinates $t_l < s_l$ replaces $s, t$ by the ordered endpoints
$\tilde{s}_l = \min(s_l, t_l) \le \tilde{t}_l = \max(s_l, t_l)$ with sign $(-1)^m$, where $m$ is
the number of coordinates with $t_l < s_l$. -/
theorem rectIncrement_swap_le {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (s t : Fin N → ℤ) (ω : Ω) :
    rectIncrement X s t ω =
      (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < s l).card •
        rectIncrement X (fun l ↦ min (s l) (t l)) (fun l ↦ max (s l) (t l)) ω := by
  let σf (i : Fin N → Fin 2) (l : Fin N) : Fin 2 := if t l < s l then 1 - i l else i l
  have hσf (i : Fin N → Fin 2) : σf (σf i) = i := by
    funext l
    dsimp only [σf]
    split_ifs
    · rcases fin_two_cases (i l) with h0 | h1
      · simp [h0]
      · simp [h1]
    · rfl
  let σ : (Fin N → Fin 2) ≃ (Fin N → Fin 2) := ⟨σf, σf, hσf, hσf⟩
  rw [rectIncrement, rectIncrement, Finset.smul_sum, ← Equiv.sum_comp σ]
  symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun l ↦ max (s l) (t l) - (i l : ℤ) * (max (s l) (t l) - min (s l) (t l))) =
      fun l ↦ t l - (σ i l : ℤ) * (t l - s l) := by
    funext l
    change max (s l) (t l) - (i l : ℤ) * (max (s l) (t l) - min (s l) (t l)) =
      t l - ((if t l < s l then 1 - i l else i l : Fin 2) : ℤ) * (t l - s l)
    split_ifs with hlt
    · have hmin : min (s l) (t l) = t l := min_eq_right hlt.le
      have hmax : max (s l) (t l) = s l := max_eq_left hlt.le
      have hfin : (((1 - i l : Fin 2) : ℕ) : ℤ) = 1 - ((i l : ℕ) : ℤ) := by
        rcases fin_two_cases (i l) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hmin, hmax, hfin]; ring
    · have hle : s l ≤ t l := not_lt.mp hlt
      rw [min_eq_left hle, max_eq_right hle]
  have hsign : (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < s l).card *
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) = (-1 : ℤ) ^ (∑ l : Fin N, (σ i l : ℕ)) := by
    have hprod_sigma : (-1 : ℤ) ^ (∑ l : Fin N, (σ i l : ℕ)) =
        (∏ l : Fin N, if t l < s l then (-1 : ℤ) else 1) *
          ∏ l : Fin N, (-1 : ℤ) ^ (i l : ℕ) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      change (-1 : ℤ) ^ ((if t l < s l then 1 - i l else i l : Fin 2) : ℕ) = _
      split_ifs with hlt
      · rcases fin_two_cases (i l) with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp
    have hcard : (∏ l : Fin N, if t l < s l then (-1 : ℤ) else 1) =
        (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < s l).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hprod_sigma, hcard, ← Finset.prod_pow_eq_pow_sum]
  rw [hcoord, smul_smul, hsign]

/-- Two-parameter rectangular increment formula:
$\Delta_{s,t} X = X_{t_1,t_2} - X_{s_1,t_2} - X_{t_1,s_2} + X_{s_1,s_2}$. -/
theorem rectIncrement_fin_two {Ω E : Type*} [AddCommGroup E]
    (X : (Fin 2 → ℤ) → Ω → E) (s t : Fin 2 → ℤ) (ω : Ω) :
    rectIncrement X s t ω =
      X ![t 0, t 1] ω - X ![s 0, t 1] ω - X ![t 0, s 1] ω + X ![s 0, s 1] ω := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun i ↦ (i 0, i 1)
      left_inv := fun p ↦ by simp
      right_inv := fun i ↦ by funext k; fin_cases k <;> rfl }
  rw [rectIncrement, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have h00 : (fun l : Fin 2 ↦ t l - (e (0, 0) l : ℤ) * (t l - s l)) = ![t 0, t 1] := by
    funext l; fin_cases l <;> simp [e]
  have h01 : (fun l : Fin 2 ↦ t l - (e (0, 1) l : ℤ) * (t l - s l)) = ![t 0, s 1] := by
    funext l; fin_cases l <;> simp [e]
  have h10 : (fun l : Fin 2 ↦ t l - (e (1, 0) l : ℤ) * (t l - s l)) = ![s 0, t 1] := by
    funext l; fin_cases l <;> simp [e]
  have h11 : (fun l : Fin 2 ↦ t l - (e (1, 1) l : ℤ) * (t l - s l)) = ![s 0, s 1] := by
    funext l; fin_cases l <;> simp [e]
  have hs00 : (e (0, 0) 0 : ℕ) + (e (0, 0) 1 : ℕ) = 0 := by decide
  have hs01 : (e (0, 1) 0 : ℕ) + (e (0, 1) 1 : ℕ) = 1 := by decide
  have hs10 : (e (1, 0) 0 : ℕ) + (e (1, 0) 1 : ℕ) = 1 := by decide
  have hs11 : (e (1, 1) 0 : ℕ) + (e (1, 1) 1 : ℕ) = 2 := by decide
  rw [h00, h01, h10, h11, hs00, hs01, hs10, hs11]
  simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_smul]
  abel

/-- Two-parameter unit-cube increment formula:
$\Delta_t Y = Y_{t_1,t_2} - Y_{t_1,t_2-1} - Y_{t_1-1,t_2} + Y_{t_1-1,t_2-1}$. -/
theorem unitCubeIncrement_fin_two {Ω E : Type*} [AddCommGroup E]
    (Y : (Fin 2 → ℤ) → Ω → E) (t : Fin 2 → ℤ) (ω : Ω) :
    unitCubeIncrement Y t ω =
      Y ![t 0, t 1] ω - Y ![t 0, t 1 - 1] ω - Y ![t 0 - 1, t 1] ω + Y ![t 0 - 1, t 1 - 1] ω := by
  rw [unitCubeIncrement_apply_eq_rectIncrement, rectIncrement_fin_two]
  simp only [Pi.sub_apply, Pi.one_apply]
  abel

/-- Alternating binomial sum identity: for every positive integer $M \ge 1$,
$\sum_{m=0}^M (-1)^m \binom{M}{m} = 0$. -/
theorem alternating_sum_choose_eq_zero {M : ℕ} (hM : 0 < M) :
    ∑ m ∈ Finset.range (M + 1), (-1 : ℤ) ^ m * (M.choose m : ℤ) = 0 := by
  have h := add_pow (-1 : ℤ) 1 M
  simpa [zero_pow hM.ne'] using h.symm

/-- Reusable alternating hypercube sum over $\{0,1\}^N$ with prescribed coordinate sets fixed to
$0$ and $1$: vanishes whenever at least one coordinate is unconstrained, and equals
$(-1)^{|\mathrm{fixed}_1|}$ when all coordinates are prescribed. -/
theorem sum_alternating_hypercube_of_fixed {N : ℕ}
    (fixed0 fixed1 : Finset (Fin N)) (hdisj : Disjoint fixed0 fixed1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦
        (∀ l ∈ fixed0, i l = 0) ∧ (∀ l ∈ fixed1, i l = 1)),
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) =
    if fixed0 ∪ fixed1 = Finset.univ then (-1 : ℤ) ^ fixed1.card else 0 := by
  classical
  let free : Finset (Fin N) := Finset.univ \ (fixed0 ∪ fixed1)
  have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦
        (∀ l ∈ fixed0, i l = 0) ∧ (∀ l ∈ fixed1, i l = 1)),
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) =
      ∑ A ∈ free.powerset, (-1 : ℤ) ^ (fixed1.card + A.card) := by
    refine Finset.sum_bij (fun i _ ↦ free.filter fun l ↦ i l = 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      funext l
      by_cases hl0 : l ∈ fixed0
      · rw [hi₁.1 l hl0, hi₂.1 l hl0]
      · by_cases hl1 : l ∈ fixed1
        · rw [hi₁.2 l hl1, hi₂.2 l hl1]
        · have hlfree : l ∈ free := by simp [free, hl0, hl1]
          have hmem := Finset.ext_iff.mp heq l
          simp only [Finset.mem_filter, hlfree, true_and] at hmem
          by_cases h1 : i₁ l = 1
          · exact h1.trans (hmem.mp h1).symm
          · have h2 : i₂ l ≠ 1 := fun h2 ↦ h1 (hmem.mpr h2)
            have hx1 : (i₁ l : ℕ) = 0 := by
              have := (i₁ l).isLt; have : (i₁ l : ℕ) ≠ 1 := fun h ↦ h1 (Fin.ext h); omega
            have hx2 : (i₂ l : ℕ) = 0 := by
              have := (i₂ l).isLt; have : (i₂ l : ℕ) ≠ 1 := fun h ↦ h2 (Fin.ext h); omega
            exact Fin.ext (hx1.trans hx2.symm)
    · intro A hA
      have hAsub : A ⊆ free := Finset.mem_powerset.mp hA
      let i : Fin N → Fin 2 := fun l ↦ if l ∈ fixed1 ∪ A then 1 else 0
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun l hl0 ↦ ?_, fun l hl1 ↦ by simp [i, hl1]⟩
        have hnot1 : l ∉ fixed1 := Finset.disjoint_left.mp hdisj hl0
        have hnotA : l ∉ A := fun hmem ↦ by
          have := hAsub hmem; simp [free, hl0] at this
        simp [i, hnot1, hnotA]
      · ext l
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hlfree, hil⟩
          have hnot1 : l ∉ fixed1 := fun hmem ↦ by simp [free, hmem] at hlfree
          have hmem : l ∈ fixed1 ∪ A := by
            by_contra hnot
            have : i l = 0 := ite_eq_right_iff.mpr fun hc ↦ False.elim (hnot hc)
            rw [this] at hil
            exact absurd hil (by decide)
          simpa [hnot1] using hmem
        · intro hlA
          exact ⟨hAsub hlA, by simp [i, hlA]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hones : (Finset.univ.filter fun l : Fin N ↦ i l = 1) =
          fixed1 ∪ (free.filter fun l ↦ i l = 1) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hil
          by_cases hl1 : l ∈ fixed1
          · exact Or.inl hl1
          · refine Or.inr ⟨?_, hil⟩
            have hl0 : l ∉ fixed0 := fun h0 ↦ by
              have := hi.1 l h0; rw [this] at hil; exact absurd hil (by decide)
            simp [free, hl0, hl1]
        · rintro (hl1 | ⟨_, hil⟩)
          · exact hi.2 l hl1
          · exact hil
      have hdisj1 : Disjoint fixed1 (free.filter fun l ↦ i l = 1) :=
        Finset.disjoint_left.mpr fun l hl1 hmem ↦ by simp [free, hl1] at hmem
      have hsum_nat : (∑ l : Fin N, (i l : ℕ)) =
          fixed1.card + (free.filter fun l ↦ i l = 1).card := by
        rw [← Finset.card_union_of_disjoint hdisj1, ← hones, Finset.card_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rcases fin_two_cases (i l) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum_nat]
  rw [hbij]
  have hpow : (∑ A ∈ free.powerset, (-1 : ℤ) ^ (fixed1.card + A.card)) =
      (-1 : ℤ) ^ fixed1.card *
        ∑ m ∈ Finset.range (free.card + 1), (-1 : ℤ) ^ m * (free.card.choose m : ℤ) := by
    rw [Finset.sum_powerset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcard_eq : (∑ A ∈ Finset.powersetCard m free, (-1 : ℤ) ^ (fixed1.card + A.card)) =
        ∑ _A ∈ Finset.powersetCard m free, (-1 : ℤ) ^ (fixed1.card + m) :=
      Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hcard_eq, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, pow_add]
    ring
  rw [hpow]
  split_ifs with huniv
  · have hfree : free = ∅ := by simp [free, huniv]
    simp [hfree]
  · have hne : free.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply huniv
      ext l; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have : l ∈ free := by simp [free, hnot]
      rw [hemp] at this
      exact Finset.notMem_empty l this
    rw [alternating_sum_choose_eq_zero (Finset.card_pos.mpr hne), mul_zero]

/-- Decomposition of a rectangular increment into the sum of unit-cube increments over the discrete
box $(s, t] \cap \mathbb{Z}^N = [s + \mathbf{1}, t]$ whenever $s \le t$ coordinatewise. -/
theorem sum_Icc_unitCubeIncrement_eq_rectIncrement {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (Z : (Fin N → ℤ) → Ω → E) {s t : Fin N → ℤ} (hst : s ≤ t) (ω : Ω) :
    ∑ j ∈ Finset.Icc (s + 1) t, unitCubeIncrement Z j ω = rectIncrement Z s t ω := by
  classical
  by_cases heq : ∃ l, t l = s l
  · obtain ⟨l, hts⟩ := heq
    have hemp : Finset.Icc (s + 1) t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [Finset.mem_Icc] at hj
      have h1 : s l + 1 ≤ j l := hj.1 l
      have h2 : j l ≤ t l := hj.2 l
      omega
    rw [hemp, Finset.sum_empty, rectIncrement_eq_zero_of_eq Z ⟨l, hts⟩ ω]
  · push Not at heq
    simp only [unitCubeIncrement]
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ (Finset.Icc (s + 1) t) ×ˢ (Finset.univ : Finset (Fin N → Fin 2)),
        (fun l ↦ p.1 l - (p.2 l : ℤ)) ∈ Finset.Icc s t := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_Icc] at hp
      rw [Finset.mem_Icc]
      refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
      · have h1 : s l + 1 ≤ p.1 l := hp.1.1 l
        have hi : ((p.2 l : ℕ) : ℤ) ≤ 1 := by have := (p.2 l).isLt; omega
        change s l ≤ p.1 l - ((p.2 l : ℕ) : ℤ); omega
      · have h2 : p.1 l ≤ t l := hp.1.2 l
        have hi : (0 : ℤ) ≤ ((p.2 l : ℕ) : ℤ) := Nat.cast_nonneg _
        change p.1 l - ((p.2 l : ℕ) : ℤ) ≤ t l; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ k ∈ Finset.Icc s t,
        (∑ p ∈ ((Finset.Icc (s + 1) t) ×ˢ (Finset.univ : Finset (Fin N → Fin 2))).filter
          (fun p ↦ (fun l ↦ p.1 l - (p.2 l : ℤ)) = k),
            (-1 : ℤ) ^ (∑ l : Fin N, (p.2 l : ℕ)) • Z (fun l ↦ p.1 l - (p.2 l : ℤ)) ω) =
          (if (Finset.univ.filter fun l ↦ k l = t l) ∪
              (Finset.univ.filter fun l ↦ k l = s l) = Finset.univ then
            (-1 : ℤ) ^ (Finset.univ.filter fun l ↦ k l = s l).card else 0) • Z k ω := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      let fixed0 := Finset.univ.filter fun l : Fin N ↦ k l = t l
      let fixed1 := Finset.univ.filter fun l : Fin N ↦ k l = s l
      have hdisj : Disjoint fixed0 fixed1 :=
        Finset.disjoint_left.mpr fun l hl0 hl1 ↦ by
          simp only [fixed0, fixed1, Finset.mem_filter, Finset.mem_univ, true_and] at hl0 hl1
          exact (heq l) (hl0.symm.trans hl1)
      have hrew : (∑ p ∈ ((Finset.Icc (s + 1) t) ×ˢ (Finset.univ : Finset (Fin N → Fin 2))).filter
          (fun p ↦ (fun l ↦ p.1 l - (p.2 l : ℤ)) = k),
            (-1 : ℤ) ^ (∑ l : Fin N, (p.2 l : ℕ)) • Z (fun l ↦ p.1 l - (p.2 l : ℤ)) ω) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦
              (∀ l ∈ fixed0, i l = 0) ∧ (∀ l ∈ fixed1, i l = 1)),
            (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) • Z k ω := by
        rw [Finset.sum_smul]
        refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
            and_true] at hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fixed0, fixed1]
          refine ⟨fun l hkl ↦ ?_, fun l hkl ↦ ?_⟩
          · have hpj : p.1 l - ((p.2 l : ℕ) : ℤ) = k l := congrFun hp.2 l
            have h2 : p.1 l ≤ t l := hp.1.2 l
            exact Fin.ext (by omega)
          · have hpj : p.1 l - ((p.2 l : ℕ) : ℤ) = k l := congrFun hp.2 l
            have h1 : s l + 1 ≤ p.1 l := hp.1.1 l
            have hlt2 := (p.2 l).isLt
            exact Fin.ext (by omega)
        · intro p₁ hp₁ p₂ hp₂ heq2
          simp only [Finset.mem_filter] at hp₁ hp₂
          ext1
          · funext l
            have h1 : p₁.1 l - ((p₁.2 l : ℕ) : ℤ) = k l := congrFun hp₁.2 l
            have h2 : p₂.1 l - ((p₂.2 l : ℕ) : ℤ) = k l := congrFun hp₂.2 l
            have hi := congrFun heq2 l
            rw [hi] at h1; omega
          · exact heq2
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fixed0, fixed1] at hi
          let j : Fin N → ℤ := fun l ↦ k l + (i l : ℤ)
          refine ⟨(j, i), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
            and_true]
          refine ⟨⟨fun l ↦ ?_, fun l ↦ ?_⟩, funext fun l ↦ by simp [j]⟩
          · change s l + 1 ≤ k l + ((i l : ℕ) : ℤ)
            by_cases hks : k l = s l
            · have hi1 : (i l : ℕ) = 1 := congrArg Fin.val (hi.2 l hks)
              omega
            · have hkgt : s l < k l := lt_of_le_of_ne (hk.1 l) (Ne.symm hks)
              omega
          · change k l + ((i l : ℕ) : ℤ) ≤ t l
            by_cases hkt : k l = t l
            · have hi0 : (i l : ℕ) = 0 := congrArg Fin.val (hi.1 l hkt)
              omega
            · have hklt : k l < t l := lt_of_le_of_ne (hk.2 l) hkt
              have hlt2 := (i l).isLt
              omega
        · intro p hp
          simp only [Finset.mem_filter] at hp
          rw [hp.2]
      rw [hrew, sum_alternating_hypercube_of_fixed fixed0 fixed1 hdisj]
    rw [Finset.sum_congr rfl hfiber, rectIncrement]
    symm
    let vertex (i : Fin N → Fin 2) : Fin N → ℤ := fun l ↦ t l - (i l : ℤ) * (t l - s l)
    have hvertex_mem (i : Fin N → Fin 2) : vertex i ∈ Finset.Icc s t := by
      rw [Finset.mem_Icc]
      refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
      · have hle : s l ≤ t l := hst l
        have hle1 : ((i l : ℕ) : ℤ) ≤ 1 := by have := (i l).isLt; omega
        have hmul : ((i l : ℕ) : ℤ) * (t l - s l) ≤ 1 * (t l - s l) :=
          mul_le_mul_of_nonneg_right hle1 (sub_nonneg.mpr hle)
        dsimp only [vertex]; omega
      · have h0 : 0 ≤ ((i l : ℕ) : ℤ) * (t l - s l) :=
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hst l))
        dsimp only [vertex]; omega
    have hvertex_univ (i : Fin N → Fin 2) :
        (Finset.univ.filter fun l ↦ vertex i l = t l) ∪
          (Finset.univ.filter fun l ↦ vertex i l = s l) = Finset.univ := by
      ext l
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, vertex]
      by_cases h0 : (i l : ℕ) = 0
      · left; simp [h0]
      · have h1 : ((i l : ℕ) : ℤ) = 1 := by have := (i l).isLt; omega
        right; rw [h1]; ring
    have hvertex_card (i : Fin N → Fin 2) :
        (Finset.univ.filter fun l ↦ vertex i l = s l).card = ∑ l : Fin N, (i l : ℕ) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [vertex]
      by_cases h0 : (i l : ℕ) = 0
      · have hts : t l ≠ s l := heq l
        simp [h0, hts]
      · have h1 : (i l : ℕ) = 1 := by have := (i l).isLt; omega
        have heqs : t l - ((i l : ℕ) : ℤ) * (t l - s l) = s l := by rw [h1]; push_cast; ring
        simp [h1]
    refine Finset.sum_bij_ne_zero (fun i _ _ ↦ vertex i) (fun i _ _ ↦ hvertex_mem i) ?_ ?_ ?_
    · intro i₁ _ _ i₂ _ _ heq_k
      funext l
      have hl : t l - ((i₁ l : ℕ) : ℤ) * (t l - s l) =
          t l - ((i₂ l : ℕ) : ℤ) * (t l - s l) := congrFun heq_k l
      have hmul : (((i₁ l : ℕ) : ℤ) - ((i₂ l : ℕ) : ℤ)) * (t l - s l) = 0 := by
        linear_combination -hl
      rcases mul_eq_zero.mp hmul with hdiff | hts
      · exact Fin.ext (by omega)
      · exact absurd (sub_eq_zero.mp hts) (heq l)
    · intro k hk hne
      have huniv : (Finset.univ.filter fun l ↦ k l = t l) ∪
          (Finset.univ.filter fun l ↦ k l = s l) = Finset.univ := by
        by_contra hnot; simp [hnot] at hne
      let i : Fin N → Fin 2 := fun l ↦ if k l = s l then 1 else 0
      have hik : vertex i = k := by
        funext l
        have hmem : l ∈ (Finset.univ.filter fun l ↦ k l = t l) ∪
            (Finset.univ.filter fun l ↦ k l = s l) := by rw [huniv]; exact Finset.mem_univ l
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        dsimp only [vertex, i]
        rcases hmem with hkt | hks
        · have hnot : k l ≠ s l := by rw [hkt]; exact heq l
          rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hnot hc))]
          simp [hkt]
        · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hks))]
          simp [hks]
      refine ⟨i, Finset.mem_univ i, ?_, hik⟩
      intro hzero
      apply hne
      rw [← hik, ite_eq_left_iff.mpr (fun hnot ↦ absurd (hvertex_univ i) hnot), hvertex_card i]
      exact hzero
    · intro i _ _
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (hvertex_univ i) hnot), hvertex_card i]

/-- `EqFiniteDimDist` is preserved under taking unit-cube increments. -/
theorem EqFiniteDimDist.unitCubeIncrement {N n : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    {Y : (Fin N → ℤ) → Ω' → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} {Q : Measure Ω'}
    (h : EqFiniteDimDist X Y P Q) :
    EqFiniteDimDist (Papers.arxiv_2401_09909.unitCubeIncrement X)
      (Papers.arxiv_2401_09909.unitCubeIncrement Y) P Q := by
  refine h.comp_stencil (fun _ ↦ Fin N → Fin 2)
    (fun (t : Fin N → ℤ) (i : Fin N → Fin 2) (l : Fin N) ↦ t l - (i l : ℤ))
    (fun _ z ↦ ∑ i : Fin N → Fin 2, (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • z i) ?_
  intro _
  exact (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).const_smul _).measurable

/-- A discrete $n$-variate field $X = (X_t)_{t \in \mathbb{Z}^N}$ is a stationary increment field
if its unit-cube increment field $(\Delta_t X)_{t \in \mathbb{Z}^N}$ is strictly stationary. -/
def HasStationaryIncrements {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω := by volume_tac) : Prop :=
  IsStationaryField (unitCubeIncrement X) P

theorem hasStationaryIncrements_def {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) :
    HasStationaryIncrements X P = IsStationaryField (unitCubeIncrement X) P := by rfl

@[simp, grind =]
theorem hasStationaryIncrements_iff {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} :
    HasStationaryIncrements X P ↔
      ∀ s : Fin N → ℤ,
        EqFiniteDimDist (fun t ω ↦ unitCubeIncrement X (t + s) ω)
          (unitCubeIncrement X) P P := Iff.rfl

theorem HasStationaryIncrements.isStationaryField {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : HasStationaryIncrements X P) : IsStationaryField (unitCubeIncrement X) P := hX

theorem HasStationaryIncrements.aemeasurable_unitCubeIncrement {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : HasStationaryIncrements X P) (t : Fin N → ℤ) :
    AEMeasurable (unitCubeIncrement X t) P :=
  IsStationaryField.aemeasurable hX t

theorem HasStationaryIncrements.identDistrib_unitCubeIncrement {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : HasStationaryIncrements X P) (t s : Fin N → ℤ) :
    IdentDistrib (unitCubeIncrement X t) (unitCubeIncrement X s) P P :=
  IsStationaryField.identDistrib_eval hX t s

theorem HasStationaryIncrements.congr_unitCubeIncrement {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X X' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (h : ∀ t, unitCubeIncrement X t =ᵐ[P] unitCubeIncrement X' t)
    (hX : HasStationaryIncrements X P) : HasStationaryIncrements X' P :=
  IsStationaryField.congr h hX

theorem HasStationaryIncrements.congr {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X X' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (h : ∀ t, X t =ᵐ[P] X' t) (hX : HasStationaryIncrements X P) :
    HasStationaryIncrements X' P :=
  hX.congr_unitCubeIncrement fun t ↦ unitCubeIncrement_ae_eq h t

theorem IsStationaryField.hasStationaryIncrements {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : IsStationaryField X P) : HasStationaryIncrements X P := by
  intro s
  have h := (hX s).unitCubeIncrement
  have hlhs : unitCubeIncrement (fun u ω' ↦ X (u + s) ω') =
      fun t ω ↦ unitCubeIncrement X (t + s) ω := by
    funext t ω
    exact congrFun (unitCubeIncrement_translate X s t) ω
  rwa [hlhs] at h

/-- Strict stationarity of unit-cube increments is equivalent to translation invariance of all
finite joint distributions of rectangular increments. -/
theorem hasStationaryIncrements_iff_rectIncrements {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω := by volume_tac) :
    HasStationaryIncrements X P ↔
      ∀ (m : ℕ) (h : Fin N → ℤ) (s t : Fin m → Fin N → ℤ),
        IdentDistrib (fun ω (r : Fin m) ↦ rectIncrement X (s r + h) (t r + h) ω)
          (fun ω (r : Fin m) ↦ rectIncrement X (s r) (t r) ω) P P := by
  classical
  constructor
  · intro hX m h s t
    let sMin (p : (Fin N → ℤ) × (Fin N → ℤ)) : Fin N → ℤ := fun l ↦ min (p.1 l) (p.2 l)
    let tMax (p : (Fin N → ℤ) × (Fin N → ℤ)) : Fin N → ℤ := fun l ↦ max (p.1 l) (p.2 l)
    let boxFinset (p : (Fin N → ℤ) × (Fin N → ℤ)) : Finset (Fin N → ℤ) :=
      Finset.Icc (sMin p + 1) (tMax p)
    let φ (p : (Fin N → ℤ) × (Fin N → ℤ))
        (z : ↥(boxFinset p) → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
      (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ p.2 l < p.1 l).card •
        ∑ j : ↥(boxFinset p), z j
    have hφ : ∀ p, Measurable (φ p) := fun p ↦
      ((continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j).const_smul _).measurable
    have hsten := (hX h).comp_stencil (fun p ↦ ↥(boxFinset p)) (fun _ j ↦ j.1) φ hφ
    have hspec := hsten m fun r ↦ (s r, t r)
    have hlhs : (fun ω (r : Fin m) ↦
        φ (s r, t r) (fun j ↦ unitCubeIncrement X (j.1 + h) ω)) =
        fun ω (r : Fin m) ↦ rectIncrement X (s r + h) (t r + h) ω := by
      funext ω r
      have hcard : (Finset.univ.filter fun l : Fin N ↦ (t r + h) l < (s r + h) l) =
          Finset.univ.filter fun l : Fin N ↦ t r l < s r l := by ext l; simp
      have hmin : (fun l ↦ min ((s r + h) l) ((t r + h) l)) = sMin (s r, t r) + h := by
        funext l; simp [sMin, min_add_add_right]
      have hmax : (fun l ↦ max ((s r + h) l) ((t r + h) l)) = tMax (s r, t r) + h := by
        funext l; simp [tMax, max_add_add_right]
      have hle_shift : sMin (s r, t r) + h ≤ tMax (s r, t r) + h := fun l ↦ by
        simp [sMin, tMax]
      rw [rectIncrement_swap_le X (s r + h) (t r + h) ω, hcard, hmin, hmax,
        ← sum_Icc_unitCubeIncrement_eq_rectIncrement X hle_shift ω]
      simp only [φ]
      congr 1
      rw [Finset.sum_coe_sort (boxFinset (s r, t r)) (fun j ↦ unitCubeIncrement X (j + h) ω)]
      refine Finset.sum_bij (fun j _ ↦ j + h) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
        · have h1 : sMin (s r, t r) l + 1 ≤ j l := hj.1 l
          change (sMin (s r, t r) l + h l) + 1 ≤ j l + h l; omega
        · have h2 : j l ≤ tMax (s r, t r) l := hj.2 l
          change j l + h l ≤ tMax (s r, t r) l + h l; omega
      · intro j₁ _ j₂ _ heq; exact add_right_cancel heq
      · intro k hk
        refine ⟨k - h, ?_, sub_add_cancel k h⟩
        rw [Finset.mem_Icc] at hk ⊢
        refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
        · have h1 : (sMin (s r, t r) l + h l) + 1 ≤ k l := hk.1 l
          change sMin (s r, t r) l + 1 ≤ k l - h l; omega
        · have h2 : k l ≤ tMax (s r, t r) l + h l := hk.2 l
          change k l - h l ≤ tMax (s r, t r) l; omega
    have hrhs : (fun ω (r : Fin m) ↦
        φ (s r, t r) (fun j ↦ unitCubeIncrement X j.1 ω)) =
        fun ω (r : Fin m) ↦ rectIncrement X (s r) (t r) ω := by
      funext ω r
      rw [rectIncrement_swap_le X (s r) (t r) ω,
        ← sum_Icc_unitCubeIncrement_eq_rectIncrement X (fun _ ↦ min_le_max) ω]
      simp only [φ, boxFinset, sMin, tMax]
      congr 1
      exact Finset.sum_coe_sort (Finset.Icc ((fun l ↦ min (s r l) (t r l)) + 1)
        (fun l ↦ max (s r l) (t r l))) (fun j ↦ unitCubeIncrement X j ω)
    rwa [hlhs, hrhs] at hspec
  · intro hrect h k t
    have hspec := hrect k h (fun r ↦ t r - 1) t
    have hlhs : (fun ω (r : Fin k) ↦ rectIncrement X (t r - 1 + h) (t r + h) ω) =
        fun ω (r : Fin k) ↦ unitCubeIncrement X (t r + h) ω := by
      funext ω r
      have hsub : t r - 1 + h = t r + h - 1 := by funext l; simp; ring
      rw [hsub, ← unitCubeIncrement_apply_eq_rectIncrement]
    have hrhs : (fun ω (r : Fin k) ↦ rectIncrement X (t r - 1) (t r) ω) =
        fun ω (r : Fin k) ↦ unitCubeIncrement X (t r) ω := by
      funext ω r
      rw [← unitCubeIncrement_apply_eq_rectIncrement]
    rwa [hlhs, hrhs] at hspec

/-- Positive-arity variant of `hasStationaryIncrements_iff_rectIncrements` quantifying over
$m \ge 1$. -/
theorem hasStationaryIncrements_iff_rectIncrements_pos {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω := by volume_tac) :
    HasStationaryIncrements X P ↔
      ∀ (m : ℕ), 0 < m → ∀ (h : Fin N → ℤ) (s t : Fin m → Fin N → ℤ),
        IdentDistrib (fun ω (r : Fin m) ↦ rectIncrement X (s r + h) (t r + h) ω)
          (fun ω (r : Fin m) ↦ rectIncrement X (s r) (t r) ω) P P := by
  rw [hasStationaryIncrements_iff_rectIncrements X P]
  refine ⟨fun h m _ hshift s t ↦ h m hshift s t, fun h m hshift s t ↦ ?_⟩
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · have hsub : (fun ω (r : Fin 0) ↦ rectIncrement X (s r + hshift) (t r + hshift) ω) =
        fun ω (r : Fin 0) ↦ rectIncrement X (s r) (t r) ω := by
      funext ω r; exact Fin.elim0 r
    rw [hsub]
    exact IdentDistrib.refl (.of_eval fun r ↦ Fin.elim0 r)
  · exact h m hm hshift s t

end Papers.arxiv_2401_09909
