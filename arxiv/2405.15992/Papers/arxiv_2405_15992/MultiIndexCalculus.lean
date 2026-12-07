module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v2),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2405_15992.Defs
public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Euclidean Box Volumes, Multi-Index Calculus, and Weak-Derivative Identities

This module provides shared multi-index partial-derivative, box-volume, and integration-by-parts
identities used across the finite-dimensional and infinite-dimensional sections of
`arXiv:2405.15992v2`:

* Lebesgue volumes of coordinate product sets in `EuclideanSpace ℝ (Fin d)`, including
  `volume (unitCube d) = 1` and `volume (unitOpenCube d) = 1`.
* The combinatorial multi-index cardinality bound
  `(multiIndexFinset d k).card ≤ (k + 1) * d ^ k` (`paper.tex`, eq. `eq:combinatorial_sum` (C.4)).
* Exact multi-index derivative formulas for separable products `multiPartialDeriv_sepProd` and
  linear combinations of smooth separable products `multiPartialDeriv_sum_sepProd`.
* Classical-to-distributional integration by parts `hasWeakMultiDeriv_of_contDiff` on any
  measurable subset $\Omega \subseteq \mathbb{R}^d$.

## Main declarations

* `Papers.«arxiv-2405.15992».volume_euclidean_pi`, `Papers.«arxiv-2405.15992».volume_unitCube`,
  `Papers.«arxiv-2405.15992».volume_unitOpenCube`
* `Papers.«arxiv-2405.15992».card_multiIndexFinset_le`
* `Papers.«arxiv-2405.15992».multiPartialDeriv_sepProd`,
  `Papers.«arxiv-2405.15992».multiPartialDeriv_sum_sepProd`
* `Papers.«arxiv-2405.15992».contDiff_multiPartialDeriv`,
  `Papers.«arxiv-2405.15992».hasWeakMultiDeriv_of_contDiff`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`), Appendix A (lines 857–865)
  and Appendix C.1 (eq. `eq:combinatorial_sum` (C.4), lines 1045–1053).

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology

/-! ### Euclidean Box Volumes -/

/-- Lebesgue volume of a coordinate product set in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_euclidean_pi {d : ℕ} (s : Fin d → Set ℝ) (hs : ∀ i : Fin d, MeasurableSet (s i)) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ s i} = ∏ i : Fin d, volume (s i) := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ s i} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi Set.univ s) := by
    ext x
    simp [Set.mem_ofPred_eq]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (ι := Fin d)).measure_preimage (MeasurableSet.univ_pi hs).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]

@[simp]
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube_def, volume_euclidean_pi _ fun _ ↦ measurableSet_Icc]
  simp [Real.volume_Icc]

@[simp]
theorem volume_unitOpenCube (d : ℕ) :
    volume (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  have hcoe : (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x
    simp [Set.mem_ofPred_eq]
  rw [hcoe, volume_euclidean_pi _ fun _ ↦ measurableSet_Ioo]
  simp [Real.volume_Ioo]

/-! ### Combinatorial Multi-Index Cardinality Bound (Eq. C.4) -/

private def exactMultiIndexFinset (d s : ℕ) : Finset (Fin d → ℕ) :=
  (multiIndexFinset d s).filter fun ν ↦ multiIndexLen ν = s

private lemma card_exactMultiIndexFinset_le (d : ℕ) :
    ∀ s : ℕ, (exactMultiIndexFinset d s).card ≤ d ^ s
  | 0 => by
    have hsub : exactMultiIndexFinset d 0 ⊆ {0} := by
      intro ν hν
      simp only [exactMultiIndexFinset, Finset.mem_filter] at hν
      rw [Finset.mem_singleton]
      funext i
      have h0_sum : ∑ j : Fin d, ν j ≤ 0 := by
        rw [← multiIndexLen_def]
        exact hν.2.le
      exact Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h0_sum)
    exact (Finset.card_le_card hsub).trans (by simp)
  | s + 1 => by
    have hsub : exactMultiIndexFinset d (s + 1) ⊆
        ((Finset.univ : Finset (Fin d)) ×ˢ exactMultiIndexFinset d s).image
          (fun p : Fin d × (Fin d → ℕ) ↦ Function.update p.2 p.1 (p.2 p.1 + 1)) := by
      intro ν hν
      simp only [exactMultiIndexFinset, Finset.mem_filter] at hν
      have hex : ∃ i₀ : Fin d, 0 < ν i₀ := by
        by_contra! hall
        have h0 : multiIndexLen ν = 0 := by
          rw [multiIndexLen_def]
          exact Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hall i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      let ν' : Fin d → ℕ := Function.update ν i₀ (ν i₀ - 1)
      have hlen' : multiIndexLen ν' = s := by
        have hsum : ∑ i : Fin d, ν' i + 1 = ∑ i : Fin d, ν i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ ν (Finset.mem_univ i₀)]
          have heq : ∑ x ∈ Finset.univ.erase i₀, ν' x = ∑ x ∈ Finset.univ.erase i₀, ν x :=
            Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          simp only [ν', Function.update_self, heq]
          omega
        have hdef : multiIndexLen ν = ∑ i : Fin d, ν i := multiIndexLen_def ν
        rw [multiIndexLen_def]
        omega
      refine Finset.mem_image.mpr ⟨(i₀, ν'), ?_, ?_⟩
      · simp [exactMultiIndexFinset, hlen']
      · funext j
        by_cases hj : j = i₀
        · subst hj
          simp [ν', Nat.sub_add_cancel hi₀]
        · simp [ν', hj]
    calc
      (exactMultiIndexFinset d (s + 1)).card
        ≤ (((Finset.univ : Finset (Fin d)) ×ˢ exactMultiIndexFinset d s).image
            (fun p : Fin d × (Fin d → ℕ) ↦ Function.update p.2 p.1 (p.2 p.1 + 1))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Fin d)) ×ˢ exactMultiIndexFinset d s).card :=
          Finset.card_image_le
      _ = d * (exactMultiIndexFinset d s).card := by simp [Finset.card_product]
      _ ≤ d * d ^ s := Nat.mul_le_mul_left d (card_exactMultiIndexFinset_le d s)
      _ = d ^ (s + 1) := (pow_succ' d s).symm

/-- Combinatorial upper bound $|\{\nu \in \mathbb{N}^d : |\nu|_1 \le k\}| \le (k + 1) d^k$ for
$d \ge 1$. -/
theorem card_multiIndexFinset_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (multiIndexFinset d k).card ≤ (k + 1) * d ^ k := by
  have hsub : multiIndexFinset d k ⊆ (Finset.range (k + 1)).biUnion (exactMultiIndexFinset d) := by
    intro ν hν
    rw [mem_multiIndexFinset_iff] at hν
    exact Finset.mem_biUnion.mpr ⟨multiIndexLen ν, Finset.mem_range.mpr (Nat.lt_succ_of_le hν),
      Finset.mem_filter.mpr ⟨mem_multiIndexFinset_iff.mpr le_rfl, rfl⟩⟩
  calc
    (multiIndexFinset d k).card
      ≤ ((Finset.range (k + 1)).biUnion (exactMultiIndexFinset d)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.range (k + 1), (exactMultiIndexFinset d s).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.range (k + 1), d ^ k := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        exact (card_exactMultiIndexFinset_le d s).trans
          (Nat.pow_le_pow_right hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
    _ = (k + 1) * d ^ k := by simp

/-! ### Multi-Index Partial Derivatives of Separable Functions -/

private def partialSepProd {d : ℕ} (g : Fin d → ℝ → ℝ) (ν : Fin d → ℕ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, if m ≤ i.1 then iteratedDeriv (ν i) (g i) (x i) else g i (x i)

private lemma partialSepProd_step {d : ℕ} (g : Fin d → ℝ → ℝ) (ν : Fin d → ℕ)
    {m : ℕ} (hm : m < d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    partialSepProd g ν (m + 1)
        (WithLp.toLp 2 (Function.update x.ofLp ⟨m, hm⟩ t)) =
      (∏ i ∈ Finset.univ.erase ⟨m, hm⟩,
        if m + 1 ≤ i.1 then iteratedDeriv (ν i) (g i) (x i) else g i (x i)) *
        g ⟨m, hm⟩ t := by
  let i₀ : Fin d := ⟨m, hm⟩
  rw [partialSepProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hcoord : (WithLp.toLp 2 (Function.update x.ofLp i₀ t)) j = x j := by
      change Function.update x.ofLp i₀ t j = x.ofLp j
      exact Function.update_of_ne hjne _ _
    rw [hcoord]
  · have hnot : ¬ (m + 1 ≤ i₀.1) := Nat.not_succ_le_self m
    simp only [hnot, ↓reduceIte]
    change g i₀ (Function.update x.ofLp i₀ t i₀) = g i₀ t
    rw [Function.update_self]

private lemma partialSepProd_after_step {d : ℕ} (g : Fin d → ℝ → ℝ) (ν : Fin d → ℕ)
    {m : ℕ} (hm : m < d) (x : EuclideanSpace ℝ (Fin d)) :
    (∏ i ∈ Finset.univ.erase ⟨m, hm⟩,
      if m + 1 ≤ i.1 then iteratedDeriv (ν i) (g i) (x i) else g i (x i)) *
      iteratedDeriv (ν ⟨m, hm⟩) (g ⟨m, hm⟩) (x ⟨m, hm⟩) =
      partialSepProd g ν m x := by
  let i₀ : Fin d := ⟨m, hm⟩
  have hrhs : partialSepProd g ν m x =
      (∏ i ∈ Finset.univ.erase i₀,
        if m ≤ i.1 then iteratedDeriv (ν i) (g i) (x i) else g i (x i)) *
        iteratedDeriv (ν i₀) (g i₀) (x i₀) := by
    rw [partialSepProd,
      ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin d ↦ if m ≤ i.1 then iteratedDeriv (ν i) (g i) (x i) else g i (x i))
        (Finset.mem_univ i₀)]
    simp only [i₀, le_rfl, ↓reduceIte]
    ring
  rw [hrhs]
  refine congr_arg (· * iteratedDeriv (ν i₀) (g i₀) (x i₀)) (Finset.prod_congr rfl fun j hj ↦ ?_)
  have hjne : j.1 ≠ m := fun heq ↦ Finset.ne_of_mem_erase hj (Fin.ext heq)
  by_cases hjm : m ≤ j.1
  · have hjm1 : m + 1 ≤ j.1 := by omega
    simp [hjm, hjm1]
  · have hjm1 : ¬ (m + 1 ≤ j.1) := by omega
    simp [hjm, hjm1]

private lemma foldr_succ_last {α : Type*} :
    ∀ (m : ℕ) (F : Fin (m + 1) → α → α) (a : α),
      Fin.foldr (m + 1) F a =
        Fin.foldr m (fun i : Fin m ↦ F i.castSucc) (F (Fin.last m) a)
  | 0, F, a => by
    rw [Fin.foldr_succ, Fin.foldr_zero, Fin.foldr_zero]
    rfl
  | m + 1, F, a => by
    rw [Fin.foldr_succ, foldr_succ_last m (fun k : Fin (m + 1) ↦ F k.succ) a, Fin.foldr_succ]
    rfl

/-- Multi-index partial derivative of a separable product $\prod_{i=1}^d g_i(x_i)$. -/
theorem multiPartialDeriv_sepProd {d : ℕ} (ν : Fin d → ℕ) (g : Fin d → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv ν (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (y i)) x =
      ∏ i : Fin d, iteratedDeriv (ν i) (g i) (x i) := by
  have hmain : ∀ (m : ℕ) (hm : m ≤ d),
      Fin.foldr m (fun i : Fin m ↦
        coordIteratedDeriv (Fin.castLE hm i) (ν (Fin.castLE hm i)))
        (partialSepProd g ν m) = partialSepProd g ν 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : Fin.foldr (m + 1) (fun i : Fin (m + 1) ↦
          coordIteratedDeriv (Fin.castLE hm i) (ν (Fin.castLE hm i)))
          (partialSepProd g ν (m + 1)) =
          Fin.foldr m (fun i : Fin m ↦
            coordIteratedDeriv (Fin.castLE (Nat.le_of_succ_le hm) i)
              (ν (Fin.castLE (Nat.le_of_succ_le hm) i)))
            (coordIteratedDeriv ⟨m, hm⟩ (ν ⟨m, hm⟩) (partialSepProd g ν (m + 1))) := by
        rw [foldr_succ_last]
        rfl
      have hcoord : coordIteratedDeriv ⟨m, hm⟩ (ν ⟨m, hm⟩) (partialSepProd g ν (m + 1)) =
          partialSepProd g ν m := by
        ext y
        rw [coordIteratedDeriv_def]
        have hfun : (fun t : ℝ ↦ partialSepProd g ν (m + 1)
            (WithLp.toLp 2 (Function.update y.ofLp ⟨m, hm⟩ t))) =
            fun t : ℝ ↦ (∏ i ∈ Finset.univ.erase ⟨m, hm⟩,
              if m + 1 ≤ i.1 then iteratedDeriv (ν i) (g i) (y i) else g i (y i)) *
              g ⟨m, hm⟩ t := by
          ext t
          exact partialSepProd_step g ν hm y t
        rw [hfun, iteratedDeriv_const_mul_field]
        exact partialSepProd_after_step g ν hm y
      rw [hstep, hcoord]
      exact ih (Nat.le_of_succ_le hm)
  have hd_init : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (y i)) =
      partialSepProd g ν d := by
    ext y
    simp only [partialSepProd]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Nat.not_le_of_lt i.2]
  have hd_zero : partialSepProd g ν 0 x = ∏ i : Fin d, iteratedDeriv (ν i) (g i) (x i) := by
    simp [partialSepProd]
  rw [multiPartialDeriv_def, hd_init, ← hd_zero]
  exact congrFun (hmain d le_rfl) x

/-- Multi-index partial derivative of a finite linear combination of smooth separable products. -/
theorem multiPartialDeriv_sum_sepProd {ι : Type*} {d : ℕ} (J : Finset ι) (α : ι → ℝ)
    (g : ι → Fin d → ℝ → ℝ) (hg : ∀ j ∈ J, ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (g j i))
    (ν : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv ν
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ J, α j * ∏ i : Fin d, g j i (y i)) x =
      ∑ j ∈ J, α j * ∏ i : Fin d, iteratedDeriv (ν i) (g j i) (x i) := by
  have hmain : ∀ (m : ℕ) (hm : m ≤ d),
      Fin.foldr m (fun i : Fin m ↦
        coordIteratedDeriv (Fin.castLE hm i) (ν (Fin.castLE hm i)))
        (fun y ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν m y) =
      fun y ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν 0 y := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : Fin.foldr (m + 1) (fun i : Fin (m + 1) ↦
          coordIteratedDeriv (Fin.castLE hm i) (ν (Fin.castLE hm i)))
          (fun y ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν (m + 1) y) =
          Fin.foldr m (fun i : Fin m ↦
            coordIteratedDeriv (Fin.castLE (Nat.le_of_succ_le hm) i)
              (ν (Fin.castLE (Nat.le_of_succ_le hm) i)))
            (coordIteratedDeriv ⟨m, hm⟩ (ν ⟨m, hm⟩)
              (fun y ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν (m + 1) y)) := by
        rw [foldr_succ_last]
        rfl
      have hcoord : coordIteratedDeriv ⟨m, hm⟩ (ν ⟨m, hm⟩)
          (fun y ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν (m + 1) y) =
          fun y ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν m y := by
        ext y
        rw [coordIteratedDeriv_def]
        have hfun : (fun t : ℝ ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν (m + 1)
            (WithLp.toLp 2 (Function.update y.ofLp ⟨m, hm⟩ t))) =
            fun t : ℝ ↦ ∑ j ∈ J, (α j * ∏ i ∈ Finset.univ.erase ⟨m, hm⟩,
              if m + 1 ≤ i.1 then iteratedDeriv (ν i) (g j i) (y i) else g j i (y i)) *
              g j ⟨m, hm⟩ t := by
          ext t
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [partialSepProd_step (g j) ν hm y t, mul_assoc]
        rw [hfun, iteratedDeriv_fun_sum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iteratedDeriv_const_mul_field, mul_assoc, partialSepProd_after_step (g j) ν hm y]
        · intro j hj
          exact (contDiff_const.mul (hg j hj ⟨m, hm⟩)).contDiffAt.of_le (by simp)
      rw [hstep, hcoord]
      exact ih (Nat.le_of_succ_le hm)
  have hd_init : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ J, α j * ∏ i : Fin d, g j i (y i)) =
      fun y ↦ ∑ j ∈ J, α j * partialSepProd (g j) ν d y := by
    ext y
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [partialSepProd]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Nat.not_le_of_lt i.2]
  have hd_zero : (∑ j ∈ J, α j * partialSepProd (g j) ν 0 x) =
      ∑ j ∈ J, α j * ∏ i : Fin d, iteratedDeriv (ν i) (g j i) (x i) := by
    simp [partialSepProd]
  rw [multiPartialDeriv_def, hd_init, ← hd_zero]
  exact congrFun (hmain d le_rfl) x

/-! ### Classical-to-Weak Integration by Parts -/

private lemma coordIteratedDeriv_zero_fun {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordIteratedDeriv i 0 f = f :=
  funext (coordIteratedDeriv_zero i f)

private lemma update_eq_add_smul_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    WithLp.toLp 2 (Function.update x.ofLp i t) = x + (t - x i) • EuclideanSpace.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst hj
    change Function.update x.ofLp j t j = x j + (t - x j) * (EuclideanSpace.single j (1 : ℝ)) j
    simp
  · change Function.update x.ofLp i t j = x j + (t - x i) * (EuclideanSpace.single i (1 : ℝ)) j
    simp [hj]

private lemma coordIteratedDeriv_succ {d : ℕ} (i : Fin d) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordIteratedDeriv i (m + 1) g x = coordIteratedDeriv i 1 (coordIteratedDeriv i m g) x := by
  have hidem_fun : (fun t : ℝ ↦ coordIteratedDeriv i m g
      (WithLp.toLp 2 (Function.update x.ofLp i t))) =
      iteratedDeriv m (fun s : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp i s))) := by
    ext t
    rw [coordIteratedDeriv_def]
    have hidem : (fun s : ℝ ↦ g (WithLp.toLp 2 (Function.update
        (WithLp.toLp 2 (Function.update x.ofLp i t)).ofLp i s))) =
        fun s : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp i s)) := by
      ext s
      change g (WithLp.toLp 2 (Function.update (Function.update x.ofLp i t) i s)) = _
      rw [Function.update_idem]
    have hself : (WithLp.toLp 2 (Function.update x.ofLp i t)) i = t :=
      Function.update_self i t x.ofLp
    rw [hidem, hself]
  rw [coordIteratedDeriv_def, coordIteratedDeriv_def, iteratedDeriv_one, hidem_fun,
    iteratedDeriv_succ]

private lemma coordIteratedDeriv_one_eq_fderiv {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) :
    coordIteratedDeriv i 1 g x = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  rw [coordIteratedDeriv_def, iteratedDeriv_one]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + (t - x i) • EuclideanSpace.single i 1
  have hfun : (fun t : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp i t))) = g ∘ γ := by
    ext t
    simp [γ, update_eq_add_smul_single]
  have hγ0 : γ (x i) = x := by simp [γ]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - x i) • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) (x i) := by
    simpa [one_smul] using ((hasDerivAt_id (x i)).sub_const (x i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))
  have hγ : HasDerivAt γ (EuclideanSpace.single i 1) (x i) := h1.const_add x
  have hfderiv : HasFDerivAt g (fderiv ℝ g x) (γ (x i)) := by
    rw [hγ0]
    exact hg.hasFDerivAt
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g x (EuclideanSpace.single i 1)) (x i) :=
    hfderiv.comp_hasDerivAt (x i) hγ
  rw [hfun, hcomp.deriv]

private lemma contDiff_coordIteratedDeriv {d : ℕ} (i : Fin d) :
    ∀ (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (coordIteratedDeriv i m g)
  | 0, g, hg => by simpa [coordIteratedDeriv_zero_fun] using hg
  | m + 1, g, hg => by
    have hm := contDiff_coordIteratedDeriv i m hg
    have h1 : coordIteratedDeriv i 1 (coordIteratedDeriv i m g) =
        fun x ↦ fderiv ℝ (coordIteratedDeriv i m g) x (EuclideanSpace.single i 1) := by
      ext x
      exact coordIteratedDeriv_one_eq_fderiv i (hm.differentiable (by simp) x)
    have hsucc : coordIteratedDeriv i (m + 1) g =
        coordIteratedDeriv i 1 (coordIteratedDeriv i m g) :=
      funext (coordIteratedDeriv_succ i m g)
    rw [hsucc, h1]
    exact (hm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma tsupport_coordIteratedDeriv_subset {d : ℕ} (i : Fin d) (m : ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (coordIteratedDeriv i m φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)
  by_contra hnot
  have hev : (fun t : ℝ ↦ φ (WithLp.toLp 2 (Function.update x.ofLp i t))) =ᶠ[𝓝 (x i)] 0 := by
    have hcont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i t)) := by
      simp only [update_eq_add_smul_single]
      fun_prop
    have hx0 : WithLp.toLp 2 (Function.update x.ofLp i (x i)) = x := by
      rw [update_eq_add_smul_single]
      simp
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hcont.tendsto (x i) (hx0.symm ▸ hopen.mem_nhds hnot)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have hzero : coordIteratedDeriv i m φ x = 0 := by
    rw [coordIteratedDeriv_def]
    simpa using hev.iteratedDeriv_eq m
  exact hx hzero

private lemma coordIteratedDeriv_one_comm {d : ℕ} (i j : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    coordIteratedDeriv i 1 (coordIteratedDeriv j 1 φ) =
      coordIteratedDeriv j 1 (coordIteratedDeriv i 1 φ) := by
  ext x
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdj : coordIteratedDeriv j 1 φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1) :=
    funext fun y ↦ coordIteratedDeriv_one_eq_fderiv j (hd y)
  have hdi : coordIteratedDeriv i 1 φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1) :=
    funext fun y ↦ coordIteratedDeriv_one_eq_fderiv i (hd y)
  have hdf : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  rw [hdj, hdi,
    coordIteratedDeriv_one_eq_fderiv i ((hdf x).clm_apply (differentiableAt_const _)),
    coordIteratedDeriv_one_eq_fderiv j ((hdf x).clm_apply (differentiableAt_const _)),
    TauCeti.fderiv_clm_apply_const_apply (hdf x),
    TauCeti.fderiv_clm_apply_const_apply (hdf x)]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma coordIteratedDeriv_comm {d : ℕ} (i j : Fin d) :
    ∀ (m n : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ →
      coordIteratedDeriv i m (coordIteratedDeriv j n φ) =
        coordIteratedDeriv j n (coordIteratedDeriv i m φ)
  | 0, _, _, _ => by simp [coordIteratedDeriv_zero_fun]
  | _ + 1, 0, _, _ => by simp [coordIteratedDeriv_zero_fun]
  | m + 1, n + 1, φ, hφ => by
    have h1 : ∀ k : ℕ, ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ →
        coordIteratedDeriv i 1 (coordIteratedDeriv j k ψ) =
          coordIteratedDeriv j k (coordIteratedDeriv i 1 ψ) := by
      intro k
      induction k with
      | zero => intro _ _; simp [coordIteratedDeriv_zero_fun]
      | succ k ihk =>
        intro ψ hψ
        have hstep1 : coordIteratedDeriv j (k + 1) ψ =
            coordIteratedDeriv j 1 (coordIteratedDeriv j k ψ) :=
          funext (coordIteratedDeriv_succ j k ψ)
        have hstep2 : coordIteratedDeriv j (k + 1) (coordIteratedDeriv i 1 ψ) =
            coordIteratedDeriv j 1 (coordIteratedDeriv j k (coordIteratedDeriv i 1 ψ)) :=
          funext (coordIteratedDeriv_succ j k _)
        rw [hstep1, coordIteratedDeriv_one_comm i j (contDiff_coordIteratedDeriv j k hψ),
          ihk hψ, ← hstep2]
    have hsucc : coordIteratedDeriv i (m + 1) (coordIteratedDeriv j (n + 1) φ) =
        coordIteratedDeriv i 1 (coordIteratedDeriv i m (coordIteratedDeriv j (n + 1) φ)) :=
      funext (coordIteratedDeriv_succ i m _)
    have hsucc2 : coordIteratedDeriv i (m + 1) φ =
        coordIteratedDeriv i 1 (coordIteratedDeriv i m φ) :=
      funext (coordIteratedDeriv_succ i m φ)
    rw [hsucc, coordIteratedDeriv_comm i j m (n + 1) hφ,
      h1 (n + 1) (contDiff_coordIteratedDeriv i m hφ), ← hsucc2]

private lemma integral_coordIteratedDeriv_mul {d : ℕ} (i : Fin d) :
    ∀ (m : ℕ) {g φ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, coordIteratedDeriv i m g x * φ x =
          (-1 : ℝ) ^ m * ∫ x, g x * coordIteratedDeriv i m φ x
  | 0, _, _, _, _, _ => by simp
  | m + 1, g, φ, hg, hφ, hφc => by
    have hgm := contDiff_coordIteratedDeriv i m hg
    have hgm1 := contDiff_coordIteratedDeriv i (m + 1) hg
    have hφ1 := contDiff_coordIteratedDeriv i 1 hφ
    have hφ1c : HasCompactSupport (coordIteratedDeriv i 1 φ) :=
      HasCompactSupport.of_support_subset_isCompact hφc
        (subset_tsupport _ |>.trans (tsupport_coordIteratedDeriv_subset i 1 φ))
    have hf'g : Integrable (fun x ↦ fderiv ℝ (coordIteratedDeriv i m g) x
        (EuclideanSpace.single i 1) * φ x) volume := by
      have heq : (fun x ↦ fderiv ℝ (coordIteratedDeriv i m g) x
          (EuclideanSpace.single i 1) * φ x) =
          fun x ↦ coordIteratedDeriv i (m + 1) g x * φ x := by
        ext x
        rw [coordIteratedDeriv_succ,
          coordIteratedDeriv_one_eq_fderiv i (hgm.differentiable (by simp) x)]
      rw [heq]
      exact (hgm1.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have hfg' : Integrable (fun x ↦ coordIteratedDeriv i m g x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) volume := by
      have heq : (fun x ↦ coordIteratedDeriv i m g x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          fun x ↦ coordIteratedDeriv i m g x * coordIteratedDeriv i 1 φ x := by
        ext x
        rw [coordIteratedDeriv_one_eq_fderiv i (hφ.differentiable (by simp) x)]
      rw [heq]
      exact (hgm.continuous.mul hφ1.continuous).integrable_of_hasCompactSupport hφ1c.mul_left
    have hfg : Integrable (fun x ↦ coordIteratedDeriv i m g x * φ x) volume :=
      (hgm.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := EuclideanSpace.single i 1) hf'g hfg' hfg
      (fun x _ ↦ hgm.differentiable (by simp) x) (fun x _ ↦ hφ.differentiable (by simp) x)
    have hlhs : (∫ x, coordIteratedDeriv i (m + 1) g x * φ x) =
        ∫ x, fderiv ℝ (coordIteratedDeriv i m g) x (EuclideanSpace.single i 1) * φ x := by
      congr 1
      ext x
      rw [coordIteratedDeriv_succ,
        coordIteratedDeriv_one_eq_fderiv i (hgm.differentiable (by simp) x)]
    have hrhs : (∫ x, coordIteratedDeriv i m g x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x, coordIteratedDeriv i m g x * coordIteratedDeriv i 1 φ x := by
      congr 1
      ext x
      rw [coordIteratedDeriv_one_eq_fderiv i (hφ.differentiable (by simp) x)]
    have hstep1 : ∫ x, coordIteratedDeriv i (m + 1) g x * φ x =
        -∫ x, coordIteratedDeriv i m g x * coordIteratedDeriv i 1 φ x := by
      linarith [hibp, hlhs, hrhs]
    have ih := integral_coordIteratedDeriv_mul i m hg hφ1 hφ1c
    have hcomm : coordIteratedDeriv i m (coordIteratedDeriv i 1 φ) =
        coordIteratedDeriv i (m + 1) φ := by
      rw [coordIteratedDeriv_comm i i m 1 hφ]
      exact (funext (coordIteratedDeriv_succ i m φ)).symm
    rw [hstep1, ih, hcomm, pow_succ]
    ring

private def foldCoord {d : ℕ} (r : ℕ) (emb : Fin r → Fin d) (ord : Fin r → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.foldr r (fun t ↦ coordIteratedDeriv (emb t) (ord t)) g

private lemma contDiff_foldCoord {d : ℕ} :
    ∀ (r : ℕ) (emb : Fin r → Fin d) (ord : Fin r → ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) (foldCoord r emb ord g)
  | 0, _, _, _, hg => hg
  | r + 1, emb, ord, _, hg => by
    rw [foldCoord, Fin.foldr_succ]
    exact contDiff_coordIteratedDeriv _ _
      (contDiff_foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ) hg)

private lemma tsupport_foldCoord_subset {d : ℕ} :
    ∀ (r : ℕ) (emb : Fin r → Fin d) (ord : Fin r → ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport (foldCoord r emb ord ψ) ⊆ tsupport ψ
  | 0, _, _, _ => Subset.rfl
  | r + 1, emb, ord, ψ => by
    rw [foldCoord, Fin.foldr_succ]
    exact (tsupport_coordIteratedDeriv_subset _ _ _).trans
      (tsupport_foldCoord_subset r (emb ∘ Fin.succ) (ord ∘ Fin.succ) ψ)

private lemma coordIteratedDeriv_foldCoord_comm {d : ℕ} (j : Fin d) (s : ℕ) :
    ∀ (r : ℕ) (emb : Fin r → Fin d) (ord : Fin r → ℕ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) ψ →
      coordIteratedDeriv j s (foldCoord r emb ord ψ) =
        foldCoord r emb ord (coordIteratedDeriv j s ψ)
  | 0, _, _, _, _ => rfl
  | r + 1, emb, ord, ψ, hψ => by
    have hl : foldCoord (r + 1) emb ord ψ =
        coordIteratedDeriv (emb 0) (ord 0) (foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ) ψ) := by
      rw [foldCoord, Fin.foldr_succ]; rfl
    have hr : foldCoord (r + 1) emb ord (coordIteratedDeriv j s ψ) =
        coordIteratedDeriv (emb 0) (ord 0)
          (foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ) (coordIteratedDeriv j s ψ)) := by
      rw [foldCoord, Fin.foldr_succ]; rfl
    rw [hl, hr, coordIteratedDeriv_comm j (emb 0) s (ord 0)
      (contDiff_foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ) hψ),
      coordIteratedDeriv_foldCoord_comm j s r (emb ∘ Fin.succ) (ord ∘ Fin.succ) hψ]

private lemma integral_foldCoord_mul {d : ℕ} :
    ∀ (r : ℕ) (emb : Fin r → Fin d) (ord : Fin r → ℕ) {g ψ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, foldCoord r emb ord g x * ψ x =
        (-1 : ℝ) ^ (∑ t : Fin r, ord t) * ∫ x, g x * foldCoord r emb ord ψ x
  | 0, _, _, _, _, _, _, _ => by simp [foldCoord]
  | r + 1, emb, ord, g, ψ, hg, hψ, hψc => by
    have htail_cd := contDiff_foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ) hg
    have hψ1_cd := contDiff_coordIteratedDeriv (emb 0) (ord 0) hψ
    have hψ1_cs : HasCompactSupport (coordIteratedDeriv (emb 0) (ord 0) ψ) :=
      HasCompactSupport.of_support_subset_isCompact hψc
        (subset_tsupport _ |>.trans (tsupport_coordIteratedDeriv_subset _ _ ψ))
    have hstep1 : ∫ x, foldCoord (r + 1) emb ord g x * ψ x =
        (-1 : ℝ) ^ (ord 0) * ∫ x, foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ) g x *
          coordIteratedDeriv (emb 0) (ord 0) ψ x := by
      have hl : foldCoord (r + 1) emb ord g =
          coordIteratedDeriv (emb 0) (ord 0)
            (foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ) g) := by
        rw [foldCoord, Fin.foldr_succ]; rfl
      rw [hl]
      exact integral_coordIteratedDeriv_mul (emb 0) (ord 0) htail_cd hψ hψc
    have hstep2 := integral_foldCoord_mul r (emb ∘ Fin.succ) (ord ∘ Fin.succ) hg hψ1_cd hψ1_cs
    have hcomm : foldCoord r (emb ∘ Fin.succ) (ord ∘ Fin.succ)
        (coordIteratedDeriv (emb 0) (ord 0) ψ) = foldCoord (r + 1) emb ord ψ := by
      rw [← coordIteratedDeriv_foldCoord_comm (emb 0) (ord 0) r (emb ∘ Fin.succ)
        (ord ∘ Fin.succ) hψ]
      symm
      rw [foldCoord, Fin.foldr_succ]
      rfl
    rw [hstep1, hstep2, hcomm, Fin.sum_univ_succ, pow_add, mul_assoc]
    rfl

/-- Smoothness of `multiPartialDeriv ν f` when $f \in C^\infty(\mathbb{R}^d)$. -/
theorem contDiff_multiPartialDeriv {d : ℕ} (ν : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (multiPartialDeriv ν f) := by
  rw [multiPartialDeriv_def]
  exact contDiff_foldCoord d id ν hf

/-- Every smooth function $f \in C^\infty(\mathbb{R}^d)$ satisfies the distributional multi-index
integration-by-parts identity `HasWeakMultiDeriv` on any measurable domain $\Omega \subseteq
\mathbb{R}^d$ with weak derivatives given by `multiPartialDeriv ν f`. -/
theorem hasWeakMultiDeriv_of_contDiff {d : ℕ} (k : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    HasWeakMultiDeriv k Ω f (fun ν ↦ multiPartialDeriv ν f) := by
  rw [hasWeakMultiDeriv_iff]
  refine ⟨by simp [multiPartialDeriv_zero], fun ν _ φ hφ hφc hsupp ↦ ?_⟩
  have hlhs : ∫ x in Ω, multiPartialDeriv ν f x * φ x = ∫ x, multiPartialDeriv ν f x * φ x := by
    rw [← integral_indicator hΩ]
    congr 1
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem)
      simp [hx, h0]
  have hrhs : ∫ x in Ω, f x * multiPartialDeriv ν φ x = ∫ x, f x * multiPartialDeriv ν φ x := by
    rw [← integral_indicator hΩ]
    congr 1
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hsub : tsupport (multiPartialDeriv ν φ) ⊆ Ω := by
        rw [multiPartialDeriv_def]
        exact (tsupport_foldCoord_subset d id ν φ).trans hsupp
      have h0 : multiPartialDeriv ν φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsub hmem)
      simp [hx, h0]
  rw [hlhs, hrhs, multiPartialDeriv_def, multiPartialDeriv_def, multiIndexLen_def]
  exact integral_foldCoord_mul d id ν hf hφ hφc

end Papers.arxiv_2405_15992

end
