module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Khojaste, Geoffrey Pritchard, and
   Golbon Zakeri, "Quantile Fourier regressions for decision making under uncertainty",
   arXiv:2409.10455 (v1), https://arxiv.org/abs/2409.10455. Original paper copyright (c) 2024
   Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs formalized in Lean 4 (Apache-2.0); no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Koenker Quantile Regression Check Loss and Linear Programming Reduction

Self-contained definitions and properties of Koenker's check loss `checkLoss`,
linear-basis expansions `basisLinearComb`, empirical quantile loss `empiricalQuantileLoss`,
and the Koenker–Bassett linear programming reformulation (`IsQuantileLPFeasible`,
`quantileLPObj`) used by `Papers.arxiv_2409_10455`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2409_10455

/-- Koenker's asymmetric check (pinball) loss `f_p(x) = max(p x, (p - 1) x)`. -/
@[expose] def checkLoss (p x : ℝ) : ℝ :=
  max (p * x) ((p - 1) * x)

theorem checkLoss_def (p x : ℝ) : checkLoss p x = max (p * x) ((p - 1) * x) := rfl

theorem checkLoss_of_nonneg {p x : ℝ} (hx : 0 ≤ x) : checkLoss p x = p * x := by
  rw [checkLoss_def, max_eq_left]
  linarith

theorem checkLoss_of_nonpos {p x : ℝ} (hx : x ≤ 0) : checkLoss p x = (p - 1) * x := by
  rw [checkLoss_def, max_eq_right]
  linarith

theorem checkLoss_nonneg {p x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ checkLoss p x := by
  rcases le_total 0 x with hx | hx
  · rw [checkLoss_of_nonneg hx]
    exact mul_nonneg hp.1 hx
  · rw [checkLoss_of_nonpos hx]
    nlinarith [hp.2]

theorem checkLoss_eq_zero_iff {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    checkLoss p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases le_total 0 x with hx | hx
    · rw [checkLoss_of_nonneg hx] at h
      exact (mul_eq_zero.mp h).resolve_left hp.1.ne'
    · rw [checkLoss_of_nonpos hx] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp.2.ne)
  · rintro rfl
    simp [checkLoss_def]

theorem checkLoss_eq_pos_neg_slack (p x : ℝ) :
    checkLoss p x = p * max x 0 + (1 - p) * max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [checkLoss_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · rw [checkLoss_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

theorem convexOn_checkLoss (p : ℝ) : ConvexOn ℝ Set.univ (checkLoss p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [checkLoss_def, smul_eq_mul]
  refine max_le ?_ ?_
  · calc p * (a * x + b * y) = a * (p * x) + b * (p * y) := by ring
      _ ≤ a * max (p * x) ((p - 1) * x) + b * max (p * y) ((p - 1) * y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · calc (p - 1) * (a * x + b * y) = a * ((p - 1) * x) + b * ((p - 1) * y) := by ring
      _ ≤ a * max (p * x) ((p - 1) * x) + b * max (p * y) ((p - 1) * y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

theorem continuous_checkLoss (p : ℝ) : Continuous (checkLoss p) := by
  unfold checkLoss
  exact (continuous_const.mul continuous_id).max (continuous_const.mul continuous_id)

/-- Finite linear combination of basis functions `b : ι → ℝ → ℝ` with coefficients `β : ι → ℝ`. -/
@[expose] def basisLinearComb {ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (β : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j : ι, β j * b j t

theorem basisLinearComb_def {ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (β : ι → ℝ) (t : ℝ) :
    basisLinearComb b β t = ∑ j : ι, β j * b j t := rfl

theorem basisLinearComb_add {ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (β₁ β₂ : ι → ℝ) (t : ℝ) :
    basisLinearComb b (β₁ + β₂) t = basisLinearComb b β₁ t + basisLinearComb b β₂ t := by
  simp only [basisLinearComb_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem basisLinearComb_smul {ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (c : ℝ) (β : ι → ℝ) (t : ℝ) :
    basisLinearComb b (c • β) t = c * basisLinearComb b β t := by
  simp only [basisLinearComb_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Empirical quantile regression loss over a finite sample `(t, x)` with basis `b`. -/
@[expose] def empiricalQuantileLoss {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (b : ι → ℝ → ℝ) (t x : κ → ℝ) (β : ι → ℝ) : ℝ :=
  ∑ k : κ, checkLoss p (x k - basisLinearComb b β (t k))

theorem empiricalQuantileLoss_def {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (b : ι → ℝ → ℝ) (t x : κ → ℝ) (β : ι → ℝ) :
    empiricalQuantileLoss p b t x β = ∑ k : κ, checkLoss p (x k - basisLinearComb b β (t k)) := rfl

theorem convexOn_empiricalQuantileLoss {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (b : ι → ℝ → ℝ) (t x : κ → ℝ) :
    ConvexOn ℝ Set.univ (empiricalQuantileLoss p b t x) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b' ha hb hab ↦ ?_⟩
  simp only [empiricalQuantileLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcomb : x k - basisLinearComb b (a • β₁ + b' • β₂) (t k) =
      a * (x k - basisLinearComb b β₁ (t k)) + b' * (x k - basisLinearComb b β₂ (t k)) := by
    rw [basisLinearComb_add, basisLinearComb_smul, basisLinearComb_smul]
    calc x k - (a * basisLinearComb b β₁ (t k) + b' * basisLinearComb b β₂ (t k))
        = (a + b') * x k - (a * basisLinearComb b β₁ (t k) + b' * basisLinearComb b β₂ (t k)) := by
          rw [hab, one_mul]
      _ = a * (x k - basisLinearComb b β₁ (t k)) + b' * (x k - basisLinearComb b β₂ (t k)) := by
          ring
  rw [hcomb]
  exact (convexOn_checkLoss p).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

theorem continuous_empiricalQuantileLoss {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (b : ι → ℝ → ℝ) (t x : κ → ℝ) :
    Continuous (empiricalQuantileLoss p b t x) := by
  unfold empiricalQuantileLoss basisLinearComb
  refine continuous_finsetSum Finset.univ fun k _ ↦ (continuous_checkLoss p).comp ?_
  exact continuous_const.sub
    (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const)

theorem empiricalQuantileLoss_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : ι → ℝ → ℝ) (t x : κ → ℝ) (β : ι → ℝ) :
    0 ≤ empiricalQuantileLoss p b t x β :=
  Finset.sum_nonneg fun _ _ ↦ checkLoss_nonneg hp

theorem empiricalQuantileLoss_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {b : ι → ℝ → ℝ} {t x : κ → ℝ} {β : ι → ℝ} :
    empiricalQuantileLoss p b t x β = 0 ↔ ∀ k, basisLinearComb b β (t k) = x k := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  rw [empiricalQuantileLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ checkLoss_nonneg hpIcc]
  constructor
  · intro h k
    have hk := (checkLoss_eq_zero_iff hp).mp (h k (Finset.mem_univ k))
    linarith
  · intro h k _
    rw [h k, sub_self, (checkLoss_eq_zero_iff hp).mpr rfl]

theorem range_empiricalQuantileLoss_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) (b : ι → ℝ → ℝ) (t x : κ → ℝ) :
    (Set.range (empiricalQuantileLoss p b t x)).Nonempty :=
  ⟨empiricalQuantileLoss p b t x 0, 0, rfl⟩

theorem bddBelow_range_empiricalQuantileLoss {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : ι → ℝ → ℝ) (t x : κ → ℝ) :
    BddBelow (Set.range (empiricalQuantileLoss p b t x)) :=
  ⟨0, fun _ ⟨β, hβ⟩ ↦ hβ ▸ empiricalQuantileLoss_nonneg hp b t x β⟩

theorem sInf_range_empiricalQuantileLoss_le {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : ι → ℝ → ℝ) (t x : κ → ℝ) (β : ι → ℝ) :
    sInf (Set.range (empiricalQuantileLoss p b t x)) ≤ empiricalQuantileLoss p b t x β :=
  csInf_le (bddBelow_range_empiricalQuantileLoss hp b t x) ⟨β, rfl⟩

theorem sInf_range_empiricalQuantileLoss_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : ι → ℝ → ℝ) (t x : κ → ℝ) :
    0 ≤ sInf (Set.range (empiricalQuantileLoss p b t x)) :=
  le_csInf (range_empiricalQuantileLoss_nonempty p b t x) fun _ ⟨β, hβ⟩ ↦
    hβ ▸ empiricalQuantileLoss_nonneg hp b t x β

theorem sInf_range_empiricalQuantileLoss_le_of_span {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {b₁ : ι₁ → ℝ → ℝ} {b₂ : ι₂ → ℝ → ℝ} {t : κ → ℝ} (x : κ → ℝ)
    (hspan : ∀ j₁ : ι₁, ∃ c : ι₂ → ℝ, ∀ k : κ, ∑ j₂ : ι₂, c j₂ * b₂ j₂ (t k) = b₁ j₁ (t k)) :
    sInf (Set.range (empiricalQuantileLoss p b₂ t x)) ≤
      sInf (Set.range (empiricalQuantileLoss p b₁ t x)) := by
  choose c hc using hspan
  refine le_csInf (range_empiricalQuantileLoss_nonempty p b₁ t x) fun _ ⟨β₁, hβ₁⟩ ↦ ?_
  subst hβ₁
  let β₂ : ι₂ → ℝ := fun j₂ ↦ ∑ j₁ : ι₁, β₁ j₁ * c j₁ j₂
  have hloss : empiricalQuantileLoss p b₂ t x β₂ = empiricalQuantileLoss p b₁ t x β₁ := by
    simp only [empiricalQuantileLoss_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    simp only [basisLinearComb_def, β₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, hc j₁ k]
  rw [← hloss]
  exact sInf_range_empiricalQuantileLoss_le hp b₂ t x β₂

/-- Canonical positive residual slack `uPos k = max(x k - ∑ β_j b_j(t k), 0)`. -/
def quantilePosSlack {ι κ : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (t x : κ → ℝ)
    (β : ι → ℝ) (k : κ) : ℝ :=
  max (x k - basisLinearComb b β (t k)) 0

/-- Canonical negative residual slack `uNeg k = max(∑ β_j b_j(t k) - x k, 0)`. -/
def quantileNegSlack {ι κ : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (t x : κ → ℝ)
    (β : ι → ℝ) (k : κ) : ℝ :=
  max (basisLinearComb b β (t k) - x k) 0

/-- Feasibility predicate for the Koenker–Bassett quantile regression linear program. -/
@[expose] def IsQuantileLPFeasible {ι κ : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (t x : κ → ℝ)
    (β : ι → ℝ) (uPos uNeg : κ → ℝ) : Prop :=
  (∀ k, 0 ≤ uPos k) ∧ (∀ k, 0 ≤ uNeg k) ∧
    ∀ k, uPos k - uNeg k = x k - basisLinearComb b β (t k)

/-- Linear objective `∑_k (p uPos_k + (1 - p) uNeg_k)` of the Koenker–Bassett LP. -/
@[expose] def quantileLPObj {κ : Type*} [Fintype κ] (p : ℝ) (uPos uNeg : κ → ℝ) : ℝ :=
  ∑ k : κ, (p * uPos k + (1 - p) * uNeg k)

private theorem isQuantileLPFeasible_canonical {ι κ : Type*} [Fintype ι]
    (b : ι → ℝ → ℝ) (t x : κ → ℝ) (β : ι → ℝ) :
    IsQuantileLPFeasible b t x β (quantilePosSlack b t x β) (quantileNegSlack b t x β) := by
  refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun k ↦ ?_⟩
  simp only [quantilePosSlack, quantileNegSlack]
  rcases le_total 0 (x k - basisLinearComb b β (t k)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private theorem quantileLPObj_canonical {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) (b : ι → ℝ → ℝ) (t x : κ → ℝ) (β : ι → ℝ) :
    quantileLPObj p (quantilePosSlack b t x β) (quantileNegSlack b t x β) =
      empiricalQuantileLoss p b t x β := by
  simp only [quantileLPObj, empiricalQuantileLoss_def, quantilePosSlack, quantileNegSlack]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [checkLoss_eq_pos_neg_slack, neg_sub]

private theorem quantileLPObj_eq_loss_add_min {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) {b : ι → ℝ → ℝ} {t x : κ → ℝ} {β : ι → ℝ} {uPos uNeg : κ → ℝ}
    (hf : IsQuantileLPFeasible b t x β uPos uNeg) :
    quantileLPObj p uPos uNeg =
      empiricalQuantileLoss p b t x β + ∑ k : κ, min (uPos k) (uNeg k) := by
  simp only [quantileLPObj, empiricalQuantileLoss_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff := hf.2.2 k
  rcases le_total (uPos k) (uNeg k) with hle | hle
  · rw [min_eq_left hle, checkLoss_of_nonpos (by linarith), ← hdiff]
    ring
  · rw [min_eq_right hle, checkLoss_of_nonneg (by linarith), ← hdiff]
    ring

private theorem empiricalQuantileLoss_le_quantileLPObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) {b : ι → ℝ → ℝ} {t x : κ → ℝ} {β : ι → ℝ} {uPos uNeg : κ → ℝ}
    (hf : IsQuantileLPFeasible b t x β uPos uNeg) :
    empiricalQuantileLoss p b t x β ≤ quantileLPObj p uPos uNeg := by
  rw [quantileLPObj_eq_loss_add_min p hf]
  have hnonneg : 0 ≤ ∑ k : κ, min (uPos k) (uNeg k) :=
    Finset.sum_nonneg fun k _ ↦ le_min (hf.1 k) (hf.2.1 k)
  linarith

theorem isMinOn_quantileLPObj_and_feasible_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) (b : ι → ℝ → ℝ) (t x : κ → ℝ) (β : ι → ℝ) (uPos uNeg : κ → ℝ) :
    (IsQuantileLPFeasible b t x β uPos uNeg ∧
      IsMinOn (fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2)
        {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2} (β, uPos, uNeg)) ↔
      IsMinOn (empiricalQuantileLoss p b t x) Set.univ β ∧
        uPos = quantilePosSlack b t x β ∧
        uNeg = quantileNegSlack b t x β := by
  constructor
  · rintro ⟨hf, hmin⟩
    have hcan_le : quantileLPObj p uPos uNeg ≤
        quantileLPObj p (quantilePosSlack b t x β) (quantileNegSlack b t x β) :=
      @hmin (β, quantilePosSlack b t x β, quantileNegSlack b t x β)
        (isQuantileLPFeasible_canonical b t x β)
    rw [quantileLPObj_canonical, quantileLPObj_eq_loss_add_min p hf] at hcan_le
    have hsum_nonneg : 0 ≤ ∑ k : κ, min (uPos k) (uNeg k) :=
      Finset.sum_nonneg fun k _ ↦ le_min (hf.1 k) (hf.2.1 k)
    have hsum_zero : ∑ k : κ, min (uPos k) (uNeg k) = 0 := by linarith
    have hmin_zero : ∀ k, min (uPos k) (uNeg k) = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ le_min (hf.1 j) (hf.2.1 j)).mp hsum_zero k
        (Finset.mem_univ k)
    have huPos : uPos = quantilePosSlack b t x β := by
      funext k
      have hdiff := hf.2.2 k
      have hm := hmin_zero k
      simp only [quantilePosSlack]
      rcases le_total (uPos k) (uNeg k) with hle | hle
      · rw [min_eq_left hle] at hm
        rw [hm, max_eq_right (by linarith)]
      · rw [min_eq_right hle] at hm
        have hpos : 0 ≤ x k - basisLinearComb b β (t k) := by linarith [hf.1 k]
        rw [max_eq_left hpos]; linarith
    have huNeg : uNeg = quantileNegSlack b t x β := by
      funext k
      have hdiff := hf.2.2 k
      have hm := hmin_zero k
      simp only [quantileNegSlack]
      rcases le_total (uPos k) (uNeg k) with hle | hle
      · rw [min_eq_left hle] at hm
        have hpos : 0 ≤ basisLinearComb b β (t k) - x k := by linarith [hf.2.1 k]
        rw [max_eq_left hpos]; linarith
      · rw [min_eq_right hle] at hm
        rw [hm, max_eq_right (by linarith)]
    refine ⟨fun β' _ ↦ ?_, huPos, huNeg⟩
    have hle : quantileLPObj p uPos uNeg ≤
        quantileLPObj p (quantilePosSlack b t x β') (quantileNegSlack b t x β') :=
      @hmin (β', quantilePosSlack b t x β', quantileNegSlack b t x β')
        (isQuantileLPFeasible_canonical b t x β')
    rw [huPos, huNeg, quantileLPObj_canonical, quantileLPObj_canonical] at hle
    exact hle
  · rintro ⟨hmin, rfl, rfl⟩
    refine ⟨isQuantileLPFeasible_canonical b t x β, fun q hq ↦ ?_⟩
    dsimp only
    rw [quantileLPObj_canonical]
    exact (hmin (Set.mem_univ q.1)).trans (empiricalQuantileLoss_le_quantileLPObj p hq)

theorem sInf_image_quantileLPObj_feasible_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : ι → ℝ → ℝ) (t x : κ → ℝ) :
    sInf ((fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2) ''
        {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}) =
      sInf (Set.range (empiricalQuantileLoss p b t x)) := by
  have hne_lp : ((fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2) ''
      {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}).Nonempty :=
    ⟨_, ⟨(0, quantilePosSlack b t x 0, quantileNegSlack b t x 0),
      isQuantileLPFeasible_canonical b t x 0, rfl⟩⟩
  have hbdd_lp : BddBelow ((fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2) ''
      {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (empiricalQuantileLoss_nonneg hp b t x q.1).trans
      (empiricalQuantileLoss_le_quantileLPObj p hq)
  refine le_antisymm ?_ ?_
  · refine le_csInf (range_empiricalQuantileLoss_nonempty p b t x) ?_
    rintro _ ⟨β, rfl⟩
    refine csInf_le hbdd_lp ?_
    exact ⟨(β, quantilePosSlack b t x β, quantileNegSlack b t x β),
      isQuantileLPFeasible_canonical b t x β, quantileLPObj_canonical p b t x β⟩
  · refine le_csInf hne_lp ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (sInf_range_empiricalQuantileLoss_le hp b t x q.1).trans
      (empiricalQuantileLoss_le_quantileLPObj p hq)

end Papers.arxiv_2409_10455
