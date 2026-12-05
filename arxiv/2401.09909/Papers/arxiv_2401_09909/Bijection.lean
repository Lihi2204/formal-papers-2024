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

public import Papers.arxiv_2401_09909.ClassG

/-!
# Increment Transform and One-to-One Correspondences

This module formalizes the increment transformation $\mathcal{M}_\Theta$ and its inverse
$\mathcal{M}_\Theta^{-1}$, hyperplane-shifted and random-offset modifications, and the bijections
between $\Theta$-self-similar fields, strictly stationary fields, and $\mathcal{G}_{\Theta, 0}$
(up to almost-sure equality and on almost-everywhere equivalence classes), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2401_09909.incrementTransform`,
  `Papers.arxiv_2401_09909.incrementTransformInv`,
  `Papers.arxiv_2401_09909.shiftedIncrementTransform`:
  the operators $\mathcal{M}_\Theta$, $\mathcal{M}_\Theta^{-1}$, and shifted modifications.
* `Papers.arxiv_2401_09909.vanishesOnCoordHyperplanes_incrementTransform`,
  `Papers.arxiv_2401_09909.unitCubeIncrement_incrementTransform`:
  vanishing on coordinate hyperplanes and $\Delta_t (\mathcal{M}_\Theta Y) = e^{-t \ast \Theta}
  \Delta_t Y$.
* `Papers.arxiv_2401_09909.incrementTransform_bijection`,
  `Papers.arxiv_2401_09909.stationary_classGZero_bijection`,
  `Papers.arxiv_2401_09909.FieldAE`, `Papers.arxiv_2401_09909.lampertiAEEquiv`,
  `Papers.arxiv_2401_09909.incrementTransformAEEquiv`,
  `Papers.arxiv_2401_09909.stationaryClassGZeroAEEquiv`,
  `Papers.arxiv_2401_09909.incrementTransform_bijection_of_predicate`:
  correspondences between $\Theta$-self-similar, stationary, and $\mathcal{G}_{\Theta, 0}$ fields.

## Source correspondence

* Subsection 2.2 (`\label{sec:results}`, lines 350–401): Lemma `\label{lemma:increments}`, Remark
  `\label{rem:modifications}`, Definition `\label{defi:bijection}`, Theorem
  `\label{theorem:bijection}`, Corollary, and Remark `\label{rem:alternatives}`.
* Section 3 (`\label{sec:proofs}`, lines 709–756): proofs of Lemma `\label{lemma:increments}`
  and Theorem `\label{theorem:bijection}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Papers.arxiv_2401_09909

section DeterministicTransforms

variable {N n : ℕ} {Ω : Type*}

/-! ### Signed box sums and the increment transformation $\mathcal{M}_\Theta$ -/

private def signedBoxSum {E : Type*} [AddCommGroup E] (c : Fin N → ℤ) (A : (Fin N → ℤ) → E)
    (t : Fin N → ℤ) : E :=
  (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < c l).card •
    ∑ j ∈ Fintype.piFinset (fun l : Fin N ↦
        if c l ≤ t l then Finset.Icc (c l + 1) (t l) else Finset.Icc (t l + 1) (c l)), A j

private theorem signedBoxSum_eq_zero_of_coord_eq {E : Type*} [AddCommGroup E] (c : Fin N → ℤ)
    (A : (Fin N → ℤ) → E) {t : Fin N → ℤ} (ht : ∃ l : Fin N, t l = c l) :
    signedBoxSum c A t = 0 := by
  obtain ⟨l₀, hl₀⟩ := ht; rw [signedBoxSum]
  have hemp : Fintype.piFinset (fun l : Fin N ↦
      if c l ≤ t l then Finset.Icc (c l + 1) (t l) else Finset.Icc (t l + 1) (c l)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have hjl := Fintype.mem_piFinset.mp hj l₀
      rw [hl₀, ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot, Finset.mem_Icc] at hjl; omega
  rw [hemp, Finset.sum_empty, smul_zero]

private theorem alternating_sum_signedBoxSum {E : Type*} [AddCommGroup E] (c : Fin N → ℤ)
    (A : (Fin N → ℤ) → E) (t : Fin N → ℤ) :
    (∑ i : Fin N → Fin 2,
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • signedBoxSum c A (fun l ↦ t l - (i l : ℤ))) = A t := by
  classical
  let ambBox : Finset (Fin N → ℤ) := Fintype.piFinset fun l : Fin N ↦
    if c l < t l then Finset.Icc (c l + 1) (t l)
    else if t l = c l then {c l} else Finset.Icc (t l) (c l)
  let boxOf (u : Fin N → ℤ) : Finset (Fin N → ℤ) := Fintype.piFinset fun l : Fin N ↦
    if c l ≤ u l then Finset.Icc (c l + 1) (u l) else Finset.Icc (u l + 1) (c l)
  let fixed0 (j : Fin N → ℤ) : Finset (Fin N) :=
    Finset.univ.filter fun l : Fin N ↦ c l < t l ∧ j l = t l
  let fixed1 (j : Fin N → ℤ) : Finset (Fin N) :=
    Finset.univ.filter fun l : Fin N ↦ t l = c l ∨ (t l < c l ∧ j l = t l)
  have hmem_iff (i : Fin N → Fin 2) (j : Fin N → ℤ) :
      j ∈ boxOf (fun l ↦ t l - (i l : ℤ)) ↔
        j ∈ ambBox ∧ (∀ l ∈ fixed0 j, i l = 0) ∧ (∀ l ∈ fixed1 j, i l = 1) := by
    simp only [boxOf, ambBox, Fintype.mem_piFinset, fixed0, fixed1, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ⟨fun l ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩, fun ⟨hj_amb, h0, h1⟩ l ↦ ?_⟩
    · specialize hj l; have hilt := (i l).isLt
      split_ifs at hj ⊢ <;> simp only [Finset.mem_Icc, Finset.mem_singleton] at hj ⊢ <;> omega
    · specialize hj l; have hilt := (i l).isLt
      split_ifs at hj <;> simp only [Finset.mem_Icc] at hj <;> exact Fin.ext (by omega)
    · specialize hj l; have hilt := (i l).isLt
      split_ifs at hj <;> simp only [Finset.mem_Icc] at hj <;> rcases hl with _ | ⟨_, _⟩ <;>
        exact Fin.ext (by omega)
    · have hjl := hj_amb l; have hilt := (i l).isLt
      by_cases hgt : c l < t l
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot, Finset.mem_Icc] at hjl
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega) hnot, Finset.mem_Icc]
        by_cases hjt : j l = t l
        · have := congrArg Fin.val (h0 l ⟨hgt, hjt⟩); omega
        · omega
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hgt] at hjl
        by_cases heq : t l = c l
        · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd heq hnot, Finset.mem_singleton] at hjl
          have := congrArg Fin.val (h1 l (Or.inl heq))
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), Finset.mem_Icc]; omega
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc heq, Finset.mem_Icc] at hjl
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), Finset.mem_Icc]
          by_cases hjt : j l = t l
          · have := congrArg Fin.val (h1 l (Or.inr ⟨by omega, hjt⟩)); omega
          · omega
  let mNeg : ℕ := (Finset.univ.filter fun l : Fin N ↦ t l ≤ c l).card
  have hexpand (i : Fin N → Fin 2) :
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • signedBoxSum c A (fun l ↦ t l - (i l : ℤ)) =
        ∑ j ∈ ambBox,
          (if (∀ l ∈ fixed0 j, i l = 0) ∧ (∀ l ∈ fixed1 j, i l = 1) then
            ((-1 : ℤ) ^ mNeg * (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) else 0) • A j := by
    rw [signedBoxSum, smul_smul, Finset.smul_sum]
    change ∑ j ∈ boxOf (fun l ↦ t l - (i l : ℤ)),
        ((-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) *
          (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l - (i l : ℤ) < c l).card) • A j = _
    have hsub : boxOf (fun l ↦ t l - (i l : ℤ)) =
        ambBox.filter fun j ↦ (∀ l ∈ fixed0 j, i l = 0) ∧ (∀ l ∈ fixed1 j, i l = 1) := by
      ext j; rw [Finset.mem_filter, hmem_iff]
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hcond
    · have hcard : (Finset.univ.filter fun l : Fin N ↦ t l - (i l : ℤ) < c l) =
          Finset.univ.filter fun l : Fin N ↦ t l ≤ c l := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have hilt := (i l).isLt
        by_cases heq : t l = c l
        · have := congrArg Fin.val (hcond.2 l (by simp [fixed1, heq]))
          change t l - ((i l : ℕ) : ℤ) < c l ↔ t l ≤ c l; omega
        · change t l - ((i l : ℕ) : ℤ) < c l ↔ t l ≤ c l; omega
      rw [hcard, mul_comm]
    · simp
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hinner : ∀ j ∈ ambBox,
      (∑ i : Fin N → Fin 2,
        (if (∀ l ∈ fixed0 j, i l = 0) ∧ (∀ l ∈ fixed1 j, i l = 1) then
          ((-1 : ℤ) ^ mNeg * (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) else 0) • A j) =
        if j = t then A t else 0 := fun j hj ↦ by
    rw [← Finset.sum_smul, ← Finset.sum_filter, ← Finset.mul_sum]
    have hdisj : Disjoint (fixed0 j) (fixed1 j) := Finset.disjoint_left.mpr fun l hl0 hl1 ↦ by
      simp only [fixed0, fixed1, Finset.mem_filter, Finset.mem_univ, true_and] at hl0 hl1
      rcases hl1 with _ | ⟨_, _⟩ <;> omega
    rw [sum_alternating_hypercube_of_fixed (fixed0 j) (fixed1 j) hdisj]
    have huniv_iff : fixed0 j ∪ fixed1 j = Finset.univ ↔ j = t := by
      refine ⟨fun hu ↦ funext fun l ↦ ?_, fun h ↦ by
        subst h; ext l
        simp only [Finset.mem_union, fixed0, fixed1, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true, iff_true]; omega⟩
      have hmem : l ∈ fixed0 j ∪ fixed1 j := hu ▸ Finset.mem_univ l
      simp only [Finset.mem_union, fixed0, fixed1, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with ⟨_, hjt⟩ | heq | ⟨_, hjt⟩
      · exact hjt
      · have hjl := Fintype.mem_piFinset.mp hj l
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega),
          ite_eq_left_iff.mpr fun hnot ↦ absurd heq hnot, Finset.mem_singleton] at hjl; omega
      · exact hjt
    by_cases hjt : j = t
    · subst hjt
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (huniv_iff.mpr rfl) hnot]
      have hcard1 : (fixed1 j).card = mNeg := by
        dsimp only [fixed1, mNeg]; congr 1; ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]; omega
      have hsq : (-1 : ℤ) ^ mNeg * (-1 : ℤ) ^ mNeg = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hcard1, hsq, one_smul, ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
    · rw [ite_eq_right_iff.mpr fun hu ↦ absurd (huniv_iff.mp hu) hjt, mul_zero, zero_smul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjt]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have ht_mem : t ∈ ambBox := Fintype.mem_piFinset.mpr fun l ↦ by
    split_ifs <;> simp only [Finset.mem_Icc, Finset.mem_singleton] <;> omega
  simp [ht_mem]

/-- The increment transformation
$(\mathcal{M}_\Theta Y)_t = (-1)^{|-u|} \sum_{j_u = \mathbf{1}}^{t_u}
\sum_{j_{-u} = t_{-u} + \mathbf{1}}^{\mathbf{0}} e^{-j \ast \Theta} \Delta_j Y$, where
$u = \{l : t_l \ge 0\}$. -/
noncomputable def incrementTransform (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < 0).card •
    ∑ j ∈ Fintype.piFinset
        (fun l : Fin N ↦ if 0 ≤ t l then Finset.Icc 1 (t l) else Finset.Icc (t l + 1) 0),
      (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω)

theorem incrementTransform_def (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    incrementTransform Θ Y t ω = (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < 0).card •
      ∑ j ∈ Fintype.piFinset
          (fun l : Fin N ↦ if 0 ≤ t l then Finset.Icc 1 (t l) else Finset.Icc (t l + 1) 0),
        (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω) := by
  rfl

@[simp, grind =] theorem incrementTransform_apply (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    incrementTransform Θ Y t ω = (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < 0).card •
      ∑ j ∈ Fintype.piFinset
          (fun l : Fin N ↦ if 0 ≤ t l then Finset.Icc 1 (t l) else Finset.Icc (t l + 1) 0),
        (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω) := by
  rfl

private theorem incrementTransform_eq_signedBoxSum (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    incrementTransform Θ Y t ω = signedBoxSum 0 (fun j ↦
      (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω)) t := by
  simp [signedBoxSum]

/-- For any matrix tuple $\Theta$ and field $Y$, $(\mathcal{M}_\Theta Y)_t = 0$ pointwise whenever
$t_l = 0$ for some coordinate $l$. -/
theorem vanishesOnCoordHyperplanes_incrementTransform (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    VanishesOnCoordHyperplanes (incrementTransform Θ Y) :=
  vanishesOnCoordHyperplanes_iff.mpr fun t ht ω ↦ by
    rw [incrementTransform_eq_signedBoxSum]; exact signedBoxSum_eq_zero_of_coord_eq 0 _ ht

/-- For any matrix tuple $\Theta$ and field $Y$,
$\Delta_t (\mathcal{M}_\Theta Y) = e^{-t \ast \Theta} \Delta_t Y$ pointwise for all
$t \in \mathbb{Z}^N$. -/
theorem unitCubeIncrement_incrementTransform (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (incrementTransform Θ Y) t ω =
      (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (unitCubeIncrement Y t ω) := by
  rw [unitCubeIncrement_def]; simp_rw [incrementTransform_eq_signedBoxSum]
  exact alternating_sum_signedBoxSum 0
    (fun j ↦ (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω)) t

/-! ### Shifted coordinate hyperplanes and random offsets -/

/-- Shifted increment transformation anchored at $c \in \mathbb{Z}^N$, summing
$e^{-j \ast \Theta} \Delta_j Y$ over $[c_l + 1, t_l]$ when $c_l \le t_l$ and $[t_l + 1, c_l]$
when $t_l < c_l$ with sign $(-1)^{|\{l : t_l < c_l\}|}$. -/
noncomputable def shiftedIncrementTransform (c : Fin N → ℤ) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < c l).card •
    ∑ j ∈ Fintype.piFinset (fun l : Fin N ↦
        if c l ≤ t l then Finset.Icc (c l + 1) (t l) else Finset.Icc (t l + 1) (c l)),
      (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω)

theorem shiftedIncrementTransform_def (c : Fin N → ℤ) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    shiftedIncrementTransform c Θ Y t ω =
      (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < c l).card •
        ∑ j ∈ Fintype.piFinset (fun l : Fin N ↦
            if c l ≤ t l then Finset.Icc (c l + 1) (t l) else Finset.Icc (t l + 1) (c l)),
          (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω) := by
  rfl

@[simp, grind =] theorem shiftedIncrementTransform_apply (c : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) :
    shiftedIncrementTransform c Θ Y t ω =
      (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < c l).card •
        ∑ j ∈ Fintype.piFinset (fun l : Fin N ↦
            if c l ≤ t l then Finset.Icc (c l + 1) (t l) else Finset.Icc (t l + 1) (c l)),
          (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω) := by
  rfl

@[simp] theorem shiftedIncrementTransform_zero (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    shiftedIncrementTransform 0 Θ Y = incrementTransform Θ Y := by ext t ω; simp

private theorem shiftedIncrementTransform_eq_signedBoxSum (c : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) : shiftedIncrementTransform c Θ Y t ω = signedBoxSum c (fun j ↦
      (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω)) t := by
  rfl

/-- `shiftedIncrementTransform c Θ Y` vanishes pointwise when $t_l = c_l$ for some $l$. -/
theorem shiftedIncrementTransform_eq_zero_of_coord_eq (c : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    {t : Fin N → ℤ} (ht : ∃ l : Fin N, t l = c l) (ω : Ω) :
    shiftedIncrementTransform c Θ Y t ω = 0 :=
  signedBoxSum_eq_zero_of_coord_eq c _ ht

/-- For any shift $c \in \mathbb{Z}^N$, matrix tuple $\Theta$, and field $Y$,
$\Delta_t (\mathrm{shiftedIncrementTransform}\ c\ \Theta\ Y) = e^{-t \ast \Theta} \Delta_t Y$. -/
theorem unitCubeIncrement_shiftedIncrementTransform (c : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (shiftedIncrementTransform c Θ Y) t ω =
      (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (unitCubeIncrement Y t ω) := by
  rw [unitCubeIncrement_def]; simp_rw [shiftedIncrementTransform_eq_signedBoxSum]
  exact alternating_sum_signedBoxSum c
    (fun j ↦ (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω)) t

/-- For $0 < N$, any index-independent random vector $\xi$ has zero unit-cube increment. -/
theorem unitCubeIncrement_const_field {E : Type*} [AddCommGroup E] (hN : 0 < N) (ξ : Ω → E)
    (t : Fin N → ℤ) (ω : Ω) : unitCubeIncrement (fun _ : Fin N → ℤ ↦ ξ) t ω = 0 := by
  rw [unitCubeIncrement_def, ← Finset.sum_smul]
  have hfilt : (Finset.univ : Finset (Fin N → Fin 2)) = Finset.univ.filter fun i : Fin N → Fin 2 ↦
      (∀ l ∈ (∅ : Finset (Fin N)), i l = 0) ∧ (∀ l ∈ (∅ : Finset (Fin N)), i l = 1) := by
    ext i; simp
  have hsum : (∑ i : Fin N → Fin 2, (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) = 0 := by
    rw [hfilt, sum_alternating_hypercube_of_fixed ∅ ∅ (Finset.disjoint_empty_right ∅)]
    have hne : (∅ ∪ ∅ : Finset (Fin N)) ≠ Finset.univ := fun hu ↦ by
      have h0 : (⟨0, hN⟩ : Fin N) ∈ (∅ ∪ ∅ : Finset (Fin N)) := hu ▸ Finset.mem_univ _
      simp at h0
    exact ite_eq_right_iff.mpr fun hu ↦ absurd hu hne
  rw [hsum, zero_smul]

/-- Adding an index-independent random vector $\xi$ preserves unit-cube increments for $0 < N$. -/
theorem unitCubeIncrement_add_const_field {E : Type*} [AddCommGroup E] (hN : 0 < N)
    (G : (Fin N → ℤ) → Ω → E) (ξ : Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (fun u ω' ↦ G u ω' + ξ ω') t ω = unitCubeIncrement G t ω := by
  change unitCubeIncrement (G + fun _ ↦ ξ) t ω = unitCubeIncrement G t ω
  rw [unitCubeIncrement_add, unitCubeIncrement_const_field hN, add_zero]

/-- Adding $\xi$ to `shiftedIncrementTransform c Θ Y` yields $\xi$ whenever $t_l = c_l$ for some
coordinate $l$. -/
theorem shiftedIncrementTransform_add_const_eq_of_coord_eq (c : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) {t : Fin N → ℤ} (ht : ∃ l : Fin N, t l = c l) (ω : Ω) :
    shiftedIncrementTransform c Θ Y t ω + ξ ω = ξ ω := by
  rw [shiftedIncrementTransform_eq_zero_of_coord_eq c Θ Y ht ω, zero_add]

/-- For $0 < N$, adding any random vector $\xi$ to `shiftedIncrementTransform c Θ Y` preserves
$\Delta_t \tilde{G} = e^{-t \ast \Theta} \Delta_t Y$. -/
theorem unitCubeIncrement_shiftedIncrementTransform_add_const (hN : 0 < N) (c : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (ξ : Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (fun u ω' ↦ shiftedIncrementTransform c Θ Y u ω' + ξ ω') t ω =
      (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (unitCubeIncrement Y t ω) := by
  rw [unitCubeIncrement_add_const_field hN, unitCubeIncrement_shiftedIncrementTransform]

end DeterministicTransforms

/-! ### Inverse operator $\mathcal{M}_\Theta^{-1}$, measurability, and $P$-a.e. congruence -/

section MeasureTransforms

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem incrementTransform_congr_unitCubeIncrement {P : Measure Ω}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) {Y Y' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (h : ∀ j : Fin N → ℤ, unitCubeIncrement Y j =ᵐ[P] unitCubeIncrement Y' j) (t : Fin N → ℤ) :
    incrementTransform Θ Y t =ᵐ[P] incrementTransform Θ Y' t := by
  let box := Fintype.piFinset
    (fun l : Fin N ↦ if 0 ≤ t l then Finset.Icc 1 (t l) else Finset.Icc (t l + 1) 0)
  filter_upwards [box.eventually_all.mpr fun j _ ↦ h j] with ω hω
  rw [incrementTransform_def, incrementTransform_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hω j hj]

theorem incrementTransform_congr {P : Measure Ω} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {Y Y' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : ∀ j : Fin N → ℤ, Y j =ᵐ[P] Y' j)
    (t : Fin N → ℤ) : incrementTransform Θ Y t =ᵐ[P] incrementTransform Θ Y' t :=
  incrementTransform_congr_unitCubeIncrement Θ (fun j ↦ unitCubeIncrement_ae_eq h j) t

theorem AEMeasurable.incrementTransform {P : Measure Ω} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : ∀ j : Fin N → ℤ, AEMeasurable (Y j) P)
    (t : Fin N → ℤ) : AEMeasurable (Papers.arxiv_2401_09909.incrementTransform Θ Y t) P :=
  (continuous_zsmul _).measurable.comp_aemeasurable <|
    Finset.aemeasurable_fun_sum _ fun j _ ↦
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-intTupleMatrixOp j Θ))).continuous.measurable
        |>.comp_aemeasurable (AEMeasurable.unitCubeIncrement hY j)

/-- The inverse increment transformation
$(\mathcal{M}_\Theta^{-1} G)_{e^t} = \sum_{j=-\infty}^t e^{j \ast \Theta} \Delta_j G$, defined as
the $N$-fold iterated limit in probability `weightedIncrementLimit P Θ G t`. -/
noncomputable def incrementTransformInv (P : Measure Ω) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) :
    Ω → EuclideanSpace ℝ (Fin n) := weightedIncrementLimit P Θ G t

theorem incrementTransformInv_def (P : Measure Ω) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) :
    incrementTransformInv P Θ G t = weightedIncrementLimit P Θ G t := by rfl

theorem incrementTransformInv_eq_weightedIncrementLimit (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    incrementTransformInv P Θ G = weightedIncrementLimit P Θ G := by rfl

@[simp, grind =] theorem incrementTransformInv_apply (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) :
    incrementTransformInv P Θ G t ω = weightedIncrementLimit P Θ G t ω := by rfl

theorem incrementTransformInv_congr_unitCubeIncrement {P : Measure Ω}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) {G G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hinc : ∀ j : Fin N → ℤ, unitCubeIncrement G j =ᵐ[P] unitCubeIncrement G' j) (t : Fin N → ℤ) :
    incrementTransformInv P Θ G t =ᵐ[P] incrementTransformInv P Θ G' t := by
  classical
  have hiff (L : Ω → EuclideanSpace ℝ (Fin n)) :
      HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L ↔
        HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G' M t) L :=
    ⟨fun h ↦ h.congr_left fun M ↦ weightedIncrementSum_congr_unitCubeIncrement Θ hinc M t,
     fun h ↦ h.congr_left fun M ↦ (weightedIncrementSum_congr_unitCubeIncrement Θ hinc M t).symm⟩
  by_cases hex : ∃ L : Ω → EuclideanSpace ℝ (Fin n),
      HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L
  · obtain ⟨L, hL⟩ := hex
    exact (weightedIncrementLimit_spec ⟨L, hL⟩).unique
      ((hiff _).mpr (weightedIncrementLimit_spec ⟨L, (hiff L).mp hL⟩))
  · have hex' : ¬ ∃ L : Ω → EuclideanSpace ℝ (Fin n),
        HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G' M t) L :=
      fun ⟨L, hL⟩ ↦ hex ⟨L, (hiff L).mpr hL⟩
    rw [incrementTransformInv_def, incrementTransformInv_def, weightedIncrementLimit_def,
      weightedIncrementLimit_def, dite_eq_right_iff.mpr fun hc ↦ absurd hc hex,
      dite_eq_right_iff.mpr fun hc ↦ absurd hc hex']

theorem incrementTransformInv_congr {P : Measure Ω} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {G G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : ∀ j : Fin N → ℤ, G j =ᵐ[P] G' j)
    (t : Fin N → ℤ) : incrementTransformInv P Θ G t =ᵐ[P] incrementTransformInv P Θ G' t :=
  incrementTransformInv_congr_unitCubeIncrement Θ (fun j ↦ unitCubeIncrement_ae_eq h j) t

theorem MemClassG.aemeasurable_incrementTransformInv {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hG : MemClassG P Θ G) (t : Fin N → ℤ) : AEMeasurable (incrementTransformInv P Θ G t) P :=
  hG.aemeasurable_weightedIncrementLimit t

/-! ### Bijection between $\Theta$-self-similar, stationary, and $\mathcal{G}_{\Theta, 0}$ fields -/

/-- Two fields vanishing $P$-almost everywhere on the coordinate hyperplanes and having $P$-a.e.
equal unit-cube increments agree $P$-almost everywhere at every index $t \in \mathbb{Z}^N$. -/
theorem ae_eq_of_unitCubeIncrement_ae_eq_of_vanishesOnCoordHyperplanesAE {E : Type*}
    [AddCommGroup E] {P : Measure Ω} {G₁ G₂ : (Fin N → ℤ) → Ω → E}
    (hG₁ : VanishesOnCoordHyperplanesAE P G₁) (hG₂ : VanishesOnCoordHyperplanesAE P G₂)
    (hinc : ∀ j : Fin N → ℤ, unitCubeIncrement G₁ j =ᵐ[P] unitCubeIncrement G₂ j) (t : Fin N → ℤ) :
    G₁ t =ᵐ[P] G₂ t := by
  let sMin : Fin N → ℤ := fun l ↦ min 0 (t l)
  let tMax : Fin N → ℤ := fun l ↦ max 0 (t l)
  have hrect : rectIncrement G₁ 0 t =ᵐ[P] rectIncrement G₂ 0 t := by
    filter_upwards [(Finset.Icc (sMin + 1) tMax).eventually_all.mpr fun j _ ↦ hinc j] with ω hω
    have hle : sMin ≤ tMax := fun _ ↦ min_le_max
    rw [rectIncrement_swap_le G₁ 0 t ω, rectIncrement_swap_le G₂ 0 t ω]
    change (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < 0).card •
        rectIncrement G₁ sMin tMax ω =
      (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin N ↦ t l < 0).card • rectIncrement G₂ sMin tMax ω
    rw [← sum_Icc_unitCubeIncrement_eq_rectIncrement G₁ hle ω,
      ← sum_Icc_unitCubeIncrement_eq_rectIncrement G₂ hle ω]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ hω j hj
  exact (hG₁.rectIncrement_zero_left_ae_eq t).symm.trans
    (hrect.trans (hG₂.rectIncrement_zero_left_ae_eq t))

/-- Right inverse identity $(\mathcal{M}_\Theta \circ \mathcal{M}_\Theta^{-1})(G) = G$ almost
surely for every $G \in \mathcal{G}_{\Theta, 0}$. -/
theorem MemClassGZero.incrementTransform_incrementTransformInv_ae_eq {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hG : MemClassGZero P Θ G) (t : Fin N → ℤ) :
    incrementTransform Θ (incrementTransformInv P Θ G) t =ᵐ[P] G t := by
  refine ae_eq_of_unitCubeIncrement_ae_eq_of_vanishesOnCoordHyperplanesAE
    ((vanishesOnCoordHyperplanes_incrementTransform Θ _).ae P) hG.vanishesOnCoordHyperplanesAE
    (fun j ↦ ?_) t
  filter_upwards [hG.memClassG.unitCubeIncrement_ae_eq_exp_neg_weightedIncrementLimit j] with ω hω
  rw [unitCubeIncrement_incrementTransform, incrementTransformInv_eq_weightedIncrementLimit, ← hω]

/-- Right inverse identity $(\mathcal{M}_\Theta \circ \mathcal{L}_\Theta \circ
\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(G) = G$ almost surely for every
$G \in \mathcal{G}_{\Theta, 0}$. -/
theorem MemClassGZero.incrementTransform_lamperti_comp_ae_eq {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hG : MemClassGZero P Θ G) (t : Fin N → ℤ) :
    incrementTransform Θ (lamperti Θ (lampertiInv Θ (incrementTransformInv P Θ G))) t =ᵐ[P] G t :=
  by rw [lamperti_lampertiInv]; exact hG.incrementTransform_incrementTransformInv_ae_eq t

/-! ### Bundled equivalences on $P$-almost-everywhere field equivalence classes -/

/-- Setoid on discrete $n$-variate fields indexed by $\mathbb{Z}^N$ identifying two fields when
they agree $P$-almost everywhere at every index $t \in \mathbb{Z}^N$. -/
def fieldAESetoid (N n : ℕ) (P : Measure Ω) :
    Setoid ((Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) where
  r X Y := ∀ t : Fin N → ℤ, X t =ᵐ[P] Y t
  iseqv := ⟨fun _ _ ↦ EventuallyEq.rfl, fun h t ↦ (h t).symm, fun h₁ h₂ t ↦ (h₁ t).trans (h₂ t)⟩

/-- Quotient type of discrete $n$-variate random fields on $\mathbb{Z}^N$ modulo $P$-almost-sure
equality at every index $t \in \mathbb{Z}^N$. -/
abbrev FieldAE {N n : ℕ} (P : Measure Ω) : Type _ :=
  Quotient (fieldAESetoid N n P)

/-- Strict stationarity lifted to $P$-almost-everywhere equivalence classes in `FieldAE P`. -/
def IsStationaryFieldAE (P : Measure Ω) : FieldAE (N := N) (n := n) P → Prop :=
  Quotient.lift (fun X ↦ IsStationaryField X P) fun _ _ h ↦
    propext ⟨fun hX ↦ hX.congr h, fun hY ↦ hY.congr fun t ↦ (h t).symm⟩

@[simp, grind =] theorem isStationaryFieldAE_mk {P : Measure Ω}
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    IsStationaryFieldAE P (⟦X⟧ : FieldAE P) ↔ IsStationaryField X P := Iff.rfl

/-- Discrete $\Theta$-self-similarity lifted to $P$-almost-everywhere equivalence classes in
`FieldAE P`. -/
def IsThetaSelfSimilarAE (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) :
    FieldAE (N := N) (n := n) P → Prop :=
  Quotient.lift (fun Y ↦ IsThetaSelfSimilar Θ Y P) fun _ _ h ↦
    propext ⟨fun hX ↦ hX.congr h, fun hY ↦ hY.congr fun t ↦ (h t).symm⟩

@[simp, grind =] theorem isThetaSelfSimilarAE_mk {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {P : Measure Ω} (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    IsThetaSelfSimilarAE Θ P (⟦Y⟧ : FieldAE P) ↔ IsThetaSelfSimilar Θ Y P := Iff.rfl

/-- Membership in $\mathcal{G}_{\Theta, 0}$ lifted to $P$-almost-everywhere equivalence classes in
`FieldAE P`. -/
def MemClassGZeroAE (P : Measure Ω) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    FieldAE (N := N) (n := n) P → Prop :=
  Quotient.lift (fun G ↦ MemClassGZero P Θ G) fun _ _ h ↦
    propext ⟨fun hG ↦ hG.congr h, fun hG' ↦ hG'.congr fun t ↦ (h t).symm⟩

@[simp, grind =] theorem memClassGZeroAE_mk {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    MemClassGZeroAE P Θ (⟦G⟧ : FieldAE P) ↔ MemClassGZero P Θ G := Iff.rfl

private theorem lamperti_congr_ae {P : Measure Ω} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {X X' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : ∀ t : Fin N → ℤ, X t =ᵐ[P] X' t)
    (t : Fin N → ℤ) : lamperti Θ X t =ᵐ[P] lamperti Θ X' t := by
  filter_upwards [h t] with ω hω; simp [hω]

private theorem lampertiInv_congr_ae {P : Measure Ω} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {Y Y' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : ∀ t : Fin N → ℤ, Y t =ᵐ[P] Y' t)
    (t : Fin N → ℤ) : lampertiInv Θ Y t =ᵐ[P] lampertiInv Θ Y' t := by
  filter_upwards [h t] with ω hω; simp [hω]

/-- Bundled Lamperti equivalence on $P$-almost-everywhere equivalence classes of stationary and
$\Theta$-self-similar fields. -/
noncomputable def lampertiAEEquiv {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (P : Measure Ω) : {X : FieldAE (N := N) (n := n) P // IsStationaryFieldAE P X} ≃
      {Y : FieldAE (N := N) (n := n) P // IsThetaSelfSimilarAE Θ P Y} where
  toFun X := ⟨Quotient.map (lamperti Θ) (fun _ _ h ↦ lamperti_congr_ae Θ h) X.1, by
    rcases X with ⟨X, hX⟩; revert hX; exact Quotient.inductionOn X fun _ hX ↦ hX.lamperti hΘ⟩
  invFun Y := ⟨Quotient.map (lampertiInv Θ) (fun _ _ h ↦ lampertiInv_congr_ae Θ h) Y.1, by
    rcases Y with ⟨Y, hY⟩; revert hY; exact Quotient.inductionOn Y fun _ hY ↦ hY.lampertiInv hΘ⟩
  left_inv := by
    rintro ⟨X, hX⟩; refine Subtype.ext ?_; revert hX
    exact Quotient.inductionOn X fun _ _ ↦ Quotient.sound fun t ↦ by simp
  right_inv := by
    rintro ⟨Y, hY⟩; refine Subtype.ext ?_; revert hY
    exact Quotient.inductionOn Y fun _ _ ↦ Quotient.sound fun t ↦ by simp

@[simp] theorem lampertiAEEquiv_apply {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (P : Measure Ω) (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (hX : IsStationaryFieldAE P (⟦X⟧ : FieldAE P)) :
    (lampertiAEEquiv hΘ P ⟨⟦X⟧, hX⟩).1 = (⟦lamperti Θ X⟧ : FieldAE P) := by rfl

@[simp] theorem lampertiAEEquiv_symm_apply {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (P : Measure Ω) (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (hY : IsThetaSelfSimilarAE Θ P (⟦Y⟧ : FieldAE P)) :
    ((lampertiAEEquiv hΘ P).symm ⟨⟦Y⟧, hY⟩).1 = (⟦lampertiInv Θ Y⟧ : FieldAE P) := by rfl

end MeasureTransforms

section ProbBijection

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}

/-- If $\Theta \in (S_+^n)^N_c$ and $Y$ is $\Theta$-self-similar on a probability space, then for
every shift $c \in \mathbb{Z}^N$, `shiftedIncrementTransform c Θ Y` belongs to $\mathcal{G}_\Theta$
and $\mathcal{M}_\Theta^{-1}$ recovers $Y$ almost surely. -/
theorem IsThetaSelfSimilar.memClassG_shiftedIncrementTransform (hΘ : IsCommPosDefTuple Θ)
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (c : Fin N → ℤ) : MemClassG P Θ (shiftedIncrementTransform c Θ Y) ∧
      ∀ t : Fin N → ℤ, incrementTransformInv P Θ (shiftedIncrementTransform c Θ Y) t =ᵐ[P] Y t :=
  hY.memClassG_of_unitCubeIncrement_eq hΘ (unitCubeIncrement_shiftedIncrementTransform c Θ Y)

/-- If $0 < N$, $\Theta \in (S_+^n)^N_c$, and $Y$ is $\Theta$-self-similar on a probability space,
then for every shift $c \in \mathbb{Z}^N$ and random vector $\xi$,
$\tilde{G}_t = (\mathrm{shiftedIncrementTransform}\ c\ \Theta\ Y)_t + \xi$ belongs to
$\mathcal{G}_\Theta$ and $\mathcal{M}_\Theta^{-1} \tilde{G} = Y$ almost surely. -/
theorem IsThetaSelfSimilar.memClassG_shiftedIncrementTransform_add_const (hN : 0 < N)
    (hΘ : IsCommPosDefTuple Θ) {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsThetaSelfSimilar Θ Y P) (c : Fin N → ℤ) (ξ : Ω → EuclideanSpace ℝ (Fin n)) :
    MemClassG P Θ (fun u ω' ↦ shiftedIncrementTransform c Θ Y u ω' + ξ ω') ∧
      ∀ t : Fin N → ℤ, incrementTransformInv P Θ
        (fun u ω' ↦ shiftedIncrementTransform c Θ Y u ω' + ξ ω') t =ᵐ[P] Y t :=
  hY.memClassG_of_unitCubeIncrement_eq hΘ
    (unitCubeIncrement_shiftedIncrementTransform_add_const hN c Θ Y ξ)

/-- If $\Theta \in (S_+^n)^N_c$ and $Y$ is $\Theta$-self-similar on a probability space, then
$\mathcal{M}_\Theta Y \in \mathcal{G}_{\Theta, 0}$. -/
theorem IsThetaSelfSimilar.memClassGZero_incrementTransform (hΘ : IsCommPosDefTuple Θ)
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P) :
    MemClassGZero P Θ (incrementTransform Θ Y) :=
  memClassGZero_iff.mpr
    ⟨(hY.memClassG_of_unitCubeIncrement_eq hΘ (unitCubeIncrement_incrementTransform Θ Y)).1,
      (vanishesOnCoordHyperplanes_incrementTransform Θ Y).ae P⟩

/-- If $G \in \mathcal{G}_\Theta$ on a probability space, then $\mathcal{M}_\Theta^{-1} G$ is
$\Theta$-self-similar. -/
theorem MemClassG.isThetaSelfSimilar_incrementTransformInv
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G) :
    IsThetaSelfSimilar Θ (incrementTransformInv P Θ G) P :=
  hG.isThetaSelfSimilar_weightedIncrementLimit

/-- Left inverse identity $(\mathcal{M}_\Theta^{-1} \circ \mathcal{M}_\Theta)(Y) = Y$ almost surely
for every $\Theta$-self-similar field $Y$ when $\Theta \in (S_+^n)^N_c$. -/
theorem IsThetaSelfSimilar.incrementTransformInv_incrementTransform_ae_eq
    (hΘ : IsCommPosDefTuple Θ) {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsThetaSelfSimilar Θ Y P) (t : Fin N → ℤ) :
    incrementTransformInv P Θ (incrementTransform Θ Y) t =ᵐ[P] Y t :=
  (hY.memClassG_of_unitCubeIncrement_eq hΘ (unitCubeIncrement_incrementTransform Θ Y)).2 t

/-- If $\Theta \in (S_+^n)^N_c$ and $X$ is strictly stationary on a probability space, then
$(\mathcal{M}_\Theta \circ \mathcal{L}_\Theta)(X) \in \mathcal{G}_{\Theta, 0}$. -/
theorem IsStationaryField.memClassGZero_incrementTransform_lamperti (hΘ : IsCommPosDefTuple Θ)
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStationaryField X P) :
    MemClassGZero P Θ (incrementTransform Θ (Papers.arxiv_2401_09909.lamperti Θ X)) :=
  (hX.lamperti hΘ).memClassGZero_incrementTransform hΘ

/-- If $G \in \mathcal{G}_\Theta$ on a probability space, then
$(\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(G)$ is strictly stationary. -/
theorem MemClassG.isStationaryField_lampertiInv_incrementTransformInv
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G) :
    IsStationaryField (lampertiInv Θ (incrementTransformInv P Θ G)) P :=
  hG.isThetaSelfSimilar_incrementTransformInv.lampertiInv hG.isCommPosDefTuple

/-- Left inverse identity $(\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1} \circ
\mathcal{M}_\Theta \circ \mathcal{L}_\Theta)(X) = X$ almost surely for stationary $X$ when
$\Theta \in (S_+^n)^N_c$. -/
theorem IsStationaryField.lampertiInv_incrementTransform_comp_ae_eq (hΘ : IsCommPosDefTuple Θ)
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStationaryField X P) (t : Fin N → ℤ) :
    lampertiInv Θ (incrementTransformInv P Θ
      (incrementTransform Θ (Papers.arxiv_2401_09909.lamperti Θ X))) t =ᵐ[P] X t := by
  filter_upwards [(hX.lamperti hΘ).incrementTransformInv_incrementTransform_ae_eq hΘ t] with ω hω
  rw [lampertiInv_apply, hω, lamperti_apply, toEuclideanLin_exp_neg_apply_exp]

end ProbBijection

section ExplicitMeasureBijection

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}

/-- One-to-one correspondence via $\mathcal{M}_\Theta$ and $\mathcal{M}_\Theta^{-1}$ between
$\Theta$-self-similar fields and fields in $\mathcal{G}_{\Theta, 0}$ when
$\Theta \in (S_+^n)^N_c$. -/
theorem incrementTransform_bijection (hΘ : IsCommPosDefTuple Θ) :
    (∀ Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsThetaSelfSimilar Θ Y P → MemClassGZero P Θ (incrementTransform Θ Y)) ∧
    (∀ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      MemClassG P Θ G → IsThetaSelfSimilar Θ (incrementTransformInv P Θ G) P) ∧
    (∀ Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsThetaSelfSimilar Θ Y P →
        ∀ t : Fin N → ℤ, incrementTransformInv P Θ (incrementTransform Θ Y) t =ᵐ[P] Y t) ∧
    (∀ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      MemClassGZero P Θ G →
        ∀ t : Fin N → ℤ, incrementTransform Θ (incrementTransformInv P Θ G) t =ᵐ[P] G t) :=
  ⟨fun _ hY ↦ hY.memClassGZero_incrementTransform hΘ,
   fun _ hG ↦ hG.isThetaSelfSimilar_incrementTransformInv,
   fun _ hY ↦ hY.incrementTransformInv_incrementTransform_ae_eq hΘ,
   fun _ hG ↦ hG.incrementTransform_incrementTransformInv_ae_eq⟩

/-- Composite bijection $\mathcal{M}_\Theta \circ \mathcal{L}_\Theta$ between strictly stationary
fields and fields in $\mathcal{G}_{\Theta, 0}$ when $\Theta \in (S_+^n)^N_c$. -/
theorem stationary_classGZero_bijection (hΘ : IsCommPosDefTuple Θ) :
    (∀ X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsStationaryField X P → MemClassGZero P Θ (incrementTransform Θ (lamperti Θ X))) ∧
    (∀ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      MemClassG P Θ G → IsStationaryField (lampertiInv Θ (incrementTransformInv P Θ G)) P) ∧
    (∀ X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsStationaryField X P → ∀ t : Fin N → ℤ,
        lampertiInv Θ
          (incrementTransformInv P Θ (incrementTransform Θ (lamperti Θ X))) t =ᵐ[P] X t) ∧
    (∀ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      MemClassGZero P Θ G → ∀ t : Fin N → ℤ,
        incrementTransform Θ
          (lamperti Θ (lampertiInv Θ (incrementTransformInv P Θ G))) t =ᵐ[P] G t) :=
  ⟨fun _ hX ↦ hX.memClassGZero_incrementTransform_lamperti hΘ,
   fun _ hG ↦ hG.isStationaryField_lampertiInv_incrementTransformInv,
   fun _ hX ↦ hX.lampertiInv_incrementTransform_comp_ae_eq hΘ,
   fun _ hG ↦ hG.incrementTransform_lamperti_comp_ae_eq⟩

/-- Bundled $\mathcal{M}_\Theta$ equivalence on $P$-almost-everywhere equivalence classes between
$\Theta$-self-similar fields and fields in $\mathcal{G}_{\Theta, 0}$. -/
noncomputable def incrementTransformAEEquiv (hΘ : IsCommPosDefTuple Θ) :
    {Y : FieldAE (N := N) (n := n) P // IsThetaSelfSimilarAE Θ P Y} ≃
      {G : FieldAE (N := N) (n := n) P // MemClassGZeroAE P Θ G} where
  toFun Y := ⟨Quotient.map (incrementTransform Θ) (fun _ _ h ↦ incrementTransform_congr Θ h) Y.1, by
    rcases Y with ⟨Y, hY⟩; revert hY
    exact Quotient.inductionOn Y fun _ hY ↦ hY.memClassGZero_incrementTransform hΘ⟩
  invFun G := ⟨Quotient.map (incrementTransformInv P Θ)
      (fun _ _ h ↦ incrementTransformInv_congr Θ h) G.1, by
    rcases G with ⟨G, hG⟩; revert hG
    exact Quotient.inductionOn G fun G₀ hG₀ ↦
      (memClassGZeroAE_mk G₀ |>.mp hG₀).memClassG.isThetaSelfSimilar_incrementTransformInv⟩
  left_inv := by
    rintro ⟨Y, hY⟩; refine Subtype.ext ?_; revert hY
    exact Quotient.inductionOn Y fun Y₀ hY₀ ↦ Quotient.sound
      ((isThetaSelfSimilarAE_mk Y₀ |>.mp hY₀).incrementTransformInv_incrementTransform_ae_eq hΘ)
  right_inv := by
    rintro ⟨G, hG⟩; refine Subtype.ext ?_; revert hG
    exact Quotient.inductionOn G fun G₀ hG₀ ↦ Quotient.sound
      (memClassGZeroAE_mk G₀ |>.mp hG₀).incrementTransform_incrementTransformInv_ae_eq

@[simp] theorem incrementTransformAEEquiv_apply (hΘ : IsCommPosDefTuple Θ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (hY : IsThetaSelfSimilarAE Θ P (⟦Y⟧ : FieldAE P)) :
    (incrementTransformAEEquiv P hΘ ⟨⟦Y⟧, hY⟩).1 = (⟦incrementTransform Θ Y⟧ : FieldAE P) := by rfl

@[simp] theorem incrementTransformAEEquiv_symm_apply (hΘ : IsCommPosDefTuple Θ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (hG : MemClassGZeroAE P Θ (⟦G⟧ : FieldAE P)) :
    ((incrementTransformAEEquiv P hΘ).symm ⟨⟦G⟧, hG⟩).1 =
      (⟦incrementTransformInv P Θ G⟧ : FieldAE P) := by rfl

/-- Bundled composite equivalence $\mathcal{M}_\Theta \circ \mathcal{L}_\Theta$ on
$P$-almost-everywhere equivalence classes between strictly stationary fields and
$\mathcal{G}_{\Theta, 0}$. -/
noncomputable def stationaryClassGZeroAEEquiv (hΘ : IsCommPosDefTuple Θ) :
    {X : FieldAE (N := N) (n := n) P // IsStationaryFieldAE P X} ≃
      {G : FieldAE (N := N) (n := n) P // MemClassGZeroAE P Θ G} :=
  (lampertiAEEquiv hΘ P).trans (incrementTransformAEEquiv P hΘ)

theorem stationaryClassGZeroAEEquiv_eq_trans (hΘ : IsCommPosDefTuple Θ) :
    stationaryClassGZeroAEEquiv P hΘ =
      (lampertiAEEquiv hΘ P).trans (incrementTransformAEEquiv P hΘ) := by rfl

@[simp] theorem stationaryClassGZeroAEEquiv_apply (hΘ : IsCommPosDefTuple Θ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (hX : IsStationaryFieldAE P (⟦X⟧ : FieldAE P)) :
    (stationaryClassGZeroAEEquiv P hΘ ⟨⟦X⟧, hX⟩).1 =
      (⟦incrementTransform Θ (lamperti Θ X)⟧ : FieldAE P) := by rfl

@[simp] theorem stationaryClassGZeroAEEquiv_symm_apply (hΘ : IsCommPosDefTuple Θ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (hG : MemClassGZeroAE P Θ (⟦G⟧ : FieldAE P)) :
    ((stationaryClassGZeroAEEquiv P hΘ).symm ⟨⟦G⟧, hG⟩).1 =
      (⟦lampertiInv Θ (incrementTransformInv P Θ G)⟧ : FieldAE P) := by rfl

/-- General predicate bijection: for any predicate `Pred` that determines fields up to $P$-a.e.
equality from their unit-cube increments and any modified operator `M_op` mapping
$\Theta$-self-similar fields into $\mathcal{G}_{\Theta, \mathrm{Pred}}$ with
$\Delta_t (M_{\mathrm{op}} Y) = e^{-t \ast \Theta} \Delta_t Y$ $P$-a.e., `M_op` and
`incrementTransformInv P Θ` form mutual $P$-a.e. inverses between $\Theta$-self-similar fields and
$\mathcal{G}_{\Theta, \mathrm{Pred}}$. -/
theorem incrementTransform_bijection_of_predicate (hΘ : IsCommPosDefTuple Θ)
    (Pred : ((Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) → Prop)
    (M_op : ((Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) →
      (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (hPred_unique : ∀ G₁ G₂ : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n), Pred G₁ → Pred G₂ →
      (∀ j : Fin N → ℤ, unitCubeIncrement G₁ j =ᵐ[P] unitCubeIncrement G₂ j) →
      ∀ t : Fin N → ℤ, G₁ t =ᵐ[P] G₂ t)
    (hM_op : ∀ Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsThetaSelfSimilar Θ Y P → Pred (M_op Y) ∧
        ∀ t : Fin N → ℤ, unitCubeIncrement (M_op Y) t =ᵐ[P]
          fun ω ↦ (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin
            (unitCubeIncrement Y t ω)) :
    (∀ Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsThetaSelfSimilar Θ Y P → MemClassG P Θ (M_op Y) ∧ Pred (M_op Y)) ∧
    (∀ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      MemClassG P Θ G → IsThetaSelfSimilar Θ (incrementTransformInv P Θ G) P) ∧
    (∀ Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsThetaSelfSimilar Θ Y P →
        ∀ t : Fin N → ℤ, incrementTransformInv P Θ (M_op Y) t =ᵐ[P] Y t) ∧
    (∀ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      MemClassG P Θ G ∧ Pred G →
        ∀ t : Fin N → ℤ, M_op (incrementTransformInv P Θ G) t =ᵐ[P] G t) := by
  refine ⟨fun Y hY ↦ ⟨(hY.memClassG_of_unitCubeIncrement_ae_eq hΘ (hM_op Y hY).2).1,
      (hM_op Y hY).1⟩,
    fun G hG ↦ hG.isThetaSelfSimilar_incrementTransformInv,
    fun Y hY t ↦ (hY.memClassG_of_unitCubeIncrement_ae_eq hΘ (hM_op Y hY).2).2 t,
    fun G ⟨hG, hPG⟩ t ↦ ?_⟩
  obtain ⟨hPM, hincM⟩ := hM_op (incrementTransformInv P Θ G)
    hG.isThetaSelfSimilar_incrementTransformInv
  exact hPred_unique _ G hPM hPG
    (fun j ↦ (hincM j).trans (hG.unitCubeIncrement_ae_eq_exp_neg_weightedIncrementLimit j).symm) t

end ExplicitMeasureBijection

end Papers.arxiv_2401_09909
