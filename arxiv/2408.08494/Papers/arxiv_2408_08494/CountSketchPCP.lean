module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.PCPCore

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed

/-!
# CountSketch Projection-Cost Preserving Sketch (`arXiv:2408.08494`, Lemma 3.5(2))

This module formalizes item 2 of Lemma 3.5 (`lem:pcps`, [CEM+15, MM20]) of Li–Lin–Woodruff
(`arXiv:2408.08494`): a CountSketch matrix `S ∈ ℝ^{m × n}` with `m = O(k^2 / (ε^2 δ))` rows
(each column having a single uniformly random `± 1` entry in a uniformly random row) is an
`(ε, 0, k)`-column PCP of any fixed `A ∈ ℝ^{n × d}` with probability at least `1 - δ`.

## Main definitions

* `Papers.arxiv_2408_08494.csSign`: maps a sign bit `Bool` to `± 1 : ℝ`.
* `Papers.arxiv_2408_08494.countSketchMatrix`: builds the `m × n` CountSketch matrix from a
  column hash-and-sign assignment `ω : Fin n → Fin m × Bool`.
* `Papers.arxiv_2408_08494.countSketchMeasure`: law of the `m × n` CountSketch matrix.

## Main results

* `Papers.arxiv_2408_08494.countSketch_isColumnPCP_explicit`: explicit-constant form of
  Lemma 3.5(2) with `m ≥ 1024 * k^2 / (ε^2 * δ)`.
* `Papers.arxiv_2408_08494.countSketch_isColumnPCP`: Lemma 3.5(2).
-/

public section

namespace Papers.arxiv_2408_08494

open MeasureTheory ProbabilityTheory Real Matrix Matrix.OrderedSVD
open scoped ENNReal NNReal BigOperators

/-- Sign bit interpretation `true ↦ 1`, `false ↦ -1`. -/
@[expose] def csSign (b : Bool) : ℝ := if b then 1 else -1

/-- `csSign true = 1`. -/
@[simp] theorem csSign_true : csSign true = 1 := rfl

/-- `csSign false = -1`. -/
@[simp] theorem csSign_false : csSign false = -1 := rfl

/-- Product of `csSign b` with itself equals `1`. -/
theorem csSign_mul_self (b : Bool) : csSign b * csSign b = 1 := by
  cases b <;> simp [csSign]

/-- Square of `csSign b` equals `1`. -/
theorem csSign_sq (b : Bool) : csSign b ^ 2 = 1 := by
  cases b <;> simp [csSign]

/-- Negating the sign bit negates `csSign`. -/
theorem csSign_not (b : Bool) : csSign (!b) = -csSign b := by
  cases b <;> simp [csSign]

/-- Absolute value of `csSign b` is `1`. -/
theorem abs_csSign (b : Bool) : |csSign b| = 1 := by
  cases b <;> simp [csSign]

/-- The `m × n` CountSketch matrix associated to column buckets and signs
`ω : Fin n → Fin m × Bool`: column `i` has `csSign (ω i).2` in row `(ω i).1` and `0` elsewhere. -/
@[expose] def countSketchMatrix (m n : ℕ) (ω : Fin n → Fin m × Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r i ↦ if (ω i).1 = r then csSign (ω i).2 else 0

/-- Entrywise formula for `countSketchMatrix`. -/
theorem countSketchMatrix_apply (m n : ℕ) (ω : Fin n → Fin m × Bool) (r : Fin m) (i : Fin n) :
    countSketchMatrix m n ω r i = if (ω i).1 = r then csSign (ω i).2 else 0 := rfl

/-- Law of the `m × n` CountSketch matrix (`Measure.dirac 0` in the degenerate `m = 0` case). -/
@[expose] noncomputable def countSketchMeasure (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  if 0 < m then
    (((Fintype.card (Fin n → Fin m × Bool) : ℝ≥0∞)⁻¹ •
      (Measure.count : Measure (Fin n → Fin m × Bool)))).map (countSketchMatrix m n)
  else
    Measure.dirac 0

/-- Pushforward characterization of `countSketchMeasure` when `0 < m`. -/
theorem countSketchMeasure_eq_map {m n : ℕ} (hm : 0 < m) :
    countSketchMeasure m n =
      (((Fintype.card (Fin n → Fin m × Bool) : ℝ≥0∞)⁻¹ •
        (Measure.count : Measure (Fin n → Fin m × Bool)))).map (countSketchMatrix m n) := by
  simp [countSketchMeasure, hm]

private theorem measurable_countSketchMatrix (m n : ℕ) : Measurable (countSketchMatrix m n) :=
  measurable_of_finite _

private lemma isProbabilityMeasure_uniformCount {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    IsProbabilityMeasure ((Fintype.card α : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)) := by
  constructor
  rw [smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset' MeasurableSet.of_discrete, Finset.card_univ]
  have h0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)

instance isProbabilityMeasure_countSketchMeasure (m n : ℕ) :
    IsProbabilityMeasure (countSketchMeasure m n) := by
  unfold countSketchMeasure
  split_ifs with h
  · have : Nonempty (Fin n → Fin m × Bool) := ⟨fun _ ↦ (⟨0, h⟩, true)⟩
    have := isProbabilityMeasure_uniformCount (α := Fin n → Fin m × Bool)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_countSketchMatrix m n).aemeasurable).mpr inferInstance
  · infer_instance

/-- Off-diagonal entry of `S(ω)ᵀ * S(ω) - 1` for a CountSketch matrix `S(ω)`. -/
private lemma countSketchMatrix_gram_sub_one {m n : ℕ} (ω : Fin n → Fin m × Bool) (i j : Fin n) :
    ((countSketchMatrix m n ω)ᵀ * countSketchMatrix m n ω - (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
      if i ≠ j ∧ (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 else 0 := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    countSketchMatrix, Matrix.of_apply]
  have hsum : ∑ r : Fin m, (if (ω i).1 = r then csSign (ω i).2 else 0) *
      (if (ω j).1 = r then csSign (ω j).2 else 0) =
      if (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 else 0 := by
    rw [Finset.sum_eq_single (ω i).1]
    · by_cases h : (ω i).1 = (ω j).1
      · simp [h]
      · have h' : (ω j).1 ≠ (ω i).1 := Ne.symm h
        simp [h, h']
    · intro r _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    have hsq : csSign (ω i).2 * csSign (ω i).2 = 1 := by rw [← sq, csSign_sq]
    simp [hsq]
  · simp [hij]

/-- Universal second-moment bound for off-diagonal CountSketch bilinear forms:
for any `C : Fin n → Fin n → ℝ` and `0 < m`,
`E_ω [ (∑_{i ≠ j} 1_{h(i) = h(j)} σ(i) σ(j) C(i, j))^2 ] ≤ (2 / m) ∑_{i, j} C(i, j)^2`. -/
private theorem countSketch_offdiag_sum_sq {m n : ℕ} (hm : 0 < m) (C : Fin n → Fin n → ℝ) :
    (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
      ∑ ω : Fin n → Fin m × Bool,
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 * C i j else 0) ^ 2 ≤
      (2 / (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, C i j ^ 2 := by
  have : NeZero m := ⟨by omega⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin m × Bool) : ℝ) := by
    have : Nonempty (Fin n → Fin m × Bool) := ⟨fun _ ↦ (⟨0, hm⟩, true)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  -- Auxiliary: flipping sign at index `x` cancels any odd-degree term in `σ(x)`.
  have hflip_zero : ∀ (i j i' j' : Fin n), i ≠ j → i' ≠ j' →
      ¬ ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) →
      ∑ ω : Fin n → Fin m × Bool,
        (if (ω i).1 = (ω j).1 ∧ (ω i').1 = (ω j').1 then
          csSign (ω i).2 * csSign (ω j).2 * csSign (ω i').2 * csSign (ω j').2 else 0) = 0 := by
    intro i j i' j' hij hi'j' hnot
    -- Find an index `x` appearing exactly once among `(i, j, i', j')`.
    have hex_uniq : ∃ x : Fin n,
        (x = i ∧ x ≠ j ∧ x ≠ i' ∧ x ≠ j') ∨
        (x ≠ i ∧ x = j ∧ x ≠ i' ∧ x ≠ j') ∨
        (x ≠ i ∧ x ≠ j ∧ x = i' ∧ x ≠ j') ∨
        (x ≠ i ∧ x ≠ j ∧ x ≠ i' ∧ x = j') := by
      by_cases h1 : i ≠ i' ∧ i ≠ j'
      · exact ⟨i, Or.inl ⟨rfl, hij, h1.1, h1.2⟩⟩
      · by_cases h2 : j ≠ i' ∧ j ≠ j'
        · exact ⟨j, Or.inr (Or.inl ⟨hij.symm, rfl, h2.1, h2.2⟩)⟩
        · exfalso
          simp only [not_and_or, not_not] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hij rfl
          · exact hnot (Or.inl ⟨rfl, rfl⟩)
          · exact hnot (Or.inr ⟨rfl, rfl⟩)
          · exact hij rfl
    obtain ⟨x, hx⟩ := hex_uniq
    let f : (Fin n → Fin m × Bool) → ℝ := fun ω ↦
      if (ω i).1 = (ω j).1 ∧ (ω i').1 = (ω j').1 then
        csSign (ω i).2 * csSign (ω j).2 * csSign (ω i').2 * csSign (ω j').2 else 0
    let flip : (Fin n → Fin m × Bool) → (Fin n → Fin m × Bool) :=
      fun ω ↦ Function.update ω x ((ω x).1, !(ω x).2)
    have hflip_inv : Function.Involutive flip := by
      intro ω; ext a
      · by_cases ha : a = x
        · subst ha; simp [flip]
        · simp [flip, ha]
      · by_cases ha : a = x
        · subst ha; simp [flip]
        · simp [flip, ha]
    have hflip_neg : ∀ ω, f (flip ω) = -f ω := by
      intro ω
      have h1 : ∀ a : Fin n, (flip ω a).1 = (ω a).1 := fun a ↦ by
        by_cases ha : a = x
        · subst ha; simp [flip]
        · simp [flip, ha]
      have h2 : ∀ a : Fin n, csSign (flip ω a).2 =
          if a = x then -csSign (ω a).2 else csSign (ω a).2 := fun a ↦ by
        by_cases ha : a = x
        · subst ha; simp [flip, csSign_not]
        · simp [flip, ha]
      dsimp [f]
      rw [h1 i, h1 j, h1 i', h1 j']
      split_ifs with hcond
      · rw [h2 i, h2 j, h2 i', h2 j']
        rcases hx with ⟨rfl, hne1, hne2, hne3⟩ | ⟨hne1, rfl, hne2, hne3⟩ |
          ⟨hne1, hne2, rfl, hne3⟩ | ⟨hne1, hne2, hne3, rfl⟩
        · simp [hne1.symm, hne2.symm, hne3.symm]
        · simp [hne1.symm, hne2.symm, hne3.symm]
        · simp [hne1.symm, hne2.symm, hne3.symm]
        · simp [hne1.symm, hne2.symm, hne3.symm]
      · simp
    have hsum_eq : ∑ ω, f (flip ω) = ∑ ω, f ω :=
      Fintype.sum_equiv hflip_inv.toPerm _ _ fun _ ↦ rfl
    have hsum_neg : ∑ ω, f (flip ω) = -∑ ω, f ω := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith
  -- Auxiliary: for `i ≠ j`, exactly `|Ω| / m` assignments satisfy `(ω i).1 = (ω j).1`.
  have hcoll_card : ∀ i j : Fin n, i ≠ j →
      (∑ ω : Fin n → Fin m × Bool, if (ω i).1 = (ω j).1 then (1 : ℝ) else 0) =
        (Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ) := by
    intro i j hij
    let S_eq : Finset (Fin n → Fin m × Bool) := Finset.univ.filter fun ω ↦ (ω i).1 = (ω j).1
    have hsum_card : (∑ ω : Fin n → Fin m × Bool, if (ω i).1 = (ω j).1 then (1 : ℝ) else 0) =
        (S_eq.card : ℝ) := by
      simp [S_eq]
    rw [hsum_card]
    let e : (Fin n → Fin m × Bool) ≃ Fin m × { ω : Fin n → Fin m × Bool // (ω i).1 = (ω j).1 } :=
      { toFun := fun ω ↦ ((ω i).1 - (ω j).1,
          ⟨Function.update ω i ((ω j).1, (ω i).2), by simp [hij.symm]⟩)
        invFun := fun p ↦ Function.update p.2.1 i ((p.2.1 j).1 + p.1, (p.2.1 i).2)
        left_inv := fun ω ↦ by
          ext a
          · by_cases ha : a = i
            · subst ha; simp [hij.symm]
            · simp [ha]
          · by_cases ha : a = i
            · subst ha; simp
            · simp [ha]
        right_inv := fun ⟨d, ⟨ω, hω⟩⟩ ↦ by
          refine Prod.ext ?_ (Subtype.ext ?_)
          · simp [hij.symm]
          · ext a
            · by_cases ha : a = i
              · subst ha; simp [hij.symm, hω]
              · simp [ha]
            · by_cases ha : a = i
              · subst ha; simp
              · simp [ha] }
    have hcard_eq : Fintype.card (Fin n → Fin m × Bool) = m * S_eq.card := by
      have h1 := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_fin] at h1
      have h2 : Fintype.card { ω : Fin n → Fin m × Bool // (ω i).1 = (ω j).1 } = S_eq.card := by
        rw [← Fintype.card_coe S_eq]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun ω ↦ by simp [S_eq])
      rw [h2] at h1
      exact h1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [eq_div_iff hm_pos.ne']
    have hcr : (Fintype.card (Fin n → Fin m × Bool) : ℝ) = (m : ℝ) * (S_eq.card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  -- Expand the square and evaluate the average over `ω`.
  let term : (Fin n → Fin m × Bool) → Fin n → Fin n → ℝ := fun ω i j ↦
    if i ≠ j ∧ (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 * C i j else 0
  have hexpand : ∑ ω : Fin n → Fin m × Bool, (∑ i : Fin n, ∑ j : Fin n, term ω i j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
        ∑ ω : Fin n → Fin m × Bool, term ω i j * term ω i' j' := by
    have hsq : ∀ ω, (∑ i : Fin n, ∑ j : Fin n, term ω i j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n, term ω i j * term ω i' j' := by
      intro ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
  have hinner : ∀ i j : Fin n,
      (∑ i' : Fin n, ∑ j' : Fin n, ∑ ω : Fin n → Fin m × Bool, term ω i j * term ω i' j') =
        if i ≠ j then
          ((Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)) * (C i j ^ 2 + C i j * C j i)
        else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦
        Finset.sum_eq_zero fun ω _ ↦ by simp [term]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have hterm_eq : ∀ i' j' : Fin n,
          (∑ ω : Fin n → Fin m × Bool, term ω i j * term ω i' j') =
            if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then
              ((Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)) * (C i j * C i' j')
            else 0 := by
        intro i' j'
        by_cases hpair : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)
        · simp only [hpair, ↓reduceIte]
          have hpt : ∀ ω : Fin n → Fin m × Bool, term ω i j * term ω i' j' =
              (if (ω i).1 = (ω j).1 then (1 : ℝ) else 0) * (C i j * C i' j') := by
            intro ω
            dsimp [term]
            rcases hpair with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
            · rw [hi', hj']
              by_cases hcol : (ω i).1 = (ω j).1
              · simp only [hcol, ↓reduceIte, one_mul]
                split_ifs with hc1
                · have h1 : csSign (ω i).2 * csSign (ω j).2 * C i j *
                      (csSign (ω i).2 * csSign (ω j).2 * C i j) =
                      (csSign (ω i).2 ^ 2) * (csSign (ω j).2 ^ 2) * (C i j * C i j) := by ring
                  rw [h1, csSign_sq, csSign_sq, one_mul, one_mul]
                · exact (hc1 ⟨hij, trivial⟩).elim
              · simp only [hcol, and_false, ↓reduceIte, mul_zero, zero_mul]
            · rw [hi', hj']
              by_cases hcol : (ω i).1 = (ω j).1
              · simp only [hcol, ↓reduceIte, one_mul]
                split_ifs with hc1 hc2
                · have h1 : csSign (ω i).2 * csSign (ω j).2 * C i j *
                      (csSign (ω j).2 * csSign (ω i).2 * C j i) =
                      (csSign (ω i).2 ^ 2) * (csSign (ω j).2 ^ 2) * (C i j * C j i) := by ring
                  rw [h1, csSign_sq, csSign_sq, one_mul, one_mul]
                · exact (hc2 ⟨Ne.symm hij, trivial⟩).elim
                · exact (hc1 ⟨hij, trivial⟩).elim
                · exact (hc1 ⟨hij, trivial⟩).elim
              · have hcol' : (ω j).1 ≠ (ω i).1 := Ne.symm hcol
                simp only [hcol, hcol', and_false, ↓reduceIte, mul_zero, zero_mul]
          simp_rw [hpt, ← Finset.sum_mul, hcoll_card i j hij]
        · simp only [hpair, ↓reduceIte]
          by_cases hi'j' : i' = j'
          · subst hi'j'; exact Finset.sum_eq_zero fun ω _ ↦ by simp [term]
          · have hfac : (∑ ω : Fin n → Fin m × Bool, term ω i j * term ω i' j') =
                (∑ ω : Fin n → Fin m × Bool,
                  if (ω i).1 = (ω j).1 ∧ (ω i').1 = (ω j').1 then
                    csSign (ω i).2 * csSign (ω j).2 * csSign (ω i').2 * csSign (ω j').2 else 0) *
                  (C i j * C i' j') := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              dsimp [term]
              by_cases h1 : (ω i).1 = (ω j).1 <;> by_cases h2 : (ω i').1 = (ω j').1
              · simp only [hij, hi'j', not_false_eq_true, h1, h2, and_self, ↓reduceIte]; ring
              · simp [hij, hi'j', h1, h2]
              · simp [hij, hi'j', h1, h2]
              · simp [hij, hi'j', h1, h2]
            rw [hfac, hflip_zero i j i' j' hij hi'j' hpair, zero_mul]
      simp_rw [hterm_eq]
      have hpair_sum : ∑ i' : Fin n, ∑ j' : Fin n,
          (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then
            ((Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)) * (C i j * C i' j')
          else 0) =
          ((Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)) * (C i j * C i j) +
          ((Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)) * (C i j * C j i) := by
        let fac : ℝ := (Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)
        have houter : ∀ i' : Fin n,
            (∑ j' : Fin n, if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then
              fac * (C i j * C i' j')
            else 0) =
            if i' = i then fac * (C i j * C i j)
            else if i' = j then fac * (C i j * C j i)
            else 0 := by
          intro i'
          by_cases h1 : i' = i
          · subst h1
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hne; simp [hne, hij]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · by_cases h2 : i' = j
            · subst h2
              simp only [h1, ↓reduceIte]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j' _ hne; simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · simp only [h1, h2, ↓reduceIte]
              refine Finset.sum_eq_zero fun j' _ ↦ ?_
              split_ifs with h
              · rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> exact h'.elim
              · rfl
        change (∑ i' : Fin n, ∑ j' : Fin n,
            if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then fac * (C i j * C i' j') else 0) =
            fac * (C i j * C i j) + fac * (C i j * C j i)
        simp_rw [houter]
        calc ∑ i' : Fin n,
              (if i' = i then fac * (C i j * C i j)
               else if i' = j then fac * (C i j * C j i)
               else 0)
            = ∑ i' : Fin n,
              ((if i' = i then fac * (C i j * C i j) else 0) +
               (if i' = j then fac * (C i j * C j i) else 0)) := by
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              by_cases h1 : i' = i
              · subst h1; simp [hij]
              · by_cases h2 : i' = j
                · subst h2; simp [h1]
                · simp [h1, h2]
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
      rw [hpair_sum]; ring
  have havg : (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
      ∑ ω : Fin n → Fin m × Bool, (∑ i : Fin n, ∑ j : Fin n, term ω i j) ^ 2 =
      (m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then C i j ^ 2 + C i j * C j i else 0 := by
    rw [hexpand]
    simp_rw [hinner]
    have hpull : ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ j then
          ((Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)) * (C i j ^ 2 + C i j * C j i)
        else 0) =
        ((Fintype.card (Fin n → Fin m × Bool) : ℝ) / (m : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then C i j ^ 2 + C i j * C j i else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hpull, ← mul_assoc, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  change (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
      ∑ ω : Fin n → Fin m × Bool, (∑ i : Fin n, ∑ j : Fin n, term ω i j) ^ 2 ≤ _
  rw [havg]
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then C i j ^ 2 + C i j * C j i else 0) ≤
      2 * ∑ i : Fin n, ∑ j : Fin n, C i j ^ 2 := by
    have hpt : ∀ i j : Fin n,
        (if i ≠ j then C i j ^ 2 + C i j * C j i else 0) ≤
          (3 / 2 : ℝ) * C i j ^ 2 + (1 / 2 : ℝ) * C j i ^ 2 := by
      intro i j
      split_ifs
      · nlinarith [sq_nonneg (C i j - C j i)]
      · positivity
    calc ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then C i j ^ 2 + C i j * C j i else 0)
        ≤ ∑ i : Fin n, ∑ j : Fin n, ((3 / 2 : ℝ) * C i j ^ 2 + (1 / 2 : ℝ) * C j i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (3 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, C i j ^ 2) +
          (1 / 2 : ℝ) * (∑ j : Fin n, ∑ i : Fin n, C j i ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
      _ = 2 * ∑ i : Fin n, ∑ j : Fin n, C i j ^ 2 := by ring
  calc (m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then C i j ^ 2 + C i j * C j i else 0)
      ≤ (m : ℝ)⁻¹ * (2 * ∑ i : Fin n, ∑ j : Fin n, C i j ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 / (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, C i j ^ 2 := by ring

/-- CountSketch second-moment approximate matrix multiplication bound:
`E_ω [‖Xᵀ (S(ω)ᵀ S(ω) - 1) Y‖_F^2] ≤ (2 / m) ‖X‖_F^2 ‖Y‖_F^2`. -/
private theorem countSketch_amm_second_moment {m n a b : ℕ} (hm : 0 < m)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
      ∑ ω : Fin n → Fin m × Bool,
        ‖Xᵀ * ((countSketchMatrix m n ω)ᵀ * countSketchMatrix m n ω -
          (1 : Matrix (Fin n) (Fin n) ℝ)) * Y‖ ^ 2 ≤
      (2 / (m : ℝ)) * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hentry : ∀ (ω : Fin n → Fin m × Bool) (u : Fin a) (v : Fin b),
      (Xᵀ * ((countSketchMatrix m n ω)ᵀ * countSketchMatrix m n ω -
        (1 : Matrix (Fin n) (Fin n) ℝ)) * Y) u v =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ (ω i).1 = (ω j).1 then
            csSign (ω i).2 * csSign (ω j).2 * (X i u * Y j v)
          else 0 := by
    intro ω u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, countSketchMatrix_gram_sub_one]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hsum_uv : ∑ ω : Fin n → Fin m × Bool,
      ‖Xᵀ * ((countSketchMatrix m n ω)ᵀ * countSketchMatrix m n ω -
        (1 : Matrix (Fin n) (Fin n) ℝ)) * Y‖ ^ 2 =
      ∑ u : Fin a, ∑ v : Fin b, ∑ ω : Fin n → Fin m × Bool,
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ (ω i).1 = (ω j).1 then
            csSign (ω i).2 * csSign (ω j).2 * (X i u * Y j v)
          else 0) ^ 2 := by
    simp_rw [frobenius_norm_sq_eq_sum_sq, hentry]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  rw [hsum_uv, Finset.mul_sum]
  calc ∑ u : Fin a, (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
          ∑ v : Fin b, ∑ ω : Fin n → Fin m × Bool,
            (∑ i : Fin n, ∑ j : Fin n,
              if i ≠ j ∧ (ω i).1 = (ω j).1 then
                csSign (ω i).2 * csSign (ω j).2 * (X i u * Y j v)
              else 0) ^ 2
      = ∑ u : Fin a, ∑ v : Fin b, (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
          ∑ ω : Fin n → Fin m × Bool,
            (∑ i : Fin n, ∑ j : Fin n,
              if i ≠ j ∧ (ω i).1 = (ω j).1 then
                csSign (ω i).2 * csSign (ω j).2 * (X i u * Y j v)
              else 0) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ u : Fin a, ∑ v : Fin b,
          (2 / (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, (X i u * Y j v) ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
          countSketch_offdiag_sum_sq hm (fun i j ↦ X i u * Y j v)
    _ = (2 / (m : ℝ)) * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq X, frobenius_norm_sq_eq_sum_sq Y, mul_assoc]
        simp_rw [← Finset.mul_sum]
        congr 1
        have hfac : ∀ u v, ∑ i : Fin n, ∑ j : Fin n, (X i u * Y j v) ^ 2 =
            (∑ i : Fin n, X i u ^ 2) * (∑ j : Fin n, Y j v ^ 2) := fun u v ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [Finset.sum_comm (f := fun i u ↦ X i u ^ 2),
          Finset.sum_comm (f := fun j v ↦ Y j v ^ 2)]

/-- CountSketch second-moment tail-Frobenius bound:
`E_ω [(‖S(ω) A_T‖_F^2 - ‖A_T‖_F^2)^2] ≤ (2 / m) ‖A_T A_Tᵀ‖_F^2`. -/
private theorem countSketch_tailFrob_second_moment {m n d : ℕ} (hm : 0 < m)
    (A_T : Matrix (Fin n) (Fin d) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
      ∑ ω : Fin n → Fin m × Bool,
        (‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2) ^ 2 ≤
      (2 / (m : ℝ)) * ‖A_T * A_Tᵀ‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hdiff : ∀ ω : Fin n → Fin m × Bool,
      ‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ (ω i).1 = (ω j).1 then
            csSign (ω i).2 * csSign (ω j).2 * (A_T * A_Tᵀ) i j
          else 0 := by
    intro ω
    have h1 : ‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2 =
        (A_Tᵀ * ((countSketchMatrix m n ω)ᵀ * countSketchMatrix m n ω -
          (1 : Matrix (Fin n) (Fin n) ℝ)) * A_T).trace := by
      have hSA : ‖countSketchMatrix m n ω * A_T‖ ^ 2 =
          (A_Tᵀ * ((countSketchMatrix m n ω)ᵀ * countSketchMatrix m n ω) * A_T).trace := by
        rw [frobenius_norm_sq_eq_sum_sq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hsq : ∑ r : Fin m, (∑ i : Fin n, countSketchMatrix m n ω r i * A_T i c) ^ 2 =
            ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
              countSketchMatrix m n ω r i * A_T i c * (countSketchMatrix m n ω r j * A_T j c) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        rw [hsq]
        symm
        calc ∑ j : Fin n, (∑ i : Fin n, A_T i c * ∑ r : Fin m,
                countSketchMatrix m n ω r i * countSketchMatrix m n ω r j) * A_T j c
            = ∑ j : Fin n, ∑ i : Fin n, ∑ r : Fin m,
                countSketchMatrix m n ω r i * A_T i c *
                  (countSketchMatrix m n ω r j * A_T j c) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m,
                countSketchMatrix m n ω r i * A_T i c * (countSketchMatrix m n ω r j * A_T j c) :=
              Finset.sum_comm
          _ = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n,
                countSketchMatrix m n ω r i * A_T i c * (countSketchMatrix m n ω r j * A_T j c) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
                countSketchMatrix m n ω r i * A_T i c * (countSketchMatrix m n ω r j * A_T j c) :=
              Finset.sum_comm
      have hA : ‖A_T‖ ^ 2 = (A_Tᵀ * A_T).trace := by
        rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
      rw [hSA, hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      countSketchMatrix_gram_sub_one]
    have hstep : ∑ c : Fin d, ∑ j : Fin n,
        (∑ i : Fin n, A_T i c *
          (if i ≠ j ∧ (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 else 0)) * A_T j c =
        ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j ∧ (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 else 0) *
            ∑ c : Fin d, A_T i c * A_T j c := by
      have hcomm1 : ∑ c : Fin d, ∑ j : Fin n,
          (∑ i : Fin n, A_T i c *
            (if i ≠ j ∧ (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 else 0)) * A_T j c =
          ∑ c : Fin d, ∑ i : Fin n, ∑ j : Fin n,
            (if i ≠ j ∧ (ω i).1 = (ω j).1 then csSign (ω i).2 * csSign (ω j).2 else 0) *
              (A_T i c * A_T j c) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hstep]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  simp_rw [hdiff]
  simpa [frobenius_norm_sq_eq_sum_sq] using
    countSketch_offdiag_sum_sq hm (fun i j ↦ (A_T * A_Tᵀ) i j)

/-- Uniform finite Markov inequality on `Fin n → Fin m × Bool`. -/
private lemma uniform_fintype_markov {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf_nn : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun x : α ↦ t < f x).card : ℝ) / (Fintype.card α : ℝ) ≤
      ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x) / t := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ((Finset.univ.filter fun x : α ↦ t < f x).card : ℝ) * t ≤ ∑ x : α, f x := by
    calc ((Finset.univ.filter fun x : α ↦ t < f x).card : ℝ) * t
        = ∑ _x ∈ Finset.univ.filter (fun x : α ↦ t < f x), t := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : α ↦ t < f x), f x :=
          Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le
      _ ≤ ∑ x : α, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hf_nn x
  rw [div_le_div_iff₀ hcard_pos ht]
  have heq : (Fintype.card α : ℝ)⁻¹ * (∑ x : α, f x) * (Fintype.card α : ℝ) = ∑ x : α, f x := by
    field_simp [hcard_pos.ne']
  linarith

/-- Explicit-constant form of Lemma 3.5(2) (`C = 1024`). -/
theorem countSketch_isColumnPCP_explicit {n d k m : ℕ} (hk : 1 ≤ k) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (_ : δ ≤ 1)
    (hm : (1024 : ℝ) * (k : ℝ) ^ 2 / (ε ^ 2 * δ) ≤ (m : ℝ))
    (A : Matrix (Fin n) (Fin d) ℝ) :
    1 - δ ≤ (countSketchMeasure m n).real { S | IsColumnPCP A ε 0 k S } := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
  have : Nonempty (Fin n → Fin m × Bool) := ⟨fun _ ↦ (⟨0, hm_pos⟩, true)⟩
  obtain ⟨h, U_H, A_H, A_T, _Z, hh, hA, hUH_orth, hUH_AH, _hUH_AT, hAH_AT, hAT_frob, hAT_op,
    hAT_zero, _hZ_op, _hZ_frob, _hZ1, _hZ2⟩ := exists_headTail_split hk A
  let R := rankKResidualSq A k
  have hR_nn : 0 ≤ R := rankKResidualSq_nonneg A k
  have hUH_frob : open scoped Matrix.Norms.Frobenius in ‖U_H‖ ^ 2 ≤ 2 * (k : ℝ) := by
    open scoped Matrix.Norms.Frobenius in
    have htr : ‖U_H‖ ^ 2 = (U_Hᵀ * U_H).trace := by
      rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [htr, hUH_orth, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast hh
  -- Define the 4 bad subsets of `Ω = Fin n → Fin m × Bool` (using `S = countSketchMatrix m n ω`).
  let E_of : (Fin n → Fin m × Bool) → Matrix (Fin n) (Fin n) ℝ :=
    fun ω ↦ (countSketchMatrix m n ω)ᵀ * countSketchMatrix m n ω - 1
  let B1 : Finset (Fin n → Fin m × Bool) := Finset.univ.filter fun ω ↦
    open scoped Matrix.Norms.Frobenius in ε ^ 2 / 16 < ‖U_Hᵀ * E_of ω * U_H‖ ^ 2
  let B2 : Finset (Fin n → Fin m × Bool) := Finset.univ.filter fun ω ↦
    open scoped Matrix.Norms.Frobenius in (ε ^ 2 / 64) * R < ‖U_Hᵀ * E_of ω * A_T‖ ^ 2
  let B3 : Finset (Fin n → Fin m × Bool) := Finset.univ.filter fun ω ↦
    open scoped Matrix.Norms.Frobenius in
      ((ε / 4) * R) ^ 2 < (‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2) ^ 2
  let B4 : Finset (Fin n → Fin m × Bool) := Finset.univ.filter fun ω ↦
    open scoped Matrix.Norms.Frobenius in
      (ε ^ 2 / (16 * (k : ℝ) ^ 2)) * R ^ 2 < ‖A_Tᵀ * E_of ω * A_T‖ ^ 2
  let Bad : Finset (Fin n → Fin m × Bool) := ((B1 ∪ B2) ∪ B3) ∪ B4
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin m × Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hB1 : (B1.card : ℝ) / (Fintype.card (Fin n → Fin m × Bool) : ℝ) ≤ δ / 4 := by
    open scoped Matrix.Norms.Frobenius in
    refine (uniform_fintype_markov (fun ω ↦ ‖U_Hᵀ * E_of ω * U_H‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (by positivity)).trans ?_
    have hmom := countSketch_amm_second_moment hm_pos U_H U_H
    have hle : (2 / (m : ℝ)) * ‖U_H‖ ^ 2 * ‖U_H‖ ^ 2 ≤ 8 * (k : ℝ) ^ 2 / (m : ℝ) := by
      have h4 : ‖U_H‖ ^ 2 * ‖U_H‖ ^ 2 ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) :=
        mul_le_mul hUH_frob hUH_frob (sq_nonneg _) (by positivity)
      calc (2 / (m : ℝ)) * ‖U_H‖ ^ 2 * ‖U_H‖ ^ 2
          = (2 / (m : ℝ)) * (‖U_H‖ ^ 2 * ‖U_H‖ ^ 2) := by ring
        _ ≤ (2 / (m : ℝ)) * (2 * (k : ℝ) * (2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 8 * (k : ℝ) ^ 2 / (m : ℝ) := by ring
    calc ((Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
            ∑ ω, ‖U_Hᵀ * E_of ω * U_H‖ ^ 2) / (ε ^ 2 / 16)
        ≤ (8 * (k : ℝ) ^ 2 / (m : ℝ)) / (ε ^ 2 / 16) := by
          gcongr; exact hmom.trans hle
      _ = 128 * (k : ℝ) ^ 2 / ((m : ℝ) * ε ^ 2) := by field_simp; ring
      _ ≤ δ / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hm' := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * δ)).mp hm
          nlinarith
  have hB2 : (B2.card : ℝ) / (Fintype.card (Fin n → Fin m × Bool) : ℝ) ≤ δ / 4 := by
    open scoped Matrix.Norms.Frobenius in
    by_cases hR0 : R = 0
    · have h0 : B2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        have hlt := (Finset.mem_filter.mp hω).2
        rw [hAT_zero hR0, Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, hR0, mul_zero] at hlt
        exact lt_irrefl 0 hlt
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      refine (uniform_fintype_markov (fun ω ↦ ‖U_Hᵀ * E_of ω * A_T‖ ^ 2) (fun _ ↦ sq_nonneg _)
        (by positivity)).trans ?_
      have hmom := countSketch_amm_second_moment hm_pos U_H A_T
      have hle : (2 / (m : ℝ)) * ‖U_H‖ ^ 2 * ‖A_T‖ ^ 2 ≤ 4 * (k : ℝ) * R / (m : ℝ) := by
        have h4 : ‖U_H‖ ^ 2 * ‖A_T‖ ^ 2 ≤ (2 * (k : ℝ)) * R :=
          mul_le_mul hUH_frob hAT_frob (sq_nonneg _) (by positivity)
        calc (2 / (m : ℝ)) * ‖U_H‖ ^ 2 * ‖A_T‖ ^ 2
            = (2 / (m : ℝ)) * (‖U_H‖ ^ 2 * ‖A_T‖ ^ 2) := by ring
          _ ≤ (2 / (m : ℝ)) * (2 * (k : ℝ) * R) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 4 * (k : ℝ) * R / (m : ℝ) := by ring
      calc ((Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
              ∑ ω, ‖U_Hᵀ * E_of ω * A_T‖ ^ 2) / ((ε ^ 2 / 64) * R)
          ≤ (4 * (k : ℝ) * R / (m : ℝ)) / ((ε ^ 2 / 64) * R) := by
            gcongr; exact hmom.trans hle
        _ = 256 * (k : ℝ) / ((m : ℝ) * ε ^ 2) := by field_simp [hRpos.ne']; ring
        _ ≤ δ / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hm' := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * δ)).mp hm
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            nlinarith
  have hB3 : (B3.card : ℝ) / (Fintype.card (Fin n → Fin m × Bool) : ℝ) ≤ δ / 4 := by
    open scoped Matrix.Norms.Frobenius in
    by_cases hR0 : R = 0
    · have h0 : B3 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        have hlt := (Finset.mem_filter.mp hω).2
        rw [hAT_zero hR0, Matrix.mul_zero, norm_zero, hR0] at hlt
        simp at hlt
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      refine (uniform_fintype_markov
        (fun ω ↦ (‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2) ^ 2)
        (fun _ ↦ sq_nonneg _) (by positivity)).trans ?_
      have hmom := countSketch_tailFrob_second_moment hm_pos A_T
      have hAAT : ‖A_T * A_Tᵀ‖ ^ 2 ≤ R ^ 2 / (k : ℝ) := by
        have h1 := frobenius_norm_mul_le_mul_spectralOpNorm A_T A_Tᵀ
        rw [spectralOpNorm_transpose] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h2
        have hop2 : spectralOpNorm A_T ^ 2 ≤ R / (k : ℝ) := by
          have := pow_le_pow_left₀ (spectralOpNorm_nonneg A_T) hAT_op 2
          rwa [Real.sq_sqrt (div_nonneg hR_nn hk_pos.le)] at this
        calc ‖A_T * A_Tᵀ‖ ^ 2 ≤ ‖A_T‖ ^ 2 * spectralOpNorm A_T ^ 2 := h2
          _ ≤ R * (R / (k : ℝ)) := mul_le_mul hAT_frob hop2 (sq_nonneg _) hR_nn
          _ = R ^ 2 / (k : ℝ) := by ring
      calc ((Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
              ∑ ω, (‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2) ^ 2) / (((ε / 4) * R) ^ 2)
          ≤ ((2 / (m : ℝ)) * (R ^ 2 / (k : ℝ))) / (((ε / 4) * R) ^ 2) := by
            have hnum : (Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
                ∑ ω, (‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2) ^ 2 ≤
                (2 / (m : ℝ)) * (R ^ 2 / (k : ℝ)) :=
              hmom.trans (mul_le_mul_of_nonneg_left hAAT (by positivity))
            exact div_le_div_of_nonneg_right hnum (by positivity)
        _ = 32 / ((m : ℝ) * (k : ℝ) * ε ^ 2) := by field_simp [hRpos.ne']; ring
        _ ≤ δ / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hm' := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * δ)).mp hm
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have h1_le_k3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
            have hprod : (m : ℝ) * ε ^ 2 * δ ≤ (m : ℝ) * (k : ℝ) * ε ^ 2 * δ := by nlinarith
            nlinarith
  have hB4 : (B4.card : ℝ) / (Fintype.card (Fin n → Fin m × Bool) : ℝ) ≤ δ / 4 := by
    open scoped Matrix.Norms.Frobenius in
    by_cases hR0 : R = 0
    · have h0 : B4 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        have hlt := (Finset.mem_filter.mp hω).2
        rw [hAT_zero hR0, Matrix.mul_zero, norm_zero, hR0] at hlt
        simp at hlt
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      refine (uniform_fintype_markov (fun ω ↦ ‖A_Tᵀ * E_of ω * A_T‖ ^ 2) (fun _ ↦ sq_nonneg _)
        (by positivity)).trans ?_
      have hmom := countSketch_amm_second_moment hm_pos A_T A_T
      have hle : (2 / (m : ℝ)) * ‖A_T‖ ^ 2 * ‖A_T‖ ^ 2 ≤ 2 * R ^ 2 / (m : ℝ) := by
        have h4 : ‖A_T‖ ^ 2 * ‖A_T‖ ^ 2 ≤ R * R :=
          mul_le_mul hAT_frob hAT_frob (sq_nonneg _) hR_nn
        calc (2 / (m : ℝ)) * ‖A_T‖ ^ 2 * ‖A_T‖ ^ 2
            = (2 / (m : ℝ)) * (‖A_T‖ ^ 2 * ‖A_T‖ ^ 2) := by ring
          _ ≤ (2 / (m : ℝ)) * (R * R) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 2 * R ^ 2 / (m : ℝ) := by ring
      calc ((Fintype.card (Fin n → Fin m × Bool) : ℝ)⁻¹ *
              ∑ ω, ‖A_Tᵀ * E_of ω * A_T‖ ^ 2) / ((ε ^ 2 / (16 * (k : ℝ) ^ 2)) * R ^ 2)
          ≤ (2 * R ^ 2 / (m : ℝ)) / ((ε ^ 2 / (16 * (k : ℝ) ^ 2)) * R ^ 2) := by
            gcongr; exact hmom.trans hle
        _ = 32 * (k : ℝ) ^ 2 / ((m : ℝ) * ε ^ 2) := by field_simp [hRpos.ne']; ring
        _ ≤ δ / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hm' := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * δ)).mp hm
            nlinarith
  have hBad_card : (Bad.card : ℝ) / (Fintype.card (Fin n → Fin m × Bool) : ℝ) ≤ δ := by
    have hcu : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by
      have h1 : Bad.card ≤ (B1 ∪ B2).card + B3.card + B4.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h2 : (B1 ∪ B2).card ≤ B1.card + B2.card := Finset.card_union_le _ _
      exact_mod_cast (h1.trans (by omega))
    let N_cs : ℝ := (Fintype.card (Fin n → Fin m × Bool) : ℝ)
    calc (Bad.card : ℝ) / N_cs
        ≤ ((B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ)) / N_cs := by gcongr
      _ = (B1.card : ℝ) / N_cs + (B2.card : ℝ) / N_cs + (B3.card : ℝ) / N_cs +
            (B4.card : ℝ) / N_cs := by ring
      _ ≤ δ / 4 + δ / 4 + δ / 4 + δ / 4 := by linarith
      _ = δ := by ring
  -- Deterministic implication: `ω ∉ Bad → IsColumnPCP A ε 0 k (countSketchMatrix m n ω)`.
  have hGood_sub : ∀ ω : Fin n → Fin m × Bool, ω ∉ Bad →
      IsColumnPCP A ε 0 k (countSketchMatrix m n ω) := by
    intro ω hω
    open scoped Matrix.Norms.Frobenius in
    have hnot1 : ‖U_Hᵀ * E_of ω * U_H‖ ^ 2 ≤ ε ^ 2 / 16 := by
      by_contra hlt; push Not at hlt
      exact hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))))
    have hnot2 : ‖U_Hᵀ * E_of ω * A_T‖ ^ 2 ≤ (ε ^ 2 / 64) * R := by
      by_contra hlt; push Not at hlt
      exact hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))))
    have hnot3 : (‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2) ^ 2 ≤ ((ε / 4) * R) ^ 2 := by
      by_contra hlt; push Not at hlt
      exact hω (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)))
    have hnot4 : ‖A_Tᵀ * E_of ω * A_T‖ ^ 2 ≤ (ε ^ 2 / (16 * (k : ℝ) ^ 2)) * R ^ 2 := by
      by_contra hlt; push Not at hlt
      exact hω (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    have hspec_le_frob : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ),
        open scoped Matrix.Norms.Frobenius in spectralOpNorm M ≤ ‖M‖ := by
      intro a b M
      open scoped Matrix.Norms.Frobenius in
      rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
      change ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖
      have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          frobenius_norm_sq_eq_sum_sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Real.norm_eq_abs, sq_abs]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp hsq
    have hc1 : spectralOpNorm (U_Hᵀ * E_of ω * U_H) ≤ ε / 4 := by
      refine (hspec_le_frob _).trans ?_
      have hsq : ‖U_Hᵀ * E_of ω * U_H‖ ^ 2 ≤ (ε / 4) ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hc2 : ‖U_Hᵀ * E_of ω * A_T‖ ≤ (ε / 8) * Real.sqrt R := by
      have hsq : ‖U_Hᵀ * E_of ω * A_T‖ ^ 2 ≤ ((ε / 8) * Real.sqrt R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hR_nn]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hc3 : |‖countSketchMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2| ≤ (ε / 4) * R := by
      rw [← sq_abs] at hnot3
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hnot3
    have hc4 : spectralOpNorm (A_Tᵀ * E_of ω * A_T) ≤ (ε / (4 * (k : ℝ))) * R := by
      refine (hspec_le_frob _).trans ?_
      have hsq : ‖A_Tᵀ * E_of ω * A_T‖ ^ 2 ≤ ((ε / (4 * (k : ℝ))) * R) ^ 2 := by
        have heq : ((ε / (4 * (k : ℝ))) * R) ^ 2 = (ε ^ 2 / (16 * (k : ℝ) ^ 2)) * R ^ 2 := by ring
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact isColumnPCP_of_headTail_bounds hk hε0.le hA hUH_orth hUH_AH hAH_AT hc1 hc2 hc3 hc4
  -- Push forward the finite uniform probability lower bound to `countSketchMeasure m n`.
  let μ_u : Measure (Fin n → Fin m × Bool) :=
    (Fintype.card (Fin n → Fin m × Bool) : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ_u := isProbabilityMeasure_uniformCount
  have hCS_eq : countSketchMeasure m n = μ_u.map (countSketchMatrix m n) := by
    simp [countSketchMeasure, hm_pos, μ_u]
  rw [hCS_eq]
  have hmap_ge : μ_u.real (Badᶜ : Finset (Fin n → Fin m × Bool)) ≤
      (μ_u.map (countSketchMatrix m n)).real { S | IsColumnPCP A ε 0 k S } := by
    have hsub : ((Badᶜ : Finset (Fin n → Fin m × Bool)) : Set (Fin n → Fin m × Bool)) ⊆
        countSketchMatrix m n ⁻¹' { S | IsColumnPCP A ε 0 k S } := by
      intro ω hω
      exact hGood_sub ω (Finset.mem_compl.mp hω)
    have hle : μ_u (Badᶜ : Finset (Fin n → Fin m × Bool)) ≤
        (μ_u.map (countSketchMatrix m n)) { S | IsColumnPCP A ε 0 k S } :=
      (measure_mono hsub).trans
        (Measure.le_map_apply (measurable_countSketchMatrix m n).aemeasurable _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hgood_eval : μ_u.real (Badᶜ : Finset (Fin n → Fin m × Bool)) =
      1 - (Bad.card : ℝ) / (Fintype.card (Fin n → Fin m × Bool) : ℝ) := by
    have hfin : μ_u (Bad : Set (Fin n → Fin m × Bool)) =
        (Fintype.card (Fin n → Fin m × Bool) : ℝ≥0∞)⁻¹ * (Bad.card : ℝ≥0∞) := by
      rw [smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete]
    have hBad_real : μ_u.real (Bad : Set (Fin n → Fin m × Bool)) =
        (Bad.card : ℝ) / (Fintype.card (Fin n → Fin m × Bool) : ℝ) := by
      rw [Measure.real, hfin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, div_eq_inv_mul]
    have hcompl_eq : ((Badᶜ : Finset (Fin n → Fin m × Bool)) : Set (Fin n → Fin m × Bool)) =
        ((Bad : Set (Fin n → Fin m × Bool))ᶜ) := by ext ω; simp
    rw [hcompl_eq, probReal_compl_eq_one_sub (Finset.measurableSet Bad), hBad_real]
  linarith

/-- **Lemma 3.5(2)** (`lem:pcps`, CountSketch PCP):
There exists an absolute constant `C > 0` such that for all `n d k m : ℕ` (`1 ≤ k`),
`0 < ε ≤ 1 / 2`, `0 < δ ≤ 1`, and `m ≥ C * k^2 / (ε^2 * δ)`, a CountSketch matrix
`S ~ countSketchMeasure m n` is an `(ε, 0, k)`-column PCP of any fixed
`A : Matrix (Fin n) (Fin d) ℝ` with probability at least `1 - δ`. -/
theorem countSketch_isColumnPCP :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d k m : ℕ}, 1 ≤ k → ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 →
        C * (k : ℝ) ^ 2 / (ε ^ 2 * δ) ≤ (m : ℝ) →
        ∀ A : Matrix (Fin n) (Fin d) ℝ,
          1 - δ ≤ (countSketchMeasure m n).real { S | IsColumnPCP A ε 0 k S } :=
  ⟨1024, by positivity,
    fun {_ _ _ _} hk {_ _} hε0 hε1 hδ0 hδ1 hm A ↦
      countSketch_isColumnPCP_explicit hk hε0 hε1 hδ0 hδ1 hm A⟩

end Papers.arxiv_2408_08494
