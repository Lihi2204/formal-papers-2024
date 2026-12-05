module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "Characterization of weakly
   porous sets via dyadic coverings", arXiv:2407.03675v1, https://arxiv.org/abs/2407.03675.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Half-Open Dyadic Cubes in `EuclideanSpace ℝ (Fin d)`

This module formalizes half-open axis-parallel cubes `Cube d` in `EuclideanSpace ℝ (Fin d)` and
their dyadic decompositions $\mathcal{D}(R) = \bigcup_{j \ge 0} \mathcal{D}_j(R)$, along with
the hit subfamily $\mathcal{D}(R, E)$, the maximal $E$-free subfamily $\mathcal{F}(R, E)$, and
largest $E$-free dyadic cubes $M(R)$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.03675».Cube`: half-open axis-parallel cube in `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2407.03675».Cube.vol`, `Papers.«arxiv-2407.03675».Cube.volume_eq`:
  cube volume in `ℝ` and `ℝ≥0∞`.
- `Papers.«arxiv-2407.03675».Cube.subcube`, `Papers.«arxiv-2407.03675».Cube.dyadicLevel`,
  `Papers.«arxiv-2407.03675».Cube.dyadicDecomp`: dyadic decomposition $\mathcal{D}(R)$.
- `Papers.«arxiv-2407.03675».Cube.dyadicParent`: parent dyadic cube $\pi Q$ in $\mathcal{D}(R)$.
- `Papers.«arxiv-2407.03675».Cube.dyadicHit`, `Papers.«arxiv-2407.03675».Cube.maximalFree`,
  `Papers.«arxiv-2407.03675».Cube.IsLargestFreeCube`: families $\mathcal{D}(R, E)$,
  $\mathcal{F}(R, E)$, and predicate characterizing $M(R)$.

## Source correspondence

- `main.tex` (`arXiv:2407.03675v1`, Section 1.2, Definition 1).

## Formalization notes

None for the definitions in Section 1.2 (see `README.md#formalization-notes` for downstream
statements when $R \cap E = \emptyset$).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2407_03675

/-- A half-open axis-parallel cube $Q = \prod_{i=0}^{d-1} [a_i, a_i + \ell(Q))$ in
`EuclideanSpace ℝ (Fin d)` with strictly positive side length $\ell(Q) > 0$. -/
@[ext]
structure Cube (d : ℕ) where
  /-- Lower-left corner coordinates of the half-open cube. -/
  origin : Fin d → ℝ
  /-- Side length $\ell(Q) > 0$ of the cube. -/
  side : ℝ
  /-- Positivity of the side length. -/
  side_pos : 0 < side

namespace Cube

section Basic

variable {d : ℕ}

/-- Underlying subset of `EuclideanSpace ℝ (Fin d)` represented by a half-open cube. -/
def toSet (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, Q.origin i ≤ x i ∧ x i < Q.origin i + Q.side}

lemma toSet_injective [NeZero d] : Function.Injective (toSet (d := d)) := by
  intro Q₁ Q₂ h
  have hi : ∀ i : Fin d, Ico (Q₁.origin i) (Q₁.origin i + Q₁.side) =
      Ico (Q₂.origin i) (Q₂.origin i + Q₂.side) := by
    intro i
    ext t
    have h1 := Set.ext_iff.mp h (WithLp.toLp 2 (fun j ↦ if j = i then t else Q₁.origin j))
    have h2 := Set.ext_iff.mp h (WithLp.toLp 2 (fun j ↦ if j = i then t else Q₂.origin j))
    simp only [toSet, mem_ofPred_eq] at h1 h2
    simp only [mem_Ico]
    constructor
    · intro ht
      have := (h1.mp fun j ↦ by
        split_ifs with hj
        · subst hj; exact ht
        · exact ⟨le_rfl, lt_add_of_pos_right _ Q₁.side_pos⟩) i
      simpa using this
    · intro ht
      have := (h2.mpr fun j ↦ by
        split_ifs with hj
        · subst hj; exact ht
        · exact ⟨le_rfl, lt_add_of_pos_right _ Q₂.side_pos⟩) i
      simpa using this
  have i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hne₁ : Q₁.origin i₀ < Q₁.origin i₀ + Q₁.side := lt_add_of_pos_right _ Q₁.side_pos
  have ⟨_, hs⟩ := (Set.Ico_eq_Ico_iff (.inl hne₁)).mp (hi i₀)
  have horig : Q₁.origin = Q₂.origin := by
    ext i
    have hne1i : Q₁.origin i < Q₁.origin i + Q₁.side := lt_add_of_pos_right _ Q₁.side_pos
    exact ((Set.Ico_eq_Ico_iff (.inl hne1i)).mp (hi i)).1
  exact Cube.ext horig (by linarith)

/-- `SetLike` instance viewing a half-open cube `Q : Cube d` as a subset of
`EuclideanSpace ℝ (Fin d)` ($d \ge 1$). -/
instance instSetLike [NeZero d] : SetLike (Cube d) (EuclideanSpace ℝ (Fin d)) where
  coe := toSet
  coe_injective := toSet_injective

@[simp]
lemma mem_iff [NeZero d] {Q : Cube d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Q ↔ ∀ i : Fin d, Q.origin i ≤ x i ∧ x i < Q.origin i + Q.side :=
  Iff.rfl

lemma mem_coe_iff [NeZero d] {Q : Cube d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ i : Fin d, Q.origin i ≤ x i ∧ x i < Q.origin i + Q.side :=
  Iff.rfl

/-- Real Lebesgue volume $|Q| = \ell(Q)^d$ of a cube $Q$. -/
def vol (Q : Cube d) : ℝ := Q.side ^ d

lemma vol_def (Q : Cube d) : Q.vol = Q.side ^ d := rfl

@[simp]
lemma vol_pos (Q : Cube d) : 0 < Q.vol := pow_pos Q.side_pos d

lemma vol_ne_zero (Q : Cube d) : Q.vol ≠ 0 := Q.vol_pos.ne'

/-- Center of a half-open cube $Q$. -/
noncomputable def center (Q : Cube d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ Q.origin i + Q.side / 2

@[simp]
lemma center_apply (Q : Cube d) (i : Fin d) : Q.center i = Q.origin i + Q.side / 2 := rfl

lemma center_mem [NeZero d] (Q : Cube d) :
    Q.center ∈ (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  intro i
  have hs := Q.side_pos
  simp only [center_apply]
  constructor <;> linarith

lemma nonempty [NeZero d] (Q : Cube d) :
    (Q : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  ⟨Q.center, Q.center_mem⟩

lemma measurableSet [NeZero d] (Q : Cube d) :
    MeasurableSet (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  have heq : (Q : Set (EuclideanSpace ℝ (Fin d))) =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        univ.pi (fun i ↦ Ico (Q.origin i) (Q.origin i + Q.side)) := by
    ext x
    simp only [mem_coe_iff, mem_preimage, mem_univ_pi, mem_Ico]
    rfl
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

lemma volume_eq [NeZero d] (Q : Cube d) :
    volume (Q : Set (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal Q.vol := by
  let S : Set (Fin d → ℝ) := univ.pi fun i ↦ Ico (Q.origin i) (Q.origin i + Q.side)
  have heq : (Q : Set (EuclideanSpace ℝ (Fin d))) =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' S := by
    ext x
    simp only [S, mem_coe_iff, mem_preimage, mem_univ_pi, mem_Ico]
    rfl
  rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet]
  rw [volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow Q.side_pos.le]
  rfl

lemma volume_pos [NeZero d] (Q : Cube d) :
    0 < volume (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Q.volume_eq, ENNReal.ofReal_pos]
  exact Q.vol_pos

lemma volume_ne_top [NeZero d] (Q : Cube d) :
    volume (Q : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
  rw [Q.volume_eq]
  exact ENNReal.ofReal_ne_top

lemma toReal_volume_eq [NeZero d] (Q : Cube d) :
    (volume (Q : Set (EuclideanSpace ℝ (Fin d)))).toReal = Q.vol := by
  rw [Q.volume_eq, ENNReal.toReal_ofReal Q.vol_pos.le]

lemma dist_lt_of_mem [NeZero d] {Q : Cube d} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hy : y ∈ (Q : Set (EuclideanSpace ℝ (Fin d)))) :
    dist x y < √(d : ℝ) * Q.side := by
  rw [EuclideanSpace.dist_eq]
  have hsq : ∑ i : Fin d, dist (x i) (y i) ^ 2 < (d : ℝ) * Q.side ^ 2 := by
    have hterm : ∀ i : Fin d, dist (x i) (y i) ^ 2 < Q.side ^ 2 := by
      intro i
      rw [Real.dist_eq, sq_lt_sq, abs_abs, abs_of_pos Q.side_pos, abs_lt]
      have hxi := mem_coe_iff.mp hx i
      have hyi := mem_coe_iff.mp hy i
      constructor <;> linarith
    calc ∑ i : Fin d, dist (x i) (y i) ^ 2
      _ < ∑ _i : Fin d, Q.side ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
      _ = (d : ℝ) * Q.side ^ 2 := by simp
  calc √(∑ i : Fin d, dist (x i) (y i) ^ 2)
    _ < √((d : ℝ) * Q.side ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq
    _ = √(d : ℝ) * Q.side := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq Q.side_pos.le]

lemma ball_center_subset [NeZero d] (Q : Cube d) :
    Metric.ball Q.center (Q.side / 2) ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx i
  have hi : dist (x i) (Q.center i) < Q.side / 2 := by
    have h1 : |x i - Q.center i| ≤ dist x Q.center := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - Q.center) i
    rw [Real.dist_eq]
    exact h1.trans_lt (mem_ball.mp hx)
  rw [Real.dist_eq, abs_sub_lt_iff, center_apply] at hi
  constructor <;> linarith

lemma isBounded [NeZero d] (Q : Cube d) :
    Bornology.IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖Q.center‖ + √(d : ℝ) * Q.side, fun x hx ↦ ?_⟩
  have hdist := Q.dist_lt_of_mem hx Q.center_mem
  have hle : ‖x‖ ≤ ‖x - Q.center‖ + ‖Q.center‖ := by
    simpa using norm_add_le (x - Q.center) Q.center
  rw [← dist_eq_norm] at hle
  linarith

/-- Standard half-open unit cube $[0, 1)^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unit (d : ℕ) : Cube d where
  origin := 0
  side := 1
  side_pos := zero_lt_one

@[simp]
lemma unit_origin (d : ℕ) : (unit d).origin = 0 := rfl

@[simp]
lemma unit_side (d : ℕ) : (unit d).side = 1 := rfl

@[simp]
lemma unit_vol (d : ℕ) : (unit d).vol = 1 := one_pow d

end Basic

end Cube

namespace Cube

section DyadicDecomposition

variable {d : ℕ}

/-- Dyadic subcube of $R$ at level $j \in \mathbb{N}$ and multi-index
$k : \mathrm{Fin}\, d \to \mathrm{Fin}(2^j)$, with side length $2^{-j}\ell(R)$. -/
noncomputable def subcube (R : Cube d) (j : ℕ) (k : Fin d → Fin (2 ^ j)) : Cube d where
  origin i := R.origin i + (k i : ℝ) * (R.side / 2 ^ j)
  side := R.side / 2 ^ j
  side_pos := div_pos R.side_pos (pow_pos zero_lt_two j)

@[simp]
lemma subcube_origin (R : Cube d) (j : ℕ) (k : Fin d → Fin (2 ^ j)) (i : Fin d) :
    (R.subcube j k).origin i = R.origin i + (k i : ℝ) * (R.side / 2 ^ j) := rfl

@[simp]
lemma subcube_side (R : Cube d) (j : ℕ) (k : Fin d → Fin (2 ^ j)) :
    (R.subcube j k).side = R.side / 2 ^ j := rfl

lemma subcube_vol (R : Cube d) (j : ℕ) (k : Fin d → Fin (2 ^ j)) :
    (R.subcube j k).vol = R.vol / (2 ^ j) ^ d := by
  simp only [vol, subcube_side, div_pow]

lemma subcube_zero (R : Cube d) (k : Fin d → Fin (2 ^ 0)) :
    R.subcube 0 k = R := by
  ext i
  · simp [subcube_origin]
  · simp [subcube_side]

lemma subcube_subset [NeZero d] (R : Cube d) (j : ℕ) (k : Fin d → Fin (2 ^ j)) :
    (R.subcube j k : Set (EuclideanSpace ℝ (Fin d))) ⊆ (R : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx i
  have hxi := mem_coe_iff.mp hx i
  simp only [subcube_origin, subcube_side] at hxi
  have hs : 0 < R.side / 2 ^ j := div_pos R.side_pos (pow_pos zero_lt_two j)
  have hk0 : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
  have hk1 : (k i : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
    have hklt : (k i : ℕ) + 1 ≤ 2 ^ j := (k i).isLt
    exact_mod_cast hklt
  constructor
  · linarith [mul_nonneg hk0 hs.le]
  · have hmul : ((k i : ℝ) + 1) * (R.side / 2 ^ j) ≤ (2 : ℝ) ^ j * (R.side / 2 ^ j) :=
      mul_le_mul_of_nonneg_right hk1 hs.le
    have h2pow : (2 : ℝ) ^ j * (R.side / 2 ^ j) = R.side := by
      rw [mul_div_cancel₀ _ (pow_ne_zero j two_ne_zero)]
    linarith

lemma subcube_inj_of_level (R : Cube d) (j : ℕ) :
    Function.Injective (R.subcube j) := by
  intro k₁ k₂ h
  ext i
  have ho : (R.subcube j k₁).origin i = (R.subcube j k₂).origin i :=
    congrArg (fun Q : Cube d ↦ Q.origin i) h
  simp only [subcube_origin, add_right_inj] at ho
  have hs : R.side / 2 ^ j ≠ 0 := (div_pos R.side_pos (pow_pos zero_lt_two j)).ne'
  have hcast : ((k₁ i : ℕ) : ℝ) = ((k₂ i : ℕ) : ℝ) := mul_right_cancel₀ hs ho
  exact_mod_cast hcast

lemma subcube_level_eq_of_eq (R : Cube d) {j₁ j₂ : ℕ}
    {k₁ : Fin d → Fin (2 ^ j₁)} {k₂ : Fin d → Fin (2 ^ j₂)}
    (h : R.subcube j₁ k₁ = R.subcube j₂ k₂) : j₁ = j₂ := by
  have hs : (R.subcube j₁ k₁).side = (R.subcube j₂ k₂).side := congrArg Cube.side h
  simp only [subcube_side] at hs
  have h2 : (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ := by
    have hinv : ((2 : ℝ) ^ j₁)⁻¹ = ((2 : ℝ) ^ j₂)⁻¹ :=
      mul_left_cancel₀ R.side_pos.ne' (by simpa [div_eq_mul_inv] using hs)
    exact inv_injective hinv
  exact_mod_cast (Nat.pow_right_injective (le_refl 2)) (by exact_mod_cast h2)

/-- Multi-index in `Fin d → Fin (2 ^ j)` of the level-$j$ dyadic subcube of $R$ containing $x$. -/
noncomputable def dyadicIndex (R : Cube d) (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin d → Fin (2 ^ j) :=
  fun i ↦ ⟨min ⌊(x i - R.origin i) / (R.side / 2 ^ j)⌋₊ (2 ^ j - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (pow_pos zero_lt_two j) zero_lt_one)⟩

lemma mem_subcube_dyadicIndex [NeZero d] {R : Cube d} (j : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (R : Set (EuclideanSpace ℝ (Fin d)))) :
    x ∈ (R.subcube j (R.dyadicIndex j x) : Set (EuclideanSpace ℝ (Fin d))) := by
  intro i
  have hxi := mem_coe_iff.mp hx i
  have hs : 0 < R.side / 2 ^ j := div_pos R.side_pos (pow_pos zero_lt_two j)
  let q : ℝ := (x i - R.origin i) / (R.side / 2 ^ j)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hs.le
  have hqlt : q < (2 : ℝ) ^ j := by
    rw [div_lt_iff₀ hs]
    have hmul : (2 : ℝ) ^ j * (R.side / 2 ^ j) = R.side :=
      mul_div_cancel₀ _ (pow_ne_zero j two_ne_zero)
    linarith
  have hfl_lt : ⌊q⌋₊ < 2 ^ j := by
    rw [Nat.floor_lt hq0]
    exact_mod_cast hqlt
  have hmin : min ⌊q⌋₊ (2 ^ j - 1) = ⌊q⌋₊ := min_eq_left (Nat.le_pred_of_lt hfl_lt)
  simp only [subcube_origin, subcube_side, dyadicIndex]
  have hval : (((⟨min ⌊q⌋₊ (2 ^ j - 1), lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt (pow_pos zero_lt_two j) zero_lt_one)⟩ : Fin (2 ^ j)) : ℕ) : ℝ) =
      (⌊q⌋₊ : ℝ) := by
    simp only [hmin]
  rw [show (x i - R.origin i) / (R.side / 2 ^ j) = q from rfl, hval]
  have hle : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq0
  have hlt : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  rw [le_div_iff₀ hs] at hle
  rw [div_lt_iff₀ hs] at hlt
  constructor <;> linarith

lemma mem_subcube_iff_dyadicIndex [NeZero d] {R : Cube d} {j : ℕ}
    {k : Fin d → Fin (2 ^ j)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (R.subcube j k : Set (EuclideanSpace ℝ (Fin d))) ↔
      x ∈ (R : Set (EuclideanSpace ℝ (Fin d))) ∧ R.dyadicIndex j x = k := by
  constructor
  · intro hx
    refine ⟨R.subcube_subset j k hx, ?_⟩
    ext i
    have hxi := mem_coe_iff.mp hx i
    simp only [subcube_origin, subcube_side] at hxi
    have hs : 0 < R.side / 2 ^ j := div_pos R.side_pos (pow_pos zero_lt_two j)
    let q : ℝ := (x i - R.origin i) / (R.side / 2 ^ j)
    have hq_lo : ((k i : ℕ) : ℝ) ≤ q := (le_div_iff₀ hs).mpr (by linarith)
    have hq_hi : q < ((k i : ℕ) : ℝ) + 1 := (div_lt_iff₀ hs).mpr (by linarith)
    have hfl : ⌊q⌋₊ = (k i : ℕ) := Nat.floor_eq_iff (Nat.cast_nonneg _ |>.trans hq_lo) |>.mpr
      ⟨hq_lo, hq_hi⟩
    simp only [dyadicIndex]
    change min ⌊q⌋₊ (2 ^ j - 1) = (k i : ℕ)
    rw [hfl]
    exact min_eq_left (Nat.le_pred_of_lt (k i).isLt)
  · rintro ⟨hxR, rfl⟩
    exact R.mem_subcube_dyadicIndex j hxR

lemma disjoint_subcube_of_ne [NeZero d] (R : Cube d) (j : ℕ)
    {k₁ k₂ : Fin d → Fin (2 ^ j)} (hne : k₁ ≠ k₂) :
    Disjoint (R.subcube j k₁ : Set (EuclideanSpace ℝ (Fin d)))
      (R.subcube j k₂ : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (R.mem_subcube_iff_dyadicIndex.mp hx₁).2
  have h2 := (R.mem_subcube_iff_dyadicIndex.mp hx₂).2
  exact hne (h1.symm.trans h2)

/-- The $j$-th dyadic level $\mathcal{D}_j(R)$ of a cube $R$. -/
noncomputable def dyadicLevel (R : Cube d) (j : ℕ) : Set (Cube d) :=
  Set.range (R.subcube j)

/-- Finite set of all cubes in $\mathcal{D}_j(R)$. -/
noncomputable def dyadicLevelFinset (R : Cube d) (j : ℕ) : Finset (Cube d) :=
  let _ := Classical.decEq (Cube d)
  Finset.univ.image (R.subcube j)

lemma mem_dyadicLevelFinset (R : Cube d) (j : ℕ) (Q : Cube d) :
    Q ∈ R.dyadicLevelFinset j ↔ Q ∈ R.dyadicLevel j := by
  classical
  simp [dyadicLevelFinset, dyadicLevel]

lemma card_dyadicLevelFinset (R : Cube d) (j : ℕ) :
    (R.dyadicLevelFinset j).card = 2 ^ (j * d) := by
  classical
  rw [dyadicLevelFinset, Finset.card_image_of_injective _ (R.subcube_inj_of_level j),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

/-- Dyadic decomposition $\mathcal{D}(R) = \bigcup_{j \ge 0} \mathcal{D}_j(R)$ of $R$. -/
noncomputable def dyadicDecomp (R : Cube d) : Set (Cube d) :=
  ⋃ j : ℕ, R.dyadicLevel j

lemma mem_dyadicDecomp_iff {R Q : Cube d} :
    Q ∈ R.dyadicDecomp ↔ ∃ (j : ℕ) (k : Fin d → Fin (2 ^ j)), R.subcube j k = Q := by
  simp [dyadicDecomp, dyadicLevel]

lemma subcube_mem_dyadicDecomp (R : Cube d) (j : ℕ) (k : Fin d → Fin (2 ^ j)) :
    R.subcube j k ∈ R.dyadicDecomp :=
  mem_dyadicDecomp_iff.mpr ⟨j, k, rfl⟩

lemma self_mem_dyadicDecomp (R : Cube d) : R ∈ R.dyadicDecomp :=
  mem_dyadicDecomp_iff.mpr ⟨0, fun _ ↦ 0, R.subcube_zero _⟩

lemma subset_of_mem_dyadicDecomp [NeZero d] {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ (R : Set (EuclideanSpace ℝ (Fin d))) := by
  rcases mem_dyadicDecomp_iff.mp hQ with ⟨j, k, rfl⟩
  exact R.subcube_subset j k

lemma countable_dyadicDecomp (R : Cube d) : R.dyadicDecomp.Countable := by
  refine Set.countable_iUnion fun j ↦ ?_
  exact Set.countable_range (R.subcube j)

lemma iUnion_dyadicLevel_eq [NeZero d] (R : Cube d) (j : ℕ) :
    (⋃ Q ∈ R.dyadicLevel j, (Q : Set (EuclideanSpace ℝ (Fin d)))) =
      (R : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  simp only [mem_iUnion, dyadicLevel, mem_range, exists_prop]
  constructor
  · rintro ⟨Q, ⟨k, rfl⟩, hxQ⟩
    exact R.subcube_subset j k hxQ
  · intro hxR
    exact ⟨R.subcube j (R.dyadicIndex j x), ⟨R.dyadicIndex j x, rfl⟩,
      R.mem_subcube_dyadicIndex j hxR⟩

lemma pairwiseDisjoint_dyadicLevel [NeZero d] (R : Cube d) (j : ℕ) :
    (R.dyadicLevel j).PairwiseDisjoint (fun Q : Cube d ↦ (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
  rintro Q₁ ⟨k₁, rfl⟩ Q₂ ⟨k₂, rfl⟩ hne
  exact R.disjoint_subcube_of_ne j fun h ↦ hne (congrArg (R.subcube j) h)

lemma sum_vol_dyadicLevel (R : Cube d) (j : ℕ) :
    ∑ Q ∈ R.dyadicLevelFinset j, Q.vol = R.vol := by
  classical
  rw [dyadicLevelFinset, Finset.sum_image (f := fun Q : Cube d ↦ Q.vol)
    fun k₁ _ k₂ _ h ↦ R.subcube_inj_of_level j h]
  simp_rw [subcube_vol]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul]
  exact mul_div_cancel₀ R.vol (by positivity)

private lemma subcube_subset_subcube [NeZero d] (R : Cube d) {j₁ j₂ : ℕ} (hle : j₂ ≤ j₁)
    (k₁ : Fin d → Fin (2 ^ j₁)) :
    (R.subcube j₁ k₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (R.subcube j₂ (R.dyadicIndex j₂ (R.subcube j₁ k₁).center) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  have h1 := R.mem_subcube_dyadicIndex j₂ (R.subcube_subset j₁ k₁ hx)
  have h2 := R.mem_subcube_dyadicIndex j₂ (R.subcube_subset j₁ k₁ (R.subcube j₁ k₁).center_mem)
  suffices hidx : R.dyadicIndex j₂ x = R.dyadicIndex j₂ (R.subcube j₁ k₁).center by
    rwa [← hidx]
  ext i
  have hxi := (mem_coe_iff.mp hx i)
  have hci := (mem_coe_iff.mp (R.subcube j₁ k₁).center_mem i)
  simp only [subcube_origin, subcube_side] at hxi hci
  have hs₁ : 0 < R.side / 2 ^ j₁ := div_pos R.side_pos (pow_pos zero_lt_two j₁)
  have hs₂ : 0 < R.side / 2 ^ j₂ := div_pos R.side_pos (pow_pos zero_lt_two j₂)
  have hpow : (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ * (2 : ℝ) ^ (j₁ - j₂) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hdiv : (R.side / 2 ^ j₂) = (2 : ℝ) ^ (j₁ - j₂) * (R.side / 2 ^ j₁) := by
    rw [hpow]
    field_simp
  let m : ℕ := (k₁ i : ℕ) / 2 ^ (j₁ - j₂)
  have hm_lt : m < 2 ^ j₂ := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos zero_lt_two _), ← pow_add, Nat.add_sub_of_le hle]
    exact (k₁ i).isLt
  have hm_lo : m * 2 ^ (j₁ - j₂) ≤ (k₁ i : ℕ) := Nat.div_mul_le_self _ _
  have hm_hi : (k₁ i : ℕ) + 1 ≤ (m + 1) * 2 ^ (j₁ - j₂) := by
    have hlt := Nat.lt_mul_div_succ (k₁ i : ℕ) (pow_pos zero_lt_two (j₁ - j₂))
    rw [mul_comm] at hlt
    exact hlt
  have hm_lo_r : (m : ℝ) * (R.side / 2 ^ j₂) ≤ ((k₁ i : ℕ) : ℝ) * (R.side / 2 ^ j₁) := by
    rw [hdiv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_lo) hs₁.le
  have hm_hi_r : (((k₁ i : ℕ) : ℝ) + 1) * (R.side / 2 ^ j₁) ≤
      ((m : ℝ) + 1) * (R.side / 2 ^ j₂) := by
    rw [hdiv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_hi) hs₁.le
  have hfl_eq : ∀ {y : ℝ}, R.origin i + (k₁ i : ℝ) * (R.side / 2 ^ j₁) ≤ y →
      y < R.origin i + (k₁ i : ℝ) * (R.side / 2 ^ j₁) + R.side / 2 ^ j₁ →
      ⌊(y - R.origin i) / (R.side / 2 ^ j₂)⌋₊ = m := by
    intro y hy₁ hy₂
    have hlo : (m : ℝ) ≤ (y - R.origin i) / (R.side / 2 ^ j₂) :=
      (le_div_iff₀ hs₂).mpr (by linarith)
    have hhi : (y - R.origin i) / (R.side / 2 ^ j₂) < (m : ℝ) + 1 :=
      (div_lt_iff₀ hs₂).mpr (by linarith)
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hlo)).mpr ⟨hlo, hhi⟩
  have hfx := hfl_eq hxi.1 hxi.2
  have hfc := hfl_eq hci.1 hci.2
  simp only [dyadicIndex]
  change min ⌊(x i - R.origin i) / (R.side / 2 ^ j₂)⌋₊ (2 ^ j₂ - 1) =
    min ⌊((R.subcube j₁ k₁).center i - R.origin i) / (R.side / 2 ^ j₂)⌋₊ (2 ^ j₂ - 1)
  rw [hfx, hfc]

lemma subset_of_mem_dyadicDecomp_inter [NeZero d] {R Q₁ Q₂ : Cube d}
    (hQ₁ : Q₁ ∈ R.dyadicDecomp) (hQ₂ : Q₂ ∈ R.dyadicDecomp)
    (hside : Q₁.side ≤ Q₂.side)
    (hne : ((Q₁ : Set (EuclideanSpace ℝ (Fin d))) ∩ Q₂).Nonempty) :
    (Q₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Q₂ : Set (EuclideanSpace ℝ (Fin d))) := by
  rcases mem_dyadicDecomp_iff.mp hQ₁ with ⟨j₁, k₁, rfl⟩
  rcases mem_dyadicDecomp_iff.mp hQ₂ with ⟨j₂, k₂, rfl⟩
  have hle : j₂ ≤ j₁ := by
    simp only [subcube_side] at hside
    have h2 : (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ j₁ := by
      have hinv : ((2 : ℝ) ^ j₁)⁻¹ ≤ ((2 : ℝ) ^ j₂)⁻¹ :=
        le_of_mul_le_mul_left (by simpa [div_eq_mul_inv] using hside) R.side_pos
      exact inv_le_inv₀ (pow_pos zero_lt_two j₁) (pow_pos zero_lt_two j₂) |>.mp hinv
    exact_mod_cast (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp h2
  obtain ⟨x, hx₁, hx₂⟩ := hne
  have hsub := R.subcube_subset_subcube hle k₁
  have hx_p := hsub hx₁
  have hdisj : ¬ Disjoint (R.subcube j₂ (R.dyadicIndex j₂ (R.subcube j₁ k₁).center) :
      Set (EuclideanSpace ℝ (Fin d)))
      (R.subcube j₂ k₂ : Set (EuclideanSpace ℝ (Fin d))) :=
    Set.not_disjoint_iff.mpr ⟨x, hx_p, hx₂⟩
  have heq : R.dyadicIndex j₂ (R.subcube j₁ k₁).center = k₂ := by
    by_contra hne_k
    exact hdisj (R.disjoint_subcube_of_ne j₂ hne_k)
  simpa [heq] using hsub

lemma subset_or_disjoint_of_mem_dyadicDecomp [NeZero d] {R Q₁ Q₂ : Cube d}
    (hQ₁ : Q₁ ∈ R.dyadicDecomp) (hQ₂ : Q₂ ∈ R.dyadicDecomp) :
    (Q₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Q₂ ∨
      (Q₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Q₁ ∨
      Disjoint (Q₁ : Set (EuclideanSpace ℝ (Fin d))) Q₂ := by
  by_cases hdisj : Disjoint (Q₁ : Set (EuclideanSpace ℝ (Fin d))) Q₂
  · exact .inr (.inr hdisj)
  · have hne := Set.not_disjoint_iff.mp hdisj
    rcases le_total Q₁.side Q₂.side with h12 | h21
    · exact .inl (subset_of_mem_dyadicDecomp_inter hQ₁ hQ₂ h12 hne)
    · exact .inr (.inl (subset_of_mem_dyadicDecomp_inter hQ₂ hQ₁ h21
        ⟨hne.choose, hne.choose_spec.2, hne.choose_spec.1⟩))

/-- Unique dyadic level $j \in \mathbb{N}$ of $Q \in \mathcal{D}(R)$ (with default `0` off
$\mathcal{D}(R)$). -/
noncomputable def dyadicLevelOf (R Q : Cube d) : ℕ :=
  let _ := Classical.dec (Q ∈ R.dyadicDecomp)
  if h : Q ∈ R.dyadicDecomp then (mem_dyadicDecomp_iff.mp h).choose else 0

lemma dyadicLevelOf_subcube (R : Cube d) (j : ℕ) (k : Fin d → Fin (2 ^ j)) :
    R.dyadicLevelOf (R.subcube j k) = j := by
  classical
  have h : R.subcube j k ∈ R.dyadicDecomp := R.subcube_mem_dyadicDecomp j k
  simp only [dyadicLevelOf, h, ↓reduceDIte]
  obtain ⟨k', hk'⟩ := (mem_dyadicDecomp_iff.mp h).choose_spec
  exact R.subcube_level_eq_of_eq hk'

lemma mem_dyadicLevel_dyadicLevelOf {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    Q ∈ R.dyadicLevel (R.dyadicLevelOf Q) := by
  classical
  have heq : R.dyadicLevelOf Q = (mem_dyadicDecomp_iff.mp hQ).choose := by
    simp only [dyadicLevelOf, hQ, ↓reduceDIte]
  rw [heq, dyadicLevel]
  obtain ⟨k, hk⟩ := (mem_dyadicDecomp_iff.mp hQ).choose_spec
  exact ⟨k, hk⟩

lemma side_eq_of_mem_dyadicDecomp {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    Q.side = R.side / 2 ^ R.dyadicLevelOf Q := by
  obtain ⟨k, hk⟩ := mem_dyadicLevel_dyadicLevelOf hQ
  conv_lhs => rw [← hk]
  rw [subcube_side]

lemma dyadicLevelOf_eq_zero_iff {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    R.dyadicLevelOf Q = 0 ↔ Q = R := by
  constructor
  · intro h0
    obtain ⟨k, hk⟩ := mem_dyadicLevel_dyadicLevelOf hQ
    rw [← hk]
    ext i
    · have hk0 : (k i : ℕ) = 0 := by
        have hlt : (k i : ℕ) < 2 ^ 0 := by simpa [h0] using (k i).isLt
        omega
      simp [subcube_origin, hk0]
    · simp [subcube_side, h0]
  · rintro rfl
    conv_lhs => arg 2; rw [← Q.subcube_zero (fun _ ↦ 0)]
    rw [Q.dyadicLevelOf_subcube]

/-- Parent cube $\pi Q \in \mathcal{D}_{j-1}(R)$ of a proper dyadic subcube
$Q \in \mathcal{D}_j(R)$ ($j \ge 1$), defaulting to $R$ when $Q = R$. -/
noncomputable def dyadicParent (R Q : Cube d) : Cube d :=
  R.subcube (R.dyadicLevelOf Q - 1) (R.dyadicIndex (R.dyadicLevelOf Q - 1) Q.center)

lemma dyadicParent_mem_dyadicDecomp (R Q : Cube d) :
    R.dyadicParent Q ∈ R.dyadicDecomp :=
  R.subcube_mem_dyadicDecomp _ _

lemma subset_dyadicParent [NeZero d] {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ (R.dyadicParent Q : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨k, hk⟩ := mem_dyadicLevel_dyadicLevelOf hQ
  rw [← hk, dyadicParent, R.dyadicLevelOf_subcube]
  exact R.subcube_subset_subcube (Nat.sub_le _ 1) k

lemma dyadicParent_side {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) (hne : Q ≠ R) :
    (R.dyadicParent Q).side = 2 * Q.side := by
  have hpos : 0 < R.dyadicLevelOf Q :=
    Nat.pos_of_ne_zero fun h0 ↦ hne ((R.dyadicLevelOf_eq_zero_iff hQ).mp h0)
  rw [dyadicParent, subcube_side, side_eq_of_mem_dyadicDecomp hQ]
  have hpow : (2 : ℝ) ^ R.dyadicLevelOf Q = 2 * (2 : ℝ) ^ (R.dyadicLevelOf Q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  rw [hpow]
  field_simp

lemma dyadicParent_vol {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) (hne : Q ≠ R) :
    (R.dyadicParent Q).vol = 2 ^ d * Q.vol := by
  simp only [vol, dyadicParent_side hQ hne, mul_pow]

lemma dyadicParent_dyadicLevelOf {R Q : Cube d} :
    R.dyadicLevelOf (R.dyadicParent Q) = R.dyadicLevelOf Q - 1 := by
  rw [dyadicParent, R.dyadicLevelOf_subcube]

lemma dyadicParent_subset_of_ssubset [NeZero d] {R Q P : Cube d}
    (hQ : Q ∈ R.dyadicDecomp) (hP : P ∈ R.dyadicDecomp)
    (hsub : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊂ (P : Set (EuclideanSpace ℝ (Fin d)))) :
    (R.dyadicParent Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ (P : Set (EuclideanSpace ℝ (Fin d))) := by
  have hne : Q ≠ R := by
    rintro rfl
    exact not_ssubset_of_subset (subset_of_mem_dyadicDecomp hP) hsub
  have hjP_lt : R.dyadicLevelOf P < R.dyadicLevelOf Q := by
    by_contra hle
    push Not at hle
    have hside : P.side ≤ Q.side := by
      rw [side_eq_of_mem_dyadicDecomp hP, side_eq_of_mem_dyadicDecomp hQ]
      exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
        (pow_le_pow_right₀ one_le_two hle)
    have hPQ : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Q :=
      subset_of_mem_dyadicDecomp_inter hP hQ hside ⟨Q.center, hsub.1 Q.center_mem, Q.center_mem⟩
    exact hsub.not_subset hPQ
  have hle_par : R.dyadicLevelOf P ≤ R.dyadicLevelOf Q - 1 := Nat.le_pred_of_lt hjP_lt
  have hside_par : (R.dyadicParent Q).side ≤ P.side := by
    rw [side_eq_of_mem_dyadicDecomp (R.dyadicParent_mem_dyadicDecomp Q),
      side_eq_of_mem_dyadicDecomp hP, R.dyadicParent_dyadicLevelOf]
    exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
      (pow_le_pow_right₀ one_le_two hle_par)
  exact subset_of_mem_dyadicDecomp_inter (R.dyadicParent_mem_dyadicDecomp Q) hP hside_par
    ⟨Q.center, R.subset_dyadicParent hQ Q.center_mem, hsub.1 Q.center_mem⟩

/-- Family $\mathcal{D}(R, E)$ of dyadic subcubes of $R$ intersecting $E$. -/
noncomputable def dyadicHit [NeZero d] (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Cube d) :=
  {Q ∈ R.dyadicDecomp | ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty}

/-- Family $\mathcal{F}(R, E)$ of maximal dyadic subcubes of $R$ disjoint from $E$. -/
noncomputable def maximalFree [NeZero d] (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Cube d) :=
  {Q' ∈ R.dyadicDecomp |
    Q' ≠ R ∧ Disjoint (Q' : Set (EuclideanSpace ℝ (Fin d))) E ∧
      ((R.dyadicParent Q' : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty}

/-- Predicate stating that $M$ is one of the largest dyadic subcubes $Q \in \mathcal{D}(R)$
disjoint from $E$. -/
def IsLargestFreeCube [NeZero d] (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d)))
    (M : Cube d) : Prop :=
  M ∈ R.dyadicDecomp ∧ Disjoint (M : Set (EuclideanSpace ℝ (Fin d))) E ∧
    ∀ Q ∈ R.dyadicDecomp, Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E → Q.side ≤ M.side

lemma pairwiseDisjoint_maximalFree [NeZero d] (R : Cube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    (R.maximalFree E).PairwiseDisjoint (fun Q : Cube d ↦ (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
  rintro Q₁ ⟨hQ₁, _, hdisj₁, hpar₁⟩ Q₂ ⟨hQ₂, _, hdisj₂, hpar₂⟩ hne
  rcases subset_or_disjoint_of_mem_dyadicDecomp hQ₁ hQ₂ with h12 | h21 | hdisj
  · exfalso
    have hss : (Q₁ : Set (EuclideanSpace ℝ (Fin d))) ⊂ Q₂ :=
      lt_of_le_of_ne h12 fun heq ↦ hne (SetLike.coe_injective heq)
    have hpar_sub := R.dyadicParent_subset_of_ssubset hQ₁ hQ₂ hss
    obtain ⟨x, hxpar, hxE⟩ := hpar₁
    exact Set.disjoint_left.mp hdisj₂ (hpar_sub hxpar) hxE
  · exfalso
    have hss : (Q₂ : Set (EuclideanSpace ℝ (Fin d))) ⊂ Q₁ :=
      lt_of_le_of_ne h21 fun heq ↦ hne (SetLike.coe_injective heq).symm
    have hpar_sub := R.dyadicParent_subset_of_ssubset hQ₂ hQ₁ hss
    obtain ⟨x, hxpar, hxE⟩ := hpar₂
    exact Set.disjoint_left.mp hdisj₁ (hpar_sub hxpar) hxE
  · exact hdisj

lemma exists_subcube_subset_ball [NeZero d] (R : Cube d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (R : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 < r) :
    ∃ Q ∈ R.dyadicDecomp, x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))) ∧
      (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball x r ∧
      min R.side (r / (2 * √(d : ℝ))) ≤ Q.side := by
  have hdpos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  by_cases hR : √(d : ℝ) * R.side ≤ r
  · refine ⟨R, R.self_mem_dyadicDecomp, hx, ?_, ?_⟩
    · intro y hy
      rw [Metric.mem_ball, dist_comm]
      exact (R.dist_lt_of_mem hx hy).trans_le hR
    · exact min_le_left _ _
  · push Not at hR
    have ht : 0 < r / (√(d : ℝ) * R.side) := div_pos hr (mul_pos hdpos R.side_pos)
    have ht_lt : r / (√(d : ℝ) * R.side) < 1 := (div_lt_one (mul_pos hdpos R.side_pos)).mpr hR
    obtain ⟨j, hj_gt, hj_le⟩ : ∃ j : ℕ, 1 / (2 : ℝ) ^ j ≤ r / (√(d : ℝ) * R.side) ∧
        r / (2 * √(d : ℝ) * R.side) ≤ 1 / (2 : ℝ) ^ j := by
      have hex : ∃ n : ℕ, (2 : ℝ) ^ n > (√(d : ℝ) * R.side) / r :=
        exists_nat_gt _ |>.imp fun n hn ↦ hn.trans_le (by exact_mod_cast (Nat.lt_two_pow_self).le)
      let j := Nat.find hex
      have hj_spec : (√(d : ℝ) * R.side) / r < (2 : ℝ) ^ j := Nat.find_spec hex
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero] at hj_spec
        rw [div_lt_one hr] at hj_spec
        linarith
      have hj_prev : (2 : ℝ) ^ (j - 1) ≤ (√(d : ℝ) * R.side) / r := by
        have hnot := Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one)
        push Not at hnot
        exact hnot
      refine ⟨j, ?_, ?_⟩
      · rw [one_div, inv_le_comm₀ (pow_pos zero_lt_two j) ht, ← one_div, one_div_div]
        exact hj_spec.le
      · have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hj_pos, pow_succ']
        have hr_pos : 0 < 2 * √(d : ℝ) * R.side := mul_pos (mul_pos zero_lt_two hdpos) R.side_pos
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [div_le_div_iff₀ hr_pos h2pos, one_mul, hpow]
        have h1 : (2 : ℝ) ^ (j - 1) * r ≤ √(d : ℝ) * R.side := (le_div_iff₀ hr).mp hj_prev
        nlinarith
    let Q := R.subcube j (R.dyadicIndex j x)
    refine ⟨Q, R.subcube_mem_dyadicDecomp j _, R.mem_subcube_dyadicIndex j hx, ?_, ?_⟩
    · intro y hy
      rw [Metric.mem_ball, dist_comm]
      have hdist := Q.dist_lt_of_mem (R.mem_subcube_dyadicIndex j hx) hy
      have hside : √(d : ℝ) * Q.side ≤ r := by
        rw [subcube_side]
        have := mul_le_mul_of_nonneg_left hj_gt (mul_pos hdpos R.side_pos).le
        rw [mul_div_cancel₀ _ (mul_pos hdpos R.side_pos).ne'] at this
        calc √(d : ℝ) * (R.side / 2 ^ j) = √(d : ℝ) * R.side * (1 / 2 ^ j) := by ring
          _ ≤ r := this
      exact hdist.trans_le hside
    · refine min_le_of_right_le ?_
      rw [subcube_side]
      have hmul := mul_le_mul_of_nonneg_left hj_le R.side_pos.le
      calc r / (2 * √(d : ℝ)) = R.side * (r / (2 * √(d : ℝ) * R.side)) := by
            field_simp [R.side_pos.ne', hdpos.ne']
        _ ≤ R.side * (1 / 2 ^ j) := hmul
        _ = R.side / 2 ^ j := by ring

lemma sdiff_closure_subset_iUnion_maximalFree [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    (R : Set (EuclideanSpace ℝ (Fin d))) \ closure E ⊆
      ⋃ Q' ∈ R.maximalFree E, (Q' : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x ⟨hxR, hxcl⟩
  have hpos_dist : 0 < Metric.infDist x E := by
    by_contra hle
    push Not at hle
    have h0 : Metric.infDist x E = 0 := le_antisymm hle Metric.infDist_nonneg
    obtain ⟨e, he⟩ := hRE
    have hneE : E.Nonempty := ⟨e, he.2⟩
    exact hxcl ((Metric.mem_closure_iff_infDist_zero hneE).mpr h0)
  obtain ⟨Q₀, hQ₀D, hxQ₀, hQ₀ball, _⟩ := R.exists_subcube_subset_ball hxR hpos_dist
  have hQ₀disj : Disjoint (Q₀ : Set (EuclideanSpace ℝ (Fin d))) E := by
    rw [Set.disjoint_left]
    intro y hyQ hyE
    have hdist : dist x y < Metric.infDist x E := Metric.mem_ball'.mp (hQ₀ball hyQ)
    exact (Metric.infDist_le_dist_of_mem hyE).not_gt hdist
  let S : Set ℕ := {j : ℕ | ∃ Q ∈ R.dyadicLevel j, x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))) ∧
    Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E}
  have hS_ne : S.Nonempty := ⟨R.dyadicLevelOf Q₀, Q₀, mem_dyadicLevel_dyadicLevelOf hQ₀D,
    hxQ₀, hQ₀disj⟩
  classical
  let j₀ := Nat.find hS_ne
  obtain ⟨Q', hQ'L, hxQ', hQ'disj⟩ := Nat.find_spec hS_ne
  have hQ'D : Q' ∈ R.dyadicDecomp := mem_iUnion.mpr ⟨j₀, hQ'L⟩
  have hneR : Q' ≠ R := by
    rintro rfl
    exact Set.disjoint_left.mp hQ'disj hRE.choose_spec.1 hRE.choose_spec.2
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have hj0 : j₀ = 0 := by omega
    have hQ'L0 : Q' ∈ R.dyadicLevel 0 := hj0 ▸ hQ'L
    rcases hQ'L0 with ⟨k, rfl⟩
    exact hneR (R.subcube_zero k)
  have hj₀_eq : R.dyadicLevelOf Q' = j₀ := by
    rcases hQ'L with ⟨k, rfl⟩
    exact R.dyadicLevelOf_subcube j₀ k
  have hpar_hit : ((R.dyadicParent Q' : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hpar_disj : Disjoint (R.dyadicParent Q' : Set (EuclideanSpace ℝ (Fin d))) E :=
      Set.disjoint_iff_inter_eq_empty.mpr hnot
    have hpar_mem : j₀ - 1 ∈ S := by
      refine ⟨R.dyadicParent Q', ?_, R.subset_dyadicParent hQ'D hxQ', hpar_disj⟩
      have := R.mem_dyadicLevel_dyadicLevelOf (R.dyadicParent_mem_dyadicDecomp Q')
      rwa [R.dyadicParent_dyadicLevelOf, hj₀_eq] at this
    exact Nat.find_min hS_ne (Nat.sub_lt hj₀_pos zero_lt_one) hpar_mem
  exact mem_biUnion ⟨hQ'D, hneR, hQ'disj, hpar_hit⟩ hxQ'

lemma isLargestFreeCube_of_volume_closure_eq_zero [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0) :
    ∃ M : Cube d, R.IsLargestFreeCube E M := by
  by_cases hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
  · have hdiff : ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E).Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnot
      have hle : volume (R : Set (EuclideanSpace ℝ (Fin d))) ≤ volume (closure E) :=
        measure_mono hnot
      rw [hE, nonpos_iff_eq_zero] at hle
      exact R.volume_pos.ne' hle
    obtain ⟨x, hxR, hxcl⟩ := hdiff
    obtain ⟨Q', hQ'F, _⟩ :=
      mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE ⟨hxR, hxcl⟩)
    let S : Set ℕ :=
      {j : ℕ | ∃ Q ∈ R.dyadicLevel j, Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E}
    have hS_ne : S.Nonempty := ⟨R.dyadicLevelOf Q', Q',
      R.mem_dyadicLevel_dyadicLevelOf hQ'F.1, hQ'F.2.2.1⟩
    classical
    let j₀ := Nat.find hS_ne
    obtain ⟨M, hML, hMdisj⟩ := Nat.find_spec hS_ne
    have hMD : M ∈ R.dyadicDecomp := mem_iUnion.mpr ⟨j₀, hML⟩
    refine ⟨M, hMD, hMdisj, fun Q hQD hQdisj ↦ ?_⟩
    have hj_mem : R.dyadicLevelOf Q ∈ S := ⟨Q, R.mem_dyadicLevel_dyadicLevelOf hQD, hQdisj⟩
    have hj₀_le : j₀ ≤ R.dyadicLevelOf Q := Nat.find_min' hS_ne hj_mem
    have hj₀_eq : R.dyadicLevelOf M = j₀ := by
      rcases hML with ⟨k, rfl⟩
      exact R.dyadicLevelOf_subcube j₀ k
    rw [side_eq_of_mem_dyadicDecomp hQD, side_eq_of_mem_dyadicDecomp hMD, hj₀_eq]
    exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
      (pow_le_pow_right₀ one_le_two hj₀_le)
  · rw [Set.not_nonempty_iff_eq_empty] at hRE
    refine ⟨R, R.self_mem_dyadicDecomp, Set.disjoint_iff_inter_eq_empty.mpr hRE, fun Q hQD _ ↦ ?_⟩
    rw [side_eq_of_mem_dyadicDecomp hQD]
    exact div_le_self R.side_pos.le (one_le_pow₀ one_le_two)

lemma side_eq_of_isLargestFreeCube [NeZero d] {R : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} {M₁ M₂ : Cube d}
    (h₁ : R.IsLargestFreeCube E M₁) (h₂ : R.IsLargestFreeCube E M₂) :
    M₁.side = M₂.side :=
  le_antisymm (h₂.2.2 M₁ h₁.1 h₁.2.1) (h₁.2.2 M₂ h₂.1 h₂.2.1)

lemma vol_eq_of_isLargestFreeCube [NeZero d] {R : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} {M₁ M₂ : Cube d}
    (h₁ : R.IsLargestFreeCube E M₁) (h₂ : R.IsLargestFreeCube E M₂) :
    M₁.vol = M₂.vol := by
  simp only [vol, side_eq_of_isLargestFreeCube h₁ h₂]

lemma maximalFree_subset_largestFree_side [NeZero d] {R : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} {M Q' : Cube d}
    (hM : R.IsLargestFreeCube E M) (hQ' : Q' ∈ R.maximalFree E) :
    Q'.side ≤ M.side :=
  hM.2.2 Q' hQ'.1 hQ'.2.2.1

lemma countable_maximalFree [NeZero d] (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    (R.maximalFree E).Countable :=
  R.countable_dyadicDecomp.mono fun _ h ↦ h.1

lemma countable_dyadicHit [NeZero d] (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    (R.dyadicHit E).Countable :=
  R.countable_dyadicDecomp.mono fun _ h ↦ h.1

lemma tsum_volume_maximalFree [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    (hE : volume (closure E) = 0) :
    ∑' Q' : R.maximalFree E, volume (Q'.1 : Set (EuclideanSpace ℝ (Fin d))) =
      volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
  have hcount : (R.maximalFree E).Countable := R.countable_maximalFree E
  have hunion_eq : volume (⋃ Q' ∈ R.maximalFree E, (Q' : Set (EuclideanSpace ℝ (Fin d)))) =
      volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
    refine le_antisymm ?_ ?_
    · refine measure_mono (iUnion₂_subset fun Q' hQ' ↦ subset_of_mem_dyadicDecomp hQ'.1)
    · calc volume (R : Set (EuclideanSpace ℝ (Fin d)))
        _ ≤ volume ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E ∪ closure E) :=
            measure_mono (fun x hx ↦ by by_cases hxE : x ∈ closure E <;> simp [hx, hxE])
        _ ≤ volume ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E) + volume (closure E) :=
            measure_union_le _ _
        _ = volume ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E) := by rw [hE, add_zero]
        _ ≤ volume (⋃ Q' ∈ R.maximalFree E, (Q' : Set (EuclideanSpace ℝ (Fin d)))) :=
            measure_mono (R.sdiff_closure_subset_iUnion_maximalFree hRE)
  rw [← hunion_eq]
  have hdisj : (R.maximalFree E).Pairwise (Function.onFun Disjoint
      (fun Q' : Cube d ↦ (Q' : Set (EuclideanSpace ℝ (Fin d))))) :=
    R.pairwiseDisjoint_maximalFree E
  rw [measure_biUnion hcount hdisj (fun Q' _ ↦ Q'.measurableSet)]

lemma subset_of_inter_dyadicHit_maximalFree [NeZero d] {R : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} {Q Q' : Cube d}
    (hQ : Q ∈ R.dyadicHit E) (hQ' : Q' ∈ R.maximalFree E)
    (hne : ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ Q').Nonempty) :
    (Q' : Set (EuclideanSpace ℝ (Fin d))) ⊆ Q := by
  rcases subset_or_disjoint_of_mem_dyadicDecomp hQ'.1 hQ.1 with h12 | h21 | hdisj
  · exact h12
  · exfalso
    obtain ⟨e, heQ, heE⟩ := hQ.2
    exact Set.disjoint_left.mp hQ'.2.2.1 (h21 heQ) heE
  · exfalso
    obtain ⟨x, hxQ, hxQ'⟩ := hne
    exact Set.disjoint_left.mp hdisj hxQ' hxQ

lemma exists_unique_ancestor_of_le [NeZero d] {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp)
    {j : ℕ} (hj : j ≤ R.dyadicLevelOf Q) :
    ∃! P ∈ R.dyadicLevel j, (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ P := by
  obtain ⟨k, hk⟩ := mem_dyadicLevel_dyadicLevelOf hQ
  refine ⟨R.subcube j (R.dyadicIndex j Q.center), ⟨⟨R.dyadicIndex j Q.center, rfl⟩, ?_⟩, ?_⟩
  · conv_lhs => rw [← hk]
    have hsub := R.subcube_subset_subcube hj k
    simpa [hk] using hsub
  · rintro P ⟨⟨k', rfl⟩, hQP⟩
    have h1 : Q.center ∈ (R.subcube j (R.dyadicIndex j Q.center) :
        Set (EuclideanSpace ℝ (Fin d))) :=
      R.mem_subcube_dyadicIndex j (subset_of_mem_dyadicDecomp hQ Q.center_mem)
    have h2 : Q.center ∈ (R.subcube j k' : Set (EuclideanSpace ℝ (Fin d))) := hQP Q.center_mem
    have hne : ¬ Disjoint (R.subcube j (R.dyadicIndex j Q.center) :
        Set (EuclideanSpace ℝ (Fin d))) (R.subcube j k') :=
      Set.not_disjoint_iff.mpr ⟨Q.center, h1, h2⟩
    by_contra hne_cube
    exact hne (R.disjoint_subcube_of_ne j fun heq ↦ hne_cube (congrArg (R.subcube j) heq.symm))

lemma dyadicLevelOf_lt_of_ssubset [NeZero d] {R Q P : Cube d}
    (hQ : Q ∈ R.dyadicDecomp) (hP : P ∈ R.dyadicDecomp)
    (hsub : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊂ P) :
    R.dyadicLevelOf P < R.dyadicLevelOf Q := by
  by_contra hle
  push Not at hle
  have hside : P.side ≤ Q.side := by
    rw [side_eq_of_mem_dyadicDecomp hP, side_eq_of_mem_dyadicDecomp hQ]
    exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
      (pow_le_pow_right₀ one_le_two hle)
  have hPQ : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Q :=
    subset_of_mem_dyadicDecomp_inter hP hQ hside ⟨Q.center, hsub.1 Q.center_mem, Q.center_mem⟩
  exact hsub.not_subset hPQ

lemma dyadicLevelOf_le_of_subset [NeZero d] {R Q P : Cube d}
    (hQ : Q ∈ R.dyadicDecomp) (hP : P ∈ R.dyadicDecomp)
    (hsub : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ P) :
    R.dyadicLevelOf P ≤ R.dyadicLevelOf Q := by
  by_cases heq : Q = P
  · subst heq; rfl
  · exact (dyadicLevelOf_lt_of_ssubset hQ hP
      (lt_of_le_of_ne hsub fun h ↦ heq (SetLike.coe_injective h))).le

end DyadicDecomposition

end Cube

end Papers.arxiv_2407_03675
