module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rainey Lyons, Grigor Nika, Adrian Muntean,
   "A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation",
   arXiv:2404.03990, https://arxiv.org/abs/2404.03990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03990.PeriodicGrid
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-!
# Periodic Kernel Discretizations on the 2D Torus Grid

This module formalizes periodic discretizations of compactly supported continuum interaction
kernels $J : \mathbb{R}^2 \to \mathbb{R}$ onto `Grid2D N` by cell averaging and point sampling,
proving nonnegativity, discrete reflection symmetry (`IsSymmetricKernel`), pointwise upper-bound
preservation, and exact discrete mass normalization $[J_h \star 1] = 1$ for cell-averaged kernels
(`arXiv:2404.03990`, Section 3.2).

## Main declarations

- `Papers.arxiv_2404_03990.torusPeriodize`: nine-tile $N h$-periodic summation of a unit-ball
  supported kernel on $[0, N h]^2$.
- `Papers.arxiv_2404_03990.cellAvgPeriodicKernel`: cell-averaged discrete periodic kernel on
  `Grid2D N`, with symmetry `isSymmetricKernel_cellAvgPeriodicKernel` and unit mass
  `discreteKernelMass_cellAvgPeriodicKernel`.
- `Papers.arxiv_2404_03990.pointSamplePeriodicKernel`: node-sampled discrete periodic kernel on
  `Grid2D N`, with symmetry `isSymmetricKernel_pointSamplePeriodicKernel`.

## Source correspondence

- Section 3.2, Eqs. (10)--(11) (`\label{Eq:CircConv_Commute}`, lines
  288--297): `isSymmetricKernel_cellAvgPeriodicKernel`,
  `isSymmetricKernel_pointSamplePeriodicKernel`, `discreteKernelMass_cellAvgPeriodicKernel`.

## Formalization Notes

None in this module; see `SolvabilityAndBenchmarks.lean` for the coarse-grid point-sampling mass
comparison.
-/

public section

namespace Papers.arxiv_2404_03990

/-- Nine-tile periodic summation $\sum_{k_1, k_2 \in \{-1,0,1\}} J(x + k_1 N h, y + k_2 N h)$
representing the $N h$-periodic extension of a unit-ball-supported kernel on $[0, N h]^2$. -/
noncomputable def torusPeriodize (N : ℕ) (h : ℝ)
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  ∑ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
    J (WithLp.toLp 2 ![x + k₁ * (N * h), y + k₂ * (N * h)])

/-- Cell-averaged periodic discrete kernel obtained by averaging `torusPeriodize` over the node
control cell $\Lambda_{q_1, q_2} = [q_1 h - h/2, q_1 h + h/2) \times [q_2 h - h/2, q_2 h + h/2)$. -/
noncomputable def cellAvgPeriodicKernel (N : ℕ) (h : ℝ)
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) (q : Grid2D N) : ℝ :=
  (h ^ 2)⁻¹ * ∫ z in meshCell 0 0 h q.1.val q.2.val, torusPeriodize N h J (z 0) (z 1)

/-- Point-sampled periodic discrete kernel obtained by evaluating `torusPeriodize` at the mesh
nodes $(q_1 h, q_2 h)$. -/
noncomputable def pointSamplePeriodicKernel (N : ℕ) (h : ℝ)
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) (q : Grid2D N) : ℝ :=
  torusPeriodize N h J (q.1.val * h) (q.2.val * h)

section PeriodicKernelBridges

theorem torusPeriodize_def (N : ℕ) (h : ℝ) (J : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    torusPeriodize N h J x y =
      ∑ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
        J (WithLp.toLp 2 ![x + k₁ * (N * h), y + k₂ * (N * h)]) := by
  delta torusPeriodize; rfl

theorem cellAvgPeriodicKernel_def (N : ℕ) (h : ℝ)
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) (q : Grid2D N) :
    cellAvgPeriodicKernel N h J q =
      (h ^ 2)⁻¹ * ∫ z in meshCell 0 0 h q.1.val q.2.val, torusPeriodize N h J (z 0) (z 1) := by
  delta cellAvgPeriodicKernel; rfl

theorem pointSamplePeriodicKernel_def (N : ℕ) (h : ℝ)
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) (q : Grid2D N) :
    pointSamplePeriodicKernel N h J q =
      torusPeriodize N h J (q.1.val * h) (q.2.val * h) := by
  delta pointSamplePeriodicKernel; rfl

private noncomputable def euclid2EquivProdK : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclid2EquivProdK :
    MeasureTheory.MeasurePreserving euclid2EquivProdK
      MeasureTheory.volume MeasureTheory.volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private def rect2DK (A B : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ A ∧ z 1 ∈ B}

private lemma measurableSet_rect2DK {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (rect2DK A B) :=
  euclid2EquivProdK.measurable (hA.prod hB)

private lemma volume_rect2DK {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasureTheory.volume (rect2DK A B) =
      MeasureTheory.volume A * MeasureTheory.volume B := by
  have hpre : rect2DK A B = euclid2EquivProdK ⁻¹' (A ×ˢ B) := rfl
  rw [hpre,
    measurePreserving_euclid2EquivProdK.measure_preimage (hA.prod hB).nullMeasurableSet]
  exact MeasureTheory.Measure.prod_prod A B

private lemma finset_Icc_neg_one_one : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide

private lemma sum_Icc_neg_one_one (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) 1, f k = f (-1) + f 0 + f 1 := by
  rw [finset_Icc_neg_one_one]
  simp [add_assoc]

private lemma norm_sq_toLp_pair (x y : ℝ) :
    ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma one_le_norm_toLp_of_left {x y : ℝ} (hx : 1 ≤ |x|) :
    1 ≤ ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hsq : 1 ^ 2 ≤ ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [norm_sq_toLp_pair]
    have hx2 : 1 ≤ x ^ 2 := by
      have := mul_le_mul hx hx (by positivity) (abs_nonneg x)
      simpa [sq_abs, sq] using this
    linarith [sq_nonneg y]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))]

private lemma one_le_norm_toLp_of_right {x y : ℝ} (hy : 1 ≤ |y|) :
    1 ≤ ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hsq : 1 ^ 2 ≤ ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [norm_sq_toLp_pair]
    have hy2 : 1 ≤ y ^ 2 := by
      have := mul_le_mul hy hy (by positivity) (abs_nonneg y)
      simpa [sq_abs, sq] using this
    linarith [sq_nonneg x]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))]

private lemma sum_Icc_reflect {N : ℕ} {L : ℝ} (hL : 2 ≤ L) {g : ℝ → ℝ}
    (hg : ∀ t, 1 ≤ |t| → g t = 0) (a : ZMod N) {x : ℝ}
    (hx : a ≠ 0 → 0 ≤ x ∧ x ≤ L) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) 1, g ((if a = 0 then -x else L - x) + k * L) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) 1, g (-(x + k * L)) := by
  rw [sum_Icc_neg_one_one, sum_Icc_neg_one_one]
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    have h1 : -x + (-1 : ℤ) * L = -(x + (1 : ℤ) * L) := by push_cast; ring
    have h2 : -x + (0 : ℤ) * L = -(x + (0 : ℤ) * L) := by push_cast; ring
    have h3 : -x + (1 : ℤ) * L = -(x + (-1 : ℤ) * L) := by push_cast; ring
    rw [h1, h2, h3]
    ring
  · simp only [ha, ↓reduceIte]
    obtain ⟨hx0, hxL⟩ := hx ha
    have h1 : L - x + (-1 : ℤ) * L = -(x + (0 : ℤ) * L) := by push_cast; ring
    have h2 : L - x + (0 : ℤ) * L = -(x + (-1 : ℤ) * L) := by push_cast; ring
    have h3 : g (L - x + (1 : ℤ) * L) = 0 := by
      apply hg
      rw [abs_of_nonneg (by push_cast; linarith)]
      push_cast
      linarith
    have h4 : g (-(x + (1 : ℤ) * L)) = 0 := by
      apply hg
      rw [abs_neg, abs_of_nonneg (by push_cast; linarith)]
      push_cast
      linarith
    rw [h1, h2, h3, h4]
    ring

private lemma torusPeriodize_reflect {N : ℕ} {h : ℝ} (hL : 2 ≤ N * h)
    {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hJ_supp : ∀ v, 1 ≤ ‖v‖ → J v = 0) (hJ_symm : ∀ v, J (-v) = J v)
    (q : Grid2D N) {x y : ℝ}
    (hx : q.1 ≠ 0 → 0 ≤ x ∧ x ≤ N * h) (hy : q.2 ≠ 0 → 0 ≤ y ∧ y ≤ N * h) :
    torusPeriodize N h J (if q.1 = 0 then -x else N * h - x)
        (if q.2 = 0 then -y else N * h - y) =
      torusPeriodize N h J x y := by
  set y' : ℝ := if q.2 = 0 then -y else N * h - y
  rw [torusPeriodize_def]
  have hstep1 : ∑ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
      J (WithLp.toLp 2 ![(if q.1 = 0 then -x else N * h - x) + k₁ * (N * h),
        y' + k₂ * (N * h)]) =
      ∑ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
        J (WithLp.toLp 2 ![-(x + k₁ * (N * h)), y' + k₂ * (N * h)]) := by
    refine sum_Icc_reflect
      (g := fun t ↦ ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
        J (WithLp.toLp 2 ![t, y' + k₂ * (N * h)]))
      hL (fun t ht ↦ ?_) q.1 hx
    refine Finset.sum_eq_zero fun k₂ _ ↦ hJ_supp _ (one_le_norm_toLp_of_left ht)
  rw [hstep1]
  have hstep2 : ∀ k₁ ∈ Finset.Icc (-1 : ℤ) 1,
      ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
        J (WithLp.toLp 2 ![-(x + k₁ * (N * h)), y' + k₂ * (N * h)]) =
      ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
        J (WithLp.toLp 2 ![-(x + k₁ * (N * h)), -(y + k₂ * (N * h))]) := fun k₁ _ ↦
    sum_Icc_reflect
      (g := fun s ↦ J (WithLp.toLp 2 ![-(x + k₁ * (N * h)), s]))
      hL (fun s hs ↦ hJ_supp _ (one_le_norm_toLp_of_right hs)) q.2 hy
  rw [Finset.sum_congr rfl hstep2, torusPeriodize_def]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  have hneg : (WithLp.toLp 2 ![-(x + k₁ * (N * h)), -(y + k₂ * (N * h))] :
      EuclideanSpace ℝ (Fin 2)) =
      -WithLp.toLp 2 ![x + k₁ * (N * h), y + k₂ * (N * h)] := by
    ext i
    fin_cases i <;> simp
  rw [hneg, hJ_symm]

/-- Nonnegativity of $J$ implies nonnegativity of `torusPeriodize`. -/
theorem torusPeriodize_nonneg (N : ℕ) (h : ℝ) {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hJ : ∀ x, 0 ≤ J x) (x y : ℝ) : 0 ≤ torusPeriodize N h J x y := by
  rw [torusPeriodize_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hJ _

/-- Nonnegativity of $J$ implies nonnegativity of the cell-averaged periodic discrete kernel. -/
theorem cellAvgPeriodicKernel_nonneg (N : ℕ) (h : ℝ)
    {J : EuclideanSpace ℝ (Fin 2) → ℝ} (hJ : ∀ x, 0 ≤ J x) (q : Grid2D N) :
    0 ≤ cellAvgPeriodicKernel N h J q := by
  rw [cellAvgPeriodicKernel_def]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg h))
    (MeasureTheory.integral_nonneg fun z ↦ torusPeriodize_nonneg N h hJ (z 0) (z 1))

/-- Nonnegativity of $J$ implies nonnegativity of the point-sampled periodic discrete kernel. -/
theorem pointSamplePeriodicKernel_nonneg (N : ℕ) (h : ℝ)
    {J : EuclideanSpace ℝ (Fin 2) → ℝ} (hJ : ∀ x, 0 ≤ J x) (q : Grid2D N) :
    0 ≤ pointSamplePeriodicKernel N h J q := by
  rw [pointSamplePeriodicKernel_def]
  exact torusPeriodize_nonneg N h hJ _ _

/-- Point-sampling a centrally symmetric kernel supported in the unit ball yields an even discrete
kernel on `Grid2D N` whenever $h > 0$ and $N h \ge 2$. -/
theorem isSymmetricKernel_pointSamplePeriodicKernel {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (hL : 2 ≤ N * h) {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hJ_supp : ∀ x, 1 ≤ ‖x‖ → J x = 0) (hJ_symm : ∀ x, J (-x) = J x) :
    IsSymmetricKernel (pointSamplePeriodicKernel N h J) := by
  rw [isSymmetricKernel_iff]
  intro q
  simp only [pointSamplePeriodicKernel_def, Prod.fst_neg, Prod.snd_neg]
  have hcoord : ∀ a : ZMod N, ((-a).val : ℝ) * h =
      if a = 0 then -(a.val * h) else N * h - a.val * h := fun a ↦ by
    rw [ZMod.neg_val]
    split_ifs with ha
    · subst ha; simp
    · rw [Nat.cast_sub a.val_lt.le]
      ring
  rw [hcoord q.1, hcoord q.2]
  refine torusPeriodize_reflect hL hJ_supp hJ_symm q ?_ ?_
  · intro _
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast q.1.val_lt.le) hh.le⟩
  · intro _
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast q.2.val_lt.le) hh.le⟩

private lemma openRect_ae_eq_meshCell (h : ℝ) (i j : ℕ) :
    rect2DK (Set.Ioo ((0 : ℝ) + (i : ℝ) * h - h / 2) ((0 : ℝ) + (i : ℝ) * h + h / 2))
      (Set.Ioo ((0 : ℝ) + (j : ℝ) * h - h / 2) ((0 : ℝ) + (j : ℝ) * h + h / 2))
      =ᵐ[MeasureTheory.volume] meshCell 0 0 h i j := by
  set a₁ : ℝ := (0 : ℝ) + (i : ℝ) * h - h / 2
  set b₁ : ℝ := (0 : ℝ) + (i : ℝ) * h + h / 2
  set a₂ : ℝ := (0 : ℝ) + (j : ℝ) * h - h / 2
  set b₂ : ℝ := (0 : ℝ) + (j : ℝ) * h + h / 2
  have hsub : rect2DK (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) ⊆ meshCell 0 0 h i j := by
    intro z hz
    rw [mem_meshCell]
    exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
  have hdiff_sub : meshCell 0 0 h i j \ rect2DK (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) ⊆
      rect2DK {a₁} (Set.Ico a₂ b₂) ∪ rect2DK (Set.Ico a₁ b₁) {a₂} := by
    intro z hz
    rw [Set.mem_sdiff, mem_meshCell] at hz
    rcases hz with ⟨⟨h1, h2⟩, hnot⟩
    by_cases heq1 : z 0 = a₁
    · left; exact ⟨heq1, h2⟩
    · right
      refine ⟨h1, ?_⟩
      by_contra hne2
      apply hnot
      exact ⟨⟨lt_of_le_of_ne h1.1 (Ne.symm heq1), h1.2⟩,
        ⟨lt_of_le_of_ne h2.1 (Ne.symm hne2), h2.2⟩⟩
  have hvol1 : MeasureTheory.volume (rect2DK {a₁} (Set.Ico a₂ b₂)) = 0 := by
    rw [volume_rect2DK (measurableSet_singleton a₁) measurableSet_Ico,
      MeasureTheory.measure_singleton, zero_mul]
  have hvol2 : MeasureTheory.volume (rect2DK (Set.Ico a₁ b₁) {a₂}) = 0 := by
    rw [volume_rect2DK measurableSet_Ico (measurableSet_singleton a₂),
      MeasureTheory.measure_singleton, mul_zero]
  have hvol_diff : MeasureTheory.volume
      (meshCell 0 0 h i j \ rect2DK (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) = 0 :=
    le_antisymm ((MeasureTheory.measure_mono hdiff_sub).trans
      ((MeasureTheory.measure_union_le _ _).trans (by rw [hvol1, hvol2, add_zero]))) zero_le
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub, MeasureTheory.measure_empty], hvol_diff⟩

/-- Cell-averaging a centrally symmetric kernel supported in the unit ball over the node-centered
control volumes yields an even discrete kernel on `Grid2D N` whenever $h > 0$ and $N h \ge 2$. -/
theorem isSymmetricKernel_cellAvgPeriodicKernel {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (hL : 2 ≤ N * h) {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hJ_supp : ∀ x, 1 ≤ ‖x‖ → J x = 0) (hJ_symm : ∀ x, J (-x) = J x) :
    IsSymmetricKernel (cellAvgPeriodicKernel N h J) := by
  rw [isSymmetricKernel_iff]
  intro q
  rw [cellAvgPeriodicKernel_def, cellAvgPeriodicKernel_def]
  congr 1
  set Uneg : Set (EuclideanSpace ℝ (Fin 2)) :=
    rect2DK (Set.Ioo ((0 : ℝ) + ((-q).1.val : ℝ) * h - h / 2)
        ((0 : ℝ) + ((-q).1.val : ℝ) * h + h / 2))
      (Set.Ioo ((0 : ℝ) + ((-q).2.val : ℝ) * h - h / 2)
        ((0 : ℝ) + ((-q).2.val : ℝ) * h + h / 2))
  set Upos : Set (EuclideanSpace ℝ (Fin 2)) :=
    rect2DK (Set.Ioo ((0 : ℝ) + (q.1.val : ℝ) * h - h / 2)
        ((0 : ℝ) + (q.1.val : ℝ) * h + h / 2))
      (Set.Ioo ((0 : ℝ) + (q.2.val : ℝ) * h - h / 2)
        ((0 : ℝ) + (q.2.val : ℝ) * h + h / 2))
  rw [← MeasureTheory.setIntegral_congr_set (openRect_ae_eq_meshCell h (-q).1.val (-q).2.val),
    ← MeasureTheory.setIntegral_congr_set (openRect_ae_eq_meshCell h q.1.val q.2.val)]
  set c : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![if q.1 = 0 then 0 else N * h, if q.2 = 0 then 0 else N * h]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).trans (MeasurableEquiv.addLeft c)
  have hmp_neg : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2)))
      MeasureTheory.volume MeasureTheory.volume :=
    (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).measurePreserving
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    hmp_neg.trans (MeasureTheory.measurePreserving_add_left MeasureTheory.volume c)
  have hc0 : c 0 = if q.1 = 0 then 0 else N * h := by simp [c]
  have hc1 : c 1 = if q.2 = 0 then 0 else N * h := by simp [c]
  have he0 : ∀ z : EuclideanSpace ℝ (Fin 2), (e z) 0 = if q.1 = 0 then -z 0 else N * h - z 0 :=
    fun z ↦ by
      change (c + -z) 0 = _
      simp only [PiLp.add_apply, PiLp.neg_apply, hc0]
      split_ifs <;> ring
  have he1 : ∀ z : EuclideanSpace ℝ (Fin 2), (e z) 1 = if q.2 = 0 then -z 1 else N * h - z 1 :=
    fun z ↦ by
      change (c + -z) 1 = _
      simp only [PiLp.add_apply, PiLp.neg_apply, hc1]
      split_ifs <;> ring
  have hpre_set : e ⁻¹' Uneg = Upos := by
    ext z
    simp only [Set.mem_preimage, Uneg, Upos, rect2DK, Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg]
    have hcoord : ∀ (a : ZMod N) (t : ℝ),
        (if a = 0 then -t else N * h - t) ∈
          Set.Ioo ((0 : ℝ) + ((-a).val : ℝ) * h - h / 2)
            ((0 : ℝ) + ((-a).val : ℝ) * h + h / 2) ↔
        t ∈ Set.Ioo ((0 : ℝ) + (a.val : ℝ) * h - h / 2)
          ((0 : ℝ) + (a.val : ℝ) * h + h / 2) := fun a t ↦ by
      rw [ZMod.neg_val]
      split_ifs with ha
      · subst ha
        simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add, zero_sub, Set.mem_Ioo]
        constructor <;> intro ht <;> constructor <;> linarith
      · rw [Nat.cast_sub a.val_lt.le]
        simp only [Set.mem_Ioo]
        constructor <;> intro ht <;> constructor <;> linarith
    rw [he0 z, he1 z, hcoord q.1 (z 0), hcoord q.2 (z 1)]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ Uneg, hpre_set]
  refine MeasureTheory.setIntegral_congr_fun
    (measurableSet_rect2DK measurableSet_Ioo measurableSet_Ioo) fun z hz ↦ ?_
  rw [he0 z, he1 z]
  have hz_bound : ∀ (a : ZMod N) (t : ℝ),
      t ∈ Set.Ioo ((0 : ℝ) + (a.val : ℝ) * h - h / 2)
        ((0 : ℝ) + (a.val : ℝ) * h + h / 2) →
      a ≠ 0 → 0 ≤ t ∧ t ≤ N * h := fun a t ht ha ↦ by
    have hpos_val : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr (by rwa [ZMod.val_ne_zero])
    have hle_val : a.val + 1 ≤ N := a.val_lt
    have h1 : (1 : ℝ) * h ≤ (a.val : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hpos_val) hh.le
    have h2 : ((a.val : ℝ) + 1) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle_val) hh.le
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact torusPeriodize_reflect hL hJ_supp hJ_symm q
    (hz_bound q.1 (z 0) hz.1) (hz_bound q.2 (z 1) hz.2)

private lemma torusPeriodize_le_of_le {N : ℕ} {h : ℝ} (hL : 2 ≤ N * h)
    {J : EuclideanSpace ℝ (Fin 2) → ℝ} (hJ_supp : ∀ x, 1 ≤ ‖x‖ → J x = 0)
    {M : ℝ} (hM : ∀ x, J x ≤ M) (hM0 : 0 ≤ M) (x y : ℝ) :
    torusPeriodize N h J x y ≤ M := by
  let S : Finset (ℤ × ℤ) := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1
  let term : ℤ × ℤ → ℝ := fun k ↦
    J (WithLp.toLp 2 ![x + k.1 * (N * h), y + k.2 * (N * h)])
  have hsum : torusPeriodize N h J x y = ∑ k ∈ S, term k := by
    rw [torusPeriodize_def, Finset.sum_product]
  rw [hsum]
  by_cases hex : ∃ k ∈ S, ‖(WithLp.toLp 2 ![x + k.1 * (N * h), y + k.2 * (N * h)] :
      EuclideanSpace ℝ (Fin 2))‖ < 1
  · rcases hex with ⟨k₀, hk₀, hnorm₀⟩
    have hzero : ∀ k ∈ S, k ≠ k₀ → term k = 0 := by
      intro k _ hne
      apply hJ_supp
      by_contra! hlt
      apply hne
      have hx1 : |x + k.1 * (N * h)| < 1 := by
        by_contra! hge
        linarith [one_le_norm_toLp_of_left (y := y + k.2 * (N * h)) hge]
      have hx0 : |x + k₀.1 * (N * h)| < 1 := by
        by_contra! hge
        linarith [one_le_norm_toLp_of_left (y := y + k₀.2 * (N * h)) hge]
      have hy1 : |y + k.2 * (N * h)| < 1 := by
        by_contra! hge
        linarith [one_le_norm_toLp_of_right (x := x + k.1 * (N * h)) hge]
      have hy0 : |y + k₀.2 * (N * h)| < 1 := by
        by_contra! hge
        linarith [one_le_norm_toLp_of_right (x := x + k₀.1 * (N * h)) hge]
      have hk1 : k.1 = k₀.1 := by
        by_contra hk1
        have hdiff : 1 ≤ |(k.1 - k₀.1 : ℝ)| := by
          have : (1 : ℤ) ≤ |k.1 - k₀.1| := Int.one_le_abs (sub_ne_zero.mpr hk1)
          exact_mod_cast this
        have hmul : 2 ≤ |(k.1 - k₀.1 : ℝ) * (N * h)| := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ) * h by linarith)]
          nlinarith
        have htri : |(k.1 - k₀.1 : ℝ) * (N * h)| ≤
            |x + k.1 * (N * h)| + |x + k₀.1 * (N * h)| := by
          have heq : (k.1 - k₀.1 : ℝ) * (N * h) =
              (x + k.1 * (N * h)) - (x + k₀.1 * (N * h)) := by ring
          rw [heq]
          exact abs_sub _ _
        linarith
      have hk2 : k.2 = k₀.2 := by
        by_contra hk2
        have hdiff : 1 ≤ |(k.2 - k₀.2 : ℝ)| := by
          have : (1 : ℤ) ≤ |k.2 - k₀.2| := Int.one_le_abs (sub_ne_zero.mpr hk2)
          exact_mod_cast this
        have hmul : 2 ≤ |(k.2 - k₀.2 : ℝ) * (N * h)| := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ) * h by linarith)]
          nlinarith
        have htri : |(k.2 - k₀.2 : ℝ) * (N * h)| ≤
            |y + k.2 * (N * h)| + |y + k₀.2 * (N * h)| := by
          have heq : (k.2 - k₀.2 : ℝ) * (N * h) =
              (y + k.2 * (N * h)) - (y + k₀.2 * (N * h)) := by ring
          rw [heq]
          exact abs_sub _ _
        linarith
      exact Prod.ext hk1 hk2
    rw [Finset.sum_eq_single k₀ hzero (fun hnot ↦ (hnot hk₀).elim)]
    exact hM _
  · push Not at hex
    have hall : ∀ k ∈ S, term k = 0 := fun k hk ↦ hJ_supp _ (hex k hk)
    rw [Finset.sum_eq_zero hall]
    exact hM0

/-- Pointwise upper bound $J \le M$ transfers to `cellAvgPeriodicKernel N h J q ≤ M` whenever
$h > 0$, $N h \ge 2$, and $J$ is nonnegative and supported in the unit ball. -/
theorem cellAvgPeriodicKernel_le_of_le {N : ℕ} {h : ℝ} (hh : 0 < h)
    (hL : 2 ≤ N * h) {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hJ_nonneg : ∀ x, 0 ≤ J x) (hJ_supp : ∀ x, 1 ≤ ‖x‖ → J x = 0)
    {M : ℝ} (hM : ∀ x, J x ≤ M) (hM0 : 0 ≤ M) (q : Grid2D N) :
    cellAvgPeriodicKernel N h J q ≤ M := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hvol_lt : MeasureTheory.volume (meshCell 0 0 h q.1.val q.2.val) < ⊤ := by
    rw [volume_meshCell 0 0 hh]
    exact ENNReal.ofReal_lt_top
  have hnorm_bound : ∀ z ∈ meshCell 0 0 h q.1.val q.2.val,
      ‖torusPeriodize N h J (z 0) (z 1)‖ ≤ M := fun z _ ↦ by
    rw [Real.norm_of_nonneg (torusPeriodize_nonneg N h hJ_nonneg (z 0) (z 1))]
    exact torusPeriodize_le_of_le hL hJ_supp hM hM0 (z 0) (z 1)
  have hint_le : ‖∫ z in meshCell 0 0 h q.1.val q.2.val, torusPeriodize N h J (z 0) (z 1)‖ ≤
      M * h ^ 2 := by
    simpa [volume_real_meshCell 0 0 hh] using
      MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hnorm_bound
  have hint_le' : ∫ z in meshCell 0 0 h q.1.val q.2.val, torusPeriodize N h J (z 0) (z 1) ≤
      M * h ^ 2 :=
    (le_abs_self _).trans hint_le
  rw [cellAvgPeriodicKernel_def]
  calc
    (h ^ 2)⁻¹ * ∫ z in meshCell 0 0 h q.1.val q.2.val, torusPeriodize N h J (z 0) (z 1)
        ≤ (h ^ 2)⁻¹ * (M * h ^ 2) :=
      mul_le_mul_of_nonneg_left hint_le' (inv_nonneg.mpr hh2.le)
    _ = M := by field_simp

private lemma iUnion_Ico_fin : ∀ (n : ℕ) [NeZero n] {h : ℝ} (_hh : 0 < h),
    (⋃ i : Fin n, Set.Ico ((0 : ℝ) + i.1 * h - h / 2) (0 + i.1 * h + h / 2)) =
      Set.Ico (-h / 2) ((n : ℝ) * h - h / 2)
  | 0, h0, _, _ => (h0.out rfl).elim
  | 1, _, h, _ => by
    ext t
    simp only [Set.mem_iUnion, Fin.exists_fin_one, Fin.val_zero, Nat.cast_zero, zero_add,
      Nat.cast_one, one_mul]
    exact Iff.of_eq (by ring_nf)
  | n + 2, _, h, hh => by
    have _ : NeZero (n + 1) := inferInstance
    ext t
    rw [Set.mem_iUnion, Fin.exists_fin_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    have hIH := Set.ext_iff.mp (iUnion_Ico_fin (n + 1) hh) t
    simp only [Set.mem_iUnion] at hIH
    rw [hIH]
    have hunion : Set.Ico (-h / 2) (((n + 1 : ℕ) : ℝ) * h - h / 2) ∪
        Set.Ico (0 + ((n + 1 : ℕ) : ℝ) * h - h / 2) (0 + ((n + 1 : ℕ) : ℝ) * h + h / 2) =
        Set.Ico (-h / 2) (((n + 2 : ℕ) : ℝ) * h - h / 2) := by
      have h1 : (0 : ℝ) + ((n + 1 : ℕ) : ℝ) * h - h / 2 = ((n + 1 : ℕ) : ℝ) * h - h / 2 := by ring
      have h2 : (0 : ℝ) + ((n + 1 : ℕ) : ℝ) * h + h / 2 = ((n + 2 : ℕ) : ℝ) * h - h / 2 := by
        push_cast; ring
      rw [h1, h2]
      have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * h := by positivity
      exact Set.Ico_union_Ico_eq_Ico (by linarith) (by push_cast; linarith)
    exact (Set.ext_iff.mp hunion t).trans Iff.rfl

private lemma iUnion_meshCell_origin {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) :
    (⋃ p : Fin N × Fin N, meshCell 0 0 h p.1.1 p.2.1) =
      rect2DK (Set.Ico (-h / 2) (N * h - h / 2)) (Set.Ico (-h / 2) (N * h - h / 2)) := by
  ext z
  simp only [Set.mem_iUnion, Prod.exists, mem_meshCell, exists_and_left, exists_and_right, rect2DK,
    Set.mem_ofPred_eq]
  have hU := Set.ext_iff.mp (iUnion_Ico_fin N hh)
  have h0 := hU (z 0)
  have h1 := hU (z 1)
  simp only [Set.mem_iUnion] at h0 h1
  exact and_congr h0 h1

/-- When $h > 0$, $N h \ge 2$, $J$ vanishes outside the unit ball, and $\int_{\mathbb{R}^2} J = 1$,
the cell-averaged periodic discrete kernel has exact discrete mass $[J_h \star 1] = 1$. -/
theorem discreteKernelMass_cellAvgPeriodicKernel {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (hL : 2 ≤ N * h) {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hJ_supp : ∀ x, 1 ≤ ‖x‖ → J x = 0) (hInt : ∫ x, J x = 1) :
    discreteKernelMass h (cellAvgPeriodicKernel N h J) = 1 := by
  have hJ_int : MeasureTheory.Integrable J := by
    by_contra hni
    rw [MeasureTheory.integral_undef hni] at hInt
    norm_num at hInt
  let shiftVec : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![k.1 * (N * h), k.2 * (N * h)]
  let S : Finset (ℤ × ℤ) := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1
  have htorus_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      torusPeriodize N h J (z 0) (z 1) = ∑ k ∈ S, J (z + shiftVec k) := fun z ↦ by
    simp only [torusPeriodize_def, S, Finset.sum_product]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ congrArg J ?_
    ext i
    fin_cases i <;> simp [shiftVec]
  have hJ_shift_int : ∀ k : ℤ × ℤ,
      MeasureTheory.Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ J (z + shiftVec k)) := by
    intro k
    let ek : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      MeasurableEquiv.addRight (shiftVec k)
    have hmpk : MeasureTheory.MeasurePreserving ek MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_add_right MeasureTheory.volume (shiftVec k)
    exact (hmpk.integrable_comp_emb ek.measurableEmbedding).mpr hJ_int
  have hfin_int : ∀ T : Finset (ℤ × ℤ),
      MeasureTheory.Integrable
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ∑ k ∈ T, J (z + shiftVec k)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.integrable_zero _ _ _
    | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hJ_shift_int a).add ih
  have htorus_int : MeasureTheory.Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ torusPeriodize N h J (z 0) (z 1)) := by
    simp_rw [htorus_eq]
    exact hfin_int S
  have havg : cellAvgPeriodicKernel N h J =
      cellAverageInit N 0 0 h (fun z ↦ torusPeriodize N h J (z 0) (z 1)) :=
    funext fun q ↦ by rw [cellAvgPeriodicKernel_def, cellAverageInit_def]
  have hmass_eq : discreteKernelMass h (cellAvgPeriodicKernel N h J) =
      ∫ z in ⋃ p : Fin N × Fin N, meshCell 0 0 h p.1.1 p.2.1,
        torusPeriodize N h J (z 0) (z 1) := by
    rw [discreteKernelMass_def, havg]
    exact mul_sum_cellAverageInit_eq_setIntegral hh fun p ↦ htorus_int.integrableOn
  set L : ℝ := N * h
  set D₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    rect2DK (Set.Ico (-h / 2) (L - h / 2)) (Set.Ico (-h / 2) (L - h / 2))
  rw [hmass_eq, iUnion_meshCell_origin hh]
  change ∫ z in D₀, torusPeriodize N h J (z 0) (z 1) = 1
  simp_rw [htorus_eq]
  have hsum_int : ∀ T : Finset (ℤ × ℤ),
      (∫ z in D₀, ∑ k ∈ T, J (z + shiftVec k)) = ∑ k ∈ T, ∫ z in D₀, J (z + shiftVec k) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, MeasureTheory.integral_zero]
    | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hJ_shift_int a).integrableOn
        (hfin_int T).integrableOn, ih]
  rw [hsum_int S]
  let tile : ℤ × ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    rect2DK (Set.Ico (-h / 2 + k.1 * L) (L - h / 2 + k.1 * L))
      (Set.Ico (-h / 2 + k.2 * L) (L - h / 2 + k.2 * L))
  have htile_int : ∀ k ∈ S,
      ∫ z in D₀, J (z + shiftVec k) = ∫ w in tile k, J w := by
    intro k _
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      MeasurableEquiv.addRight (shiftVec k)
    have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_add_right MeasureTheory.volume (shiftVec k)
    have hpre : e ⁻¹' tile k = D₀ := by
      ext z
      change (z + shiftVec k).ofLp 0 ∈ Set.Ico (-h / 2 + k.1 * L) (L - h / 2 + k.1 * L) ∧
        (z + shiftVec k).ofLp 1 ∈ Set.Ico (-h / 2 + k.2 * L) (L - h / 2 + k.2 * L) ↔
        z.ofLp 0 ∈ Set.Ico (-h / 2) (L - h / 2) ∧ z.ofLp 1 ∈ Set.Ico (-h / 2) (L - h / 2)
      simp only [PiLp.add_apply, Set.mem_Ico]
      have hs0 : (shiftVec k) 0 = k.1 * L := by simp [shiftVec, L]
      have hs1 : (shiftVec k) 1 = k.2 * L := by simp [shiftVec, L]
      rw [hs0, hs1]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding J (tile k)
  rw [Finset.sum_congr rfl htile_int]
  have hdisj_1d : ∀ {a b : ℤ}, a ≠ b →
      Disjoint (Set.Ico (-h / 2 + a * L) (L - h / 2 + a * L))
        (Set.Ico (-h / 2 + b * L) (L - h / 2 + b * L)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro t hta htb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hmul : ((a : ℝ) + 1) * L ≤ (b : ℝ) * L :=
        mul_le_mul_of_nonneg_right hab' (by linarith)
      linarith [hta.2, htb.1]
    · have hab' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hmul : ((b : ℝ) + 1) * L ≤ (a : ℝ) * L :=
        mul_le_mul_of_nonneg_right hab' (by linarith)
      linarith [htb.2, hta.1]
  have hdisj : (S : Set (ℤ × ℤ)).PairwiseDisjoint tile := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    by_cases h1 : k₁.1 = k₂.1
    · have h2 : k₁.2 ≠ k₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (hdisj_1d h2) hw₁.2 hw₂.2
    · exact Set.disjoint_left.mp (hdisj_1d h1) hw₁.1 hw₂.1
  rw [← MeasureTheory.integral_biUnion_finset S
    (fun k _ ↦ measurableSet_rect2DK measurableSet_Ico measurableSet_Ico) hdisj
    (fun k _ ↦ hJ_int.integrableOn)]
  set B : Set (EuclideanSpace ℝ (Fin 2)) :=
    rect2DK (Set.Ico (-h / 2 - L) (2 * L - h / 2)) (Set.Ico (-h / 2 - L) (2 * L - h / 2))
  have hunion_1d : (⋃ k ∈ Finset.Icc (-1 : ℤ) 1,
      Set.Ico (-h / 2 + k * L) (L - h / 2 + k * L)) = Set.Ico (-h / 2 - L) (2 * L - h / 2) := by
    have hL0 : 0 ≤ L := by linarith
    have hm1 : Set.Ico (-h / 2 + (-1 : ℤ) * L) (L - h / 2 + (-1 : ℤ) * L) =
        Set.Ico (-h / 2 - L) (-h / 2) := by
      congr 1 <;> (push_cast; ring)
    have h0 : Set.Ico (-h / 2 + (0 : ℤ) * L) (L - h / 2 + (0 : ℤ) * L) =
        Set.Ico (-h / 2) (L - h / 2) := by
      congr 1 <;> (push_cast; ring)
    have hp1 : Set.Ico (-h / 2 + (1 : ℤ) * L) (L - h / 2 + (1 : ℤ) * L) =
        Set.Ico (L - h / 2) (2 * L - h / 2) := by
      congr 1 <;> (push_cast; ring)
    ext t
    simp only [finset_Icc_neg_one_one, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
      exists_prop]
    have hu12 : Set.Ico (-h / 2 - L) (-h / 2) ∪ Set.Ico (-h / 2) (L - h / 2) =
        Set.Ico (-h / 2 - L) (L - h / 2) :=
      Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    have hu123 : Set.Ico (-h / 2 - L) (L - h / 2) ∪ Set.Ico (L - h / 2) (2 * L - h / 2) =
        Set.Ico (-h / 2 - L) (2 * L - h / 2) :=
      Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    rw [← hu123, ← hu12]
    simp only [Set.mem_union]
    constructor
    · rintro ⟨k, rfl | rfl | rfl, hk⟩
      · left; left; rwa [hm1] at hk
      · left; right; rwa [h0] at hk
      · right; rwa [hp1] at hk
    · rintro ((hk | hk) | hk)
      · exact ⟨-1, Or.inl rfl, by rwa [hm1]⟩
      · exact ⟨0, Or.inr (Or.inl rfl), by rwa [h0]⟩
      · exact ⟨1, Or.inr (Or.inr rfl), by rwa [hp1]⟩
  have hunion : (⋃ k ∈ S, tile k) = B := by
    ext w
    simp only [S, Finset.mem_product, Set.mem_iUnion, Prod.exists, tile, B, rect2DK,
      Set.mem_ofPred_eq]
    have hw0 := Set.ext_iff.mp hunion_1d (w 0)
    have hw1 := Set.ext_iff.mp hunion_1d (w 1)
    simp only [Set.mem_iUnion] at hw0 hw1
    rw [← hw0, ← hw1]
    constructor
    · rintro ⟨k₁, k₂, ⟨hk₁, hk₂⟩, h0, h1⟩
      exact ⟨⟨k₁, hk₁, h0⟩, ⟨k₂, hk₂, h1⟩⟩
    · rintro ⟨⟨k₁, hk₁, h0⟩, ⟨k₂, hk₂, h1⟩⟩
      exact ⟨k₁, k₂, ⟨hk₁, hk₂⟩, h0, h1⟩
  rw [hunion]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hh_le_L : h ≤ L := by
    simpa [L] using mul_le_mul_of_nonneg_right hN1 hh.le
  have hcompl : ∀ w ∉ B, J w = 0 := by
    intro w hw
    apply hJ_supp
    have hcoord : ¬(w 0 ∈ Set.Ico (-h / 2 - L) (2 * L - h / 2)) ∨
        ¬(w 1 ∈ Set.Ico (-h / 2 - L) (2 * L - h / 2)) := by
      by_contra! hboth
      exact hw hboth
    have hbound : ∀ t : ℝ, t ∉ Set.Ico (-h / 2 - L) (2 * L - h / 2) → 1 ≤ |t| := by
      intro t ht
      rw [Set.mem_Ico, not_and_or, not_le, not_lt] at ht
      rcases ht with hlt | hge
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    have htoLp : w = WithLp.toLp 2 ![w 0, w 1] := by
      ext i
      fin_cases i <;> simp
    rw [htoLp]
    rcases hcoord with hw0 | hw1
    · exact one_le_norm_toLp_of_left (hbound (w 0) hw0)
    · exact one_le_norm_toLp_of_right (hbound (w 1) hw1)
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hInt]

end PeriodicKernelBridges

end Papers.arxiv_2404_03990
