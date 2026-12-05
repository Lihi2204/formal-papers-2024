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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Periodic 2D Grid, Mesh Cells, Discrete $\ell^2$ Space, and Circular Convolution

This module formalizes Sections 3.1 and 3.2 of Rainey Lyons, Grigor Nika, and Adrian Muntean,
*A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation*
(`arXiv:2404.03990`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03990.Grid2D`, `shiftX`, `shiftXInv`, `shiftY`, `shiftYInv`: the periodic
  two-dimensional index lattice $(\mathbb{Z}/N\mathbb{Z})^2$ and its nearest-neighbor shifts.
- `Papers.arxiv_2404_03990.IsPeriodic2D`, `periodic2DEquivGrid`: doubly $N$-periodic functions
  on $\mathbb{Z}^2$ and their canonical bijection with functions on `Grid2D N`.
- `Papers.arxiv_2404_03990.meshNode`, `meshCell`, `volume_meshCell`, `volume_real_meshCell`,
  `cellAverageInit`: uniform 2D mesh nodes, half-open control volumes $\Lambda_{i,j}$, and
  cell-averaged initial phase fields.
- `Papers.arxiv_2404_03990.discreteInner`, `discreteL2NormSq`, `discreteL2Norm`: the scaled
  discrete inner product $\langle \cdot, \cdot \rangle_h$ and $\ell^2$ norm.
- `Papers.arxiv_2404_03990.circConv`, `discreteKernelMass`, `IsSymmetricKernel`: discrete
  circular convolution $J \star \varphi$, kernel mass $[J \star 1]$, symmetry, self-adjointness,
  and weighted Young bounds.

## Source correspondence

- Section 3.1 (lines 271--280): `Grid2D`, `IsPeriodic2D`, `periodic2DEquivGrid`, `meshNode`,
  `meshCell`, `volume_real_meshCell`, `cellAverageInit`, `discreteInner`, `discreteL2Norm`.
- Section 3.2, `\label{Eq:CircConv}` (line 284): `circConv`, `discreteKernelMass`.
- Section 3.2, `\label{Eq:CircConv_Commute}` (line 290): `discreteInner_circConv_comm`,
  `neg_discreteInner_circConv_add_eq`.
- Section 3.2, `\label{Eq:CircConvBound}` (line 294): `abs_discreteInner_circConv_le`,
  `abs_discreteInner_circConv_self_le`.

## Formalization Notes

None in Sections 3.1--3.2.
-/

public section

namespace Papers.arxiv_2404_03990

/-! ### Section 3.1: Periodic 2D Grid, Mesh Cells, and Discrete $\ell^2$ Space -/

/-- Periodic two-dimensional discrete grid $(\mathbb{Z}/N\mathbb{Z})^2$ of size $N \times N$. -/
abbrev Grid2D (N : ℕ) : Type := ZMod N × ZMod N

/-- Forward unit grid shift $(i, j) \mapsto (i + 1, j)$ in the first coordinate. -/
def shiftX {N : ℕ} (p : Grid2D N) : Grid2D N := (p.1 + 1, p.2)

/-- Backward unit grid shift $(i, j) \mapsto (i - 1, j)$ in the first coordinate. -/
def shiftXInv {N : ℕ} (p : Grid2D N) : Grid2D N := (p.1 - 1, p.2)

/-- Forward unit grid shift $(i, j) \mapsto (i, j + 1)$ in the second coordinate. -/
def shiftY {N : ℕ} (p : Grid2D N) : Grid2D N := (p.1, p.2 + 1)

/-- Backward unit grid shift $(i, j) \mapsto (i, j - 1)$ in the second coordinate. -/
def shiftYInv {N : ℕ} (p : Grid2D N) : Grid2D N := (p.1, p.2 - 1)

section GridShifts

variable {N : ℕ}

theorem shiftX_def (p : Grid2D N) : shiftX p = (p.1 + 1, p.2) := by
  delta shiftX; rfl

theorem shiftXInv_def (p : Grid2D N) : shiftXInv p = (p.1 - 1, p.2) := by
  delta shiftXInv; rfl

theorem shiftY_def (p : Grid2D N) : shiftY p = (p.1, p.2 + 1) := by
  delta shiftY; rfl

theorem shiftYInv_def (p : Grid2D N) : shiftYInv p = (p.1, p.2 - 1) := by
  delta shiftYInv; rfl

@[simp]
theorem shiftX_fst (p : Grid2D N) : (shiftX p).1 = p.1 + 1 := by
  delta shiftX; rfl

@[simp]
theorem shiftX_snd (p : Grid2D N) : (shiftX p).2 = p.2 := by
  delta shiftX; rfl

@[simp]
theorem shiftXInv_fst (p : Grid2D N) : (shiftXInv p).1 = p.1 - 1 := by
  delta shiftXInv; rfl

@[simp]
theorem shiftXInv_snd (p : Grid2D N) : (shiftXInv p).2 = p.2 := by
  delta shiftXInv; rfl

@[simp]
theorem shiftY_fst (p : Grid2D N) : (shiftY p).1 = p.1 := by
  delta shiftY; rfl

@[simp]
theorem shiftY_snd (p : Grid2D N) : (shiftY p).2 = p.2 + 1 := by
  delta shiftY; rfl

@[simp]
theorem shiftYInv_fst (p : Grid2D N) : (shiftYInv p).1 = p.1 := by
  delta shiftYInv; rfl

@[simp]
theorem shiftYInv_snd (p : Grid2D N) : (shiftYInv p).2 = p.2 - 1 := by
  delta shiftYInv; rfl

@[simp]
theorem shiftX_shiftXInv (p : Grid2D N) : shiftX (shiftXInv p) = p := by
  ext <;> simp

@[simp]
theorem shiftXInv_shiftX (p : Grid2D N) : shiftXInv (shiftX p) = p := by
  ext <;> simp

@[simp]
theorem shiftY_shiftYInv (p : Grid2D N) : shiftY (shiftYInv p) = p := by
  ext <;> simp

@[simp]
theorem shiftYInv_shiftY (p : Grid2D N) : shiftYInv (shiftY p) = p := by
  ext <;> simp

/-- Permutation of `Grid2D N` given by the forward shift in the first coordinate. -/
def shiftXEquiv (N : ℕ) : Grid2D N ≃ Grid2D N where
  toFun := shiftX
  invFun := shiftXInv
  left_inv := shiftXInv_shiftX
  right_inv := shiftX_shiftXInv

/-- Permutation of `Grid2D N` given by the forward shift in the second coordinate. -/
def shiftYEquiv (N : ℕ) : Grid2D N ≃ Grid2D N where
  toFun := shiftY
  invFun := shiftYInv
  left_inv := shiftYInv_shiftY
  right_inv := shiftY_shiftYInv

@[simp]
theorem shiftXEquiv_apply (p : Grid2D N) : shiftXEquiv N p = shiftX p := by
  delta shiftXEquiv; rfl

@[simp]
theorem shiftXEquiv_symm_apply (p : Grid2D N) : (shiftXEquiv N).symm p = shiftXInv p := by
  delta shiftXEquiv; rfl

@[simp]
theorem shiftYEquiv_apply (p : Grid2D N) : shiftYEquiv N p = shiftY p := by
  delta shiftYEquiv; rfl

@[simp]
theorem shiftYEquiv_symm_apply (p : Grid2D N) : (shiftYEquiv N).symm p = shiftYInv p := by
  delta shiftYEquiv; rfl

@[simp]
theorem sum_shiftX [NeZero N] {M : Type*} [AddCommMonoid M] (f : Grid2D N → M) :
    ∑ p : Grid2D N, f (shiftX p) = ∑ p : Grid2D N, f p :=
  Equiv.sum_comp (shiftXEquiv N) f

@[simp]
theorem sum_shiftXInv [NeZero N] {M : Type*} [AddCommMonoid M] (f : Grid2D N → M) :
    ∑ p : Grid2D N, f (shiftXInv p) = ∑ p : Grid2D N, f p :=
  Equiv.sum_comp (shiftXEquiv N).symm f

@[simp]
theorem sum_shiftY [NeZero N] {M : Type*} [AddCommMonoid M] (f : Grid2D N → M) :
    ∑ p : Grid2D N, f (shiftY p) = ∑ p : Grid2D N, f p :=
  Equiv.sum_comp (shiftYEquiv N) f

@[simp]
theorem sum_shiftYInv [NeZero N] {M : Type*} [AddCommMonoid M] (f : Grid2D N → M) :
    ∑ p : Grid2D N, f (shiftYInv p) = ∑ p : Grid2D N, f p :=
  Equiv.sum_comp (shiftYEquiv N).symm f

end GridShifts

/-- Predicate that an integer-lattice function $f : \mathbb{Z} \times \mathbb{Z} \to \mathbb{R}$
is periodic of period $N$ in each coordinate direction. -/
def IsPeriodic2D (N : ℕ) (f : ℤ × ℤ → ℝ) : Prop :=
  ∀ i j : ℤ, f (i + N, j) = f (i, j) ∧ f (i, j + N) = f (i, j)

section Periodic2D

variable {N : ℕ}

theorem isPeriodic2D_def (N : ℕ) (f : ℤ × ℤ → ℝ) :
    IsPeriodic2D N f = ∀ i j : ℤ, f (i + N, j) = f (i, j) ∧ f (i, j + N) = f (i, j) := by
  delta IsPeriodic2D; rfl

@[simp]
theorem isPeriodic2D_iff {f : ℤ × ℤ → ℝ} :
    IsPeriodic2D N f ↔ ∀ i j : ℤ, f (i + N, j) = f (i, j) ∧ f (i, j + N) = f (i, j) := by
  delta IsPeriodic2D; exact Iff.rfl

theorem IsPeriodic2D.add_left {f : ℤ × ℤ → ℝ} (hf : IsPeriodic2D N f) (i j : ℤ) :
    f (i + N, j) = f (i, j) :=
  (hf i j).1

theorem IsPeriodic2D.add_right {f : ℤ × ℤ → ℝ} (hf : IsPeriodic2D N f) (i j : ℤ) :
    f (i, j + N) = f (i, j) :=
  (hf i j).2

theorem IsPeriodic2D.sub_left {f : ℤ × ℤ → ℝ} (hf : IsPeriodic2D N f) (i j : ℤ) :
    f (i - N, j) = f (i, j) := by
  have h := (hf (i - N) j).1
  rw [sub_add_cancel] at h
  exact h.symm

theorem IsPeriodic2D.sub_right {f : ℤ × ℤ → ℝ} (hf : IsPeriodic2D N f) (i j : ℤ) :
    f (i, j - N) = f (i, j) := by
  have h := (hf i (j - N)).2
  rw [sub_add_cancel] at h
  exact h.symm

private lemma IsPeriodic2D.add_mul_left {f : ℤ × ℤ → ℝ} (hf : IsPeriodic2D N f) (i j k : ℤ) :
    f (i + k * N, j) = f (i, j) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m hm =>
    have hEq : i + (↑m + 1) * (N : ℤ) = (i + ↑m * (N : ℤ)) + N := by ring
    rw [hEq, hf.add_left, hm]
  | pred m hm =>
    rw [show i + (-(↑m : ℤ) - 1) * (N : ℤ) = (i + (-(↑m : ℤ)) * (N : ℤ)) - N by ring,
      hf.sub_left, hm]

private lemma IsPeriodic2D.add_mul_right {f : ℤ × ℤ → ℝ} (hf : IsPeriodic2D N f) (i j k : ℤ) :
    f (i, j + k * N) = f (i, j) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m hm =>
    rw [show j + (↑m + 1) * (N : ℤ) = (j + ↑m * (N : ℤ)) + N by ring, hf.add_right, hm]
  | pred m hm =>
    rw [show j + (-(↑m : ℤ) - 1) * (N : ℤ) = (j + (-(↑m : ℤ)) * (N : ℤ)) - N by ring,
      hf.sub_right, hm]

/-- Canonical equivalence between doubly $N$-periodic functions on $\mathbb{Z} \times \mathbb{Z}$
and functions on the finite periodic grid `Grid2D N`. -/
def periodic2DEquivGrid (N : ℕ) [NeZero N] :
    {f : ℤ × ℤ → ℝ // IsPeriodic2D N f} ≃ (Grid2D N → ℝ) where
  toFun f p := f.1 (p.1.val, p.2.val)
  invFun g := ⟨fun q ↦ g (q.1, q.2), fun i j ↦ by simp⟩
  left_inv := by
    rintro ⟨f, hf⟩
    ext ⟨i, j⟩
    dsimp only
    have hi : (N : ℤ) ∣ (i - ((i : ZMod N).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    have hj : (N : ℤ) ∣ (j - ((j : ZMod N).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rcases hi with ⟨k₁, hk₁⟩
    rcases hj with ⟨k₂, hk₂⟩
    have hi' : i = ((i : ZMod N).val : ℤ) + k₁ * N := by linarith
    have hj' : j = ((j : ZMod N).val : ℤ) + k₂ * N := by linarith
    conv_rhs => rw [hi', hj']
    rw [hf.add_mul_left, hf.add_mul_right]
  right_inv g := by
    funext ⟨a, b⟩
    simp

@[simp]
theorem periodic2DEquivGrid_apply [NeZero N]
    (f : {f : ℤ × ℤ → ℝ // IsPeriodic2D N f}) (p : Grid2D N) :
    periodic2DEquivGrid N f p = f.1 (p.1.val, p.2.val) := by
  delta periodic2DEquivGrid; rfl

@[simp]
theorem periodic2DEquivGrid_symm_apply [NeZero N] (g : Grid2D N → ℝ) (q : ℤ × ℤ) :
    ((periodic2DEquivGrid N).symm g).1 q = g (q.1, q.2) := by
  delta periodic2DEquivGrid; rfl

end Periodic2D

/-- Uniformly spaced two-dimensional mesh node $(x_0 + i h, y_0 + j h)$. -/
noncomputable def meshNode (x₀ y₀ h : ℝ) (i j : ℕ) : ℝ × ℝ :=
  (x₀ + i * h, y₀ + j * h)

theorem meshNode_def (x₀ y₀ h : ℝ) (i j : ℕ) :
    meshNode x₀ y₀ h i j = (x₀ + i * h, y₀ + j * h) := by
  delta meshNode; rfl

@[simp]
theorem meshNode_fst (x₀ y₀ h : ℝ) (i j : ℕ) : (meshNode x₀ y₀ h i j).1 = x₀ + i * h := by
  delta meshNode; rfl

@[simp]
theorem meshNode_snd (x₀ y₀ h : ℝ) (i j : ℕ) : (meshNode x₀ y₀ h i j).2 = y₀ + j * h := by
  delta meshNode; rfl

/-- Half-open two-dimensional finite-volume control cell
$[x_0 + i h - h/2, x_0 + i h + h/2) \times [y_0 + j h - h/2, y_0 + j h + h/2)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def meshCell (x₀ y₀ h : ℝ) (i j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Set.Ico (x₀ + i * h - h / 2) (x₀ + i * h + h / 2) ∧
    z 1 ∈ Set.Ico (y₀ + j * h - h / 2) (y₀ + j * h + h / 2)}

theorem meshCell_def (x₀ y₀ h : ℝ) (i j : ℕ) :
    meshCell x₀ y₀ h i j =
      {z | z 0 ∈ Set.Ico (x₀ + i * h - h / 2) (x₀ + i * h + h / 2) ∧
        z 1 ∈ Set.Ico (y₀ + j * h - h / 2) (y₀ + j * h + h / 2)} := by
  delta meshCell; rfl

@[simp]
theorem mem_meshCell {x₀ y₀ h : ℝ} {i j : ℕ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ meshCell x₀ y₀ h i j ↔
      z 0 ∈ Set.Ico (x₀ + i * h - h / 2) (x₀ + i * h + h / 2) ∧
        z 1 ∈ Set.Ico (y₀ + j * h - h / 2) (y₀ + j * h + h / 2) := by
  delta meshCell; exact Iff.rfl

section MeshMeasure

private noncomputable def euclid2EquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma euclid2EquivProd_apply (z : EuclideanSpace ℝ (Fin 2)) :
    euclid2EquivProd z = (z 0, z 1) := rfl

private lemma measurePreserving_euclid2EquivProd :
    MeasureTheory.MeasurePreserving euclid2EquivProd
      MeasureTheory.volume MeasureTheory.volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private def rect2D (A B : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ A ∧ z 1 ∈ B}

private lemma rect2D_eq_preimage (A B : Set ℝ) :
    rect2D A B = euclid2EquivProd ⁻¹' (A ×ˢ B) := rfl

private lemma measurableSet_rect2D {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (rect2D A B) :=
  euclid2EquivProd.measurable (hA.prod hB)

private lemma volume_rect2D {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasureTheory.volume (rect2D A B) =
      MeasureTheory.volume A * MeasureTheory.volume B := by
  rw [rect2D_eq_preimage,
    measurePreserving_euclid2EquivProd.measure_preimage (hA.prod hB).nullMeasurableSet]
  exact MeasureTheory.Measure.prod_prod A B

private lemma volume_rect2D_Ico (a b c d : ℝ) :
    MeasureTheory.volume (rect2D (Set.Ico a b) (Set.Ico c d)) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [volume_rect2D measurableSet_Ico measurableSet_Ico, Real.volume_Ico, Real.volume_Ico]

/-- Every mesh control cell $\Lambda_{i,j}$ is Borel measurable in $\mathbb{R}^2$. -/
theorem measurableSet_meshCell (x₀ y₀ h : ℝ) (i j : ℕ) :
    MeasurableSet (meshCell x₀ y₀ h i j) :=
  measurableSet_rect2D measurableSet_Ico measurableSet_Ico

/-- Exact Lebesgue measure `h ^ 2` of the uniform 2D mesh cell $\Lambda_{i,j}$ for $h > 0$. -/
theorem volume_meshCell (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (i j : ℕ) :
    MeasureTheory.volume (meshCell x₀ y₀ h i j) = ENNReal.ofReal (h ^ 2) := by
  change MeasureTheory.volume (rect2D _ _) = _
  rw [volume_rect2D_Ico]
  have hsub₁ : (x₀ + i * h + h / 2) - (x₀ + i * h - h / 2) = h := by ring
  have hsub₂ : (y₀ + j * h + h / 2) - (y₀ + j * h - h / 2) = h := by ring
  rw [hsub₁, hsub₂, ← ENNReal.ofReal_mul hh.le, sq]

/-- Exact real-valued Lebesgue volume $|\Lambda_{i,j}| = h^2$ of each mesh cell for $h > 0$. -/
theorem volume_real_meshCell (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (i j : ℕ) :
    MeasureTheory.volume.real (meshCell x₀ y₀ h i j) = h ^ 2 := by
  rw [MeasureTheory.measureReal_def, volume_meshCell x₀ y₀ hh i j,
    ENNReal.toReal_ofReal (sq_nonneg h)]

private lemma disjoint_Ico_mesh (x₀ h : ℝ) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (Set.Ico (x₀ + i₁ * h - h / 2) (x₀ + i₁ * h + h / 2))
      (Set.Ico (x₀ + i₂ * h - h / 2) (x₀ + i₂ * h + h / 2)) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases le_or_gt h 0 with hh | hh
  · linarith [ht₁.1, ht₁.2]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul : ((i₁ : ℝ) + 1) * h ≤ (i₂ : ℝ) * h :=
        mul_le_mul_of_nonneg_right hi hh.le
      linarith [ht₁.2, ht₂.1]
    · have hi : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hmul : ((i₂ : ℝ) + 1) * h ≤ (i₁ : ℝ) * h :=
        mul_le_mul_of_nonneg_right hi hh.le
      linarith [ht₂.2, ht₁.1]

/-- Distinct index pairs in $\mathbb{N} \times \mathbb{N}$ determine disjoint mesh cells. -/
theorem pairwise_disjoint_meshCell_nat (x₀ y₀ h : ℝ) :
    Pairwise fun p q : ℕ × ℕ ↦
      Disjoint (meshCell x₀ y₀ h p.1 p.2) (meshCell x₀ y₀ h q.1 q.2) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro z hzp hzq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    exact Set.disjoint_left.mp (disjoint_Ico_mesh y₀ h h2) hzp.2 hzq.2
  · exact Set.disjoint_left.mp (disjoint_Ico_mesh x₀ h h1) hzp.1 hzq.1

/-- Distinct grid indices in `Fin N × Fin N` determine pairwise disjoint mesh cells. -/
theorem pairwise_disjoint_meshCell (N : ℕ) (x₀ y₀ h : ℝ) {p q : Fin N × Fin N} (hpq : p ≠ q) :
    Disjoint (meshCell x₀ y₀ h p.1.val p.2.val) (meshCell x₀ y₀ h q.1.val q.2.val) := by
  have hne : (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) := by
    intro heq
    apply hpq
    exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
  exact pairwise_disjoint_meshCell_nat x₀ y₀ h (i := (p.1.val, p.2.val))
    (j := (q.1.val, q.2.val)) hne

/-- Cell-averaged discrete initial datum
$\rho_{i,j}^0 = |\Lambda_{i,j}|^{-1} \int_{\Lambda_{i,j}} \rho_0(z)\,\mathrm{d}z$. -/
noncomputable def cellAverageInit (N : ℕ) (x₀ y₀ h : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : Grid2D N) : ℝ :=
  (h ^ 2)⁻¹ * ∫ z in meshCell x₀ y₀ h p.1.val p.2.val, ρ₀ z

theorem cellAverageInit_def (N : ℕ) (x₀ y₀ h : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : Grid2D N) :
    cellAverageInit N x₀ y₀ h ρ₀ p =
      (h ^ 2)⁻¹ * ∫ z in meshCell x₀ y₀ h p.1.val p.2.val, ρ₀ z := by
  delta cellAverageInit; rfl

/-- Cell averaging preserves the phase-field bound $|\rho_0| \le 1$ on each control volume. -/
theorem abs_cellAverageInit_le_one {N : ℕ} {x₀ y₀ h : ℝ} (hh : 0 < h)
    {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : Grid2D N}
    (hInt : MeasureTheory.IntegrableOn ρ₀ (meshCell x₀ y₀ h p.1.val p.2.val))
    (hbdd : ∀ z ∈ meshCell x₀ y₀ h p.1.val p.2.val, |ρ₀ z| ≤ 1) :
    |cellAverageInit N x₀ y₀ h ρ₀ p| ≤ 1 := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hvol_lt : MeasureTheory.volume (meshCell x₀ y₀ h p.1.val p.2.val) < ⊤ := by
    rw [volume_meshCell x₀ y₀ hh]
    exact ENNReal.ofReal_lt_top
  have hInt_const : MeasureTheory.IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
      (meshCell x₀ y₀ h p.1.val p.2.val) :=
    MeasureTheory.integrableOn_const (hs := hvol_lt.ne)
  have hint_le : |∫ z in meshCell x₀ y₀ h p.1.val p.2.val, ρ₀ z| ≤ h ^ 2 := by
    calc
      |∫ z in meshCell x₀ y₀ h p.1.val p.2.val, ρ₀ z|
          ≤ ∫ z in meshCell x₀ y₀ h p.1.val p.2.val, |ρ₀ z| :=
        MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _ in meshCell x₀ y₀ h p.1.val p.2.val, (1 : ℝ) :=
        MeasureTheory.setIntegral_mono_on hInt.norm hInt_const
          (measurableSet_meshCell x₀ y₀ h p.1.val p.2.val) hbdd
      _ = h ^ 2 := by
        simp [volume_real_meshCell x₀ y₀ hh]
  rw [cellAverageInit_def, abs_mul, abs_of_pos (inv_pos.mpr hh2)]
  calc
    (h ^ 2)⁻¹ * |∫ z in meshCell x₀ y₀ h p.1.val p.2.val, ρ₀ z|
        ≤ (h ^ 2)⁻¹ * h ^ 2 := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh2.le)
    _ = 1 := inv_mul_cancel₀ hh2.ne'

private def gridEquivFinProd (N : ℕ) [NeZero N] : Grid2D N ≃ Fin N × Fin N where
  toFun p := (⟨p.1.val, p.1.val_lt⟩, ⟨p.2.val, p.2.val_lt⟩)
  invFun q := ((q.1.1 : ZMod N), (q.2.1 : ZMod N))
  left_inv p := by
    ext <;> simp
  right_inv q := by
    ext <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt q.1.2, Nat.mod_eq_of_lt q.2.2]

/-- Total discrete initial mass $h^2 \sum_{i,j} \rho_{i,j}^0$ equals the continuum integral of
$\rho_0$ over the union of the $N \times N$ control volumes. -/
theorem mul_sum_cellAverageInit_eq_setIntegral {N : ℕ} [NeZero N] {x₀ y₀ h : ℝ} (hh : 0 < h)
    {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hInt : ∀ p : Fin N × Fin N,
      MeasureTheory.IntegrableOn ρ₀ (meshCell x₀ y₀ h p.1.val p.2.val)) :
    h ^ 2 * ∑ p : Grid2D N, cellAverageInit N x₀ y₀ h ρ₀ p =
      ∫ z in ⋃ p : Fin N × Fin N, meshCell x₀ y₀ h p.1.val p.2.val, ρ₀ z := by
  have hh2 : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
  rw [Finset.mul_sum]
  have hcancel : ∀ p : Grid2D N,
      h ^ 2 * cellAverageInit N x₀ y₀ h ρ₀ p =
        ∫ z in meshCell x₀ y₀ h p.1.val p.2.val, ρ₀ z := fun p ↦ by
    rw [cellAverageInit_def, ← mul_assoc, mul_inv_cancel₀ hh2, one_mul]
  simp_rw [hcancel]
  rw [← Equiv.sum_comp (gridEquivFinProd N).symm]
  have hsymm : ∀ q : Fin N × Fin N,
      ∫ z in meshCell x₀ y₀ h ((gridEquivFinProd N).symm q).1.val
          ((gridEquivFinProd N).symm q).2.val, ρ₀ z =
        ∫ z in meshCell x₀ y₀ h q.1.val q.2.val, ρ₀ z := fun q ↦ by
    simp [gridEquivFinProd, ZMod.val_natCast, Nat.mod_eq_of_lt q.1.2, Nat.mod_eq_of_lt q.2.2]
  simp_rw [hsymm]
  let S : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  have hsum_nat : ∑ q : Fin N × Fin N, ∫ z in meshCell x₀ y₀ h q.1.val q.2.val, ρ₀ z =
      ∑ r ∈ S, ∫ z in meshCell x₀ y₀ h r.1 r.2, ρ₀ z := by
    rw [Fintype.sum_prod_type]
    simp only [S, Finset.sum_product, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hj)]
  have hunion_nat : (⋃ q : Fin N × Fin N, meshCell x₀ y₀ h q.1.val q.2.val) =
      ⋃ r ∈ S, meshCell x₀ y₀ h r.1 r.2 := by
    ext z
    simp only [S, Set.mem_iUnion, Prod.exists, Finset.mem_product, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨a, b, hz⟩
      exact ⟨a.1, b.1, ⟨a.2, b.2⟩, hz⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hz⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hz⟩
  have hInt_nat : ∀ r ∈ S, MeasureTheory.IntegrableOn ρ₀ (meshCell x₀ y₀ h r.1 r.2) := by
    intro r hr
    simp only [S, Finset.mem_product, Finset.mem_range] at hr
    exact hInt (⟨r.1, hr.1⟩, ⟨r.2, hr.2⟩)
  rw [hsum_nat, hunion_nat]
  exact (MeasureTheory.integral_biUnion_finset S
    (fun r _ ↦ measurableSet_meshCell x₀ y₀ h r.1 r.2)
    (fun r₁ _ r₂ _ hne ↦ pairwise_disjoint_meshCell_nat x₀ y₀ h hne) hInt_nat).symm

end MeshMeasure

/-- Scaled discrete inner product
$\langle \varphi, \psi \rangle_h = h^2 \sum_{p \in (\mathbb{Z}/N\mathbb{Z})^2} \varphi_p \psi_p$. -/
noncomputable def discreteInner {N : ℕ} [NeZero N] (h : ℝ) (φ ψ : Grid2D N → ℝ) : ℝ :=
  h ^ 2 * ∑ p : Grid2D N, φ p * ψ p

/-- Squared discrete $\ell^2$ norm $\|\varphi\|_{\ell^2}^2 = \langle \varphi, \varphi \rangle_h$. -/
noncomputable def discreteL2NormSq {N : ℕ} [NeZero N] (h : ℝ) (φ : Grid2D N → ℝ) : ℝ :=
  discreteInner h φ φ

/-- Discrete $\ell^2$ norm $\|\varphi\|_{\ell^2} = \sqrt{\langle \varphi, \varphi \rangle_h}$. -/
noncomputable def discreteL2Norm {N : ℕ} [NeZero N] (h : ℝ) (φ : Grid2D N → ℝ) : ℝ :=
  √(discreteInner h φ φ)

section DiscreteL2

variable {N : ℕ} [NeZero N]

theorem discreteInner_def (h : ℝ) (φ ψ : Grid2D N → ℝ) :
    discreteInner h φ ψ = h ^ 2 * ∑ p : Grid2D N, φ p * ψ p := by
  delta discreteInner; rfl

theorem discreteL2NormSq_def (h : ℝ) (φ : Grid2D N → ℝ) :
    discreteL2NormSq h φ = discreteInner h φ φ := by
  delta discreteL2NormSq; rfl

theorem discreteL2Norm_def (h : ℝ) (φ : Grid2D N → ℝ) :
    discreteL2Norm h φ = √(discreteInner h φ φ) := by
  delta discreteL2Norm; rfl

@[simp]
theorem discreteInner_zero_left (h : ℝ) (ψ : Grid2D N → ℝ) :
    discreteInner h 0 ψ = 0 := by
  simp [discreteInner_def]

@[simp]
theorem discreteInner_zero_right (h : ℝ) (φ : Grid2D N → ℝ) :
    discreteInner h φ 0 = 0 := by
  simp [discreteInner_def]

@[simp]
theorem discreteInner_neg_left (h : ℝ) (φ ψ : Grid2D N → ℝ) :
    discreteInner h (-φ) ψ = -discreteInner h φ ψ := by
  simp [discreteInner_def, Finset.sum_neg_distrib]

@[simp]
theorem discreteInner_neg_right (h : ℝ) (φ ψ : Grid2D N → ℝ) :
    discreteInner h φ (-ψ) = -discreteInner h φ ψ := by
  simp [discreteInner_def, Finset.sum_neg_distrib]

theorem discreteInner_add_left (h : ℝ) (φ₁ φ₂ ψ : Grid2D N → ℝ) :
    discreteInner h (φ₁ + φ₂) ψ = discreteInner h φ₁ ψ + discreteInner h φ₂ ψ := by
  simp [discreteInner_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem discreteInner_add_right (h : ℝ) (φ ψ₁ ψ₂ : Grid2D N → ℝ) :
    discreteInner h φ (ψ₁ + ψ₂) = discreteInner h φ ψ₁ + discreteInner h φ ψ₂ := by
  simp [discreteInner_def, mul_add, Finset.sum_add_distrib]

theorem discreteInner_sub_left (h : ℝ) (φ₁ φ₂ ψ : Grid2D N → ℝ) :
    discreteInner h (φ₁ - φ₂) ψ = discreteInner h φ₁ ψ - discreteInner h φ₂ ψ := by
  simp [sub_eq_add_neg, discreteInner_add_left]

theorem discreteInner_sub_right (h : ℝ) (φ ψ₁ ψ₂ : Grid2D N → ℝ) :
    discreteInner h φ (ψ₁ - ψ₂) = discreteInner h φ ψ₁ - discreteInner h φ ψ₂ := by
  simp [sub_eq_add_neg, discreteInner_add_right]

@[simp]
theorem discreteInner_smul_left (h c : ℝ) (φ ψ : Grid2D N → ℝ) :
    discreteInner h (c • φ) ψ = c * discreteInner h φ ψ := by
  simp only [discreteInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

@[simp]
theorem discreteInner_smul_right (h c : ℝ) (φ ψ : Grid2D N → ℝ) :
    discreteInner h φ (c • ψ) = c * discreteInner h φ ψ := by
  simp only [discreteInner_def, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ p : Grid2D N, φ p * (c * ψ p) = c * ∑ p : Grid2D N, φ p * ψ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  ring

theorem discreteInner_comm (h : ℝ) (φ ψ : Grid2D N → ℝ) :
    discreteInner h φ ψ = discreteInner h ψ φ := by
  simp only [discreteInner_def, mul_comm]

theorem discreteInner_self_nonneg (h : ℝ) (φ : Grid2D N → ℝ) :
    0 ≤ discreteInner h φ φ :=
  mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (φ p))

@[simp]
theorem discreteL2Norm_nonneg (h : ℝ) (φ : Grid2D N → ℝ) :
    0 ≤ discreteL2Norm h φ :=
  Real.sqrt_nonneg _

@[simp]
theorem discreteL2Norm_zero (h : ℝ) : discreteL2Norm h (0 : Grid2D N → ℝ) = 0 := by
  simp [discreteL2Norm_def]

@[simp]
theorem discreteL2Norm_neg (h : ℝ) (φ : Grid2D N → ℝ) :
    discreteL2Norm h (-φ) = discreteL2Norm h φ := by
  simp [discreteL2Norm_def]

@[simp]
theorem discreteL2Norm_sq (h : ℝ) (φ : Grid2D N → ℝ) :
    (discreteL2Norm h φ) ^ 2 = discreteInner h φ φ :=
  Real.sq_sqrt (discreteInner_self_nonneg h φ)

theorem discreteL2NormSq_eq_sq (h : ℝ) (φ : Grid2D N → ℝ) :
    discreteL2NormSq h φ = (discreteL2Norm h φ) ^ 2 :=
  (discreteL2Norm_sq h φ).symm

/-- For positive mesh spacing $h > 0$, the discrete inner product is positive-definite. -/
theorem discreteInner_self_eq_zero_iff {h : ℝ} (hh : 0 < h) (φ : Grid2D N → ℝ) :
    discreteInner h φ φ = 0 ↔ φ = 0 := by
  rw [discreteInner_def, mul_eq_zero, sq_eq_zero_iff]
  simp only [hh.ne', false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ mul_self_nonneg (φ p))]
  simp [funext_iff]

/-- Cauchy--Schwarz inequality $|\langle \varphi, \psi \rangle_h| \le
\|\varphi\|_{\ell^2} \|\psi\|_{\ell^2}$ for the discrete inner product. -/
theorem abs_discreteInner_le_mul_norm (h : ℝ) (φ ψ : Grid2D N → ℝ) :
    |discreteInner h φ ψ| ≤ discreteL2Norm h φ * discreteL2Norm h ψ := by
  rw [discreteInner_def, abs_mul, abs_of_nonneg (sq_nonneg h)]
  have hcs : |∑ p : Grid2D N, φ p * ψ p| ≤
      √(∑ p : Grid2D N, φ p * φ p) * √(∑ p : Grid2D N, ψ p * ψ p) := by
    calc
      |∑ p : Grid2D N, φ p * ψ p| ≤ ∑ p : Grid2D N, |φ p * ψ p| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : Grid2D N, |φ p| * |ψ p| := by simp_rw [abs_mul]
      _ ≤ √(∑ p : Grid2D N, |φ p| ^ 2) * √(∑ p : Grid2D N, |ψ p| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p ↦ |φ p|) (fun p ↦ |ψ p|)
      _ = √(∑ p : Grid2D N, φ p * φ p) * √(∑ p : Grid2D N, ψ p * ψ p) := by
        simp_rw [sq_abs, sq]
  calc
    h ^ 2 * |∑ p : Grid2D N, φ p * ψ p|
        ≤ h ^ 2 * (√(∑ p : Grid2D N, φ p * φ p) * √(∑ p : Grid2D N, ψ p * ψ p)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg h)
    _ = discreteL2Norm h φ * discreteL2Norm h ψ := by
      rw [discreteL2Norm_def, discreteL2Norm_def, discreteInner_def, discreteInner_def,
        Real.sqrt_mul (sq_nonneg h), Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq_eq_abs]
      have habs : |h| * |h| = h ^ 2 := by rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg h)]
      calc
        h ^ 2 * (√(∑ p : Grid2D N, φ p * φ p) * √(∑ p : Grid2D N, ψ p * ψ p))
            = (|h| * |h|) * (√(∑ p : Grid2D N, φ p * φ p) * √(∑ p : Grid2D N, ψ p * ψ p)) := by
          rw [habs]
        _ = |h| * √(∑ p : Grid2D N, φ p * φ p) * (|h| * √(∑ p : Grid2D N, ψ p * ψ p)) := by ring

end DiscreteL2

/-! ### Section 3.2: Circular Convolution and Self-Adjointness / Young Bounds -/

/-- Discrete circular convolution
$(J \star \varphi)_p = h^2 \sum_{q \in (\mathbb{Z}/N\mathbb{Z})^2} J_q \varphi_{p - q}$. -/
noncomputable def circConv {N : ℕ} [NeZero N] (h : ℝ) (J φ : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  h ^ 2 * ∑ q : Grid2D N, J q * φ (p - q)

/-- Total discrete mass $[J \star 1] = h^2 \sum_{q \in (\mathbb{Z}/N\mathbb{Z})^2} J_q$ of a grid
kernel. -/
noncomputable def discreteKernelMass {N : ℕ} [NeZero N] (h : ℝ) (J : Grid2D N → ℝ) : ℝ :=
  h ^ 2 * ∑ q : Grid2D N, J q

/-- Even symmetry $J_{-q} = J_q$ of a discrete interaction kernel on `Grid2D N`. -/
def IsSymmetricKernel {N : ℕ} (J : Grid2D N → ℝ) : Prop :=
  ∀ q : Grid2D N, J (-q) = J q

section CircConv

variable {N : ℕ} [NeZero N]

theorem circConv_def (h : ℝ) (J φ : Grid2D N → ℝ) (p : Grid2D N) :
    circConv h J φ p = h ^ 2 * ∑ q : Grid2D N, J q * φ (p - q) := by
  delta circConv; rfl

theorem discreteKernelMass_def (h : ℝ) (J : Grid2D N → ℝ) :
    discreteKernelMass h J = h ^ 2 * ∑ q : Grid2D N, J q := by
  delta discreteKernelMass; rfl

theorem isSymmetricKernel_def {N : ℕ} (J : Grid2D N → ℝ) :
    IsSymmetricKernel J = ∀ q : Grid2D N, J (-q) = J q := by
  delta IsSymmetricKernel; rfl

@[simp]
theorem isSymmetricKernel_iff {N : ℕ} {J : Grid2D N → ℝ} :
    IsSymmetricKernel J ↔ ∀ q : Grid2D N, J (-q) = J q := by
  delta IsSymmetricKernel; exact Iff.rfl

@[simp]
theorem circConv_zero (h : ℝ) (J : Grid2D N → ℝ) :
    circConv h J 0 = 0 := by
  ext p
  simp [circConv_def]

@[simp]
theorem circConv_zero_left (h : ℝ) (φ : Grid2D N → ℝ) :
    circConv h 0 φ = 0 := by
  ext p
  simp [circConv_def]

theorem circConv_add (h : ℝ) (J φ ψ : Grid2D N → ℝ) :
    circConv h J (φ + ψ) = circConv h J φ + circConv h J ψ := by
  ext p
  simp [circConv_def, mul_add, Finset.sum_add_distrib]

theorem circConv_sub (h : ℝ) (J φ ψ : Grid2D N → ℝ) :
    circConv h J (φ - ψ) = circConv h J φ - circConv h J ψ := by
  ext p
  simp [circConv_def, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem circConv_neg (h : ℝ) (J φ : Grid2D N → ℝ) :
    circConv h J (-φ) = -circConv h J φ := by
  ext p
  simp [circConv_def, Finset.sum_neg_distrib]

@[simp]
theorem circConv_smul (h c : ℝ) (J φ : Grid2D N → ℝ) :
    circConv h J (c • φ) = c • circConv h J φ := by
  ext p
  simp only [circConv_def, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ q : Grid2D N, J q * (c * φ (p - q)) = c * ∑ q : Grid2D N, J q * φ (p - q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum]
  ring

/-- Circular convolution on the periodic grid `Grid2D N` is commutative. -/
theorem circConv_comm (h : ℝ) (J φ : Grid2D N → ℝ) :
    circConv h J φ = circConv h φ J := by
  ext p
  simp only [circConv_def]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subLeft p)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [mul_comm]

@[simp]
theorem circConv_const_one (h : ℝ) (J : Grid2D N → ℝ) (p : Grid2D N) :
    circConv h J (fun _ ↦ 1) p = discreteKernelMass h J := by
  simp [circConv_def, discreteKernelMass_def]

/-- Under kernel symmetry $J_{-q} = J_q$, circular convolution is self-adjoint with respect to the
discrete inner product $\langle \cdot, \cdot \rangle_h$. -/
theorem discreteInner_circConv_comm (h : ℝ) {J : Grid2D N → ℝ} (hJ : IsSymmetricKernel J)
    (φ ψ : Grid2D N → ℝ) :
    discreteInner h (circConv h J φ) ψ = discreteInner h (circConv h J ψ) φ := by
  simp only [discreteInner_def, circConv_def]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  have hstep : ∀ q : Grid2D N,
      ∑ p : Grid2D N, h ^ 2 * (J q * (φ (p - q) * ψ p)) =
        ∑ p : Grid2D N, h ^ 2 * (J (-q) * (ψ (p - (-q)) * φ p)) := fun q ↦ by
    rw [← Equiv.sum_comp (Equiv.addRight q)]
    change ∑ p : Grid2D N, h ^ 2 * (J q * (φ ((p + q) - q) * ψ (p + q))) =
      ∑ p : Grid2D N, h ^ 2 * (J (-q) * (ψ (p - (-q)) * φ p))
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [add_sub_cancel_right, sub_neg_eq_add, hJ q]
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hstep q]
  rw [← Equiv.sum_comp (Equiv.neg (Grid2D N)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Quadratic increment identity decomposing
$-\langle J \star \rho_{\mathrm{next}}, \rho_{\mathrm{next}} \rangle_h +
\langle J \star \rho_{\mathrm{curr}}, \rho_{\mathrm{curr}} \rangle_h$ for symmetric kernels. -/
theorem neg_discreteInner_circConv_add_eq (h : ℝ) {J : Grid2D N → ℝ} (hJ : IsSymmetricKernel J)
    (ρ_next ρ_curr : Grid2D N → ℝ) :
    -discreteInner h (circConv h J ρ_next) ρ_next +
      discreteInner h (circConv h J ρ_curr) ρ_curr =
    -discreteInner h (circConv h J (ρ_next - ρ_curr)) (ρ_next - ρ_curr) -
      2 * discreteInner h (circConv h J ρ_curr) (ρ_next - ρ_curr) := by
  rw [circConv_sub, discreteInner_sub_left, discreteInner_sub_right, discreteInner_sub_right,
    discreteInner_circConv_comm h hJ ρ_next ρ_curr]
  ring

/-- Weighted Young--convolution bound on $|\langle J \star \varphi, \psi \rangle_h|$ for a
nonnegative discrete kernel and parameter $\varepsilon > 0$. -/
theorem abs_discreteInner_circConv_le {h ε : ℝ} (hε : 0 < ε) {J : Grid2D N → ℝ}
    (hJ : ∀ q, 0 ≤ J q) (φ ψ : Grid2D N → ℝ) :
    |discreteInner h (circConv h J φ) ψ| ≤
      discreteKernelMass h J *
        ((ε / 2) * (discreteL2Norm h φ) ^ 2 + (1 / (2 * ε)) * (discreteL2Norm h ψ) ^ 2) := by
  have hyoung : ∀ a b : ℝ, a * b ≤ (ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2 := fun a b ↦ by
    have hsq : 0 ≤ (1 / (2 * ε)) * (ε * a - b) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hid : (ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2 - a * b =
        (1 / (2 * ε)) * (ε * a - b) ^ 2 := by
      field_simp
      ring
    linarith
  have hrewrite : discreteInner h (circConv h J φ) ψ =
      ∑ q : Grid2D N, (h ^ 2 * J q) * (h ^ 2 * ∑ p : Grid2D N, φ (p - q) * ψ p) := by
    simp only [discreteInner_def, circConv_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hrewrite, discreteL2Norm_sq, discreteL2Norm_sq]
  calc
    |∑ q : Grid2D N, (h ^ 2 * J q) * (h ^ 2 * ∑ p : Grid2D N, φ (p - q) * ψ p)|
        ≤ ∑ q : Grid2D N, |(h ^ 2 * J q) * (h ^ 2 * ∑ p : Grid2D N, φ (p - q) * ψ p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Grid2D N, (h ^ 2 * J q) *
        ((ε / 2) * discreteInner h φ φ + (1 / (2 * ε)) * discreteInner h ψ ψ) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hJq : 0 ≤ h ^ 2 * J q := mul_nonneg (sq_nonneg h) (hJ q)
      rw [abs_mul, abs_of_nonneg hJq, abs_mul, abs_of_nonneg (sq_nonneg h)]
      refine mul_le_mul_of_nonneg_left ?_ hJq
      have hinner_bound : |∑ p : Grid2D N, φ (p - q) * ψ p| ≤
          (ε / 2) * (∑ p : Grid2D N, φ p * φ p) +
            (1 / (2 * ε)) * (∑ p : Grid2D N, ψ p * ψ p) := by
        have hshift_sq : ∑ p : Grid2D N, (φ (p - q)) ^ 2 = ∑ p : Grid2D N, φ p * φ p := by
          conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight q)]
          simp [sq]
        calc
          |∑ p : Grid2D N, φ (p - q) * ψ p|
              ≤ ∑ p : Grid2D N, |φ (p - q) * ψ p| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p : Grid2D N, |φ (p - q)| * |ψ p| := by simp_rw [abs_mul]
          _ ≤ ∑ p : Grid2D N,
              ((ε / 2) * |φ (p - q)| ^ 2 + (1 / (2 * ε)) * |ψ p| ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ hyoung |φ (p - q)| |ψ p|
          _ = (ε / 2) * (∑ p : Grid2D N, (φ (p - q)) ^ 2) +
              (1 / (2 * ε)) * (∑ p : Grid2D N, ψ p * ψ p) := by
            simp_rw [sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [sq]
          _ = (ε / 2) * (∑ p : Grid2D N, φ p * φ p) +
              (1 / (2 * ε)) * (∑ p : Grid2D N, ψ p * ψ p) := by rw [hshift_sq]
      calc
        h ^ 2 * |∑ p : Grid2D N, φ (p - q) * ψ p|
            ≤ h ^ 2 * ((ε / 2) * (∑ p : Grid2D N, φ p * φ p) +
                (1 / (2 * ε)) * (∑ p : Grid2D N, ψ p * ψ p)) :=
          mul_le_mul_of_nonneg_left hinner_bound (sq_nonneg h)
        _ = (ε / 2) * discreteInner h φ φ + (1 / (2 * ε)) * discreteInner h ψ ψ := by
          simp only [discreteInner_def]
          ring
    _ = discreteKernelMass h J *
        ((ε / 2) * discreteInner h φ φ + (1 / (2 * ε)) * discreteInner h ψ ψ) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, discreteKernelMass_def]

/-- Diagonal $\varepsilon = 1$ specialization
$|\langle J \star \varphi, \varphi \rangle_h| \le [J \star 1]\,\|\varphi\|_{\ell^2}^2$ for a
nonnegative discrete kernel. -/
theorem abs_discreteInner_circConv_self_le (h : ℝ) {J : Grid2D N → ℝ} (hJ : ∀ q, 0 ≤ J q)
    (φ : Grid2D N → ℝ) :
    |discreteInner h (circConv h J φ) φ| ≤
      discreteKernelMass h J * (discreteL2Norm h φ) ^ 2 := by
  have h1 := abs_discreteInner_circConv_le (h := h) zero_lt_one hJ φ φ
  linarith

end CircConv

end Papers.arxiv_2404_03990
