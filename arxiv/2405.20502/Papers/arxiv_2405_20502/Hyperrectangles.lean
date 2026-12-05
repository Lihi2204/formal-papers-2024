module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vector Norms, Unit Balls, Pontryagin Difference, and Hyper-Rectangles

This module formalizes the vector, norm, set-operation, and hyper-rectangle preliminaries of
Section II of Mohamed Serry, Haocheng Chang, and Jun Liu, *"Reach-Avoid Control Synthesis for a
Quadrotor UAV with Formal Safety Guarantees"*, arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- `vecAbs`, `onesVec`, `euclideanNorm`, `inftyNorm`
- `euclideanUnitBall`, `inftyUnitBall`, `euclideanUnitBall_subset_inftyUnitBall`
- `pontryaginDiff`, `hyperRect`, `hyperRectCenter`, `hyperRectRadius`
- `mem_hyperRect_iff_abs_sub_center_le_radius`, `inftyUnitBall_eq_hyperRect`,
  `hyperRect_add_symm_eq`, `pontryaginDiff_hyperRect_symm_eq`

## Source correspondence

- Section II (lines 190–238): componentwise order and absolute value, Euclidean and maximal norms,
  closed unit balls $\mathbb{B}_n$ and $\mathbb{B}_n^\infty$, Minkowski sum and Pontryagin
  difference, and hyper-rectangles $\llbracket a, b \rrbracket$ with center and radius.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set
open scoped Matrix Pointwise RealInnerProductSpace

public section

section VectorsAndSets

variable {n : Type*}

/-- Componentwise absolute value $|x| \in \mathbb{R}^n$ of a vector $x \in \mathbb{R}^n$,
defined by $(|x|)_i = |x_i|$. -/
def vecAbs (x : n → ℝ) : n → ℝ := fun i ↦ |x i|
theorem vecAbs_def (x : n → ℝ) : vecAbs x = fun i ↦ |x i| := by rfl
@[simp, grind =] theorem vecAbs_apply (x : n → ℝ) (i : n) : vecAbs x i = |x i| := by rfl
@[simp] theorem vecAbs_zero : vecAbs (0 : n → ℝ) = 0 := by ext i; simp
@[simp] theorem vecAbs_neg (x : n → ℝ) : vecAbs (-x) = vecAbs x := by ext i; simp
theorem vecAbs_nonneg (x : n → ℝ) : 0 ≤ vecAbs x := fun i ↦ abs_nonneg (x i)

theorem vecAbs_add_le (x y : n → ℝ) : vecAbs (x + y) ≤ vecAbs x + vecAbs y :=
  fun i ↦ abs_add_le (x i) (y i)

theorem vecAbs_smul (c : ℝ) (x : n → ℝ) : vecAbs (c • x) = |c| • vecAbs x := by
  ext i; simp [abs_mul]

/-- The vector $1_n \in \mathbb{R}^n$ with all entries equal to $1$. -/
def onesVec (n : Type*) : n → ℝ := fun _ ↦ 1
theorem onesVec_def (n : Type*) : onesVec n = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem onesVec_apply (i : n) : onesVec n i = 1 := by rfl

/-- The Euclidean norm $\|x\| = \sqrt{x \cdot x}$ on $\mathbb{R}^n$. -/
noncomputable def euclideanNorm [Fintype n] (x : n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖
theorem euclideanNorm_def [Fintype n] (x : n → ℝ) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ := by rfl
theorem euclideanNorm_nonneg [Fintype n] (x : n → ℝ) : 0 ≤ euclideanNorm x := norm_nonneg _
@[simp] theorem euclideanNorm_zero [Fintype n] : euclideanNorm (0 : n → ℝ) = 0 := by
  simp [euclideanNorm_def]

theorem euclideanNorm_eq_zero_iff [Fintype n] (x : n → ℝ) :
    euclideanNorm x = 0 ↔ x = 0 := by
  rw [euclideanNorm_def, norm_eq_zero]; exact WithLp.toLp_eq_zero 2

theorem euclideanNorm_pos_iff [Fintype n] {x : n → ℝ} :
    0 < euclideanNorm x ↔ x ≠ 0 := by
  rw [euclideanNorm_def, norm_pos_iff, ne_eq, WithLp.toLp_eq_zero]

@[simp] theorem euclideanNorm_neg [Fintype n] (x : n → ℝ) :
    euclideanNorm (-x) = euclideanNorm x := by
  rw [euclideanNorm_def, WithLp.toLp_neg, norm_neg, euclideanNorm_def]

theorem euclideanNorm_smul [Fintype n] (c : ℝ) (x : n → ℝ) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  rw [euclideanNorm_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, euclideanNorm_def]

theorem euclideanNorm_add_le [Fintype n] (x y : n → ℝ) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [euclideanNorm_def, WithLp.toLp_add]; exact norm_add_le _ _

theorem euclideanNorm_sub_le [Fintype n] (x y : n → ℝ) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [euclideanNorm_def, WithLp.toLp_sub]; exact norm_sub_le _ _

/-- The squared Euclidean norm satisfies $\|x\|^2 = x \cdot x$. -/
@[simp] theorem euclideanNorm_sq [Fintype n] (x : n → ℝ) :
    euclideanNorm x ^ 2 = x ⬝ᵥ x := by
  rw [euclideanNorm_def, EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- The Euclidean norm equals $\sqrt{x \cdot x}$. -/
theorem euclideanNorm_eq_sqrt_dotProduct [Fintype n] (x : n → ℝ) :
    euclideanNorm x = Real.sqrt (x ⬝ᵥ x) := by
  rw [← euclideanNorm_sq, Real.sqrt_sq (euclideanNorm_nonneg x)]

/-- Cauchy–Schwarz inequality for the standard dot product and Euclidean norm on $\mathbb{R}^n$. -/
theorem abs_dotProduct_le_euclideanNorm_mul_euclideanNorm [Fintype n] (x y : n → ℝ) :
    |x ⬝ᵥ y| ≤ euclideanNorm x * euclideanNorm y := by
  have hinner : ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ n), WithLp.toLp 2 y⟫ = y ⬝ᵥ x := by
    simp [PiLp.inner_apply, dotProduct]
  rw [dotProduct_comm, ← hinner, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

/-- Each coordinate is bounded in absolute value by the Euclidean norm. -/
theorem abs_apply_le_euclideanNorm [Fintype n] (x : n → ℝ) (i : n) :
    |x i| ≤ euclideanNorm x := by
  simpa only [Real.norm_eq_abs, euclideanNorm_def] using
    PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ n) i

/-- Componentwise dominance $|x| \le y$ implies $\|x\| \le \|y\|$. -/
theorem euclideanNorm_le_of_vecAbs_le [Fintype n] {x y : n → ℝ} (h : vecAbs x ≤ y) :
    euclideanNorm x ≤ euclideanNorm y := by
  rw [← Real.sqrt_sq (euclideanNorm_nonneg x), ← Real.sqrt_sq (euclideanNorm_nonneg y)]
  apply Real.sqrt_le_sqrt
  rw [euclideanNorm_sq, euclideanNorm_sq, dotProduct, dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |x i| ≤ y i := h i
  have hsq : |x i| * |x i| ≤ y i * y i :=
    mul_le_mul hi hi (abs_nonneg _) ((abs_nonneg _).trans hi)
  simpa only [abs_mul_abs_self] using hsq

/-- Orthogonal transformations preserve the Euclidean norm. -/
theorem euclideanNorm_mulVec_of_mem_orthogonalGroup [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R ∈ Matrix.orthogonalGroup n ℝ) (x : n → ℝ) :
    euclideanNorm (R *ᵥ x) = euclideanNorm x := by
  have hsq : euclideanNorm (R *ᵥ x) ^ 2 = euclideanNorm x ^ 2 := by
    rw [euclideanNorm_sq, euclideanNorm_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hR, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp hsq

/-- Special orthogonal matrices preserve the Euclidean norm. -/
theorem euclideanNorm_mulVec_of_mem_specialOrthogonalGroup [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup n ℝ) (x : n → ℝ) :
    euclideanNorm (R *ᵥ x) = euclideanNorm x :=
  euclideanNorm_mulVec_of_mem_orthogonalGroup hR.1 x

/-- The maximal ($\ell_\infty$) norm $\|x\|_\infty = \max_i |x_i|$ on $\mathbb{R}^n$. -/
def inftyNorm [Fintype n] (x : n → ℝ) : ℝ := ‖x‖
theorem inftyNorm_def [Fintype n] (x : n → ℝ) : inftyNorm x = ‖x‖ := by rfl
theorem inftyNorm_nonneg [Fintype n] (x : n → ℝ) : 0 ≤ inftyNorm x := norm_nonneg x
@[simp] theorem inftyNorm_zero [Fintype n] : inftyNorm (0 : n → ℝ) = 0 := by
  simp [inftyNorm_def]
@[simp] theorem inftyNorm_neg [Fintype n] (x : n → ℝ) : inftyNorm (-x) = inftyNorm x :=
  norm_neg x

theorem inftyNorm_eq_zero_iff [Fintype n] (x : n → ℝ) : inftyNorm x = 0 ↔ x = 0 := by
  rw [inftyNorm_def, norm_eq_zero]

theorem inftyNorm_pos_iff [Fintype n] {x : n → ℝ} : 0 < inftyNorm x ↔ x ≠ 0 := by
  rw [inftyNorm_def, norm_pos_iff]

theorem inftyNorm_smul [Fintype n] (c : ℝ) (x : n → ℝ) :
    inftyNorm (c • x) = |c| * inftyNorm x := by
  rw [inftyNorm_def, norm_smul, Real.norm_eq_abs, inftyNorm_def]

theorem inftyNorm_add_le [Fintype n] (x y : n → ℝ) :
    inftyNorm (x + y) ≤ inftyNorm x + inftyNorm y := norm_add_le x y

theorem abs_apply_le_inftyNorm [Fintype n] (x : n → ℝ) (i : n) :
    |x i| ≤ inftyNorm x := by
  simpa only [Real.norm_eq_abs, inftyNorm_def] using norm_le_pi_norm x i

theorem inftyNorm_le_iff [Fintype n] {x : n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    inftyNorm x ≤ r ↔ ∀ i, |x i| ≤ r := by
  rw [inftyNorm_def, pi_norm_le_iff_of_nonneg hr]; simp only [Real.norm_eq_abs]

/-- On a nonempty index type, $\|x\|_\infty = \max_i |x_i|$. -/
theorem inftyNorm_eq_sup' [Fintype n] [Nonempty n] (x : n → ℝ) :
    inftyNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  apply le_antisymm
  · have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) :=
      le_trans (abs_nonneg (x (Classical.arbitrary n)))
        (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ (Classical.arbitrary n)))
    exact (inftyNorm_le_iff hnonneg).mpr fun i ↦
      Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦ abs_apply_le_inftyNorm x i

/-- On a nonempty index type, there exists an index attaining $\|x\|_\infty$. -/
theorem exists_abs_apply_eq_inftyNorm [Fintype n] [Nonempty n] (x : n → ℝ) :
    ∃ i : n, |x i| = inftyNorm x := by
  rw [inftyNorm_eq_sup' x]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : n ↦ |x i|)
  exact ⟨i, hi.symm⟩

/-- The maximal norm is bounded by the Euclidean norm: $\|x\|_\infty \le \|x\|$. -/
theorem inftyNorm_le_euclideanNorm [Fintype n] (x : n → ℝ) :
    inftyNorm x ≤ euclideanNorm x :=
  (inftyNorm_le_iff (euclideanNorm_nonneg x)).mpr (abs_apply_le_euclideanNorm x)

/-- The closed Euclidean unit ball $\mathbb{B}_n = \{x \in \mathbb{R}^n \mid \|x\| \le 1\}$. -/
def euclideanUnitBall (n : Type*) [Fintype n] : Set (n → ℝ) := {x | euclideanNorm x ≤ 1}
theorem euclideanUnitBall_def (n : Type*) [Fintype n] :
    euclideanUnitBall n = {x | euclideanNorm x ≤ 1} := by rfl
@[simp, grind =] theorem mem_euclideanUnitBall_iff [Fintype n] {x : n → ℝ} :
    x ∈ euclideanUnitBall n ↔ euclideanNorm x ≤ 1 := by rfl

private lemma mem_smul_euclideanUnitBall_of_le_aux [Fintype n] {r : ℝ} {x : n → ℝ} (hr : 0 ≤ r)
    (hx : euclideanNorm x ≤ r) : x ∈ r • euclideanUnitBall n := by
  by_cases hr0 : r = 0
  · subst hr0
    have hx0 : x = 0 := (euclideanNorm_eq_zero_iff x).mp (le_antisymm hx (euclideanNorm_nonneg x))
    exact ⟨0, by simp, by simp [hx0]⟩
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr0 x⟩
    rw [mem_euclideanUnitBall_iff, euclideanNorm_smul, abs_of_pos (inv_pos.mpr hrpos)]
    exact (inv_mul_le_one₀ hrpos).mpr hx

/-- Exact characterization of scaled closed Euclidean balls $r \mathbb{B}_n$ for $r \ge 0$. -/
theorem mem_smul_euclideanUnitBall_iff [Fintype n] {r : ℝ} (hr : 0 ≤ r) {x : n → ℝ} :
    x ∈ r • euclideanUnitBall n ↔ euclideanNorm x ≤ r := by
  refine ⟨?_, mem_smul_euclideanUnitBall_of_le_aux hr⟩
  rintro ⟨y, hy, rfl⟩
  rw [euclideanNorm_smul, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr hy

/-- The closed $\ell_\infty$ unit ball
$\mathbb{B}_n^\infty = \{x \in \mathbb{R}^n \mid \|x\|_\infty \le 1\}$. -/
def inftyUnitBall (n : Type*) [Fintype n] : Set (n → ℝ) := {x | inftyNorm x ≤ 1}
theorem inftyUnitBall_def (n : Type*) [Fintype n] :
    inftyUnitBall n = {x | inftyNorm x ≤ 1} := by rfl
@[simp, grind =] theorem mem_inftyUnitBall_iff [Fintype n] {x : n → ℝ} :
    x ∈ inftyUnitBall n ↔ inftyNorm x ≤ 1 := by rfl

/-- Inclusion of unit balls: $\mathbb{B}_n \subseteq \mathbb{B}_n^\infty$. -/
theorem euclideanUnitBall_subset_inftyUnitBall [Fintype n] :
    euclideanUnitBall n ⊆ inftyUnitBall n :=
  fun x hx ↦ (inftyNorm_le_euclideanNorm x).trans hx

/-- The Pontryagin (or Minkowski) difference $M - N = \{z \mid z + N \subseteq M\}$ of two sets. -/
def pontryaginDiff {α : Type*} [Add α] (M N : Set α) : Set α := {z | ∀ y ∈ N, z + y ∈ M}
theorem pontryaginDiff_def {α : Type*} [Add α] (M N : Set α) :
    pontryaginDiff M N = {z | ∀ y ∈ N, z + y ∈ M} := by rfl
@[simp, grind =] theorem mem_pontryaginDiff_iff {α : Type*} [Add α] {M N : Set α} {z : α} :
    z ∈ pontryaginDiff M N ↔ ∀ y ∈ N, z + y ∈ M := by rfl

theorem add_mem_of_mem_pontryaginDiff {α : Type*} [Add α] {M N : Set α} {z y : α}
    (hz : z ∈ pontryaginDiff M N) (hy : y ∈ N) : z + y ∈ M := hz y hy

theorem add_subset_of_subset_pontryaginDiff {α : Type*} [Add α] {K M N : Set α}
    (h : K ⊆ pontryaginDiff M N) : K + N ⊆ M := by
  rintro _ ⟨z, hz, y, hy, rfl⟩; exact h hz y hy

theorem pontryaginDiff_anti_right {α : Type*} [Add α] {M N₁ N₂ : Set α} (h : N₁ ⊆ N₂) :
    pontryaginDiff M N₂ ⊆ pontryaginDiff M N₁ :=
  fun _ hz y hy ↦ hz y (h hy)

/-- The hyper-rectangle $\llbracket a, b \rrbracket = \{x \in \mathbb{R}^n \mid a \le x \le b\}$. -/
def hyperRect (a b : n → ℝ) : Set (n → ℝ) := Set.Icc a b
theorem hyperRect_def (a b : n → ℝ) : hyperRect a b = Set.Icc a b := by rfl
@[simp, grind =] theorem mem_hyperRect_iff {a b x : n → ℝ} :
    x ∈ hyperRect a b ↔ a ≤ x ∧ x ≤ b := by rfl

/-- The center $\mathrm{center}(\llbracket a, b \rrbracket) = (a + b) / 2$ of a hyper-rectangle. -/
noncomputable def hyperRectCenter (a b : n → ℝ) : n → ℝ := (1 / 2 : ℝ) • (a + b)
theorem hyperRectCenter_def (a b : n → ℝ) : hyperRectCenter a b = (1 / 2 : ℝ) • (a + b) := by rfl
@[simp, grind =] theorem hyperRectCenter_apply (a b : n → ℝ) (i : n) :
    hyperRectCenter a b i = (a i + b i) / 2 := by simp [hyperRectCenter_def, div_eq_inv_mul]

/-- The componentwise radius $\mathrm{radius}(\llbracket a, b \rrbracket) = (b - a) / 2$ of a
hyper-rectangle. -/
noncomputable def hyperRectRadius (a b : n → ℝ) : n → ℝ := (1 / 2 : ℝ) • (b - a)
theorem hyperRectRadius_def (a b : n → ℝ) : hyperRectRadius a b = (1 / 2 : ℝ) • (b - a) := by rfl
@[simp, grind =] theorem hyperRectRadius_apply (a b : n → ℝ) (i : n) :
    hyperRectRadius a b i = (b i - a i) / 2 := by simp [hyperRectRadius_def, div_eq_inv_mul]

/-- Center-radius characterization of a hyper-rectangle:
$x \in \llbracket a, b \rrbracket \iff |x - \mathrm{center}(\llbracket a, b \rrbracket)| \le
\mathrm{radius}(\llbracket a, b \rrbracket)$. -/
theorem mem_hyperRect_iff_abs_sub_center_le_radius {a b x : n → ℝ} :
    x ∈ hyperRect a b ↔ vecAbs (x - hyperRectCenter a b) ≤ hyperRectRadius a b := by
  rw [mem_hyperRect_iff, Pi.le_def, Pi.le_def, Pi.le_def]
  simp only [vecAbs_apply, Pi.sub_apply, hyperRectCenter_apply, hyperRectRadius_apply, abs_le]
  refine ⟨fun ⟨ha, hb⟩ i ↦ ⟨by linarith [ha i], by linarith [hb i]⟩,
    fun h ↦ ⟨fun i ↦ by linarith [(h i).1], fun i ↦ by linarith [(h i).2]⟩⟩

/-- The $\ell_\infty$ unit ball $\mathbb{B}_n^\infty$ equals the hyper-rectangle
$\llbracket -1_n, 1_n \rrbracket$. -/
theorem inftyUnitBall_eq_hyperRect [Fintype n] :
    inftyUnitBall n = hyperRect (-onesVec n) (onesVec n) := by
  ext x
  rw [mem_inftyUnitBall_iff, inftyNorm_le_iff zero_le_one, mem_hyperRect_iff, Pi.le_def, Pi.le_def]
  simp only [abs_le, Pi.neg_apply, onesVec_apply, forall_and]

/-- Exact Minkowski sum of a nonempty hyper-rectangle with a symmetric box
$\llbracket -r, r\rrbracket$. -/
theorem hyperRect_add_symm_eq {a b r : n → ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    hyperRect a b + hyperRect (-r) r = hyperRect (a - r) (b + r) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hya, hyb⟩, z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 := hya i; have h2 : -r i ≤ z i := hz1 i
      simp only [Pi.add_apply, Pi.sub_apply]; linarith
    · have h1 := hyb i; have h2 := hz2 i
      simp only [Pi.add_apply]; linarith
  · rintro ⟨hxa, hxb⟩
    let y : n → ℝ := fun i ↦ min (max (x i) (a i)) (b i)
    have hya : a ≤ y := fun i ↦ le_min (le_max_right _ _) (hab i)
    have hyb : y ≤ b := fun i ↦ min_le_right _ _
    have hclamp : ∀ i, -r i ≤ x i - y i ∧ x i - y i ≤ r i := by
      intro i
      have hxai : a i - r i ≤ x i := hxa i
      have hxbi : x i ≤ b i + r i := hxb i
      have hri : 0 ≤ r i := hr i
      have habi : a i ≤ b i := hab i
      dsimp only [y]
      rcases le_total (x i) (a i) with h1 | h1
      · rw [max_eq_right h1, min_eq_left habi]; constructor <;> linarith
      · rw [max_eq_left h1]
        rcases le_total (x i) (b i) with h2 | h2
        · rw [min_eq_left h2]; constructor <;> linarith
        · rw [min_eq_right h2]; constructor <;> linarith
    exact ⟨y, ⟨hya, hyb⟩, x - y, ⟨fun i ↦ (hclamp i).1, fun i ↦ (hclamp i).2⟩,
      add_sub_cancel y x⟩

/-- Exact Pontryagin difference of a hyper-rectangle with a symmetric box
$\llbracket -r, r\rrbracket$. -/
theorem pontryaginDiff_hyperRect_symm_eq {a b r : n → ℝ} (hr : 0 ≤ r) :
    pontryaginDiff (hyperRect a b) (hyperRect (-r) r) = hyperRect (a + r) (b - r) := by
  ext z
  rw [mem_pontryaginDiff_iff, mem_hyperRect_iff]
  constructor
  · intro hz
    have hneg_mem : -r ∈ hyperRect (-r) r :=
      ⟨le_rfl, fun i ↦ by have hri : 0 ≤ r i := hr i; simp only [Pi.neg_apply]; linarith⟩
    have hpos_mem : r ∈ hyperRect (-r) r :=
      ⟨fun i ↦ by have hri : 0 ≤ r i := hr i; simp only [Pi.neg_apply]; linarith, le_rfl⟩
    have h1 := (hz (-r) hneg_mem).1
    have h2 := (hz r hpos_mem).2
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1i : a i ≤ z i + -r i := h1 i
      simp only [Pi.add_apply]; linarith
    · have h2i : z i + r i ≤ b i := h2 i
      simp only [Pi.sub_apply]; linarith
  · rintro ⟨hza, hzb⟩ y ⟨hy1, hy2⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 : a i + r i ≤ z i := hza i
      have h2 : -r i ≤ y i := hy1 i
      simp only [Pi.add_apply]; linarith
    · have h1 : z i ≤ b i - r i := hzb i
      have h2 : y i ≤ r i := hy2 i
      simp only [Pi.add_apply]; linarith

end VectorsAndSets

end

end Papers.arxiv_2405_20502
