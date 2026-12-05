module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartan Choulakian, "Geometric
   Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional
   Sparse Data", arXiv:2410.15231, https://arxiv.org/abs/2410.15231. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2410_15231.LpProjections

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norms, Variational Spectral/Grothendieck Formulas, and TSVD Transition Equations

This module formalizes the matrix norm infrastructure and variational characterizations from
Section 6.0 and Section 6.1 of Vartan Choulakian's
"Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of
High-Dimensional Sparse Data" (`arXiv:2410.15231`), under standard Lean axioms.

## Main declarations

* Entrywise norms: `l1MatNorm`, `l2MatNorm`, `l2MatNorm_eq_frobeniusNorm`, `l1MatNorm_vecMulVec`,
  `l2MatNorm_vecMulVec`.
* Euclidean spectral (`2 → 2`) operator norm `spectralMatNorm`, unit-sphere and bilinear attainment
  (`exists_spectralMatNorm_attained_right`, `exists_spectralMatNorm_attained_left`,
  `exists_spectralMatNorm_attained_bilinear`), and the three variational characterizations of
  Eq (16) (`spectralMatNorm_eq_iSup_right`, `spectralMatNorm_eq_iSup_left`,
  `spectralMatNorm_eq_sSup_bilinear`).
* Corner vectors `pmOneVec` and Grothendieck (`∞ → 1`) norm `grothendieckMatNorm`, corner
  attainment (`exists_grothendieckMatNorm_corners`), all five variational characterizations of
  Eq (17) (`grothendieckMatNorm_eq_iSup_right`, `grothendieckMatNorm_eq_max_right`,
  `grothendieckMatNorm_eq_iSup_left`, `grothendieckMatNorm_eq_max_left`,
  `grothendieckMatNorm_eq_sSup_bilinear`), and unconditional existence of TSVD step pairs
  satisfying Eq (18) (`exists_tsvd_step_transition`).
-/

@[expose] public section

namespace Papers.arxiv_2410_15231

open Matrix
open scoped RealInnerProductSpace

noncomputable section

section Helpers

private lemma linftyVecNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    linftyVecNorm (c • x) = |c| * linftyVecNorm x := by
  have h : WithLp.toLp ⊤ (c • x) = c • WithLp.toLp ⊤ x := rfl
  rw [linftyVecNorm_def, h, norm_smul, Real.norm_eq_abs, linftyVecNorm_def]

private lemma linftyVecNorm_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < linftyVecNorm x :=
  (linftyVecNorm_nonneg x).lt_of_ne' ((linftyVecNorm_eq_zero_iff x).not.mpr hx)

private lemma abs_le_linftyVecNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ linftyVecNorm x := by
  rw [linftyVecNorm_eq_ciSup]
  exact le_ciSup (f := fun j ↦ |x j|) (Finite.bddAbove_range _) i

private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · simp
  · rw [Real.sign_of_pos h]; norm_num

private lemma dotProduct_le_l2VecNorm_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    x ⬝ᵥ y ≤ l2VecNorm x * l2VecNorm y := by
  have hcs := real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have hinner : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = x ⬝ᵥ y := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  simpa only [hinner, l2VecNorm_def] using hcs

private lemma abs_dotProduct_le_linfty_mul_l1 {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ linftyVecNorm u * l1VecNorm v := by
  rw [dotProduct, l1VecNorm_eq_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le_linftyVecNorm u i) (abs_nonneg (v i))

private lemma dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : (Xᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (X *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma coord_eq_abs_of_dotProduct_eq {α : Type*} [Fintype α] {u x : α → ℝ}
    (hu : ∀ i, |u i| ≤ 1) (hsum : u ⬝ᵥ x = l1VecNorm x) (i : α) : u i * x i = |x i| := by
  have hle : ∀ j ∈ (Finset.univ : Finset α), u j * x j ≤ |x j| := fun j _ ↦
    (le_abs_self _).trans <| by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _)).trans (by rw [one_mul])
  exact (Finset.sum_eq_sum_iff_of_le hle).mp (hsum.trans (l1VecNorm_eq_sum x)) i (Finset.mem_univ i)

end Helpers

section EntrywiseAndSpectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Entrywise `l_1` norm `‖X‖_1 = ∑ i, ∑ j, |X i j|` on `Matrix ι κ ℝ`. -/
def l1MatNorm (X : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, |X i j|

/-- Entrywise `l_2` (Frobenius) norm `‖X‖_2 = √(∑ i, ∑ j, X i j ^ 2)` on `Matrix ι κ ℝ`. -/
def l2MatNorm (X : Matrix ι κ ℝ) : ℝ := √(∑ i, ∑ j, X i j ^ 2)

lemma l1MatNorm_def (X : Matrix ι κ ℝ) : l1MatNorm X = ∑ i, ∑ j, |X i j| := rfl
lemma l2MatNorm_def (X : Matrix ι κ ℝ) : l2MatNorm X = √(∑ i, ∑ j, X i j ^ 2) := rfl

open scoped Matrix.Norms.Frobenius in
lemma l2MatNorm_eq_frobeniusNorm (X : Matrix ι κ ℝ) : l2MatNorm X = ‖X‖ := by
  rw [l2MatNorm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

lemma l1MatNorm_nonneg (X : Matrix ι κ ℝ) : 0 ≤ l1MatNorm X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l2MatNorm_nonneg (X : Matrix ι κ ℝ) : 0 ≤ l2MatNorm X := Real.sqrt_nonneg _

lemma l2MatNorm_sq_eq_sum (X : Matrix ι κ ℝ) : l2MatNorm X ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  rw [l2MatNorm_def, Real.sq_sqrt (by positivity)]

@[simp]
lemma l1MatNorm_eq_zero_iff (X : Matrix ι κ ℝ) : l1MatNorm X = 0 ↔ X = 0 := by
  rw [l1MatNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  constructor
  · intro h
    ext i j
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j))
  · rintro rfl i _; simp

@[simp]
lemma l2MatNorm_eq_zero_iff (X : Matrix ι κ ℝ) : l2MatNorm X = 0 ↔ X = 0 := by
  rw [l2MatNorm_def, Real.sqrt_eq_zero (by positivity),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  constructor
  · intro h
    ext i j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j))
  · rintro rfl i _; simp

lemma l1MatNorm_smul (c : ℝ) (X : Matrix ι κ ℝ) : l1MatNorm (c • X) = |c| * l1MatNorm X := by
  simp only [l1MatNorm_def, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

lemma l1MatNorm_add_le (X Y : Matrix ι κ ℝ) : l1MatNorm (X + Y) ≤ l1MatNorm X + l1MatNorm Y := by
  simp only [l1MatNorm_def, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_add_le _ _

/-- Entrywise `l_1` norm of a rank-one outer product: `‖a bᵀ‖_1 = ‖a‖_1 ‖b‖_1`. -/
theorem l1MatNorm_vecMulVec (a : ι → ℝ) (b : κ → ℝ) :
    l1MatNorm (Matrix.vecMulVec a b) = l1VecNorm a * l1VecNorm b := by
  simp only [l1MatNorm_def, Matrix.vecMulVec_apply, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    l1VecNorm_eq_sum]

/-- Entrywise `l_2` norm of a rank-one outer product: `‖a bᵀ‖_2 = ‖a‖_2 ‖b‖_2`. -/
theorem l2MatNorm_vecMulVec (a : ι → ℝ) (b : κ → ℝ) :
    l2MatNorm (Matrix.vecMulVec a b) = l2VecNorm a * l2VecNorm b := by
  refine (sq_eq_sq₀ (l2MatNorm_nonneg _)
    (mul_nonneg (l2VecNorm_nonneg a) (l2VecNorm_nonneg b))).mp ?_
  rw [mul_pow, l2MatNorm_sq_eq_sum, l2VecNorm_sq_eq_sum, l2VecNorm_sq_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.vecMulVec_apply]; ring

/-- Euclidean spectral (`2 → 2`) operator norm on `Matrix ι κ ℝ`. -/
def spectralMatNorm [DecidableEq κ] (X : Matrix ι κ ℝ) : ℝ :=
  @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X

lemma spectralMatNorm_def [DecidableEq κ] (X : Matrix ι κ ℝ) :
    spectralMatNorm X =
      @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X := rfl

lemma spectralMatNorm_nonneg [DecidableEq κ] (X : Matrix ι κ ℝ) : 0 ≤ spectralMatNorm X := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_nonneg X

lemma spectralMatNorm_mulVec_le [DecidableEq κ] (X : Matrix ι κ ℝ) (b : κ → ℝ) :
    l2VecNorm (X *ᵥ b) ≤ spectralMatNorm X * l2VecNorm b := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 b)

lemma spectralMatNorm_le_of_forall [DecidableEq κ] {X : Matrix ι κ ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b : κ → ℝ, l2VecNorm (X *ᵥ b) ≤ c * l2VecNorm b) : spectralMatNorm X ≤ c := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralMatNorm_def, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun y ↦ h y.ofLp

lemma spectralMatNorm_transpose [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    spectralMatNorm Xᵀ = spectralMatNorm X := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [spectralMatNorm_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose X

/-- Attainment of the spectral norm on the `l_2` unit sphere when `[Nonempty κ]`. -/
theorem exists_spectralMatNorm_attained_right [DecidableEq κ] [Nonempty κ] (X : Matrix ι κ ℝ) :
    ∃ b : κ → ℝ, l2VecNorm b = 1 ∧ l2VecNorm (X *ᵥ b) = spectralMatNorm X := by
  open scoped Matrix.Norms.L2Operator in
  let S : Set (EuclideanSpace ℝ κ) := Metric.sphere 0 1
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X
  obtain ⟨y₀, hy₀S, hy₀max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ κ) 1).exists_isMaxOn
    ⟨PiLp.single 2 k₀ 1, by simp [PiLp.norm_single]⟩ (Continuous.norm T.continuous).continuousOn
  have hy₀_norm : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp hy₀S
  have hle_op : spectralMatNorm X ≤ ‖T y₀‖ := by
    rw [spectralMatNorm_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hsph : (‖y‖⁻¹ • y) ∈ S := by simp [S, norm_smul, norm_ne_zero_iff.mpr hy]
      have hmax : ‖T (‖y‖⁻¹ • y)‖ ≤ ‖T y₀‖ := hy₀max hsph
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
        at hmax
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hy)).mp hmax |>.trans (le_of_eq (mul_comm _ _))
  refine ⟨y₀.ofLp, hy₀_norm, le_antisymm ?_ hle_op⟩
  simpa only [show l2VecNorm y₀.ofLp = 1 from hy₀_norm, mul_one] using
    spectralMatNorm_mulVec_le X y₀.ofLp

/-- Attainment of the spectral norm on the left `l_2` unit sphere when `[Nonempty ι]`. -/
theorem exists_spectralMatNorm_attained_left [DecidableEq κ] [Nonempty ι] (X : Matrix ι κ ℝ) :
    ∃ a : ι → ℝ, l2VecNorm a = 1 ∧ l2VecNorm (Xᵀ *ᵥ a) = spectralMatNorm X := by
  classical
  obtain ⟨a, ha1, ha2⟩ := exists_spectralMatNorm_attained_right Xᵀ
  exact ⟨a, ha1, ha2.trans (spectralMatNorm_transpose X)⟩

/-- Attainment of the spectral norm in the bilinear form of Eq (16). -/
theorem exists_spectralMatNorm_attained_bilinear [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (X : Matrix ι κ ℝ) :
    ∃ (a : ι → ℝ) (b : κ → ℝ),
      l2VecNorm a = 1 ∧ l2VecNorm b = 1 ∧ a ⬝ᵥ (X *ᵥ b) = spectralMatNorm X := by
  obtain ⟨b, hb1, hb2⟩ := exists_spectralMatNorm_attained_right X
  by_cases h0 : spectralMatNorm X = 0
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    classical
    let a : ι → ℝ := Pi.single i₀ 1
    have ha1 : l2VecNorm a = 1 := (sq_eq_sq₀ (l2VecNorm_nonneg _) zero_le_one).mp <| by
      rw [l2VecNorm_sq_eq_sum]; simp [a, Pi.single_apply]
    have hXb : X *ᵥ b = 0 := (l2VecNorm_eq_zero_iff _).mp (hb2.trans h0)
    exact ⟨a, b, ha1, hb1, by simp [hXb, h0]⟩
  · have hpos : 0 < spectralMatNorm X := (spectralMatNorm_nonneg X).lt_of_ne' h0
    let a : ι → ℝ := (1 / spectralMatNorm X) • (X *ᵥ b)
    have ha1 : l2VecNorm a = 1 := by
      rw [l2VecNorm_smul, abs_of_pos (one_div_pos.mpr hpos), hb2]; field_simp [hpos.ne']
    have hdot : a ⬝ᵥ (X *ᵥ b) = spectralMatNorm X := by
      rw [show a = (1 / spectralMatNorm X) • (X *ᵥ b) from rfl, smul_dotProduct, smul_eq_mul,
        ← l2VecNorm_sq_eq_dotProduct, hb2]; field_simp [hpos.ne']
    exact ⟨a, b, ha1, hb1, hdot⟩

/-- Eq (16), right quotient form: `‖X‖_{2→2} = ⨆ b ≠ 0, ‖X b‖_2 / ‖b‖_2`. -/
theorem spectralMatNorm_eq_iSup_right [DecidableEq κ] [Nonempty κ] (X : Matrix ι κ ℝ) :
    spectralMatNorm X = ⨆ (b : κ → ℝ) (_ : b ≠ 0), l2VecNorm (X *ᵥ b) / l2VecNorm b := by
  let g : (κ → ℝ) → ℝ := fun b ↦ ⨆ (_ : b ≠ 0), l2VecNorm (X *ᵥ b) / l2VecNorm b
  have hle : ∀ b : κ → ℝ, g b ≤ spectralMatNorm X := fun b ↦ by
    by_cases hb : b = 0
    · have hg0 : g b = 0 := by
        dsimp [g]; rw [iSup, Set.range_eq_empty_iff.mpr ⟨fun h ↦ h hb⟩, Real.sSup_empty]
      rw [hg0]; exact spectralMatNorm_nonneg X
    · have hg : g b = l2VecNorm (X *ᵥ b) / l2VecNorm b := by simp [g, hb]
      rw [hg, div_le_iff₀ (l2VecNorm_pos_of_ne_zero hb)]
      exact spectralMatNorm_mulVec_le X b
  refine le_antisymm ?_ (ciSup_le hle)
  obtain ⟨b₀, hb₀1, hb₀2⟩ := exists_spectralMatNorm_attained_right X
  have hb₀ : b₀ ≠ 0 := fun h0 ↦ by
    rw [h0, (l2VecNorm_eq_zero_iff 0).mpr rfl] at hb₀1; norm_num at hb₀1
  have hg0 : g b₀ = spectralMatNorm X := by simp [g, hb₀, hb₀1, hb₀2]
  rw [← hg0]
  exact le_ciSup (f := g) ⟨spectralMatNorm X, Set.forall_mem_range.mpr hle⟩ b₀

/-- Eq (16), left quotient form: `‖X‖_{2→2} = ⨆ a ≠ 0, ‖Xᵀ a‖_2 / ‖a‖_2`. -/
theorem spectralMatNorm_eq_iSup_left [DecidableEq κ] [Nonempty ι] (X : Matrix ι κ ℝ) :
    spectralMatNorm X = ⨆ (a : ι → ℝ) (_ : a ≠ 0), l2VecNorm (Xᵀ *ᵥ a) / l2VecNorm a := by
  classical
  rw [← spectralMatNorm_transpose X]
  exact spectralMatNorm_eq_iSup_right Xᵀ

/-- Eq (16), bilinear form: `‖X‖_{2→2} = sup { a ⬝ᵥ (X *ᵥ b) | ‖a‖_2 = 1 ∧ ‖b‖_2 = 1 }`. -/
theorem spectralMatNorm_eq_sSup_bilinear [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (X : Matrix ι κ ℝ) :
    spectralMatNorm X =
      sSup { r : ℝ | ∃ (a : ι → ℝ) (b : κ → ℝ),
        l2VecNorm a = 1 ∧ l2VecNorm b = 1 ∧ r = a ⬝ᵥ (X *ᵥ b) } := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hdot⟩ := exists_spectralMatNorm_attained_bilinear X
  have hmem : spectralMatNorm X ∈ { r : ℝ | ∃ (a : ι → ℝ) (b : κ → ℝ),
      l2VecNorm a = 1 ∧ l2VecNorm b = 1 ∧ r = a ⬝ᵥ (X *ᵥ b) } := ⟨a₀, b₀, ha₀, hb₀, hdot.symm⟩
  have hbd : ∀ r ∈ { r : ℝ | ∃ (a : ι → ℝ) (b : κ → ℝ),
      l2VecNorm a = 1 ∧ l2VecNorm b = 1 ∧ r = a ⬝ᵥ (X *ᵥ b) }, r ≤ spectralMatNorm X := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    calc
      a ⬝ᵥ (X *ᵥ b) ≤ l2VecNorm a * l2VecNorm (X *ᵥ b) := dotProduct_le_l2VecNorm_mul _ _
      _ ≤ l2VecNorm a * (spectralMatNorm X * l2VecNorm b) :=
          mul_le_mul_of_nonneg_left (spectralMatNorm_mulVec_le X b) (l2VecNorm_nonneg _)
      _ = spectralMatNorm X := by rw [ha, hb]; ring
  exact le_antisymm (le_csSup ⟨spectralMatNorm X, hbd⟩ hmem) (csSup_le ⟨_, hmem⟩ hbd)

end EntrywiseAndSpectral

section GrothendieckAndTSVD

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Corner sign vector in `{-1, 1}^α` corresponding to a Boolean mask `s : α → Bool`. -/
def pmOneVec {α : Type*} (s : α → Bool) : α → ℝ := fun i ↦ if s i then 1 else -1

/-- Definitional unfolding of `pmOneVec`. -/
lemma pmOneVec_def {α : Type*} (s : α → Bool) :
    pmOneVec s = fun i ↦ if s i then 1 else -1 := rfl

lemma pmOneVec_apply {α : Type*} (s : α → Bool) (i : α) :
    pmOneVec s i = if s i then 1 else -1 := rfl

lemma abs_pmOneVec {α : Type*} (s : α → Bool) (i : α) : |pmOneVec s i| = 1 := by
  by_cases h : s i <;> simp [pmOneVec, h]

lemma linftyVecNorm_pmOneVec {α : Type*} [Fintype α] [Nonempty α] (s : α → Bool) :
    linftyVecNorm (pmOneVec s) = 1 := by
  rw [linftyVecNorm_eq_sup']; simp [abs_pmOneVec]

lemma linftyVecNorm_pmOneVec_le {α : Type*} [Fintype α] (s : α → Bool) :
    linftyVecNorm (pmOneVec s) ≤ 1 := by
  by_cases h : Nonempty α
  · exact (linftyVecNorm_pmOneVec s).le
  · have : IsEmpty α := not_nonempty_iff.mp h
    rw [show pmOneVec s = 0 from Subsingleton.elim _ _, (linftyVecNorm_eq_zero_iff 0).mpr rfl]
    norm_num

/-- Grothendieck (`∞ → 1`) matrix norm on `Matrix ι κ ℝ`. -/
def grothendieckMatNorm [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) : ℝ :=
  Finset.sup' (Finset.univ : Finset ((ι → Bool) × (κ → Bool))) Finset.univ_nonempty
    fun p ↦ pmOneVec p.1 ⬝ᵥ (X *ᵥ pmOneVec p.2)

lemma grothendieckMatNorm_nonneg [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    0 ≤ grothendieckMatNorm X := by
  let p₁ : (ι → Bool) × (κ → Bool) := (fun _ ↦ true, fun _ ↦ true)
  let p₂ : (ι → Bool) × (κ → Bool) := (fun _ ↦ false, fun _ ↦ true)
  have h1 : pmOneVec p₁.1 ⬝ᵥ (X *ᵥ pmOneVec p₁.2) ≤ grothendieckMatNorm X :=
    Finset.le_sup' (fun p : (ι → Bool) × (κ → Bool) ↦ pmOneVec p.1 ⬝ᵥ (X *ᵥ pmOneVec p.2))
      (Finset.mem_univ p₁)
  have h2 : pmOneVec p₂.1 ⬝ᵥ (X *ᵥ pmOneVec p₂.2) ≤ grothendieckMatNorm X :=
    Finset.le_sup' (fun p : (ι → Bool) × (κ → Bool) ↦ pmOneVec p.1 ⬝ᵥ (X *ᵥ pmOneVec p.2))
      (Finset.mem_univ p₂)
  have hneg : pmOneVec p₂.1 ⬝ᵥ (X *ᵥ pmOneVec p₂.2) = -(pmOneVec p₁.1 ⬝ᵥ (X *ᵥ pmOneVec p₁.2)) := by
    simp [p₁, p₂, pmOneVec, dotProduct]
  linarith

lemma grothendieckMatNorm_transpose [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    grothendieckMatNorm Xᵀ = grothendieckMatNorm X := by
  rw [grothendieckMatNorm, grothendieckMatNorm]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun ⟨u, v⟩ _ ↦ ?_
    have hdot : pmOneVec u ⬝ᵥ (Xᵀ *ᵥ pmOneVec v) = pmOneVec v ⬝ᵥ (X *ᵥ pmOneVec u) := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec]
    rw [hdot]
    exact Finset.le_sup' (fun p : (ι → Bool) × (κ → Bool) ↦ pmOneVec p.1 ⬝ᵥ (X *ᵥ pmOneVec p.2))
      (Finset.mem_univ (v, u))
  · refine Finset.sup'_le _ _ fun ⟨u, v⟩ _ ↦ ?_
    have hdot : pmOneVec u ⬝ᵥ (X *ᵥ pmOneVec v) = pmOneVec v ⬝ᵥ (Xᵀ *ᵥ pmOneVec u) := by
      rw [← dotProduct_transpose_mulVec, dotProduct_comm]
    rw [hdot]
    exact Finset.le_sup' (fun p : (κ → Bool) × (ι → Bool) ↦ pmOneVec p.1 ⬝ᵥ (Xᵀ *ᵥ pmOneVec p.2))
      (Finset.mem_univ (v, u))

lemma dotProduct_mulVec_le_grothendieckMatNorm [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ)
    {u : ι → ℝ} {v : κ → ℝ} (hu : linftyVecNorm u ≤ 1) (hv : linftyVecNorm v ≤ 1) :
    u ⬝ᵥ (X *ᵥ v) ≤ grothendieckMatNorm X := by
  let s_u : ι → Bool := fun i ↦ decide (0 ≤ (X *ᵥ v) i)
  have h1 : u ⬝ᵥ (X *ᵥ v) ≤ pmOneVec s_u ⬝ᵥ (X *ᵥ v) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui : |u i| ≤ 1 := (abs_le_linftyVecNorm u i).trans hu
    have hub : u i * (X *ᵥ v) i ≤ |(X *ᵥ v) i| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hui (abs_nonneg _)).trans (by rw [one_mul])
    refine hub.trans_eq ?_
    by_cases hn : 0 ≤ (X *ᵥ v) i
    · simp [s_u, pmOneVec, hn, abs_of_nonneg hn]
    · simp [s_u, pmOneVec, hn, abs_of_neg (lt_of_not_ge hn)]
  let w : κ → ℝ := Xᵀ *ᵥ pmOneVec s_u
  let s_v : κ → Bool := fun j ↦ decide (0 ≤ w j)
  have h2 : pmOneVec s_u ⬝ᵥ (X *ᵥ v) ≤ pmOneVec s_u ⬝ᵥ (X *ᵥ pmOneVec s_v) := by
    rw [← dotProduct_transpose_mulVec, ← dotProduct_transpose_mulVec]
    change w ⬝ᵥ v ≤ w ⬝ᵥ pmOneVec s_v
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hvj : |v j| ≤ 1 := (abs_le_linftyVecNorm v j).trans hv
    have hvb : w j * v j ≤ |w j| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hvj (abs_nonneg _)).trans (by rw [mul_one])
    refine hvb.trans_eq ?_
    by_cases hn : 0 ≤ w j
    · simp [s_v, pmOneVec, hn, abs_of_nonneg hn]
    · simp [s_v, pmOneVec, hn, abs_of_neg (lt_of_not_ge hn)]
  exact h1.trans (h2.trans (Finset.le_sup'
    (fun p : (ι → Bool) × (κ → Bool) ↦ pmOneVec p.1 ⬝ᵥ (X *ᵥ pmOneVec p.2))
    (Finset.mem_univ (s_u, s_v))))

lemma l1VecNorm_mulVec_le_grothendieckMatNorm [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ)
    {v : κ → ℝ} (hv : linftyVecNorm v ≤ 1) : l1VecNorm (X *ᵥ v) ≤ grothendieckMatNorm X := by
  let s : ι → Bool := fun i ↦ decide (0 ≤ (X *ᵥ v) i)
  have hs_eq : l1VecNorm (X *ᵥ v) = pmOneVec s ⬝ᵥ (X *ᵥ v) := by
    rw [l1VecNorm_eq_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hn : 0 ≤ (X *ᵥ v) i
    · simp [s, pmOneVec, hn, abs_of_nonneg hn]
    · simp [s, pmOneVec, hn, abs_of_neg (lt_of_not_ge hn)]
  rw [hs_eq]
  exact dotProduct_mulVec_le_grothendieckMatNorm X (linftyVecNorm_pmOneVec_le s) hv

lemma l1VecNorm_mulVec_le_grothendieckMatNorm_mul [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    l1VecNorm (X *ᵥ v) ≤ grothendieckMatNorm X * linftyVecNorm v := by
  by_cases hv : v = 0
  · simp [hv, (l1VecNorm_eq_zero_iff 0).mpr rfl, (linftyVecNorm_eq_zero_iff 0).mpr rfl]
  · have hpos : 0 < linftyVecNorm v := linftyVecNorm_pos_of_ne_zero hv
    let v' : κ → ℝ := (1 / linftyVecNorm v) • v
    have hv' : linftyVecNorm v' = 1 := by
      rw [linftyVecNorm_smul, abs_of_pos (one_div_pos.mpr hpos)]; field_simp [hpos.ne']
    have hle := l1VecNorm_mulVec_le_grothendieckMatNorm X hv'.le
    have hmul : l1VecNorm (X *ᵥ v') = (linftyVecNorm v)⁻¹ * l1VecNorm (X *ᵥ v) := by
      dsimp [v']; rw [one_div, Matrix.mulVec_smul, l1VecNorm_smul, abs_of_pos (inv_pos.mpr hpos)]
    rw [hmul, inv_mul_le_iff₀ hpos, mul_comm] at hle
    exact hle

lemma grothendieckMatNorm_eq_zero_iff [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    grothendieckMatNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    ext i j
    let v₁ : κ → Bool := fun _ ↦ true
    let v₂ : κ → Bool := fun k ↦ if k = j then false else true
    have hX1 : X *ᵥ pmOneVec v₁ = 0 := (l1VecNorm_eq_zero_iff _).mp <|
      le_antisymm (h0 ▸ l1VecNorm_mulVec_le_grothendieckMatNorm X (linftyVecNorm_pmOneVec_le v₁))
        (l1VecNorm_nonneg _)
    have hX2 : X *ᵥ pmOneVec v₂ = 0 := (l1VecNorm_eq_zero_iff _).mp <|
      le_antisymm (h0 ▸ l1VecNorm_mulVec_le_grothendieckMatNorm X (linftyVecNorm_pmOneVec_le v₂))
        (l1VecNorm_nonneg _)
    have hdiff : pmOneVec v₁ - pmOneVec v₂ = (2 : ℝ) • Pi.single j (1 : ℝ) := by
      ext k; by_cases hk : k = j <;> simp [v₁, v₂, pmOneVec, hk]; norm_num
    have hmul : X *ᵥ (pmOneVec v₁ - pmOneVec v₂) = 0 := by
      rw [Matrix.mulVec_sub, hX1, hX2, sub_self]
    rw [hdiff, Matrix.mulVec_smul, Matrix.mulVec_single] at hmul
    have hi := congrFun hmul i
    simp only [Pi.smul_apply, MulOpposite.op_one, one_smul, smul_eq_mul, Pi.zero_apply,
      Matrix.col_apply] at hi
    rw [Matrix.zero_apply]
    linarith
  · rintro rfl; simp [grothendieckMatNorm, dotProduct]

lemma grothendieckMatNorm_pos_of_ne_zero [DecidableEq ι] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : X ≠ 0) : 0 < grothendieckMatNorm X :=
  (grothendieckMatNorm_nonneg X).lt_of_ne' ((grothendieckMatNorm_eq_zero_iff X).not.mpr hX)

/-- Attainment of `grothendieckMatNorm X` at a corner pair `u₀ ∈ {-1, 1}^ι`, `v₀ ∈ {-1, 1}^κ`. -/
theorem exists_grothendieckMatNorm_corners [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    ∃ (u₀ : ι → Bool) (v₀ : κ → Bool),
      pmOneVec u₀ ⬝ᵥ (X *ᵥ pmOneVec v₀) = grothendieckMatNorm X ∧
      l1VecNorm (X *ᵥ pmOneVec v₀) = grothendieckMatNorm X ∧
      l1VecNorm (Xᵀ *ᵥ pmOneVec u₀) = grothendieckMatNorm X := by
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset ((ι → Bool) × (κ → Bool))).Nonempty)
    (fun p ↦ pmOneVec p.1 ⬝ᵥ (X *ᵥ pmOneVec p.2))
  have heq : pmOneVec u₀ ⬝ᵥ (X *ᵥ pmOneVec v₀) = grothendieckMatNorm X := hmax.symm
  have hu_le := linftyVecNorm_pmOneVec_le u₀
  have hv_le := linftyVecNorm_pmOneVec_le v₀
  have h1 : l1VecNorm (X *ᵥ pmOneVec v₀) = grothendieckMatNorm X :=
    le_antisymm (l1VecNorm_mulVec_le_grothendieckMatNorm X hv_le) <| by
      rw [← heq]
      exact (le_abs_self _).trans <| (abs_dotProduct_le_linfty_mul_l1 _ _).trans <|
        (mul_le_mul_of_nonneg_right hu_le (l1VecNorm_nonneg _)).trans (by rw [one_mul])
  have h2 : l1VecNorm (Xᵀ *ᵥ pmOneVec u₀) = grothendieckMatNorm X := by
    rw [← grothendieckMatNorm_transpose X]
    refine le_antisymm (l1VecNorm_mulVec_le_grothendieckMatNorm Xᵀ hu_le) ?_
    rw [grothendieckMatNorm_transpose X, ← heq, ← dotProduct_transpose_mulVec, dotProduct_comm]
    exact (le_abs_self _).trans <| (abs_dotProduct_le_linfty_mul_l1 _ _).trans <|
      (mul_le_mul_of_nonneg_right hv_le (l1VecNorm_nonneg _)).trans (by rw [one_mul])
  exact ⟨u₀, v₀, heq, h1, h2⟩

/-- Eq (17), first equality: `‖X‖_{∞→1} = ⨆ v ≠ 0, ‖X v‖_1 / ‖v‖_∞`. -/
theorem grothendieckMatNorm_eq_iSup_right [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    (X : Matrix ι κ ℝ) :
    grothendieckMatNorm X = ⨆ (v : κ → ℝ) (_ : v ≠ 0), l1VecNorm (X *ᵥ v) / linftyVecNorm v := by
  let g : (κ → ℝ) → ℝ := fun v ↦ ⨆ (_ : v ≠ 0), l1VecNorm (X *ᵥ v) / linftyVecNorm v
  have hle : ∀ v : κ → ℝ, g v ≤ grothendieckMatNorm X := fun v ↦ by
    by_cases hv : v = 0
    · have hg0 : g v = 0 := by
        dsimp [g]; rw [iSup, Set.range_eq_empty_iff.mpr ⟨fun h ↦ h hv⟩, Real.sSup_empty]
      rw [hg0]; exact grothendieckMatNorm_nonneg X
    · have hg : g v = l1VecNorm (X *ᵥ v) / linftyVecNorm v := by simp [g, hv]
      rw [hg, div_le_iff₀ (linftyVecNorm_pos_of_ne_zero hv)]
      exact l1VecNorm_mulVec_le_grothendieckMatNorm_mul X v
  refine le_antisymm ?_ (ciSup_le hle)
  obtain ⟨_, v₀, _, h1, _⟩ := exists_grothendieckMatNorm_corners X
  have hv₀_linfty : linftyVecNorm (pmOneVec v₀) = 1 := linftyVecNorm_pmOneVec v₀
  have hv₀_ne : pmOneVec v₀ ≠ 0 := fun h0 ↦ by
    rw [h0, (linftyVecNorm_eq_zero_iff 0).mpr rfl] at hv₀_linfty; norm_num at hv₀_linfty
  have hg0 : g (pmOneVec v₀) = grothendieckMatNorm X := by simp [g, hv₀_ne, hv₀_linfty, h1]
  rw [← hg0]
  exact le_ciSup (f := g) ⟨grothendieckMatNorm X, Set.forall_mem_range.mpr hle⟩ (pmOneVec v₀)

/-- Eq (17), second equality: `‖X‖_{∞→1} = max_{v ∈ {-1, 1}^κ} ‖X v‖_1`. -/
theorem grothendieckMatNorm_eq_max_right [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    grothendieckMatNorm X = Finset.sup' (Finset.univ : Finset (κ → Bool)) Finset.univ_nonempty
      fun v ↦ l1VecNorm (X *ᵥ pmOneVec v) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun v _ ↦
    l1VecNorm_mulVec_le_grothendieckMatNorm X (linftyVecNorm_pmOneVec_le v))
  obtain ⟨_, v₀, _, h1, _⟩ := exists_grothendieckMatNorm_corners X
  exact h1 ▸ Finset.le_sup' (fun v : κ → Bool ↦ l1VecNorm (X *ᵥ pmOneVec v)) (Finset.mem_univ v₀)

/-- Eq (17), third equality: `‖X‖_{∞→1} = ⨆ u ≠ 0, ‖Xᵀ u‖_1 / ‖u‖_∞`. -/
theorem grothendieckMatNorm_eq_iSup_left [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    (X : Matrix ι κ ℝ) :
    grothendieckMatNorm X = ⨆ (u : ι → ℝ) (_ : u ≠ 0), l1VecNorm (Xᵀ *ᵥ u) / linftyVecNorm u := by
  rw [← grothendieckMatNorm_transpose X]; exact grothendieckMatNorm_eq_iSup_right Xᵀ

/-- Eq (17), fourth equality: `‖X‖_{∞→1} = max_{u ∈ {-1, 1}^ι} ‖Xᵀ u‖_1`. -/
theorem grothendieckMatNorm_eq_max_left [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    grothendieckMatNorm X = Finset.sup' (Finset.univ : Finset (ι → Bool)) Finset.univ_nonempty
      fun u ↦ l1VecNorm (Xᵀ *ᵥ pmOneVec u) := by
  rw [← grothendieckMatNorm_transpose X]; exact grothendieckMatNorm_eq_max_right Xᵀ

/-- Eq (17), fifth equality: `‖X‖_{∞→1} = sup { u ⬝ᵥ (X *ᵥ v) | ‖u‖_∞ = 1 ∧ ‖v‖_∞ = 1 }`. -/
theorem grothendieckMatNorm_eq_sSup_bilinear [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] (X : Matrix ι κ ℝ) :
    grothendieckMatNorm X = sSup { r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      linftyVecNorm u = 1 ∧ linftyVecNorm v = 1 ∧ r = u ⬝ᵥ (X *ᵥ v) } := by
  obtain ⟨u₀, v₀, hdot, _, _⟩ := exists_grothendieckMatNorm_corners X
  have hmem : grothendieckMatNorm X ∈ { r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      linftyVecNorm u = 1 ∧ linftyVecNorm v = 1 ∧ r = u ⬝ᵥ (X *ᵥ v) } :=
    ⟨pmOneVec u₀, pmOneVec v₀, linftyVecNorm_pmOneVec u₀, linftyVecNorm_pmOneVec v₀, hdot.symm⟩
  have hbd : ∀ r ∈ { r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      linftyVecNorm u = 1 ∧ linftyVecNorm v = 1 ∧ r = u ⬝ᵥ (X *ᵥ v) }, r ≤ grothendieckMatNorm X :=
    fun _ ⟨_, _, hu, hv, h⟩ ↦ h ▸ dotProduct_mulVec_le_grothendieckMatNorm X hu.le hv.le
  exact le_antisymm (le_csSup ⟨grothendieckMatNorm X, hbd⟩ hmem) (csSup_le ⟨_, hmem⟩ hbd)

/-- Existence of a TSVD step pair `(a, b)` satisfying `‖a‖_1 = ‖b‖_1 = ‖X‖_{∞→1}` and the
exact transition formulas Eq (18) with `l1Dual`. -/
theorem exists_tsvd_step_transition [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    ∃ (a : ι → ℝ) (b : κ → ℝ),
      l1VecNorm a = grothendieckMatNorm X ∧ l1VecNorm b = grothendieckMatNorm X ∧
      a = X *ᵥ l1Dual b ∧ b = Xᵀ *ᵥ l1Dual a ∧
      l1Dual a ⬝ᵥ (X *ᵥ l1Dual b) = grothendieckMatNorm X := by
  by_cases hX : X = 0
  · refine ⟨0, 0, ?_, ?_, by simp [hX], by simp [hX], ?_⟩
    · simp [hX, grothendieckMatNorm, dotProduct]
    · simp [hX, grothendieckMatNorm, dotProduct]
    · simp [hX, grothendieckMatNorm, dotProduct]
  · obtain ⟨_, v₀, _, hnorm_a₀, _⟩ := exists_grothendieckMatNorm_corners X
    let δ := grothendieckMatNorm X
    let a₀ : ι → ℝ := X *ᵥ pmOneVec v₀
    let u₁ : ι → ℝ := l1Dual a₀
    let b : κ → ℝ := Xᵀ *ᵥ u₁
    have hu₁_linfty : linftyVecNorm u₁ ≤ 1 := by
      by_cases h : Nonempty ι
      · rw [linftyVecNorm_eq_sup']; exact Finset.sup'_le _ _ fun i _ ↦ abs_real_sign_le_one (a₀ i)
      · have : IsEmpty ι := not_nonempty_iff.mp h
        rw [show u₁ = 0 from Subsingleton.elim _ _, (linftyVecNorm_eq_zero_iff 0).mpr rfl]; norm_num
    have hv₀_linfty := linftyVecNorm_pmOneVec_le v₀
    have hb_dot : b ⬝ᵥ pmOneVec v₀ = δ := by
      rw [dotProduct_transpose_mulVec, l1Dual_dotProduct_self, hnorm_a₀]
    have hb_norm : l1VecNorm b = δ := le_antisymm
      ((l1VecNorm_mulVec_le_grothendieckMatNorm Xᵀ hu₁_linfty).trans_eq
        (grothendieckMatNorm_transpose X)) <| by
        rw [← hb_dot]
        exact (le_abs_self _).trans <| by
          rw [dotProduct_comm]
          exact (abs_dotProduct_le_linfty_mul_l1 _ _).trans
            ((mul_le_mul_of_nonneg_right hv₀_linfty (l1VecNorm_nonneg _)).trans (by rw [one_mul]))
    have hvb_eq : ∀ j : κ, pmOneVec v₀ j * b j = |b j| := fun j ↦
      coord_eq_abs_of_dotProduct_eq (fun k ↦ by rw [abs_pmOneVec])
        (by rw [dotProduct_comm, hb_dot, hb_norm]) j
    let v_alt : κ → ℝ := fun j ↦ if b j = 0 then -(pmOneVec v₀ j) else pmOneVec v₀ j
    have hv_alt_linfty : linftyVecNorm v_alt ≤ 1 := by
      by_cases h : Nonempty κ
      · rw [linftyVecNorm_eq_sup']
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        dsimp [v_alt]; split_ifs <;> simp [abs_pmOneVec]
      · have : IsEmpty κ := not_nonempty_iff.mp h
        rw [show v_alt = 0 from Subsingleton.elim _ _, (linftyVecNorm_eq_zero_iff 0).mpr rfl]
        norm_num
    have hv_avg : ((1 / 2 : ℝ) • (pmOneVec v₀ + v_alt)) = l1Dual b := by
      ext j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, l1Dual_apply, v_alt]
      split_ifs with hbj
      · simp [hbj]
      · have hmul := hvb_eq j
        obtain hn | hp := lt_or_gt_of_ne hbj
        · rw [abs_of_neg hn] at hmul
          rw [show pmOneVec v₀ j = -1 by nlinarith, Real.sign_of_neg hn]; ring
        · rw [abs_of_pos hp] at hmul
          rw [show pmOneVec v₀ j = 1 by nlinarith, Real.sign_of_pos hp]; ring
    let a_alt : ι → ℝ := X *ᵥ v_alt
    have ha_alt_dot : u₁ ⬝ᵥ a_alt = δ := by
      rw [show u₁ ⬝ᵥ a_alt = b ⬝ᵥ v_alt from (dotProduct_transpose_mulVec X u₁ v_alt).symm,
        ← hb_dot, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [v_alt]; split_ifs with hbj <;> simp [hbj]
    have ha_alt_norm : l1VecNorm a_alt = δ := le_antisymm
      (l1VecNorm_mulVec_le_grothendieckMatNorm X hv_alt_linfty) <| by
        rw [← ha_alt_dot]
        exact (le_abs_self _).trans <| (abs_dotProduct_le_linfty_mul_l1 _ _).trans
          ((mul_le_mul_of_nonneg_right hu₁_linfty (l1VecNorm_nonneg _)).trans (by rw [one_mul]))
    have hu_alt_eq := coord_eq_abs_of_dotProduct_eq (fun i ↦ abs_real_sign_le_one _)
      (ha_alt_dot.trans ha_alt_norm.symm)
    let a : ι → ℝ := X *ᵥ l1Dual b
    have ha_avg : a = (1 / 2 : ℝ) • (a₀ + a_alt) := by
      dsimp [a, a₀, a_alt]; rw [← hv_avg, Matrix.mulVec_smul, Matrix.mulVec_add]
    have hsign_eq : l1Dual a = u₁ := by
      ext i
      have hai : a i = (a₀ i + a_alt i) / 2 := by
        have := congrFun ha_avg i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this
        linarith
      by_cases ha₀i : a₀ i = 0
      · have hu10 : u₁ i = 0 := by simp [u₁, l1Dual_apply, ha₀i]
        have hal : u₁ i * a_alt i = |a_alt i| := hu_alt_eq i
        rw [hu10, zero_mul] at hal
        rw [l1Dual_apply, hai, ha₀i, abs_eq_zero.mp hal.symm]; simp [hu10]
      · have h1 : 0 < u₁ i * a₀ i := by
          simpa [u₁, l1Dual_apply, real_sign_mul_self] using abs_pos.mpr ha₀i
        have h2 : 0 ≤ u₁ i * a_alt i := by
          dsimp [u₁]; rw [hu_alt_eq i]; exact abs_nonneg _
        have hpos_prod : 0 < u₁ i * a i := by rw [hai]; nlinarith
        obtain hn | hp := lt_or_gt_of_ne ha₀i
        · have hu_eq : u₁ i = -1 := by simp [u₁, l1Dual_apply, Real.sign_of_neg hn]
          rw [l1Dual_apply, Real.sign_of_neg (by nlinarith), hu_eq]
        · have hu_eq : u₁ i = 1 := by simp [u₁, l1Dual_apply, Real.sign_of_pos hp]
          rw [l1Dual_apply, Real.sign_of_pos (by nlinarith), hu_eq]
    have ha_norm : l1VecNorm a = δ := by
      have hdot_a : u₁ ⬝ᵥ a = δ := by
        rw [ha_avg, dotProduct_smul, dotProduct_add, smul_eq_mul,
          show u₁ ⬝ᵥ a₀ = δ from (l1Dual_dotProduct_self a₀).trans hnorm_a₀, ha_alt_dot]; ring
      rw [← hdot_a, ← hsign_eq, l1Dual_dotProduct_self]
    refine ⟨a, b, ha_norm, hb_norm, rfl, ?_, ?_⟩
    · rw [hsign_eq]
    · rw [hsign_eq, show X *ᵥ l1Dual b = a from rfl, ← hsign_eq, l1Dual_dotProduct_self, ha_norm]

end GrothendieckAndTSVD

end

end Papers.arxiv_2410_15231
