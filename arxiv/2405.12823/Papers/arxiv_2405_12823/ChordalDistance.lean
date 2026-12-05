module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Esposito, Andersen Ang, "Chordal-NMF
   with Riemannian Multiplicative Update", arXiv:2405.12823, https://arxiv.org/abs/2405.12823.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Chordal Distance and Chordal Nonnegative Matrix Factorization

This module formalizes the chordal distance on the unit sphere, the ray-to-ray cosine
dissimilarity, column-wise $\ell_2$-normalization of nonnegative data matrices, the Chordal-NMF
objective function, and its equivalence to half the squared Frobenius norm on column-normalized
factors, building on `Matrix.IsEntrywiseNonneg` (`PaperLib.LinearAlgebra.Matrix.Metzler`) and
`Matrix.unitColNormSet` (`PaperLib.Analysis.Matrix.MetricProjection`).

## Main declarations

* `Papers.«arxiv-2405.12823».EntrywisePos`: entrywise strict positivity predicate on matrices.
* `Papers.«arxiv-2405.12823».HasNonzeroCols`: column nonvanishing predicate on matrices.
* `Papers.«arxiv-2405.12823».normalizeCols`: column-wise $\ell_2$-normalization of a matrix.
* `Papers.«arxiv-2405.12823».sqChordalDist`: squared chordal distance
  $f_{\mathrm{sq-chord}}(\mathbf{u}, \mathbf{v}) = 2 - 2\langle \mathbf{u}, \mathbf{v} \rangle$
  on the unit sphere (`def:chord_dist`).
* `Papers.«arxiv-2405.12823».chordalDistBar`: unsquared ray-to-ray chordal distance on nonzero
  vectors.
* `Papers.«arxiv-2405.12823».chordalNMFObjective`,
  `Papers.«arxiv-2405.12823».chordalNMFObjectiveNormalized`: the Chordal-NMF objective function
  (`def:chordal_NMF`).
* `Papers.«arxiv-2405.12823».half_frobenius_norm_sq_eq_sum_one_sub_inner`: identity relating
  $\frac{1}{2}\|\mathbf{M} - \mathbf{W}\mathbf{H}\|_{\mathrm{F}}^2$ to the chordal objective
  for column-normalized factors (`eqn:NMF_Fnorm_expand_unit`).

## Source correspondence

* Equation `(def:chordal_NMF)` (`main_final.tex`, lines 73–96)
* Equation `(eqn:NMF_Fnorm_expand_unit)` (`main_final.tex`,
  lines 250–265)
* Unsquared chordal distance $\bar{f}_{\mathrm{chord}}$
  (`main_final.tex`, lines 292–314)
* Definition 1 (`def:chord_dist`, `main_final.tex`, lines 328–336)
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_12823

section ColumnPredicates

variable {m n : Type*}

/-- Entrywise strict positivity $\mathbf{A} > \mathbf{0}$ for a real matrix. -/
def EntrywisePos (A : Matrix m n ℝ) : Prop :=
  ∀ i j, 0 < A i j

theorem EntrywisePos.isEntrywiseNonneg {A : Matrix m n ℝ} (hA : EntrywisePos A) :
    A.IsEntrywiseNonneg :=
  fun i j ↦ le_of_lt (hA i j)

variable [Fintype m]

/-- Every column of $\mathbf{M} \in \mathbb{R}^{m \times n}$ is nonzero. -/
def HasNonzeroCols (M : Matrix m n ℝ) : Prop :=
  ∀ j : n, WithLp.toLp 2 (M.col j) ≠ 0

theorem hasNonzeroCols_of_mem_unitColNormSet {M : Matrix m n ℝ}
    (hM : M ∈ Matrix.unitColNormSet m n) :
    HasNonzeroCols M := by
  intro j hzero
  have h1 := (Matrix.mem_unitColNormSet_iff_norm_col.mp hM) j
  rw [hzero, norm_zero] at h1
  exact zero_ne_one h1

/-- Column-wise $\ell_2$-normalization of a matrix $\mathbf{M} \in \mathbb{R}^{m \times n}$,
scaling each column $\mathbf{m}_{:j}$ by $\|\mathbf{m}_{:j}\|_2^{-1}$. -/
def normalizeCols (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ M i j / ‖WithLp.toLp 2 (M.col j)‖

@[simp]
theorem normalizeCols_apply (M : Matrix m n ℝ) (i : m) (j : n) :
    normalizeCols M i j = M i j / ‖WithLp.toLp 2 (M.col j)‖ :=
  rfl

theorem normalizeCols_col (M : Matrix m n ℝ) (j : n) :
    WithLp.toLp 2 ((normalizeCols M).col j) =
      (‖WithLp.toLp 2 (M.col j)‖⁻¹) • WithLp.toLp 2 (M.col j) := by
  ext i
  simp [normalizeCols, div_eq_inv_mul]

theorem normalizeCols_mem_unitColNormSet {M : Matrix m n ℝ} (hM : HasNonzeroCols M) :
    normalizeCols M ∈ Matrix.unitColNormSet m n := by
  rw [Matrix.mem_unitColNormSet_iff_norm_col]
  intro j
  rw [normalizeCols_col, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hM j))

theorem normalizeCols_isEntrywiseNonneg {M : Matrix m n ℝ} (hM : M.IsEntrywiseNonneg) :
    (normalizeCols M).IsEntrywiseNonneg := by
  intro i j
  exact div_nonneg (hM i j) (norm_nonneg _)

end ColumnPredicates

section SphereChordalDistance

variable {ι : Type*} [Fintype ι]

/-- Squared chordal distance on the unit sphere $\mathbb{S}^{m-1}$, defined by
$f_{\mathrm{sq-chord}}(\mathbf{u}, \mathbf{v}) = 2 - 2\langle \mathbf{u}, \mathbf{v} \rangle$
(`def:chord_dist`). -/
def sqChordalDist (u v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) : ℝ :=
  2 - 2 * ⟪(u : EuclideanSpace ℝ ι), (v : EuclideanSpace ℝ ι)⟫

theorem sqChordalDist_def (u v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    sqChordalDist u v = 2 - 2 * ⟪(u : EuclideanSpace ℝ ι), (v : EuclideanSpace ℝ ι)⟫ :=
  rfl

/-- On the unit sphere, the squared chordal distance equals the squared Euclidean distance
$\|\mathbf{u} - \mathbf{v}\|_2^2$. -/
theorem sqChordalDist_eq_norm_sub_sq (u v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    sqChordalDist u v = ‖(u : EuclideanSpace ℝ ι) - (v : EuclideanSpace ℝ ι)‖ ^ 2 := by
  have hu : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
  have hv : ‖(v : EuclideanSpace ℝ ι)‖ = 1 := by simp
  rw [sqChordalDist_def, norm_sub_sq_real, hu, hv]
  ring

theorem sqChordalDist_nonneg (u v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    0 ≤ sqChordalDist u v := by
  rw [sqChordalDist_eq_norm_sub_sq]
  exact sq_nonneg _

theorem sqChordalDist_le_four (u v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    sqChordalDist u v ≤ 4 := by
  have hu : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
  have hv : ‖(v : EuclideanSpace ℝ ι)‖ = 1 := by simp
  have hcs : -1 ≤ ⟪(u : EuclideanSpace ℝ ι), (v : EuclideanSpace ℝ ι)⟫ := by
    have habs := abs_real_inner_le_norm (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι)
    rw [hu, hv, mul_one] at habs
    linarith [neg_abs_le ⟪(u : EuclideanSpace ℝ ι), (v : EuclideanSpace ℝ ι)⟫]
  rw [sqChordalDist_def]
  linarith

theorem sqChordalDist_symm (u v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    sqChordalDist u v = sqChordalDist v u := by
  simp only [sqChordalDist_def, real_inner_comm]

@[simp]
theorem sqChordalDist_self (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    sqChordalDist u u = 0 := by
  rw [sqChordalDist_eq_norm_sub_sq, sub_self, norm_zero, sq, mul_zero]

theorem sqChordalDist_eq_zero_iff (u v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    sqChordalDist u v = 0 ↔ u = v := by
  rw [sqChordalDist_eq_norm_sub_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, Subtype.ext_iff]

/-- Unsquared chordal distance $\bar{f}_{\mathrm{chord}}(\mathbf{u}, \mathbf{v}) =
\sqrt{2 - 2 \frac{\langle \mathbf{u}, \mathbf{v}\rangle}{\|\mathbf{u}\|_2\|\mathbf{v}\|_2}}$
between nonzero vectors $\mathbf{u}, \mathbf{v} \in \mathbb{R}^m$. -/
def chordalDistBar (u v : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (2 - 2 * (⟪u, v⟫ / (‖u‖ * ‖v‖)))

theorem chordalDistBar_def (u v : EuclideanSpace ℝ ι) :
    chordalDistBar u v = Real.sqrt (2 - 2 * (⟪u, v⟫ / (‖u‖ * ‖v‖))) :=
  rfl

/-- For nonzero vectors $\mathbf{u}, \mathbf{v}$,
$\bar{f}_{\mathrm{chord}}(\mathbf{u}, \mathbf{v}) = \|\hat{\mathbf{u}} - \hat{\mathbf{v}}\|_2$. -/
theorem chordalDistBar_eq_norm_sub_unit {u v : EuclideanSpace ℝ ι} (hu : u ≠ 0) (hv : v ≠ 0) :
    chordalDistBar u v = ‖(‖u‖⁻¹) • u - (‖v‖⁻¹) • v‖ := by
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu1 : ‖(‖u‖⁻¹) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hun]
  have hv1 : ‖(‖v‖⁻¹) • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hvn]
  have hinner : ⟪(‖u‖⁻¹) • u, (‖v‖⁻¹) • v⟫ = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hun, hvn]
  have hsq : ‖(‖u‖⁻¹) • u - (‖v‖⁻¹) • v‖ ^ 2 =
      2 - 2 * (⟪u, v⟫ / (‖u‖ * ‖v‖)) := by
    rw [norm_sub_sq_real, hu1, hv1, hinner]
    ring
  rw [chordalDistBar_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Ray-to-ray cosine similarity $\frac{\langle \mathbf{u}, \mathbf{v} \rangle}
{\|\mathbf{u}\|_2 \|\mathbf{v}\|_2}$ is invariant under positive scaling of the second argument. -/
theorem rayCosine_smul_right (u v : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 < c) :
    ⟪u, c • v⟫ / (‖u‖ * ‖c • v‖) = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt hc)]
  have hc0 : c ≠ 0 := ne_of_gt hc
  calc
    c * ⟪u, v⟫ / (‖u‖ * (c * ‖v‖))
        = (c * ⟪u, v⟫) / (c * (‖u‖ * ‖v‖)) := by ring
    _ = ⟪u, v⟫ / (‖u‖ * ‖v‖) := mul_div_mul_left _ _ hc0

end SphereChordalDistance

section ChordalNMFObjective

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- The Chordal-NMF objective function (`def:chordal_NMF`):
$$F(\mathbf{W}, \mathbf{H}) = \frac{1}{n} \sum_{j=1}^n \left(1 -
\frac{\langle \mathbf{m}_{:j}, (\mathbf{W}\mathbf{H})_{:j} \rangle}
{\|\mathbf{m}_{:j}\|_2 \|(\mathbf{W}\mathbf{H})_{:j}\|_2}\right).$$ -/
def chordalNMFObjective (M : Matrix m n ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) : ℝ :=
  (1 / (Fintype.card n : ℝ)) *
    ∑ j : n, (1 - ⟪WithLp.toLp 2 (M.col j), WithLp.toLp 2 ((W * H).col j)⟫ /
      (‖WithLp.toLp 2 (M.col j)‖ * ‖WithLp.toLp 2 ((W * H).col j)‖))

theorem chordalNMFObjective_def (M : Matrix m n ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) :
    chordalNMFObjective M W H =
      (1 / (Fintype.card n : ℝ)) *
        ∑ j : n, (1 - ⟪WithLp.toLp 2 (M.col j), WithLp.toLp 2 ((W * H).col j)⟫ /
          (‖WithLp.toLp 2 (M.col j)‖ * ‖WithLp.toLp 2 ((W * H).col j)‖)) :=
  rfl

/-- Simplified Chordal-NMF objective when the data matrix $\mathbf{M}$ has unit-norm columns. -/
def chordalNMFObjectiveNormalized (M : Matrix m n ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) : ℝ :=
  (1 / (Fintype.card n : ℝ)) *
    ∑ j : n, (1 - ⟪WithLp.toLp 2 (M.col j), WithLp.toLp 2 ((W * H).col j)⟫ /
      ‖WithLp.toLp 2 ((W * H).col j)‖)

theorem chordalNMFObjective_eq_normalized {M : Matrix m n ℝ}
    (hM : M ∈ Matrix.unitColNormSet m n) (W : Matrix m r ℝ) (H : Matrix r n ℝ) :
    chordalNMFObjective M W H = chordalNMFObjectiveNormalized M W H := by
  have hM' := Matrix.mem_unitColNormSet_iff_norm_col.mp hM
  simp only [chordalNMFObjective, chordalNMFObjectiveNormalized]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM' j, one_mul]

/-- The Chordal-NMF objective is invariant under positive column-wise rescaling of $\mathbf{H}$. -/
theorem chordalNMFObjective_smul_cols (M : Matrix m n ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ)
    (d : n → ℝ) (hd : ∀ j, 0 < d j) :
    chordalNMFObjective M W (Matrix.of fun k j ↦ d j * H k j) = chordalNMFObjective M W H := by
  simp only [chordalNMFObjective]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : WithLp.toLp 2 ((W * Matrix.of fun k j' ↦ d j' * H k j').col j) =
      d j • WithLp.toLp 2 ((W * H).col j) := by
    ext i
    simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.of_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcol, rayCosine_smul_right _ _ (hd j)]

/-- Equation `(eqn:NMF_Fnorm_expand_unit)`: when every column of $\mathbf{M}$ and of
$\mathbf{W}\mathbf{H}$ has unit $\ell_2$-norm,
$$\frac{1}{2} \|\mathbf{M} - \mathbf{W}\mathbf{H}\|_{\mathrm{F}}^2 =
\sum_{j=1}^n \left(1 - \langle \mathbf{m}_{:j}, (\mathbf{W}\mathbf{H})_{:j} \rangle\right).$$ -/
theorem half_frobenius_norm_sq_eq_sum_one_sub_inner {M : Matrix m n ℝ} {W : Matrix m r ℝ}
    {H : Matrix r n ℝ} (hM : M ∈ Matrix.unitColNormSet m n)
    (hWH : (W * H) ∈ Matrix.unitColNormSet m n) :
    (1 / 2 : ℝ) * ‖M - W * H‖ ^ 2 =
      ∑ j : n, (1 - ⟪WithLp.toLp 2 (M.col j), WithLp.toLp 2 ((W * H).col j)⟫) := by
  have hM' := Matrix.mem_unitColNormSet_iff_norm_col.mp hM
  have hWH' := Matrix.mem_unitColNormSet_iff_norm_col.mp hWH
  have hfrob : ‖M - W * H‖ ^ 2 =
      ∑ j : n, ‖WithLp.toLp 2 (M.col j) - WithLp.toLp 2 ((W * H).col j)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Matrix.col_apply, Matrix.sub_apply, RCLike.inner_apply,
      conj_trivial]
  rw [hfrob, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sub_sq_real, hM' j, hWH' j]
  ring

/-- For unit-column $\mathbf{M}$ and $\mathbf{W}\mathbf{H}$, the Chordal-NMF objective equals
$\frac{1}{2n}\|\mathbf{M} - \mathbf{W}\mathbf{H}\|_{\mathrm{F}}^2$. -/
theorem chordalNMFObjective_eq_half_frobenius_norm_sq {M : Matrix m n ℝ} {W : Matrix m r ℝ}
    {H : Matrix r n ℝ} (hM : M ∈ Matrix.unitColNormSet m n)
    (hWH : (W * H) ∈ Matrix.unitColNormSet m n) :
    chordalNMFObjective M W H = (1 / (2 * (Fintype.card n : ℝ))) * ‖M - W * H‖ ^ 2 := by
  have hM' := Matrix.mem_unitColNormSet_iff_norm_col.mp hM
  have hWH' := Matrix.mem_unitColNormSet_iff_norm_col.mp hWH
  have h1 : chordalNMFObjective M W H =
      (1 / (Fintype.card n : ℝ)) *
        ∑ j : n, (1 - ⟪WithLp.toLp 2 (M.col j), WithLp.toLp 2 ((W * H).col j)⟫) := by
    simp only [chordalNMFObjective]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM' j, hWH' j, mul_one, div_one]
  rw [h1, ← half_frobenius_norm_sq_eq_sum_one_sub_inner hM hWH]
  ring

end ChordalNMFObjective

end Papers.arxiv_2405_12823
