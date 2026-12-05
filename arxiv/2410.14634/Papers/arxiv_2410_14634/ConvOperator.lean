module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Nagar, Girish Varma, "Parallel
   Backpropagation for Inverse of a Convolution with Application to Normalizing Flows",
   arXiv:2410.14634 (v1), https://arxiv.org/abs/2410.14634. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Top-Left Zero-Padded 2D Convolution and Its Unit Lower-Triangular Inverse

Formalizes the causal 2D convolution operator, its row-major matrix representation, unit
lower-triangularity, unit determinant, and recursive inverse from Section 3 and Supplementary
Section 1 of Nagar and Varma (`arXiv:2410.14634v1`).

## Main declarations

* `Papers.arxiv_2410_14634.pixelLE`, `Papers.arxiv_2410_14634.pixelLt`: componentwise partial
  order and strict order on `Fin m × Fin m`.
* `Papers.arxiv_2410_14634.causalWindow`: causal receptive neighborhood $\Delta(p)$ of pixels
  preceding `p` within a $k \times k$ top-left padded window.
* `Papers.arxiv_2410_14634.kernelCoord`, `Papers.arxiv_2410_14634.offsetCoord`: correspondence
  between pixel pairs `(p, q)` with `q ∈ causalWindow m k p` and kernel indices in `Fin k × Fin k`.
* `Papers.arxiv_2410_14634.rawConv2D`, `Papers.arxiv_2410_14634.conv2D`: top-left zero-padded
  2D convolution operators with general or unit bottom-right kernel entry.
* `Papers.arxiv_2410_14634.convMatrix`: row-major $m^2 \times m^2$ matrix of `conv2D`, proven
  unit lower triangular (`convMatrix_isUnitLowerTriangular`) with determinant `1`.
* `Papers.arxiv_2410_14634.invConv2D`, `Papers.arxiv_2410_14634.convCLE`,
  `Papers.arxiv_2410_14634.convFlatCLE`: explicit anti-diagonal forward-substitution inverse
  and continuous linear equivalences on `(Fin m × Fin m) → ℝ` and `Fin (m * m) → ℝ`.

## Source correspondence

* `sections/3_inv_bpp.tex` (Section 3, Eq. (1), Fig. 1) and `supplement.tex`
  (Supplementary Section 1), in `arXiv:2410.14634v1`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_14634

/-! ### 1. Pixel Partial Order, Causal Neighborhood, and Kernel Indexing -/

/-- Componentwise partial order on 2D image coordinates `Fin m × Fin m`:
`p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2`. -/
def pixelLE {m : ℕ} (p q : Fin m × Fin m) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2

/-- Strict componentwise order on `Fin m × Fin m`: `pixelLE p q ∧ p ≠ q`. -/
def pixelLt {m : ℕ} (p q : Fin m × Fin m) : Prop :=
  pixelLE p q ∧ p ≠ q

@[simp]
theorem pixelLE_iff {m : ℕ} (p q : Fin m × Fin m) :
    pixelLE p q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  unfold pixelLE; rfl

@[simp]
theorem pixelLt_iff {m : ℕ} (p q : Fin m × Fin m) :
    pixelLt p q ↔ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∧ p ≠ q := by
  unfold pixelLt pixelLE; rfl

/-- Decidability of `pixelLE` on `Fin m × Fin m`. -/
instance instDecidableRelPixelLE (m : ℕ) :
    DecidableRel (pixelLE (m := m)) := fun p q ↦
  inferInstanceAs (Decidable (p.1 ≤ q.1 ∧ p.2 ≤ q.2))

/-- Decidability of `pixelLt` on `Fin m × Fin m`. -/
instance instDecidableRelPixelLt (m : ℕ) :
    DecidableRel (pixelLt (m := m)) := fun p q ↦
  inferInstanceAs (Decidable (pixelLE p q ∧ p ≠ q))

/-- Reflexivity of `pixelLE`. -/
theorem pixelLE_refl {m : ℕ} (p : Fin m × Fin m) : pixelLE p p :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of `pixelLE`. -/
theorem pixelLE_trans {m : ℕ} {p q r : Fin m × Fin m}
    (hpq : pixelLE p q) (hqr : pixelLE q r) : pixelLE p r :=
  ⟨le_trans hpq.1 hqr.1, le_trans hpq.2 hqr.2⟩

/-- Antisymmetry of `pixelLE`. -/
theorem pixelLE_antisymm {m : ℕ} {p q : Fin m × Fin m}
    (hpq : pixelLE p q) (hqp : pixelLE q p) : p = q :=
  Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hpq.2 hqp.2)

/-- Strict pixel inequality implies strict inequality of anti-diagonal index `p.1.val + p.2.val`. -/
theorem antiDiag_lt_of_pixelLt {m : ℕ} {p q : Fin m × Fin m} (hpq : pixelLt p q) :
    p.1.val + p.2.val < q.1.val + q.2.val := by
  rcases hpq with ⟨⟨h1, h2⟩, hne⟩
  have h1' : p.1.val ≤ q.1.val := h1
  have h2' : p.2.val ≤ q.2.val := h2
  by_cases heq1 : p.1 = q.1
  · have hlt2 : p.2.val < q.2.val :=
      lt_of_le_of_ne h2' (Fin.val_ne_of_ne fun h ↦ hne (Prod.ext heq1 h))
    rw [heq1]
    exact Nat.add_lt_add_left hlt2 _
  · have hlt1 : p.1.val < q.1.val := lt_of_le_of_ne h1' (Fin.val_ne_of_ne heq1)
    exact Nat.add_lt_add_of_lt_of_le hlt1 h2'

/-- Strict pixel inequality implies strict inequality under row-major flattening
`finProdFinEquiv`. -/
theorem finProdFinEquiv_lt_of_pixelLt {m : ℕ} {p q : Fin m × Fin m} (hpq : pixelLt p q) :
    finProdFinEquiv p < finProdFinEquiv q := by
  rcases hpq with ⟨⟨h1, h2⟩, hne⟩
  rw [Fin.lt_def]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  by_cases heq1 : p.1 = q.1
  · have hlt2 : p.2.val < q.2.val :=
      lt_of_le_of_ne h2 (Fin.val_ne_of_ne fun h ↦ hne (Prod.ext heq1 h))
    rw [heq1]
    exact Nat.add_lt_add_right hlt2 _
  · have hlt1 : p.1.val + 1 ≤ q.1.val := Nat.lt_of_le_of_ne h1 (Fin.val_ne_of_ne heq1)
    calc
      p.2.val + m * p.1.val < m + m * p.1.val := Nat.add_lt_add_right p.2.isLt _
      _ = m * (p.1.val + 1) := by ring
      _ ≤ m * q.1.val := Nat.mul_le_mul_left m hlt1
      _ ≤ q.2.val + m * q.1.val := Nat.le_add_left _ _

/-- Bottom-right coordinate `k - 1` of a `k × k` kernel (`[NeZero k]`). -/
def lastFin (k : ℕ) [NeZero k] : Fin k :=
  ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩

@[simp]
theorem lastFin_val (k : ℕ) [NeZero k] : (lastFin k).val = k - 1 := by
  unfold lastFin; rfl

/-- Causal receptive neighborhood $\Delta(p)$ of pixels `q ≠ p` in `Fin m × Fin m` satisfying
`0 ≤ p.1 - q.1 < k` and `0 ≤ p.2 - q.2 < k`. -/
def causalWindow (m k : ℕ) (p : Fin m × Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun q ↦
    q.1 ≤ p.1 ∧ p.1.val - q.1.val < k ∧ q.2 ≤ p.2 ∧ p.2.val - q.2.val < k ∧ q ≠ p

@[simp]
theorem mem_causalWindow_iff {m k : ℕ} {p q : Fin m × Fin m} :
    q ∈ causalWindow m k p ↔
      q.1 ≤ p.1 ∧ p.1.val - q.1.val < k ∧ q.2 ≤ p.2 ∧ p.2.val - q.2.val < k ∧ q ≠ p := by
  unfold causalWindow
  simp

/-- No pixel belongs to its own causal window `causalWindow m k p`. -/
theorem causalWindow_self_notMem (m k : ℕ) (p : Fin m × Fin m) :
    p ∉ causalWindow m k p := by
  simp

/-- At the top-left corner `(0, 0)` (when `0 < m`), the causal neighborhood $\Delta(0,0)$ is
empty. -/
@[simp]
theorem causalWindow_origin (m k : ℕ) [NeZero m] :
    causalWindow m k (0, 0) = ∅ := by
  ext q
  simp only [mem_causalWindow_iff, Finset.notMem_empty, iff_false, not_and]
  intro h1 _ h2 _ hne
  apply hne
  ext
  · exact Nat.le_zero.mp h1
  · exact Nat.le_zero.mp h2

/-- Every pixel in `causalWindow m k p` strictly precedes `p` in `pixelLt`. -/
theorem pixelLt_of_mem_causalWindow {m k : ℕ} {p q : Fin m × Fin m}
    (hq : q ∈ causalWindow m k p) : pixelLt q p := by
  rw [mem_causalWindow_iff] at hq
  exact ⟨⟨hq.1, hq.2.2.1⟩, hq.2.2.2.2⟩

/-- Every pixel in `causalWindow m k p` has strictly smaller anti-diagonal sum than `p`. -/
theorem antiDiag_lt_of_mem_causalWindow {m k : ℕ} {p q : Fin m × Fin m}
    (hq : q ∈ causalWindow m k p) : q.1.val + q.2.val < p.1.val + p.2.val :=
  antiDiag_lt_of_pixelLt (pixelLt_of_mem_causalWindow hq)

/-- Every pixel in `causalWindow m k p` has strictly smaller row-major index than `p`. -/
theorem finProdFinEquiv_lt_of_mem_causalWindow {m k : ℕ} {p q : Fin m × Fin m}
    (hq : q ∈ causalWindow m k p) : finProdFinEquiv q < finProdFinEquiv p :=
  finProdFinEquiv_lt_of_pixelLt (pixelLt_of_mem_causalWindow hq)

/-- Kernel coordinate `(k - 1 - (p.1 - q.1), k - 1 - (p.2 - q.2))` in `Fin k × Fin k`
corresponding to `(k, k) - p + q` in 1-based notation. -/
def kernelCoord {m : ℕ} (k : ℕ) [NeZero k] (p q : Fin m × Fin m) : Fin k × Fin k :=
  (⟨k - 1 - (p.1.val - q.1.val),
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos k) one_pos)⟩,
   ⟨k - 1 - (p.2.val - q.2.val),
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos k) one_pos)⟩)

@[simp]
theorem kernelCoord_fst {m : ℕ} (k : ℕ) [NeZero k] (p q : Fin m × Fin m) :
    (kernelCoord k p q).1.val = k - 1 - (p.1.val - q.1.val) := by
  unfold kernelCoord; rfl

@[simp]
theorem kernelCoord_snd {m : ℕ} (k : ℕ) [NeZero k] (p q : Fin m × Fin m) :
    (kernelCoord k p q).2.val = k - 1 - (p.2.val - q.2.val) := by
  unfold kernelCoord; rfl

@[simp]
theorem kernelCoord_self {m : ℕ} (k : ℕ) [NeZero k] (p : Fin m × Fin m) :
    kernelCoord k p p = (lastFin k, lastFin k) := by
  ext <;> simp

/-- For any `q ∈ causalWindow m k p`, `kernelCoord k p q` is distinct from the bottom-right
kernel coordinate `(lastFin k, lastFin k)`. -/
theorem kernelCoord_ne_last_of_mem_causalWindow {m : ℕ} (k : ℕ) [NeZero k]
    {p q : Fin m × Fin m} (hq : q ∈ causalWindow m k p) :
    kernelCoord k p q ≠ (lastFin k, lastFin k) := by
  rw [mem_causalWindow_iff] at hq
  rcases hq with ⟨h1, hk1, h2, hk2, hne⟩
  have hp1 : q.1.val ≤ p.1.val := h1
  have hp2 : q.2.val ≤ p.2.val := h2
  intro heq
  apply hne
  have hv1 : k - 1 - (p.1.val - q.1.val) = k - 1 :=
    congrArg (fun x : Fin k × Fin k ↦ x.1.val) heq
  have hv2 : k - 1 - (p.2.val - q.2.val) = k - 1 :=
    congrArg (fun x : Fin k × Fin k ↦ x.2.val) heq
  ext <;> omega

/-- Inverse offset `(k - 1 - a.1, k - 1 - a.2)` associated with a kernel coordinate `a`. -/
def offsetCoord (k : ℕ) (a : Fin k × Fin k) : ℕ × ℕ :=
  (k - 1 - a.1.val, k - 1 - a.2.val)

@[simp]
theorem offsetCoord_fst (k : ℕ) (a : Fin k × Fin k) :
    (offsetCoord k a).1 = k - 1 - a.1.val := by
  unfold offsetCoord; rfl

@[simp]
theorem offsetCoord_snd (k : ℕ) (a : Fin k × Fin k) :
    (offsetCoord k a).2 = k - 1 - a.2.val := by
  unfold offsetCoord; rfl

/-- Characterization of `r ∈ causalWindow m k q ∧ kernelCoord k q r = a`:
when `a ≠ (lastFin k, lastFin k)`, `r` is uniquely determined as
`(q.1 - (k - 1 - a.1), q.2 - (k - 1 - a.2))` provided `k - 1 - a.1 ≤ q.1` and
`k - 1 - a.2 ≤ q.2`, and no such `r` exists otherwise. -/
theorem mem_causalWindow_and_kernelCoord_eq_iff {m : ℕ} (k : ℕ) [NeZero k]
    (q : Fin m × Fin m) (a : Fin k × Fin k) (r : Fin m × Fin m) :
    (r ∈ causalWindow m k q ∧ kernelCoord k q r = a) ↔
      a ≠ (lastFin k, lastFin k) ∧
      k - 1 - a.1.val ≤ q.1.val ∧ k - 1 - a.2.val ≤ q.2.val ∧
      r.1.val = q.1.val - (k - 1 - a.1.val) ∧
      r.2.val = q.2.val - (k - 1 - a.2.val) := by
  rw [mem_causalWindow_iff]
  constructor
  · rintro ⟨⟨h1, hk1, h2, hk2, hne⟩, rfl⟩
    have hq1 : r.1.val ≤ q.1.val := h1
    have hq2 : r.2.val ≤ q.2.val := h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact kernelCoord_ne_last_of_mem_causalWindow k
        (mem_causalWindow_iff.mpr ⟨h1, hk1, h2, hk2, hne⟩)
    · simp only [kernelCoord_fst]
      omega
    · simp only [kernelCoord_snd]
      omega
    · simp only [kernelCoord_fst]
      omega
    · simp only [kernelCoord_snd]
      omega
  · rintro ⟨ha, hq1, hq2, hr1, hr2⟩
    have ha1 : a.1.val < k := a.1.isLt
    have ha2 : a.2.val < k := a.2.isLt
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · change r.1.val ≤ q.1.val
      omega
    · omega
    · change r.2.val ≤ q.2.val
      omega
    · omega
    · intro hrq
      subst hrq
      apply ha
      ext <;> simp <;> omega
    · ext
      · simp only [kernelCoord_fst]
        omega
      · simp only [kernelCoord_snd]
        omega

/-! ### 2. Top-Left Zero-Padded 2D Convolution and Matrix Representation -/

/-- General top-left zero-padded 2D causal convolution with kernel `W : Matrix (Fin k) (Fin k) ℝ`
on an `m × m` image `x : (Fin m × Fin m) → ℝ`. -/
def rawConv2D {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) : ℝ :=
  W (lastFin k) (lastFin k) * x p +
    ∑ q ∈ causalWindow m k p, W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q

/-- Unit-diagonal top-left zero-padded 2D causal convolution `conv_W(x)` with bottom-right kernel
weight normalized to `1`. -/
def conv2D {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) : ℝ :=
  x p + ∑ q ∈ causalWindow m k p, W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q

theorem rawConv2D_def {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    rawConv2D W x p = W (lastFin k) (lastFin k) * x p +
      ∑ q ∈ causalWindow m k p, W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q := by
  unfold rawConv2D; rfl

theorem conv2D_def {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    conv2D W x p =
      x p + ∑ q ∈ causalWindow m k p, W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q := by
  unfold conv2D; rfl

/-- When the bottom-right entry `W (lastFin k) (lastFin k)` equals `1`, `rawConv2D W x` coincides
with `conv2D W x`. -/
theorem rawConv2D_eq_conv2D {m k : ℕ} [NeZero k]
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W (lastFin k) (lastFin k) = 1)
    (x : (Fin m × Fin m) → ℝ) :
    rawConv2D W x = conv2D W x := by
  funext p
  rw [rawConv2D_def, conv2D_def, hW, one_mul]

@[simp]
theorem conv2D_origin {m k : ℕ} [NeZero m] [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) :
    conv2D W x (0, 0) = x (0, 0) := by
  simp [conv2D_def]

@[simp]
theorem conv2D_zero (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    conv2D W (0 : (Fin m × Fin m) → ℝ) = 0 := by
  funext p
  simp [conv2D_def]

/-- Additivity of `conv2D W` in the input image. -/
theorem conv2D_add {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x₁ x₂ : (Fin m × Fin m) → ℝ) :
    conv2D W (x₁ + x₂) = conv2D W x₁ + conv2D W x₂ := by
  funext p
  simp only [conv2D_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `conv2D W` in the input image. -/
theorem conv2D_smul {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (x : (Fin m × Fin m) → ℝ) :
    conv2D W (c • x) = c • conv2D W x := by
  funext p
  simp only [conv2D_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Row-major `m^2 × m^2` matrix representation of `conv2D W`. -/
def convMatrix (m k : ℕ) [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (m * m)) (Fin (m * m)) ℝ :=
  Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    if p = q then 1
    else if q ∈ causalWindow m k p then W (kernelCoord k p q).1 (kernelCoord k p q).2
    else 0

theorem convMatrix_apply (m k : ℕ) [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin (m * m)) :
    convMatrix m k W i j =
      if finProdFinEquiv.symm i = finProdFinEquiv.symm j then 1
      else if finProdFinEquiv.symm j ∈ causalWindow m k (finProdFinEquiv.symm i) then
        W (kernelCoord k (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)).1
          (kernelCoord k (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)).2
      else 0 := by
  unfold convMatrix; rfl

/-- The row-major matrix `convMatrix m k W` is unit lower triangular. -/
theorem convMatrix_isUnitLowerTriangular (m k : ℕ) [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) :
    (convMatrix m k W).IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hlt_ij : i < j := hij
    have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      fun h ↦ (ne_of_lt hlt_ij) (finProdFinEquiv.symm.injective h)
    have hnot : finProdFinEquiv.symm j ∉ causalWindow m k (finProdFinEquiv.symm i) := by
      intro hmem
      have hlt := finProdFinEquiv_lt_of_mem_causalWindow hmem
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlt
      exact absurd hlt (not_lt_of_ge (le_of_lt hlt_ij))
    rw [convMatrix_apply]
    split_ifs <;> simp_all
  · rw [convMatrix_apply]
    split_ifs <;> simp_all

/-- The determinant of `convMatrix m k W` equals `1`. -/
theorem det_convMatrix_eq_one (m k : ℕ) [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    (convMatrix m k W).det = 1 :=
  (convMatrix_isUnitLowerTriangular m k W).det_eq_one

/-- The inverse of `convMatrix m k W` is also unit lower triangular. -/
theorem convMatrix_inv_isUnitLowerTriangular (m k : ℕ) [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) :
    (convMatrix m k W)⁻¹.IsUnitLowerTriangular :=
  (convMatrix_isUnitLowerTriangular m k W).inv

/-- Multiplying `convMatrix m k W` on the right by a row-major flattened image vector computes
`conv2D W`. -/
theorem convMatrix_mulVec {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    (convMatrix m k W).mulVec (x ∘ finProdFinEquiv.symm) (finProdFinEquiv p) = conv2D W x p := by
  rw [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [convMatrix_apply, Equiv.symm_apply_apply, Function.comp_apply]
  have hsplit :
      (∑ q : Fin m × Fin m,
        (if p = q then (1 : ℝ)
          else if q ∈ causalWindow m k p then W (kernelCoord k p q).1 (kernelCoord k p q).2
          else 0) * x q) =
      (∑ q : Fin m × Fin m, if q = p then x q else 0) +
      (∑ q : Fin m × Fin m,
        if q ∈ causalWindow m k p then
          W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p = q
    · subst hpq
      simp
    · have hqp : q ≠ p := Ne.symm hpq
      by_cases hmem : q ∈ causalWindow m k p <;> simp [hpq, hqp, hmem]
  rw [hsplit]
  have hdiag : (∑ q : Fin m × Fin m, if q = p then x q else 0) = x p := by
    simp
  have hwin :
      (∑ q : Fin m × Fin m,
        if q ∈ causalWindow m k p then
          W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q
        else 0) =
      ∑ q ∈ causalWindow m k p, W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hdiag, hwin, conv2D_def]

/-! ### 3. Explicit Anti-Diagonal Recursive Inverse `invConv2D` -/

private def invConv2DAux {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) (d : ℕ)
    (p : Fin m × Fin m) : ℝ :=
  y p - ∑ q ∈ causalWindow m k p,
    if _h : q.1.val + q.2.val < d then
      W (kernelCoord k p q).1 (kernelCoord k p q).2 *
        invConv2DAux W y (q.1.val + q.2.val) q
    else 0
termination_by d

/-- Explicit inverse of `conv2D W` computed by forward substitution along anti-diagonals
`p.1 + p.2`. -/
def invConv2D {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) : ℝ :=
  invConv2DAux W y (p.1.val + p.2.val + 1) p

/-- Recursive characterization of `invConv2D`:
`invConv2D W y p = y p - ∑ q ∈ causalWindow m k p, W (kernelCoord k p q) * invConv2D W y q`. -/
theorem invConv2D_eq {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    invConv2D W y p =
      y p - ∑ q ∈ causalWindow m k p,
        W (kernelCoord k p q).1 (kernelCoord k p q).2 * invConv2D W y q := by
  unfold invConv2D
  conv_lhs => rw [invConv2DAux]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hlt : q.1.val + q.2.val < p.1.val + p.2.val + 1 :=
    Nat.lt_succ_of_lt (antiDiag_lt_of_mem_causalWindow hq)
  rw [dite_eq_left hlt]
  congr 1
  rw [invConv2DAux, invConv2DAux]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt := antiDiag_lt_of_mem_causalWindow hr
  have hr_lt' : r.1.val + r.2.val < q.1.val + q.2.val + 1 := Nat.lt_succ_of_lt hr_lt
  rw [dite_eq_left hr_lt, dite_eq_left hr_lt']

@[simp]
theorem invConv2D_origin {m k : ℕ} [NeZero m] [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    invConv2D W y (0, 0) = y (0, 0) := by
  rw [invConv2D_eq, causalWindow_origin, Finset.sum_empty, sub_zero]

/-- Right inverse identity: `conv2D W (invConv2D W y) = y`. -/
@[simp]
theorem conv2D_invConv2D {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    conv2D W (invConv2D W y) = y := by
  funext p
  rw [conv2D_def, invConv2D_eq, sub_add_cancel]

private theorem invConv2D_conv2D_aux {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) :
    ∀ d : ℕ, ∀ p : Fin m × Fin m, p.1.val + p.2.val = d →
      invConv2D W (conv2D W x) p = x p := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hp
    rw [invConv2D_eq, conv2D_def]
    have hsum :
        (∑ q ∈ causalWindow m k p,
          W (kernelCoord k p q).1 (kernelCoord k p q).2 * invConv2D W (conv2D W x) q) =
        ∑ q ∈ causalWindow m k p,
          W (kernelCoord k p q).1 (kernelCoord k p q).2 * x q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hlt : q.1.val + q.2.val < d := hp ▸ antiDiag_lt_of_mem_causalWindow hq
      rw [ih (q.1.val + q.2.val) hlt q rfl]
    rw [hsum, add_sub_cancel_right]

/-- Left inverse identity: `invConv2D W (conv2D W x) = x`. -/
@[simp]
theorem invConv2D_conv2D {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) :
    invConv2D W (conv2D W x) = x :=
  funext fun p ↦ invConv2D_conv2D_aux W x _ p rfl

@[simp]
theorem invConv2D_zero (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    invConv2D W (0 : (Fin m × Fin m) → ℝ) = 0 := by
  have h : conv2D W (0 : (Fin m × Fin m) → ℝ) = 0 := conv2D_zero m W
  rw [← h, invConv2D_conv2D, h]

/-- Additivity of `invConv2D W` in the input image. -/
theorem invConv2D_add {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y₁ y₂ : (Fin m × Fin m) → ℝ) :
    invConv2D W (y₁ + y₂) = invConv2D W y₁ + invConv2D W y₂ := by
  nth_rw 1 [← conv2D_invConv2D W y₁, ← conv2D_invConv2D W y₂, ← conv2D_add, invConv2D_conv2D]

/-- Scalar homogeneity of `invConv2D W` in the input image. -/
theorem invConv2D_smul {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (y : (Fin m × Fin m) → ℝ) :
    invConv2D W (c • y) = c • invConv2D W y := by
  nth_rw 1 [← conv2D_invConv2D W y, ← conv2D_smul, invConv2D_conv2D]

/-- Identification of `invConv2D W y` with multiplication by `(convMatrix m k W)⁻¹`. -/
theorem invConv2D_eq_inv_mulVec {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    invConv2D W y p =
      ((convMatrix m k W)⁻¹.mulVec (y ∘ finProdFinEquiv.symm)) (finProdFinEquiv p) := by
  have hmul :
      (convMatrix m k W).mulVec
        ((convMatrix m k W)⁻¹.mulVec (y ∘ finProdFinEquiv.symm)) =
        y ∘ finProdFinEquiv.symm := by
    rw [Matrix.mulVec_mulVec, (convMatrix_isUnitLowerTriangular m k W).mul_inv, Matrix.one_mulVec]
  have hconv :
      conv2D W (fun q ↦ ((convMatrix m k W)⁻¹.mulVec (y ∘ finProdFinEquiv.symm))
        (finProdFinEquiv q)) = y := by
    funext q
    have h1 := convMatrix_mulVec W
      (fun r ↦ ((convMatrix m k W)⁻¹.mulVec (y ∘ finProdFinEquiv.symm)) (finProdFinEquiv r)) q
    have hfun :
        (fun r ↦ ((convMatrix m k W)⁻¹.mulVec (y ∘ finProdFinEquiv.symm)) (finProdFinEquiv r)) ∘
          finProdFinEquiv.symm =
        (convMatrix m k W)⁻¹.mulVec (y ∘ finProdFinEquiv.symm) := by
      funext i
      rw [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hfun, hmul, Function.comp_apply] at h1
    change y (finProdFinEquiv.symm (finProdFinEquiv q)) = _ at h1
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm
  have hinv := congrArg (invConv2D W) hconv
  rw [invConv2D_conv2D] at hinv
  exact (congrFun hinv p).symm

/-! ### 4. Continuous Linear Equivalences and Unit Jacobian Determinants -/

/-- `conv2D W` bundled as a continuous linear equivalence on `(Fin m × Fin m) → ℝ`. -/
noncomputable def convCLE {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    ((Fin m × Fin m) → ℝ) ≃L[ℝ] ((Fin m × Fin m) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := conv2D W
      invFun := invConv2D W
      left_inv := invConv2D_conv2D W
      right_inv := conv2D_invConv2D W
      map_add' := conv2D_add W
      map_smul' := conv2D_smul W }

@[simp]
theorem convCLE_apply {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x : (Fin m × Fin m) → ℝ) :
    convCLE W x = conv2D W x := by
  unfold convCLE; rfl

@[simp]
theorem convCLE_symm_apply {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    (convCLE W).symm y = invConv2D W y := by
  unfold convCLE; rfl

/-- Row-major flattening equivalence `(Fin m × Fin m) → ℝ ≃L[ℝ] Fin (m * m) → ℝ`. -/
noncomputable def flattenCLE (m : ℕ) :
    ((Fin m × Fin m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i ↦ x (finProdFinEquiv.symm i)
      invFun := fun v p ↦ v (finProdFinEquiv p)
      left_inv := fun x ↦ funext fun p ↦ by
        change x (finProdFinEquiv.symm (finProdFinEquiv p)) = x p
        rw [Equiv.symm_apply_apply]
      right_inv := fun v ↦ funext fun i ↦ by
        change v (finProdFinEquiv (finProdFinEquiv.symm i)) = v i
        rw [Equiv.apply_symm_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem flattenCLE_apply (m : ℕ) (x : (Fin m × Fin m) → ℝ) (i : Fin (m * m)) :
    flattenCLE m x i = x (finProdFinEquiv.symm i) := by
  unfold flattenCLE; rfl

@[simp]
theorem flattenCLE_symm_apply (m : ℕ) (v : Fin (m * m) → ℝ) (p : Fin m × Fin m) :
    (flattenCLE m).symm v p = v (finProdFinEquiv p) := by
  unfold flattenCLE; rfl

/-- Row-major flattened causal 2D convolution as a continuous linear equivalence on
`Fin (m * m) → ℝ`. -/
noncomputable def convFlatCLE (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ) :=
  (flattenCLE m).symm.trans ((convCLE W).trans (flattenCLE m))

@[simp]
theorem convFlatCLE_apply (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (v : Fin (m * m) → ℝ) (p : Fin m × Fin m) :
    convFlatCLE m W v (finProdFinEquiv p) = conv2D W (fun q ↦ v (finProdFinEquiv q)) p := by
  unfold convFlatCLE
  simp only [ContinuousLinearEquiv.trans_apply, flattenCLE_apply, convCLE_apply]
  rw [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem convFlatCLE_symm_apply (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (v : Fin (m * m) → ℝ) (p : Fin m × Fin m) :
    (convFlatCLE m W).symm v (finProdFinEquiv p) =
      invConv2D W (fun q ↦ v (finProdFinEquiv q)) p := by
  unfold convFlatCLE
  simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
    convCLE_symm_apply]
  rw [flattenCLE_apply, Equiv.symm_apply_apply]
  rfl

/-- The standard-basis matrix of `convFlatCLE m W` equals `convMatrix m k W`. -/
theorem toMatrix'_convFlatCLE (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    LinearMap.toMatrix' ((convFlatCLE m W : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →ₗ[ℝ] (Fin (m * m) → ℝ)) = convMatrix m k W := by
  rw [← LinearMap.toMatrix'_toLin' (convMatrix m k W)]
  congr 1
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective i
  change convFlatCLE m W v (finProdFinEquiv p) = (convMatrix m k W).mulVec v (finProdFinEquiv p)
  rw [convFlatCLE_apply]
  have hmul := convMatrix_mulVec W (fun q ↦ v (finProdFinEquiv q)) p
  have hcomp : (fun q ↦ v (finProdFinEquiv q)) ∘ finProdFinEquiv.symm = v := by
    funext j
    rw [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hcomp] at hmul
  exact hmul.symm

/-- The determinant of the flattened convolution operator `convFlatCLE m W` equals `1`. -/
theorem det_convFlatCLE_eq_one (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    ((convFlatCLE m W : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det = 1 := by
  change LinearMap.det ((convFlatCLE m W : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
    (Fin (m * m) → ℝ) →ₗ[ℝ] (Fin (m * m) → ℝ)) = 1
  rw [← LinearMap.det_toMatrix', toMatrix'_convFlatCLE, det_convMatrix_eq_one]

/-- The determinant of the flattened inverse-convolution operator `(convFlatCLE m W).symm`
equals `1`. -/
theorem det_invConvFlatCLE_eq_one (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    (((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det = 1 := by
  have hmul :
      (((convFlatCLE m W : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
        (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det) *
      ((((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
        (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det) = 1 := by
    change LinearMap.det ((convFlatCLE m W : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →ₗ[ℝ] (Fin (m * m) → ℝ)) *
      LinearMap.det (((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →ₗ[ℝ] (Fin (m * m) → ℝ)) = 1
    rw [← LinearMap.det_comp]
    have hid :
        ((convFlatCLE m W : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
          (Fin (m * m) → ℝ) →ₗ[ℝ] (Fin (m * m) → ℝ)).comp
          (((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
          (Fin (m * m) → ℝ) →ₗ[ℝ] (Fin (m * m) → ℝ)) = LinearMap.id := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      simp
    rw [hid, LinearMap.det_id]
  rw [det_convFlatCLE_eq_one, one_mul] at hmul
  exact hmul

/-- The log-absolute-determinant of `(convFlatCLE m W).symm` is `0`. -/
theorem log_abs_det_invConvFlatCLE_eq_zero (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) :
    Real.log |(((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det| = 0 := by
  rw [det_invConvFlatCLE_eq_one, abs_one, Real.log_one]

end Papers.arxiv_2410_14634
