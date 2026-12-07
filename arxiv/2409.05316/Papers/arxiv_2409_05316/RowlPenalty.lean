module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Yukawa, "Continuous Relaxation of
   Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion", arXiv:2409.05316 (v4),
   https://arxiv.org/abs/2409.05316, DOI: https://doi.org/10.1109/OJSP.2025.3579646. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2409_05316.ProximalInclusion
import Mathlib.Algebra.Order.Rearrangement

/-!
# ROWL Penalty, OWL Convexity, and Exact Nonconvex Proximity Operator

This module formalizes the first part of Section IV-B of Masahiro Yukawa, *"Continuous Relaxation
of Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion"*, `arXiv:2409.05316v4`
(`paper_ojsp_accept.tex`, *IEEE Open Journal of Signal Processing*, 2025), under standard Lean
axioms:

- **Planar Euclidean vectors and componentwise operations** (`vec2`, `vecAbs`, `vecSign`,
  `hadamard`, `vecPosPart`, `weightVec`, `weightSwap`, `coordSwap`, `vecUnitSign`).
- **General $N$-dimensional ROWL penalty** (`rowlPenaltyReal`, `rowlPenalty`) on
  `EuclideanSpace ℝ (Fin N)`, its continuity, properness, lower semicontinuity, convexity in the
  ordered weighted $\ell_1$ (OWL) regime $w_1 \ge w_2 \ge \cdots \ge w_N \ge 0$
  (`convexOn_rowlPenaltyReal_of_antitone`), planar minimum representation
  (`rowlPenaltyReal_fin2_eq_min`), and failure of $\rho$-weak convexity for every
  $\rho \in \mathbb{R}$ when $w_1 < w_2$ (`not_isWeaklyConvexExt_rowlPenalty`).
- **Exact nonconvex proximity operator** (`rowlProxFormulaPos`, `rowlProxFormula`,
  `proxSet_rowlPenalty_eq`) and the closed-convex-hull relaxed set-valued operator $\mathsf{R}$
  (`rowlRelaxedOpPos`, `rowlRelaxedOp`) on $\mathbb{R}^2$.

## Main declarations

- `vec2`, `ext_fin2`, `norm_sq_fin2`, `inner_fin2`, `vecAbs`, `vecSign`, `hadamard`, `vecPosPart`,
  `weightVec`, `weightSwap`, `coordSwap`, `vecUnitSign`
- `rowlPenaltyReal`, `rowlPenalty`, `isProperPotential_rowlPenalty`, `continuous_rowlPenaltyReal`,
  `lowerSemicontinuous_rowlPenalty`, `convexOn_rowlPenaltyReal_of_antitone`,
  `rowlPenaltyReal_fin2_eq_min`, `not_isWeaklyConvexExt_rowlPenalty`
- `rowlProxFormulaPos`, `rowlProxFormula`, `rowlRelaxedOpPos`, `rowlRelaxedOp`,
  `proxSet_rowlPenalty_eq`

## Source correspondence

Read against `paper_ojsp_accept.tex` (`arXiv:2409.05316v4`, Section IV-B, lines 1682–1820):
OWL convexity footnote, Eq. (23), and Eq. (24).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

open TauCeti (decSort fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential halfNormSq)

/-! ### 1. Planar Euclidean vectors and componentwise operations -/

/-- Explicit constructor for a vector $[a, b]^\top$ in $\mathbb{R}^2$. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

theorem vec2_def : vec2 = fun a b : ℝ ↦ WithLp.toLp 2 ![a, b] := by rfl

@[simp, grind =] theorem vec2_zero_apply (a b : ℝ) : vec2 a b 0 = a := by rfl
@[simp, grind =] theorem vec2_one_apply (a b : ℝ) : vec2 a b 1 = b := by rfl

/-- Coordinatewise extensionality on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

@[simp] theorem eta_fin2 (x : EuclideanSpace ℝ (Fin 2)) : vec2 (x 0) (x 1) = x := ext_fin2 rfl rfl
@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := ext_fin2 rfl rfl

@[simp]
theorem vec2_add (a b c d : ℝ) : vec2 a b + vec2 c d = vec2 (a + c) (b + d) := ext_fin2 rfl rfl

@[simp]
theorem vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := ext_fin2 rfl rfl

@[simp] theorem vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := ext_fin2 rfl rfl
@[simp] theorem vec2_smul (c a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) := ext_fin2 rfl rfl

/-- Squared Euclidean norm formula $\|x\|^2 = x_0^2 + x_1^2$ on $\mathbb{R}^2$. -/
theorem norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [norm_sq_fin2]; rfl

/-- Euclidean inner product formula $\langle x, y \rangle = x_0 y_0 + x_1 y_1$ on
$\mathbb{R}^2$. -/
theorem inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp]
theorem inner_vec2 (a b c d : ℝ) : ⟪vec2 a b, vec2 c d⟫ = a * c + b * d := by rw [inner_fin2]; rfl

/-- Closed convex hull of $\{a, b\} \subseteq \mathbb{R}^2$ equals `segment ℝ a b`. -/
theorem closure_convexHull_pair_fin2 (a b : EuclideanSpace ℝ (Fin 2)) :
    closure (convexHull ℝ {a, b}) = segment ℝ a b := by
  rw [convexHull_pair]
  refine (IsCompact.isClosed ?_).closure_eq
  rw [segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

/-- Componentwise absolute value $|\mathbf{x}| \in \mathbb{R}_+^2$ on $\mathbb{R}^2$. -/
def vecAbs (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ |x i|

theorem vecAbs_def : vecAbs = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ |x i| := by
  rfl

@[simp, grind =]
theorem vecAbs_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : vecAbs x i = |x i| := by rfl

@[simp] theorem vecAbs_vec2 (a b : ℝ) : vecAbs (vec2 a b) = vec2 |a| |b| := ext_fin2 rfl rfl

/-- Componentwise signum vector $\mathrm{sgn}(\mathbf{x}) \in \mathbb{R}^2$. -/
noncomputable def vecSign (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ Real.sign (x i)

theorem vecSign_def :
    vecSign = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ Real.sign (x i) := by rfl

@[simp, grind =]
theorem vecSign_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : vecSign x i = Real.sign (x i) :=
  by rfl

@[simp]
theorem vecSign_vec2 (a b : ℝ) : vecSign (vec2 a b) = vec2 (Real.sign a) (Real.sign b) :=
  ext_fin2 rfl rfl

/-- Hadamard (componentwise) product $\mathbf{x} \odot \mathbf{y}$ on $\mathbb{R}^2$. -/
def hadamard (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ x i * y i

theorem hadamard_def :
    hadamard = fun x y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ x i * y i := by rfl

@[simp, grind =]
theorem hadamard_apply (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : hadamard x y i = x i * y i :=
  by rfl

@[simp]
theorem hadamard_vec2 (a b c d : ℝ) : hadamard (vec2 a b) (vec2 c d) = vec2 (a * c) (b * d) :=
  ext_fin2 rfl rfl

/-- Componentwise positive-part (ramp) operator $(\mathbf{x})_+$ on $\mathbb{R}^2$. -/
def vecPosPart (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ max (x i) 0

theorem vecPosPart_def :
    vecPosPart = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ max (x i) 0 := by rfl

@[simp, grind =]
theorem vecPosPart_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    vecPosPart x i = max (x i) 0 := by rfl

@[simp]
theorem vecPosPart_vec2 (a b : ℝ) : vecPosPart (vec2 a b) = vec2 (max a 0) (max b 0) :=
  ext_fin2 rfl rfl

/-- Weight vector $\mathbf{w} = [w_1, w_2]^\top \in \mathbb{R}^2$. -/
def weightVec (w : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (w 0) (w 1)

theorem weightVec_def : weightVec = fun w : Fin 2 → ℝ ↦ vec2 (w 0) (w 1) := by rfl

@[simp, grind =] theorem weightVec_zero_apply (w : Fin 2 → ℝ) : weightVec w 0 = w 0 := by rfl
@[simp, grind =] theorem weightVec_one_apply (w : Fin 2 → ℝ) : weightVec w 1 = w 1 := by rfl

/-- Swapped weight vector $\mathbf{w}_\downarrow = [w_2, w_1]^\top \in \mathbb{R}^2$. -/
def weightSwap (w : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (w 1) (w 0)

theorem weightSwap_def : weightSwap = fun w : Fin 2 → ℝ ↦ vec2 (w 1) (w 0) := by rfl

@[simp, grind =] theorem weightSwap_zero_apply (w : Fin 2 → ℝ) : weightSwap w 0 = w 1 := by rfl
@[simp, grind =] theorem weightSwap_one_apply (w : Fin 2 → ℝ) : weightSwap w 1 = w 0 := by rfl

/-- Coordinate swap $[x_2, x_1]^\top$ on $\mathbb{R}^2$. -/
def coordSwap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := vec2 (x 1) (x 0)

theorem coordSwap_def : coordSwap = fun x : EuclideanSpace ℝ (Fin 2) ↦ vec2 (x 1) (x 0) := by rfl

@[simp, grind =]
theorem coordSwap_zero_apply (x : EuclideanSpace ℝ (Fin 2)) : coordSwap x 0 = x 1 := by rfl

@[simp, grind =]
theorem coordSwap_one_apply (x : EuclideanSpace ℝ (Fin 2)) : coordSwap x 1 = x 0 := by rfl

@[simp]
theorem coordSwap_coordSwap (x : EuclideanSpace ℝ (Fin 2)) : coordSwap (coordSwap x) = x :=
  ext_fin2 rfl rfl

/-- Unit-sign vector (`+1` on $[0, \infty)$, `-1` on $(-\infty, 0)$) inducing an orthogonal
componentwise involution $\mathbf{y} \mapsto \mathbf{s}(\mathbf{x}) \odot \mathbf{y}$. -/
noncomputable def vecUnitSign (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if 0 ≤ x i then 1 else -1

theorem vecUnitSign_def :
    vecUnitSign = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i ↦ if 0 ≤ x i then 1 else -1 := by rfl

@[simp, grind =]
theorem vecUnitSign_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    vecUnitSign x i = if 0 ≤ x i then 1 else -1 := by rfl

/-- Involution property $\mathbf{s}(\mathbf{x}) \odot (\mathbf{s}(\mathbf{x}) \odot \mathbf{y}) =
\mathbf{y}$. -/
theorem hadamard_vecUnitSign_self (x y : EuclideanSpace ℝ (Fin 2)) :
    hadamard (vecUnitSign x) (hadamard (vecUnitSign x) y) = y := by
  refine ext_fin2 ?_ ?_ <;> simp only [hadamard_apply, vecUnitSign_apply] <;> split_ifs <;> ring

@[simp]
theorem hadamard_vecUnitSign_self_arg (x : EuclideanSpace ℝ (Fin 2)) :
    hadamard (vecUnitSign x) x = vecAbs x := by
  refine ext_fin2 ?_ ?_ <;> simp only [hadamard_apply, vecUnitSign_apply, vecAbs_apply] <;>
    split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · push Not at h; rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg h, one_mul]
  · push Not at h; rw [abs_of_neg h]; ring

@[simp]
theorem hadamard_vecUnitSign_vecAbs (x : EuclideanSpace ℝ (Fin 2)) :
    hadamard (vecUnitSign x) (vecAbs x) = x := by
  rw [← hadamard_vecUnitSign_self_arg x, hadamard_vecUnitSign_self]

/-- Magnitude invariance $|\mathbf{s}(\mathbf{x}) \odot \mathbf{y}| = |\mathbf{y}|$. -/
theorem vecAbs_hadamard_vecUnitSign (x y : EuclideanSpace ℝ (Fin 2)) :
    vecAbs (hadamard (vecUnitSign x) y) = vecAbs y := by
  refine ext_fin2 ?_ ?_ <;> simp only [vecAbs_apply, hadamard_apply, vecUnitSign_apply, abs_mul] <;>
    split_ifs <;> simp

/-- Norm invariance $\|\mathbf{s}(\mathbf{x}) \odot \mathbf{y}\| = \|\mathbf{y}\|$. -/
theorem norm_hadamard_vecUnitSign (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖hadamard (vecUnitSign x) y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_fin2, norm_sq_fin2]; simp only [hadamard_apply, vecUnitSign_apply]
  congr 1 <;> (split_ifs <;> ring)

/-- Inner-product invariance of `hadamard (vecUnitSign x)`. -/
theorem inner_hadamard_vecUnitSign (x y z : EuclideanSpace ℝ (Fin 2)) :
    ⟪hadamard (vecUnitSign x) y, hadamard (vecUnitSign x) z⟫ = ⟪y, z⟫ := by
  rw [inner_fin2, inner_fin2]; simp only [hadamard_apply, vecUnitSign_apply]
  congr 1 <;> (split_ifs <;> ring)

/-- Agreement of `vecUnitSign x` and `vecSign x` whenever vanishing coordinates of `x` vanish on
`y`. -/
theorem hadamard_vecUnitSign_eq_vecSign {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = 0 → y 0 = 0) (h1 : x 1 = 0 → y 1 = 0) :
    hadamard (vecUnitSign x) y = hadamard (vecSign x) y := by
  refine ext_fin2 ?_ ?_
  · simp only [hadamard_apply, vecUnitSign_apply, vecSign_apply]
    rcases lt_trichotomy (x 0) 0 with hx | hx | hx
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge, Real.sign_of_neg hx]
    · rw [h0 hx, mul_zero, mul_zero]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, Real.sign_of_pos hx]
  · simp only [hadamard_apply, vecUnitSign_apply, vecSign_apply]
    rcases lt_trichotomy (x 1) 0 with hx | hx | hx
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge, Real.sign_of_neg hx]
    · rw [h1 hx, mul_zero, mul_zero]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, Real.sign_of_pos hx]

/-! ### 2. General $N$-dimensional ROWL penalty, OWL convexity, and planar non-weak-convexity -/

/-- Real-valued reversely ordered weighted $\ell_1$ (ROWL) penalty
$\Omega_{\mathbf{w}}(\mathbf{x}) = \sum_{i=1}^N w_i [|\mathbf{x}|_\downarrow]_i$. -/
noncomputable def rowlPenaltyReal {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, w i * decSort (fun j ↦ |x j|) i

theorem rowlPenaltyReal_def {N : ℕ} (w : Fin N → ℝ) :
    rowlPenaltyReal w = fun x : EuclideanSpace ℝ (Fin N) ↦
      ∑ i : Fin N, w i * decSort (fun j ↦ |x j|) i := by rfl

@[simp, grind =]
theorem rowlPenaltyReal_apply {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rowlPenaltyReal w x = ∑ i : Fin N, w i * decSort (fun j ↦ |x j|) i := by rfl

/-- Extended-real ROWL penalty $\Omega_{\mathbf{w}} : \mathbb{R}^N \to \overline{\mathbb{R}}$. -/
noncomputable def rowlPenalty {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) : EReal :=
  (rowlPenaltyReal w x : EReal)

theorem rowlPenalty_def {N : ℕ} (w : Fin N → ℝ) :
    rowlPenalty w = fun x : EuclideanSpace ℝ (Fin N) ↦ (rowlPenaltyReal w x : EReal) := by rfl

@[simp, grind =]
theorem rowlPenalty_apply {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rowlPenalty w x = (rowlPenaltyReal w x : EReal) := by rfl

/-- Vanishing of the real-valued ROWL penalty at the origin. -/
theorem rowlPenaltyReal_zero {N : ℕ} (w : Fin N → ℝ) : rowlPenaltyReal w 0 = 0 := by
  rw [rowlPenaltyReal_apply]
  simp_rw [PiLp.zero_apply, abs_zero]
  rw [show (fun _ : Fin N ↦ (0 : ℝ)) = 0 from rfl,
    TauCeti.decSort_eq_self_of_antitone fun _ _ _ ↦ le_rfl]
  simp

/-- Vanishing of the extended-real ROWL penalty at the origin. -/
theorem rowlPenalty_zero {N : ℕ} (w : Fin N → ℝ) : rowlPenalty w 0 = 0 := by
  rw [rowlPenalty_apply, rowlPenaltyReal_zero, EReal.coe_zero]

/-- Nonnegativity of $\Omega_{\mathbf{w}}(\mathbf{x})$ for nonnegative weights $w_i \ge 0$. -/
theorem rowlPenaltyReal_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ rowlPenaltyReal w x := by
  rw [rowlPenaltyReal_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _

/-- Properness of the extended-real ROWL penalty $\Omega_{\mathbf{w}}$ in arbitrary dimension. -/
theorem isProperPotential_rowlPenalty {N : ℕ} (w : Fin N → ℝ) :
    IsProperPotential (rowlPenalty w) :=
  VariationalAnalysis.isProperPotential_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- Continuity of the real-valued ROWL penalty $\Omega_{\mathbf{w}}$ on $\mathbb{R}^N$. -/
theorem continuous_rowlPenaltyReal {N : ℕ} (w : Fin N → ℝ) : Continuous (rowlPenaltyReal w) := by
  have hterm (i : Fin N) : Continuous
      (fun x : EuclideanSpace ℝ (Fin N) ↦ w i * decSort (fun j ↦ |x j|) i) := by
    refine continuous_const.mul (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    have hcoord (j : Fin N) : |(|x j| - |y j|)| ≤ ‖x - y‖ :=
      (abs_abs_sub_abs_le_abs_sub (x j) (y j)).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j)
    have hle1 : (fun j : Fin N ↦ |x j|) ≤ fun j ↦ |y j| + ‖x - y‖ := fun j ↦ by
      linarith [(abs_le.mp (hcoord j)).2]
    have hle2 : (fun j : Fin N ↦ |y j|) ≤ fun j ↦ |x j| + ‖x - y‖ := fun j ↦ by
      linarith [(abs_le.mp (hcoord j)).1]
    have hmono : Monotone (fun r : ℝ ↦ r + ‖x - y‖) := fun _ _ h ↦ add_le_add_left h _
    have hd1 := TauCeti.decSort_mono hle1 i
    rw [show (fun j : Fin N ↦ |y j| + ‖x - y‖) = (fun r ↦ r + ‖x - y‖) ∘ (fun j ↦ |y j|) from rfl,
      TauCeti.decSort_comp_monotone hmono] at hd1
    have hd2 := TauCeti.decSort_mono hle2 i
    rw [show (fun j : Fin N ↦ |x j| + ‖x - y‖) = (fun r ↦ r + ‖x - y‖) ∘ (fun j ↦ |x j|) from rfl,
      TauCeti.decSort_comp_monotone hmono] at hd2
    simp only [Function.comp_apply, dist_eq_norm] at hd1 hd2 ⊢
    exact ⟨by linarith, by linarith⟩
  rw [rowlPenaltyReal_def]
  have hsum : ∀ s : Finset (Fin N), Continuous
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i ∈ s, w i * decSort (fun j ↦ |x j|) i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  exact hsum Finset.univ

/-- Lower semicontinuity of $\Omega_{\mathbf{w}}$ on $\mathbb{R}^N$. -/
theorem lowerSemicontinuous_rowlPenalty {N : ℕ} (w : Fin N → ℝ) :
    LowerSemicontinuous (rowlPenalty w) :=
  (continuous_coe_real_ereal.comp (continuous_rowlPenaltyReal w)).lowerSemicontinuous

/-- **Convexity in the ordered weighted $\ell_1$ (OWL) regime**: when
$w_1 \ge w_2 \ge \cdots \ge w_N \ge 0$, $\mathbf{x} \mapsto \mathbf{w}^\top |\mathbf{x}|_\downarrow$
is convex on $\mathbb{R}^N$. -/
theorem convexOn_rowlPenaltyReal_of_antitone {N : ℕ} {w : Fin N → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ i, 0 ≤ w i) : ConvexOn ℝ Set.univ (rowlPenaltyReal w) := by
  have hperm_le (z : EuclideanSpace ℝ (Fin N)) (σ : Equiv.Perm (Fin N)) :
      ∑ i : Fin N, w i * |z (σ i)| ≤ rowlPenaltyReal w z := by
    obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort (fun j : Fin N ↦ |z j|)
    have hval (i : Fin N) : |z (σ i)| = decSort (fun j ↦ |z j|) ((τ.symm * σ) i) := by
      simp [hτ]
    simp_rw [hval, rowlPenaltyReal_apply]
    have hmv : Monovary w (decSort fun j : Fin N ↦ |z j|) :=
      monovaryOn_univ.mp ((hw_anti.antitoneOn Set.univ).monovaryOn
        ((TauCeti.decSort_antitone _).antitoneOn Set.univ))
    exact hmv.sum_mul_comp_perm_le_sum_mul
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun j : Fin N ↦ |(a • x + b • y) j|)
  have hlhs : rowlPenaltyReal w (a • x + b • y) =
      ∑ i : Fin N, w i * |(a • x + b • y) (σ i)| := by
    rw [rowlPenaltyReal_apply, hσ]; rfl
  rw [hlhs]
  have htri : ∑ i : Fin N, w i * |(a • x + b • y) (σ i)| ≤
      a * ∑ i : Fin N, w i * |x (σ i)| + b * ∑ i : Fin N, w i * |y (σ i)| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |(a • x + b • y) (σ i)| ≤ a * |x (σ i)| + b * |y (σ i)| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    exact (mul_le_mul_of_nonneg_left habs (hw_nn i)).trans_eq (by ring)
  simp only [smul_eq_mul]
  exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left (hperm_le x σ) ha)
    (mul_le_mul_of_nonneg_left (hperm_le y σ) hb))

/-- Two-dimensional minimum formula $\Omega_{\mathbf{w}}(\mathbf{x}) =
\min(w_1|x_1| + w_2|x_2|, w_2|x_1| + w_1|x_2|)$ for $w_1 \le w_2$. -/
theorem rowlPenaltyReal_fin2_eq_min {w : Fin 2 → ℝ} (hw : w 0 ≤ w 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rowlPenaltyReal w x = min (w 0 * |x 0| + w 1 * |x 1|) (w 1 * |x 0| + w 0 * |x 1|) := by
  rw [rowlPenaltyReal_apply, Fin.sum_univ_two]
  have hfun : (fun j : Fin 2 ↦ |x j|) = ![|x 0|, |x 1|] := by ext j; fin_cases j <;> rfl
  rw [hfun, TauCeti.decSort_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases le_total |x 0| |x 1| with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, min_eq_right (by nlinarith)]; ring
  · rw [max_eq_left hba, min_eq_right hba, min_eq_left (by nlinarith)]

/-- Orthogonal sign-flip invariance of planar `rowlPenaltyReal`. -/
theorem rowlPenaltyReal_hadamard_vecUnitSign (w : Fin 2 → ℝ) (z y : EuclideanSpace ℝ (Fin 2)) :
    rowlPenaltyReal w (hadamard (vecUnitSign z) y) = rowlPenaltyReal w y := by
  rw [rowlPenaltyReal_apply, rowlPenaltyReal_apply]
  have habs : (fun j : Fin 2 ↦ |hadamard (vecUnitSign z) y j|) = fun j ↦ |y j| := by
    ext j; exact congrArg (· j) (vecAbs_hadamard_vecUnitSign z y)
  rw [habs]

/-- Coordinate-swap invariance of planar `rowlPenaltyReal`. -/
theorem rowlPenaltyReal_coordSwap (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlPenaltyReal w (coordSwap x) = rowlPenaltyReal w x := by
  rw [rowlPenaltyReal_apply, rowlPenaltyReal_apply]
  have hperm : (fun j : Fin 2 ↦ |coordSwap x j|) = (fun j : Fin 2 ↦ |x j|) ∘ Equiv.swap 0 1 := by
    ext j; fin_cases j <;> rfl
  rw [hperm, TauCeti.decSort_comp_perm]

/-- For $w_1 < w_2$ on $\mathbb{R}^2$, $\Omega_{\mathbf{w}}$ is not $\rho$-weakly convex for any
$\rho \in \mathbb{R}$. -/
theorem not_isWeaklyConvexExt_rowlPenalty {w : Fin 2 → ℝ} (hw : w 0 < w 1) (ρ : ℝ) :
    ¬ IsWeaklyConvexExt ρ (rowlPenalty w) := by
  intro hwc
  have hconv := (isWeaklyConvexExt_coe_iff.mp hwc).2
  set ε : ℝ := min (2⁻¹ : ℝ) ((w 1 - w 0) / (2 * (|ρ| + 1)))
  have hdenom : 0 < 2 * (|ρ| + 1) := by positivity
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hw) hdenom)
  have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let x₁ : EuclideanSpace ℝ (Fin 2) := vec2 (1 + ε) (1 - ε)
  let x₂ : EuclideanSpace ℝ (Fin 2) := vec2 (1 - ε) (1 + ε)
  have hmid := hconv (x := x₁) trivial (y := x₂) trivial
    (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hx_mid : (2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂ = vec2 1 1 := by
    refine ext_fin2 ?_ ?_ <;> simp [x₁, x₂] <;> ring
  have hr1 : rowlPenaltyReal w x₁ = w 0 * (1 + ε) + w 1 * (1 - ε) := by
    rw [rowlPenaltyReal_fin2_eq_min hw.le]
    simp only [x₁, vec2_zero_apply, vec2_one_apply, abs_of_pos (by linarith : 0 < 1 + ε),
      abs_of_pos (by linarith : 0 < 1 - ε)]
    exact min_eq_left (by nlinarith)
  have hr2 : rowlPenaltyReal w x₂ = w 0 * (1 + ε) + w 1 * (1 - ε) := by
    rw [rowlPenaltyReal_fin2_eq_min hw.le]
    simp only [x₂, vec2_zero_apply, vec2_one_apply, abs_of_pos (by linarith : 0 < 1 + ε),
      abs_of_pos (by linarith : 0 < 1 - ε)]
    rw [min_eq_right (by nlinarith)]; ring
  have hrm : rowlPenaltyReal w (vec2 1 1) = w 0 + w 1 := by
    rw [rowlPenaltyReal_fin2_eq_min hw.le]
    simp only [vec2_zero_apply, vec2_one_apply, abs_one, mul_one]
    exact min_eq_left (by linarith)
  dsimp only at hmid
  rw [hx_mid, hrm, hr1, hr2, norm_sq_vec2, norm_sq_vec2, norm_sq_vec2] at hmid
  simp only [smul_eq_mul] at hmid
  have h1 : (w 1 - w 0) * ε ≤ ρ * ε ^ 2 := by nlinarith
  have h2 : w 1 - w 0 ≤ ρ * ε := le_of_mul_le_mul_right (by nlinarith) hε_pos
  have h3 : ε * (2 * (|ρ| + 1)) ≤ w 1 - w 0 := (le_div_iff₀ hdenom).mp (min_le_right _ _)
  have h4 : ρ * ε ≤ |ρ| * ε := mul_le_mul_of_nonneg_right (le_abs_self ρ) hε_pos.le
  nlinarith [abs_nonneg ρ]

/-! ### 3. Closed-form proximity operator of ROWL and its convex-hull relaxation -/

/-- Closed-form set-valued proximity formula for $\Omega_{\mathbf{w}}$ on $\mathbb{R}_+^2$. -/
noncomputable def rowlProxFormulaPos (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  if x 1 < x 0 then {vecPosPart (x - weightVec w)}
  else if x 0 = x 1 then {vecPosPart (x - weightVec w), vecPosPart (x - weightSwap w)}
  else {vecPosPart (x - weightSwap w)}

theorem rowlProxFormulaPos_def (w : Fin 2 → ℝ) :
    rowlProxFormulaPos w = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if x 1 < x 0 then {vecPosPart (x - weightVec w)}
      else if x 0 = x 1 then {vecPosPart (x - weightVec w), vecPosPart (x - weightSwap w)}
      else {vecPosPart (x - weightSwap w)} := by rfl

@[simp, grind =]
theorem rowlProxFormulaPos_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlProxFormulaPos w x =
      if x 1 < x 0 then {vecPosPart (x - weightVec w)}
      else if x 0 = x 1 then {vecPosPart (x - weightVec w), vecPosPart (x - weightSwap w)}
      else {vecPosPart (x - weightSwap w)} := by rfl

/-- Sign-extended closed-form proximity formula $\mathrm{sgn}(\mathbf{x}) \odot
\mathbf{Prox}_{\Omega_{\mathbf{w}}}(|\mathbf{x}|)$ on $\mathbb{R}^2$. -/
noncomputable def rowlProxFormula (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {hadamard (vecSign x) y | y ∈ rowlProxFormulaPos w (vecAbs x)}

theorem rowlProxFormula_def (w : Fin 2 → ℝ) :
    rowlProxFormula w = fun x : EuclideanSpace ℝ (Fin 2) ↦
      {hadamard (vecSign x) y | y ∈ rowlProxFormulaPos w (vecAbs x)} := by rfl

@[simp, grind =]
theorem rowlProxFormula_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlProxFormula w x = {hadamard (vecSign x) y | y ∈ rowlProxFormulaPos w (vecAbs x)} := by rfl

/-- Closed-convex-hull relaxed operator $\mathsf{R}$ restricted to $\mathbb{R}_+^2$. -/
noncomputable def rowlRelaxedOpPos (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  if x 1 < x 0 then {vecPosPart (x - weightVec w)}
  else if x 0 = x 1 then
    closure (convexHull ℝ {vecPosPart (x - weightVec w), vecPosPart (x - weightSwap w)})
  else {vecPosPart (x - weightSwap w)}

theorem rowlRelaxedOpPos_def (w : Fin 2 → ℝ) :
    rowlRelaxedOpPos w = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if x 1 < x 0 then {vecPosPart (x - weightVec w)}
      else if x 0 = x 1 then
        closure (convexHull ℝ {vecPosPart (x - weightVec w), vecPosPart (x - weightSwap w)})
      else {vecPosPart (x - weightSwap w)} := by rfl

@[simp, grind =]
theorem rowlRelaxedOpPos_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlRelaxedOpPos w x =
      if x 1 < x 0 then {vecPosPart (x - weightVec w)}
      else if x 0 = x 1 then
        closure (convexHull ℝ {vecPosPart (x - weightVec w), vecPosPart (x - weightSwap w)})
      else {vecPosPart (x - weightSwap w)} := by rfl

/-- On the diagonal $x_1 = x_2$, `rowlRelaxedOpPos w x` equals the line segment between
$(\mathbf{x} - \mathbf{w})_+$ and $(\mathbf{x} - \mathbf{w}_\downarrow)_+$. -/
theorem rowlRelaxedOpPos_of_eq {w : Fin 2 → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = x 1) :
    rowlRelaxedOpPos w x =
      segment ℝ (vecPosPart (x - weightVec w)) (vecPosPart (x - weightSwap w)) := by
  rw [rowlRelaxedOpPos_apply, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h, closure_convexHull_pair_fin2]

/-- Sign-extended relaxed set-valued operator $\mathsf{R}$ on $\mathbb{R}^2$. -/
noncomputable def rowlRelaxedOp (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {hadamard (vecSign x) y | y ∈ rowlRelaxedOpPos w (vecAbs x)}

theorem rowlRelaxedOp_def (w : Fin 2 → ℝ) :
    rowlRelaxedOp w = fun x : EuclideanSpace ℝ (Fin 2) ↦
      {hadamard (vecSign x) y | y ∈ rowlRelaxedOpPos w (vecAbs x)} := by rfl

@[simp, grind =]
theorem rowlRelaxedOp_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlRelaxedOp w x = {hadamard (vecSign x) y | y ∈ rowlRelaxedOpPos w (vecAbs x)} := by rfl

/-! ### 4. Proof of exact proximity formula for $\Omega_{\mathbf{w}}$ -/

/-- One-dimensional minimum value of $s \mapsto \alpha |s| + \frac{1}{2}(t - s)^2$ at
$s = \max(t - \alpha, 0)$. -/
theorem oneDim_abs_prox_min_val (α t : ℝ) :
    α * |max (t - α) 0| + (2 : ℝ)⁻¹ * (t - max (t - α) 0) ^ 2 =
      (2 : ℝ)⁻¹ * t ^ 2 - (2 : ℝ)⁻¹ * (max (t - α) 0) ^ 2 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  rcases le_total α t with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h)]; ring

/-- Strong quadratic lower bound for $s \mapsto \alpha |s| + \frac{1}{2}(t - s)^2$ around
$\max(t - \alpha, 0)$ when $\alpha, t \ge 0$. -/
theorem oneDim_abs_prox_strong_min {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) (s : ℝ) :
    (2 : ℝ)⁻¹ * t ^ 2 - (2 : ℝ)⁻¹ * (max (t - α) 0) ^ 2 +
        (2 : ℝ)⁻¹ * (s - max (t - α) 0) ^ 2 ≤
      α * |s| + (2 : ℝ)⁻¹ * (t - s) ^ 2 := by
  rw [← oneDim_abs_prox_min_val α t, abs_of_nonneg (le_max_right _ _)]
  rcases le_total α t with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]; nlinarith [le_abs_self s]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hts : t * s ≤ α * |s| :=
      (mul_le_mul_of_nonneg_left (le_abs_self s) ht).trans
        (mul_le_mul_of_nonneg_right h (abs_nonneg s))
    nlinarith [hα]

/-- Monotonicity of $t \mapsto \max(t - w_0, 0)^2 - \max(t - w_1, 0)^2$ for $w_0 < w_1$. -/
theorem sq_posPart_diff_le_of_le {w : Fin 2 → ℝ} (hw : w 0 < w 1) {a b : ℝ} (hab : b ≤ a) :
    (max (b - w 0) 0) ^ 2 - (max (b - w 1) 0) ^ 2 ≤
      (max (a - w 0) 0) ^ 2 - (max (a - w 1) 0) ^ 2 := by
  have hd_eq (t : ℝ) : max (t - w 0) 0 - max (t - w 1) 0 = min (max (t - w 0) 0) (w 1 - w 0) := by
    rcases le_total t (w 0) with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero,
        min_eq_left (by linarith)]
    · rcases le_total t (w 1) with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
          min_eq_left (by linarith)]
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  have hd_le : max (b - w 0) 0 - max (b - w 1) 0 ≤ max (a - w 0) 0 - max (a - w 1) 0 := by
    rw [hd_eq b, hd_eq a]; exact min_le_min_right _ (max_le_max_right 0 (by linarith))
  have hd_nn : 0 ≤ max (b - w 0) 0 - max (b - w 1) 0 := by
    rw [hd_eq b]; exact le_min (le_max_right _ _) (by linarith)
  have hs_le : max (b - w 0) 0 + max (b - w 1) 0 ≤ max (a - w 0) 0 + max (a - w 1) 0 :=
    add_le_add (max_le_max_right 0 (by linarith)) (max_le_max_right 0 (by linarith))
  have hs_nn : 0 ≤ max (b - w 0) 0 + max (b - w 1) 0 :=
    add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hmul := mul_le_mul hd_le hs_le hs_nn (hd_nn.trans hd_le)
  linarith [show (max (b - w 0) 0 - max (b - w 1) 0) * (max (b - w 0) 0 + max (b - w 1) 0) =
      (max (b - w 0) 0) ^ 2 - (max (b - w 1) 0) ^ 2 by ring,
    show (max (a - w 0) 0 - max (a - w 1) 0) * (max (a - w 0) 0 + max (a - w 1) 0) =
      (max (a - w 0) 0) ^ 2 - (max (a - w 1) 0) ^ 2 by ring]

/-- Strict monotonicity of $t \mapsto \max(t - w_0, 0)^2 - \max(t - w_1, 0)^2$ above $w_0$. -/
theorem sq_posPart_diff_lt_of_lt {w : Fin 2 → ℝ} (hw : w 0 < w 1) {a b : ℝ} (hab : b < a)
    (ha : w 0 < a) :
    (max (b - w 0) 0) ^ 2 - (max (b - w 1) 0) ^ 2 <
      (max (a - w 0) 0) ^ 2 - (max (a - w 1) 0) ^ 2 := by
  set u := max b (w 0)
  have hbu : (max (b - w 0) 0) ^ 2 - (max (b - w 1) 0) ^ 2 =
      (max (u - w 0) 0) ^ 2 - (max (u - w 1) 0) ^ 2 := by
    rcases le_total b (w 0) with h | h
    · have hu : u = w 0 := max_eq_right h
      rw [hu, sub_self, max_self, max_eq_right (by linarith : b - w 0 ≤ 0),
        max_eq_right (by linarith : b - w 1 ≤ 0), max_eq_right (by linarith : w 0 - w 1 ≤ 0)]
    · rw [show u = b from max_eq_left h]
  rw [hbu]
  have hu_ge : w 0 ≤ u := le_max_right _ _
  have hua : u < a := max_lt hab ha
  have hd_eq (t : ℝ) : max (t - w 0) 0 - max (t - w 1) 0 = min (max (t - w 0) 0) (w 1 - w 0) := by
    rcases le_total t (w 0) with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero,
        min_eq_left (by linarith)]
    · rcases le_total t (w 1) with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
          min_eq_left (by linarith)]
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  have hd_le : max (u - w 0) 0 - max (u - w 1) 0 ≤ max (a - w 0) 0 - max (a - w 1) 0 := by
    rw [hd_eq u, hd_eq a]; exact min_le_min_right _ (max_le_max_right 0 (by linarith))
  have hd_a_pos : 0 < max (a - w 0) 0 - max (a - w 1) 0 := by
    rw [hd_eq a]; exact lt_min (lt_max_of_lt_left (by linarith)) (by linarith)
  have hs_lt : max (u - w 0) 0 + max (u - w 1) 0 < max (a - w 0) 0 + max (a - w 1) 0 :=
    add_lt_add_of_lt_of_le
      (by rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith)
      (max_le_max_right 0 (by linarith))
  have hs_nn : 0 ≤ max (u - w 0) 0 + max (u - w 1) 0 :=
    add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hmul := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd_le hs_nn)
    (mul_lt_mul_of_pos_left hs_lt hd_a_pos)
  linarith [show (max (u - w 0) 0 - max (u - w 1) 0) * (max (u - w 0) 0 + max (u - w 1) 0) =
      (max (u - w 0) 0) ^ 2 - (max (u - w 1) 0) ^ 2 by ring,
    show (max (a - w 0) 0 - max (a - w 1) 0) * (max (a - w 0) 0 + max (a - w 1) 0) =
      (max (a - w 0) 0) ^ 2 - (max (a - w 1) 0) ^ 2 by ring]

private lemma argmin_min_two_left {H : Type*} [NormedAddCommGroup H] {Φ₁ Φ₂ : H → ℝ} {p₁ p₂ : H}
    {M₁ M₂ : ℝ} (h₁ : ∀ y, M₁ + (2 : ℝ)⁻¹ * ‖y - p₁‖ ^ 2 ≤ Φ₁ y) (hv₁ : Φ₁ p₁ = M₁)
    (h₂ : ∀ y, M₂ + (2 : ℝ)⁻¹ * ‖y - p₂‖ ^ 2 ≤ Φ₂ y) (hle : M₁ ≤ M₂)
    (htie : M₁ = M₂ → p₁ = p₂) :
    {p : H | ∀ y, min (Φ₁ p) (Φ₂ p) ≤ min (Φ₁ y) (Φ₂ y)} = {p₁} := by
  ext p; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp y ↦ ?_⟩
  · have hm := (hp p₁).trans (min_le_left _ _)
    rw [hv₁] at hm
    rcases min_cases (Φ₁ p) (Φ₂ p) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hm
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith [h₁ p]) (sq_nonneg _))))
    · rw [hmin] at hm
      have heqM : M₁ = M₂ := le_antisymm hle (by linarith [h₂ p, sq_nonneg ‖p - p₂‖])
      rw [htie heqM]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith [h₂ p]) (sq_nonneg _))))
  · rw [hp]
    exact (min_le_left _ _).trans (hv₁ ▸ le_min
      (by linarith [h₁ y, sq_nonneg ‖y - p₁‖]) (by linarith [h₂ y, sq_nonneg ‖y - p₂‖]))

private lemma argmin_min_two_pair {H : Type*} [NormedAddCommGroup H] {Φ₁ Φ₂ : H → ℝ} {p₁ p₂ : H}
    {M : ℝ} (h₁ : ∀ y, M + (2 : ℝ)⁻¹ * ‖y - p₁‖ ^ 2 ≤ Φ₁ y) (hv₁ : Φ₁ p₁ = M)
    (h₂ : ∀ y, M + (2 : ℝ)⁻¹ * ‖y - p₂‖ ^ 2 ≤ Φ₂ y) (hv₂ : Φ₂ p₂ = M) :
    {p : H | ∀ y, min (Φ₁ p) (Φ₂ p) ≤ min (Φ₁ y) (Φ₂ y)} = {p₁, p₂} := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp y ↦ ?_⟩
  · have hm := (hp p₁).trans (min_le_left _ _)
    rw [hv₁] at hm
    rcases min_cases (Φ₁ p) (Φ₂ p) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · left; rw [hmin] at hm
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith [h₁ p]) (sq_nonneg _))))
    · right; rw [hmin] at hm
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith [h₂ p]) (sq_nonneg _))))
  · rcases hp with hp | hp <;> rw [hp]
    · exact (min_le_left _ _).trans (hv₁ ▸ le_min
        (by linarith [h₁ y, sq_nonneg ‖y - p₁‖]) (by linarith [h₂ y, sq_nonneg ‖y - p₂‖]))
    · exact (min_le_right _ _).trans (hv₂ ▸ le_min
        (by linarith [h₁ y, sq_nonneg ‖y - p₁‖]) (by linarith [h₂ y, sq_nonneg ‖y - p₂‖]))

private lemma rowlProxFormulaPos_zero_coord {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hy : y ∈ rowlProxFormulaPos w x) :
    (x 0 = 0 → y 0 = 0) ∧ (x 1 = 0 → y 1 = 0) := by
  rw [rowlProxFormulaPos_apply] at hy
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · split_ifs at hy with hgt heq
    · linarith
    · rcases hy with rfl | rfl <;>
        simp [h0, max_eq_right (by linarith : -w 0 ≤ 0), max_eq_right (by linarith : -w 1 ≤ 0)]
    · rw [Set.mem_singleton_iff.mp hy]; simp [h0, max_eq_right (by linarith : -w 1 ≤ 0)]
  · split_ifs at hy with hgt heq
    · rw [Set.mem_singleton_iff.mp hy]; simp [h1, max_eq_right (by linarith : -w 1 ≤ 0)]
    · have h0 : x 0 = 0 := heq.trans h1
      rcases hy with rfl | rfl <;>
        simp [h1, max_eq_right (by linarith : -w 0 ≤ 0), max_eq_right (by linarith : -w 1 ≤ 0)]
    · exfalso
      have h0 : x 0 = 0 := le_antisymm (by linarith [not_lt.mp hgt]) hx0
      exact heq (h0.trans h1.symm)

/-- **Exact proximity operator of the planar ROWL penalty**: for $0 \le w_1 < w_2$ and every
$\mathbf{x} \in \mathbb{R}^2$, $\mathbf{Prox}_{\Omega_{\mathbf{w}}}(\mathbf{x}) =
\mathrm{rowlProxFormula}\,\mathbf{w}\,\mathbf{x}$. -/
theorem proxSet_rowlPenalty_eq {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    proxSet (rowlPenalty w) x = rowlProxFormula w x := by
  have hw1 : 0 ≤ w 1 := hw0.trans hw.le
  have hpos : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ z 0 → 0 ≤ z 1 →
      proxSet (rowlPenalty w) z = rowlProxFormulaPos w z := fun z hz0 hz1 ↦ by
    set p₁ := vecPosPart (z - weightVec w)
    set p₂ := vecPosPart (z - weightSwap w)
    let Φ₁ (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
      (w 0 * |y 0| + (2 : ℝ)⁻¹ * (z 0 - y 0) ^ 2) + (w 1 * |y 1| + (2 : ℝ)⁻¹ * (z 1 - y 1) ^ 2)
    let Φ₂ (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
      (w 1 * |y 0| + (2 : ℝ)⁻¹ * (z 0 - y 0) ^ 2) + (w 0 * |y 1| + (2 : ℝ)⁻¹ * (z 1 - y 1) ^ 2)
    have hobj (y : EuclideanSpace ℝ (Fin 2)) :
        rowlPenaltyReal w y + (2 : ℝ)⁻¹ * ‖z - y‖ ^ 2 = min (Φ₁ y) (Φ₂ y) := by
      rw [rowlPenaltyReal_fin2_eq_min hw.le, norm_sq_fin2, ← min_add_add_right]
      simp only [PiLp.sub_apply, Φ₁, Φ₂]; congr 1 <;> ring
    have hΦ₁_min (y : EuclideanSpace ℝ (Fin 2)) :
        ((2 : ℝ)⁻¹ * ‖z‖ ^ 2 - (2 : ℝ)⁻¹ * ‖p₁‖ ^ 2) + (2 : ℝ)⁻¹ * ‖y - p₁‖ ^ 2 ≤ Φ₁ y := by
      have h0 := oneDim_abs_prox_strong_min hw0 hz0 (y 0)
      have h1 := oneDim_abs_prox_strong_min hw1 hz1 (y 1)
      rw [norm_sq_fin2 z, norm_sq_fin2 p₁, norm_sq_fin2 (y - p₁)]
      simp only [p₁, vecPosPart_apply, PiLp.sub_apply, weightVec_zero_apply, weightVec_one_apply,
        Φ₁]
      linarith
    have hΦ₂_min (y : EuclideanSpace ℝ (Fin 2)) :
        ((2 : ℝ)⁻¹ * ‖z‖ ^ 2 - (2 : ℝ)⁻¹ * ‖p₂‖ ^ 2) + (2 : ℝ)⁻¹ * ‖y - p₂‖ ^ 2 ≤ Φ₂ y := by
      have h0 := oneDim_abs_prox_strong_min hw1 hz0 (y 0)
      have h1 := oneDim_abs_prox_strong_min hw0 hz1 (y 1)
      rw [norm_sq_fin2 z, norm_sq_fin2 p₂, norm_sq_fin2 (y - p₂)]
      simp only [p₂, vecPosPart_apply, PiLp.sub_apply, weightSwap_zero_apply, weightSwap_one_apply,
        Φ₂]
      linarith
    have hΦ₁_val : Φ₁ p₁ = (2 : ℝ)⁻¹ * ‖z‖ ^ 2 - (2 : ℝ)⁻¹ * ‖p₁‖ ^ 2 := by
      dsimp only [Φ₁, p₁]; rw [norm_sq_fin2 z, norm_sq_fin2]
      have h0 := oneDim_abs_prox_min_val (w 0) (z 0)
      have h1 := oneDim_abs_prox_min_val (w 1) (z 1)
      simp only [vecPosPart_apply, PiLp.sub_apply, weightVec_zero_apply, weightVec_one_apply]
      linarith
    have hΦ₂_val : Φ₂ p₂ = (2 : ℝ)⁻¹ * ‖z‖ ^ 2 - (2 : ℝ)⁻¹ * ‖p₂‖ ^ 2 := by
      dsimp only [Φ₂, p₂]; rw [norm_sq_fin2 z, norm_sq_fin2]
      have h0 := oneDim_abs_prox_min_val (w 1) (z 0)
      have h1 := oneDim_abs_prox_min_val (w 0) (z 1)
      simp only [vecPosPart_apply, PiLp.sub_apply, weightSwap_zero_apply, weightSwap_one_apply]
      linarith
    have hprox_eq : proxSet (rowlPenalty w) z =
        {p | ∀ y, min (Φ₁ p) (Φ₂ p) ≤ min (Φ₁ y) (Φ₂ y)} := by
      ext p; rw [mem_proxSet_iff, Set.mem_ofPred_eq]
      refine forall_congr' fun y ↦ ?_
      rw [rowlPenalty_apply, rowlPenalty_apply, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, hobj p, hobj y]
    have hp_diff : ‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 =
        ((max (z 0 - w 0) 0) ^ 2 - (max (z 0 - w 1) 0) ^ 2) -
          ((max (z 1 - w 0) 0) ^ 2 - (max (z 1 - w 1) 0) ^ 2) := by
      rw [norm_sq_fin2 p₁, norm_sq_fin2 p₂]
      simp only [p₁, p₂, vecPosPart_apply, PiLp.sub_apply, weightVec_zero_apply,
        weightVec_one_apply, weightSwap_zero_apply, weightSwap_one_apply]; ring
    rw [hprox_eq, rowlProxFormulaPos_apply]
    split_ifs with hgt heq
    · refine argmin_min_two_left hΦ₁_min hΦ₁_val hΦ₂_min
        (by linarith [hp_diff, sq_posPart_diff_le_of_le hw hgt.le]) fun htie ↦ ?_
      rcases le_or_gt (z 0) (w 0) with hzw | hzw
      · have hp₁0 : p₁ = 0 := ext_fin2
          (by dsimp [p₁]; simp [max_eq_right (by linarith : z 0 - w 0 ≤ 0)])
          (by dsimp [p₁]; simp [max_eq_right (by linarith : z 1 - w 1 ≤ 0)])
        have hp₂0 : p₂ = 0 := ext_fin2
          (by dsimp [p₂]; simp [max_eq_right (by linarith : z 0 - w 1 ≤ 0)])
          (by dsimp [p₂]; simp [max_eq_right (by linarith : z 1 - w 0 ≤ 0)])
        exact hp₁0.trans hp₂0.symm
      · exfalso; linarith [hp_diff, sq_posPart_diff_lt_of_lt hw hgt hzw]
    · have heq_norm : (2 : ℝ)⁻¹ * ‖z‖ ^ 2 - (2 : ℝ)⁻¹ * ‖p₂‖ ^ 2 =
          (2 : ℝ)⁻¹ * ‖z‖ ^ 2 - (2 : ℝ)⁻¹ * ‖p₁‖ ^ 2 := by rw [heq] at hp_diff; linarith
      rw [heq_norm] at hΦ₂_min hΦ₂_val
      exact argmin_min_two_pair hΦ₁_min hΦ₁_val hΦ₂_min hΦ₂_val
    · have hlt : z 0 < z 1 := lt_of_le_of_ne (not_lt.mp hgt) heq
      simp_rw [min_comm (Φ₁ _) (Φ₂ _)]
      refine argmin_min_two_left hΦ₂_min hΦ₂_val hΦ₁_min
        (by linarith [hp_diff, sq_posPart_diff_le_of_le hw hlt.le]) fun htie ↦ ?_
      rcases le_or_gt (z 1) (w 0) with hzw | hzw
      · have hp₂0 : p₂ = 0 := ext_fin2
          (by dsimp [p₂]; simp [max_eq_right (by linarith : z 0 - w 1 ≤ 0)])
          (by dsimp [p₂]; simp [max_eq_right (by linarith : z 1 - w 0 ≤ 0)])
        have hp₁0 : p₁ = 0 := ext_fin2
          (by dsimp [p₁]; simp [max_eq_right (by linarith : z 0 - w 0 ≤ 0)])
          (by dsimp [p₁]; simp [max_eq_right (by linarith : z 1 - w 1 ≤ 0)])
        exact hp₂0.trans hp₁0.symm
      · exfalso; linarith [hp_diff, sq_posPart_diff_lt_of_lt hw hlt hzw]
  have hsym (p : EuclideanSpace ℝ (Fin 2)) :
      p ∈ proxSet (rowlPenalty w) x ↔
        hadamard (vecUnitSign x) p ∈ proxSet (rowlPenalty w) (vecAbs x) := by
    rw [mem_proxSet_iff, mem_proxSet_iff]
    have hnorm (q : EuclideanSpace ℝ (Fin 2)) :
        ‖vecAbs x - hadamard (vecUnitSign x) q‖ = ‖x - q‖ := by
      have hsub : vecAbs x - hadamard (vecUnitSign x) q = hadamard (vecUnitSign x) (x - q) := by
        refine ext_fin2 ?_ ?_ <;>
          simp only [PiLp.sub_apply, hadamard_apply, ← hadamard_vecUnitSign_self_arg x] <;> ring
      rw [hsub, norm_hadamard_vecUnitSign]
    refine ⟨fun hp y ↦ ?_, fun hp y ↦ ?_⟩
    · have hpy := hp (hadamard (vecUnitSign x) y)
      rw [rowlPenalty_apply, rowlPenalty_apply, rowlPenaltyReal_hadamard_vecUnitSign,
        ← hnorm (hadamard (vecUnitSign x) y), hadamard_vecUnitSign_self] at hpy
      rwa [rowlPenalty_apply, rowlPenalty_apply, rowlPenaltyReal_hadamard_vecUnitSign, hnorm p]
    · have hpy := hp (hadamard (vecUnitSign x) y)
      rwa [rowlPenalty_apply, rowlPenalty_apply, rowlPenaltyReal_hadamard_vecUnitSign w x p,
        rowlPenaltyReal_hadamard_vecUnitSign w x y, hnorm p, hnorm y] at hpy
  ext p; rw [hsym, hpos (vecAbs x) (abs_nonneg _) (abs_nonneg _), rowlProxFormula_apply]
  refine ⟨fun hp ↦ ⟨hadamard (vecUnitSign x) p, hp, ?_⟩, fun ⟨y, hy, hp⟩ ↦ ?_⟩
  · obtain ⟨hz0, hz1⟩ := rowlProxFormulaPos_zero_coord hw0 hw (abs_nonneg _) (abs_nonneg _) hp
    rw [← hadamard_vecUnitSign_eq_vecSign (fun h0 ↦ hz0 (by simp [h0]))
      (fun h1 ↦ hz1 (by simp [h1])), hadamard_vecUnitSign_self]
  · obtain ⟨hz0, hz1⟩ := rowlProxFormulaPos_zero_coord hw0 hw (abs_nonneg _) (abs_nonneg _) hy
    rw [← hp, ← hadamard_vecUnitSign_eq_vecSign (fun h0 ↦ hz0 (by simp [h0]))
      (fun h1 ↦ hz1 (by simp [h1])), hadamard_vecUnitSign_self]
    exact hy

end Papers.arxiv_2409_05316
