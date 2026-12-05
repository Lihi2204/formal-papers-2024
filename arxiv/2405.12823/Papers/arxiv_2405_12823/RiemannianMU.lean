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

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2405_12823.ChordalDistance

/-!
# Metric Retraction, Riemannian Multiplicative Update (RMU), and BCD Feasibility

This module formalizes the metric retraction onto the unit sphere (`metric_retraction`), the
element-wise sign decomposition of gradients, Proposition 2 (`prop:RMU_update`) proving
nonnegativity and manifold feasibility of the Riemannian Multiplicative Update (RMU), the
critical-point sign-balance characterization, and feasibility preservation of Block Coordinate
Descent (`alg:BCD`).

## Main declarations

* `Papers.«arxiv-2405.12823».metricRetraction`: metric retraction
  $\mathcal{R}_{\mathbf{x}}(\mathbf{v}) = (\mathbf{x} + \mathbf{v}) / \|\mathbf{x} + \mathbf{v}\|$
  (`metric_retraction`).
* `Papers.«arxiv-2405.12823».hasDerivAt_metricRetraction_curve`: curve tangent property
  $c(0) = \mathbf{x}$, $\|c(t)\| = 1$, and $c'(0) = \mathbf{v}$ for
  $c(t) = \mathcal{R}_{\mathbf{x}}(t\mathbf{v})$ with $\|\mathbf{x}\| = 1$ and
  $\langle \mathbf{x}, \mathbf{v} \rangle = 0$.
* `Papers.«arxiv-2405.12823».vecPosPart`, `Papers.«arxiv-2405.12823».vecNegPart`,
  `Papers.«arxiv-2405.12823».matPosPart`, `Papers.«arxiv-2405.12823».matNegPart`:
  element-wise positive and negative parts $\mathbf{g}^+ = \max(\mathbf{0}, \mathbf{g})$ and
  $\mathbf{g}^- = \max(\mathbf{0}, -\mathbf{g})$.
* `Papers.«arxiv-2405.12823».rmuUpdate`, `Papers.«arxiv-2405.12823».rmuUpdate_nonneg`,
  `Papers.«arxiv-2405.12823».rmuUpdate_mem_sphere`: Proposition 2 (`prop:RMU_update`) proving
  that RMU preserves nonnegativity and unit norm.
* `Papers.«arxiv-2405.12823».bcdStep`, `Papers.«arxiv-2405.12823».bcdIter`,
  `Papers.«arxiv-2405.12823».bcdIter_isEntrywiseNonneg`: Block Coordinate Descent iteration
  (`alg:BCD`) and global feasibility invariance.

## Source correspondence

* Algorithm 1 (`alg:BCD`, `main_final.tex`, lines 204–229)
* Equation `(metric_retraction)` (`main_final.tex`, lines 500–504)
* Proposition 2 (`prop:RMU_update`, `main_final.tex`, lines 581–624); the cancellation
  $(\mathbf{x}_k \oslash \mathbf{g}^+) \odot (\mathbf{g}^- - \mathbf{g}^+) =
  \mathbf{x}_k \odot \mathbf{g}^- \oslash \mathbf{g}^+ - \mathbf{x}_k$ requires $g^+_i > 0$
  whenever $x_{k,i} > 0$, which is made explicit as a hypothesis (and shown sharp in
  `rmu_cancellation_fails_of_zero_denom`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2405_12823

section MetricRetraction

/-- Metric retraction $\mathcal{R}_{\mathbf{x}}(\mathbf{v}) =
(\mathbf{x} + \mathbf{v}) / \|\mathbf{x} + \mathbf{v}\|$ onto the unit sphere
(`metric_retraction`). -/
def metricRetraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) : E :=
  (1 / ‖x + v‖) • (x + v)

theorem metricRetraction_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} (hxv : x + v ≠ 0) :
    ‖metricRetraction x v‖ = 1 := by
  rw [metricRetraction, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxv)

theorem metricRetraction_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) :
    metricRetraction x 0 = x := by
  simp [metricRetraction, hx]

/-- For a unit vector $\mathbf{x}$ and tangent vector $\mathbf{v}$ with
$\langle \mathbf{x}, \mathbf{v} \rangle = 0$, the retraction curve
$c(t) = \mathcal{R}_{\mathbf{x}}(t\mathbf{v})$ stays on the unit sphere for all $t \in \mathbb{R}$
and satisfies $c(0) = \mathbf{x}$ and $c'(0) = \mathbf{v}$. -/
theorem hasDerivAt_metricRetraction_curve {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x v : E} (hx : ‖x‖ = 1) (hxv : ⟪x, v⟫ = 0) :
    (∀ t : ℝ, ‖metricRetraction x (t • v)‖ = 1) ∧
      metricRetraction x ((0 : ℝ) • v) = x ∧
      HasDerivAt (fun t : ℝ ↦ metricRetraction x (t • v)) v 0 := by
  have hnorm_sq : ∀ t : ℝ, ‖x + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    rw [norm_add_sq_real, hx, real_inner_smul_right, hxv, mul_zero, norm_smul, Real.norm_eq_abs]
    ring_nf
    rw [sq_abs]
    ring
  have hpos : ∀ t : ℝ, 0 < ‖x + t • v‖ ^ 2 := by
    intro t
    rw [hnorm_sq t]
    positivity
  have hne : ∀ t : ℝ, x + t • v ≠ 0 := by
    intro t h0
    have h := hpos t
    rw [h0, norm_zero] at h
    norm_num at h
  refine ⟨fun t ↦ metricRetraction_norm_eq_one (hne t), ?_, ?_⟩
  · simpa using metricRetraction_zero hx
  · have hcurve : (fun t : ℝ ↦ metricRetraction x (t • v)) =
        fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • (x + t • v) := by
      ext t
      rw [metricRetraction, one_div, ← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
    rw [hcurve]
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖v‖ ^ 2) ((2 * 0) * ‖v‖ ^ 2) 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add (1 : ℝ))
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))
        (((2 * (0 : ℝ)) * ‖v‖ ^ 2) / (2 * Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2))) 0 :=
      hpoly.sqrt (by norm_num)
    have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹)
        (-(((2 * (0 : ℝ)) * ‖v‖ ^ 2) / (2 * Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2))) /
          (Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2)) ^ 2) 0 :=
      hsqrt.inv (by norm_num)
    have hvec : HasDerivAt (fun t : ℝ ↦ x + t • v) ((1 : ℝ) • v) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hprod := hinv.smul hvec
    convert hprod using 1
    simp

end MetricRetraction

section SignDecomposition

variable {ι m r : Type*}

/-- Element-wise positive part $\mathbf{g}^+ = \max(\mathbf{0}, \mathbf{g})$ of a vector. -/
def vecPosPart (g : ι → ℝ) : ι → ℝ :=
  fun i ↦ max 0 (g i)

/-- Element-wise negative part $\mathbf{g}^- = \max(\mathbf{0}, -\mathbf{g})$ of a vector. -/
def vecNegPart (g : ι → ℝ) : ι → ℝ :=
  fun i ↦ max 0 (-g i)

theorem vecPosPart_nonneg (g : ι → ℝ) (i : ι) : 0 ≤ vecPosPart g i :=
  le_max_left 0 (g i)

theorem vecNegPart_nonneg (g : ι → ℝ) (i : ι) : 0 ≤ vecNegPart g i :=
  le_max_left 0 (-g i)

theorem vecPosPart_sub_vecNegPart (g : ι → ℝ) : vecPosPart g - vecNegPart g = g := by
  ext i
  simp only [Pi.sub_apply, vecPosPart, vecNegPart]
  rcases le_total 0 (g i) with hi | hi
  · rw [max_eq_right hi, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left hi, max_eq_right (by linarith), zero_sub, neg_neg]

theorem vecPosPart_eq_vecNegPart_iff (g : ι → ℝ) : vecPosPart g = vecNegPart g ↔ g = 0 := by
  constructor
  · intro h
    rw [← vecPosPart_sub_vecNegPart g, h, sub_self]
  · rintro rfl
    ext i
    simp [vecPosPart, vecNegPart]

/-- Element-wise positive part $\mathbf{G}^+ = \max(\mathbf{0}, \mathbf{G})$ of a matrix. -/
def matPosPart (G : Matrix m r ℝ) : Matrix m r ℝ :=
  Matrix.of fun i j ↦ max 0 (G i j)

@[simp]
theorem matPosPart_apply (G : Matrix m r ℝ) (i : m) (j : r) :
    matPosPart G i j = max 0 (G i j) :=
  rfl

/-- Element-wise negative part $\mathbf{G}^- = \max(\mathbf{0}, -\mathbf{G})$ of a matrix. -/
def matNegPart (G : Matrix m r ℝ) : Matrix m r ℝ :=
  Matrix.of fun i j ↦ max 0 (-G i j)

theorem matPosPart_isEntrywiseNonneg (G : Matrix m r ℝ) : (matPosPart G).IsEntrywiseNonneg :=
  fun i j ↦ le_max_left 0 (G i j)

theorem matNegPart_isEntrywiseNonneg (G : Matrix m r ℝ) : (matNegPart G).IsEntrywiseNonneg :=
  fun i j ↦ le_max_left 0 (-G i j)

theorem matPosPart_sub_matNegPart (G : Matrix m r ℝ) : matPosPart G - matNegPart G = G := by
  ext i j
  simp only [Matrix.sub_apply, matPosPart, matNegPart, Matrix.of_apply]
  rcases le_total 0 (G i j) with hij | hij
  · rw [max_eq_right hij, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left hij, max_eq_right (by linarith), zero_sub, neg_neg]

theorem matPosPart_eq_matNegPart_iff (G : Matrix m r ℝ) :
    matPosPart G = matNegPart G ↔ G = 0 := by
  constructor
  · intro h
    rw [← matPosPart_sub_matNegPart G, h, sub_self]
  · rintro rfl
    ext i j
    simp [matPosPart, matNegPart]

end SignDecomposition

section RMUProposition

variable {ι : Type*} [Fintype ι]

/-- Element-wise multiplicative stepsize $\boldsymbol{\alpha} = \mathbf{x} \oslash \mathbf{g}^+$. -/
def rmuStepSize (x gPos : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i / gPos i

/-- Anti-parallel Riemannian gradient direction $\mathbf{v} = -(\mathbf{g}^+ - \mathbf{g}^-)$. -/
def rmuDirection (gPos gNeg : ι → ℝ) : ι → ℝ :=
  fun i ↦ -(gPos i - gNeg i)

/-- Unnormalized multiplicative ratio $\mathbf{x} \odot \mathbf{g}^- \oslash \mathbf{g}^+$. -/
def rmuMultiplicativeRatio (x gPos gNeg : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i * gNeg i / gPos i

omit [Fintype ι] in
@[simp]
theorem rmuMultiplicativeRatio_apply (x gPos gNeg : ι → ℝ) (i : ι) :
    rmuMultiplicativeRatio x gPos gNeg i = x i * gNeg i / gPos i :=
  rfl

/-- Riemannian Multiplicative Update (RMU):
$\mathbf{x}_{k+1} = \mathcal{R}_{\mathbf{x}_k}(\boldsymbol{\alpha} \odot (-\grad f(\mathbf{x}_k)))$
with $\boldsymbol{\alpha} = \mathbf{x}_k \oslash \grad^+ f(\mathbf{x}_k)$
(`prop:RMU_update`). -/
def rmuUpdate (x gPos gNeg : ι → ℝ) : EuclideanSpace ℝ ι :=
  metricRetraction (WithLp.toLp 2 x)
    (WithLp.toLp 2 (rmuStepSize x gPos * rmuDirection gPos gNeg))

omit [Fintype ι] in
/-- Exact cancellation identity in Proposition 2 (`prop:RMU_update`):
$\mathbf{x} + (\mathbf{x} \oslash \mathbf{g}^+) \odot (\mathbf{g}^- - \mathbf{g}^+) =
\mathbf{x} \odot \mathbf{g}^- \oslash \mathbf{g}^+$ whenever $x_i = 0$ or $g^+_i > 0$ at each
coordinate. -/
theorem rmu_cancellation {x gPos gNeg : ι → ℝ} (hpos : ∀ i, x i = 0 ∨ 0 < gPos i) :
    x + rmuStepSize x gPos * rmuDirection gPos gNeg = rmuMultiplicativeRatio x gPos gNeg := by
  ext i
  simp only [Pi.add_apply, Pi.mul_apply, rmuStepSize, rmuDirection, rmuMultiplicativeRatio]
  rcases hpos i with hxi | hgi
  · simp [hxi]
  · have hgi0 : gPos i ≠ 0 := ne_of_gt hgi
    field_simp [hgi0]
    ring

omit [Fintype ι] in
/-- Sharpness check for Proposition 2: if $x_i > 0$ and $g^+_i = 0$, the cancellation identity
fails at coordinate $i$. -/
theorem rmu_cancellation_fails_of_zero_denom {x gPos gNeg : ι → ℝ} {i : ι}
    (hxi : 0 < x i) (hgi : gPos i = 0) :
    (x + rmuStepSize x gPos * rmuDirection gPos gNeg) i ≠ rmuMultiplicativeRatio x gPos gNeg i := by
  simp only [Pi.add_apply, Pi.mul_apply, rmuStepSize, rmuDirection, rmuMultiplicativeRatio, hgi,
    div_zero, zero_mul, add_zero]
  exact ne_of_gt hxi

/-- Proposition 2 (`prop:RMU_update`, explicit normalized form):
$$\mathbf{x}_{k+1} = \frac{\mathbf{x}_k \odot \mathbf{g}^- \oslash \mathbf{g}^+}
{\|\mathbf{x}_k \odot \mathbf{g}^- \oslash \mathbf{g}^+\|_2}.$$ -/
theorem rmuUpdate_eq_retract_ratio {x gPos gNeg : ι → ℝ}
    (hpos : ∀ i, x i = 0 ∨ 0 < gPos i) :
    rmuUpdate x gPos gNeg =
      (1 / ‖WithLp.toLp 2 (rmuMultiplicativeRatio x gPos gNeg)‖) •
        WithLp.toLp 2 (rmuMultiplicativeRatio x gPos gNeg) := by
  have hsum : WithLp.toLp 2 x + WithLp.toLp 2 (rmuStepSize x gPos * rmuDirection gPos gNeg) =
      WithLp.toLp 2 (rmuMultiplicativeRatio x gPos gNeg) := by
    rw [← WithLp.toLp_add, rmu_cancellation hpos]
  rw [rmuUpdate, metricRetraction, hsum]

/-- Proposition 2 (`prop:RMU_update`, nonnegativity preservation): if $\mathbf{x}_k \ge \mathbf{0}$,
$\mathbf{g}^+ \ge \mathbf{0}$, $\mathbf{g}^- \ge \mathbf{0}$, and $x_{k,i} = 0 \lor g^+_i > 0$,
then $\mathbf{x}_{k+1} \ge \mathbf{0}$. -/
theorem rmuUpdate_nonneg {x gPos gNeg : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hgPos : ∀ i, 0 ≤ gPos i) (hgNeg : ∀ i, 0 ≤ gNeg i)
    (hpos : ∀ i, x i = 0 ∨ 0 < gPos i) (i : ι) :
    0 ≤ (rmuUpdate x gPos gNeg).ofLp i := by
  rw [rmuUpdate_eq_retract_ratio hpos]
  simp only [PiLp.smul_apply, smul_eq_mul, rmuMultiplicativeRatio]
  exact mul_nonneg (one_div_nonneg.mpr (norm_nonneg _))
    (div_nonneg (mul_nonneg (hx i) (hgNeg i)) (hgPos i))

/-- Proposition 2 (`prop:RMU_update`, manifold membership): when the multiplicative ratio is
nonzero, $\mathbf{x}_{k+1}$ lies on the unit sphere ($\|\mathbf{x}_{k+1}\|_2 = 1$). -/
theorem rmuUpdate_mem_sphere {x gPos gNeg : ι → ℝ}
    (hpos : ∀ i, x i = 0 ∨ 0 < gPos i)
    (hne : WithLp.toLp 2 (rmuMultiplicativeRatio x gPos gNeg) ≠ 0) :
    ‖rmuUpdate x gPos gNeg‖ = 1 := by
  have hsum : WithLp.toLp 2 x +
      WithLp.toLp 2 (rmuStepSize x gPos * rmuDirection gPos gNeg) ≠ 0 := by
    rw [← WithLp.toLp_add, rmu_cancellation hpos]
    exact hne
  exact metricRetraction_norm_eq_one hsum

/-- Interior critical-point stationarity: at a strictly positive unit vector $\mathbf{x}$ with
$\mathbf{g}^+ = \mathbf{g}^- > \mathbf{0}$ (equivalently $\grad f(\mathbf{x}) = \mathbf{0}$),
$\mathbf{x}$ is a fixed point of RMU. -/
theorem rmuUpdate_fixed_of_grad_eq_zero {x gPos gNeg : ι → ℝ}
    (hx1 : ‖WithLp.toLp 2 x‖ = 1) (hgPos : ∀ i, 0 < gPos i) (heq : gPos = gNeg) :
    rmuUpdate x gPos gNeg = WithLp.toLp 2 x := by
  have hpos : ∀ i, x i = 0 ∨ 0 < gPos i := fun i ↦ Or.inr (hgPos i)
  have hratio : rmuMultiplicativeRatio x gPos gNeg = x := by
    ext i
    simp only [rmuMultiplicativeRatio, ← heq]
    exact mul_div_cancel_right₀ (x i) (ne_of_gt (hgPos i))
  rw [rmuUpdate_eq_retract_ratio hpos, hratio, hx1, div_one, one_smul]

end RMUProposition

section AbstractBCD

variable {m n r : Type*}

/-- One Block Coordinate Descent (BCD) sweep (`alg:BCD`): update $\mathbf{H}$ given $\mathbf{W}$,
then update $\mathbf{W}$ given the new $\mathbf{H}$. -/
def bcdStep (updateH : Matrix m r ℝ → Matrix r n ℝ → Matrix r n ℝ)
    (updateW : Matrix m r ℝ → Matrix r n ℝ → Matrix m r ℝ)
    (state : Matrix m r ℝ × Matrix r n ℝ) : Matrix m r ℝ × Matrix r n ℝ :=
  let Hnext := updateH state.1 state.2
  let Wnext := updateW state.1 Hnext
  (Wnext, Hnext)

/-- $k$-step BCD trajectory starting from $(\mathbf{W}_0, \mathbf{H}_0)$. -/
def bcdIter (updateH : Matrix m r ℝ → Matrix r n ℝ → Matrix r n ℝ)
    (updateW : Matrix m r ℝ → Matrix r n ℝ → Matrix m r ℝ)
    (W₀ : Matrix m r ℝ) (H₀ : Matrix r n ℝ) : ℕ → Matrix m r ℝ × Matrix r n ℝ
  | 0 => (W₀, H₀)
  | k + 1 => bcdStep updateH updateW (bcdIter updateH updateW W₀ H₀ k)

/-- If both block updates preserve entrywise nonnegativity, then every BCD iterate
$(\mathbf{W}_k, \mathbf{H}_k)$ remains nonnegative. -/
theorem bcdIter_isEntrywiseNonneg
    {updateH : Matrix m r ℝ → Matrix r n ℝ → Matrix r n ℝ}
    {updateW : Matrix m r ℝ → Matrix r n ℝ → Matrix m r ℝ}
    (hH_pres : ∀ W H, W.IsEntrywiseNonneg → H.IsEntrywiseNonneg → (updateH W H).IsEntrywiseNonneg)
    (hW_pres : ∀ W H, W.IsEntrywiseNonneg → H.IsEntrywiseNonneg → (updateW W H).IsEntrywiseNonneg)
    {W₀ : Matrix m r ℝ} {H₀ : Matrix r n ℝ}
    (hW₀ : W₀.IsEntrywiseNonneg) (hH₀ : H₀.IsEntrywiseNonneg) (k : ℕ) :
    (bcdIter updateH updateW W₀ H₀ k).1.IsEntrywiseNonneg ∧
      (bcdIter updateH updateW W₀ H₀ k).2.IsEntrywiseNonneg := by
  induction k with
  | zero => exact ⟨hW₀, hH₀⟩
  | succ k ih =>
    rcases ih with ⟨hWk, hHk⟩
    have hHnext := hH_pres _ _ hWk hHk
    have hWnext := hW_pres _ _ hWk hHnext
    exact ⟨hWnext, hHnext⟩

end AbstractBCD

end Papers.arxiv_2405_12823
