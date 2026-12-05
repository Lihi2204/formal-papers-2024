module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.ReducedPNModels

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# 2D Uniform Rectangular Partition, Basis Orthogonalities, and Hybrid State

Formalizes the 2D uniform rectangular mesh coordinates, reference basis orthogonalities, and
$\mathbb{Q}_1 / \mathbb{P}_0$ discrete hybrid state `Hybrid2DState` from Appendix B
(`appendix.tex:362-390`) of `arXiv:2404.10159v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2404_10159

/-- Canonical $(0, 0)$ mode index in `ReducedModeIdx N`. -/
def reducedZeroIdx (N : ℕ) : ReducedModeIdx N := ⟨(0, 0), le_rfl, Nat.zero_le N⟩

/-- Unfolding lemma for `reducedZeroIdx`. -/
lemma reducedZeroIdx_def (N : ℕ) :
    reducedZeroIdx N = ⟨(0, 0), le_rfl, Nat.zero_le N⟩ := by rfl

/-- Underlying `(ℓ, κ)` pair of `reducedZeroIdx N` is `(0, 0)`. -/
@[simp]
lemma reducedZeroIdx_fst (N : ℕ) : (reducedZeroIdx N).1 = (0, 0) := by rfl

/-- Characterization of equality with `reducedZeroIdx N`. -/
lemma eq_reducedZeroIdx_iff {N : ℕ} (p : ReducedModeIdx N) :
    p = reducedZeroIdx N ↔ p.1.1 = 0 ∧ p.1.2 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]

/-- The $(0, 0)$ entry of `reducedMatR N` applied to any mode vector is zero. -/
theorem reducedMatR_mulVec_zeroIdx (N : ℕ) (v : ReducedModeIdx N → ℝ) :
    (reducedMatR N).mulVec v (reducedZeroIdx N) = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-! ### Section 1: 2D Uniform Rectangular Partition and Moment Orthogonalities -/

section TwoDMeshAndBasis

/-- Uniform $x$-direction mesh step size $h_x = (b - a) / M_x$. -/
def hxStep (M_x : ℕ) (a b : ℝ) : ℝ := (b - a) / (M_x : ℝ)

/-- Unfolding lemma for `hxStep`. -/
lemma hxStep_def (M_x : ℕ) (a b : ℝ) : hxStep M_x a b = (b - a) / (M_x : ℝ) := by rfl

/-- Positivity of $h_x$ when $M_x > 0$ and $a < b$. -/
theorem hxStep_pos {M_x : ℕ} {a b : ℝ} (hM : 0 < M_x) (hab : a < b) : 0 < hxStep M_x a b := by
  rw [hxStep_def]; exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)

/-- Uniform $z$-direction mesh step size $h_z = (d - c) / M_z$. -/
def hzStep (M_z : ℕ) (c d : ℝ) : ℝ := (d - c) / (M_z : ℝ)

/-- Unfolding lemma for `hzStep`. -/
lemma hzStep_def (M_z : ℕ) (c d : ℝ) : hzStep M_z c d = (d - c) / (M_z : ℝ) := by rfl

/-- Positivity of $h_z$ when $M_z > 0$ and $c < d$. -/
theorem hzStep_pos {M_z : ℕ} {c d : ℝ} (hM : 0 < M_z) (hcd : c < d) : 0 < hzStep M_z c d := by
  rw [hzStep_def]; exact div_pos (sub_pos.mpr hcd) (Nat.cast_pos.mpr hM)

/-- Left $x$-endpoint $x_{i-1/2} = a + i h_x$ of interval $I_i$. -/
def xLeft2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) : ℝ := a + (i.1 : ℝ) * hxStep M_x a b

/-- Unfolding lemma for `xLeft2D`. -/
lemma xLeft2D_def (M_x : ℕ) (a b : ℝ) (i : Fin M_x) :
    xLeft2D M_x a b i = a + (i.1 : ℝ) * hxStep M_x a b := by rfl

/-- Right $x$-endpoint $x_{i+1/2} = a + (i + 1) h_x$ of interval $I_i$. -/
def xRight2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) : ℝ := a + ((i.1 : ℝ) + 1) * hxStep M_x a b

/-- Unfolding lemma for `xRight2D`. -/
lemma xRight2D_def (M_x : ℕ) (a b : ℝ) (i : Fin M_x) :
    xRight2D M_x a b i = a + ((i.1 : ℝ) + 1) * hxStep M_x a b := by rfl

/-- Midpoint $x_i = a + (i + 1/2) h_x$ of interval $I_i$. -/
def xCenter2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) : ℝ :=
  a + ((i.1 : ℝ) + 1 / 2) * hxStep M_x a b

/-- Unfolding lemma for `xCenter2D`. -/
lemma xCenter2D_def (M_x : ℕ) (a b : ℝ) (i : Fin M_x) :
    xCenter2D M_x a b i = a + ((i.1 : ℝ) + 1 / 2) * hxStep M_x a b := by rfl

/-- Length of interval $I_i$ equals $h_x$. -/
theorem xRight2D_sub_xLeft2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) :
    xRight2D M_x a b i - xLeft2D M_x a b i = hxStep M_x a b := by
  rw [xRight2D_def, xLeft2D_def]; ring

/-- Ordering $x_{i-1/2} \le x_{i+1/2}$ when $M_x > 0$ and $a < b$. -/
theorem xLeft2D_le_xRight2D {M_x : ℕ} {a b : ℝ} (hM : 0 < M_x) (hab : a < b) (i : Fin M_x) :
    xLeft2D M_x a b i ≤ xRight2D M_x a b i := by
  linarith [xRight2D_sub_xLeft2D M_x a b i, hxStep_pos hM hab]

/-- Bottom $z$-endpoint $z_{j-1/2} = c + j h_z$ of interval $J_j$. -/
def zLeft2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) : ℝ := c + (j.1 : ℝ) * hzStep M_z c d

/-- Unfolding lemma for `zLeft2D`. -/
lemma zLeft2D_def (M_z : ℕ) (c d : ℝ) (j : Fin M_z) :
    zLeft2D M_z c d j = c + (j.1 : ℝ) * hzStep M_z c d := by rfl

/-- Top $z$-endpoint $z_{j+1/2} = c + (j + 1) h_z$ of interval $J_j$. -/
def zRight2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) : ℝ := c + ((j.1 : ℝ) + 1) * hzStep M_z c d

/-- Unfolding lemma for `zRight2D`. -/
lemma zRight2D_def (M_z : ℕ) (c d : ℝ) (j : Fin M_z) :
    zRight2D M_z c d j = c + ((j.1 : ℝ) + 1) * hzStep M_z c d := by rfl

/-- Midpoint $z_j = c + (j + 1/2) h_z$ of interval $J_j$. -/
def zCenter2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) : ℝ :=
  c + ((j.1 : ℝ) + 1 / 2) * hzStep M_z c d

/-- Unfolding lemma for `zCenter2D`. -/
lemma zCenter2D_def (M_z : ℕ) (c d : ℝ) (j : Fin M_z) :
    zCenter2D M_z c d j = c + ((j.1 : ℝ) + 1 / 2) * hzStep M_z c d := by rfl

/-- Length of interval $J_j$ equals $h_z$. -/
theorem zRight2D_sub_zLeft2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) :
    zRight2D M_z c d j - zLeft2D M_z c d j = hzStep M_z c d := by
  rw [zRight2D_def, zLeft2D_def]; ring

/-- Ordering $z_{j-1/2} \le z_{j+1/2}$ when $M_z > 0$ and $c < d$. -/
theorem zLeft2D_le_zRight2D {M_z : ℕ} {c d : ℝ} (hM : 0 < M_z) (hcd : c < d) (j : Fin M_z) :
    zLeft2D M_z c d j ≤ zRight2D M_z c d j := by
  linarith [zRight2D_sub_zLeft2D M_z c d j, hzStep_pos hM hcd]

/-- Reference coordinate $\xi_i(x) = 2(x - x_i) / h_x$ on interval $I_i$. -/
def xi2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) (x : ℝ) : ℝ :=
  2 * (x - xCenter2D M_x a b i) / hxStep M_x a b

/-- Unfolding lemma for `xi2D`. -/
lemma xi2D_def (M_x : ℕ) (a b : ℝ) (i : Fin M_x) :
    xi2D M_x a b i = fun x ↦ 2 * (x - xCenter2D M_x a b i) / hxStep M_x a b := by rfl

/-- Evaluation formula for `xi2D`. -/
@[simp]
theorem xi2D_apply (M_x : ℕ) (a b : ℝ) (i : Fin M_x) (x : ℝ) :
    xi2D M_x a b i x = 2 * (x - xCenter2D M_x a b i) / hxStep M_x a b := by rfl

/-- Left boundary value $\xi_i(x_{i-1/2}) = -1$. -/
theorem xi2D_xLeft2D {M_x : ℕ} {a b : ℝ} (hM : 0 < M_x) (hab : a < b) (i : Fin M_x) :
    xi2D M_x a b i (xLeft2D M_x a b i) = -1 := by
  have hh : hxStep M_x a b ≠ 0 := (hxStep_pos hM hab).ne'
  rw [xi2D_apply, xLeft2D_def, xCenter2D_def]; field_simp [hh]; ring

/-- Right boundary value $\xi_i(x_{i+1/2}) = 1$. -/
theorem xi2D_xRight2D {M_x : ℕ} {a b : ℝ} (hM : 0 < M_x) (hab : a < b) (i : Fin M_x) :
    xi2D M_x a b i (xRight2D M_x a b i) = 1 := by
  have hh : hxStep M_x a b ≠ 0 := (hxStep_pos hM hab).ne'
  rw [xi2D_apply, xRight2D_def, xCenter2D_def]; field_simp [hh]; ring

/-- Exact derivative `HasDerivAt` of $\xi_i$ equal to $2 / h_x$. -/
theorem hasDerivAt_xi2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) (x : ℝ) :
    HasDerivAt (xi2D M_x a b i) (2 / hxStep M_x a b) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t - xCenter2D M_x a b i)) 2 x := by
    simpa using ((hasDerivAt_id x).sub_const (xCenter2D M_x a b i)).const_mul 2
  simpa [xi2D_def] using h1.div_const (hxStep M_x a b)

/-- Derivative $\partial_x \xi_i(x) = 2 / h_x$. -/
theorem deriv_xi2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) (x : ℝ) :
    deriv (xi2D M_x a b i) x = 2 / hxStep M_x a b :=
  (hasDerivAt_xi2D M_x a b i x).deriv

/-- Continuity of $\xi_i$. -/
@[fun_prop]
theorem continuous_xi2D (M_x : ℕ) (a b : ℝ) (i : Fin M_x) : Continuous (xi2D M_x a b i) := by
  rw [xi2D_def]; fun_prop

/-- Reference coordinate $\eta_j(z) = 2(z - z_j) / h_z$ on interval $J_j$. -/
def eta2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) (z : ℝ) : ℝ :=
  2 * (z - zCenter2D M_z c d j) / hzStep M_z c d

/-- Unfolding lemma for `eta2D`. -/
lemma eta2D_def (M_z : ℕ) (c d : ℝ) (j : Fin M_z) :
    eta2D M_z c d j = fun z ↦ 2 * (z - zCenter2D M_z c d j) / hzStep M_z c d := by rfl

/-- Evaluation formula for `eta2D`. -/
@[simp]
theorem eta2D_apply (M_z : ℕ) (c d : ℝ) (j : Fin M_z) (z : ℝ) :
    eta2D M_z c d j z = 2 * (z - zCenter2D M_z c d j) / hzStep M_z c d := by rfl

/-- Bottom boundary value $\eta_j(z_{j-1/2}) = -1$. -/
theorem eta2D_zLeft2D {M_z : ℕ} {c d : ℝ} (hM : 0 < M_z) (hcd : c < d) (j : Fin M_z) :
    eta2D M_z c d j (zLeft2D M_z c d j) = -1 := by
  have hh : hzStep M_z c d ≠ 0 := (hzStep_pos hM hcd).ne'
  rw [eta2D_apply, zLeft2D_def, zCenter2D_def]; field_simp [hh]; ring

/-- Top boundary value $\eta_j(z_{j+1/2}) = 1$. -/
theorem eta2D_zRight2D {M_z : ℕ} {c d : ℝ} (hM : 0 < M_z) (hcd : c < d) (j : Fin M_z) :
    eta2D M_z c d j (zRight2D M_z c d j) = 1 := by
  have hh : hzStep M_z c d ≠ 0 := (hzStep_pos hM hcd).ne'
  rw [eta2D_apply, zRight2D_def, zCenter2D_def]; field_simp [hh]; ring

/-- Exact derivative `HasDerivAt` of $\eta_j$ equal to $2 / h_z$. -/
theorem hasDerivAt_eta2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) (z : ℝ) :
    HasDerivAt (eta2D M_z c d j) (2 / hzStep M_z c d) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t - zCenter2D M_z c d j)) 2 z := by
    simpa using ((hasDerivAt_id z).sub_const (zCenter2D M_z c d j)).const_mul 2
  simpa [eta2D_def] using h1.div_const (hzStep M_z c d)

/-- Derivative $\partial_z \eta_j(z) = 2 / h_z$. -/
theorem deriv_eta2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) (z : ℝ) :
    deriv (eta2D M_z c d j) z = 2 / hzStep M_z c d :=
  (hasDerivAt_eta2D M_z c d j z).deriv

/-- Continuity of $\eta_j$. -/
@[fun_prop]
theorem continuous_eta2D (M_z : ℕ) (c d : ℝ) (j : Fin M_z) : Continuous (eta2D M_z c d j) := by
  rw [eta2D_def]; fun_prop

/-- Exact integral $\int_{I_i} 1\,\mathrm{d}x = h_x$. -/
theorem integral_one_I (M_x : ℕ) (a b : ℝ) (i : Fin M_x) :
    ∫ _x in xLeft2D M_x a b i..xRight2D M_x a b i, (1 : ℝ) = hxStep M_x a b := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, xRight2D_sub_xLeft2D]

/-- Exact integral $\int_{I_i} \xi_i(x)\,\mathrm{d}x = 0$. -/
theorem integral_xi2D_I {M_x : ℕ} {a b : ℝ} (hM : 0 < M_x) (hab : a < b) (i : Fin M_x) :
    ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i, xi2D M_x a b i x = 0 := by
  have hh : hxStep M_x a b ≠ 0 := (hxStep_pos hM hab).ne'
  have hF : ∀ x ∈ Set.uIcc (xLeft2D M_x a b i) (xRight2D M_x a b i),
      HasDerivAt (fun t ↦ (hxStep M_x a b / 4) * xi2D M_x a b i t ^ 2)
        (xi2D M_x a b i x) x := fun x _ ↦ by
    convert ((hasDerivAt_xi2D M_x a b i x).pow 2).const_mul (hxStep M_x a b / 4) using 1
    field_simp [hh]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_xi2D M_x a b i).intervalIntegrable _ _),
    xi2D_xRight2D hM hab, xi2D_xLeft2D hM hab]; ring

/-- Exact integral $\int_{I_i} \xi_i(x)^2\,\mathrm{d}x = h_x / 3$. -/
theorem integral_xi2D_sq_I {M_x : ℕ} {a b : ℝ} (hM : 0 < M_x) (hab : a < b) (i : Fin M_x) :
    ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i, xi2D M_x a b i x ^ 2 =
      hxStep M_x a b / 3 := by
  have hh : hxStep M_x a b ≠ 0 := (hxStep_pos hM hab).ne'
  have hG : ∀ x ∈ Set.uIcc (xLeft2D M_x a b i) (xRight2D M_x a b i),
      HasDerivAt (fun t ↦ (hxStep M_x a b / 6) * xi2D M_x a b i t ^ 3)
        (xi2D M_x a b i x ^ 2) x := fun x _ ↦ by
    convert ((hasDerivAt_xi2D M_x a b i x).pow 3).const_mul (hxStep M_x a b / 6) using 1
    field_simp [hh]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (((continuous_xi2D M_x a b i).pow 2).intervalIntegrable _ _),
    xi2D_xRight2D hM hab, xi2D_xLeft2D hM hab]; ring

/-- Exact integral $\int_{J_j} 1\,\mathrm{d}z = h_z$. -/
theorem integral_one_J (M_z : ℕ) (c d : ℝ) (j : Fin M_z) :
    ∫ _z in zLeft2D M_z c d j..zRight2D M_z c d j, (1 : ℝ) = hzStep M_z c d := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, zRight2D_sub_zLeft2D]

/-- Exact integral $\int_{J_j} \eta_j(z)\,\mathrm{d}z = 0$. -/
theorem integral_eta2D_J {M_z : ℕ} {c d : ℝ} (hM : 0 < M_z) (hcd : c < d) (j : Fin M_z) :
    ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, eta2D M_z c d j z = 0 := by
  have hh : hzStep M_z c d ≠ 0 := (hzStep_pos hM hcd).ne'
  have hF : ∀ z ∈ Set.uIcc (zLeft2D M_z c d j) (zRight2D M_z c d j),
      HasDerivAt (fun t ↦ (hzStep M_z c d / 4) * eta2D M_z c d j t ^ 2)
        (eta2D M_z c d j z) z := fun z _ ↦ by
    convert ((hasDerivAt_eta2D M_z c d j z).pow 2).const_mul (hzStep M_z c d / 4) using 1
    field_simp [hh]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_eta2D M_z c d j).intervalIntegrable _ _),
    eta2D_zRight2D hM hcd, eta2D_zLeft2D hM hcd]; ring

/-- Exact integral $\int_{J_j} \eta_j(z)^2\,\mathrm{d}z = h_z / 3$. -/
theorem integral_eta2D_sq_J {M_z : ℕ} {c d : ℝ} (hM : 0 < M_z) (hcd : c < d) (j : Fin M_z) :
    ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, eta2D M_z c d j z ^ 2 =
      hzStep M_z c d / 3 := by
  have hh : hzStep M_z c d ≠ 0 := (hzStep_pos hM hcd).ne'
  have hG : ∀ z ∈ Set.uIcc (zLeft2D M_z c d j) (zRight2D M_z c d j),
      HasDerivAt (fun t ↦ (hzStep M_z c d / 6) * eta2D M_z c d j t ^ 3)
        (eta2D M_z c d j z ^ 2) z := fun z _ ↦ by
    convert ((hasDerivAt_eta2D M_z c d j z).pow 3).const_mul (hzStep M_z c d / 6) using 1
    field_simp [hh]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (((continuous_eta2D M_z c d j).pow 2).intervalIntegrable _ _),
    eta2D_zRight2D hM hcd, eta2D_zLeft2D hM hcd]; ring

/-- Exact rectangular area integral
$\int_{I_i} \int_{J_j} 1\,\mathrm{d}z\,\mathrm{d}x = h_x h_z$. -/
theorem integral_one_K (M_x M_z : ℕ) (a b c d : ℝ) (i : Fin M_x) (j : Fin M_z) :
    (∫ _x in xLeft2D M_x a b i..xRight2D M_x a b i,
      ∫ _z in zLeft2D M_z c d j..zRight2D M_z c d j, (1 : ℝ)) =
      hxStep M_x a b * hzStep M_z c d := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
    zRight2D_sub_zLeft2D, xRight2D_sub_xLeft2D]

/-- Exact orthogonality $\int_{I_i} \int_{J_j} \xi_i(x)\,\mathrm{d}z\,\mathrm{d}x = 0$. -/
theorem integral_xi2D_K {M_x M_z : ℕ} {a b : ℝ} (hMx : 0 < M_x) (hab : a < b) (c d : ℝ)
    (i : Fin M_x) (j : Fin M_z) :
    (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
      ∫ _z in zLeft2D M_z c d j..zRight2D M_z c d j, xi2D M_x a b i x) = 0 := by
  have hinner (x : ℝ) :
      (∫ _z in zLeft2D M_z c d j..zRight2D M_z c d j, xi2D M_x a b i x) =
        hzStep M_z c d * xi2D M_x a b i x := by
    rw [intervalIntegral.integral_const, zRight2D_sub_zLeft2D, smul_eq_mul]
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_xi2D_I hMx hab, mul_zero]

/-- Exact orthogonality $\int_{I_i} \int_{J_j} \eta_j(z)\,\mathrm{d}z\,\mathrm{d}x = 0$. -/
theorem integral_eta2D_K {M_x M_z : ℕ} (a b : ℝ) {c d : ℝ} (hMz : 0 < M_z) (hcd : c < d)
    (i : Fin M_x) (j : Fin M_z) :
    (∫ _x in xLeft2D M_x a b i..xRight2D M_x a b i,
      ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, eta2D M_z c d j z) = 0 := by
  simp_rw [integral_eta2D_J hMz hcd, intervalIntegral.integral_zero]

/-- Exact cross-orthogonality
$\int_{I_i} \int_{J_j} \xi_i(x)\eta_j(z)\,\mathrm{d}z\,\mathrm{d}x = 0$. -/
theorem integral_xi2D_mul_eta2D_K {M_x M_z : ℕ} (a b : ℝ) {c d : ℝ} (hMz : 0 < M_z) (hcd : c < d)
    (i : Fin M_x) (j : Fin M_z) :
    (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
      ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, xi2D M_x a b i x * eta2D M_z c d j z) = 0 := by
  simp_rw [intervalIntegral.integral_const_mul, integral_eta2D_J hMz hcd, mul_zero,
    intervalIntegral.integral_zero]

/-- Exact squared norm
$\int_{I_i} \int_{J_j} \xi_i(x)^2\,\mathrm{d}z\,\mathrm{d}x = h_x h_z / 3$. -/
theorem integral_xi2D_sq_K {M_x M_z : ℕ} {a b : ℝ} (hMx : 0 < M_x) (hab : a < b) (c d : ℝ)
    (i : Fin M_x) (j : Fin M_z) :
    (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
      ∫ _z in zLeft2D M_z c d j..zRight2D M_z c d j, xi2D M_x a b i x ^ 2) =
      hxStep M_x a b * hzStep M_z c d / 3 := by
  have hinner (x : ℝ) :
      (∫ _z in zLeft2D M_z c d j..zRight2D M_z c d j, xi2D M_x a b i x ^ 2) =
        hzStep M_z c d * xi2D M_x a b i x ^ 2 := by
    rw [intervalIntegral.integral_const, zRight2D_sub_zLeft2D, smul_eq_mul]
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_xi2D_sq_I hMx hab]
  ring

/-- Exact squared norm
$\int_{I_i} \int_{J_j} \eta_j(z)^2\,\mathrm{d}z\,\mathrm{d}x = h_x h_z / 3$. -/
theorem integral_eta2D_sq_K {M_x M_z : ℕ} (a b : ℝ) {c d : ℝ} (hMz : 0 < M_z) (hcd : c < d)
    (i : Fin M_x) (j : Fin M_z) :
    (∫ _x in xLeft2D M_x a b i..xRight2D M_x a b i,
      ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, eta2D M_z c d j z ^ 2) =
      hxStep M_x a b * hzStep M_z c d / 3 := by
  simp_rw [integral_eta2D_sq_J hMz hcd, intervalIntegral.integral_const, smul_eq_mul,
    xRight2D_sub_xLeft2D]
  ring

/-- Exact squared norm
$\int_{I_i} \int_{J_j} (\xi_i(x)\eta_j(z))^2\,\mathrm{d}z\,\mathrm{d}x = h_x h_z / 9$. -/
theorem integral_xi2D_mul_eta2D_sq_K {M_x M_z : ℕ} {a b c d : ℝ}
    (hMx : 0 < M_x) (hab : a < b) (hMz : 0 < M_z) (hcd : c < d)
    (i : Fin M_x) (j : Fin M_z) :
    (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
      ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, (xi2D M_x a b i x * eta2D M_z c d j z) ^ 2) =
      hxStep M_x a b * hzStep M_z c d / 9 := by
  have hpow (x z : ℝ) : (xi2D M_x a b i x * eta2D M_z c d j z) ^ 2 =
      xi2D M_x a b i x ^ 2 * eta2D M_z c d j z ^ 2 := by ring
  have hinner (x : ℝ) :
      (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          (xi2D M_x a b i x * eta2D M_z c d j z) ^ 2) =
        (hzStep M_z c d / 3) * xi2D M_x a b i x ^ 2 := by
    simp_rw [hpow, intervalIntegral.integral_const_mul, integral_eta2D_sq_J hMz hcd]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_xi2D_sq_I hMx hab]; ring

end TwoDMeshAndBasis

/-! ### Section 2: 2D $\mathbb{Q}_1 / \mathbb{P}_0$ Hybrid State and Moment Recovery -/

section Hybrid2DStateAndEval

/-- Discrete 2D hybrid $\mathbb{Q}_1 \times \mathbb{P}_0^m$ state on $M_x \times M_z$ rectangular
cells with cell averages $\overline{\mathbf{u}}_{i,j}$ and $\ell = 0$ slopes
$\widehat{u}_{0,i,j}$, $\widecheck{u}_{0,i,j}$, $\widetilde{u}_{0,i,j}$. -/
@[ext]
structure Hybrid2DState (M_x M_z N : ℕ) where
  /-- Cell-average reduced $P_N$ moments $\overline{\mathbf{u}}_{i,j}$. -/
  uBar : Fin M_x → Fin M_z → ReducedModeIdx N → ℝ
  /-- Linear $x$-slope $\widehat{u}_{0,i,j}$ (coefficient of $\xi_i$) of the $(0,0)$ mode. -/
  uHat : Fin M_x → Fin M_z → ℝ
  /-- Linear $z$-slope $\widecheck{u}_{0,i,j}$ (coefficient of $\eta_j$) of the $(0,0)$ mode. -/
  uCheck : Fin M_x → Fin M_z → ℝ
  /-- Bilinear cross-slope $\widetilde{u}_{0,i,j}$ (coefficient of $\xi_i \eta_j$) of the $(0,0)$
  mode. -/
  uTilde : Fin M_x → Fin M_z → ℝ

/-- Zero element of `Hybrid2DState M_x M_z N`. -/
instance instZeroHybrid2DState {M_x M_z N : ℕ} : Zero (Hybrid2DState M_x M_z N) :=
  ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition on `Hybrid2DState M_x M_z N`. -/
instance instAddHybrid2DState {M_x M_z N : ℕ} : Add (Hybrid2DState M_x M_z N) :=
  ⟨fun u v ↦ ⟨u.uBar + v.uBar, u.uHat + v.uHat, u.uCheck + v.uCheck, u.uTilde + v.uTilde⟩⟩

/-- Scalar multiplication on `Hybrid2DState M_x M_z N`. -/
instance instSMulHybrid2DState {M_x M_z N : ℕ} : SMul ℝ (Hybrid2DState M_x M_z N) :=
  ⟨fun c u ↦ ⟨c • u.uBar, c • u.uHat, c • u.uCheck, c • u.uTilde⟩⟩

/-- `uBar` field of `0 : Hybrid2DState M_x M_z N` is zero. -/
@[simp] lemma uBar2D_zero {M_x M_z N : ℕ} : (0 : Hybrid2DState M_x M_z N).uBar = 0 := by rfl

/-- `uHat` field of `0 : Hybrid2DState M_x M_z N` is zero. -/
@[simp] lemma uHat2D_zero {M_x M_z N : ℕ} : (0 : Hybrid2DState M_x M_z N).uHat = 0 := by rfl

/-- `uCheck` field of `0 : Hybrid2DState M_x M_z N` is zero. -/
@[simp] lemma uCheck2D_zero {M_x M_z N : ℕ} : (0 : Hybrid2DState M_x M_z N).uCheck = 0 := by rfl

/-- `uTilde` field of `0 : Hybrid2DState M_x M_z N` is zero. -/
@[simp] lemma uTilde2D_zero {M_x M_z N : ℕ} : (0 : Hybrid2DState M_x M_z N).uTilde = 0 := by rfl

/-- `uBar` field of `u + v` equals `u.uBar + v.uBar`. -/
@[simp] lemma uBar2D_add {M_x M_z N : ℕ} (u v : Hybrid2DState M_x M_z N) :
    (u + v).uBar = u.uBar + v.uBar := by rfl

/-- `uHat` field of `u + v` equals `u.uHat + v.uHat`. -/
@[simp] lemma uHat2D_add {M_x M_z N : ℕ} (u v : Hybrid2DState M_x M_z N) :
    (u + v).uHat = u.uHat + v.uHat := by rfl

/-- `uCheck` field of `u + v` equals `u.uCheck + v.uCheck`. -/
@[simp] lemma uCheck2D_add {M_x M_z N : ℕ} (u v : Hybrid2DState M_x M_z N) :
    (u + v).uCheck = u.uCheck + v.uCheck := by rfl

/-- `uTilde` field of `u + v` equals `u.uTilde + v.uTilde`. -/
@[simp] lemma uTilde2D_add {M_x M_z N : ℕ} (u v : Hybrid2DState M_x M_z N) :
    (u + v).uTilde = u.uTilde + v.uTilde := by rfl

/-- `uBar` field of `c • u` equals `c • u.uBar`. -/
@[simp] lemma uBar2D_smul {M_x M_z N : ℕ} (c : ℝ) (u : Hybrid2DState M_x M_z N) :
    (c • u).uBar = c • u.uBar := by rfl

/-- `uHat` field of `c • u` equals `c • u.uHat`. -/
@[simp] lemma uHat2D_smul {M_x M_z N : ℕ} (c : ℝ) (u : Hybrid2DState M_x M_z N) :
    (c • u).uHat = c • u.uHat := by rfl

/-- `uCheck` field of `c • u` equals `c • u.uCheck`. -/
@[simp] lemma uCheck2D_smul {M_x M_z N : ℕ} (c : ℝ) (u : Hybrid2DState M_x M_z N) :
    (c • u).uCheck = c • u.uCheck := by rfl

/-- `uTilde` field of `c • u` equals `c • u.uTilde`. -/
@[simp] lemma uTilde2D_smul {M_x M_z N : ℕ} (c : ℝ) (u : Hybrid2DState M_x M_z N) :
    (c • u).uTilde = c • u.uTilde := by rfl

/-- Cellwise polynomial representation on $K_{i,j}$: $\mathbb{Q}_1$ bilinear in the $(0, 0)$
mode and $\mathbb{P}_0$ constant in every higher mode $p \ne (0, 0)$. -/
def evalCell2D {M_x M_z N : ℕ} (a b c d : ℝ) (u : Hybrid2DState M_x M_z N)
    (i : Fin M_x) (j : Fin M_z) (x z : ℝ) (p : ReducedModeIdx N) : ℝ :=
  u.uBar i j p +
    if p = reducedZeroIdx N then
      u.uHat i j * xi2D M_x a b i x +
      u.uCheck i j * eta2D M_z c d j z +
      u.uTilde i j * xi2D M_x a b i x * eta2D M_z c d j z
    else 0

/-- Unfolding lemma for `evalCell2D`. -/
lemma evalCell2D_def {M_x M_z N : ℕ} (a b c d : ℝ) (u : Hybrid2DState M_x M_z N)
    (i : Fin M_x) (j : Fin M_z) (x z : ℝ) (p : ReducedModeIdx N) :
    evalCell2D a b c d u i j x z p =
      u.uBar i j p +
        if p = reducedZeroIdx N then
          u.uHat i j * xi2D M_x a b i x +
          u.uCheck i j * eta2D M_z c d j z +
          u.uTilde i j * xi2D M_x a b i x * eta2D M_z c d j z
        else 0 := by rfl

/-- Evaluation formula for `evalCell2D`. -/
@[simp]
theorem evalCell2D_apply {M_x M_z N : ℕ} (a b c d : ℝ) (u : Hybrid2DState M_x M_z N)
    (i : Fin M_x) (j : Fin M_z) (x z : ℝ) (p : ReducedModeIdx N) :
    evalCell2D a b c d u i j x z p =
      u.uBar i j p +
        if p = reducedZeroIdx N then
          u.uHat i j * xi2D M_x a b i x +
          u.uCheck i j * eta2D M_z c d j z +
          u.uTilde i j * xi2D M_x a b i x * eta2D M_z c d j z
        else 0 := by rfl

/-- Continuity of `evalCell2D` in the $z$-coordinate. -/
@[fun_prop]
theorem continuous_evalCell2D_z {M_x M_z N : ℕ} (a b c d : ℝ) (u : Hybrid2DState M_x M_z N)
    (i : Fin M_x) (j : Fin M_z) (x : ℝ) (p : ReducedModeIdx N) :
    Continuous (fun z : ℝ ↦ evalCell2D a b c d u i j x z p) := by
  simp only [evalCell2D_apply]; split_ifs <;> fun_prop

/-- Continuity of `evalCell2D` in the $x$-coordinate. -/
@[fun_prop]
theorem continuous_evalCell2D_x {M_x M_z N : ℕ} (a b c d : ℝ) (u : Hybrid2DState M_x M_z N)
    (i : Fin M_x) (j : Fin M_z) (z : ℝ) (p : ReducedModeIdx N) :
    Continuous (fun x : ℝ ↦ evalCell2D a b c d u i j x z p) := by
  simp only [evalCell2D_apply]; split_ifs <;> fun_prop

/-- Interval integral of `A + B * xi2D` over cell $I_i$. -/
theorem integral_const_add_mul_xi {M_x : ℕ} {a b : ℝ} (hMx : 0 < M_x) (hab : a < b)
    (i : Fin M_x) (A B : ℝ) :
    ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i, A + B * xi2D M_x a b i x =
      hxStep M_x a b * A := by
  have h1 : IntervalIntegrable (fun _x : ℝ ↦ A) volume (xLeft2D M_x a b i) (xRight2D M_x a b i) :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ ↦ B * xi2D M_x a b i x) volume
      (xLeft2D M_x a b i) (xRight2D M_x a b i) :=
    (continuous_const.mul (continuous_xi2D M_x a b i)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_xi2D_I hMx hab, xRight2D_sub_xLeft2D, smul_eq_mul]
  ring

/-- Interval integral of `A + B * eta2D` over cell $J_j$. -/
theorem integral_const_add_mul_eta {M_z : ℕ} {c d : ℝ} (hMz : 0 < M_z) (hcd : c < d)
    (j : Fin M_z) (A B : ℝ) :
    ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, A + B * eta2D M_z c d j z =
      hzStep M_z c d * A := by
  have h1 : IntervalIntegrable (fun _z : ℝ ↦ A) volume (zLeft2D M_z c d j) (zRight2D M_z c d j) :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun z : ℝ ↦ B * eta2D M_z c d j z) volume
      (zLeft2D M_z c d j) (zRight2D M_z c d j) :=
    (continuous_const.mul (continuous_eta2D M_z c d j)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_eta2D_J hMz hcd,
    zRight2D_sub_zLeft2D, smul_eq_mul]
  ring

/-- Interval integral of `A * xi2D + B * xi2D ^ 2` over cell $I_i$. -/
theorem integral_xi_add_sq_xi {M_x : ℕ} {a b : ℝ} (hMx : 0 < M_x) (hab : a < b)
    (i : Fin M_x) (A B : ℝ) :
    ∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
        A * xi2D M_x a b i x + B * xi2D M_x a b i x ^ 2 =
      (hxStep M_x a b / 3) * B := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ A * xi2D M_x a b i x) volume
      (xLeft2D M_x a b i) (xRight2D M_x a b i) :=
    (continuous_const.mul (continuous_xi2D M_x a b i)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ ↦ B * xi2D M_x a b i x ^ 2) volume
      (xLeft2D M_x a b i) (xRight2D M_x a b i) :=
    (continuous_const.mul ((continuous_xi2D M_x a b i).pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_xi2D_I hMx hab, integral_xi2D_sq_I hMx hab]
  ring

/-- Interval integral of `A * eta2D + B * eta2D ^ 2` over cell $J_j$. -/
theorem integral_eta_add_sq_eta {M_z : ℕ} {c d : ℝ} (hMz : 0 < M_z) (hcd : c < d)
    (j : Fin M_z) (A B : ℝ) :
    ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
        A * eta2D M_z c d j z + B * eta2D M_z c d j z ^ 2 =
      (hzStep M_z c d / 3) * B := by
  have h1 : IntervalIntegrable (fun z : ℝ ↦ A * eta2D M_z c d j z) volume
      (zLeft2D M_z c d j) (zRight2D M_z c d j) :=
    (continuous_const.mul (continuous_eta2D M_z c d j)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun z : ℝ ↦ B * eta2D M_z c d j z ^ 2) volume
      (zLeft2D M_z c d j) (zRight2D M_z c d j) :=
    (continuous_const.mul ((continuous_eta2D M_z c d j).pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_eta2D_J hMz hcd, integral_eta2D_sq_J hMz hcd]
  ring

/-- Exact recovery of the cell average $\overline{u}_{p,i,j}$ by integrating `evalCell2D` over
$K_{i,j} = I_i \times J_j$. -/
theorem cellAvg_evalCell2D {M_x M_z N : ℕ} {a b c d : ℝ}
    (hMx : 0 < M_x) (hab : a < b) (hMz : 0 < M_z) (hcd : c < d)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) (p : ReducedModeIdx N) :
    (hxStep M_x a b * hzStep M_z c d)⁻¹ *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, evalCell2D a b c d u i j x z p) =
      u.uBar i j p := by
  have hhx : hxStep M_x a b ≠ 0 := (hxStep_pos hMx hab).ne'
  have hhz : hzStep M_z c d ≠ 0 := (hzStep_pos hMz hcd).ne'
  by_cases hp : p = reducedZeroIdx N
  · have hinner (x : ℝ) :
        (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j, evalCell2D a b c d u i j x z p) =
          hzStep M_z c d * (u.uBar i j p + u.uHat i j * xi2D M_x a b i x) := by
      have heq : (fun z : ℝ ↦ evalCell2D a b c d u i j x z p) =
          fun z : ℝ ↦ (u.uBar i j p + u.uHat i j * xi2D M_x a b i x) +
            (u.uCheck i j + u.uTilde i j * xi2D M_x a b i x) * eta2D M_z c d j z := by
        ext z; simp only [evalCell2D_apply, hp, ↓reduceIte]; ring
      rw [heq, integral_const_add_mul_eta hMz hcd]
    simp_rw [hinner, intervalIntegral.integral_const_mul, integral_const_add_mul_xi hMx hab]
    field_simp [hhx, hhz]
  · simp only [evalCell2D_apply, hp, ↓reduceIte, add_zero, intervalIntegral.integral_const,
      zRight2D_sub_zLeft2D, xRight2D_sub_xLeft2D, smul_eq_mul]
    field_simp [hhx, hhz]

/-- Exact recovery of the $x$-slope $\widehat{u}_{0,i,j}$ by integrating $\xi_i \cdot u^h_0$ over
$K_{i,j}$. -/
theorem cellHat_evalCell2D_zero {M_x M_z N : ℕ} {a b c d : ℝ}
    (hMx : 0 < M_x) (hab : a < b) (hMz : 0 < M_z) (hcd : c < d)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) :
    (3 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
            xi2D M_x a b i x * evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
      u.uHat i j := by
  have hhx : hxStep M_x a b ≠ 0 := (hxStep_pos hMx hab).ne'
  have hhz : hzStep M_z c d ≠ 0 := (hzStep_pos hMz hcd).ne'
  have hinner (x : ℝ) :
      (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          xi2D M_x a b i x * evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
        hzStep M_z c d *
          (u.uBar i j (reducedZeroIdx N) * xi2D M_x a b i x +
            u.uHat i j * xi2D M_x a b i x ^ 2) := by
    have heq : (fun z : ℝ ↦ xi2D M_x a b i x * evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
        fun z : ℝ ↦ (u.uBar i j (reducedZeroIdx N) * xi2D M_x a b i x +
            u.uHat i j * xi2D M_x a b i x ^ 2) +
          (u.uCheck i j * xi2D M_x a b i x + u.uTilde i j * xi2D M_x a b i x ^ 2) *
            eta2D M_z c d j z := by
      ext z; simp only [evalCell2D_apply, ↓reduceIte]; ring
    rw [heq, integral_const_add_mul_eta hMz hcd]
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_xi_add_sq_xi hMx hab]
  field_simp [hhx, hhz]

/-- Exact recovery of the $z$-slope $\widecheck{u}_{0,i,j}$ by integrating $\eta_j \cdot u^h_0$ over
$K_{i,j}$. -/
theorem cellCheck_evalCell2D_zero {M_x M_z N : ℕ} {a b c d : ℝ}
    (hMx : 0 < M_x) (hab : a < b) (hMz : 0 < M_z) (hcd : c < d)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) :
    (3 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
            eta2D M_z c d j z * evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
      u.uCheck i j := by
  have hhx : hxStep M_x a b ≠ 0 := (hxStep_pos hMx hab).ne'
  have hhz : hzStep M_z c d ≠ 0 := (hzStep_pos hMz hcd).ne'
  have hinner (x : ℝ) :
      (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          eta2D M_z c d j z * evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
        (hzStep M_z c d / 3) * (u.uCheck i j + u.uTilde i j * xi2D M_x a b i x) := by
    have heq : (fun z : ℝ ↦ eta2D M_z c d j z * evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
        fun z : ℝ ↦ (u.uBar i j (reducedZeroIdx N) + u.uHat i j * xi2D M_x a b i x) *
            eta2D M_z c d j z +
          (u.uCheck i j + u.uTilde i j * xi2D M_x a b i x) * eta2D M_z c d j z ^ 2 := by
      ext z; simp only [evalCell2D_apply, ↓reduceIte]; ring
    rw [heq, integral_eta_add_sq_eta hMz hcd]
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_const_add_mul_xi hMx hab]
  field_simp [hhx, hhz]

/-- Exact recovery of the cross-slope $\widetilde{u}_{0,i,j}$ by integrating
$(\xi_i \eta_j) \cdot u^h_0$ over $K_{i,j}$. -/
theorem cellTilde_evalCell2D_zero {M_x M_z N : ℕ} {a b c d : ℝ}
    (hMx : 0 < M_x) (hab : a < b) (hMz : 0 < M_z) (hcd : c < d)
    (u : Hybrid2DState M_x M_z N) (i : Fin M_x) (j : Fin M_z) :
    (9 / (hxStep M_x a b * hzStep M_z c d)) *
        (∫ x in xLeft2D M_x a b i..xRight2D M_x a b i,
          ∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
            (xi2D M_x a b i x * eta2D M_z c d j z) *
              evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
      u.uTilde i j := by
  have hhx : hxStep M_x a b ≠ 0 := (hxStep_pos hMx hab).ne'
  have hhz : hzStep M_z c d ≠ 0 := (hzStep_pos hMz hcd).ne'
  have hinner (x : ℝ) :
      (∫ z in zLeft2D M_z c d j..zRight2D M_z c d j,
          (xi2D M_x a b i x * eta2D M_z c d j z) *
            evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
        (hzStep M_z c d / 3) *
          (u.uCheck i j * xi2D M_x a b i x + u.uTilde i j * xi2D M_x a b i x ^ 2) := by
    have heq : (fun z : ℝ ↦ (xi2D M_x a b i x * eta2D M_z c d j z) *
            evalCell2D a b c d u i j x z (reducedZeroIdx N)) =
        fun z : ℝ ↦ (u.uBar i j (reducedZeroIdx N) * xi2D M_x a b i x +
            u.uHat i j * xi2D M_x a b i x ^ 2) * eta2D M_z c d j z +
          (u.uCheck i j * xi2D M_x a b i x + u.uTilde i j * xi2D M_x a b i x ^ 2) *
            eta2D M_z c d j z ^ 2 := by
      ext z; simp only [evalCell2D_apply, ↓reduceIte]; ring
    rw [heq, integral_eta_add_sq_eta hMz hcd]
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_xi_add_sq_xi hMx hab]
  field_simp [hhx, hhz]; ring

end Hybrid2DStateAndEval

end Papers.arxiv_2404_10159
