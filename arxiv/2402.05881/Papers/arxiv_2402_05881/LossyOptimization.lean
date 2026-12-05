module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Golsa Ghiaasi, Bruno
   Clerckx, "Localized and Distributed Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Lossy Interconnections: Modeling and Optimization", arXiv:2402.05881 (v1),
   https://arxiv.org/abs/2402.05881v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2402_05881.Optimization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Order.Field

/-!
# Lossy BD-RIS Auxiliary-Matrix Optimization, Passivity, Recovery, and Lossless Limit

This module formalizes the auxiliary-variable reformulation, circle-semicircle locus, passivity
contraction, tunable-reactance recovery, and lossless limits of Section VI-B
(`\label{sec:optimization}`, `\eqref{eq:Anm}`–`\eqref{eq:p3-lossy-c}`) of Nerini, Ghiaasi, and
Clerckx (`arXiv:2402.05881v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05881.auxiliaryOffDiagAdmittance`,
  `Papers.arxiv_2402_05881.exists_auxiliary_im_eq`,
  `Papers.arxiv_2402_05881.auxiliaryBranchAdmittance`,
  `Papers.arxiv_2402_05881.auxiliaryAdmittance`,
  `Papers.arxiv_2402_05881.auxiliaryOffDiagAdmittance_circle`,
  `Papers.arxiv_2402_05881.auxiliaryOffDiagAdmittance_bounds`: auxiliary off-diagonal and
  matrix-valued admittance parameterizations (supporting arbitrary branch radii $r_{n,m}$ and
  sparse/tree topologies via $A_{n,m} = 0$), imaginary-interval surjectivity onto $(-r, r)$, and
  circle-semicircle locus bounds.
- `Papers.arxiv_2402_05881.auxiliaryBranchAdmittance_re_posSemidef`,
  `Papers.arxiv_2402_05881.auxiliaryAdmittance_re_posSemidef`,
  `Papers.arxiv_2402_05881.norm_scatteringOfAdmittance_auxiliaryBranch_mulVec_le`,
  `Papers.arxiv_2402_05881.norm_scatteringOfAdmittance_auxiliary_mulVec_le`: passivity
  ($\Re\{\mathbf{Y}(\mathbf{A})\} \succeq 0$) and scattering-matrix contraction.
- `Papers.arxiv_2402_05881.recoveredLossyInterReactance`,
  `Papers.arxiv_2402_05881.recoveredLossyBranchShuntReactance`,
  `Papers.arxiv_2402_05881.recoveredLossyShuntReactance`,
  `Papers.arxiv_2402_05881.modelAOffDiagAdmittance_recoveredLossyInterReactance`,
  `Papers.arxiv_2402_05881.modelADiagAdmittance_recoveredLossyBranchShuntReactance`,
  `Papers.arxiv_2402_05881.modelATopologyAdmittance_recoveredLossy`,
  `Papers.arxiv_2402_05881.modelATopologyAdmittance_recoveredLossy_with_open_shunts`: exact
  off-diagonal, diagonal, and full $N \times N$ topology-aware reactance recovery (with nonzero
  shunt-susceptance guards and open-circuit shunt support).
- `Papers.arxiv_2402_05881.tendsto_auxiliaryOffDiagAdmittance_atTop`,
  `Papers.arxiv_2402_05881.tendsto_auxiliaryBranchAdmittance_nhdsWithin`,
  `Papers.arxiv_2402_05881.tendsto_auxiliaryAdmittance_atTop`: lossless limits ($r \to +\infty$
  and physical $\alpha \to 0^+$) recovering the purely imaginary susceptance $\mathbf{Y} = j
  \mathbf{A}$.

## Source correspondence

- `main.tex` (`arXiv:2402.05881v1`):
  - Section VI-B lossy reformulation (`\eqref{eq:Anm}`–`\eqref{eq:p3-lossy-c}`):
    `auxiliaryOffDiagAdmittance`, `exists_auxiliary_im_eq`, `auxiliaryBranchAdmittance`,
    `auxiliaryAdmittance`, `auxiliaryOffDiagAdmittance_circle`, `auxiliaryOffDiagAdmittance_bounds`,
    `auxiliaryBranchAdmittance_re_posSemidef`, `auxiliaryAdmittance_re_posSemidef`,
    `norm_scatteringOfAdmittance_auxiliaryBranch_mulVec_le`,
    `norm_scatteringOfAdmittance_auxiliary_mulVec_le`, `recoveredLossyInterReactance`,
    `recoveredLossyBranchShuntReactance`, `recoveredLossyShuntReactance`,
    `modelAOffDiagAdmittance_recoveredLossyInterReactance`,
    `modelADiagAdmittance_recoveredLossyBranchShuntReactance`,
    `modelADiagAdmittance_recoveredLossyShuntReactance`,
    `modelATopologyAdmittance_recoveredLossy`,
    `modelATopologyAdmittance_recoveredLossy_with_open_shunts`,
    `tendsto_auxiliaryOffDiagAdmittance_atTop`, `tendsto_auxiliaryBranchAdmittance_nhdsWithin`,
    `tendsto_auxiliaryAdmittance_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_05881

open Complex Matrix
open scoped ComplexConjugate

private lemma one_div_I_mul_real (s : ℝ) :
    (1 : ℂ) / (I * (s : ℂ)) = I * ((-1 / s : ℝ) : ℂ) := by
  by_cases hs : s = 0
  · simp [hs]
  · have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    push_cast; field_simp [hsc]; rw [Complex.I_sq]; ring

private lemma neg_one_div_neg_one_div_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    -1 / (-1 / s) = s := by
  field_simp [hs]

private lemma neg_one_zpow_cast (k : ℤ) : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_zpow]

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num)]; exact Even.neg_one_zpow ⟨k, rfl⟩

private lemma abs_neg_one_zpow (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rcases Int.even_or_odd k with h | h <;> simp [h.neg_one_zpow]

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

private lemma sum_erase_swap {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, f m n =
      ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, f n m := by
  have hrew : ∀ (h : Fin N → Fin N → ℝ) (m : Fin N),
      ∑ n ∈ Finset.univ.erase m, h m n = ∑ n : Fin N, if m = n then 0 else h m n := fun h m ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun n ↦ if m = n then 0 else h m n)
      (Finset.mem_univ m)]
    simp only [ite_true, zero_add]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_erase.mp hn).1.symm]
  simp_rw [hrew f]; rw [Finset.sum_comm]; simp_rw [hrew (fun m n ↦ f n m)]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : m = n <;> simp [h, Ne.symm]

private lemma r_sq_mul_sqrt_sq_sub_one (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * (Real.sqrt (a ^ 2 / r ^ 2 + 1) ^ 2 - 1) = a ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]; field_simp [hr]; ring

/-! ### Auxiliary-Variable Lossy Reformulation, Passivity, Recovery, and Lossless Limit -/

/-- Auxiliary off-diagonal admittance formula:
$[\mathbf{Y}]_{n,m} = (-1)^{K_{n,m}}\left(\frac{r}{\sqrt{a^2/r^2 + 1}} - r\right)
+ j \frac{a}{\sqrt{a^2/r^2 + 1}}$. -/
@[expose] def auxiliaryOffDiagAdmittance (a r : ℝ) (K_nm : ℤ) : ℂ :=
  ((-1 : ℂ) ^ K_nm) * (((r / Real.sqrt (a ^ 2 / r ^ 2 + 1) - r : ℝ) : ℂ)) +
    I * ((a / Real.sqrt (a ^ 2 / r ^ 2 + 1) : ℝ) : ℂ)

@[simp]
theorem auxiliaryOffDiagAdmittance_re (a r : ℝ) (K_nm : ℤ) :
    (auxiliaryOffDiagAdmittance a r K_nm).re =
      (-1 : ℝ) ^ K_nm * (r / Real.sqrt (a ^ 2 / r ^ 2 + 1) - r) := by
  rw [auxiliaryOffDiagAdmittance, neg_one_zpow_cast]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp]
theorem auxiliaryOffDiagAdmittance_im (a r : ℝ) (K_nm : ℤ) :
    (auxiliaryOffDiagAdmittance a r K_nm).im = a / Real.sqrt (a ^ 2 / r ^ 2 + 1) := by
  rw [auxiliaryOffDiagAdmittance, neg_one_zpow_cast]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, one_mul]

/-- Zero auxiliary variable maps to zero admittance: `auxiliaryOffDiagAdmittance 0 r K = 0`. -/
@[simp]
theorem auxiliaryOffDiagAdmittance_zero (r : ℝ) (K_nm : ℤ) :
    auxiliaryOffDiagAdmittance 0 r K_nm = 0 := by
  apply Complex.ext <;> simp

/-- Surjectivity of `auxiliaryOffDiagAdmittance` onto imaginary parts in the open interval
$(-r, r)$ for $r > 0$. -/
theorem exists_auxiliary_im_eq {r y_im : ℝ} (hr : 0 < r) (hy : |y_im| < r) (K_nm : ℤ) :
    ∃ a : ℝ, (auxiliaryOffDiagAdmittance a r K_nm).im = y_im := by
  have hy_sq : y_im ^ 2 < r ^ 2 := by
    rw [← sq_abs y_im, ← sq_abs r, abs_of_pos hr]
    exact pow_lt_pow_left₀ hy (abs_nonneg y_im) two_ne_zero
  have hden_pos : 0 < 1 - y_im ^ 2 / r ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hr)]; exact hy_sq
  let d : ℝ := Real.sqrt (1 - y_im ^ 2 / r ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hden_pos
  have hd_sq : d ^ 2 = 1 - y_im ^ 2 / r ^ 2 := Real.sq_sqrt hden_pos.le
  refine ⟨y_im / d, ?_⟩
  rw [auxiliaryOffDiagAdmittance_im]
  have hrad : (y_im / d) ^ 2 / r ^ 2 + 1 = 1 / d ^ 2 := by
    field_simp [hd_pos.ne', hr.ne']
    have hmul : y_im ^ 2 + r ^ 2 * d ^ 2 = r ^ 2 := by
      rw [hd_sq]; field_simp [hr.ne']; ring
    linarith
  rw [hrad, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hd_pos.le]
  field_simp [hd_pos.ne']

/-- Per-branch auxiliary admittance matrix $\mathbf{Y}(\mathbf{A})$ supporting branch-dependent
circle radii $r_{n,m}$ (e.g. $r_{n,m} = \frac{1}{2 Z_0 \sinh(\alpha \ell_{n,m})}$) and arbitrary
sparse/tree topologies via $A_{n,m} = 0$. -/
@[expose] def auxiliaryBranchAdmittance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → Fin N → ℝ) (α : ℝ) (ℓ : Fin N → Fin N → ℝ) (K : Fin N → Fin N → ℤ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then
      ((∑ k ∈ Finset.univ.erase m, Real.cosh (α * ℓ k m) *
          |(auxiliaryOffDiagAdmittance (A k m) (r k m) (K k m)).re| : ℝ) : ℂ) +
        I * (A m m : ℂ)
    else auxiliaryOffDiagAdmittance (A n m) (r n m) (K n m)

/-- Uniform-radius specialization of `auxiliaryBranchAdmittance`. -/
@[expose] def auxiliaryAdmittance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r α : ℝ)
    (ℓ : Fin N → Fin N → ℝ) (K : Fin N → Fin N → ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  auxiliaryBranchAdmittance A (fun _ _ ↦ r) α ℓ K

/-- Symmetry of `auxiliaryBranchAdmittance` for symmetric $\mathbf{A}$, $r$, and $K$. -/
theorem auxiliaryBranchAdmittance_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {r : Fin N → Fin N → ℝ} (hr : ∀ n m, r n m = r m n) (α : ℝ) (ℓ : Fin N → Fin N → ℝ)
    (K : Fin N → Fin N → ℤ) (hK : ∀ n m, K n m = K m n) :
    (auxiliaryBranchAdmittance A r α ℓ K).IsSymm := by
  ext n m; by_cases hnm : n = m
  · subst hnm; rfl
  · simp [auxiliaryBranchAdmittance, hnm, Ne.symm hnm, hA.apply n m, hr n m, hK n m]

/-- Symmetry of $\mathbf{Y}(\mathbf{A})$ for symmetric $\mathbf{A}$ and $K$. -/
theorem auxiliaryAdmittance_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (r α : ℝ) (ℓ : Fin N → Fin N → ℝ) (K : Fin N → Fin N → ℤ) (hK : ∀ n m, K n m = K m n) :
    (auxiliaryAdmittance A r α ℓ K).IsSymm :=
  auxiliaryBranchAdmittance_isSymm hA (fun _ _ ↦ rfl) α ℓ K hK

/-- Circle locus of `auxiliaryOffDiagAdmittance` on the Model A circle of radius $r$ centered at
$(-(-1)^{K_{n,m}} r, 0)$. -/
theorem auxiliaryOffDiagAdmittance_circle (a : ℝ) {r : ℝ} (hr : r ≠ 0) (K_nm : ℤ) :
    let y := auxiliaryOffDiagAdmittance a r K_nm
    let c := -((-1 : ℝ) ^ K_nm) * r
    (y.re - c) ^ 2 + y.im ^ 2 = r ^ 2 := by
  intro y c; set s := Real.sqrt (a ^ 2 / r ^ 2 + 1)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show y.re - c = (-1 : ℝ) ^ K_nm * (r / s) by
    simp only [y, c, auxiliaryOffDiagAdmittance_re, s]; ring,
    show y.im = a / s by simp [y, s], mul_pow, sq, neg_one_zpow_mul_self, one_mul,
    div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
  field_simp [hr, hs_ne]; ring

/-- Semicircle and interval bounds of `auxiliaryOffDiagAdmittance` for $r > 0$. -/
theorem auxiliaryOffDiagAdmittance_bounds (a : ℝ) {r : ℝ} (hr : 0 < r) (K_nm : ℤ) :
    let y := auxiliaryOffDiagAdmittance a r K_nm
    |y.im| < r ∧ |y.re| < r ∧ (Even K_nm → y.re ≤ 0) ∧ (Odd K_nm → 0 ≤ y.re) := by
  intro y; set s := Real.sqrt (a ^ 2 / r ^ 2 + 1)
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs_ge1
  have him_sq : y.im ^ 2 < r ^ 2 := by
    rw [show y.im = a / s by simp [y, s], div_pow, Real.sq_sqrt (by positivity),
      div_lt_iff₀ (show 0 < a ^ 2 / r ^ 2 + 1 by positivity)]
    have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    calc a ^ 2 = r ^ 2 * (a ^ 2 / r ^ 2) := by field_simp [hr2]
      _ < r ^ 2 * (a ^ 2 / r ^ 2 + 1) := by nlinarith [sq_pos_of_pos hr]
  have him : |y.im| < r := by rw [← sq_abs y.im] at him_sq; nlinarith [abs_nonneg y.im]
  have hre_nonpos : r / s - r ≤ 0 := by linarith [div_le_self hr.le hs_ge1]
  have hre_pos : 0 < r / s := div_pos hr hs_pos
  have hre_eq : y.re = (-1 : ℝ) ^ K_nm * (r / s - r) := by simp [y, s]
  have hre_lt : |y.re| < r := by
    rw [hre_eq, abs_mul, abs_neg_one_zpow, one_mul, abs_of_nonpos hre_nonpos]; linarith
  refine ⟨him, hre_lt,
    fun he ↦ by rw [hre_eq, he.neg_one_zpow, one_mul]; exact hre_nonpos,
    fun ho ↦ by rw [hre_eq, ho.neg_one_zpow]; linarith⟩

/-- Passivity of `auxiliaryBranchAdmittance`: $\Re\{\mathbf{Y}(\mathbf{A})\} \succeq 0$ for
arbitrary symmetric branch radii $r_{n,m}$. -/
theorem auxiliaryBranchAdmittance_re_posSemidef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {r : Fin N → Fin N → ℝ} (hr : ∀ n m, r n m = r m n) (α : ℝ)
    {ℓ : Fin N → Fin N → ℝ} (hℓ : ∀ n m, ℓ n m = ℓ m n)
    {K : Fin N → Fin N → ℤ} (hK : ∀ n m, K n m = K m n) :
    ((auxiliaryBranchAdmittance A r α ℓ K).map Complex.re).PosSemidef := by
  let G := (auxiliaryBranchAdmittance A r α ℓ K).map Complex.re
  have hG_symm : G.IsSymm := by
    ext n m; simp [G, (auxiliaryBranchAdmittance_isSymm hA hr α ℓ K hK).apply n m]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hG_symm) fun x ↦ ?_
  rw [star_trivial]
  have hG_diag : ∀ m : Fin N, G m m = ∑ n ∈ Finset.univ.erase m,
      Real.cosh (α * ℓ n m) * |G n m| := fun m ↦ by
    simp only [G, Matrix.map_apply, auxiliaryBranchAdmittance, Matrix.of_apply, ite_true,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_erase.mp hn).1]
  have hsplit : x ⬝ᵥ (G *ᵥ x) = ∑ m : Fin N, G m m * x m ^ 2 +
      ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, G n m * x m * x n := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun n ↦ x m * (G m n * x n)) (Finset.mem_univ m)]
    congr 1; exacts [by ring, Finset.sum_congr rfl fun n _ ↦ by rw [hG_symm.apply m n]; ring]
  have h2 : ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, Real.cosh (α * ℓ n m) * |G n m| * x n ^ 2 =
      ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, Real.cosh (α * ℓ n m) * |G n m| * x m ^ 2 := by
    rw [sum_erase_swap]; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [hℓ n m, hG_symm.apply n m]
  have hquad : 2 * (x ⬝ᵥ (G *ᵥ x)) = ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m,
      (Real.cosh (α * ℓ n m) * |G n m| * (x m ^ 2 + x n ^ 2) + 2 * G n m * x m * x n) := by
    rw [hsplit, mul_add, two_mul, Finset.sum_congr rfl fun m _ ↦ by rw [hG_diag m, Finset.sum_mul]]
    conv_lhs => arg 1; arg 2; rw [← h2]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hsum_nonneg : 0 ≤ 2 * (x ⬝ᵥ (G *ᵥ x)) := by
    rw [hquad]; refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ ?_
    have h1 : |G n m| * (x m ^ 2 + x n ^ 2) ≤
        Real.cosh (α * ℓ n m) * |G n m| * (x m ^ 2 + x n ^ 2) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_cosh _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have habs : |2 * G n m * x m * x n| = 2 * |G n m| * |x m| * |x n| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : 0 ≤ |G n m| * (|x m| - |x n|) ^ 2 := by positivity
    have hid : |G n m| * (|x m| - |x n|) ^ 2 =
        |G n m| * (x m ^ 2 + x n ^ 2) - 2 * |G n m| * |x m| * |x n| := by
      rw [← sq_abs (x m), ← sq_abs (x n)]; ring
    linarith [neg_abs_le (2 * G n m * x m * x n)]
  linarith

/-- Passivity of uniform-radius $\mathbf{Y}(\mathbf{A})$: $\Re\{\mathbf{Y}(\mathbf{A})\} \succeq
0$. -/
theorem auxiliaryAdmittance_re_posSemidef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (r α : ℝ) {ℓ : Fin N → Fin N → ℝ} (hℓ : ∀ n m, ℓ n m = ℓ m n)
    {K : Fin N → Fin N → ℤ} (hK : ∀ n m, K n m = K m n) :
    ((auxiliaryAdmittance A r α ℓ K).map Complex.re).PosSemidef :=
  auxiliaryBranchAdmittance_re_posSemidef hA (fun _ _ ↦ rfl) α hℓ hK

/-- Passivity contraction for the scattering matrix of `auxiliaryBranchAdmittance`. -/
theorem norm_scatteringOfAdmittance_auxiliaryBranch_mulVec_le {N : ℕ} {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) {r : Fin N → Fin N → ℝ}
    (hr : ∀ n m, r n m = r m n) (α : ℝ) {ℓ : Fin N → Fin N → ℝ} (hℓ : ∀ n m, ℓ n m = ℓ m n)
    {K : Fin N → Fin N → ℤ} (hK : ∀ n m, K n m = K m n) (x : Fin N → ℂ) :
    let Y := auxiliaryBranchAdmittance A r α ℓ K
    IsUnit (1 + (Z₀ : ℂ) • Y).det ∧
      ∑ i : Fin N, ‖(scatteringOfAdmittance Z₀ Y *ᵥ x) i‖ ^ 2 ≤ ∑ i : Fin N, ‖x i‖ ^ 2 := by
  intro Y; let G := Y.map Complex.re; let B := Y.map Complex.im
  have hG := auxiliaryBranchAdmittance_re_posSemidef hA hr α hℓ hK
  have hB : B.IsSymm := by
    ext n m
    exact congrArg Complex.im ((auxiliaryBranchAdmittance_isSymm hA hr α ℓ K hK).apply n m)
  rw [show Y = G.map Complex.ofReal + I • B.map Complex.ofReal by
    ext n m; apply Complex.ext <;> simp [G, B]]
  exact ⟨isUnit_det_one_add_of_posSemidef hZ₀ hG hB,
    norm_scatteringOfAdmittance_mulVec_le hZ₀ hG hB x⟩

/-- Passivity contraction for the scattering matrix of `auxiliaryAdmittance`. -/
theorem norm_scatteringOfAdmittance_auxiliary_mulVec_le {N : ℕ} {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (r α : ℝ)
    {ℓ : Fin N → Fin N → ℝ} (hℓ : ∀ n m, ℓ n m = ℓ m n)
    {K : Fin N → Fin N → ℤ} (hK : ∀ n m, K n m = K m n) (x : Fin N → ℂ) :
    let Y := auxiliaryAdmittance A r α ℓ K
    IsUnit (1 + (Z₀ : ℂ) • Y).det ∧
      ∑ i : Fin N, ‖(scatteringOfAdmittance Z₀ Y *ᵥ x) i‖ ^ 2 ≤ ∑ i : Fin N, ‖x i‖ ^ 2 :=
  norm_scatteringOfAdmittance_auxiliaryBranch_mulVec_le hZ₀ hA (fun _ _ ↦ rfl) α hℓ hK x

/-- Recovered Model A off-diagonal reactance from $a = [\mathbf{A}]_{n,m}$ ($a \neq 0$). -/
@[expose] def recoveredLossyInterReactance (a r α ℓ_nm : ℝ) (K_nm : ℤ) : ℝ :=
  (-1 : ℝ) ^ K_nm * (Real.sqrt (a ^ 2 / r ^ 2 + 1) + 1) / (2 * a * Real.cosh (α * ℓ_nm))

/-- Recovered Model A shunt reactance for per-branch radii $r_{n,m}$. -/
@[expose] def recoveredLossyBranchShuntReactance {N : ℕ} (A_col : Fin N → ℝ) (A_mm : ℝ)
    (r_col : Fin N → ℝ) (α : ℝ) (ℓ_col : Fin N → ℝ) (K_col : Fin N → ℤ) (m : Fin N) : ℝ :=
  -1 / (A_mm + ∑ n ∈ Finset.univ.erase m,
    (-1 : ℝ) ^ K_col n * Real.cosh (α * ℓ_col n) *
      (auxiliaryOffDiagAdmittance (A_col n) (r_col n) (K_col n)).im)

/-- Nonzero finite lossy shunt reactance when the shunt susceptance denominator is nonzero. -/
theorem recoveredLossyBranchShuntReactance_ne_zero {N : ℕ} {A_col : Fin N → ℝ} {A_mm : ℝ}
    {r_col : Fin N → ℝ} {α : ℝ} {ℓ_col : Fin N → ℝ} {K_col : Fin N → ℤ} {m : Fin N}
    (hshunt : A_mm + ∑ n ∈ Finset.univ.erase m,
      (-1 : ℝ) ^ K_col n * Real.cosh (α * ℓ_col n) *
        (auxiliaryOffDiagAdmittance (A_col n) (r_col n) (K_col n)).im ≠ 0) :
    recoveredLossyBranchShuntReactance A_col A_mm r_col α ℓ_col K_col m ≠ 0 :=
  div_ne_zero (by norm_num) hshunt

/-- Recovered Model A shunt reactance for uniform radius $r$. -/
@[expose] def recoveredLossyShuntReactance {N : ℕ} (A_col : Fin N → ℝ) (A_mm r α : ℝ)
    (ℓ_col : Fin N → ℝ) (K_col : Fin N → ℤ) (m : Fin N) : ℝ :=
  recoveredLossyBranchShuntReactance A_col A_mm (fun _ ↦ r) α ℓ_col K_col m

/-- Exact Model A off-diagonal reactance recovery from `auxiliaryOffDiagAdmittance`. -/
theorem modelAOffDiagAdmittance_recoveredLossyInterReactance {a α β Z₀ : ℝ}
    (ha : a ≠ 0) (hZ₀ : 0 < Z₀) (K_nm : ℤ) (hpos : 0 < α * ((Real.pi / β) * K_nm)) :
    let ℓ := (Real.pi / β) * K_nm
    let r := modelACircleRadius α ℓ Z₀
    modelAOffDiagAdmittance (recoveredLossyInterReactance a r α ℓ K_nm) α β Z₀ K_nm =
      auxiliaryOffDiagAdmittance a r K_nm := by
  set ℓ := (Real.pi / β) * K_nm; set r := modelACircleRadius α ℓ Z₀
  have hsinh := sinh_pos_of_pos hpos
  have hcosh_ne : Real.cosh (α * ℓ) ≠ 0 := (Real.cosh_pos _).ne'
  have hr_pos : 0 < r := by dsimp [r]; rw [modelACircleRadius_def]; positivity
  have hZsinh : Z₀ * Real.sinh (α * ℓ) = 1 / (2 * r) := by
    dsimp [r]; rw [modelACircleRadius_def]; field_simp [hZ₀.ne', hsinh.ne']
  set s := Real.sqrt (a ^ 2 / r ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := hr_pos.ne'; have hss : s + 1 ≠ 0 := by linarith
  have hrs : r ^ 2 * s ^ 2 = r ^ 2 + a ^ 2 := by linarith [r_sq_mul_sqrt_sq_sub_one a hr_ne]
  have hXcosh : recoveredLossyInterReactance a r α ℓ K_nm * Real.cosh (α * ℓ) =
      (-1 : ℝ) ^ K_nm * ((s + 1) / (2 * a)) := by
    change (-1 : ℝ) ^ K_nm * (s + 1) / _ * _ = _; field_simp [ha, hcosh_ne]
  have hdenom : recoveredLossyInterReactance a r α ℓ K_nm ^ 2 * Real.cosh (α * ℓ) ^ 2 +
      Z₀ ^ 2 * Real.sinh (α * ℓ) ^ 2 = s * (s + 1) / (2 * a ^ 2) := by
    calc _ = (recoveredLossyInterReactance a r α ℓ K_nm * Real.cosh (α * ℓ)) ^ 2 +
          (Z₀ * Real.sinh (α * ℓ)) ^ 2 := by ring
      _ = ((s + 1) / (2 * a)) ^ 2 + (1 / (2 * r)) ^ 2 := by
        rw [hXcosh, hZsinh, mul_pow, sq, neg_one_zpow_mul_self, one_mul]
      _ = s * (s + 1) / (2 * a ^ 2) := by field_simp [ha, hr_ne]; linarith
  obtain ⟨hre, him⟩ := modelAOffDiagAdmittance_re_im
    (recoveredLossyInterReactance a r α ℓ K_nm) α β Z₀ K_nm
  have hre' : (modelAOffDiagAdmittance (recoveredLossyInterReactance a r α ℓ K_nm)
      α β Z₀ K_nm).re = -((-1 : ℝ) ^ K_nm) * (1 / (2 * r)) / (s * (s + 1) / (2 * a ^ 2)) := by
    rw [← hZsinh, ← hdenom]; simpa [ℓ, mul_assoc] using hre
  have him' : (modelAOffDiagAdmittance (recoveredLossyInterReactance a r α ℓ K_nm)
      α β Z₀ K_nm).im = (-1 : ℝ) ^ K_nm * ((-1 : ℝ) ^ K_nm * ((s + 1) / (2 * a))) /
      (s * (s + 1) / (2 * a ^ 2)) := by
    rw [← hXcosh, ← hdenom]; simpa [ℓ, mul_assoc] using him
  apply Complex.ext
  · rw [hre', auxiliaryOffDiagAdmittance_re]; change _ = (-1 : ℝ) ^ K_nm * (r / s - r)
    rw [show r / s - r = -(a ^ 2 / (r * s * (s + 1))) by
      field_simp [hs_pos.ne', hr_ne, hss]; linarith]
    field_simp [hr_ne, hs_pos.ne', ha, hss]
  · rw [him', auxiliaryOffDiagAdmittance_im]; change _ = a / s
    rw [← mul_assoc, neg_one_zpow_mul_self, one_mul]; field_simp [ha, hs_pos.ne', hss]

private lemma recoveredLossy_branch_term {a α β Z₀ : ℝ} {K_nm : ℤ}
    (ha : a ≠ 0) (hZ₀ : 0 < Z₀) (hpos : 0 < α * ((Real.pi / β) * K_nm)) :
    let ℓ := (Real.pi / β) * K_nm
    let r := modelACircleRadius α ℓ Z₀
    (-1 : ℂ) ^ K_nm * (Real.cosh (α * ℓ) : ℂ) *
        modelAOffDiagAdmittance (recoveredLossyInterReactance a r α ℓ K_nm) α β Z₀ K_nm =
      -((Real.cosh (α * ℓ) * |(auxiliaryOffDiagAdmittance a r K_nm).re| : ℝ) : ℂ) +
        I * (((-1 : ℝ) ^ K_nm * Real.cosh (α * ℓ) *
          (auxiliaryOffDiagAdmittance a r K_nm).im : ℝ) : ℂ) := by
  intro ℓ r
  have hrec := modelAOffDiagAdmittance_recoveredLossyInterReactance ha hZ₀ K_nm hpos
  dsimp only at hrec; rw [hrec]
  have hsinh := sinh_pos_of_pos hpos
  have hr_pos : 0 < r := by dsimp [r]; rw [modelACircleRadius_def]; positivity
  have hre_abs : -((-1 : ℝ) ^ K_nm * (auxiliaryOffDiagAdmittance a r K_nm).re) =
      |(auxiliaryOffDiagAdmittance a r K_nm).re| := by
    rw [auxiliaryOffDiagAdmittance_re]
    have hle : r / Real.sqrt (a ^ 2 / r ^ 2 + 1) ≤ r := div_le_self hr_pos.le
      (Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity : 0 ≤ a ^ 2 / r ^ 2)))
    rw [abs_mul, abs_neg_one_zpow, one_mul, abs_of_nonpos (by linarith), ← mul_assoc,
      neg_one_zpow_mul_self, one_mul]
  conv_lhs => rw [← Complex.re_add_im (auxiliaryOffDiagAdmittance a r K_nm), neg_one_zpow_cast]
  calc _ = ((Real.cosh (α * ℓ) * ((-1 : ℝ) ^ K_nm *
          (auxiliaryOffDiagAdmittance a r K_nm).re) : ℝ) : ℂ) +
        I * (((-1 : ℝ) ^ K_nm * Real.cosh (α * ℓ) *
          (auxiliaryOffDiagAdmittance a r K_nm).im : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul]; ring
    _ = _ := by rw [← hre_abs]; simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring

/-- Exact Model A diagonal admittance recovery for arbitrary per-branch radii
$r_n = \frac{1}{2 Z_0 \sinh(\alpha \ell_n)}$ with explicit non-zero shunt-denominator guard. -/
theorem modelADiagAdmittance_recoveredLossyBranchShuntReactance {N : ℕ} {A_col : Fin N → ℝ}
    {A_mm α β Z₀ : ℝ} {K_col : Fin N → ℤ} {m : Fin N} (hZ₀ : 0 < Z₀)
    (hoff : ∀ n ∈ Finset.univ.erase m, A_col n ≠ 0 ∧ 0 < α * ((Real.pi / β) * K_col n))
    (hshunt : A_mm + ∑ n ∈ Finset.univ.erase m, (-1 : ℝ) ^ K_col n *
      Real.cosh (α * ((Real.pi / β) * K_col n)) *
        (auxiliaryOffDiagAdmittance (A_col n)
          (modelACircleRadius α ((Real.pi / β) * K_col n) Z₀) (K_col n)).im ≠ 0) :
    let ℓ_col : Fin N → ℝ := fun n ↦ (Real.pi / β) * K_col n
    let r_col : Fin N → ℝ := fun n ↦ modelACircleRadius α (ℓ_col n) Z₀
    let X_m := recoveredLossyBranchShuntReactance A_col A_mm r_col α ℓ_col K_col m
    X_m ≠ 0 ∧
      modelADiagAdmittance X_m
        (fun n ↦ recoveredLossyInterReactance (A_col n) (r_col n) α (ℓ_col n) (K_col n))
        α β Z₀ K_col m =
        ((∑ n ∈ Finset.univ.erase m, Real.cosh (α * ℓ_col n) *
            |(auxiliaryOffDiagAdmittance (A_col n) (r_col n) (K_col n)).re| : ℝ) : ℂ) +
          I * (A_mm : ℂ) := by
  intro ℓ_col r_col X_m
  refine ⟨recoveredLossyBranchShuntReactance_ne_zero hshunt, ?_⟩
  rw [modelADiagAdmittance_eq_sum_offDiag, one_div_I_mul_real]
  dsimp [X_m]
  rw [recoveredLossyBranchShuntReactance, neg_one_div_neg_one_div_of_ne_zero hshunt]
  rw [Finset.sum_congr rfl (fun n hn ↦ recoveredLossy_branch_term (hoff n hn).1 hZ₀ (hoff n hn).2),
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum,
    ← Complex.ofReal_sum]
  simp only [Complex.ofReal_add, Complex.ofReal_sum]; ring

/-- Uniform-radius specialization of `modelADiagAdmittance_recoveredLossyBranchShuntReactance`
with explicit non-zero shunt-denominator guard. -/
theorem modelADiagAdmittance_recoveredLossyShuntReactance {N : ℕ} {A_col : Fin N → ℝ}
    {A_mm α β Z₀ : ℝ} {K_col : Fin N → ℤ} {m : Fin N} (hZ₀ : 0 < Z₀) (r : ℝ)
    (hoff : ∀ n ∈ Finset.univ.erase m, A_col n ≠ 0 ∧ 0 < α * ((Real.pi / β) * K_col n) ∧
        r = modelACircleRadius α ((Real.pi / β) * K_col n) Z₀)
    (hshunt : A_mm + ∑ n ∈ Finset.univ.erase m, (-1 : ℝ) ^ K_col n *
      Real.cosh (α * ((Real.pi / β) * K_col n)) *
        (auxiliaryOffDiagAdmittance (A_col n) r (K_col n)).im ≠ 0) :
    let X_m := recoveredLossyShuntReactance A_col A_mm r α (fun n ↦ (Real.pi / β) * K_col n) K_col m
    X_m ≠ 0 ∧
      modelADiagAdmittance X_m
        (fun n ↦ recoveredLossyInterReactance (A_col n) r α ((Real.pi / β) * K_col n) (K_col n))
        α β Z₀ K_col m =
        ((∑ n ∈ Finset.univ.erase m, Real.cosh (α * ((Real.pi / β) * K_col n)) *
            |(auxiliaryOffDiagAdmittance (A_col n) r (K_col n)).re| : ℝ) : ℂ) +
          I * (A_mm : ℂ) := by
  have hshunt' : A_mm + ∑ n ∈ Finset.univ.erase m, (-1 : ℝ) ^ K_col n *
      Real.cosh (α * ((Real.pi / β) * K_col n)) *
        (auxiliaryOffDiagAdmittance (A_col n)
          (modelACircleRadius α ((Real.pi / β) * K_col n) Z₀) (K_col n)).im ≠ 0 := by
    convert hshunt using 2
    refine Finset.sum_congr rfl fun n hn ↦ by rw [← (hoff n hn).2.2]
  obtain ⟨hXne, heq⟩ := modelADiagAdmittance_recoveredLossyBranchShuntReactance hZ₀
    (fun n hn ↦ ⟨(hoff n hn).1, (hoff n hn).2.1⟩) hshunt'
  have hXeq : recoveredLossyShuntReactance A_col A_mm r α
        (fun n ↦ (Real.pi / β) * K_col n) K_col m =
      recoveredLossyBranchShuntReactance A_col A_mm
        (fun n ↦ modelACircleRadius α ((Real.pi / β) * K_col n) Z₀) α
        (fun n ↦ (Real.pi / β) * K_col n) K_col m := by
    simp only [recoveredLossyShuntReactance, recoveredLossyBranchShuntReactance]
    congr 2; refine Finset.sum_congr rfl fun n hn ↦ by rw [← (hoff n hn).2.2]
  refine ⟨hXeq ▸ hXne, ?_⟩
  rw [hXeq]
  have hdiag : modelADiagAdmittance
        (recoveredLossyBranchShuntReactance A_col A_mm
          (fun n ↦ modelACircleRadius α ((Real.pi / β) * K_col n) Z₀) α
          (fun n ↦ (Real.pi / β) * K_col n) K_col m)
        (fun n ↦ recoveredLossyInterReactance (A_col n) r α ((Real.pi / β) * K_col n) (K_col n))
        α β Z₀ K_col m =
      modelADiagAdmittance
        (recoveredLossyBranchShuntReactance A_col A_mm
          (fun n ↦ modelACircleRadius α ((Real.pi / β) * K_col n) Z₀) α
          (fun n ↦ (Real.pi / β) * K_col n) K_col m)
        (fun n ↦ recoveredLossyInterReactance (A_col n)
          (modelACircleRadius α ((Real.pi / β) * K_col n) Z₀) α ((Real.pi / β) * K_col n)
          (K_col n)) α β Z₀ K_col m := by
    simp only [modelADiagAdmittance_def]; congr 1
    refine Finset.sum_congr rfl fun n hn ↦ by rw [← (hoff n hn).2.2]
  rw [hdiag, heq]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by dsimp only; rw [← (hoff n hn).2.2]

/-- Full $N \times N$ topology-aware lossy reactance recovery for arbitrary branch-dependent lengths
$K_{n,m}$ and sparse/tree or fully-connected topologies `connected` (non-vacuous for both
$N \ge 3$ tridiagonal/tree BD-RISs and $N \ge 3$ distributed ULAs with unequal branch lengths),
requiring nonzero finite shunt susceptances at all ports. -/
theorem modelATopologyAdmittance_recoveredLossy {N : ℕ} (connected : Fin N → Fin N → Bool)
    {A : Matrix (Fin N) (Fin N) ℝ} (α β : ℝ) {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (K : Fin N → Fin N → ℤ)
    (hzero : ∀ n m, n ≠ m → connected n m = false → A n m = 0)
    (hoff : ∀ n m, n ≠ m → connected n m = true →
      A n m ≠ 0 ∧ 0 < α * ((Real.pi / β) * K n m))
    (hshunt : ∀ m : Fin N, A m m + ∑ n ∈ Finset.univ.erase m, (-1 : ℝ) ^ K n m *
      Real.cosh (α * ((Real.pi / β) * K n m)) *
        (auxiliaryOffDiagAdmittance (A n m)
          (modelACircleRadius α ((Real.pi / β) * K n m) Z₀) (K n m)).im ≠ 0) :
    let ℓ : Fin N → Fin N → ℝ := fun n m ↦ (Real.pi / β) * K n m
    let r : Fin N → Fin N → ℝ := fun n m ↦ modelACircleRadius α (ℓ n m) Z₀
    let X_diag : Fin N → ℝ := fun m ↦
      recoveredLossyBranchShuntReactance (fun n ↦ A n m) (A m m) (fun n ↦ r n m) α
        (fun n ↦ ℓ n m) (fun n ↦ K n m) m
    let X_inter : Fin N → Fin N → ℝ := fun n m ↦
      recoveredLossyInterReactance (A n m) (r n m) α (ℓ n m) (K n m)
    (∀ m, X_diag m ≠ 0) ∧
      modelATopologyAdmittance (fun _ ↦ true) connected X_diag X_inter α β Z₀ K =
        auxiliaryBranchAdmittance A r α ℓ K := by
  intro ℓ r X_diag X_inter
  refine ⟨fun m ↦ recoveredLossyBranchShuntReactance_ne_zero (hshunt m), ?_⟩
  ext n m; simp only [modelATopologyAdmittance_apply, auxiliaryBranchAdmittance, Matrix.of_apply]
  by_cases hnm : n = m
  · subst hnm; simp only [ite_true]
    rw [one_div_I_mul_real]
    dsimp [X_diag]
    rw [recoveredLossyBranchShuntReactance, neg_one_div_neg_one_div_of_ne_zero (hshunt n)]
    have hterm : ∀ k ∈ Finset.univ.erase n,
        (if connected k n then (-1 : ℂ) ^ K k n * (Real.cosh (α * ℓ k n) : ℂ) *
            modelAOffDiagAdmittance (X_inter k n) α β Z₀ (K k n) else 0) =
          -((Real.cosh (α * ℓ k n) *
              |(auxiliaryOffDiagAdmittance (A k n) (r k n) (K k n)).re| : ℝ) : ℂ) +
            I * (((-1 : ℝ) ^ K k n * Real.cosh (α * ℓ k n) *
              (auxiliaryOffDiagAdmittance (A k n) (r k n) (K k n)).im : ℝ) : ℂ) := by
      intro k hk
      have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
      cases hc : connected k n
      · simp [hzero k n hkn hc]
      · simp only [ite_true]
        exact recoveredLossy_branch_term (hoff k n hkn hc).1 hZ₀ (hoff k n hkn hc).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    simp only [Complex.ofReal_add, Complex.ofReal_sum]; ring
  · simp only [hnm, ite_false]
    cases hc : connected n m
    · simp [hzero n m hnm hc]
    · simp only [ite_true]
      exact modelAOffDiagAdmittance_recoveredLossyInterReactance
        (hoff n m hnm hc).1 hZ₀ (K n m) (hoff n m hnm hc).2

/-- Full $N \times N$ topology-aware lossy reactance recovery allowing open-circuit shunts
($Z_m = \infty$, `shuntConnected m = false`) whenever the required shunt susceptance at port $m$
vanishes, with every active shunt reactance proven nonzero. -/
theorem modelATopologyAdmittance_recoveredLossy_with_open_shunts {N : ℕ}
    (connected : Fin N → Fin N → Bool) {A : Matrix (Fin N) (Fin N) ℝ} (α β : ℝ) {Z₀ : ℝ}
    (hZ₀ : 0 < Z₀) (K : Fin N → Fin N → ℤ)
    (hzero : ∀ n m, n ≠ m → connected n m = false → A n m = 0)
    (hoff : ∀ n m, n ≠ m → connected n m = true →
      A n m ≠ 0 ∧ 0 < α * ((Real.pi / β) * K n m)) :
    let ℓ : Fin N → Fin N → ℝ := fun n m ↦ (Real.pi / β) * K n m
    let r : Fin N → Fin N → ℝ := fun n m ↦ modelACircleRadius α (ℓ n m) Z₀
    let shuntDenom : Fin N → ℝ := fun m ↦ A m m + ∑ n ∈ Finset.univ.erase m,
      (-1 : ℝ) ^ K n m * Real.cosh (α * ℓ n m) *
        (auxiliaryOffDiagAdmittance (A n m) (r n m) (K n m)).im
    let shuntConn : Fin N → Bool := fun m ↦ decide (shuntDenom m ≠ 0)
    let X_diag : Fin N → ℝ := fun m ↦
      recoveredLossyBranchShuntReactance (fun n ↦ A n m) (A m m) (fun n ↦ r n m) α
        (fun n ↦ ℓ n m) (fun n ↦ K n m) m
    let X_inter : Fin N → Fin N → ℝ := fun n m ↦
      recoveredLossyInterReactance (A n m) (r n m) α (ℓ n m) (K n m)
    (∀ m, shuntConn m = true → X_diag m ≠ 0) ∧
      modelATopologyAdmittance shuntConn connected X_diag X_inter α β Z₀ K =
        auxiliaryBranchAdmittance A r α ℓ K := by
  intro ℓ r shuntDenom shuntConn X_diag X_inter
  refine ⟨fun m hm ↦ recoveredLossyBranchShuntReactance_ne_zero (of_decide_eq_true hm), ?_⟩
  ext n m; simp only [modelATopologyAdmittance_apply, auxiliaryBranchAdmittance, Matrix.of_apply]
  by_cases hnm : n = m
  · subst hnm; simp only [ite_true]
    have hsh : (if shuntConn n then 1 / (I * (X_diag n : ℂ)) else 0) =
        I * ((shuntDenom n : ℝ) : ℂ) := by
      by_cases hsn : shuntDenom n = 0
      · have hfc : shuntConn n = false := decide_eq_false (not_not.mpr hsn)
        simp [hfc, hsn]
      · have htc : shuntConn n = true := decide_eq_true hsn
        simp only [htc, ite_true]
        rw [one_div_I_mul_real]
        dsimp [X_diag]
        rw [recoveredLossyBranchShuntReactance, neg_one_div_neg_one_div_of_ne_zero hsn]
    rw [hsh]
    dsimp [shuntDenom]
    have hterm : ∀ k ∈ Finset.univ.erase n,
        (if connected k n then (-1 : ℂ) ^ K k n * (Real.cosh (α * ℓ k n) : ℂ) *
            modelAOffDiagAdmittance (X_inter k n) α β Z₀ (K k n) else 0) =
          -((Real.cosh (α * ℓ k n) *
              |(auxiliaryOffDiagAdmittance (A k n) (r k n) (K k n)).re| : ℝ) : ℂ) +
            I * (((-1 : ℝ) ^ K k n * Real.cosh (α * ℓ k n) *
              (auxiliaryOffDiagAdmittance (A k n) (r k n) (K k n)).im : ℝ) : ℂ) := by
      intro k hk
      have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
      cases hc : connected k n
      · simp [hzero k n hkn hc]
      · simp only [ite_true]
        exact recoveredLossy_branch_term (hoff k n hkn hc).1 hZ₀ (hoff k n hkn hc).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    simp only [Complex.ofReal_add, Complex.ofReal_sum]; ring
  · simp only [hnm, ite_false]
    cases hc : connected n m
    · simp [hzero n m hnm hc]
    · simp only [ite_true]
      exact modelAOffDiagAdmittance_recoveredLossyInterReactance
        (hoff n m hnm hc).1 hZ₀ (K n m) (hoff n m hnm hc).2

/-- Lossless limit ($r \to +\infty$) of `auxiliaryOffDiagAdmittance`. -/
theorem tendsto_auxiliaryOffDiagAdmittance_atTop (a : ℝ) (K_nm : ℤ) :
    Filter.Tendsto (fun r : ℝ ↦ auxiliaryOffDiagAdmittance a r K_nm)
      Filter.atTop (nhds (I * (a : ℂ))) := by
  have hinv : Filter.Tendsto (fun r : ℝ ↦ r⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hs : Filter.Tendsto (fun r : ℝ ↦ Real.sqrt (a ^ 2 / r ^ 2 + 1)) Filter.atTop (nhds 1) := by
    simpa [div_eq_mul_inv] using
      (((hinv.pow 2).const_mul (a ^ 2)).add (tendsto_const_nhds (x := (1 : ℝ)))).sqrt
  have hre_base : Filter.Tendsto
      (fun r : ℝ ↦ r / Real.sqrt (a ^ 2 / r ^ 2 + 1) - r) Filter.atTop (nhds 0) := by
    have hev : ∀ᶠ r : ℝ in Filter.atTop, r / Real.sqrt (a ^ 2 / r ^ 2 + 1) - r =
        -(a ^ 2 * r⁻¹) /
          (Real.sqrt (a ^ 2 / r ^ 2 + 1) * (Real.sqrt (a ^ 2 / r ^ 2 + 1) + 1)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      set s := Real.sqrt (a ^ 2 / r ^ 2 + 1)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hrs : r ^ 2 * s ^ 2 = r ^ 2 + a ^ 2 := by linarith [r_sq_mul_sqrt_sq_sub_one a hr.ne']
      field_simp [hr.ne', hs_pos.ne', (show s + 1 ≠ 0 by linarith)]; linarith
    have hlim : Filter.Tendsto (fun r : ℝ ↦ -(a ^ 2 * r⁻¹) /
          (Real.sqrt (a ^ 2 / r ^ 2 + 1) * (Real.sqrt (a ^ 2 / r ^ 2 + 1) + 1)))
        Filter.atTop (nhds (-(a ^ 2 * 0) / (1 * (1 + 1)))) :=
      ((hinv.const_mul (a ^ 2)).neg).div
        (hs.mul (hs.add (tendsto_const_nhds (x := (1 : ℝ))))) (by norm_num)
    rw [Filter.tendsto_congr' hev]; simpa using hlim
  have hre : Filter.Tendsto (fun r : ℝ ↦ (auxiliaryOffDiagAdmittance a r K_nm).re)
      Filter.atTop (nhds 0) := by
    simp_rw [auxiliaryOffDiagAdmittance_re]; simpa using hre_base.const_mul ((-1 : ℝ) ^ K_nm)
  have him : Filter.Tendsto (fun r : ℝ ↦ (auxiliaryOffDiagAdmittance a r K_nm).im)
      Filter.atTop (nhds a) := by
    simp_rw [auxiliaryOffDiagAdmittance_im]
    have hdiv : Filter.Tendsto (fun r : ℝ ↦ a / Real.sqrt (a ^ 2 / r ^ 2 + 1))
        Filter.atTop (nhds (a / 1)) := (tendsto_const_nhds (x := a)).div hs one_ne_zero
    simpa only [div_one] using hdiv
  have heq : (fun r : ℝ ↦ auxiliaryOffDiagAdmittance a r K_nm) = fun r ↦
      ((auxiliaryOffDiagAdmittance a r K_nm).re : ℂ) +
        ((auxiliaryOffDiagAdmittance a r K_nm).im : ℂ) * I :=
    funext fun _ ↦ (Complex.re_add_im _).symm
  rw [heq]; simpa [mul_comm I] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const I)

/-- Matrix-valued lossless limit ($\alpha \to 0^+$) of `auxiliaryBranchAdmittance` with physical
per-branch Model A radii $r_{n,m}(\alpha) = \frac{1}{2 Z_0 \sinh(\alpha \ell_{n,m})}$. -/
theorem tendsto_auxiliaryBranchAdmittance_nhdsWithin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {Z₀ : ℝ} (hZ₀ : 0 < Z₀) {ℓ : Fin N → Fin N → ℝ}
    (hℓ : ∀ n m, n ≠ m → A n m ≠ 0 → 0 < ℓ n m) (K : Fin N → Fin N → ℤ) :
    Filter.Tendsto
      (fun α : ℝ ↦ auxiliaryBranchAdmittance A
        (fun n m ↦ modelACircleRadius α (ℓ n m) Z₀) α ℓ K)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (I • A.map Complex.ofReal)) := by
  have hrad_atTop : ∀ n m : Fin N, n ≠ m → A n m ≠ 0 →
      Filter.Tendsto (fun α : ℝ ↦ modelACircleRadius α (ℓ n m) Z₀)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := fun n m hnm hA ↦ by
    have hℓ_pos : 0 < ℓ n m := hℓ n m hnm hA
    have hden_zero : Filter.Tendsto (fun α : ℝ ↦ 2 * Z₀ * Real.sinh (α * ℓ n m))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun α : ℝ ↦ 2 * Z₀ * Real.sinh (α * ℓ n m)) :=
        continuous_const.mul (Real.continuous_sinh.comp (continuous_id.mul continuous_const))
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have hden_pos : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < 2 * Z₀ * Real.sinh (α * ℓ n m) := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      exact mul_pos (mul_pos (by norm_num) hZ₀) (sinh_pos_of_pos (mul_pos hα hℓ_pos))
    have hinv : Filter.Tendsto (fun α : ℝ ↦ (2 * Z₀ * Real.sinh (α * ℓ n m))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_zero hden_pos)
    simpa [modelACircleRadius_def, one_div] using hinv
  have hoff_lim : ∀ n m : Fin N, n ≠ m →
      Filter.Tendsto
        (fun α : ℝ ↦ auxiliaryOffDiagAdmittance (A n m) (modelACircleRadius α (ℓ n m) Z₀) (K n m))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (I * (A n m : ℂ))) := fun n m hnm ↦ by
    by_cases hA : A n m = 0
    · simp [hA]
    · exact (tendsto_auxiliaryOffDiagAdmittance_atTop (A n m) (K n m)).comp (hrad_atTop n m hnm hA)
  change Filter.Tendsto
    (fun α n m ↦ auxiliaryBranchAdmittance A (fun i j ↦ modelACircleRadius α (ℓ i j) Z₀) α ℓ K n m)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun n m ↦ (I • A.map Complex.ofReal) n m))
  rw [tendsto_pi_nhds]; intro n; rw [tendsto_pi_nhds]; intro m
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hnm : n = m
  · subst hnm; simp only [auxiliaryBranchAdmittance, Matrix.of_apply, ite_true]
    have hre_sum : Filter.Tendsto (fun α : ℝ ↦ ∑ k ∈ Finset.univ.erase n,
          Real.cosh (α * ℓ k n) *
            |(auxiliaryOffDiagAdmittance (A k n) (modelACircleRadius α (ℓ k n) Z₀) (K k n)).re|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hterm : ∀ k ∈ Finset.univ.erase n, Filter.Tendsto (fun α : ℝ ↦
            Real.cosh (α * ℓ k n) *
              |(auxiliaryOffDiagAdmittance (A k n) (modelACircleRadius α (ℓ k n) Z₀) (K k n)).re|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun k hk ↦ by
        have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
        have hcosh : Filter.Tendsto (fun α : ℝ ↦ Real.cosh (α * ℓ k n))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have hc : Continuous (fun α : ℝ ↦ Real.cosh (α * ℓ k n)) :=
            Real.continuous_cosh.comp (continuous_id.mul continuous_const)
          have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht
        have hre_lim : Filter.Tendsto
            (fun α : ℝ ↦ (auxiliaryOffDiagAdmittance (A k n)
              (modelACircleRadius α (ℓ k n) Z₀) (K k n)).re)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa only [Function.comp_def, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero] using
            Complex.continuous_re.continuousAt.tendsto.comp (hoff_lim k n hkn)
        have habs : Filter.Tendsto
            (fun α : ℝ ↦ |(auxiliaryOffDiagAdmittance (A k n)
              (modelACircleRadius α (ℓ k n) Z₀) (K k n)).re|)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa only [Function.comp_def, abs_zero] using
            continuous_abs.continuousAt.tendsto.comp hre_lim
        simpa using hcosh.mul habs
      simpa using tendsto_finsetSum (Finset.univ.erase n) hterm
    have hsum_c : Filter.Tendsto (fun α : ℝ ↦ ((∑ k ∈ Finset.univ.erase n,
          Real.cosh (α * ℓ k n) * |(auxiliaryOffDiagAdmittance (A k n)
            (modelACircleRadius α (ℓ k n) Z₀) (K k n)).re| : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hre_sum
    simpa using hsum_c.add tendsto_const_nhds
  · simp only [auxiliaryBranchAdmittance, Matrix.of_apply, hnm, ite_false]
    exact hoff_lim n m hnm

/-- Matrix-valued lossless limit ($r \to +\infty$) of uniform-radius $\mathbf{Y}(\mathbf{A})$. -/
theorem tendsto_auxiliaryAdmittance_atTop {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (α : ℝ) (ℓ : Fin N → Fin N → ℝ) (K : Fin N → Fin N → ℤ) :
    Filter.Tendsto (fun r : ℝ ↦ auxiliaryAdmittance A r α ℓ K)
      Filter.atTop (nhds (I • A.map Complex.ofReal)) := by
  change Filter.Tendsto (fun r n m ↦ auxiliaryAdmittance A r α ℓ K n m)
    Filter.atTop (nhds (fun n m ↦ (I • A.map Complex.ofReal) n m))
  rw [tendsto_pi_nhds]; intro n; rw [tendsto_pi_nhds]; intro m
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hnm : n = m
  · subst hnm; simp only [auxiliaryAdmittance, auxiliaryBranchAdmittance, Matrix.of_apply, ite_true]
    have hre_sum : Filter.Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.univ.erase n,
          Real.cosh (α * ℓ k n) * |(auxiliaryOffDiagAdmittance (A k n) r (K k n)).re|)
        Filter.atTop (nhds 0) := by
      have hterm : ∀ k ∈ Finset.univ.erase n, Filter.Tendsto (fun r : ℝ ↦
            Real.cosh (α * ℓ k n) * |(auxiliaryOffDiagAdmittance (A k n) r (K k n)).re|)
          Filter.atTop (nhds 0) := fun k _ ↦ by
        have hre_lim : Filter.Tendsto
            (fun r : ℝ ↦ (auxiliaryOffDiagAdmittance (A k n) r (K k n)).re)
            Filter.atTop (nhds 0) := by
          simpa only [Function.comp_def, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero] using
            Complex.continuous_re.continuousAt.tendsto.comp
              (tendsto_auxiliaryOffDiagAdmittance_atTop (A k n) (K k n))
        have habs : Filter.Tendsto
            (fun r : ℝ ↦ |(auxiliaryOffDiagAdmittance (A k n) r (K k n)).re|)
            Filter.atTop (nhds 0) := by
          simpa only [Function.comp_def, abs_zero] using
            continuous_abs.continuousAt.tendsto.comp hre_lim
        simpa using habs.const_mul (Real.cosh (α * ℓ k n))
      simpa using tendsto_finsetSum (Finset.univ.erase n) hterm
    have hsum_c : Filter.Tendsto (fun r : ℝ ↦ ((∑ k ∈ Finset.univ.erase n,
          Real.cosh (α * ℓ k n) * |(auxiliaryOffDiagAdmittance (A k n) r (K k n)).re| : ℝ) : ℂ))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hre_sum
    simpa using hsum_c.add tendsto_const_nhds
  · simp only [auxiliaryAdmittance, auxiliaryBranchAdmittance, Matrix.of_apply, hnm, ite_false]
    exact tendsto_auxiliaryOffDiagAdmittance_atTop (A n m) (K n m)

end Papers.arxiv_2402_05881
