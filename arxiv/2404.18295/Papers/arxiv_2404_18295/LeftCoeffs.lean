module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18295.CharMatrix

/-! # Left Half-Plane Regular Set $\mathbb{C}^-_{p,\alpha}$ and Boundary System Bounds
Sec. 3.4 (`main.tex` L741–920) of `arXiv:2404.18295v1`:
- Regular left half-plane $\mathbb{C}^-_{p,\alpha} := \mathbb{C}^- \setminus \Sigma_{p,\alpha}$
  and denominator function $\mathbb{H}_\alpha(z)$ (`\label{ESTX}`).
- Explicit solution of the $3 \times 3$ boundary/transmission linear system for the resolvent
  on $\mathbb{C}^-_{p,\alpha}$ and uniform norm bounds on the boundary coefficients $(A, B, C)$.
Uses standard Lean axioms. Source discrepancies: `main.tex` L883–900 contains minor sign/term
typos in
the internal proof equations for $\gamma_-$, while the boundary system solution and uniform bounds
hold for all $\alpha \ge 0$. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open Complex

/-! ### 1. Regular Left Half-Plane $\mathbb{C}^-_{p,\alpha}$ and $\mathbb{H}_\alpha(z)$ -/

/-- Left half-plane minus discrete eigenvalues: $\mathbb{C}^-_{p,\alpha} :=
$\mathbb{C}^- \setminus \Sigma_{p,\alpha}$. -/
def leftHalfPlaneReg (α L : ℝ) : Set ℂ :=
  { z : ℂ | z.re < 0 ∧ z ∉ sigmaPAlpha α L }

theorem leftHalfPlaneReg_def (α L : ℝ) :
    leftHalfPlaneReg α L = { z : ℂ | z.re < 0 ∧ z ∉ sigmaPAlpha α L } := by
  unfold leftHalfPlaneReg; rfl

@[simp] theorem mem_leftHalfPlaneReg_iff {α L : ℝ} {z : ℂ} :
    z ∈ leftHalfPlaneReg α L ↔ z.re < 0 ∧ z ∉ sigmaPAlpha α L := Iff.rfl

/-- Resolvent denominator $\mathbb{H}_\alpha(z)$ from `(3.9)` (`\label{ESTX}`). -/
def mathbbH (α L : ℝ) (z : ℂ) : ℝ :=
  if 1 < α ∧ α ≠ 3 then
    ‖(Complex.exp (z * L) - 1) * (3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L))‖
  else ‖1 - Complex.exp (z * L)‖

theorem mathbbH_of_mem {α L : ℝ} (hα : 1 < α ∧ α ≠ 3) (z : ℂ) :
    mathbbH α L z =
      ‖(Complex.exp (z * L) - 1) * (3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L))‖ := by
  rw [mathbbH, ite_eq_left hα]

theorem mathbbH_of_not_mem {α L : ℝ} (hα : ¬ (1 < α ∧ α ≠ 3)) (z : ℂ) :
    mathbbH α L z = ‖1 - Complex.exp (z * L)‖ := by
  rw [mathbbH, ite_eq_right hα]

theorem norm_exp_mul_L_lt_one {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z.re < 0) :
    ‖Complex.exp (z * L)‖ < 1 := by
  rw [Complex.norm_exp, show (z * (L : ℂ)).re = z.re * L by simp [Complex.mul_re]]
  exact Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hz hL)

theorem mathbbH_pos_of_mem_leftHalfPlaneReg {α L : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {z : ℂ}
    (hz : z ∈ leftHalfPlaneReg α L) : 0 < mathbbH α L z := by
  have hnorm : ‖Complex.exp (z * L)‖ < 1 := norm_exp_mul_L_lt_one hL hz.1
  have h1ev : 1 - Complex.exp (z * L) ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.1 h0).symm, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hev1 : Complex.exp (z * L) - 1 ≠ 0 := fun h0 ↦ h1ev (neg_sub (Complex.exp (z * L)) 1 ▸
    neg_eq_zero.2 h0)
  by_cases h1 : 1 < α ∧ α ≠ 3
  · rw [mathbbH_of_mem h1, norm_pos_iff]
    refine mul_ne_zero hev1 fun hD ↦ hz.2 ?_
    rw [← det_charMatrixNeg_eq_zero_iff hL hα hz.1, det_charMatrixNeg]
    have hD' : ((α : ℂ) + 1) * Complex.exp (z * L) - (3 - (α : ℂ)) = 0 := by
      linear_combination -hD
    simp [hD']
  · rw [mathbbH_of_not_mem h1, norm_pos_iff]; exact h1ev

theorem mathbbH_le_bound {α L : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {z : ℂ}
    (hz : z.re < 0) : mathbbH α L z ≤ 8 + 4 * α := by
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz).le
  by_cases h1 : 1 < α ∧ α ≠ 3
  · rw [mathbbH_of_mem h1, norm_mul]
    have h1n : ‖Complex.exp (z * L) - 1‖ ≤ 2 := (norm_sub_le _ 1).trans (by rw [norm_one]; linarith)
    have h2n : ‖3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L)‖ ≤ 4 + 2 * α := by
      have ha3 : ‖(3 : ℂ) - (α : ℂ)‖ ≤ 3 + α := by
        rw [show (3 : ℂ) - (α : ℂ) = ((3 - α : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have ha1 : ‖(1 : ℂ) + (α : ℂ)‖ = 1 + α := by
        rw [show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, ha1]
      nlinarith
    exact (mul_le_mul h1n h2n (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [mathbbH_of_not_mem h1]
    have h1n : ‖1 - Complex.exp (z * L)‖ ≤ 2 := (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)
    linarith

/-! ### 2. Boundary Coefficient Solver $(A, B, C)$ and Bounds -/

/-- Boundary coefficients $(A, B, C)$ for the homogeneous exponential part of the left-half-plane
resolvent ansatz (eq. `(3.15)` `\label{U12}`). -/
structure LeftCoeffs where
  /-- Coefficient $A$ of $e^{zx}$ on the half-line edge $R_1$. -/
  A : ℂ
  /-- Coefficient $B$ of $e^{zx}$ on the loop edge $R_2$. -/
  B : ℂ
  /-- Coefficient $C$ of $e^{-zx}$ on the loop edge $R_2$. -/
  C : ℂ

/-- Explicit closed-form solution $(A, B, C)$ to the left-half-plane boundary system
`\mathcal{M}_\alpha(z)(A, B, C)^T = \mathrm{rhs}` (eqs. `(3.20)`–`(3.26)`). -/
def computeLeftCoeffs (α L : ℝ) (z tb tgp tgm : ℂ) : LeftCoeffs :=
  let ev := Complex.exp (z * L)
  let emv := Complex.exp (-z * L)
  let E := emv - 1
  let D := 3 - (α : ℂ) - (1 + (α : ℂ)) * ev
  if α = 1 then
    { A := (tgp + ev * tgm + 2 * ev * tb) / (1 - ev)
      B := (ev * tgm + tb) / (1 - ev)
      C := ev * (tgp + tb) / (1 - ev) }
  else
    { A := (2 * tgp + 2 * ev * tgm + ((3 + (α : ℂ)) * ev + (α : ℂ) - 1) * tb) / D
      B := (((α : ℂ) - 1) * (emv * tgp - ev * tgm) + E * (2 * ev * tgm + 2 * tb)) / (E * D)
      C := (((α : ℂ) - 1) * ev * (tgm - tgp) + E * (2 * ev * tgp + 2 * ev * tb)) / (E * D) }

theorem computeLeftCoeffs_system {α L : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {z : ℂ}
    (hz : z ∈ leftHalfPlaneReg α L) (tb tgp tgm : ℂ) :
    let c := computeLeftCoeffs α L z tb tgp tgm
    let ev := Complex.exp (z * L)
    let emv := Complex.exp (-z * L)
    c.A + tb = c.B + c.C + tgp ∧
    c.A + tb = c.B * ev + c.C * emv + ev * tgm ∧
    (c.A - tb) + (c.B - c.C - tgp) - (c.B * ev - c.C * emv + ev * tgm) =
      (α : ℂ) * (c.A + tb) := by
  have hnorm : ‖Complex.exp (z * L)‖ < 1 := norm_exp_mul_L_lt_one hL hz.1
  have h1ev : 1 - Complex.exp (z * L) ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.1 h0).symm, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hdet : (charMatrixNeg α L z).det ≠ 0 := fun h0 ↦
    hz.2 ((det_charMatrixNeg_eq_zero_iff hL hα hz.1).1 h0)
  have hev_emv : Complex.exp (z * L) * Complex.exp (-z * L) = 1 := by
    rw [← Complex.exp_add]; simp
  have hED_eq : (Complex.exp (-z * L) - 1) * (3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L)) =
      (charMatrixNeg α L z).det := by
    rw [det_charMatrixNeg, neg_mul, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero (z * L)]; ring
  by_cases ha1 : α = 1
  · subst ha1
    simp only [computeLeftCoeffs, ite_true, Complex.ofReal_one, one_mul, neg_mul, Complex.exp_neg]
    field_simp [h1ev, Complex.exp_ne_zero (z * L)]
    refine ⟨by ring, by ring, by ring⟩
  · have hED : (Complex.exp (-z * L) - 1) *
        (3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L)) ≠ 0 := hED_eq ▸ hdet
    dsimp only [computeLeftCoeffs]
    rw [ite_eq_right ha1]
    dsimp only
    rw [neg_mul, Complex.exp_neg] at hED ⊢
    set E : ℂ := (Complex.exp (z * L))⁻¹ - 1
    set D : ℂ := 3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L)
    have hD0 : D ≠ 0 := (mul_ne_zero_iff.1 hED).2
    have hCA : ∀ x : ℂ, (x / D) * (E * D) = x * E := fun x ↦ by
      rw [mul_comm E D, ← mul_assoc, div_mul_cancel₀ _ hD0]
    have hCED : ∀ x : ℂ, (x / (E * D)) * (E * D) = x := fun x ↦ div_mul_cancel₀ _ hED
    have hCEDm : ∀ x y : ℂ, (x / (E * D) * y) * (E * D) = x * y := fun x y ↦ by
      rw [mul_right_comm, hCED]
    refine ⟨mul_right_cancel₀ hED ?_, mul_right_cancel₀ hED ?_, mul_right_cancel₀ hED ?_⟩ <;>
    · simp only [add_mul, sub_mul, mul_assoc (α : ℂ), hCA, hCED, hCEDm]
      dsimp only [E, D]
      field_simp [Complex.exp_ne_zero (z * L)]
      ring

/-- Explicit uniform upper-bound constant $C_{\alpha, L, M} \ge 0$ controlling the boundary
coefficients $(A, B, C)$ on $\{z \in \mathbb{C}^-_{p,\alpha} : |z| \le M\}$. -/
def leftCoeffBoundConst (α L M : ℝ) : ℝ :=
  if 1 < α ∧ α ≠ 3 then
    (12 + 4 * α + 4 * Real.exp (M * L)) * (Real.exp (M * L) + 1)
  else if α = 1 then 8
  else if α = 3 then (16 + 4 * Real.exp (M * L)) * Real.exp (M * L)
  else (16 + 4 * α + 4 * Real.exp (M * L)) / (1 - α)

theorem leftCoeffBoundConst_nonneg {α L M : ℝ} (hα : 0 ≤ α) :
    0 ≤ leftCoeffBoundConst α L M := by
  dsimp only [leftCoeffBoundConst]
  split_ifs with h1 h2 h3
  · positivity
  · norm_num
  · positivity
  · have ha_lt1 : α < 1 := lt_of_le_of_ne (not_lt.1 fun hgt ↦ h1 ⟨hgt, h3⟩) h2
    have h1ma : 0 < 1 - α := sub_pos.2 ha_lt1
    positivity

private theorem exp_neg_mul_L_le {L M : ℝ} (hL : 0 < L) {z : ℂ}
    (hzM : ‖z‖ ≤ M) : ‖Complex.exp (-z * L)‖ ≤ Real.exp (M * L) := by
  have hzre : -M ≤ z.re := by linarith [(abs_le.1 ((Complex.abs_re_le_norm z).trans hzM)).1]
  rw [Complex.norm_exp, show (-z * (L : ℂ)).re = -z.re * L by simp [Complex.mul_re]]
  exact Real.exp_le_exp.2 (by nlinarith)

private theorem one_le_exp_neg_mul_L {L : ℝ} (_hL : 0 < L) {z : ℂ} (hz : z.re < 0) :
    1 ≤ ‖Complex.exp (-z * L)‖ := by
  rw [Complex.norm_exp, show (-z * (L : ℂ)).re = -z.re * L by simp [Complex.mul_re]]
  exact Real.one_le_exp (by nlinarith [hz])

private theorem norm_coe_sub_one (α : ℝ) : ‖(α : ℂ) - 1‖ = |α - 1| := by
  rw [show (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_E_le_exp {L M : ℝ} (hL : 0 < L) {z : ℂ} (hzM : ‖z‖ ≤ M) :
    ‖Complex.exp (-z * L) - 1‖ ≤ Real.exp (M * L) + 1 :=
  (norm_sub_le _ 1).trans (by linarith [norm_one (α := ℂ), exp_neg_mul_L_le hL hzM])

private theorem norm_numA_le {α L : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {z : ℂ} (hz : z.re < 0)
    (tb tgp tgm : ℂ) :
    ‖2 * tgp + 2 * Complex.exp (z * L) * tgm +
      ((3 + (α : ℂ)) * Complex.exp (z * L) + (α : ℂ) - 1) * tb‖ ≤
      (6 + 2 * α) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz).le
  have hc : ‖(3 + (α : ℂ)) * Complex.exp (z * L) + (α : ℂ) - 1‖ ≤ 3 + α + |α - 1| := by
    have : (3 + (α : ℂ)) * Complex.exp (z * L) + (α : ℂ) - 1 =
        (3 + (α : ℂ)) * Complex.exp (z * L) + ((α : ℂ) - 1) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, show (3 + (α : ℂ)) = ((3 + α : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_coe_sub_one]
    nlinarith
  have hc2 : 3 + α + |α - 1| ≤ 4 + 2 * α := by
    rcases abs_cases (α - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have h12 : ‖2 * tgp + 2 * Complex.exp (z * L) * tgm‖ ≤ 2 * (‖tgp‖ + ‖tgm‖) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat]
    have hmul : 2 * ‖Complex.exp (z * L)‖ * ‖tgm‖ ≤ 2 * ‖tgm‖ := by
      have := mul_le_mul_of_nonneg_left hev_le zero_le_two
      nlinarith [norm_nonneg tgm]
    linarith
  have h3 : ‖((3 + (α : ℂ)) * Complex.exp (z * L) + (α : ℂ) - 1) * tb‖ ≤
      (4 + 2 * α) * ‖tb‖ := by
    rw [norm_mul]
    exact mul_le_mul (hc.trans hc2) le_rfl (norm_nonneg tb) (by positivity)
  refine (norm_add_le _ _).trans ?_
  calc
    ‖2 * tgp + 2 * Complex.exp (z * L) * tgm‖ +
        ‖((3 + (α : ℂ)) * Complex.exp (z * L) + (α : ℂ) - 1) * tb‖
        ≤ 2 * (‖tgp‖ + ‖tgm‖) + (4 + 2 * α) * ‖tb‖ := add_le_add h12 h3
    _ ≤ (6 + 2 * α) * (‖tgp‖ + ‖tgm‖) + (6 + 2 * α) * ‖tb‖ := by gcongr <;> linarith
    _ = (6 + 2 * α) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by ring

private theorem norm_numB_le {α L M : ℝ} (hL : 0 < L) (hM : 0 < M) {z : ℂ} (hz : z.re < 0)
    (hzM : ‖z‖ ≤ M) (tb tgp tgm : ℂ) :
    ‖((α : ℂ) - 1) * (Complex.exp (-z * L) * tgp - Complex.exp (z * L) * tgm) +
      (Complex.exp (-z * L) - 1) * (2 * Complex.exp (z * L) * tgm + 2 * tb)‖ ≤
      (|α - 1| * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz).le
  have hexp1 : 1 ≤ Real.exp (M * L) := Real.one_le_exp (mul_nonneg hM.le hL.le)
  have htg_le2 : ‖Complex.exp (-z * L) * tgp - Complex.exp (z * L) * tgm‖ ≤
      Real.exp (M * L) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖Complex.exp (-z * L)‖ * ‖tgp‖ ≤ Real.exp (M * L) * ‖tgp‖ :=
      mul_le_mul_of_nonneg_right (exp_neg_mul_L_le hL hzM) (norm_nonneg tgp)
    have h2 : ‖Complex.exp (z * L)‖ * ‖tgm‖ ≤ Real.exp (M * L) * ‖tgm‖ :=
      mul_le_mul (hev_le.trans hexp1) le_rfl (norm_nonneg tgm) (Real.exp_pos _).le
    have hsum : ‖tgp‖ + ‖tgm‖ ≤ ‖tgp‖ + ‖tgm‖ + ‖tb‖ := by linarith [norm_nonneg tb]
    calc
      ‖Complex.exp (-z * L)‖ * ‖tgp‖ + ‖Complex.exp (z * L)‖ * ‖tgm‖
          ≤ Real.exp (M * L) * ‖tgp‖ + Real.exp (M * L) * ‖tgm‖ := add_le_add h1 h2
      _ = Real.exp (M * L) * (‖tgp‖ + ‖tgm‖) := by ring
      _ ≤ Real.exp (M * L) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
  have htermB2 : ‖2 * Complex.exp (z * L) * tgm + 2 * tb‖ ≤ 2 * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat]
    have h1d : 2 * ‖Complex.exp (z * L)‖ * ‖tgm‖ ≤ 2 * ‖tgm‖ := by
      have := mul_le_mul_of_nonneg_left hev_le zero_le_two
      nlinarith [norm_nonneg tgm]
    linarith [norm_nonneg tgp]
  have h1b : ‖((α : ℂ) - 1) * (Complex.exp (-z * L) * tgp - Complex.exp (z * L) * tgm)‖ ≤
      |α - 1| * Real.exp (M * L) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
    rw [norm_mul, norm_coe_sub_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left htg_le2 (abs_nonneg _)
  have h2b : ‖(Complex.exp (-z * L) - 1) * (2 * Complex.exp (z * L) * tgm + 2 * tb)‖ ≤
      (Real.exp (M * L) + 1) * (2 * (‖tgp‖ + ‖tgm‖ + ‖tb‖)) := by
    rw [norm_mul]
    exact mul_le_mul (norm_E_le_exp hL hzM) htermB2 (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (by linarith)

private theorem norm_numC_le {α L M : ℝ} (hL : 0 < L) {z : ℂ} (hz : z.re < 0)
    (hzM : ‖z‖ ≤ M) (tb tgp tgm : ℂ) :
    ‖((α : ℂ) - 1) * Complex.exp (z * L) * (tgm - tgp) +
      (Complex.exp (-z * L) - 1) * (2 * Complex.exp (z * L) * tgp +
        2 * Complex.exp (z * L) * tb)‖ ≤
      (|α - 1| + 2 * (Real.exp (M * L) + 1)) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz).le
  have htg_le1 : ‖tgm - tgp‖ ≤ ‖tgp‖ + ‖tgm‖ + ‖tb‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_nonneg tb])
  have htermC2 : ‖2 * Complex.exp (z * L) * tgp + 2 * Complex.exp (z * L) * tb‖ ≤
      2 * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat]
    have h1d : 2 * ‖Complex.exp (z * L)‖ * ‖tgp‖ ≤ 2 * ‖tgp‖ := by
      have := mul_le_mul_of_nonneg_left hev_le zero_le_two
      nlinarith [norm_nonneg tgp]
    have h2d : 2 * ‖Complex.exp (z * L)‖ * ‖tb‖ ≤ 2 * ‖tb‖ := by
      have := mul_le_mul_of_nonneg_left hev_le zero_le_two
      nlinarith [norm_nonneg tb]
    linarith [norm_nonneg tgm]
  have h1c : ‖((α : ℂ) - 1) * Complex.exp (z * L) * (tgm - tgp)‖ ≤
      |α - 1| * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
    rw [norm_mul, norm_mul, norm_coe_sub_one]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hev_le) htg_le1
      (norm_nonneg _) (abs_nonneg _)
  have h2c : ‖(Complex.exp (-z * L) - 1) *
        (2 * Complex.exp (z * L) * tgp + 2 * Complex.exp (z * L) * tb)‖ ≤
      (Real.exp (M * L) + 1) * (2 * (‖tgp‖ + ‖tgm‖ + ‖tb‖)) := by
    rw [norm_mul]
    exact mul_le_mul (norm_E_le_exp hL hzM) htermC2 (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (by linarith)

private theorem norm_computeLeftCoeffs_gt1_ne3 {α L M : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3)
    (hM : 0 < M) {z : ℂ} (hz : z ∈ leftHalfPlaneReg α L) (hzM : ‖z‖ ≤ M) (tb tgp tgm : ℂ) :
    let c := computeLeftCoeffs α L z tb tgp tgm
    ‖c.A‖ + ‖c.B‖ + ‖c.C‖ ≤
      ((12 + 4 * α + 4 * Real.exp (M * L)) * (Real.exp (M * L) + 1) / mathbbH α L z) *
        (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  intro c
  have hα_nonneg : 0 ≤ α := by linarith [hα.1]
  have hHz : 0 < mathbbH α L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL hα_nonneg hz
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz.1).le
  have hemv_le : ‖Complex.exp (-z * L)‖ ≤ Real.exp (M * L) := exp_neg_mul_L_le hL hzM
  have hE_le : ‖Complex.exp (-z * L) - 1‖ ≤ Real.exp (M * L) + 1 :=
    (norm_sub_le _ 1).trans (by linarith [norm_one (α := ℂ), hemv_le])
  set E : ℂ := Complex.exp (-z * L) - 1
  set D : ℂ := 3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L)
  set T : ℝ := ‖tgp‖ + ‖tgm‖ + ‖tb‖
  have hT : 0 ≤ T := by positivity
  have ha1 : α ≠ 1 := hα.1.ne'
  have hcA : c.A = (2 * tgp + 2 * Complex.exp (z * L) * tgm +
      ((3 + (α : ℂ)) * Complex.exp (z * L) + (α : ℂ) - 1) * tb) / D := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1]
  have hcB : c.B = (((α : ℂ) - 1) * (Complex.exp (-z * L) * tgp - Complex.exp (z * L) * tgm) +
      E * (2 * Complex.exp (z * L) * tgm + 2 * tb)) / (E * D) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1]
  have hcC : c.C = (((α : ℂ) - 1) * Complex.exp (z * L) * (tgm - tgp) +
      E * (2 * Complex.exp (z * L) * tgp + 2 * Complex.exp (z * L) * tb)) / (E * D) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1]
  have hH_le_ED : mathbbH α L z ≤ ‖E * D‖ := by
    rw [mathbbH_of_mem hα]
    have hev_emv : Complex.exp (z * L) * Complex.exp (-z * L) = 1 := by
      rw [← Complex.exp_add]; simp
    have hsub : Complex.exp (z * L) - 1 = -(Complex.exp (z * L) * E) := by
      dsimp only [E]; linear_combination hev_emv
    rw [hsub, neg_mul, mul_assoc, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hev_le
  have hED_pos : 0 < ‖E * D‖ := hHz.trans_le hH_le_ED
  have hD_pos : 0 < ‖D‖ := pos_of_mul_pos_right (by simpa [norm_mul] using hED_pos) (norm_nonneg E)
  have hinv_ED : ‖E * D‖⁻¹ ≤ (mathbbH α L z)⁻¹ := inv_anti₀ hHz hH_le_ED
  have hinv_D : ‖D‖⁻¹ ≤ (Real.exp (M * L) + 1) * (mathbbH α L z)⁻¹ := by
    have h1d : ‖D‖⁻¹ ≤ (Real.exp (M * L) + 1) * ‖E * D‖⁻¹ := by
      rw [le_mul_inv_iff₀ hED_pos,
        show ‖D‖⁻¹ * ‖E * D‖ = ‖E‖ * (‖D‖⁻¹ * ‖D‖) by rw [norm_mul]; ring,
        inv_mul_cancel₀ hD_pos.ne', mul_one]
      exact hE_le
    exact h1d.trans (mul_le_mul_of_nonneg_left hinv_ED (by positivity))
  have ha1_abs : |α - 1| = α - 1 := abs_of_pos (sub_pos.2 hα.1)
  have ha1_nonneg : 0 ≤ α - 1 := sub_nonneg.2 hα.1.le
  have hnumA := norm_numA_le (α := α) hL hα_nonneg hz.1 tb tgp tgm
  have hnumB := ha1_abs ▸ norm_numB_le (α := α) hL hM hz.1 hzM tb tgp tgm
  have hnumC := ha1_abs ▸ norm_numC_le (α := α) hL hz.1 hzM tb tgp tgm
  have hA : ‖c.A‖ ≤ (6 + 2 * α) * T * ((Real.exp (M * L) + 1) * (mathbbH α L z)⁻¹) := by
    rw [hcA, norm_div]
    exact mul_le_mul hnumA hinv_D (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hB : ‖c.B‖ ≤ ((α - 1) * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * T *
      (mathbbH α L z)⁻¹ := by
    rw [hcB, norm_div]
    exact mul_le_mul hnumB hinv_ED (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hC : ‖c.C‖ ≤ ((α - 1) + 2 * (Real.exp (M * L) + 1)) * T * (mathbbH α L z)⁻¹ := by
    rw [hcC, norm_div]
    exact mul_le_mul hnumC hinv_ED (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hexp1 : 1 ≤ Real.exp (M * L) := Real.one_le_exp (mul_nonneg hM.le hL.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hHz]
  have hmul : (‖c.A‖ + ‖c.B‖ + ‖c.C‖) * mathbbH α L z ≤
      ((6 + 2 * α) * (Real.exp (M * L) + 1) +
        ((α - 1) * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) +
        ((α - 1) + 2 * (Real.exp (M * L) + 1))) * T := by
    have h1a := mul_le_mul_of_nonneg_right (add_le_add (add_le_add hA hB) hC) hHz.le
    refine h1a.trans_eq ?_
    field_simp [hHz.ne']
  refine hmul.trans (mul_le_mul_of_nonneg_right ?_ hT)
  nlinarith [hα.1]

private theorem norm_computeLeftCoeffs_one {L : ℝ} (hL : 0 < L)
    {z : ℂ} (hz : z ∈ leftHalfPlaneReg 1 L) (tb tgp tgm : ℂ) :
    let c := computeLeftCoeffs 1 L z tb tgp tgm
    ‖c.A‖ + ‖c.B‖ + ‖c.C‖ ≤ (8 / mathbbH 1 L z) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  intro c
  have hHz : 0 < mathbbH 1 L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL zero_le_one hz
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz.1).le
  have hnot : ¬ (1 < (1 : ℝ) ∧ (1 : ℝ) ≠ 3) := by norm_num
  have hHeq : mathbbH 1 L z = ‖1 - Complex.exp (z * L)‖ := mathbbH_of_not_mem hnot z
  set T : ℝ := ‖tgp‖ + ‖tgm‖ + ‖tb‖
  have hT_def : T = ‖tgp‖ + ‖tgm‖ + ‖tb‖ := rfl
  have hcA : c.A = (tgp + Complex.exp (z * L) * tgm + 2 * Complex.exp (z * L) * tb) /
      (1 - Complex.exp (z * L)) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_left rfl]
  have hcB : c.B = (Complex.exp (z * L) * tgm + tb) / (1 - Complex.exp (z * L)) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_left rfl]
  have hcC : c.C = Complex.exp (z * L) * (tgp + tb) / (1 - Complex.exp (z * L)) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_left rfl]
  have hA : ‖c.A‖ ≤ 4 * T * (mathbbH 1 L z)⁻¹ := by
    rw [hcA, norm_div, ← hHeq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h12 : ‖tgp + Complex.exp (z * L) * tgm‖ ≤ ‖tgp‖ + ‖tgm‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      linarith [mul_le_of_le_one_left (norm_nonneg tgm) hev_le]
    have h3 : ‖2 * Complex.exp (z * L) * tb‖ ≤ 2 * ‖tb‖ := by
      simp only [norm_mul, Complex.norm_ofNat]
      have := mul_le_mul_of_nonneg_left hev_le zero_le_two
      nlinarith [norm_nonneg tb]
    have hsum : ‖tgp‖ + ‖tgm‖ + 2 * ‖tb‖ ≤ 4 * T := by
      linarith [hT_def, norm_nonneg tgp, norm_nonneg tgm, norm_nonneg tb]
    exact (norm_add_le _ _).trans ((add_le_add h12 h3).trans hsum)
  have hB : ‖c.B‖ ≤ 2 * T * (mathbbH 1 L z)⁻¹ := by
    rw [hcB, norm_div, ← hHeq]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul]
    have : ‖Complex.exp (z * L)‖ * ‖tgm‖ ≤ ‖tgm‖ := mul_le_of_le_one_left (norm_nonneg tgm) hev_le
    linarith [hT_def, norm_nonneg tgp, norm_nonneg tgm, norm_nonneg tb]
  have hC : ‖c.C‖ ≤ 2 * T * (mathbbH 1 L z)⁻¹ := by
    rw [hcC, norm_div, ← hHeq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [norm_mul]
    refine (mul_le_mul hev_le (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans ?_
    linarith [hT_def, norm_nonneg tgm, norm_nonneg tgp, norm_nonneg tb]
  rw [div_eq_mul_inv]
  calc
    ‖c.A‖ + ‖c.B‖ + ‖c.C‖ ≤ 4 * T * (mathbbH 1 L z)⁻¹ + 2 * T * (mathbbH 1 L z)⁻¹ +
        2 * T * (mathbbH 1 L z)⁻¹ := add_le_add (add_le_add hA hB) hC
    _ = 8 * (mathbbH 1 L z)⁻¹ * T := by ring

private theorem norm_computeLeftCoeffs_three {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    {z : ℂ} (hz : z ∈ leftHalfPlaneReg 3 L) (hzM : ‖z‖ ≤ M) (tb tgp tgm : ℂ) :
    let c := computeLeftCoeffs 3 L z tb tgp tgm
    ‖c.A‖ + ‖c.B‖ + ‖c.C‖ ≤
      (((16 + 4 * Real.exp (M * L)) * Real.exp (M * L)) / mathbbH 3 L z) *
        (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  intro c
  have hHz : 0 < mathbbH 3 L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL (by norm_num) hz
  have hzre : -M ≤ z.re := by linarith [(abs_le.1 ((Complex.abs_re_le_norm z).trans hzM)).1]
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz.1).le
  have hev_ge : Real.exp (-M * L) ≤ ‖Complex.exp (z * L)‖ := by
    rw [Complex.norm_exp, show (z * (L : ℂ)).re = z.re * L by simp [Complex.mul_re]]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hemv_ge : 1 ≤ ‖Complex.exp (-z * L)‖ := one_le_exp_neg_mul_L hL hz.1
  have hnot : ¬ (1 < (3 : ℝ) ∧ (3 : ℝ) ≠ 3) := by norm_num
  have hHeq : mathbbH 3 L z = ‖1 - Complex.exp (z * L)‖ := mathbbH_of_not_mem hnot z
  have hH_le2 : mathbbH 3 L z ≤ 2 := by
    rw [hHeq]; refine (norm_sub_le 1 _).trans ?_; rw [norm_one]; linarith
  set E : ℂ := Complex.exp (-z * L) - 1
  set D : ℂ := 3 - (3 : ℂ) - (1 + (3 : ℂ)) * Complex.exp (z * L)
  set T : ℝ := ‖tgp‖ + ‖tgm‖ + ‖tb‖
  have hT : 0 ≤ T := by positivity
  have hH_le_E : mathbbH 3 L z ≤ ‖E‖ := by
    rw [hHeq]
    have heq : E = Complex.exp (-z * L) * (1 - Complex.exp (z * L)) := by
      dsimp only [E]
      have hev_emv : Complex.exp (z * L) * Complex.exp (-z * L) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination hev_emv
    rw [heq, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hemv_ge
  have ha1 : (3 : ℝ) ≠ 1 := by norm_num
  have h3_cast : ((3 : ℝ) : ℂ) = 3 := Complex.ofReal_ofNat 3
  have hcA : c.A = (2 * tgp + 2 * Complex.exp (z * L) * tgm +
      ((3 + (3 : ℂ)) * Complex.exp (z * L) + (3 : ℂ) - 1) * tb) / D := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1, h3_cast]
  have hcB : c.B = (((3 : ℂ) - 1) * (Complex.exp (-z * L) * tgp - Complex.exp (z * L) * tgm) +
      E * (2 * Complex.exp (z * L) * tgm + 2 * tb)) / (E * D) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1, h3_cast]
  have hcC : c.C = (((3 : ℂ) - 1) * Complex.exp (z * L) * (tgm - tgp) +
      E * (2 * Complex.exp (z * L) * tgp + 2 * Complex.exp (z * L) * tb)) / (E * D) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1, h3_cast]
  have hDeq : D = -4 * Complex.exp (z * L) := by dsimp only [D]; ring
  have hD_ge : 4 * Real.exp (-M * L) ≤ ‖D‖ := by
    rw [hDeq, norm_mul, norm_neg, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hev_ge (by norm_num)
  have hinv_D1 : ‖D‖⁻¹ ≤ Real.exp (M * L) / 4 := by
    calc
      ‖D‖⁻¹ ≤ (4 * Real.exp (-M * L))⁻¹ := inv_anti₀ (by positivity) hD_ge
      _ = Real.exp (M * L) / 4 := by
          rw [mul_inv, show -M * L = -(M * L) by ring, Real.exp_neg, inv_inv]; ring
  have hinv_D : ‖D‖⁻¹ ≤ (Real.exp (M * L) / 2) * (mathbbH 3 L z)⁻¹ := by
    have h2d : (1 : ℝ) ≤ 2 * (mathbbH 3 L z)⁻¹ := by
      rw [← mul_inv_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
      exact (inv_anti₀ hHz hH_le2).trans_eq' (by norm_num)
    calc
      ‖D‖⁻¹ ≤ Real.exp (M * L) / 4 := hinv_D1
      _ = (Real.exp (M * L) / 4) * 1 := (mul_one _).symm
      _ ≤ (Real.exp (M * L) / 4) * (2 * (mathbbH 3 L z)⁻¹) :=
        mul_le_mul_of_nonneg_left h2d (by positivity)
      _ = (Real.exp (M * L) / 2) * (mathbbH 3 L z)⁻¹ := by ring
  have hinv_ED : ‖E * D‖⁻¹ ≤ (Real.exp (M * L) / 4) * (mathbbH 3 L z)⁻¹ := by
    rw [norm_mul, mul_inv]
    have h1e : ‖E‖⁻¹ ≤ (mathbbH 3 L z)⁻¹ := inv_anti₀ hHz hH_le_E
    exact (mul_le_mul h1e hinv_D1 (by positivity) (by positivity)).trans_eq (by ring)
  have ha31 : |(3 : ℝ) - 1| = 2 := by norm_num
  have hnumA : ‖2 * tgp + 2 * Complex.exp (z * L) * tgm +
      ((3 + (3 : ℂ)) * Complex.exp (z * L) + (3 : ℂ) - 1) * tb‖ ≤ 12 * T := by
    have h0 := norm_numA_le (α := 3) hL (by norm_num) hz.1 tb tgp tgm
    rw [h3_cast] at h0
    exact h0.trans_eq (by ring)
  have hnumB : ‖((3 : ℂ) - 1) * (Complex.exp (-z * L) * tgp - Complex.exp (z * L) * tgm) +
      E * (2 * Complex.exp (z * L) * tgm + 2 * tb)‖ ≤
      (2 * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * T := by
    have h0 := norm_numB_le (α := 3) hL hM hz.1 hzM tb tgp tgm
    rw [h3_cast, ha31] at h0
    exact h0
  have hnumC : ‖((3 : ℂ) - 1) * Complex.exp (z * L) * (tgm - tgp) +
      E * (2 * Complex.exp (z * L) * tgp + 2 * Complex.exp (z * L) * tb)‖ ≤
      (2 + 2 * (Real.exp (M * L) + 1)) * T := by
    have h0 := norm_numC_le (α := 3) hL hz.1 hzM tb tgp tgm
    rw [h3_cast, ha31] at h0
    exact h0
  have hA : ‖c.A‖ ≤ 12 * T * ((Real.exp (M * L) / 2) * (mathbbH 3 L z)⁻¹) := by
    rw [hcA, norm_div]
    exact mul_le_mul hnumA hinv_D (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hB : ‖c.B‖ ≤ (2 * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * T *
      ((Real.exp (M * L) / 4) * (mathbbH 3 L z)⁻¹) := by
    rw [hcB, norm_div]
    exact mul_le_mul hnumB hinv_ED (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hC : ‖c.C‖ ≤ (2 + 2 * (Real.exp (M * L) + 1)) * T *
      ((Real.exp (M * L) / 4) * (mathbbH 3 L z)⁻¹) := by
    rw [hcC, norm_div]
    exact mul_le_mul hnumC hinv_ED (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hexp1 : 1 ≤ Real.exp (M * L) := Real.one_le_exp (mul_nonneg hM.le hL.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hHz]
  have hmul : (‖c.A‖ + ‖c.B‖ + ‖c.C‖) * mathbbH 3 L z ≤
      (12 * (Real.exp (M * L) / 2) +
        (2 * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * (Real.exp (M * L) / 4) +
        (2 + 2 * (Real.exp (M * L) + 1)) * (Real.exp (M * L) / 4)) * T := by
    have h1a := mul_le_mul_of_nonneg_right (add_le_add (add_le_add hA hB) hC) hHz.le
    refine h1a.trans_eq ?_
    field_simp [hHz.ne']
  refine hmul.trans (mul_le_mul_of_nonneg_right ?_ hT)
  nlinarith

private theorem norm_computeLeftCoeffs_lt1 {α L M : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (ha_lt1 : α < 1)
    {z : ℂ} (hz : z ∈ leftHalfPlaneReg α L) (hzM : ‖z‖ ≤ M) (hM : 0 < M) (tb tgp tgm : ℂ) :
    let c := computeLeftCoeffs α L z tb tgp tgm
    ‖c.A‖ + ‖c.B‖ + ‖c.C‖ ≤
      (((16 + 4 * α + 4 * Real.exp (M * L)) / (1 - α)) / mathbbH α L z) *
        (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  intro c
  have hHz : 0 < mathbbH α L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL hα hz
  have hev_le : ‖Complex.exp (z * L)‖ ≤ 1 := (norm_exp_mul_L_lt_one hL hz.1).le
  have hemv_ge : 1 ≤ ‖Complex.exp (-z * L)‖ := one_le_exp_neg_mul_L hL hz.1
  have hnot : ¬ (1 < α ∧ α ≠ 3) := fun h ↦ by linarith [h.1]
  have hHeq : mathbbH α L z = ‖1 - Complex.exp (z * L)‖ := mathbbH_of_not_mem hnot z
  have hH_le2 : mathbbH α L z ≤ 2 := by
    rw [hHeq]; refine (norm_sub_le 1 _).trans ?_; rw [norm_one]; linarith
  set E : ℂ := Complex.exp (-z * L) - 1
  set D : ℂ := 3 - (α : ℂ) - (1 + (α : ℂ)) * Complex.exp (z * L)
  set T : ℝ := ‖tgp‖ + ‖tgm‖ + ‖tb‖
  have hT : 0 ≤ T := by positivity
  have hH_le_E : mathbbH α L z ≤ ‖E‖ := by
    rw [hHeq]
    have heq : E = Complex.exp (-z * L) * (1 - Complex.exp (z * L)) := by
      dsimp only [E]
      have hev_emv : Complex.exp (z * L) * Complex.exp (-z * L) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination hev_emv
    rw [heq, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hemv_ge
  have ha1 : α ≠ 1 := ha_lt1.ne
  have hcA : c.A = (2 * tgp + 2 * Complex.exp (z * L) * tgm +
      ((3 + (α : ℂ)) * Complex.exp (z * L) + (α : ℂ) - 1) * tb) / D := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1]
  have hcB : c.B = (((α : ℂ) - 1) * (Complex.exp (-z * L) * tgp - Complex.exp (z * L) * tgm) +
      E * (2 * Complex.exp (z * L) * tgm + 2 * tb)) / (E * D) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1]
  have hcC : c.C = (((α : ℂ) - 1) * Complex.exp (z * L) * (tgm - tgp) +
      E * (2 * Complex.exp (z * L) * tgp + 2 * Complex.exp (z * L) * tb)) / (E * D) := by
    dsimp only [c, computeLeftCoeffs]; rw [ite_eq_right ha1]
  have h1ma : 0 < 1 - α := sub_pos.2 ha_lt1
  have hD_ge : 2 * (1 - α) ≤ ‖D‖ := by
    have hD_diff : (3 - (α : ℂ)) - D = (1 + (α : ℂ)) * Complex.exp (z * L) := by
      dsimp only [D]; ring
    have hsub : ‖(3 - (α : ℂ)) - D‖ ≤ 1 + α := by
      rw [hD_diff, norm_mul, show 1 + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have h3a : ‖(3 : ℂ) - (α : ℂ)‖ = 3 - α := by
      rw [show (3 : ℂ) - (α : ℂ) = ((3 - α : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hle := norm_sub_norm_le (3 - (α : ℂ)) ((1 + (α : ℂ)) * Complex.exp (z * L))
    rw [show (3 - (α : ℂ)) - (1 + (α : ℂ)) * Complex.exp (z * L) = D from rfl, h3a,
      ← hD_diff] at hle
    linarith
  have hinv_D1 : ‖D‖⁻¹ ≤ 1 / (2 * (1 - α)) :=
    (inv_anti₀ (by positivity) hD_ge).trans_eq (one_div _).symm
  have hinv_D : ‖D‖⁻¹ ≤ (1 / (1 - α)) * (mathbbH α L z)⁻¹ := by
    have h2d : (1 : ℝ) ≤ 2 * (mathbbH α L z)⁻¹ := by
      rw [← mul_inv_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
      exact (inv_anti₀ hHz hH_le2).trans_eq' (by norm_num)
    calc
      ‖D‖⁻¹ ≤ 1 / (2 * (1 - α)) := hinv_D1
      _ = (1 / (2 * (1 - α))) * 1 := (mul_one _).symm
      _ ≤ (1 / (2 * (1 - α))) * (2 * (mathbbH α L z)⁻¹) :=
        mul_le_mul_of_nonneg_left h2d (by positivity)
      _ = (1 / (1 - α)) * (mathbbH α L z)⁻¹ := by field_simp
  have hinv_ED : ‖E * D‖⁻¹ ≤ (1 / (2 * (1 - α))) * (mathbbH α L z)⁻¹ := by
    rw [norm_mul, mul_inv]
    have h1e : ‖E‖⁻¹ ≤ (mathbbH α L z)⁻¹ := inv_anti₀ hHz hH_le_E
    exact (mul_le_mul h1e hinv_D1 (by positivity) (by positivity)).trans_eq (by ring)
  have habs1a : |α - 1| = 1 - α := by rw [abs_of_neg (sub_neg.2 ha_lt1)]; ring
  have hnumA := norm_numA_le (α := α) hL hα hz.1 tb tgp tgm
  have hnumB := habs1a ▸ norm_numB_le (α := α) hL hM hz.1 hzM tb tgp tgm
  have hnumC := habs1a ▸ norm_numC_le (α := α) hL hz.1 hzM tb tgp tgm
  have hA : ‖c.A‖ ≤ (6 + 2 * α) * T * ((1 / (1 - α)) * (mathbbH α L z)⁻¹) := by
    rw [hcA, norm_div]
    exact mul_le_mul hnumA hinv_D (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hB : ‖c.B‖ ≤ ((1 - α) * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * T *
      ((1 / (2 * (1 - α))) * (mathbbH α L z)⁻¹) := by
    rw [hcB, norm_div]
    exact mul_le_mul hnumB hinv_ED (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  have hC : ‖c.C‖ ≤ ((1 - α) + 2 * (Real.exp (M * L) + 1)) * T *
      ((1 / (2 * (1 - α))) * (mathbbH α L z)⁻¹) := by
    rw [hcC, norm_div]
    exact mul_le_mul hnumC hinv_ED (inv_nonneg.2 (norm_nonneg _)) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hHz]
  have hmul : (‖c.A‖ + ‖c.B‖ + ‖c.C‖) * mathbbH α L z ≤
      ((6 + 2 * α) * (1 / (1 - α)) +
        ((1 - α) * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * (1 / (2 * (1 - α))) +
        ((1 - α) + 2 * (Real.exp (M * L) + 1)) * (1 / (2 * (1 - α)))) * T := by
    have h1a := mul_le_mul_of_nonneg_right (add_le_add (add_le_add hA hB) hC) hHz.le
    refine h1a.trans_eq ?_
    field_simp [hHz.ne']
  refine hmul.trans (mul_le_mul_of_nonneg_right ?_ hT)
  have hlhs : (6 + 2 * α) * (1 / (1 - α)) +
        ((1 - α) * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1)) * (1 / (2 * (1 - α))) +
        ((1 - α) + 2 * (Real.exp (M * L) + 1)) * (1 / (2 * (1 - α))) =
      ((6 + 2 * α) + ((1 - α) * Real.exp (M * L) + 2 * (Real.exp (M * L) + 1) +
        ((1 - α) + 2 * (Real.exp (M * L) + 1))) / 2) * (1 - α)⁻¹ := by
    field_simp [h1ma.ne']; ring
  rw [hlhs, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 h1ma.le)
  have hexp_pos : 0 ≤ Real.exp (M * L) := (Real.exp_pos _).le
  have hprod : (1 - α) * Real.exp (M * L) ≤ Real.exp (M * L) :=
    mul_le_of_le_one_left hexp_pos (by linarith)
  linarith [hα, hprod, hexp_pos]

theorem norm_computeLeftCoeffs_le {α L M : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hM : 0 < M)
    {z : ℂ} (hz : z ∈ leftHalfPlaneReg α L) (hzM : ‖z‖ ≤ M) (tb tgp tgm : ℂ) :
    let c := computeLeftCoeffs α L z tb tgp tgm
    ‖c.A‖ + ‖c.B‖ + ‖c.C‖ ≤
      (leftCoeffBoundConst α L M / mathbbH α L z) * (‖tgp‖ + ‖tgm‖ + ‖tb‖) := by
  dsimp only [leftCoeffBoundConst]
  split_ifs with h1 h2 h3
  · exact norm_computeLeftCoeffs_gt1_ne3 hL h1 hM hz hzM tb tgp tgm
  · subst h2; exact norm_computeLeftCoeffs_one hL hz tb tgp tgm
  · subst h3; exact norm_computeLeftCoeffs_three hL hM hz hzM tb tgp tgm
  · have ha_lt1 : α < 1 := lt_of_le_of_ne (not_lt.1 fun hgt ↦ h1 ⟨hgt, h3⟩) h2
    exact norm_computeLeftCoeffs_lt1 hL hα ha_lt1 hz hzM hM tb tgp tgm

end Papers.arxiv_2404_18295
