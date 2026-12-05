module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import Papers.arxiv_2404_00713.ProxH2Dim2

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proximity Operator of $h_2$ in Arbitrary Dimension

General-$n$ spectral theory, positive-entry theorem, zero-entry reduction, sparsity threshold, and
exact algorithm for $\mathrm{prox}_{h_2/\rho}$ from Sections 3.2–3.4 of `arXiv:2404.00713v1`,
under standard Lean axioms.

## Main declarations
- `delta2`, `alphaUnder`, `alphaOver`, `lamUnder`, `lamOver`, `wUnder`, `wOver`:
  spectral quantities of $\mA_{\rho,\vx}$.
- `propA_eig_iff`, `lamUnder_mul_norm_sq_le_dotProduct_A2`, `isMinOn_sphereQuadObj_A2_iff`,
  `propA_eig_smul_onesVecH2`, `propA_smul_onesVecH2_zero_iff`, `propA_smul_onesVecH2_eigenpair`:
  eigenstructure and Rayleigh bound for $\mA_{\rho,\vx}$ (including $\vx = \alpha\ve$).
- `mem_proxOp_h2_of_wUnder_last_pos`: closed form when $\underline{\vw} > 0$.
- `wStar_last_eq_zero_of_le`, `counterexample_zero_entry_smul_onesVec`: repaired zero-entry
  theorem requiring $\vx \neq \alpha\ve$, plus a 2D counterexample on $\vx = \ve$.
- `mu2`, `prefixVec`, `padZeroVec`, `isMinOn_wrdG_h2_of_mu2_eq_zero`,
  `isMinOn_wrdG_h2_iff_padZeroVec_of_mu2`: index threshold $\mu_2(\rho,\vx)$ and reduction.
- `ex4Vec`, `zero_mem_proxOp_h2_of_norm_inf_le`, `algProxH2`, `algProxH2_mem_proxOp`: 4D
  examples, $\ell_\infty$ sparsity threshold, and verified algorithm.

## Source correspondence & errata
Sections 3.2–3.4 (`\label{prop:A}`, lines 713–1014) of `MP_Main.tex`. In
`arXiv:2404.00713v1` (lines 814–823), the zero-entry theorem omits $\vx \neq \alpha\ve$: on
$\vx = \ve \in \mathbb{R}^2$ with $\rho = 1$, $x_2 \le \underline{\alpha}/(\rho\|\vx\|_1)$ holds
yet $\ve_2$ minimizes $G$ with $w^\star_2 = 1$.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00713

/-! ### 1. Eigenstructure of $\mA_{\rho, \vx}$ (`prop:A`) -/

section SpectralA2

variable {n : ℕ}

/-- Discriminant $\Delta = (\frac{\rho}{2}\|\vx\|_2^2 + n)^2 - 2\rho\|\vx\|_1^2$. -/
noncomputable def delta2 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (ρ / 2 * ‖x‖ ^ 2 + n) ^ 2 - 2 * ρ * EuclideanSpace.l1Norm x ^ 2
lemma delta2_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    delta2 ρ x = (ρ / 2 * ‖x‖ ^ 2 + n) ^ 2 - 2 * ρ * EuclideanSpace.l1Norm x ^ 2 := rfl

/-- Smaller shift $\underline{\alpha} = \frac{\rho}{2}\|\vx\|_2^2 + n - \sqrt{\Delta}$. -/
noncomputable def alphaUnder (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (ρ / 2 * ‖x‖ ^ 2 + n) - Real.sqrt (delta2 ρ x)
lemma alphaUnder_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    alphaUnder ρ x = (ρ / 2 * ‖x‖ ^ 2 + n) - Real.sqrt (delta2 ρ x) := rfl

/-- Larger shift $\overline{\alpha} = \frac{\rho}{2}\|\vx\|_2^2 + n + \sqrt{\Delta}$. -/
noncomputable def alphaOver (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (ρ / 2 * ‖x‖ ^ 2 + n) + Real.sqrt (delta2 ρ x)
lemma alphaOver_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    alphaOver ρ x = (ρ / 2 * ‖x‖ ^ 2 + n) + Real.sqrt (delta2 ρ x) := rfl

/-- Smaller nonzero eigenvalue $\underline{\lambda} = 2n - \overline{\alpha}$. -/
noncomputable def lamUnder (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := 2 * n - alphaOver ρ x
lemma lamUnder_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lamUnder ρ x = 2 * n - alphaOver ρ x := rfl

/-- Larger nonzero eigenvalue $\overline{\lambda} = 2n - \underline{\alpha}$. -/
noncomputable def lamOver (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := 2 * n - alphaUnder ρ x
lemma lamOver_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lamOver ρ x = 2 * n - alphaUnder ρ x := rfl

/-- Eigenvector $\underline{\vw} = \vx - \frac{\underline{\alpha}}{\rho\|\vx\|_1}\ve$. -/
noncomputable def wUnder (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x)) • onesVecH2 n
lemma wUnder_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    wUnder ρ x = x - (alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x)) • onesVecH2 n := rfl
@[simp, grind =] lemma wUnder_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    wUnder ρ x i = x i - alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x) := by
  simp [wUnder_def, onesVecH2_apply]

/-- Eigenvector $\overline{\vw} = \vx - \frac{\overline{\alpha}}{\rho\|\vx\|_1}\ve$. -/
noncomputable def wOver (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (alphaOver ρ x / (ρ * EuclideanSpace.l1Norm x)) • onesVecH2 n
lemma wOver_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    wOver ρ x = x - (alphaOver ρ x / (ρ * EuclideanSpace.l1Norm x)) • onesVecH2 n := rfl
@[simp, grind =] lemma wOver_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    wOver ρ x i = x i - alphaOver ρ x / (ρ * EuclideanSpace.l1Norm x) := by
  simp [wOver_def, onesVecH2_apply]

lemma delta2_eq_sq_add (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    delta2 ρ x = (ρ / 2 * ‖x‖ ^ 2 - n) ^ 2 +
      2 * ρ * (n * ‖x‖ ^ 2 - EuclideanSpace.l1Norm x ^ 2) := by rw [delta2_def]; ring

lemma delta2_pos_of_not_smul {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : 0 < delta2 ρ x := by
  rw [delta2_eq_sq_add]; have h1 := l1Norm_sq_lt_card_mul_norm_sq_of_not_smul hx hnot
  nlinarith [sq_nonneg (ρ / 2 * ‖x‖ ^ 2 - n)]

lemma abs_sub_lt_sqrt_delta2 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    |ρ / 2 * ‖x‖ ^ 2 - n| < Real.sqrt (delta2 ρ x) := by
  have h1 := l1Norm_sq_lt_card_mul_norm_sq_of_not_smul hx hnot; rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [delta2_eq_sq_add]; nlinarith)

lemma sqrt_delta2_lt_add {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    Real.sqrt (delta2 ρ x) < ρ / 2 * ‖x‖ ^ 2 + n := by
  have hl1 := l1Norm_pos_of_not_smul_onesVecH2 hnot
  have hx_pos := norm_pos_iff.mpr (ne_zero_of_not_smul_onesVecH2 hnot)
  have hsum : 0 < ρ / 2 * ‖x‖ ^ 2 + n := by positivity
  by_cases hnn : 0 ≤ delta2 ρ x
  · rw [← Real.sqrt_sq hsum.le]
    exact Real.sqrt_lt_sqrt hnn (by rw [delta2_def]; nlinarith [sq_pos_of_pos hl1])
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hnn).le]; exact hsum

lemma alphaUnder_pos {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : 0 < alphaUnder ρ x := by
  rw [alphaUnder_def]; linarith [sqrt_delta2_lt_add hρ hnot]

lemma alphaOver_pos {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : 0 < alphaOver ρ x := by
  have hx_pos := norm_pos_iff.mpr (ne_zero_of_not_smul_onesVecH2 hnot)
  have hsum : 0 < ρ / 2 * ‖x‖ ^ 2 + n := by positivity
  rw [alphaOver_def]; linarith [Real.sqrt_pos.mpr (delta2_pos_of_not_smul hρ hx hnot)]

lemma alphaUnder_lt_alphaOver {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    alphaUnder ρ x < alphaOver ρ x := by
  rw [alphaUnder_def, alphaOver_def]
  linarith [Real.sqrt_pos.mpr (delta2_pos_of_not_smul hρ hx hnot)]

lemma lamUnder_neg {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : lamUnder ρ x < 0 := by
  rw [lamUnder_def, alphaOver_def]
  linarith [abs_sub_lt_sqrt_delta2 hρ hx hnot, neg_abs_le (ρ / 2 * ‖x‖ ^ 2 - n)]

lemma lamOver_pos {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : 0 < lamOver ρ x := by
  rw [lamOver_def, alphaUnder_def]
  linarith [abs_sub_lt_sqrt_delta2 hρ hx hnot, le_abs_self (ρ / 2 * ‖x‖ ^ 2 - n)]

lemma alphaUnder_add_alphaOver (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    alphaUnder ρ x + alphaOver ρ x = ρ * ‖x‖ ^ 2 + 2 * n := by
  rw [alphaUnder_def, alphaOver_def]; ring

lemma alphaUnder_mul_alphaOver {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    alphaUnder ρ x * alphaOver ρ x = 2 * ρ * EuclideanSpace.l1Norm x ^ 2 := by
  rw [alphaUnder_def, alphaOver_def]
  have hsq := Real.sq_sqrt (delta2_pos_of_not_smul hρ hx hnot).le
  have hring : (ρ / 2 * ‖x‖ ^ 2 + n - Real.sqrt (delta2 ρ x)) *
      (ρ / 2 * ‖x‖ ^ 2 + n + Real.sqrt (delta2 ρ x)) =
      (ρ / 2 * ‖x‖ ^ 2 + n) ^ 2 - Real.sqrt (delta2 ρ x) ^ 2 := by ring
  rw [hring, hsq, delta2_def]; ring

lemma wUnder_ne_zero (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : wUnder ρ x ≠ 0 := fun h0 ↦
  hnot ⟨alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x), sub_eq_zero.mp h0⟩

lemma wOver_ne_zero (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : wOver ρ x ≠ 0 := fun h0 ↦
  hnot ⟨alphaOver ρ x / (ρ * EuclideanSpace.l1Norm x), sub_eq_zero.mp h0⟩

private lemma unit_smul_norm_eq {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma dotProduct_A2_comm (ρ : ℝ) (x u v : EuclideanSpace ℝ (Fin n)) :
    dotProduct (WithLp.ofLp u) ((A2 ρ x).mulVec (WithLp.ofLp v)) =
      dotProduct (WithLp.ofLp v) ((A2 ρ x).mulVec (WithLp.ofLp u)) := by
  have hHt : (A2 ρ x)ᵀ = A2 ρ x := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (A2_isHermitian ρ x).eq
  nth_rw 1 [← hHt]; rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

private lemma single_zero_mem_unitSpherePlus [NeZero n] :
    EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ unitSpherePlus n :=
  ⟨by simp, fun i ↦ by by_cases hi : i = 0 <;> simp [PiLp.single_apply, hi]⟩

private lemma sphereQuadObj_A2_single_zero [NeZero n] (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sphereQuadObj (A2 ρ x) 0 (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) * (2 - ρ * x 0 ^ 2) := by
  rw [sphereQuadObj_A2_eq]; simp [EuclideanSpace.inner_single_right]; ring

private lemma A2_mulVec_sub_smul_onesVecH2 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) (a b : ℝ)
    (hsum : a + b = ρ * ‖x‖ ^ 2 + 2 * n)
    (hmul : a * b = 2 * ρ * EuclideanSpace.l1Norm x ^ 2) :
    (A2 ρ x).mulVec (WithLp.ofLp (x - (a / (ρ * EuclideanSpace.l1Norm x)) • onesVecH2 n)) =
      (2 * n - b) • WithLp.ofLp (x - (a / (ρ * EuclideanSpace.l1Norm x)) • onesVecH2 n) := by
  let s := a / (ρ * EuclideanSpace.l1Norm x); let w := x - s • onesVecH2 n
  have hl1_ne := (l1Norm_pos_of_not_smul_onesVecH2 hnot).ne'
  have h1 : ⟪onesVecH2 n, w⟫_ℝ = EuclideanSpace.l1Norm x - s * n := by
    rw [inner_sub_right, real_inner_smul_right, inner_onesVecH2_left, inner_onesVecH2_left,
      l1Norm_eq_sum_of_nonneg hx]; simp [onesVecH2_apply]
  have h2 : ⟪x, w⟫_ℝ = ‖x‖ ^ 2 - s * EuclideanSpace.l1Norm x := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← l1Norm_eq_inner_onesVecH2 hx]
  have hc_x : -(ρ * (‖x‖ ^ 2 - s * EuclideanSpace.l1Norm x)) = 2 * n - b := by
    dsimp [s]; field_simp [hρ.ne', hl1_ne]; linarith
  have hc_ones : 2 * (EuclideanSpace.l1Norm x - s * n) = -(2 * n - b) * s := by
    dsimp [s]; field_simp [hρ.ne', hl1_ne]; linarith
  have hvec : WithLp.toLp 2 ((A2 ρ x).mulVec (WithLp.ofLp w)) = (2 * n - b) • w := by
    rw [A2_mulVec_eq, h1, h2]; ext i
    simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]
    calc 2 * (EuclideanSpace.l1Norm x - s * n) - ρ * (‖x‖ ^ 2 - s * EuclideanSpace.l1Norm x) * x i
        = -(2 * n - b) * s + (2 * n - b) * x i := by rw [hc_ones, ← hc_x]; ring
      _ = (2 * n - b) * (x i - s) := by ring
  simpa [w, s] using congrArg WithLp.ofLp hvec

/-- Eigenvector equation $\mA_{\rho,\vx}\underline{\vw} = \underline{\lambda}\underline{\vw}$. -/
theorem A2_mulVec_wUnder {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    (A2 ρ x).mulVec (WithLp.ofLp (wUnder ρ x)) = lamUnder ρ x • WithLp.ofLp (wUnder ρ x) := by
  rw [wUnder_def, lamUnder_def]
  exact A2_mulVec_sub_smul_onesVecH2 hρ hx hnot (alphaUnder ρ x) (alphaOver ρ x)
    (alphaUnder_add_alphaOver ρ x) (alphaUnder_mul_alphaOver hρ hx hnot)

/-- Eigenvector equation $\mA_{\rho,\vx}\overline{\vw} = \overline{\lambda}\overline{\vw}$. -/
theorem A2_mulVec_wOver {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    (A2 ρ x).mulVec (WithLp.ofLp (wOver ρ x)) = lamOver ρ x • WithLp.ofLp (wOver ρ x) := by
  rw [wOver_def, lamOver_def]
  exact A2_mulVec_sub_smul_onesVecH2 hρ hx hnot (alphaOver ρ x) (alphaUnder ρ x)
    (add_comm (alphaUnder ρ x) (alphaOver ρ x) ▸ alphaUnder_add_alphaOver ρ x)
    (mul_comm (alphaUnder ρ x) (alphaOver ρ x) ▸ alphaUnder_mul_alphaOver hρ hx hnot)

/-- Orthogonality $\langle \overline{\vw}, \underline{\vw} \rangle = 0$. -/
theorem inner_wOver_wUnder_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    ⟪wOver ρ x, wUnder ρ x⟫_ℝ = 0 := by
  have h1 : dotProduct (WithLp.ofLp (wUnder ρ x)) ((A2 ρ x).mulVec (WithLp.ofLp (wOver ρ x))) =
      lamOver ρ x * ⟪wOver ρ x, wUnder ρ x⟫_ℝ := by
    rw [A2_mulVec_wOver hρ hx hnot, dotProduct_smul, smul_eq_mul, real_inner_comm]
    congr 1; rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  have h2 : dotProduct (WithLp.ofLp (wOver ρ x)) ((A2 ρ x).mulVec (WithLp.ofLp (wUnder ρ x))) =
      lamUnder ρ x * ⟪wOver ρ x, wUnder ρ x⟫_ℝ := by
    rw [A2_mulVec_wUnder hρ hx hnot, dotProduct_smul, smul_eq_mul]
    congr 1; rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  have hsym := dotProduct_A2_comm ρ x (wUnder ρ x) (wOver ρ x)
  have hne := ne_of_gt (sub_pos.mpr ((lamUnder_neg hρ hx hnot).trans (lamOver_pos hρ hx hnot)))
  exact (mul_eq_zero.mp (by linarith : (lamOver ρ x - lamUnder ρ x) *
    ⟪wOver ρ x, wUnder ρ x⟫_ℝ = 0)).resolve_left hne

lemma A2_quadratic_decomp {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n)
    (u : EuclideanSpace ℝ (Fin n)) :
    let e₁ := ‖wOver ρ x‖⁻¹ • wOver ρ x; let e₂ := ‖wUnder ρ x‖⁻¹ • wUnder ρ x
    let c₁ := ⟪u, e₁⟫_ℝ; let c₂ := ⟪u, e₂⟫_ℝ; let u_perp := u - c₁ • e₁ - c₂ • e₂
    ‖u‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 + ‖u_perp‖ ^ 2 ∧
    WithLp.toLp 2 ((A2 ρ x).mulVec (WithLp.ofLp u)) =
      (lamOver ρ x * c₁) • e₁ + (lamUnder ρ x * c₂) • e₂ ∧
    dotProduct (WithLp.ofLp u) ((A2 ρ x).mulVec (WithLp.ofLp u)) =
      lamOver ρ x * c₁ ^ 2 + lamUnder ρ x * c₂ ^ 2 := by
  intro e₁ e₂ c₁ c₂ u_perp
  have he₁_norm : ‖e₁‖ = 1 := unit_smul_norm_eq (wOver_ne_zero ρ hnot)
  have he₂_norm : ‖e₂‖ = 1 := unit_smul_norm_eq (wUnder_ne_zero ρ hnot)
  have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have he₂_inner : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_wOver_wUnder_eq_zero hρ hx hnot,
      mul_zero, mul_zero]
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have hperp1 : ⟪u_perp, e₁⟫_ℝ = 0 := by
    dsimp [u_perp, c₁, c₂]; simp only [inner_sub_left, real_inner_smul_left, he₁_inner, he₂₁]; ring
  have hperp2 : ⟪u_perp, e₂⟫_ℝ = 0 := by
    dsimp [u_perp, c₁, c₂]; simp only [inner_sub_left, real_inner_smul_left, he₂_inner, he₁₂]; ring
  have hperp_wOver : ⟪u_perp, wOver ρ x⟫_ℝ = 0 := by
    have h : ⟪u_perp, e₁⟫_ℝ = ‖wOver ρ x‖⁻¹ * ⟪u_perp, wOver ρ x⟫_ℝ := real_inner_smul_right _ _ _
    rw [hperp1] at h; exact (mul_eq_zero.mp h.symm).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr (wOver_ne_zero ρ hnot)))
  have hperp_wUnder : ⟪u_perp, wUnder ρ x⟫_ℝ = 0 := by
    have h : ⟪u_perp, e₂⟫_ℝ = ‖wUnder ρ x‖⁻¹ * ⟪u_perp, wUnder ρ x⟫_ℝ := real_inner_smul_right _ _ _
    rw [hperp2] at h; exact (mul_eq_zero.mp h.symm).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr (wUnder_ne_zero ρ hnot)))
  have hdiff_w : wUnder ρ x - wOver ρ x =
      ((alphaOver ρ x - alphaUnder ρ x) / (ρ * EuclideanSpace.l1Norm x)) • onesVecH2 n := by
    rw [wUnder_def, wOver_def]; ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]; ring
  have hc_diff_ne := div_ne_zero (sub_pos.mpr (alphaUnder_lt_alphaOver hρ hx hnot)).ne'
    (mul_pos hρ (l1Norm_pos_of_not_smul_onesVecH2 hnot)).ne'
  have hperp_ones : ⟪u_perp, onesVecH2 n⟫_ℝ = 0 := by
    have h : ⟪u_perp, wUnder ρ x - wOver ρ x⟫_ℝ = 0 := by
      rw [inner_sub_right, hperp_wUnder, hperp_wOver, sub_zero]
    rw [hdiff_w, real_inner_smul_right] at h; exact (mul_eq_zero.mp h).resolve_left hc_diff_ne
  have hperp_x : ⟪u_perp, x⟫_ℝ = 0 := by
    have h : ⟪u_perp, wUnder ρ x⟫_ℝ = ⟪u_perp, x⟫_ℝ -
        (alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x)) * ⟪u_perp, onesVecH2 n⟫_ℝ := by
      rw [wUnder_def, inner_sub_right, real_inner_smul_right]
    rw [hperp_wUnder, hperp_ones, mul_zero, sub_zero] at h; exact h.symm
  have hA_perp : (A2 ρ x).mulVec (WithLp.ofLp u_perp) = 0 := by
    have ho : ⟪onesVecH2 n, u_perp⟫_ℝ = 0 := (real_inner_comm _ _).trans hperp_ones
    have hx' : ⟪x, u_perp⟫_ℝ = 0 := (real_inner_comm _ _).trans hperp_x
    have hvec : WithLp.toLp 2 ((A2 ρ x).mulVec (WithLp.ofLp u_perp)) = 0 := by
      rw [A2_mulVec_eq, ho, hx', mul_zero, mul_zero, zero_smul, zero_smul, sub_zero]
    simpa using congrArg WithLp.ofLp hvec
  have hA_e₁ : (A2 ρ x).mulVec (WithLp.ofLp e₁) = lamOver ρ x • WithLp.ofLp e₁ := by
    change (A2 ρ x).mulVec (‖wOver ρ x‖⁻¹ • WithLp.ofLp (wOver ρ x)) = _
    rw [Matrix.mulVec_smul, A2_mulVec_wOver hρ hx hnot, smul_comm]; rfl
  have hA_e₂ : (A2 ρ x).mulVec (WithLp.ofLp e₂) = lamUnder ρ x • WithLp.ofLp e₂ := by
    change (A2 ρ x).mulVec (‖wUnder ρ x‖⁻¹ • WithLp.ofLp (wUnder ρ x)) = _
    rw [Matrix.mulVec_smul, A2_mulVec_wUnder hρ hx hnot, smul_comm]; rfl
  have hu_eq : u = c₁ • e₁ + c₂ • e₂ + u_perp := by dsimp [u_perp]; abel
  have hnorm_sq : ‖u‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 + ‖u_perp‖ ^ 2 := by
    have h1u : ⟪e₁, u_perp⟫_ℝ = 0 := (real_inner_comm _ _).trans hperp1
    have h2u : ⟪e₂, u_perp⟫_ℝ = 0 := (real_inner_comm _ _).trans hperp2
    calc ‖u‖ ^ 2 = ⟪c₁ • e₁ + c₂ • e₂ + u_perp, c₁ • e₁ + c₂ • e₂ + u_perp⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq, hu_eq]
      _ = ‖c₁ • e₁‖ ^ 2 + ‖c₂ • e₂‖ ^ 2 + ‖u_perp‖ ^ 2 := by
            simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
              real_inner_self_eq_norm_sq, he₁₂, he₂₁, hperp1, hperp2, h1u, h2u]; ring
      _ = c₁ ^ 2 + c₂ ^ 2 + ‖u_perp‖ ^ 2 := by
            simp only [norm_smul, Real.norm_eq_abs, sq_abs, he₁_norm, he₂_norm, mul_one]
  have hA_u : WithLp.toLp 2 ((A2 ρ x).mulVec (WithLp.ofLp u)) =
      (lamOver ρ x * c₁) • e₁ + (lamUnder ρ x * c₂) • e₂ := by
    have hu_of : WithLp.ofLp u =
        c₁ • WithLp.ofLp e₁ + c₂ • WithLp.ofLp e₂ + WithLp.ofLp u_perp := by
      nth_rw 1 [hu_eq]; rfl
    rw [hu_of, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hA_e₁, hA_e₂, hA_perp, add_zero]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change c₁ * (lamOver ρ x * e₁ i) + c₂ * (lamUnder ρ x * e₂ i) = _; ring
  have hdot : dotProduct (WithLp.ofLp u) ((A2 ρ x).mulVec (WithLp.ofLp u)) =
      lamOver ρ x * c₁ ^ 2 + lamUnder ρ x * c₂ ^ 2 := by
    have hinner : dotProduct (WithLp.ofLp u) ((A2 ρ x).mulVec (WithLp.ofLp u)) =
        ⟪u, WithLp.toLp 2 ((A2 ρ x).mulVec (WithLp.ofLp u))⟫_ℝ := by
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by
        change u i * ((A2 ρ x).mulVec (WithLp.ofLp u) i) =
          ((A2 ρ x).mulVec (WithLp.ofLp u) i) * u i; ring
    have hi1 : ⟪u, (lamOver ρ x * c₁) • e₁⟫_ℝ = lamOver ρ x * c₁ ^ 2 := by
      rw [real_inner_smul_right]; change (lamOver ρ x * c₁) * c₁ = _; ring
    have hi2 : ⟪u, (lamUnder ρ x * c₂) • e₂⟫_ℝ = lamUnder ρ x * c₂ ^ 2 := by
      rw [real_inner_smul_right]; change (lamUnder ρ x * c₂) * c₂ = _; ring
    rw [hinner, hA_u, inner_add_right, hi1, hi2]
  exact ⟨hnorm_sq, hA_u, hdot⟩

/-- Spectral characterization of $\mA_{\rho,\vx}$ when $\vx$ is not a multiple of $\ve$: every
eigenvalue is one of $\overline{\lambda} > 0$, $\underline{\lambda} < 0$, or $0$. -/
theorem propA_eig_iff {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) {μ : ℝ}
    (heig : (A2 ρ x).mulVec (WithLp.ofLp v) = μ • WithLp.ofLp v) :
    μ = lamOver ρ x ∨ μ = lamUnder ρ x ∨ μ = 0 := by
  obtain ⟨_, hA_v, _⟩ := A2_quadratic_decomp hρ hx hnot v
  let e₁ := ‖wOver ρ x‖⁻¹ • wOver ρ x; let e₂ := ‖wUnder ρ x‖⁻¹ • wUnder ρ x
  let c₁ := ⟪v, e₁⟫_ℝ; let c₂ := ⟪v, e₂⟫_ℝ
  have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_smul_norm_eq (wOver_ne_zero ρ hnot), one_pow]
  have he₂_inner : ⟪e₂, e₂⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_smul_norm_eq (wUnder_ne_zero ρ hnot), one_pow]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_wOver_wUnder_eq_zero hρ hx hnot,
      mul_zero, mul_zero]
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := (real_inner_comm _ _).trans he₁₂
  have hμv : μ • v = (lamOver ρ x * c₁) • e₁ + (lamUnder ρ x * c₂) • e₂ := by
    rw [← hA_v]; ext i; exact (congrFun heig i).symm
  have h1 : μ * c₁ = lamOver ρ x * c₁ := by
    have h := congrArg (fun z ↦ ⟪z, e₁⟫_ℝ) hμv
    simp only [real_inner_smul_left, inner_add_left] at h
    change μ * c₁ = lamOver ρ x * c₁ * ⟪e₁, e₁⟫_ℝ + lamUnder ρ x * c₂ * ⟪e₂, e₁⟫_ℝ at h
    rw [he₁_inner, he₂₁, mul_one, mul_zero, add_zero] at h; exact h
  have h2 : μ * c₂ = lamUnder ρ x * c₂ := by
    have h := congrArg (fun z ↦ ⟪z, e₂⟫_ℝ) hμv
    simp only [real_inner_smul_left, inner_add_left] at h
    change μ * c₂ = lamOver ρ x * c₁ * ⟪e₁, e₂⟫_ℝ + lamUnder ρ x * c₂ * ⟪e₂, e₂⟫_ℝ at h
    rw [he₂_inner, he₁₂, mul_one, mul_zero, zero_add] at h; exact h
  by_cases hc1 : c₁ = 0
  · by_cases hc2 : c₂ = 0
    · exact Or.inr (Or.inr ((smul_eq_zero.mp (by rw [hμv, hc1, hc2, mul_zero, mul_zero,
        zero_smul, zero_smul, add_zero])).resolve_right hv))
    · exact Or.inr (Or.inl (mul_right_cancel₀ hc2 h2))
  · exact Or.inl (mul_right_cancel₀ hc1 h1)

/-- Smallest-eigenvalue Rayleigh quotient lower bound for $\mA_{\rho,\vx}$. -/
theorem lamUnder_mul_norm_sq_le_dotProduct_A2 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n)
    (u : EuclideanSpace ℝ (Fin n)) :
    lamUnder ρ x * ‖u‖ ^ 2 ≤ dotProduct (WithLp.ofLp u) ((A2 ρ x).mulVec (WithLp.ofLp u)) := by
  obtain ⟨hnorm, _, hdot⟩ := A2_quadratic_decomp hρ hx hnot u
  have hlamUnder_neg := lamUnder_neg hρ hx hnot; have hlamOver_pos := lamOver_pos hρ hx hnot
  rw [hnorm, hdot]
  nlinarith [sq_nonneg (⟪u, ‖wOver ρ x‖⁻¹ • wOver ρ x⟫_ℝ),
    sq_nonneg ‖u - ⟪u, ‖wOver ρ x‖⁻¹ • wOver ρ x⟫_ℝ • (‖wOver ρ x‖⁻¹ • wOver ρ x) -
      ⟪u, ‖wUnder ρ x‖⁻¹ • wUnder ρ x⟫_ℝ • (‖wUnder ρ x‖⁻¹ • wUnder ρ x)‖]

/-- Global minimizer characterization of `sphereQuadObj (A2 ρ x) 0` on the full unit sphere
when $\vx$ is not a multiple of $\ve$. -/
theorem isMinOn_sphereQuadObj_A2_iff {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) :
    sphereQuadObj (A2 ρ x) 0 w = (1 / 2 : ℝ) * lamUnder ρ x ↔
      w = ‖wUnder ρ x‖⁻¹ • wUnder ρ x ∨ w = -(‖wUnder ρ x‖⁻¹ • wUnder ρ x) := by
  obtain ⟨hnorm, _, hdot⟩ := A2_quadratic_decomp hρ hx hnot w
  let e₁ := ‖wOver ρ x‖⁻¹ • wOver ρ x; let e₂ := ‖wUnder ρ x‖⁻¹ • wUnder ρ x
  let c₁ := ⟪w, e₁⟫_ℝ; let c₂ := ⟪w, e₂⟫_ℝ; let w_perp := w - c₁ • e₁ - c₂ • e₂
  have hlamUnder_neg := lamUnder_neg hρ hx hnot; have hlamOver_pos := lamOver_pos hρ hx hnot
  have hdiff : sphereQuadObj (A2 ρ x) 0 w - (1 / 2 : ℝ) * lamUnder ρ x =
      (1 / 2 : ℝ) * ((lamOver ρ x - lamUnder ρ x) * c₁ ^ 2 + (-lamUnder ρ x) * ‖w_perp‖ ^ 2) := by
    rw [sphereQuadObj_zero_linear, hdot]
    have h1 : 1 = c₁ ^ 2 + c₂ ^ 2 + ‖w_perp‖ ^ 2 := by simpa [hw] using hnorm
    linear_combination -(1 / 2 : ℝ) * lamUnder ρ x * h1
  constructor
  · intro heq
    have ha := mul_nonneg (sub_pos.mpr (hlamUnder_neg.trans hlamOver_pos)).le (sq_nonneg c₁)
    have hb := mul_nonneg (neg_pos.mpr hlamUnder_neg).le (sq_nonneg ‖w_perp‖)
    have hc1 : c₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left
      (sub_pos.mpr (hlamUnder_neg.trans hlamOver_pos)).ne')
    have hperp0 : w_perp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith)).resolve_left (neg_pos.mpr hlamUnder_neg).ne'))
    have hc2_sq : c₂ ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 + ‖w_perp‖ ^ 2 := hnorm
      rw [hw, one_pow, hc1, hperp0, norm_zero] at h1; linarith
    have hw_eq : w = c₂ • e₂ := by
      have h : w - c₁ • e₁ - c₂ • e₂ = 0 := hperp0
      rw [hc1, zero_smul, sub_zero, sub_eq_zero] at h; exact h
    exact (sq_eq_one_iff.mp hc2_sq).elim (fun h ↦ Or.inl (by rw [hw_eq, h, one_smul]))
      (fun h ↦ Or.inr (by rw [hw_eq, h, neg_one_smul]))
  · have he₂_norm : ‖e₂‖ = 1 := unit_smul_norm_eq (wUnder_ne_zero ρ hnot)
    have hAe₂ : (A2 ρ x).mulVec (WithLp.ofLp e₂) = lamUnder ρ x • WithLp.ofLp e₂ := by
      change (A2 ρ x).mulVec (‖wUnder ρ x‖⁻¹ • WithLp.ofLp (wUnder ρ x)) = _
      rw [Matrix.mulVec_smul, A2_mulVec_wUnder hρ hx hnot, smul_comm]; rfl
    have hdot_e₂ : dotProduct (WithLp.ofLp e₂) (WithLp.ofLp e₂) = 1 := by
      have h : dotProduct (WithLp.ofLp e₂) (WithLp.ofLp e₂) = ‖e₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, pow_two]
      rw [h, he₂_norm, one_pow]
    rintro (rfl | rfl)
    · rw [sphereQuadObj_zero_linear]
      change (1 / 2 : ℝ) * dotProduct (WithLp.ofLp e₂) ((A2 ρ x).mulVec (WithLp.ofLp e₂)) = _
      rw [hAe₂, dotProduct_smul, smul_eq_mul, hdot_e₂, mul_one]
    · rw [sphereQuadObj_zero_linear]
      change (1 / 2 : ℝ) * dotProduct (WithLp.ofLp (-e₂)) ((A2 ρ x).mulVec (WithLp.ofLp (-e₂))) = _
      have hA_neg : (A2 ρ x).mulVec (WithLp.ofLp (-e₂)) = -(lamUnder ρ x • WithLp.ofLp e₂) := by
        rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hAe₂]
      rw [hA_neg, WithLp.ofLp_neg, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_smul,
        smul_eq_mul, hdot_e₂, mul_one]

/-- Spectral characterization of $\mA_{\rho,\vx}$ when $\vx = \alpha\ve$:
every eigenvalue is $(2 - \rho\alpha^2) n$ or $0$. -/
theorem propA_eig_smul_onesVecH2 {ρ α : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) {μ : ℝ}
    (heig : (A2 ρ (α • onesVecH2 n)).mulVec (WithLp.ofLp v) = μ • WithLp.ofLp v) :
    μ = (2 - ρ * α ^ 2) * n ∨ μ = 0 := by
  have hA : WithLp.toLp 2 ((A2 ρ (α • onesVecH2 n)).mulVec (WithLp.ofLp v)) =
      ((2 - ρ * α ^ 2) * ⟪onesVecH2 n, v⟫_ℝ) • onesVecH2 n := by
    rw [A2_mulVec_eq, real_inner_smul_left, smul_smul]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]; ring
  have hμv : μ • v = ((2 - ρ * α ^ 2) * ⟪onesVecH2 n, v⟫_ℝ) • onesVecH2 n := by
    rw [← hA]; ext i; exact (congrFun heig i).symm
  by_cases hinner : ⟪onesVecH2 n, v⟫_ℝ = 0
  · exact Or.inr ((smul_eq_zero.mp (by rw [hμv, hinner, mul_zero, zero_smul])).resolve_right hv)
  · have hinner_eq := congrArg (fun z ↦ ⟪onesVecH2 n, z⟫_ℝ) hμv
    simp only [real_inner_smul_right, inner_onesVecH2_right, onesVecH2_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hinner_eq
    exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hinner))

/-- Zero-matrix characterization of $\mA_{\rho,\alpha\ve}$: the matrix vanishes if and only if
$\rho\alpha^2 = 2$. -/
theorem propA_smul_onesVecH2_zero_iff [NeZero n] {ρ α : ℝ} :
    A2 ρ (α • onesVecH2 n) = 0 ↔ ρ * α ^ 2 = 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrArg (fun M ↦ M 0 0) h
    simp only [A2_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one,
      Matrix.zero_apply] at h00
    linear_combination -h00
  · ext i j; simp only [A2_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one,
      Matrix.zero_apply]; linear_combination -h

/-- Unit-norm eigenvector equation for $\mA_{\rho,\alpha\ve}$ along $\frac{1}{\sqrt{n}}\ve$ with
eigenvalue $(2 - \rho\alpha^2)n$. -/
theorem propA_smul_onesVecH2_eigenpair [NeZero n] (ρ α : ℝ) :
    ‖(1 / Real.sqrt n) • onesVecH2 n‖ = 1 ∧
      (A2 ρ (α • onesVecH2 n)).mulVec (WithLp.ofLp ((1 / Real.sqrt n) • onesVecH2 n)) =
        ((2 - ρ * α ^ 2) * n) • WithLp.ofLp ((1 / Real.sqrt n) • onesVecH2 n) := by
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  refine ⟨by rw [norm_smul, norm_onesVecH2, Real.norm_of_nonneg (one_div_nonneg.mpr hsq_pos.le),
    one_div_mul_cancel hsq_pos.ne'], ?_⟩
  have hvec : WithLp.toLp 2 ((A2 ρ (α • onesVecH2 n)).mulVec
      (WithLp.ofLp ((1 / Real.sqrt n) • onesVecH2 n))) =
      ((2 - ρ * α ^ 2) * n) • ((1 / Real.sqrt n) • onesVecH2 n) := by
    rw [A2_mulVec_eq, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sq_onesVecH2, smul_smul, smul_smul]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]; ring
  exact congrArg WithLp.ofLp hvec

/-- The leading coordinate of $\underline{\vw}$ is strictly positive whenever
$\vx \in \mathbb{R}^n_\downarrow$ is not a multiple of $\ve$. -/
lemma wUnder_zero_pos [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : 0 < wUnder ρ x 0 := by
  have hl1_pos := l1Norm_pos_of_not_smul_onesVecH2 hnot
  have hx0_pos := head_pos_of_mem_monotoneCone hx (ne_zero_of_not_smul_onesVecH2 hnot)
  have hden_pos := mul_pos hρ hl1_pos
  have haOver_gt : (2 : ℝ) * n < alphaOver ρ x := by
    have habs := abs_sub_lt_sqrt_delta2 hρ hx.1 hnot
    rw [alphaOver_def]; linarith [neg_abs_le (ρ / 2 * ‖x‖ ^ 2 - n)]
  have hl1_le : EuclideanSpace.l1Norm x ≤ n * x 0 := by
    rw [l1Norm_eq_sum_of_nonneg hx.1]
    exact (Finset.sum_le_sum fun i _ ↦ hx.2 0 i (Fin.zero_le i)).trans_eq (by simp)
  have h1 : 2 * EuclideanSpace.l1Norm x < alphaOver ρ x * x 0 :=
    lt_of_le_of_lt (by nlinarith) (mul_lt_mul_of_pos_right haOver_gt hx0_pos)
  have h2 : alphaUnder ρ x * alphaOver ρ x <
      (ρ * EuclideanSpace.l1Norm x * x 0) * alphaOver ρ x := by
    rw [alphaUnder_mul_alphaOver hρ hx.1 hnot,
      show 2 * ρ * EuclideanSpace.l1Norm x ^ 2 = (ρ * EuclideanSpace.l1Norm x) *
        (2 * EuclideanSpace.l1Norm x) by ring,
      show (ρ * EuclideanSpace.l1Norm x * x 0) * alphaOver ρ x =
        (ρ * EuclideanSpace.l1Norm x) * (alphaOver ρ x * x 0) by ring]
    exact mul_lt_mul_of_pos_left h1 hden_pos
  have hlt_x0 := lt_of_mul_lt_mul_right h2 (alphaOver_pos hρ hx.1 hnot).le
  rw [wUnder_apply, sub_pos, div_lt_iff₀ hden_pos, mul_comm (x 0)]; exact hlt_x0

end SpectralA2

/-! ### 2. Positive-entry theorem (`thm:positive-comp`) and Remarks 1–2 -/
section PositiveComponent
variable {n : ℕ}

/-- When all components of $\underline{\vw}$ are strictly positive (equivalently
$\frac{\underline{\alpha}}{\rho\|\vx\|_1} < x_n$), $\underline{\vw}/\|\underline{\vw}\|_2$ is
the unique minimizer of $G$ on $\mathbb{S}^{n-1}_+$ and achieves negative minimum value
$\frac{1}{2}\underline{\lambda}$. -/
theorem isUniqueMinOn_wrdG_h2_of_wUnder_last_pos [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n)
    (hlast : alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x) <
      x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) :
    let wStar : EuclideanSpace ℝ (Fin n) := ‖wUnder ρ x‖⁻¹ • wUnder ρ x
    wStar ∈ unitSpherePlus n ∧ (∀ i : Fin n, 0 < wStar i) ∧
    wrdG (hpEReal 2) ρ x wStar = (((1 / 2 : ℝ) * lamUnder ρ x : ℝ) : EReal) ∧
    (∀ w ∈ unitSpherePlus n, wrdG (hpEReal 2) ρ x wStar ≤ wrdG (hpEReal 2) ρ x w ∧
      (wrdG (hpEReal 2) ρ x w ≤ wrdG (hpEReal 2) ρ x wStar → w = wStar)) := by
  intro wStar; have hinv_pos := inv_pos.mpr (norm_pos_iff.mpr (wUnder_ne_zero ρ hnot))
  have hwStar_norm := unit_smul_norm_eq (wUnder_ne_zero ρ hnot)
  have hwStar_pos : ∀ i : Fin n, 0 < wStar i := fun i ↦ by
    have hxi_ge := hx.2 i ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      (by change i.val ≤ n - 1; omega)
    simpa only [wStar, PiLp.smul_apply, smul_eq_mul] using
      mul_pos hinv_pos (by rw [wUnder_apply]; linarith)
  have hwStar_mem : wStar ∈ unitSpherePlus n := ⟨hwStar_norm, fun i ↦ (hwStar_pos i).le⟩
  have hG_wStar : wrdG (hpEReal 2) ρ x wStar = (((1 / 2 : ℝ) * lamUnder ρ x : ℝ) : EReal) := by
    rw [wrdG_h2_eq_sphereQuadObj hwStar_mem]
    congr 1; exact (isMinOn_sphereQuadObj_A2_iff hρ hx.1 hnot hwStar_norm).mpr (Or.inl rfl)
  refine ⟨hwStar_mem, hwStar_pos, hG_wStar, fun w hw ↦ ?_⟩
  rw [hG_wStar, wrdG_h2_eq_sphereQuadObj hw, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  have hlow : (1 / 2 : ℝ) * lamUnder ρ x ≤ sphereQuadObj (A2 ρ x) 0 w := by
    rw [sphereQuadObj_zero_linear]
    have h := lamUnder_mul_norm_sq_le_dotProduct_A2 hρ hx.1 hnot w
    rw [mem_unitSphere_iff.mp hw.1, one_pow, mul_one] at h; linarith
  refine ⟨hlow, fun hle ↦ ?_⟩
  rcases (isMinOn_sphereQuadObj_A2_iff hρ hx.1 hnot hw.1).mp (le_antisymm hle hlow) with rfl | hneg
  · rfl
  · exfalso; have h0_le := hw.2 0
    have h0_neg : w 0 < 0 := by
      rw [hneg]; simp only [PiLp.neg_apply, neg_lt_zero]; exact hwStar_pos 0
    linarith

/-- Closed-form characterization of `proxOp (hpEReal 2) (1 / ρ) x` when
$\frac{\underline{\alpha}}{\rho\|\vx\|_1} < x_n$. -/
theorem mem_proxOp_h2_of_wUnder_last_pos [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n)
    (hlast : alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x) <
      x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp (hpEReal 2) (1 / ρ) x ↔
      u = ⟪x, ‖wUnder ρ x‖⁻¹ • wUnder ρ x⟫_ℝ • (‖wUnder ρ x‖⁻¹ • wUnder ρ x) := by
  let wStar : EuclideanSpace ℝ (Fin n) := ‖wUnder ρ x‖⁻¹ • wUnder ρ x
  obtain ⟨hwStar_mem, _, hG_wStar, hmin_all⟩ :=
    isUniqueMinOn_wrdG_h2_of_wUnder_last_pos hρ hx hnot hlast
  have hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar :=
    fun w hw ↦ (hmin_all w hw).1
  have hpos_x : ∀ i : Fin n, 0 < x i := fun i ↦ by
    have h0 := div_nonneg (alphaUnder_pos hρ hnot).le
      (mul_pos hρ (l1Norm_pos_of_not_smul_onesVecH2 hnot)).le
    have h1 := hx.2 i ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      (by change i.val ≤ n - 1; omega)
    linarith
  have hG_neg : wrdG (hpEReal 2) ρ x wStar < 0 := by
    rw [hG_wStar]; change (((1 / 2 : ℝ) * lamUnder ρ x : ℝ) : EReal) < ((0 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]; linarith [lamUnder_neg hρ hx.1 hnot]
  have hF_lt := (wrdG_h2_dStep_lt_iff hx.1 hwStar_mem).mpr hG_neg
  rw [mem_proxOp_iff_wrd_of_pos (isScaleInvariant_hpEReal 2 n) (isSignedPermInvariant_hpEReal 2 n)
    (isProperLsc_hpEReal 2 n) hρ hx hpos_x hwStar_mem hmin]
  constructor
  · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, _, rfl⟩)
    · exact absurd hle (not_le_of_gt hF_lt)
    · rw [(hmin_all w' hw').2 (hw'_min hwStar_mem)]
  · rintro rfl; exact Or.inr ⟨wStar, hwStar_mem, hmin, hF_lt.le, rfl⟩

/-- Remark 1: explicit scalar multiplier formula for $\langle\vx, \vw^\star\rangle \vw^\star$ in
terms of $\underline{\alpha}$ and $\underline{\vw}$. -/
theorem smul_unit_wUnder_eq {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    ⟪x, ‖wUnder ρ x‖⁻¹ • wUnder ρ x⟫_ℝ • (‖wUnder ρ x‖⁻¹ • wUnder ρ x) =
      ((‖x‖ ^ 2 - alphaUnder ρ x / ρ) /
        (‖x‖ ^ 2 - 2 * (alphaUnder ρ x / ρ) +
          n * alphaUnder ρ x ^ 2 / (ρ ^ 2 * EuclideanSpace.l1Norm x ^ 2))) • wUnder ρ x := by
  have hl1_ne := (l1Norm_pos_of_not_smul_onesVecH2 hnot).ne'
  have hnorm_ne := norm_ne_zero_iff.mpr (wUnder_ne_zero ρ hnot)
  have hinner : ⟪x, wUnder ρ x⟫_ℝ = ‖x‖ ^ 2 - alphaUnder ρ x / ρ := by
    rw [wUnder_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← l1Norm_eq_inner_onesVecH2 hx]; field_simp [hρ.ne', hl1_ne]
  have hnorm_sq : ‖wUnder ρ x‖ ^ 2 = ‖x‖ ^ 2 - 2 * (alphaUnder ρ x / ρ) +
      n * alphaUnder ρ x ^ 2 / (ρ ^ 2 * EuclideanSpace.l1Norm x ^ 2) := by
    rw [wUnder_def, norm_sub_sq_real, real_inner_smul_right, ← l1Norm_eq_inner_onesVecH2 hx,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_onesVecH2]; field_simp [hρ.ne', hl1_ne]
  rw [real_inner_smul_right, smul_smul, hinner]; congr 1
  calc ‖wUnder ρ x‖⁻¹ * (‖x‖ ^ 2 - alphaUnder ρ x / ρ) * ‖wUnder ρ x‖⁻¹
      = (‖x‖ ^ 2 - alphaUnder ρ x / ρ) / ‖wUnder ρ x‖ ^ 2 := by field_simp [hnorm_ne]
    _ = _ := by rw [hnorm_sq]

/-- Remark 2: in dimension $n = 2$, $\frac{\underline{\alpha}}{\rho\|\vx\|_1} < x_1$ implies
$2 < \rho x_0 x_1$ and identifies $\underline{\vw}/\|\underline{\vw}\|_2$ with $\vw^\star$. -/
theorem finTwo_prod_gt_and_unit_wUnder_eq_wStarH2 {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2)
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2)
    (hlast : alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x) < x 1) :
    2 < ρ * x 0 * x 1 ∧ ‖wUnder ρ x‖⁻¹ • wUnder ρ x = wStarH2 ρ x := by
  have hx_lt : x 1 < x 0 := by simpa using head_gt_last_of_not_smul_onesVecH2 hx hnot
  have ha_lt := (div_lt_iff₀ (mul_pos hρ (l1Norm_pos_of_not_smul_onesVecH2 hnot))).mp hlast
  have hl1_eq : EuclideanSpace.l1Norm x = x 0 + x 1 := by
    rw [l1Norm_eq_sum_of_nonneg hx.1, Fin.sum_univ_two]
  have hnorm_sq_eq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hprod_gt : 2 < ρ * x 0 * x 1 := by
    by_contra hle; have hle' := not_lt.mp hle
    have hmid_nn : 0 ≤ ρ / 2 * ‖x‖ ^ 2 + (2 : ℕ) - ρ * EuclideanSpace.l1Norm x * x 1 := by
      have h1 : (ρ / 2 * ‖x‖ ^ 2 + (2 : ℕ) - ρ * EuclideanSpace.l1Norm x * x 1) -
          (2 - ρ * x 0 * x 1) = ρ / 2 * (x 0 ^ 2 - x 1 ^ 2) := by
        rw [hl1_eq, hnorm_sq_eq]; norm_num; ring
      have hsq_nn : 0 ≤ x 0 ^ 2 - x 1 ^ 2 := by have hx0 := hx.1 0; have hx1 := hx.1 1; nlinarith
      nlinarith [mul_nonneg hρ.le hsq_nn]
    have hdiff_le :
        delta2 ρ x ≤ (ρ / 2 * ‖x‖ ^ 2 + (2 : ℕ) - ρ * EuclideanSpace.l1Norm x * x 1) ^ 2 := by
      have hcalc : (ρ / 2 * ‖x‖ ^ 2 + (2 : ℕ) - ρ * EuclideanSpace.l1Norm x * x 1) ^ 2 -
          delta2 ρ x = ρ * (x 0 - x 1) * (2 - ρ * x 0 * x 1) * (x 0 + x 1) := by
        rw [delta2_def, hl1_eq, hnorm_sq_eq]; norm_num; ring
      have hfac := mul_nonneg (mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hx_lt.le))
        (sub_nonneg.mpr hle')) (add_nonneg (hx.1 0) (hx.1 1))
      linarith
    have hsqrt_le := Real.sqrt_le_iff.mpr ⟨hmid_nn, hdiff_le⟩
    rw [alphaUnder_def] at ha_lt; norm_num at ha_lt hsqrt_le
    linarith [mul_comm (x 1) (ρ * EuclideanSpace.l1Norm x)]
  refine ⟨hprod_gt, ?_⟩
  obtain ⟨hwStar_mem, _, _, hmin_all⟩ := isUniqueMinOn_wrdG_h2_of_wUnder_last_pos hρ hx hnot hlast
  exact ((hmin_all (wStarH2 ρ x) (wStarH2_mem_unitSpherePlus hρ hx hnot)).2
    (isMinOn_wrdG_h2_finTwo hρ hx hnot hwStar_mem)).symm

end PositiveComponent

/-! ### 3. Repaired zero-entry theorem and sharpness witness (Erratum 3) -/
section ZeroEntryAndErratum
variable {n : ℕ}

private lemma nonneg_of_quad_pert {a b δ : ℝ} (hδ : 0 < δ)
    (hpert : ∀ t : ℝ, 0 < t → t ≤ δ → 0 ≤ t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra ha_neg; have ha_lt := not_le.mp ha_neg
  let t := min δ (-a / (2 * (|b| + 1)))
  have ht_pos : 0 < t := lt_min hδ (div_pos (neg_pos.mpr ha_lt) (by positivity))
  have h1 : 0 ≤ a + t * b := nonneg_of_mul_nonneg_right
    (by linarith [hpert t ht_pos (min_le_left _ _),
      show t * a + t ^ 2 * b = t * (a + t * b) by ring]) ht_pos
  have htb : t * b ≤ -a / 2 := by
    have h2 : t * |b| ≤ (-a / (2 * (|b| + 1))) * (|b| + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg b)
        (div_pos (neg_pos.mpr ha_lt) (by positivity)).le
    have h3 : (-a / (2 * (|b| + 1))) * (|b| + 1) = -a / 2 := by
      have hne' : |b| + 1 ≠ 0 := by positivity
      field_simp [hne']
    linarith [mul_le_mul_of_nonneg_left (le_abs_self b) ht_pos.le]
  linarith

private lemma sphereQuadObj_A2_pert_nonneg {ρ : ℝ} {x wStar v : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar)
    (hv_orth : ⟪v, wStar⟫_ℝ = 0) {t : ℝ} (hv_nn : ∀ i : Fin n, 0 ≤ (wStar + t • v) i)
    (hv_ne : wStar + t • v ≠ 0) :
    0 ≤ t * dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp v)) +
      t ^ 2 * ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp v) ((A2 ρ x).mulVec (WithLp.ofLp v)) -
        ‖v‖ ^ 2 * sphereQuadObj (A2 ρ x) 0 wStar) := by
  have hnorm_sq : ‖wStar + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, mem_unitSphere_iff.mp hwStar.1, one_pow, real_inner_smul_right,
      real_inner_comm, hv_orth, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hnorm_pos := norm_pos_iff.mpr hv_ne
  let wt := ‖wStar + t • v‖⁻¹ • (wStar + t • v)
  have hwt_mem : wt ∈ unitSpherePlus n :=
    ⟨unit_smul_norm_eq hv_ne, fun i ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hv_nn i)⟩
  have hmin_wt : sphereQuadObj (A2 ρ x) 0 wStar ≤ sphereQuadObj (A2 ρ x) 0 wt := by
    have h := hmin hwt_mem; change wrdG (hpEReal 2) ρ x wStar ≤ wrdG (hpEReal 2) ρ x wt at h
    rwa [wrdG_h2_eq_sphereQuadObj hwStar, wrdG_h2_eq_sphereQuadObj hwt_mem,
      EReal.coe_le_coe_iff] at h
  have hwt_obj : sphereQuadObj (A2 ρ x) 0 wt =
      (1 + t ^ 2 * ‖v‖ ^ 2)⁻¹ * sphereQuadObj (A2 ρ x) 0 (wStar + t • v) := by
    rw [sphereQuadObj_zero_linear, sphereQuadObj_zero_linear]
    change (1 / 2 : ℝ) * dotProduct (WithLp.ofLp (‖wStar + t • v‖⁻¹ • (wStar + t • v)))
        ((A2 ρ x).mulVec (WithLp.ofLp (‖wStar + t • v‖⁻¹ • (wStar + t • v)))) = _
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : ‖wStar + t • v‖⁻¹ * (‖wStar + t • v‖⁻¹ * dotProduct (WithLp.ofLp (wStar + t • v))
          ((A2 ρ x).mulVec (WithLp.ofLp (wStar + t • v)))) = (‖wStar + t • v‖ ^ 2)⁻¹ *
          dotProduct (WithLp.ofLp (wStar + t • v))
            ((A2 ρ x).mulVec (WithLp.ofLp (wStar + t • v))) := by field_simp [hnorm_pos.ne']
    rw [hsq, hnorm_sq]; ring
  have hmul_le := (le_inv_mul_iff₀ (by positivity : 0 < 1 + t ^ 2 * ‖v‖ ^ 2)).mp
    (hwt_obj ▸ hmin_wt)
  have hexp : sphereQuadObj (A2 ρ x) 0 (wStar + t • v) =
      sphereQuadObj (A2 ρ x) 0 wStar +
        t * dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp v)) +
        t ^ 2 * ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp v) ((A2 ρ x).mulVec (WithLp.ofLp v))) := by
    rw [sphereQuadObj_zero_linear, sphereQuadObj_zero_linear]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_A2_comm ρ x v wStar]; ring
  linarith

private lemma kkt_coord_eq_of_pos {ρ : ℝ} {x wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar)
    {k : Fin n} (hk_pos : 0 < wStar k) :
    ((A2 ρ x).mulVec (WithLp.ofLp wStar)) k =
      wStar k * dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp wStar)) := by
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1 - wStar k • wStar
  have hv_orth : ⟪v, wStar⟫_ℝ = 0 := by
    dsimp [v]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mem_unitSphere_iff.mp hwStar.1, one_pow, mul_one, EuclideanSpace.inner_single_left]; simp
  have hdot_vw : dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp v)) =
      ((A2 ρ x).mulVec (WithLp.ofLp wStar)) k -
        wStar k * dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp wStar)) := by
    rw [dotProduct_A2_comm]
    have hv_of : WithLp.ofLp v =
        WithLp.ofLp (EuclideanSpace.single k (1 : ℝ)) - wStar k • WithLp.ofLp wStar := rfl
    rw [hv_of, sub_dotProduct, smul_dotProduct, smul_eq_mul]; simp [dotProduct, PiLp.single_apply]
  have hw_k_le1 : wStar k ≤ 1 := by
    have h := Finset.single_le_sum (f := fun i : Fin n ↦ wStar i ^ 2)
      (fun i _ ↦ sq_nonneg (wStar i)) (Finset.mem_univ k)
    rw [← EuclideanSpace.real_norm_sq_eq, mem_unitSphere_iff.mp hwStar.1, one_pow] at h
    nlinarith [hwStar.2 k]
  have hsmall_ok : ∀ t : ℝ, |t| ≤ min (1 / 2 : ℝ) (wStar k / 2) →
      (∀ i : Fin n, 0 ≤ (wStar + t • v) i) ∧ wStar + t • v ≠ 0 := by
    intro t ht; have ht1 := ht.trans (min_le_left _ _); have ht2 := ht.trans (min_le_right _ _)
    have hcoeff_pos : 0 < 1 - t * wStar k := by
      have h1 : |t * wStar k| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hk_pos]; nlinarith [abs_nonneg t]
      linarith [le_abs_self (t * wStar k)]
    have hk_t_pos : 0 < (wStar + t • v) k := by
      have hdiff_nn : 0 ≤ 1 - wStar k ^ 2 := by nlinarith [hwStar.2 k]
      have hdiff_le1 : 1 - wStar k ^ 2 ≤ 1 := by nlinarith [sq_nonneg (wStar k)]
      have h1 : |t * (1 - wStar k ^ 2)| ≤ wStar k / 2 := by
        rw [abs_mul, abs_of_nonneg hdiff_nn]; nlinarith [abs_nonneg t]
      have hval : (wStar + t • v) k = wStar k + t * (1 - wStar k ^ 2) := by
        simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte]; ring
      rw [hval]; linarith [neg_abs_le (t * (1 - wStar k ^ 2))]
    refine ⟨fun i ↦ ?_, fun h0 ↦ ?_⟩
    · by_cases hi : i = k
      · subst hi; exact hk_t_pos.le
      · have hval : (wStar + t • v) i = (1 - t * wStar k) * wStar i := by
          simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            PiLp.single_apply, hi, ↓reduceIte]; ring
        rw [hval]; exact mul_nonneg hcoeff_pos.le (hwStar.2 i)
    · have h0' : (wStar + t • v) k = 0 := by rw [h0]; rfl
      linarith
  let b := (1 / 2 : ℝ) * dotProduct (WithLp.ofLp v) ((A2 ρ x).mulVec (WithLp.ofLp v)) -
    ‖v‖ ^ 2 * sphereQuadObj (A2 ρ x) 0 wStar
  let a := dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp v))
  have hδ_pos : 0 < min (1 / 2 : ℝ) (wStar k / 2) := lt_min (by norm_num) (half_pos hk_pos)
  have hge0 : 0 ≤ a := nonneg_of_quad_pert hδ_pos fun t ht htδ ↦
    sphereQuadObj_A2_pert_nonneg hwStar hmin hv_orth
      (hsmall_ok t (by rw [abs_of_pos ht]; exact htδ)).1
      (hsmall_ok t (by rw [abs_of_pos ht]; exact htδ)).2
  have hle0 : 0 ≤ -a := nonneg_of_quad_pert hδ_pos fun t ht htδ ↦ by
    obtain ⟨hnn, hne⟩ := hsmall_ok (-t) (by rw [abs_neg, abs_of_pos ht]; exact htδ)
    calc (0 : ℝ) ≤ (-t) * a + (-t) ^ 2 * b :=
          sphereQuadObj_A2_pert_nonneg hwStar hmin hv_orth hnn hne
      _ = t * (-a) + t ^ 2 * b := by ring
  have ha0 : a = 0 := le_antisymm (by linarith) hge0
  dsimp [a] at ha0; rw [hdot_vw] at ha0; exact sub_eq_zero.mp ha0

private lemma kkt_coord_nonneg_of_zero {ρ : ℝ} {x wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar)
    {i : Fin n} (hi0 : wStar i = 0) : 0 ≤ ((A2 ρ x).mulVec (WithLp.ofLp wStar)) i := by
  let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have heᵢ_orth : ⟪eᵢ, wStar⟫_ℝ = 0 := by simp [eᵢ, EuclideanSpace.inner_single_left, hi0]
  have ha_nn : 0 ≤ dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp eᵢ)) :=
    nonneg_of_quad_pert zero_lt_one fun t ht _ ↦
      sphereQuadObj_A2_pert_nonneg hwStar hmin heᵢ_orth (fun j ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eᵢ, PiLp.single_apply]
        split_ifs <;> linarith [hwStar.2 j, ht.le]) fun h0 ↦ by
        have h0' : (wStar + t • eᵢ) i = 0 := by rw [h0]; rfl
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eᵢ, PiLp.single_apply,
          ↓reduceIte, mul_one, hi0, zero_add] at h0'; linarith
  have ha_eq : dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp eᵢ)) =
      ((A2 ρ x).mulVec (WithLp.ofLp wStar)) i := by
    rw [dotProduct_A2_comm]; simp [dotProduct, eᵢ, PiLp.single_apply]
  linarith

private lemma sphereQuadObj_A2_le_single_zero [NeZero n] {ρ : ℝ}
    {x wStar : EuclideanSpace ℝ (Fin n)} (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar) :
    dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp wStar)) ≤ 2 - ρ * x 0 ^ 2 := by
  have h := hmin (single_zero_mem_unitSpherePlus (n := n))
  change wrdG (hpEReal 2) ρ x wStar ≤ wrdG (hpEReal 2) ρ x (EuclideanSpace.single 0 1) at h
  rw [wrdG_h2_eq_sphereQuadObj hwStar, wrdG_h2_eq_sphereQuadObj single_zero_mem_unitSpherePlus,
    EReal.coe_le_coe_iff, sphereQuadObj_A2_single_zero, sphereQuadObj_zero_linear] at h
  linarith

private lemma dotProduct_A2_neg_of_diag_neg [NeZero n] {ρ : ℝ} {x wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar)
    (htop_neg : 2 - ρ * x 0 ^ 2 < 0) :
    dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp wStar)) < 0 :=
  lt_of_le_of_lt (sphereQuadObj_A2_le_single_zero hwStar hmin) htop_neg

private lemma zero_coord_of_nonneg_diag_ge [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar)
    (htop : 0 ≤ 2 - ρ * x 0 ^ 2) {k : Fin n} (hk : x k < x 0) : wStar k = 0 := by
  by_contra hne0; have hk_pos := lt_of_le_of_ne (hwStar.2 k) (Ne.symm hne0)
  have hle_e₀ := sphereQuadObj_A2_le_single_zero hwStar hmin
  have hterm_nn : ∀ i j : Fin n, 0 ≤ ρ * (x 0 ^ 2 - x i * x j) * wStar i * wStar j := fun i j ↦ by
    have hsq : x i * x j ≤ x 0 ^ 2 := by
      rw [sq]; exact mul_le_mul (hx.2 0 i (Fin.zero_le i)) (hx.2 0 j (Fin.zero_le j))
        (hx.1 j) (hx.1 0)
    exact mul_nonneg (mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hsq)) (hwStar.2 i)) (hwStar.2 j)
  have hk_gt : 0 < ρ * (x 0 ^ 2 - x k * x k) * wStar k * wStar k :=
    mul_pos (mul_pos (mul_pos hρ (sub_pos.mpr (by rw [sq]; exact mul_self_lt_mul_self (hx.1 k) hk)))
      hk_pos) hk_pos
  have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, ρ * (x 0 ^ 2 - x i * x j) * wStar i * wStar j :=
    lt_of_lt_of_le hk_gt ((Finset.single_le_sum (fun j _ ↦ hterm_nn k j) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
        (Finset.mem_univ k)))
  have hdiff_id : dotProduct (WithLp.ofLp wStar) ((A2 ρ x).mulVec (WithLp.ofLp wStar)) -
      (2 - ρ * x 0 ^ 2) * (∑ i : Fin n, wStar i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ρ * (x 0 ^ 2 - x i * x j) * wStar i * wStar j := by
    rw [dotProduct_A2_mulVec, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have h1 : 2 * (∑ i : Fin n, wStar i) ^ 2 - ρ * (∑ i : Fin n, wStar i * x i) ^ 2 -
        (2 - ρ * x 0 ^ 2) * (∑ i : Fin n, wStar i) ^ 2 =
        ρ * x 0 ^ 2 * (∑ i : Fin n, wStar i) ^ 2 - ρ * (∑ i : Fin n, wStar i * x i) ^ 2 := by ring
    have hsq_sum : ∀ f : Fin n → ℝ, (∑ i : Fin n, f i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, f i * f j := fun f ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    rw [h1, hsq_sum (fun i ↦ wStar i * x i), hsq_sum wStar, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hl1_ge1 : 1 ≤ (∑ i : Fin n, wStar i) ^ 2 := by
    rw [← l1Norm_eq_sum_of_nonneg hwStar.2]
    exact one_le_pow₀ (EuclideanSpace.one_le_l1Norm_of_norm_eq_one hwStar.1)
  have hmul_le : 2 - ρ * x 0 ^ 2 ≤ (2 - ρ * x 0 ^ 2) * (∑ i : Fin n, wStar i) ^ 2 := by nlinarith
  linarith

/-- Repaired zero-entry theorem: when $\vx \in \mathbb{R}^n_\downarrow$ is not a scalar multiple
$\alpha\ve$ and $x_n \le \underline{\alpha}/(\rho\|\vx\|_1)$, every minimizer $\vw^\star$ of $G$
on $\mathbb{S}^{n-1}_+$ satisfies $w^\star_n = 0$. -/
theorem wStar_last_eq_zero_of_le [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) {wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar)
    (hle : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ≤
      alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x)) :
    wStar ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ = 0 := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hx_lt := head_gt_last_of_not_smul_onesVecH2 hx hnot
  by_cases htop : 0 ≤ 2 - ρ * x 0 ^ 2
  · exact zero_coord_of_nonneg_diag_ge hρ hx hwStar hmin htop hx_lt
  · by_contra hne0; have hlast_pos := lt_of_le_of_ne (hwStar.2 lastIdx) (Ne.symm hne0)
    have hdot_neg := dotProduct_A2_neg_of_diag_neg hwStar hmin (not_le.mp htop)
    have hgrad_last : ((A2 ρ x).mulVec (WithLp.ofLp wStar)) lastIdx < 0 := by
      rw [kkt_coord_eq_of_pos hwStar hmin hlast_pos]; exact mul_neg_of_pos_of_neg hlast_pos hdot_neg
    have hcoord_pos : ∀ i : Fin n, 0 < wStar i := fun i ↦ by
      by_contra hle0
      have hAi_nn :=
        kkt_coord_nonneg_of_zero hwStar hmin (le_antisymm (not_lt.mp hle0) (hwStar.2 i))
      have hvec := A2_mulVec_eq ρ x wStar
      have hi_val : ((A2 ρ x).mulVec (WithLp.ofLp wStar)) i =
          2 * ⟪onesVecH2 n, wStar⟫_ℝ - ρ * ⟪x, wStar⟫_ℝ * x i := by
        simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply] using
          congrArg (fun z ↦ z i) hvec
      have hl_val : ((A2 ρ x).mulVec (WithLp.ofLp wStar)) lastIdx =
          2 * ⟪onesVecH2 n, wStar⟫_ℝ - ρ * ⟪x, wStar⟫_ℝ * x lastIdx := by
        simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply] using
          congrArg (fun z ↦ z lastIdx) hvec
      have hmul := mul_le_mul_of_nonneg_left (hx.2 i lastIdx (by change i.val ≤ n - 1; omega))
        (mul_nonneg hρ.le (inner_nonneg_of_mem_orthant hx.1 hwStar.2))
      linarith
    let m₀ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ wStar i)
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hcoord_pos i
    have hloc :
        IsLocalMinOn (sphereQuadObj (A2 ρ x) 0) {w : EuclideanSpace ℝ (Fin n) | ‖w‖ = 1} wStar := by
      rw [IsLocalMinOn]; filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds wStar hm₀_pos),
        self_mem_nhdsWithin] with w hw_ball hw_sph
      have hw_mem : w ∈ unitSpherePlus n := ⟨hw_sph, fun i ↦ by
        have hdist : |w i - wStar i| < m₀ := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - wStar) i)
          (by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball)
        linarith [abs_sub_lt_iff.mp hdist,
          Finset.inf'_le (fun j : Fin n ↦ wStar j) (Finset.mem_univ i)]⟩
      have h := hmin hw_mem; change wrdG (hpEReal 2) ρ x wStar ≤ wrdG (hpEReal 2) ρ x w at h
      rwa [wrdG_h2_eq_sphereQuadObj hwStar, wrdG_h2_eq_sphereQuadObj hw_mem,
        EReal.coe_le_coe_iff] at h
    have hglob := isMinOn_sphereQuadObj_of_isLocalMinOn (A2_isHermitian ρ x) zero_lt_one hwStar.1
      hloc (wUnder_ne_zero ρ hnot) (A2_mulVec_wUnder hρ hx.1 hnot)
      (lamUnder_mul_norm_sq_le_dotProduct_A2 hρ hx.1 hnot) (inner_zero_left _)
    have huStar_norm := unit_smul_norm_eq (wUnder_ne_zero ρ hnot)
    have hval_le : sphereQuadObj (A2 ρ x) 0 wStar ≤ (1 / 2 : ℝ) * lamUnder ρ x :=
      (hglob huStar_norm).trans_eq
        ((isMinOn_sphereQuadObj_A2_iff hρ hx.1 hnot huStar_norm).mpr (Or.inl rfl))
    have hval_ge : (1 / 2 : ℝ) * lamUnder ρ x ≤ sphereQuadObj (A2 ρ x) 0 wStar := by
      rw [sphereQuadObj_zero_linear]
      have h := lamUnder_mul_norm_sq_le_dotProduct_A2 hρ hx.1 hnot wStar
      rw [mem_unitSphere_iff.mp hwStar.1, one_pow, mul_one] at h; linarith
    rcases (isMinOn_sphereQuadObj_A2_iff hρ hx.1 hnot hwStar.1).mp
        (le_antisymm hval_le hval_ge) with hw_pos | hw_neg
    · have hw_last : wStar lastIdx = ‖wUnder ρ x‖⁻¹ * wUnder ρ x lastIdx := by rw [hw_pos]; rfl
      have hwStar_le : wStar lastIdx ≤ 0 := by
        rw [hw_last]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (by rw [wUnder_apply]; linarith)
      linarith
    · have hw0_neg : wStar 0 < 0 := by
        rw [hw_neg]; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, neg_lt_zero]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (wUnder_ne_zero ρ hnot)))
          (wUnder_zero_pos hρ hx hnot)
      linarith [hcoord_pos 0]

/-- Counterexample showing why `¬ ∃ α, x = α • onesVecH2 n` is necessary in
`wStar_last_eq_zero_of_le`. -/
theorem counterexample_zero_entry_smul_onesVec :
    let ρ : ℝ := 1; let x : EuclideanSpace ℝ (Fin 2) := onesVecH2 2
    let wStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    0 < ρ ∧ x ∈ monotoneCone 2 ∧
    x 1 ≤ alphaUnder ρ x / (ρ * EuclideanSpace.l1Norm x) ∧
    wStar ∈ unitSpherePlus 2 ∧
    IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus 2) wStar ∧ wStar 1 ≠ 0 := by
  intro ρ x wStar
  have hnorm_sq : ‖x‖ ^ 2 = 2 := norm_sq_onesVecH2 2
  have hl1 : EuclideanSpace.l1Norm x = 2 := l1Norm_onesVecH2 2
  have hdelta : delta2 ρ x = 1 := by rw [delta2_def, hnorm_sq, hl1]; dsimp [ρ]; norm_num
  have halphaUnder : alphaUnder ρ x = 2 := by
    rw [alphaUnder_def, hnorm_sq, hdelta]; dsimp [ρ]; norm_num
  have hwStar_mem : wStar ∈ unitSpherePlus 2 :=
    ⟨by simp [wStar], fun i ↦ by by_cases hi : i = 1 <;> simp [wStar, PiLp.single_apply, hi]⟩
  refine ⟨by norm_num, onesVecH2_mem_monotoneCone 2, ?_, hwStar_mem, fun w hw ↦ ?_, by simp [wStar]⟩
  · rw [halphaUnder, hl1]; dsimp [ρ, x]; norm_num [onesVecH2_apply]
  · change wrdG (hpEReal 2) ρ x wStar ≤ wrdG (hpEReal 2) ρ x w
    rw [show x = (1 : ℝ) • onesVecH2 2 from (one_smul _ _).symm,
      wrdG_h2_smul_onesVecH2 ρ 1 hwStar_mem, wrdG_h2_smul_onesVecH2 ρ 1 hw,
      EReal.coe_le_coe_iff, show EuclideanSpace.l1Norm wStar = 1 by simp [wStar], one_pow]
    have h1 := one_le_pow₀ (EuclideanSpace.one_le_l1Norm_of_norm_eq_one hw.1) (n := 2)
    dsimp [ρ]; linarith

end ZeroEntryAndErratum

/-! ### 4. Index threshold $\mu_2(\rho,\vx)$ and reduction (`\eqref{eq:mu}`, `thm:Main`) -/

section ReductionTheorem

variable {n : ℕ}

/-- Index count $\mu_2(\rho, \vx) = |\{i \mid 2 - \rho x_0 x_i < 0\}|$. -/
noncomputable def mu2 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical exact if hn : 0 < n then
    (Finset.univ.filter (fun i : Fin n ↦ 2 - ρ * x ⟨0, hn⟩ * x i < 0)).card else 0
lemma mu2_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mu2 ρ x = by classical exact if hn : 0 < n then
      (Finset.univ.filter (fun i : Fin n ↦ 2 - ρ * x ⟨0, hn⟩ * x i < 0)).card else 0 := rfl

lemma mu2_le_card (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : mu2 ρ x ≤ n := by
  classical rw [mu2_def]; split_ifs with hn
  · exact Finset.card_filter_le (Finset.univ : Finset (Fin n)) _ |>.trans_eq (Fintype.card_fin n)
  · exact Nat.zero_le n

lemma lt_mu2_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (i : Fin n) : i.val < mu2 ρ x ↔ 2 - ρ * x 0 * x i < 0 := by
  classical have hn := NeZero.pos n
  let P : Fin n → Prop := fun j ↦ 2 - ρ * x 0 * x j < 0; let S := Finset.univ.filter P
  have hS_down : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P] at hb ⊢
    have hmul := mul_le_mul_of_nonneg_left (hx.2 a b hab) (mul_nonneg hρ.le (hx.1 0)); linarith
  have hS_eq : S = Finset.univ.filter (fun j : Fin n ↦ j.val < S.card) := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
      ?_
    · have hle_card := Finset.card_le_card fun a ha ↦ hS_down a j (Finset.mem_Iic.mp ha) hj
      rw [Fin.card_Iic] at hle_card; omega
    · have hle : S.card ≤ n := by
        simpa [S] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) P
      have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < S.card).card =
          (Finset.range S.card).card := by
        refine Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨m, hm'.trans_le hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      rw [hbij, Finset.card_range]
  have hmem : i ∈ S ↔ i.val < S.card := by
    nth_rw 1 [hS_eq]; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hmu_eq : mu2 ρ x = S.card := by rw [mu2_def, dite_eq_left hn]; rfl
  rw [hmu_eq]; exact hmem.symm

lemma mu2_eq_zero_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) : mu2 ρ x = 0 ↔ 0 ≤ 2 - ρ * x 0 ^ 2 := by
  have h0 := lt_mu2_iff hρ hx (0 : Fin n)
  change 0 < mu2 ρ x ↔ 2 - ρ * x 0 * x 0 < 0 at h0; rw [mul_assoc, ← sq] at h0
  constructor
  · intro h; rw [h] at h0; exact not_lt.mp fun hlt ↦ Nat.not_lt_zero 0 (h0.mpr hlt)
  · intro h; by_contra hne; exact (not_le.mpr (h0.mp (Nat.pos_of_ne_zero hne))) h

lemma A2_nonneg_of_mu2_le [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) {i j : Fin n} (hij : mu2 ρ x ≤ i.val ∨ mu2 ρ x ≤ j.val) :
    0 ≤ A2 ρ x i j := by
  rw [A2_apply]; have hx0_nn := hx.1 0
  rcases hij with hi | hj
  · have hi_nn := not_lt.mp ((lt_mu2_iff hρ hx i).not.mp (not_lt.mpr hi))
    have hj_le := hx.2 0 j (Fin.zero_le j); nlinarith [mul_nonneg hρ.le (hx.1 i)]
  · have hj_nn := not_lt.mp ((lt_mu2_iff hρ hx j).not.mp (not_lt.mpr hj))
    have hi_le := hx.2 0 i (Fin.zero_le i); nlinarith [mul_nonneg hρ.le (hx.1 j)]

/-- Prefix truncation of `x : EuclideanSpace ℝ (Fin n)` to dimension `k`. -/
def prefixVec (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ if h : i.val < n then x ⟨i.val, h⟩ else 0)
lemma prefixVec_def (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    prefixVec k x = WithLp.toLp 2 (fun i : Fin k ↦ if h : i.val < n then x ⟨i.val, h⟩ else 0) := rfl
@[simp, grind =] lemma prefixVec_apply_lt {k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {i : Fin k} (hi : i.val < n) : prefixVec k x i = x ⟨i.val, hi⟩ := by simp [prefixVec_def, hi]

lemma prefixVec_mem_monotoneCone {k : ℕ} (hk : k ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) : prefixVec k x ∈ monotoneCone k :=
  ⟨fun i ↦ by rw [prefixVec_apply_lt x (i.isLt.trans_le hk)]; exact hx.1 _,
   fun i j hij ↦ by
    rw [prefixVec_apply_lt x (i.isLt.trans_le hk), prefixVec_apply_lt x (j.isLt.trans_le hk)]
    exact hx.2 ⟨i.val, i.isLt.trans_le hk⟩ ⟨j.val, j.isLt.trans_le hk⟩ hij⟩

/-- Zero-padding of `w : EuclideanSpace ℝ (Fin k)` to dimension `n`. -/
def padZeroVec (n : ℕ) {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if h : i.val < k then w ⟨i.val, h⟩ else 0)
lemma padZeroVec_def (n : ℕ) {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) :
    padZeroVec n w = WithLp.toLp 2 (fun i : Fin n ↦ if h : i.val < k then w ⟨i.val, h⟩ else 0) :=
  rfl
@[simp, grind =] lemma padZeroVec_apply_lt {k : ℕ} (w : EuclideanSpace ℝ (Fin k))
    {i : Fin n} (hi : i.val < k) : padZeroVec n w i = w ⟨i.val, hi⟩ := by simp [padZeroVec_def, hi]
@[simp, grind =] lemma padZeroVec_apply_ge {k : ℕ} (w : EuclideanSpace ℝ (Fin k))
    {i : Fin n} (hi : k ≤ i.val) : padZeroVec n w i = 0 := by simp [padZeroVec_def, not_lt.mpr hi]

lemma padZeroVec_prefixVec_eq_self {k : ℕ} (hk : k ≤ n) {w : EuclideanSpace ℝ (Fin n)}
    (hzero : ∀ i : Fin n, k ≤ i.val → w i = 0) : padZeroVec n (prefixVec k w) = w := by
  ext i; by_cases hi : i.val < k
  · simp [hi, hi.trans_le hk]
  · rw [padZeroVec_apply_ge _ (not_lt.mp hi), hzero i (not_lt.mp hi)]

lemma prefixVec_padZeroVec {k : ℕ} (hk : k ≤ n) (w : EuclideanSpace ℝ (Fin k)) :
    prefixVec k (padZeroVec n w) = w := by
  ext i; rw [prefixVec_apply_lt (padZeroVec n w) (i.isLt.trans_le hk),
    @padZeroVec_apply_lt n k w ⟨i.val, i.isLt.trans_le hk⟩ i.isLt]

private lemma sum_eq_sum_prefix {k : ℕ} (hk : k ≤ n) (g : Fin n → ℝ)
    (h0 : ∀ i : Fin n, k ≤ i.val → g i = 0) :
    ∑ i : Fin n, g i = ∑ j : Fin k, g ⟨j.val, j.isLt.trans_le hk⟩ := by
  let f : Fin k → Fin n := fun j ↦ ⟨j.val, j.isLt.trans_le hk⟩
  have hfinj : Function.Injective f := fun _ _ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi ↦ ?_,
    Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
  exact h0 i (by by_contra hlt; exact hi (Finset.mem_image.mpr
    ⟨⟨i.val, not_le.mp hlt⟩, Finset.mem_univ _, rfl⟩))

lemma padZeroVec_mem_unitSpherePlus {k : ℕ} (hk : k ≤ n) (w : EuclideanSpace ℝ (Fin k)) :
    padZeroVec n w ∈ unitSpherePlus n ↔ w ∈ unitSpherePlus k := by
  have hnorm_sq : ‖padZeroVec n w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sum_eq_sum_prefix hk
      (fun i ↦ padZeroVec n w i ^ 2) fun i hi ↦ by
        rw [padZeroVec_apply_ge w hi, zero_pow two_ne_zero]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [@padZeroVec_apply_lt n k w _ j.isLt]
  have hnorm_eq : ‖padZeroVec n w‖ = ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg w), hnorm_sq]
  refine ⟨fun ⟨hsph, hnn⟩ ↦
    ⟨by rw [mem_unitSphere_iff, ← hnorm_eq]; exact mem_unitSphere_iff.mp hsph,
      fun j ↦ by have h := hnn ⟨j.val, j.isLt.trans_le hk⟩
                 rwa [@padZeroVec_apply_lt n k w _ j.isLt] at h⟩,
    fun ⟨hsph, hnn⟩ ↦ ⟨by rw [mem_unitSphere_iff, hnorm_eq]; exact mem_unitSphere_iff.mp hsph,
    fun i ↦ by
      by_cases hi : i.val < k
      · rw [padZeroVec_apply_lt w hi]; exact hnn _
      · rw [padZeroVec_apply_ge w (not_lt.mp hi)]⟩⟩

lemma wrdG_h2_padZeroVec {k : ℕ} (hk : k ≤ n) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin k)} (hw : w ∈ unitSpherePlus k) :
    wrdG (hpEReal 2) ρ x (padZeroVec n w) = wrdG (hpEReal 2) ρ (prefixVec k x) w := by
  have hpad := (padZeroVec_mem_unitSpherePlus hk w).mpr hw
  rw [wrdG_h2_eq_sphereQuadObj hpad, wrdG_h2_eq_sphereQuadObj hw, sphereQuadObj_A2_eq,
    sphereQuadObj_A2_eq]
  have hsum : ∑ i : Fin n, padZeroVec n w i = ∑ j : Fin k, w j := by
    rw [sum_eq_sum_prefix hk (fun i ↦ padZeroVec n w i) fun i hi ↦ padZeroVec_apply_ge w hi]
    exact Finset.sum_congr rfl fun j _ ↦ @padZeroVec_apply_lt n k w _ j.isLt
  have hinner : ⟪x, padZeroVec n w⟫_ℝ = ⟪prefixVec k x, w⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    rw [sum_eq_sum_prefix hk (fun i ↦ padZeroVec n w i * x i) fun i hi ↦ by
      rw [padZeroVec_apply_ge w hi, zero_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [@padZeroVec_apply_lt n k w _ j.isLt, prefixVec_apply_lt x (j.isLt.trans_le hk)]
  rw [hsum, hinner]

/-- First case of the reduction theorem: when $\mu_2(\rho,\vx) = 0$, $\ve_1$ minimizes $G$,
every minimizer vanishes where $x_i < x_0$, and $0 \in \mathrm{prox}_{h_2/\rho}(\vx)$. -/
theorem isMinOn_wrdG_h2_of_mu2_eq_zero [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) (hmu : mu2 ρ x = 0) :
    IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) (EuclideanSpace.single 0 1) ∧
    (∀ w ∈ unitSpherePlus n, IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) w →
      ∀ i : Fin n, x i < x 0 → w i = 0) ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈ proxOp (hpEReal 2) (1 / ρ) x := by
  have htop := (mu2_eq_zero_iff hρ hx).mp hmu; let e₀ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ unitSpherePlus n := single_zero_mem_unitSpherePlus
  have hG_e₀ : wrdG (hpEReal 2) ρ x e₀ = (((1 / 2 : ℝ) * (2 - ρ * x 0 ^ 2) : ℝ) : EReal) := by
    rw [wrdG_h2_eq_sphereQuadObj he₀_mem, sphereQuadObj_A2_single_zero]
  have hmin_e₀ : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) e₀ := by
    intro w hw; change wrdG (hpEReal 2) ρ x e₀ ≤ wrdG (hpEReal 2) ρ x w
    rw [hG_e₀, wrdG_h2_eq_sphereQuadObj hw, EReal.coe_le_coe_iff, sphereQuadObj_A2_eq]
    have hl1_ge1 : 1 ≤ (∑ i : Fin n, w i) ^ 2 := by
      rw [← l1Norm_eq_sum_of_nonneg hw.2]
      exact one_le_pow₀ (EuclideanSpace.one_le_l1Norm_of_norm_eq_one hw.1)
    have hinner_le : ⟪x, w⟫_ℝ ≤ x 0 * ∑ i : Fin n, w i := by
      rw [PiLp.inner_apply, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
        change w i * x i ≤ x 0 * w i; rw [mul_comm (x 0) (w i)]
        exact mul_le_mul_of_nonneg_left (hx.2 0 i (Fin.zero_le i)) (hw.2 i)
    have hneg : -(x 0 * ∑ i : Fin n, w i) ≤ ⟪x, w⟫_ℝ :=
      (neg_nonpos.mpr (mul_nonneg (hx.1 0) (Finset.sum_nonneg fun i _ ↦ hw.2 i))).trans
        (inner_nonneg_of_mem_orthant hx.1 hw.2)
    have hinner_sq : ⟪x, w⟫_ℝ ^ 2 ≤ x 0 ^ 2 * (∑ i : Fin n, w i) ^ 2 := by
      have hsq := sq_le_sq' hneg hinner_le; rwa [mul_pow] at hsq
    nlinarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ proxOp (hpEReal 2) (1 / ρ) x := by
    rcases eq_or_lt_of_le (hx.1 0) with hx0 | hx0_pos
    · have hx_zero : x = 0 := by
        ext i; exact le_antisymm ((hx.2 0 i (Fin.zero_le i)).trans hx0.symm.le) (hx.1 i)
      rw [hx_zero, proxOp_h2_zero hρ]; exact Set.mem_singleton 0
    · have hinner_pos : 0 < ⟪x, e₀⟫_ℝ := by
        simpa [e₀, EuclideanSpace.inner_single_right] using hx0_pos
      have hF_le : wrdF (hpEReal 2) ρ x 0 ≤ wrdF (hpEReal 2) ρ x (⟪x, e₀⟫_ℝ • e₀) := by
        rcases eq_or_lt_of_le htop with heq | hlt
        · exact ((wrdG_h2_dStep_eq_iff he₀_mem hinner_pos).mpr (by rw [hG_e₀, ← heq]; simp)).ge
        · have hG_pos : 0 < wrdG (hpEReal 2) ρ x e₀ := by
            rw [hG_e₀]; change ((0 : ℝ) : EReal) < (((1 / 2 : ℝ) * (2 - ρ * x 0 ^ 2) : ℝ) : EReal)
            rw [EReal.coe_lt_coe_iff]; linarith
          exact ((wrdG_h2_dStep_gt_iff he₀_mem hinner_pos).mpr hG_pos).le
      have hiff := wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 2 n)
        (isSignedPermInvariant_hpEReal 2 n) (isProperLsc_hpEReal 2 n) hρ hx he₀_mem hmin_e₀
      rcases eq_or_lt_of_le hF_le with hEq | hLt
      · exact (hiff.2.1 hEq).1
      · exact hiff.1 hLt
  exact ⟨hmin_e₀, fun w hw hw_min i hi ↦ zero_coord_of_nonneg_diag_ge hρ hx hw hw_min htop hi,
    h0_mem⟩

/-- Zero-entry property in the reduction theorem: when $1 \le \mu_2(\rho,\vx)$, every minimizer
$\vw^\star$ of $G$ on $\mathbb{S}^{n-1}_+$ has $w^\star_i = 0$ for all $i \ge \mu_2(\rho,\vx)$. -/
theorem zero_entries_of_isMinOn_wrdG_h2 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hmu : 1 ≤ mu2 ρ x) {wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar)
    {i : Fin n} (hi : mu2 ρ x ≤ i.val) : wStar i = 0 := by
  have hn_pos := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hmu (mu2_le_card ρ x))
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have htop_neg : 2 - ρ * x 0 ^ 2 < 0 := by
    have h0 := (lt_mu2_iff hρ hx (0 : Fin n)).mp (lt_of_lt_of_le Nat.zero_lt_one hmu)
    rw [mul_assoc, ← sq] at h0; exact h0
  have hdot_neg := dotProduct_A2_neg_of_diag_neg hwStar hmin htop_neg
  by_contra hne0; have hi_pos := lt_of_le_of_ne (hwStar.2 i) (Ne.symm hne0)
  have hgrad_neg : ((A2 ρ x).mulVec (WithLp.ofLp wStar)) i < 0 := by
    rw [kkt_coord_eq_of_pos hwStar hmin hi_pos]; exact mul_neg_of_pos_of_neg hi_pos hdot_neg
  have hgrad_nn : 0 ≤ ((A2 ρ x).mulVec (WithLp.ofLp wStar)) i := by
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (A2_nonneg_of_mu2_le hρ hx (Or.inl hi)) (hwStar.2 j)
  linarith

/-- Second case of the reduction theorem: when $1 \le \mu_2(\rho,\vx)$, the minimizers of $G$ for
$\vx$ on $\mathbb{S}^{n-1}_+$ are precisely the zero-padded minimizers on
$\mathbb{S}^{\mu_2(\rho,\vx)-1}_+$ for the prefix $\tilde{\vx}$. -/
theorem isMinOn_wrdG_h2_iff_padZeroVec_of_mu2 {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) (hmu : 1 ≤ mu2 ρ x)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSpherePlus n) :
    IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) w ↔
      ∃ wTilde ∈ unitSpherePlus (mu2 ρ x),
        IsMinOn (wrdG (hpEReal 2) ρ (prefixVec (mu2 ρ x) x)) (unitSpherePlus (mu2 ρ x)) wTilde ∧
        w = padZeroVec n wTilde := by
  let k := mu2 ρ x; have hk_le := mu2_le_card ρ x
  constructor
  · intro hw_min; let wTilde := prefixVec k w
    have hw_eq : w = padZeroVec n wTilde := (padZeroVec_prefixVec_eq_self hk_le fun i hi ↦
      zero_entries_of_isMinOn_wrdG_h2 hρ hx hmu hw hw_min hi).symm
    have hwTilde_mem := (padZeroVec_mem_unitSpherePlus hk_le wTilde).mp (hw_eq ▸ hw)
    refine ⟨wTilde, hwTilde_mem, fun v hv ↦ ?_, hw_eq⟩
    change wrdG (hpEReal 2) ρ (prefixVec k x) wTilde ≤ wrdG (hpEReal 2) ρ (prefixVec k x) v
    rw [← wrdG_h2_padZeroVec hk_le ρ x hwTilde_mem, ← wrdG_h2_padZeroVec hk_le ρ x hv, ← hw_eq]
    exact hw_min ((padZeroVec_mem_unitSpherePlus hk_le v).mpr hv)
  · rintro ⟨wTilde, hwTilde_mem, hwTilde_min, rfl⟩ v hv
    have : NeZero k := ⟨Nat.ne_of_gt hmu⟩; have : NeZero n := ⟨Nat.ne_of_gt (le_trans hmu hk_le)⟩
    obtain ⟨wStar, hwStar_mem, hwStar_min⟩ := exists_isMinOn_wrdG (isProperLsc_hpEReal 2 n).2.2 ρ x
    let wStarTilde := prefixVec k wStar
    have hwStar_eq : wStar = padZeroVec n wStarTilde :=
      (padZeroVec_prefixVec_eq_self hk_le fun i hi ↦
        zero_entries_of_isMinOn_wrdG_h2 hρ hx hmu hwStar_mem hwStar_min hi).symm
    have hwStarTilde_mem := (padZeroVec_mem_unitSpherePlus hk_le wStarTilde).mp
      (hwStar_eq ▸ hwStar_mem)
    change wrdG (hpEReal 2) ρ x (padZeroVec n wTilde) ≤ wrdG (hpEReal 2) ρ x v
    rw [wrdG_h2_padZeroVec hk_le ρ x hwTilde_mem]
    calc wrdG (hpEReal 2) ρ (prefixVec k x) wTilde
        ≤ wrdG (hpEReal 2) ρ (prefixVec k x) wStarTilde := hwTilde_min hwStarTilde_mem
      _ = wrdG (hpEReal 2) ρ x wStar := by
          rw [← wrdG_h2_padZeroVec hk_le ρ x hwStarTilde_mem, ← hwStar_eq]
      _ ≤ wrdG (hpEReal 2) ρ x v := hwStar_min hv

theorem isMinOn_wrdG_h2_padZeroVec_of_mu2 {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) (hmu : 1 ≤ mu2 ρ x)
    {wTilde : EuclideanSpace ℝ (Fin (mu2 ρ x))} (hwTilde : wTilde ∈ unitSpherePlus (mu2 ρ x))
    (hwTilde_min : IsMinOn (wrdG (hpEReal 2) ρ (prefixVec (mu2 ρ x) x))
      (unitSpherePlus (mu2 ρ x)) wTilde) :
    padZeroVec n wTilde ∈ unitSpherePlus n ∧
    IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) (padZeroVec n wTilde) := by
  have hpad := (padZeroVec_mem_unitSpherePlus (mu2_le_card ρ x) wTilde).mpr hwTilde
  exact ⟨hpad, (isMinOn_wrdG_h2_iff_padZeroVec_of_mu2 hρ hx hmu hpad).mpr
    ⟨wTilde, hwTilde, hwTilde_min, rfl⟩⟩

end ReductionTheorem

/-! ### 5. Four-dimensional examples, sparsity threshold, and Algorithm 1 (`alg:prox_h2`) -/
section ExamplesSparsityAndAlgorithm

/-- Four-dimensional test vector $\vx = [2.5, 1.5, 1, 0.5]^\top$. -/
noncomputable def ex4Vec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![5 / 2, 3 / 2, 1, 1 / 2]

lemma ex4Vec_mem_monotoneCone : ex4Vec ∈ monotoneCone 4 :=
  ⟨fun i ↦ by fin_cases i <;> simp [ex4Vec] <;> norm_num,
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [ex4Vec] at hij ⊢ <;> norm_num⟩

lemma ex4Vec_not_smul_onesVecH2 : ¬ ∃ α : ℝ, ex4Vec = α • onesVecH2 4 := by
  rintro ⟨α, h⟩
  have h0 : ex4Vec 0 = α := by simpa [onesVecH2_apply] using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : ex4Vec 1 = α := by simpa [onesVecH2_apply] using congrFun (congrArg WithLp.ofLp h) 1
  simp only [ex4Vec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; linarith

private lemma l1Norm_ex4Vec : EuclideanSpace.l1Norm ex4Vec = 11 / 2 := by
  rw [l1Norm_eq_sum_of_nonneg ex4Vec_mem_monotoneCone.1, Fin.sum_univ_four]; simp [ex4Vec]; norm_num

private lemma norm_sq_ex4Vec : ‖ex4Vec‖ ^ 2 = 39 / 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [ex4Vec]; norm_num

lemma A2_ex4_rho1 :
    A2 (5 / 2) ex4Vec = (1 / 8 : ℝ) • Matrix.of ![![-109, -59, -34, -9],
      ![-59, -29, -14, 1], ![-34, -14, -4, 6], ![-9, 1, 6, 11]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex4Vec, A2_apply] <;> norm_num

lemma mu2_ex4_rho1 : mu2 (5 / 2) ex4Vec = 4 :=
  le_antisymm (mu2_le_card _ _) (Nat.succ_le_of_lt ((lt_mu2_iff (by norm_num)
    ex4Vec_mem_monotoneCone 3).mpr (by simp [ex4Vec]; norm_num)))

private lemma sqrt_div_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a / b ^ 2) = Real.sqrt a / b := by rw [Real.sqrt_div ha, Real.sqrt_sq hb]

lemma wUnder_ex4_rho1_last_pos : 0 < wUnder (5 / 2) ex4Vec 3 := by
  have hdelta : delta2 (5 / 2) ex4Vec = 28361 / 16 ^ 2 := by
    rw [delta2_def, l1Norm_ex4Vec, norm_sq_ex4Vec]; norm_num
  have hsqrt_gt : (168 : ℝ) < Real.sqrt 28361 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 168)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have ha_lt : alphaUnder (5 / 2) ex4Vec < 91 / 16 := by
    rw [alphaUnder_def, norm_sq_ex4Vec, hdelta, sqrt_div_sq (by norm_num) (by norm_num)]
    norm_num at *; linarith
  rw [wUnder_apply, l1Norm_ex4Vec, show ex4Vec 3 = 1 / 2 by simp [ex4Vec]]
  linarith [div_lt_div_of_pos_right ha_lt (by norm_num : (0 : ℝ) < 5 / 2 * (11 / 2))]

lemma A2_ex4_rho2 :
    A2 (9 / 5) ex4Vec = (1 / 20 : ℝ) • Matrix.of ![![-185, -95, -50, -5],
      ![-95, -41, -14, 13], ![-50, -14, 4, 22], ![-5, 13, 22, 31]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex4Vec, A2_apply] <;> norm_num

lemma mu2_ex4_rho2 : mu2 (9 / 5) ex4Vec = 4 :=
  le_antisymm (mu2_le_card _ _) (Nat.succ_le_of_lt ((lt_mu2_iff (by norm_num)
    ex4Vec_mem_monotoneCone 3).mpr (by simp [ex4Vec]; norm_num)))

lemma ex4_rho2_last_le :
    ex4Vec 3 ≤ alphaUnder (9 / 5) ex4Vec / ((9 / 5) * EuclideanSpace.l1Norm ex4Vec) := by
  have hdelta : delta2 (9 / 5) ex4Vec = 86881 / 40 ^ 2 := by
    rw [delta2_def, l1Norm_ex4Vec, norm_sq_ex4Vec]; norm_num
  have hsqrt_lt : Real.sqrt 86881 < 295 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have ha_ge : 27 / 5 ≤ alphaUnder (9 / 5) ex4Vec := by
    rw [alphaUnder_def, norm_sq_ex4Vec, hdelta, sqrt_div_sq (by norm_num) (by norm_num)]
    norm_num at *; linarith
  rw [show ex4Vec 3 = 1 / 2 by simp [ex4Vec], l1Norm_ex4Vec]
  linarith [div_le_div_of_nonneg_right ha_ge (by norm_num : (0 : ℝ) ≤ 9 / 5 * (11 / 2))]

lemma wUnder_ex4_rho2_prefix3_last_pos : 0 < wUnder (9 / 5) (prefixVec 3 ex4Vec) 2 := by
  have hp_mono := prefixVec_mem_monotoneCone (by decide : 3 ≤ 4) ex4Vec_mem_monotoneCone
  have hl1 : EuclideanSpace.l1Norm (prefixVec 3 ex4Vec) = 5 := by
    rw [l1Norm_eq_sum_of_nonneg hp_mono.1, Fin.sum_univ_three]; simp [ex4Vec]; norm_num
  have hnorm_sq : ‖prefixVec 3 ex4Vec‖ ^ 2 = 19 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [ex4Vec]; norm_num
  have hdelta : delta2 (9 / 5) (prefixVec 3 ex4Vec) = 17361 / 20 ^ 2 := by
    rw [delta2_def, hl1, hnorm_sq]; norm_num
  have hsqrt_gt : (131 : ℝ) < Real.sqrt 17361 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 131)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have ha_lt : alphaUnder (9 / 5) (prefixVec 3 ex4Vec) < 5 := by
    rw [alphaUnder_def, hnorm_sq, hdelta, sqrt_div_sq (by norm_num) (by norm_num)]
    norm_num at *; linarith
  rw [wUnder_apply, hl1, show prefixVec 3 ex4Vec 2 = 1 by simp [ex4Vec]]
  linarith [div_lt_div_of_pos_right ha_lt (by norm_num : (0 : ℝ) < (9 / 5 : ℝ) * 5)]

/-- Sparsity threshold: whenever $\|x\|_\infty \le \sqrt{2/\rho}$, the zero vector lies in
`proxOp (hpEReal 2) (1 / ρ) x`. -/
theorem zero_mem_proxOp_h2_of_norm_inf_le {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) (hinf : ‖WithLp.ofLp x‖ ≤ Real.sqrt (2 / ρ)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ proxOp (hpEReal 2) (1 / ρ) x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hx0 : x = 0 := by ext i; exact Fin.elim0 i
    rw [hx0, proxOp_h2_zero hρ]; exact Set.mem_singleton 0
  · have : NeZero n := ⟨hn_pos.ne'⟩
    obtain ⟨p, hp⟩ := exists_signedPerm_mem_monotoneCone x; let y := signedPermAct p x
    have hy0_le : y 0 ≤ Real.sqrt (2 / ρ) := by
      have h0 : |y 0| = |(if p.sign (p.perm⁻¹ 0) then (-1 : ℝ) else 1) * x (p.perm⁻¹ 0)| := rfl
      rw [abs_of_nonneg (hp.1 0), abs_mul] at h0
      have hs : |(if p.sign (p.perm⁻¹ 0) then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
      have hle_inf : |x (p.perm⁻¹ 0)| ≤ ‖WithLp.ofLp x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) (p.perm⁻¹ 0)
      rw [hs, one_mul] at h0; linarith
    have hdiag_nn : 0 ≤ 2 - ρ * y 0 ^ 2 := by
      have hsq := (sq_le_sq' (by linarith [hp.1 0]) hy0_le).trans_eq
        (Real.sq_sqrt (div_pos two_pos hρ).le)
      linarith [(le_div_iff₀' hρ).mp hsq]
    have h0y := (isMinOn_wrdG_h2_of_mu2_eq_zero hρ hp ((mu2_eq_zero_iff hρ hp).mpr hdiag_nn)).2.2
    exact (proxOp_signedPermInvariant (isSignedPermInvariant_hpEReal 2 n) p
      (one_div_pos.mpr hρ)).mpr (by simpa using h0y)

/-- Recursive optimal unit-sphere direction on a positive monotone prefix `y` satisfying
`2 - ρ * y 0 ^ 2 < 0` (inner loop of Algorithm 1). -/
noncomputable def algProxH2WPrefix (ρ : ℝ) :
    (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)
  | 0, _ => 0
  | 1, _ => EuclideanSpace.single 0 1
  | k + 2, y => by
    classical exact if ∃ α : ℝ, y = α • onesVecH2 (k + 2) then
      (Real.sqrt (k + 2 : ℕ))⁻¹ • onesVecH2 (k + 2)
    else if (y ⟨k + 1, Nat.lt_succ_self _⟩ ≤
        alphaUnder ρ y / (ρ * EuclideanSpace.l1Norm y)) then
      padZeroVec (k + 2) (algProxH2WPrefix ρ (k + 1) (prefixVec (k + 1) y))
    else ‖wUnder ρ y‖⁻¹ • wUnder ρ y

/-- Algorithm 1 (`alg:prox_h2`): exact solver returning an element of
`proxOp (hpEReal 2) (1 / ρ) x`. -/
noncomputable def algProxH2 {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let p := (exists_signedPerm_mem_monotoneCone x).choose
  let y := signedPermAct p x; let k := mu2 ρ y
  if k = 0 then 0 else
    let w := padZeroVec n (algProxH2WPrefix ρ k (prefixVec k y))
    signedPermAct p⁻¹ (⟪y, w⟫_ℝ • w)

theorem algProxH2WPrefix_isMinOn {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ {k : ℕ} [NeZero k] {y : EuclideanSpace ℝ (Fin k)}, y ∈ monotoneCone k →
      2 - ρ * y 0 ^ 2 < 0 →
      algProxH2WPrefix ρ k y ∈ unitSpherePlus k ∧
        IsMinOn (wrdG (hpEReal 2) ρ y) (unitSpherePlus k) (algProxH2WPrefix ρ k y)
  | 0, hk, _, _, _ => absurd rfl hk.out
  | 1, _, y, _, _ => by
    refine ⟨single_zero_mem_unitSpherePlus, fun w hw ↦ ?_⟩
    have hsq : w 0 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_unitSphere_iff.mp hw.1)
      rw [EuclideanSpace.real_norm_sq_eq] at h; simpa using h
    have hw_eq : w = EuclideanSpace.single 0 1 := by
      have hw0 := (sq_eq_one_iff.mp hsq).resolve_right (by linarith [hw.2 0])
      ext i; fin_cases i; simp [hw0]
    rw [hw_eq]; dsimp [algProxH2WPrefix]; exact le_rfl
  | k + 2, _, y, hy, htop => by
    classical dsimp [algProxH2WPrefix]
    by_cases hsmul : ∃ α : ℝ, y = α • onesVecH2 (k + 2)
    · rw [ite_eq_left hsmul]; obtain ⟨α, rfl⟩ := hsmul
      have hgt : 2 < ρ * α ^ 2 := by
        have hy0 : (α • onesVecH2 (k + 2)) 0 = α := by simp [onesVecH2_apply]
        rw [hy0] at htop; linarith
      let wStar : EuclideanSpace ℝ (Fin (k + 2)) := (Real.sqrt (k + 2 : ℕ))⁻¹ • onesVecH2 (k + 2)
      have hn_pos : (0 : ℝ) < (k + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hsqn_pos := Real.sqrt_pos.mpr hn_pos
      have hwStar_mem : wStar ∈ unitSpherePlus (k + 2) :=
        ⟨by rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqn_pos.le),
          norm_onesVecH2, inv_mul_cancel₀ hsqn_pos.ne'], fun i ↦ by
          simp only [wStar, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]
          exact inv_nonneg.mpr hsqn_pos.le⟩
      have hl1_wStar : EuclideanSpace.l1Norm wStar = Real.sqrt (k + 2 : ℕ) := by
        rw [EuclideanSpace.l1Norm_smul, abs_of_pos (inv_pos.mpr hsqn_pos), l1Norm_onesVecH2,
          inv_mul_eq_div, div_eq_iff hsqn_pos.ne', Real.mul_self_sqrt hn_pos.le]
      refine ⟨hwStar_mem, fun w hw ↦ ?_⟩
      change wrdG (hpEReal 2) ρ (α • onesVecH2 (k + 2)) wStar ≤
        wrdG (hpEReal 2) ρ (α • onesVecH2 (k + 2)) w
      rw [wrdG_h2_smul_onesVecH2 ρ α hwStar_mem, wrdG_h2_smul_onesVecH2 ρ α hw,
        EReal.coe_le_coe_iff, hl1_wStar, Real.sq_sqrt hn_pos.le]
      have hl1_le : EuclideanSpace.l1Norm w ^ 2 ≤ (k + 2 : ℕ) := by
        have h1 : EuclideanSpace.l1Norm w ≤ Real.sqrt (k + 2 : ℕ) := by
          simpa [mem_unitSphere_iff.mp hw.1] using EuclideanSpace.l1Norm_le_sqrt_card_mul_norm w
        exact (sq_le_sq' (by linarith [EuclideanSpace.l1Norm_nonneg w, hsqn_pos]) h1).trans_eq
          (Real.sq_sqrt hn_pos.le)
      nlinarith
    · rw [ite_eq_right hsmul]
      by_cases hle : y ⟨k + 1, Nat.lt_succ_self _⟩ ≤
          alphaUnder ρ y / (ρ * EuclideanSpace.l1Norm y)
      · rw [ite_eq_left hle]
        let y' := prefixVec (k + 1) y; have hy' := prefixVec_mem_monotoneCone (Nat.le_succ _) hy
        have htop' : 2 - ρ * y' 0 ^ 2 < 0 := by
          have h0 : y' 0 = y 0 := prefixVec_apply_lt y (Nat.zero_lt_succ _); rwa [h0]
        obtain ⟨hw'_mem, hw'_min⟩ := algProxH2WPrefix_isMinOn hρ hy' htop'
        let w := padZeroVec (k + 2) (algProxH2WPrefix ρ (k + 1) y')
        have hw_mem := (padZeroVec_mem_unitSpherePlus (Nat.le_succ _) _).mpr hw'_mem
        refine ⟨hw_mem, fun v hv ↦ ?_⟩
        obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
          exists_isMinOn_wrdG (isProperLsc_hpEReal 2 (k + 2)).2.2 ρ y
        have hwStar_last := wStar_last_eq_zero_of_le hρ hy hsmul hwStar_mem hwStar_min hle
        change wStar ⟨k + 1, Nat.lt_succ_self _⟩ = 0 at hwStar_last
        have hwStar_eq : wStar = padZeroVec (k + 2) (prefixVec (k + 1) wStar) :=
          (padZeroVec_prefixVec_eq_self (Nat.le_succ _) fun i hi ↦ by
            have hi' : i = ⟨k + 1, Nat.lt_succ_self _⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) hi)
            rw [hi', hwStar_last]).symm
        have hwStar'_mem := (padZeroVec_mem_unitSpherePlus (Nat.le_succ _) _).mp
          (hwStar_eq ▸ hwStar_mem)
        change wrdG (hpEReal 2) ρ y w ≤ wrdG (hpEReal 2) ρ y v
        calc wrdG (hpEReal 2) ρ y w = wrdG (hpEReal 2) ρ y' (algProxH2WPrefix ρ (k + 1) y') :=
                wrdG_h2_padZeroVec (Nat.le_succ _) ρ y hw'_mem
          _ ≤ wrdG (hpEReal 2) ρ y' (prefixVec (k + 1) wStar) := hw'_min hwStar'_mem
          _ = wrdG (hpEReal 2) ρ y wStar := by
              rw [← wrdG_h2_padZeroVec (Nat.le_succ _) ρ y hwStar'_mem, ← hwStar_eq]
          _ ≤ wrdG (hpEReal 2) ρ y v := hwStar_min hv
      · rw [ite_eq_right hle]
        obtain ⟨hw_mem, _, _, hmin_all⟩ :=
          isUniqueMinOn_wrdG_h2_of_wUnder_last_pos hρ hy hsmul (not_le.mp hle)
        exact ⟨hw_mem, fun v hv ↦ (hmin_all v hv).1⟩

/-- Correctness of Algorithm 1: `algProxH2 ρ x ∈ proxOp (hpEReal 2) (1 / ρ) x`. -/
theorem algProxH2_mem_proxOp {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) :
    algProxH2 ρ x ∈ proxOp (hpEReal 2) (1 / ρ) x := by
  dsimp only [algProxH2]; set p := (exists_signedPerm_mem_monotoneCone x).choose
  have hp : signedPermAct p x ∈ monotoneCone n :=
    (exists_signedPerm_mem_monotoneCone x).choose_spec; let y := signedPermAct p x
  by_cases hmu : mu2 ρ y = 0
  · rw [ite_eq_left hmu]; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [show x = 0 by ext i; exact Fin.elim0 i, proxOp_h2_zero hρ]; exact Set.mem_singleton 0
    · have : NeZero n := ⟨hn_pos.ne'⟩
      exact (proxOp_signedPermInvariant (isSignedPermInvariant_hpEReal 2 n) p
        (one_div_pos.mpr hρ)).mpr (by simpa using (isMinOn_wrdG_h2_of_mu2_eq_zero hρ hp hmu).2.2)
  · rw [ite_eq_right hmu]; have hmu_ge : 1 ≤ mu2 ρ y := Nat.pos_of_ne_zero hmu
    have hk_le := mu2_le_card ρ y; have hn_pos := Nat.zero_lt_one.trans_le (hmu_ge.trans hk_le)
    have : NeZero n := ⟨hn_pos.ne'⟩; have : NeZero (mu2 ρ (signedPermAct p x)) := ⟨hmu⟩
    have hy0_neg : 2 - ρ * y 0 ^ 2 < 0 := by
      have h0 := (lt_mu2_iff hρ hp (0 : Fin n)).mp (lt_of_lt_of_le Nat.zero_lt_one hmu_ge)
      rw [mul_assoc, ← sq] at h0; exact h0
    have htop : 2 - ρ * (prefixVec (mu2 ρ y) y) 0 ^ 2 < 0 := by
      have hpx0 : (prefixVec (mu2 ρ y) y) (0 : Fin (mu2 ρ y)) = y (0 : Fin n) :=
        prefixVec_apply_lt y hn_pos
      rw [hpx0]; exact hy0_neg
    obtain ⟨hw_prefix_mem, hw_prefix_min⟩ :=
      algProxH2WPrefix_isMinOn hρ (prefixVec_mem_monotoneCone hk_le hp) htop
    obtain ⟨hw_mem, hw_min⟩ :=
      isMinOn_wrdG_h2_padZeroVec_of_mu2 hρ hp hmu_ge hw_prefix_mem hw_prefix_min
    have he₀_mem : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ unitSpherePlus n :=
      single_zero_mem_unitSpherePlus
    have hG_e₀ : wrdG (hpEReal 2) ρ y (EuclideanSpace.single 0 1) < 0 := by
      rw [wrdG_h2_eq_sphereQuadObj he₀_mem, sphereQuadObj_A2_single_zero]
      change (((1 / 2 : ℝ) * (2 - ρ * y 0 ^ 2) : ℝ) : EReal) < ((0 : ℝ) : EReal)
      rw [EReal.coe_lt_coe_iff]; linarith
    have hF_lt := (wrdG_h2_dStep_lt_iff hp.1 hw_mem).mpr ((hw_min he₀_mem).trans_lt hG_e₀)
    have hy_mem := (wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 2 n)
      (isSignedPermInvariant_hpEReal 2 n) (isProperLsc_hpEReal 2 n) hρ hp hw_mem hw_min).2.2 hF_lt
    exact (proxOp_signedPermInvariant (isSignedPermInvariant_hpEReal 2 n) p
      (one_div_pos.mpr hρ)).mpr (by simpa using hy_mem)

end ExamplesSparsityAndAlgorithm
end Papers.arxiv_2404_00713
