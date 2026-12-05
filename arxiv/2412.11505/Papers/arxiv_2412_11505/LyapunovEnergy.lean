module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11505.Algorithm
public import Papers.arxiv_2412_11505.Preliminaries

/-!
# Lyapunov Energy Functions and Quasi-Fejér Difference Estimate

Formalization of the Lyapunov energy sequences $(\mathcal{E}_{\lambda,s,k})$ and
$(\mathcal{G}_{\lambda,s,k})$, the energy-estimate coefficients $(\omega_0, \dots, \omega_7)$ and
$\mu_k$, the truncation form $R_k$, the exact energy difference identity (Lemma 2.4), and the
quasi-Fejér upper difference bound (Lemma 2.5(i)) for the Fast Reflected Forward–Backward algorithm.

## Main declarations

- `Papers.arxiv_2412_11505.omega₀`, `omega₀_def`, `omega₁`, `omega₁_def`, `omega₂`, `omega₂_def`,
  `omega₃`, `omega₃_def`, `omega₄`, `omega₄_def`, `omega₅`, `omega₅_def`, `omega₆`, `omega₆_def`,
  `omega₇`, `omega₇_def`, `fastRFB_mu`, `fastRFB_mu_def`, `fastRFB_mu_eq`: energy-estimate
  coefficients and sign lemmas.
- `Papers.arxiv_2412_11505.fastRFB_u`, `fastRFB_u_def`, `fastRFB_E`, `fastRFB_E_def`,
  `fastRFB_G`, `fastRFB_G_def`, `fastRFB_R`, `fastRFB_R_def`: discrete Lyapunov functional,
  perturbed energy sequence, and truncation quadratic form.
- `Papers.arxiv_2412_11505.fastRFB_E_sub_eq`: exact identity for
  $\mathcal{E}_{\lambda,s,k+1} - \mathcal{E}_{\lambda,s,k}$ (Lemma 2.4).
- `Papers.arxiv_2412_11505.fastRFB_G_sub_le`: quasi-Fejér energy dissipation estimate for
  $\mathcal{G}_{\lambda,s,k+1} - \mathcal{G}_{\lambda,s,k}$ (Lemma 2.5(i)).

## Source correspondence

Anchored to `fastreflectedfb20251016.tex` (`arXiv:2412.11505`):
- `\label{split:defi:u-k-1-lambda}`, `\label{split:defi:F}`:
  `fastRFB_u`, `fastRFB_E`, `fastRFB_G`.
- `\label{ene:const}`, `\label{Rk}`: `omega₀`, `omega₁`, `omega₂`, `omega₃`, `omega₄`, `omega₅`,
  `omega₆`, `omega₇`, `fastRFB_mu`, `fastRFB_R`.
- `\label{lem:dE}` (Lemma 2.4): `fastRFB_E_sub_eq`.
- `\label{lem:reg}` (Lemma 2.5(i)): `fastRFB_G_sub_le`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2412_11505

/-! ### Energy Constants and Parameter Signs -/

section Constants

/-- Coefficient $\omega_0 = 2 - s$. -/
def omega₀ (s : ℝ) : ℝ := 2 - s

/-- Definitional unfolding of `omega₀`. -/
theorem omega₀_def (s : ℝ) : omega₀ s = 2 - s := rfl

/-- Coefficient $\omega_1 = \omega_0 \lambda + s (\lambda + 1 - \alpha) + s - 2 c$. -/
def omega₁ (p : FastRFBParams) (lam s : ℝ) : ℝ :=
  omega₀ s * lam + s * (lam + 1 - p.alpha) + s - 2 * p.c

/-- Definitional unfolding of `omega₁`. -/
theorem omega₁_def (p : FastRFBParams) (lam s : ℝ) :
    omega₁ p lam s = omega₀ s * lam + s * (lam + 1 - p.alpha) + s - 2 * p.c := rfl

/-- Coefficient $\omega_2 = 2 \lambda \alpha + s - 2 \alpha c$. -/
def omega₂ (p : FastRFBParams) (lam s : ℝ) : ℝ :=
  2 * lam * p.alpha + s - 2 * p.alpha * p.c

/-- Definitional unfolding of `omega₂`. -/
theorem omega₂_def (p : FastRFBParams) (lam s : ℝ) :
    omega₂ p lam s = 2 * lam * p.alpha + s - 2 * p.alpha * p.c := rfl

/-- Coefficient $\omega_3 = 2 (\lambda + 1 - \alpha)$. -/
def omega₃ (p : FastRFBParams) (lam : ℝ) : ℝ :=
  2 * (lam + 1 - p.alpha)

/-- Definitional unfolding of `omega₃`. -/
theorem omega₃_def (p : FastRFBParams) (lam : ℝ) :
    omega₃ p lam = 2 * (lam + 1 - p.alpha) := rfl

/-- Coefficient $\omega_4 = 2 s (1 - c)$. -/
def omega₄ (p : FastRFBParams) (s : ℝ) : ℝ :=
  2 * s * (1 - p.c)

/-- Definitional unfolding of `omega₄`. -/
theorem omega₄_def (p : FastRFBParams) (s : ℝ) :
    omega₄ p s = 2 * s * (1 - p.c) := rfl

/-- Coefficient $\omega_5 = (\alpha - 2) \omega_0$. -/
def omega₅ (p : FastRFBParams) (s : ℝ) : ℝ :=
  (p.alpha - 2) * omega₀ s

/-- Definitional unfolding of `omega₅`. -/
theorem omega₅_def (p : FastRFBParams) (s : ℝ) :
    omega₅ p s = (p.alpha - 2) * omega₀ s := rfl

/-- Coefficient $\omega_6 = \alpha - c$. -/
def omega₆ (p : FastRFBParams) : ℝ :=
  p.alpha - p.c

/-- Definitional unfolding of `omega₆`. -/
theorem omega₆_def (p : FastRFBParams) : omega₆ p = p.alpha - p.c := rfl

/-- Coefficient $\omega_7 = (\alpha - 1)(2 \omega_6 - \omega_0)$. -/
def omega₇ (p : FastRFBParams) (s : ℝ) : ℝ :=
  (p.alpha - 1) * (2 * omega₆ p - omega₀ s)

/-- Definitional unfolding of `omega₇`. -/
theorem omega₇_def (p : FastRFBParams) (s : ℝ) :
    omega₇ p s = (p.alpha - 1) * (2 * omega₆ p - omega₀ s) := rfl

/-- Positivity $\omega_0 > 0$ when $s < 2$. -/
theorem omega₀_pos {s : ℝ} (hs : s < 2) : 0 < omega₀ s := by
  unfold omega₀; linarith

/-- Upper bound $\omega_0 < 1$ when $1 < s$. -/
theorem omega₀_lt_one {s : ℝ} (hs : 1 < s) : omega₀ s < 1 := by
  unfold omega₀; linarith

/-- Nonpositivity $\omega_3 \le 0$ when $\lambda \le \alpha - 1$. -/
theorem omega₃_nonpos (p : FastRFBParams) {lam : ℝ} (hlam : lam ≤ p.alpha - 1) :
    omega₃ p lam ≤ 0 := by
  unfold omega₃; linarith

/-- Negativity $\omega_3 < 0$ when $\lambda < \alpha - 1$. -/
theorem omega₃_neg (p : FastRFBParams) {lam : ℝ} (hlam : lam < p.alpha - 1) :
    omega₃ p lam < 0 := by
  unfold omega₃; linarith

/-- Negativity $\omega_4 < 0$ when $0 < s$. -/
theorem omega₄_neg (p : FastRFBParams) {s : ℝ} (hs : 0 < s) :
    omega₄ p s < 0 := by
  unfold omega₄
  exact mul_neg_of_pos_of_neg (mul_pos two_pos hs) (by linarith [p.one_lt_c])

/-- Positivity $\omega_5 > 0$ when $s < 2$. -/
theorem omega₅_pos (p : FastRFBParams) {s : ℝ} (hs : s < 2) :
    0 < omega₅ p s := by
  unfold omega₅
  exact mul_pos p.alpha_sub_two_pos (omega₀_pos hs)

/-- Positivity $\omega_6 > 0$. -/
theorem omega₆_pos (p : FastRFBParams) : 0 < omega₆ p := by
  unfold omega₆; exact p.alpha_sub_c_pos

/-- Lower bound $\omega_6 > 1$. -/
theorem one_lt_omega₆ (p : FastRFBParams) : 1 < omega₆ p := by
  unfold omega₆; exact p.one_lt_alpha_sub_c

/-- Positivity $\omega_7 > 0$ when $1 < s$. -/
theorem omega₇_pos (p : FastRFBParams) {s : ℝ} (hs : 1 < s) :
    0 < omega₇ p s := by
  unfold omega₇ omega₆ omega₀
  have h1 : 0 < p.alpha - 1 := p.alpha_sub_one_pos
  have h2 : 0 < 2 * (p.alpha - p.c) - (2 - s) := by linarith [p.one_lt_alpha_sub_c]
  exact mul_pos h1 h2

/-- Positivity $\omega_0 k + 2 \omega_6 > 0$ for all $k : \mathbb{N}$ when $s < 2$. -/
theorem omega₀_mul_add_two_omega₆_pos (p : FastRFBParams) {s : ℝ} (hs : s < 2) (k : ℕ) :
    0 < omega₀ s * (k : ℝ) + 2 * omega₆ p := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : 0 < omega₀ s := omega₀_pos hs
  have h6 : 0 < omega₆ p := omega₆_pos p
  nlinarith

/-- Positivity $\omega_5 (k + 1) + \omega_7 > 0$ for all $k : \mathbb{N}$ when $1 < s < 2$. -/
theorem omega₅_mul_succ_add_omega₇_pos (p : FastRFBParams) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    (k : ℕ) : 0 < omega₅ p s * ((k : ℝ) + 1) + omega₇ p s := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have h5 : 0 < omega₅ p s := omega₅_pos p hs2
  have h7 : 0 < omega₇ p s := omega₇_pos p hs1
  nlinarith

/-- Positivity $\omega_0 c + s \omega_6 > 0$ when $s < 2$. -/
theorem omega₀_mul_c_add_s_mul_omega₆_pos (p : FastRFBParams) {s : ℝ} (hs2 : s < 2) :
    0 < omega₀ s * p.c + s * omega₆ p := by
  unfold omega₀ omega₆
  have h1 : (2 - s) * p.c + s * (p.alpha - p.c) = 2 * p.c + s * (p.alpha - 2 * p.c) := by ring
  rw [h1]
  have hlt : p.alpha - 2 * p.c < 0 := by linarith [p.c_gt]
  have hbound : 2 * (p.alpha - 2 * p.c) < s * (p.alpha - 2 * p.c) :=
    mul_lt_mul_of_neg_right hs2 hlt
  linarith [p.alpha_sub_c_pos, p.c_pos]

/-- Damping coefficient $\mu_k$ entering the energy dissipation bound. -/
noncomputable def fastRFB_mu (p : FastRFBParams) (s : ℝ) (k : ℕ) : ℝ :=
  omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 +
    (2 * omega₆ p + omega₀ s * p.alpha) * (k : ℝ) + 2 * omega₆ p * p.alpha -
    2 * p.gamma * p.L *
      ((2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
        (omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) -
    ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) -
    (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
      Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) -
    p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
      Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p)

/-- Definitional unfolding of `fastRFB_mu`. -/
theorem fastRFB_mu_def (p : FastRFBParams) (s : ℝ) (k : ℕ) :
    fastRFB_mu p s k =
      omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 +
        (2 * omega₆ p + omega₀ s * p.alpha) * (k : ℝ) + 2 * omega₆ p * p.alpha -
        2 * p.gamma * p.L *
          ((2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
            (omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) -
        ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) -
        (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) -
        p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
          Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) := rfl

/-- Alternative factored expression for the damping coefficient $\mu_k$. -/
theorem fastRFB_mu_eq (p : FastRFBParams) (s : ℝ) (k : ℕ) :
    fastRFB_mu p s k =
      ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) -
        2 * p.gamma * p.L * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
          ((k : ℝ) + 1 + p.alpha - p.c) -
        ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) -
        (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) -
        p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
          Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) := by
  unfold fastRFB_mu omega₀ omega₆
  ring

end Constants

/-! ### Lyapunov Sequences -/

section LyapunovDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Auxiliary vector $u_{\lambda,s,k} = 2\lambda(z_k - z_*) + 2k(z_k - z_{k-1}) + s\gamma k v_k$. -/
noncomputable def fastRFB_u (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) (k : ℕ) : H :=
  (2 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
    (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
    (s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k

/-- Definitional unfolding of `fastRFB_u`. -/
theorem fastRFB_u_def (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) (k : ℕ) :
    fastRFB_u M F p z₀ y₀ w₀ zStar lam s k =
      (2 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
        (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k := rfl

/-- Discrete Lyapunov energy $\mathcal{E}_{\lambda,s,k}$. -/
noncomputable def fastRFB_E (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 +
    2 * lam * (p.alpha - 1 - lam) * ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 +
    2 * lam * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
      ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ +
    (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
      (s * (k : ℝ) + 2 * p.c) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2

/-- Definitional unfolding of `fastRFB_E`. -/
theorem fastRFB_E_def (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) (k : ℕ) :
    fastRFB_E M F p z₀ y₀ w₀ zStar lam s k =
      (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 +
        2 * lam * (p.alpha - 1 - lam) * ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 +
        2 * lam * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ +
        (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          (s * (k : ℝ) + 2 * p.c) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := rfl

/-- Perturbed Lyapunov energy $\mathcal{G}_{\lambda,s,k}$. -/
noncomputable def fastRFB_G (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) (k : ℕ) : ℝ :=
  fastRFB_E M F p z₀ y₀ w₀ zStar lam s k -
    2 * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * (k : ℝ) *
      ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
        F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ +
    p.gamma ^ 3 * p.L * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
      ((k : ℝ) + p.alpha - p.c +
        p.c * p.gamma * p.L * Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c))) *
      ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2

/-- Definitional unfolding of `fastRFB_G`. -/
theorem fastRFB_G_def (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) (k : ℕ) :
    fastRFB_G M F p z₀ y₀ w₀ zStar lam s k =
      fastRFB_E M F p z₀ y₀ w₀ zStar lam s k -
        2 * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * (k : ℝ) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ +
        p.gamma ^ 3 * p.L * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          ((k : ℝ) + p.alpha - p.c +
            p.c * p.gamma * p.L * Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c))) *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 := rfl

/-- Truncation quadratic form $R_k$ coupling $z_{k+1} - z_k$ and $v_{k+1}$. -/
noncomputable def fastRFB_R (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (lam s delta : ℝ) (k : ℕ) : ℝ :=
  2 * p.gamma * (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) *
      ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ +
    delta * p.gamma ^ 2 *
      (omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
        s * omega₆ p) *
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 +
    2 * delta * (omega₃ p lam * (k : ℝ) +
        Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) *
      ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2

/-- Definitional unfolding of `fastRFB_R`. -/
theorem fastRFB_R_def (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (lam s delta : ℝ) (k : ℕ) :
    fastRFB_R M F p z₀ y₀ w₀ lam s delta k =
      2 * p.gamma * (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ +
        delta * p.gamma ^ 2 *
          (omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
            s * omega₆ p) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 +
        2 * delta * (omega₃ p lam * (k : ℝ) +
            Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 := rfl

end LyapunovDefs

/-! ### Lemma 2.4: Energy Difference Identity -/

section Lemma24

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fastRFB_u_sub_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1) -
        fastRFB_u M F p z₀ y₀ w₀ zStar lam s k =
      (2 * (lam + 1 - p.alpha)) •
          (fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k) -
        ((2 * p.c - s) * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ (k + 1) -
        (p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c))) •
          (fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k) := by
  let z := fastRFB_z M F p z₀ y₀ w₀
  let v := fastRFB_v M F p z₀ y₀ w₀
  have hdiff := fastRFB_diff_z_eq M F p z₀ y₀ w₀ hk
  have hdiff2 :
      (2 * ((k : ℝ) + p.alpha)) • (z (k + 1) - z k) - (2 * (k : ℝ)) • (z k - z (k - 1)) =
        -(2 * p.c * p.gamma) • v (k + 1) -
          (2 * p.gamma * ((k : ℝ) + p.alpha - p.c)) • (v (k + 1) - v k) := by
    calc (2 * ((k : ℝ) + p.alpha)) • (z (k + 1) - z k) - (2 * (k : ℝ)) • (z k - z (k - 1))
        = (2 : ℝ) • (((k : ℝ) + p.alpha) • (z (k + 1) - z k) -
            (k : ℝ) • (z k - z (k - 1))) := by
          simp only [smul_sub, smul_smul]
      _ = (2 : ℝ) • (-(p.c * p.gamma) • v (k + 1) -
            (p.gamma * ((k : ℝ) + p.alpha - p.c)) • (v (k + 1) - v k)) := by rw [hdiff]
      _ = -(2 * p.c * p.gamma) • v (k + 1) -
            (2 * p.gamma * ((k : ℝ) + p.alpha - p.c)) • (v (k + 1) - v k) := by
          simp only [smul_sub, neg_smul, smul_neg, smul_smul]
          ring_nf
  have h_u_raw :
      fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1) -
          fastRFB_u M F p z₀ y₀ w₀ zStar lam s k =
        (2 * (lam + 1 - p.alpha)) • (z (k + 1) - z k) +
          ((2 * ((k : ℝ) + p.alpha)) • (z (k + 1) - z k) -
            (2 * (k : ℝ)) • (z k - z (k - 1))) +
          (s * p.gamma) • v (k + 1) +
          (s * p.gamma * (k : ℝ)) • (v (k + 1) - v k) := by
    dsimp only [fastRFB_u]
    change (2 * lam) • (z (k + 1) - zStar) + (2 * ((k + 1 : ℕ) : ℝ)) • (z (k + 1) - z k) +
        (s * p.gamma * ((k + 1 : ℕ) : ℝ)) • v (k + 1) -
        ((2 * lam) • (z k - zStar) + (2 * (k : ℝ)) • (z k - z (k - 1)) +
          (s * p.gamma * (k : ℝ)) • v k) = _
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hdz : z (k + 1) - zStar - (z k - zStar) = z (k + 1) - z k := by abel
    have hz_term : (2 * lam) • (z (k + 1) - zStar) - (2 * lam) • (z k - zStar) =
        (2 * lam) • (z (k + 1) - z k) := by
      rw [← smul_sub, hdz]
    have hc1 : 2 * (lam + 1 - p.alpha) + 2 * ((k : ℝ) + p.alpha) =
        2 * lam + 2 * ((k : ℝ) + 1) := by ring
    have hc2 : s * p.gamma * ((k : ℝ) + 1) = s * p.gamma + s * p.gamma * (k : ℝ) := by ring
    rw [hc2, add_smul]
    calc (2 * lam) • (z (k + 1) - zStar) + (2 * ((k : ℝ) + 1)) • (z (k + 1) - z k) +
          ((s * p.gamma) • v (k + 1) + (s * p.gamma * (k : ℝ)) • v (k + 1)) -
          ((2 * lam) • (z k - zStar) + (2 * (k : ℝ)) • (z k - z (k - 1)) +
            (s * p.gamma * (k : ℝ)) • v k)
        = (2 * lam) • (z (k + 1) - z k) + (2 * ((k : ℝ) + 1)) • (z (k + 1) - z k) -
            (2 * (k : ℝ)) • (z k - z (k - 1)) +
            (s * p.gamma) • v (k + 1) +
            ((s * p.gamma * (k : ℝ)) • v (k + 1) - (s * p.gamma * (k : ℝ)) • v k) := by
          rw [← hz_term]; abel
      _ = (2 * (lam + 1 - p.alpha) + 2 * ((k : ℝ) + p.alpha)) • (z (k + 1) - z k) -
            (2 * (k : ℝ)) • (z k - z (k - 1)) +
            (s * p.gamma) • v (k + 1) +
            (s * p.gamma * (k : ℝ)) • (v (k + 1) - v k) := by
          rw [← add_smul, hc1, ← smul_sub]
      _ = _ := by rw [add_smul]; abel
  rw [h_u_raw, hdiff2]
  module

private lemma half_norm_sq_sub_eq {x y : H} :
    (1 / 2 : ℝ) * (‖x‖ ^ 2 - ‖y‖ ^ 2) = ⟪x, x - y⟫_ℝ - (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

private lemma fastRFB_u_half_norm_sq_sub (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 =
      4 * lam * (lam + 1 - p.alpha) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar,
            fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k⟫_ℝ -
        2 * (2 * p.c - s) * lam * p.gamma *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ -
        2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * lam * p.gamma *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ +
        2 * (lam + 1 - p.alpha) * (2 * (k : ℝ) + p.alpha + 1 - lam) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 -
        (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
        2 * p.gamma *
          ((s * (lam + 1 - p.alpha) + s - 2 * p.c) * ((k : ℝ) + 1) +
            (lam + 1 - p.alpha) * (2 * p.c - s)) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ -
        2 * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          ((k : ℝ) + p.alpha - lam) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ -
        (1 / 2 : ℝ) * p.gamma ^ 2 * (2 * p.c - s) * (2 * s * (k : ℝ) + s + 2 * p.c) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 -
        p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * (s * (k : ℝ) + 2 * p.c) *
          ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1),
            fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ := by
  let x := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar
  let dz := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k
  let v1 := fastRFB_v M F p z₀ y₀ w₀ (k + 1)
  let dv := fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k
  let A : ℝ := 2 * (lam + 1 - p.alpha)
  let B : ℝ := (2 * p.c - s) * p.gamma
  let C : ℝ := p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c))
  let R : ℝ := 2 * ((k : ℝ) + 1)
  let S : ℝ := s * p.gamma * ((k : ℝ) + 1)
  have hu1 : fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1) =
      (2 * lam) • x + R • dz + S • v1 := by
    dsimp only [fastRFB_u, x, dz, v1, R, S]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, Nat.add_sub_cancel]
  have hdu : fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1) -
      fastRFB_u M F p z₀ y₀ w₀ zStar lam s k = A • dz - B • v1 - C • dv :=
    fastRFB_u_sub_eq M F p z₀ y₀ w₀ zStar lam s hk
  have hid : (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 =
      ⟪(2 * lam) • x + R • dz + S • v1, A • dz - B • v1 - C • dv⟫_ℝ -
        (1 / 2 : ℝ) * ‖A • dz - B • v1 - C • dv‖ ^ 2 := by
    rw [← mul_sub, half_norm_sq_sub_eq, hdu, hu1]
  rw [hid]
  have hinner_exp :
      ⟪(2 * lam) • x + R • dz + S • v1, A • dz - B • v1 - C • dv⟫_ℝ =
        (2 * lam * A) * ⟪x, dz⟫_ℝ - (2 * lam * B) * ⟪x, v1⟫_ℝ - (2 * lam * C) * ⟪x, dv⟫_ℝ +
          (R * A) * ‖dz‖ ^ 2 - (R * B) * ⟪dz, v1⟫_ℝ - (R * C) * ⟪dz, dv⟫_ℝ +
          (S * A) * ⟪v1, dz⟫_ℝ - (S * B) * ‖v1‖ ^ 2 - (S * C) * ⟪v1, dv⟫_ℝ := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hnorm_exp :
      ‖A • dz - B • v1 - C • dv‖ ^ 2 =
        A ^ 2 * ‖dz‖ ^ 2 + B ^ 2 * ‖v1‖ ^ 2 + C ^ 2 * ‖dv‖ ^ 2 -
          2 * A * B * ⟪dz, v1⟫_ℝ - 2 * A * C * ⟪dz, dv⟫_ℝ + 2 * B * C * ⟪v1, dv⟫_ℝ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, norm_add_sq_real, norm_add_sq_real]
    simp only [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hinner_exp, hnorm_exp, real_inner_comm v1 dz]
  dsimp only [A, B, C, R, S]
  ring

/-- Exact Lyapunov energy difference identity
$\mathcal{E}_{\lambda,s,k+1} - \mathcal{E}_{\lambda,s,k}$ for all $k \ge 1$. -/
theorem fastRFB_E_sub_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_E M F p z₀ y₀ w₀ zStar lam s (k + 1) -
        fastRFB_E M F p z₀ y₀ w₀ zStar lam s k =
      -(4 * (p.c - 1) * lam * p.gamma) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ +
        2 * (lam + 1 - p.alpha) * (2 * (k : ℝ) + p.alpha + 1) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 +
        2 * p.gamma *
          (((2 - s) * lam + s * (lam + 1 - p.alpha) + s - 2 * p.c) * (k : ℝ) +
            2 * lam * p.alpha + s - 2 * p.alpha * p.c) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ -
        2 * p.gamma * ((k : ℝ) + p.alpha) * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ -
        p.gamma ^ 2 * ((k : ℝ) + p.alpha) * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
        p.gamma ^ 2 * ((1 - p.c) * (2 * s * (k : ℝ) + 2 * p.c + s) + s * (p.alpha - p.c)) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 := by
  let x1 := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar
  let x0 := fastRFB_z M F p z₀ y₀ w₀ k - zStar
  let dz := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k
  let v1 := fastRFB_v M F p z₀ y₀ w₀ (k + 1)
  let v0 := fastRFB_v M F p z₀ y₀ w₀ k
  let dv := v1 - v0
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hx_sub : x0 = x1 - dz := by dsimp only [x0, x1, dz]; abel
  have hv_sub : v0 = v1 - dv := by dsimp only [v0, v1, dv]; abel
  have hnorm_x : ‖x1‖ ^ 2 - ‖x0‖ ^ 2 = 2 * ⟪x1, dz⟫_ℝ - ‖dz‖ ^ 2 := by
    have h := norm_sub_sq_real x1 dz
    rw [← hx_sub] at h
    linarith
  have hnorm_v : ‖v1‖ ^ 2 - ‖v0‖ ^ 2 = 2 * ⟪v1, dv⟫_ℝ - ‖dv‖ ^ 2 := by
    have h := norm_sub_sq_real v1 dv
    rw [← hv_sub] at h
    linarith
  have hxv_sub : ⟪x1, v1⟫_ℝ - ⟪x0, v0⟫_ℝ = ⟪x1, dv⟫_ℝ - ⟪dz, dv⟫_ℝ + ⟪dz, v1⟫_ℝ := by
    rw [hx_sub, hv_sub, inner_sub_left x1 dz (v1 - dv), inner_sub_right x1 v1 dv,
      inner_sub_right dz v1 dv]
    ring
  have hu := fastRFB_u_half_norm_sq_sub M F p z₀ y₀ w₀ zStar lam s hk
  dsimp only [fastRFB_E]
  change (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1)‖ ^ 2 +
      2 * lam * (p.alpha - 1 - lam) * ‖x1‖ ^ 2 +
      2 * lam * p.gamma * ((2 - s) * ((k + 1 : ℕ) : ℝ) + 2 * (p.alpha - p.c)) * ⟪x1, v1⟫_ℝ +
      (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * ((k + 1 : ℕ) : ℝ) + 2 * (p.alpha - p.c)) *
        (s * ((k + 1 : ℕ) : ℝ) + 2 * p.c) * ‖v1‖ ^ 2 -
      ((1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 +
        2 * lam * (p.alpha - 1 - lam) * ‖x0‖ ^ 2 +
        2 * lam * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * ⟪x0, v0⟫_ℝ +
        (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          (s * (k : ℝ) + 2 * p.c) * ‖v0‖ ^ 2) = _
  rw [hcast]
  have hE_split :
      (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1)‖ ^ 2 +
          2 * lam * (p.alpha - 1 - lam) * ‖x1‖ ^ 2 +
          2 * lam * p.gamma * ((2 - s) * ((k : ℝ) + 1) + 2 * (p.alpha - p.c)) * ⟪x1, v1⟫_ℝ +
          (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * ((k : ℝ) + 1) + 2 * (p.alpha - p.c)) *
            (s * ((k : ℝ) + 1) + 2 * p.c) * ‖v1‖ ^ 2 -
          ((1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 +
            2 * lam * (p.alpha - 1 - lam) * ‖x0‖ ^ 2 +
            2 * lam * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * ⟪x0, v0⟫_ℝ +
            (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
              (s * (k : ℝ) + 2 * p.c) * ‖v0‖ ^ 2) =
        ((1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s (k + 1)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2) +
          2 * lam * (p.alpha - 1 - lam) * (‖x1‖ ^ 2 - ‖x0‖ ^ 2) +
          (2 * lam * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
            (⟪x1, v1⟫_ℝ - ⟪x0, v0⟫_ℝ) +
            2 * lam * p.gamma * (2 - s) * ⟪x1, v1⟫_ℝ) +
          ((1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
              (s * (k : ℝ) + 2 * p.c) * (‖v1‖ ^ 2 - ‖v0‖ ^ 2) +
            (1 / 2 : ℝ) * p.gamma ^ 2 *
              ((2 - s) * (2 * (k : ℝ) * s + 2 * p.c + s) + 2 * (p.alpha - p.c) * s) *
              ‖v1‖ ^ 2) := by
    ring
  rw [hE_split, hu, hnorm_x, hxv_sub, hnorm_v]
  change _ = -(4 * (p.c - 1) * lam * p.gamma) * ⟪x1, v1⟫_ℝ +
      2 * (lam + 1 - p.alpha) * (2 * (k : ℝ) + p.alpha + 1) * ‖dz‖ ^ 2 +
      2 * p.gamma *
        (((2 - s) * lam + s * (lam + 1 - p.alpha) + s - 2 * p.c) * (k : ℝ) +
          2 * lam * p.alpha + s - 2 * p.alpha * p.c) * ⟪dz, v1⟫_ℝ -
      2 * p.gamma * ((k : ℝ) + p.alpha) * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
        ⟪dz, dv⟫_ℝ -
      p.gamma ^ 2 * ((k : ℝ) + p.alpha) * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
        ‖dv‖ ^ 2 +
      p.gamma ^ 2 * ((1 - p.c) * (2 * s * (k : ℝ) + 2 * p.c + s) + s * (p.alpha - p.c)) *
        ‖v1‖ ^ 2
  ring

end Lemma24

/-! ### Lemma 2.5(i): Quasi-Fejér Estimate for `G` -/

section Lemma25i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fastRFB_E_sub_le_of_bounds (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) {lam s : ℝ} (hlam1 : lam ≤ p.alpha - 1) (hs1 : 1 < s) (k : ℕ)
    (hk : 1 ≤ k) :
    fastRFB_E M F p z₀ y₀ w₀ zStar lam s (k + 1) -
        fastRFB_E M F p z₀ y₀ w₀ zStar lam s k ≤
      -(4 * (p.c - 1) * lam * p.gamma) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ +
        2 * omega₃ p lam * (k : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 +
        p.gamma ^ 2 * (omega₄ p s * (k : ℝ) + s * omega₆ p) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 +
        2 * p.gamma * (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ -
        p.gamma ^ 2 * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 -
        2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ := by
  rw [fastRFB_E_sub_eq M F p z₀ y₀ w₀ zStar lam s hk]
  have h1 : 2 * (lam + 1 - p.alpha) * (2 * (k : ℝ) + p.alpha + 1) *
      ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 ≤
      2 * omega₃ p lam * (k : ℝ) *
        ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 := by
    have hle : 2 * (lam + 1 - p.alpha) * (2 * (k : ℝ) + p.alpha + 1) ≤
        2 * omega₃ p lam * (k : ℝ) := by
      unfold omega₃
      have hlam_nonpos : lam + 1 - p.alpha ≤ 0 := by linarith
      have ha_pos : 0 ≤ p.alpha + 1 := by linarith [p.alpha_pos]
      nlinarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have h2 : p.gamma ^ 2 *
        ((1 - p.c) * (2 * s * (k : ℝ) + 2 * p.c + s) + s * (p.alpha - p.c)) *
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 ≤
      p.gamma ^ 2 * (omega₄ p s * (k : ℝ) + s * omega₆ p) *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 := by
    have hle : (1 - p.c) * (2 * s * (k : ℝ) + 2 * p.c + s) + s * (p.alpha - p.c) ≤
        omega₄ p s * (k : ℝ) + s * omega₆ p := by
      unfold omega₄ omega₆
      have hc : 1 - p.c < 0 := by linarith [p.one_lt_c]
      have hpos : 0 ≤ 2 * p.c + s := by linarith [p.c_pos]
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) (sq_nonneg _)
  have h3 : 2 * p.gamma *
        (((2 - s) * lam + s * (lam + 1 - p.alpha) + s - 2 * p.c) * (k : ℝ) +
          2 * lam * p.alpha + s - 2 * p.alpha * p.c) =
      2 * p.gamma * (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) := by
    unfold omega₁ omega₂ omega₀
    ring
  have h4 : (2 - s) * (k : ℝ) + 2 * (p.alpha - p.c) = omega₀ s * (k : ℝ) + 2 * omega₆ p := by
    unfold omega₀ omega₆
    ring
  rw [h3, h4]
  linarith

private lemma fastRFB_ene_inn_le (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ zStar : H) {lam : ℝ} (hlam0 : 0 ≤ lam) {k : ℕ} (hk : 1 ≤ k) :
    -(4 * (p.c - 1) * lam * p.gamma) *
        ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ ≤
      (4 * (p.c - 1) ^ 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) * lam ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2 -
        4 * (p.c - 1) * lam * p.gamma *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar,
            fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1))⟫_ℝ +
        p.gamma ^ 2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := by
  let x1 := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar
  let r1 := fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1))
  let dF1 := F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)
  let dv := fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k
  have hv_eq : fastRFB_v M F p z₀ y₀ w₀ (k + 1) = r1 - dF1 := by
    dsimp only [r1, dF1]
    rw [fastRFB_v_succ]
    abel
  have hrew : -(4 * (p.c - 1) * lam * p.gamma) * ⟪x1, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ =
      -(4 * (p.c - 1) * lam * p.gamma) * ⟪x1, r1⟫_ℝ +
        4 * (p.c - 1) * lam * p.gamma * ⟪x1, dF1⟫_ℝ := by
    rw [hv_eq, inner_sub_right]
    ring
  have hcoeff_nn : 0 ≤ 4 * (p.c - 1) * lam * p.gamma := by
    have hc : 0 ≤ p.c - 1 := p.c_sub_one_pos.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hc) hlam0) p.gamma_pos.le
  have hcs : ⟪x1, dF1⟫_ℝ ≤ ‖x1‖ * ‖dF1‖ := real_inner_le_norm x1 dF1
  have hlip : ‖dF1‖ ≤ ‖dv‖ := by
    simpa only [dF1, dv, fastRFB_xi_add_F_sub_v] using fastRFB_lip_bound M p hF_lip z₀ y₀ w₀ hk
  have hcross : 4 * (p.c - 1) * lam * p.gamma * ⟪x1, dF1⟫_ℝ ≤
      4 * (p.c - 1) * lam * p.gamma * ‖x1‖ * ‖dv‖ := by
    calc 4 * (p.c - 1) * lam * p.gamma * ⟪x1, dF1⟫_ℝ
        ≤ 4 * (p.c - 1) * lam * p.gamma * (‖x1‖ * ‖dF1‖) :=
          mul_le_mul_of_nonneg_left hcs hcoeff_nn
      _ ≤ 4 * (p.c - 1) * lam * p.gamma * (‖x1‖ * ‖dv‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip (norm_nonneg _)) hcoeff_nn
      _ = 4 * (p.c - 1) * lam * p.gamma * ‖x1‖ * ‖dv‖ := by ring
  let q : ℝ := Real.sqrt ((k : ℝ) + 1)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq3_pos : 0 < ((k : ℝ) + 1) * q := mul_pos (by positivity) hq_pos
  have hyoung : 4 * (p.c - 1) * lam * p.gamma * ‖x1‖ * ‖dv‖ ≤
      (4 * (p.c - 1) ^ 2 / (((k : ℝ) + 1) * q)) * lam ^ 2 * ‖x1‖ ^ 2 +
        p.gamma ^ 2 * ((k : ℝ) + 1) * q * ‖dv‖ ^ 2 := by
    have hsq : 0 ≤ (2 * (p.c - 1) * lam * ‖x1‖ / Real.sqrt (((k : ℝ) + 1) * q) -
        p.gamma * Real.sqrt (((k : ℝ) + 1) * q) * ‖dv‖) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt (((k : ℝ) + 1) * q) ^ 2 = ((k : ℝ) + 1) * q :=
      Real.sq_sqrt hq3_pos.le
    have hid : (2 * (p.c - 1) * lam * ‖x1‖ / Real.sqrt (((k : ℝ) + 1) * q) -
          p.gamma * Real.sqrt (((k : ℝ) + 1) * q) * ‖dv‖) ^ 2 =
        (4 * (p.c - 1) ^ 2 / (((k : ℝ) + 1) * q)) * lam ^ 2 * ‖x1‖ ^ 2 +
          p.gamma ^ 2 * ((k : ℝ) + 1) * q * ‖dv‖ ^ 2 -
          4 * (p.c - 1) * lam * p.gamma * ‖x1‖ * ‖dv‖ := by
      have hrt_ne : Real.sqrt (((k : ℝ) + 1) * q) ≠ 0 := (Real.sqrt_pos.mpr hq3_pos).ne'
      field_simp
      rw [hrt]
      ring
    linarith
  linarith

private lemma fastRFB_ene_mono_le [CompleteSpace H] (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (z₀ y₀ w₀ : H) (s : ℝ) {k : ℕ} (hk : 2 ≤ k) (hs2 : s < 2) :
    -(2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p)) *
        ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
          fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ ≤
      2 * p.gamma *
          ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1) *
              ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
                F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)⟫_ℝ -
            (omega₀ s * (k : ℝ) + 2 * omega₆ p) * (k : ℝ) *
              ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
                F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ) +
        2 * p.gamma * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)⟫_ℝ +
        2 * p.gamma ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ +
        2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k,
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ := by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  let dz := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k
  let dz_prev := fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)
  let dF1 := F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)
  let dF0 := F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))
  let r1 := fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1))
  let r0 := fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)
  let dv := fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k
  have hmono_M : 0 ≤ ⟪dz, fastRFB_xi M F p z₀ y₀ w₀ (k + 1) - fastRFB_xi M F p z₀ y₀ w₀ k⟫_ℝ :=
    hM.isSetMonotone (fastRFB_xi_mem hM F p z₀ y₀ w₀ (Nat.le_add_left 1 k))
      (fastRFB_xi_mem hM F p z₀ y₀ w₀ hk1)
  have hmono_F :
      0 ≤ ⟪dz, F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_z M F p z₀ y₀ w₀ k)⟫_ℝ :=
    hF_mono (Set.mem_singleton _) (Set.mem_singleton _)
  have hmono_MF : 0 ≤ ⟪dz, r1 - r0⟫_ℝ := by
    have heq : r1 - r0 = (fastRFB_xi M F p z₀ y₀ w₀ (k + 1) - fastRFB_xi M F p z₀ y₀ w₀ k) +
        (F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_z M F p z₀ y₀ w₀ k)) := by
      dsimp only [r1, r0]; abel
    rw [heq, inner_add_right]
    exact add_nonneg hmono_M hmono_F
  have hdv_id : (r1 - fastRFB_v M F p z₀ y₀ w₀ (k + 1)) - (r0 - fastRFB_v M F p z₀ y₀ w₀ k) =
      dF1 - dF0 := by
    have hr1 : r1 - fastRFB_v M F p z₀ y₀ w₀ (k + 1) = dF1 :=
      fastRFB_xi_add_F_sub_v M F p z₀ y₀ w₀ k
    have hr0 : r0 - fastRFB_v M F p z₀ y₀ w₀ k = dF0 := by
      rcases k with _ | m
      · exact absurd hk1 (by omega)
      · exact fastRFB_xi_add_F_sub_v M F p z₀ y₀ w₀ m
    rw [hr1, hr0]
  have hinner_dv : -⟪dz, dv⟫_ℝ ≤ ⟪dz, dF1 - dF0⟫_ℝ := by
    have hsub : dF1 - dF0 = (r1 - r0) - dv := by
      rw [← hdv_id]; dsimp only [dv]; abel
    rw [hsub, inner_sub_right dz (r1 - r0) dv]
    linarith
  have hcoeff_pos :
      0 ≤ 2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) p.gamma_pos.le) (p.k_add_alpha_pos k).le)
      (omega₀_mul_add_two_omega₆_pos p hs2 k).le
  have hstep1 : -(2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p)) *
      ⟪dz, dv⟫_ℝ ≤
      2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ⟪dz, dF1⟫_ℝ -
        2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ⟪dz, dF0⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hinner_dv hcoeff_pos
    rw [inner_sub_right dz dF1 dF0] at hmul
    linarith
  have hdiff_z := fastRFB_diff_z_eq M F p z₀ y₀ w₀ hk1
  have hdz_scaled : ((k : ℝ) + p.alpha) • dz =
      (k : ℝ) • dz_prev - (p.c * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ (k + 1) -
        (p.gamma * ((k : ℝ) + p.alpha - p.c)) • dv := by
    have h : ((k : ℝ) + p.alpha) • dz - (k : ℝ) • dz_prev =
        -(p.c * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ (k + 1) -
          (p.gamma * ((k : ℝ) + p.alpha - p.c)) • dv := hdiff_z
    calc ((k : ℝ) + p.alpha) • dz
        = (((k : ℝ) + p.alpha) • dz - (k : ℝ) • dz_prev) + (k : ℝ) • dz_prev := by abel
      _ = (-(p.c * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ (k + 1) -
            (p.gamma * ((k : ℝ) + p.alpha - p.c)) • dv) + (k : ℝ) • dz_prev := by rw [h]
      _ = (k : ℝ) • dz_prev - (p.c * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ (k + 1) -
            (p.gamma * ((k : ℝ) + p.alpha - p.c)) • dv := by module
  have hdz_dF0 : ((k : ℝ) + p.alpha) * ⟪dz, dF0⟫_ℝ =
      (k : ℝ) * ⟪dz_prev, dF0⟫_ℝ -
        (p.c * p.gamma) * ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1), dF0⟫_ℝ -
        (p.gamma * ((k : ℝ) + p.alpha - p.c)) * ⟪dv, dF0⟫_ℝ := by
    calc ((k : ℝ) + p.alpha) * ⟪dz, dF0⟫_ℝ
        = ⟪((k : ℝ) + p.alpha) • dz, dF0⟫_ℝ := (real_inner_smul_left _ _ _).symm
      _ = ⟪(k : ℝ) • dz_prev - (p.c * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ (k + 1) -
            (p.gamma * ((k : ℝ) + p.alpha - p.c)) • dv, dF0⟫_ℝ := by rw [hdz_scaled]
      _ = (k : ℝ) * ⟪dz_prev, dF0⟫_ℝ -
            (p.c * p.gamma) * ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1), dF0⟫_ℝ -
            (p.gamma * ((k : ℝ) + p.alpha - p.c)) * ⟪dv, dF0⟫_ℝ := by
          simp only [inner_sub_left, real_inner_smul_left]
  have hka : ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) =
      (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1) +
        (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) := by
    unfold omega₅ omega₇
    unfold omega₀ omega₆
    ring
  have hid_rhs :
      2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ⟪dz, dF1⟫_ℝ -
          2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ⟪dz, dF0⟫_ℝ =
        2 * p.gamma *
            ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1) * ⟪dz, dF1⟫_ℝ -
              (omega₀ s * (k : ℝ) + 2 * omega₆ p) * (k : ℝ) * ⟪dz_prev, dF0⟫_ℝ) +
          2 * p.gamma * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) * ⟪dz, dF1⟫_ℝ +
          2 * p.gamma ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
            ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1), dF0⟫_ℝ +
          2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
            ⟪dv, dF0⟫_ℝ := by
    calc 2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ⟪dz, dF1⟫_ℝ -
          2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ⟪dz, dF0⟫_ℝ
        = 2 * p.gamma * (((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p)) *
              ⟪dz, dF1⟫_ℝ -
            2 * p.gamma * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
              (((k : ℝ) + p.alpha) * ⟪dz, dF0⟫_ℝ) := by ring
      _ = 2 * p.gamma * ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1) +
              (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) * ⟪dz, dF1⟫_ℝ -
            2 * p.gamma * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
              ((k : ℝ) * ⟪dz_prev, dF0⟫_ℝ -
                (p.c * p.gamma) * ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1), dF0⟫_ℝ -
                (p.gamma * ((k : ℝ) + p.alpha - p.c)) * ⟪dv, dF0⟫_ℝ) := by
            rw [hka, hdz_dF0]
      _ = _ := by ring
  linarith

private lemma fastRFB_ene_young1_le (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) {k : ℕ} (hk : 1 ≤ k) :
    2 * p.gamma * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
        ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
          F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)⟫_ℝ ≤
      Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 +
        p.gamma ^ 2 * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := by
  let dz := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k
  let dF1 := F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)
  let dv := fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k
  let A : ℝ := omega₅ p s * ((k : ℝ) + 1) + omega₇ p s
  have hA_pos : 0 < A := omega₅_mul_succ_add_omega₇_pos p hs1 hs2 k
  have hq_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hcs : ⟪dz, dF1⟫_ℝ ≤ ‖dz‖ * ‖dF1‖ := real_inner_le_norm dz dF1
  have hlip : ‖dF1‖ ≤ ‖dv‖ := by
    simpa only [dF1, dv, fastRFB_xi_add_F_sub_v] using fastRFB_lip_bound M p hF_lip z₀ y₀ w₀ hk
  have hcoeff_nn : 0 ≤ 2 * p.gamma * A :=
    mul_nonneg (mul_nonneg two_pos.le p.gamma_pos.le) hA_pos.le
  have hbound : 2 * p.gamma * A * ⟪dz, dF1⟫_ℝ ≤ 2 * p.gamma * A * ‖dz‖ * ‖dv‖ := by
    calc 2 * p.gamma * A * ⟪dz, dF1⟫_ℝ
        ≤ 2 * p.gamma * A * (‖dz‖ * ‖dF1‖) := mul_le_mul_of_nonneg_left hcs hcoeff_nn
      _ ≤ 2 * p.gamma * A * (‖dz‖ * ‖dv‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip (norm_nonneg _)) hcoeff_nn
      _ = 2 * p.gamma * A * ‖dz‖ * ‖dv‖ := by ring
  have hsq : 0 ≤ (Real.sqrt (Real.sqrt A) * ‖dz‖ -
      p.gamma * (A / Real.sqrt (Real.sqrt A)) * ‖dv‖) ^ 2 := sq_nonneg _
  have hrt1 : Real.sqrt (Real.sqrt A) ^ 2 = Real.sqrt A := Real.sq_sqrt hq_pos.le
  have hrt2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
  have hrt_ne : Real.sqrt (Real.sqrt A) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hid : (Real.sqrt (Real.sqrt A) * ‖dz‖ -
        p.gamma * (A / Real.sqrt (Real.sqrt A)) * ‖dv‖) ^ 2 =
      Real.sqrt A * ‖dz‖ ^ 2 + p.gamma ^ 2 * A * Real.sqrt A * ‖dv‖ ^ 2 -
        2 * p.gamma * A * ‖dz‖ * ‖dv‖ := by
    have h1 : (Real.sqrt (Real.sqrt A) * ‖dz‖ -
          p.gamma * (A / Real.sqrt (Real.sqrt A)) * ‖dv‖) ^ 2 =
        Real.sqrt (Real.sqrt A) ^ 2 * ‖dz‖ ^ 2 +
          p.gamma ^ 2 * (A ^ 2 / Real.sqrt (Real.sqrt A) ^ 2) * ‖dv‖ ^ 2 -
          2 * p.gamma * A * ‖dz‖ * ‖dv‖ := by
      field_simp
      ring
    rw [h1, hrt1]
    have h2 : A ^ 2 / Real.sqrt A = A * Real.sqrt A := by
      have hq_ne : Real.sqrt A ≠ 0 := hq_pos.ne'
      field_simp
      exact hrt2.symm
    rw [h2]
    ring
  linarith

private lemma fastRFB_ene_young2_le (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {s : ℝ} (hs2 : s < 2) {k : ℕ} (hk : 2 ≤ k) :
    2 * p.gamma ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
        ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1),
          F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ ≤
      p.gamma ^ 4 * p.L ^ 2 * p.c *
          ((omega₀ s * (k : ℝ) + 2 * omega₆ p) *
            Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p)) *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
        p.gamma ^ 2 * p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 := by
  let v1 := fastRFB_v M F p z₀ y₀ w₀ (k + 1)
  let dF0 := F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))
  let dv0 := fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)
  let B : ℝ := omega₀ s * (k : ℝ) + 2 * omega₆ p
  have hB_pos : 0 < B := omega₀_mul_add_two_omega₆_pos p hs2 k
  have hq_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hlip0 : ‖dF0‖ ≤ p.gamma * p.L * ‖dv0‖ := by
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hm : 1 ≤ m := by omega
      simpa only [dF0, dv0, Nat.succ_sub_one, fastRFB_xi_add_F_sub_v] using
        fastRFB_lip_bound_mul_gamma_L M p hF_lip z₀ y₀ w₀ hm
  have hcs : ⟪v1, dF0⟫_ℝ ≤ ‖v1‖ * ‖dF0‖ := real_inner_le_norm v1 dF0
  have hcoeff_nn : 0 ≤ 2 * p.gamma ^ 2 * p.c * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) p.c_pos.le) hB_pos.le
  have hbound : 2 * p.gamma ^ 2 * p.c * B * ⟪v1, dF0⟫_ℝ ≤
      2 * p.gamma ^ 3 * p.L * p.c * B * ‖v1‖ * ‖dv0‖ := by
    calc 2 * p.gamma ^ 2 * p.c * B * ⟪v1, dF0⟫_ℝ
        ≤ 2 * p.gamma ^ 2 * p.c * B * (‖v1‖ * ‖dF0‖) :=
          mul_le_mul_of_nonneg_left hcs hcoeff_nn
      _ ≤ 2 * p.gamma ^ 2 * p.c * B * (‖v1‖ * (p.gamma * p.L * ‖dv0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip0 (norm_nonneg _)) hcoeff_nn
      _ = 2 * p.gamma ^ 3 * p.L * p.c * B * ‖v1‖ * ‖dv0‖ := by ring
  have hsq : 0 ≤ p.gamma ^ 2 * p.c *
      (Real.sqrt (Real.sqrt B) * ‖v1‖ -
        p.gamma * p.L * (B / Real.sqrt (Real.sqrt B)) * ‖dv0‖) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) p.c_pos.le) (sq_nonneg _)
  have hrt1 : Real.sqrt (Real.sqrt B) ^ 2 = Real.sqrt B := Real.sq_sqrt hq_pos.le
  have hrt2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
  have hrt_ne : Real.sqrt (Real.sqrt B) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hid : p.gamma ^ 2 * p.c *
        (Real.sqrt (Real.sqrt B) * ‖v1‖ -
          p.gamma * p.L * (B / Real.sqrt (Real.sqrt B)) * ‖dv0‖) ^ 2 =
      p.gamma ^ 4 * p.L ^ 2 * p.c * (B * Real.sqrt B) * ‖dv0‖ ^ 2 +
        p.gamma ^ 2 * p.c * Real.sqrt B * ‖v1‖ ^ 2 -
        2 * p.gamma ^ 3 * p.L * p.c * B * ‖v1‖ * ‖dv0‖ := by
    have h1 : p.gamma ^ 2 * p.c *
          (Real.sqrt (Real.sqrt B) * ‖v1‖ -
            p.gamma * p.L * (B / Real.sqrt (Real.sqrt B)) * ‖dv0‖) ^ 2 =
        p.gamma ^ 4 * p.L ^ 2 * p.c * (B ^ 2 / Real.sqrt (Real.sqrt B) ^ 2) * ‖dv0‖ ^ 2 +
          p.gamma ^ 2 * p.c * Real.sqrt (Real.sqrt B) ^ 2 * ‖v1‖ ^ 2 -
          2 * p.gamma ^ 3 * p.L * p.c * B * ‖v1‖ * ‖dv0‖ := by
      field_simp
      ring
    rw [h1, hrt1]
    have h2 : B ^ 2 / Real.sqrt B = B * Real.sqrt B := by
      have hq_ne : Real.sqrt B ≠ 0 := hq_pos.ne'
      field_simp
      exact hrt2.symm
    rw [h2]
  linarith

private lemma fastRFB_ene_cs_le (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {s : ℝ} (hs2 : s < 2) {k : ℕ} (hk : 2 ≤ k) :
    2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
        ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k,
          F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ ≤
      -(p.gamma ^ 3 * p.L *
          ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1 + p.alpha - p.c) *
              ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 -
            (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) *
              ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2)) +
        2 * p.gamma ^ 3 * p.L * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
          ((k : ℝ) + 1 + p.alpha - p.c) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := by
  let dv := fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k
  let dv0 := fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)
  let dF0 := F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))
  let B0 : ℝ := omega₀ s * (k : ℝ) + 2 * omega₆ p
  let B1 : ℝ := omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p
  have hB0_pos : 0 < B0 := omega₀_mul_add_two_omega₆_pos p hs2 k
  have hkac_pos : 0 < (k : ℝ) + p.alpha - p.c := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [p.alpha_sub_c_pos]
  have hlip0 : ‖dF0‖ ≤ p.gamma * p.L * ‖dv0‖ := by
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hm : 1 ≤ m := by omega
      simpa only [dF0, dv0, Nat.succ_sub_one, fastRFB_xi_add_F_sub_v] using
        fastRFB_lip_bound_mul_gamma_L M p hF_lip z₀ y₀ w₀ hm
  have hcs : ⟪dv, dF0⟫_ℝ ≤ ‖dv‖ * ‖dF0‖ := real_inner_le_norm dv dF0
  have hcoeff_nn : 0 ≤ 2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * B0 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hkac_pos.le) hB0_pos.le
  have h2ab : 2 * ‖dv‖ * ‖dv0‖ ≤ ‖dv‖ ^ 2 + ‖dv0‖ ^ 2 := by
    nlinarith [sq_nonneg (‖dv‖ - ‖dv0‖)]
  have hstep : 2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * B0 * ⟪dv, dF0⟫_ℝ ≤
      p.gamma ^ 3 * p.L * B0 * ((k : ℝ) + p.alpha - p.c) * (‖dv‖ ^ 2 + ‖dv0‖ ^ 2) := by
    calc 2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * B0 * ⟪dv, dF0⟫_ℝ
        ≤ 2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * B0 * (‖dv‖ * ‖dF0‖) :=
          mul_le_mul_of_nonneg_left hcs hcoeff_nn
      _ ≤ 2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * B0 * (‖dv‖ * (p.gamma * p.L * ‖dv0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip0 (norm_nonneg _)) hcoeff_nn
      _ = p.gamma ^ 3 * p.L * B0 * ((k : ℝ) + p.alpha - p.c) * (2 * ‖dv‖ * ‖dv0‖) := by ring
      _ ≤ p.gamma ^ 3 * p.L * B0 * ((k : ℝ) + p.alpha - p.c) * (‖dv‖ ^ 2 + ‖dv0‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left h2ab
          exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg p.gamma_pos.le 3) p.L_pos.le)
            hB0_pos.le) hkac_pos.le
  have hB_le : B0 * ((k : ℝ) + p.alpha - p.c) ≤ B1 * ((k : ℝ) + 1 + p.alpha - p.c) := by
    have h0 : 0 < omega₀ s := omega₀_pos hs2
    dsimp only [B0, B1]
    nlinarith [hB0_pos]
  have hgl : p.gamma ^ 3 * p.L * B0 * ((k : ℝ) + p.alpha - p.c) * ‖dv‖ ^ 2 ≤
      p.gamma ^ 3 * p.L * B1 * ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2 := by
    have hgl_pos : 0 ≤ p.gamma ^ 3 * p.L := mul_nonneg (pow_nonneg p.gamma_pos.le 3) p.L_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hB_le hgl_pos, sq_nonneg ‖dv‖]
  have hid :
      p.gamma ^ 3 * p.L * B1 * ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2 +
          p.gamma ^ 3 * p.L * B0 * ((k : ℝ) + p.alpha - p.c) * ‖dv0‖ ^ 2 =
        -(p.gamma ^ 3 * p.L *
            (B1 * ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2 -
              B0 * ((k : ℝ) + p.alpha - p.c) * ‖dv0‖ ^ 2)) +
          2 * p.gamma ^ 3 * p.L * B1 * ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2 := by
    ring
  change _ ≤ -(p.gamma ^ 3 * p.L *
        (B1 * ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2 -
          B0 * ((k : ℝ) + p.alpha - p.c) * ‖dv0‖ ^ 2)) +
      2 * p.gamma ^ 3 * p.L * B1 * ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2
  dsimp only [B1] at hid ⊢
  linarith

/-- Quasi-Fejér upper difference bound for the perturbed Lyapunov sequence
$\mathcal{G}_{\lambda,s,k}$ for all $k \ge 2$. -/
theorem fastRFB_G_sub_le [CompleteSpace H] (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ zStar : H) {lam s : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ p.alpha - 1)
    (hs1 : 1 < s) (hs2 : s < 2) {k : ℕ} (hk : 2 ≤ k) :
    fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) -
        fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ≤
      (4 * (p.c - 1) ^ 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) * lam ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2 -
        4 * (p.c - 1) * lam * p.gamma *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar,
            fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1))⟫_ℝ +
        2 * p.gamma * (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k,
            fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ -
        fastRFB_mu p s k * p.gamma ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
        2 * (omega₃ p lam * (k : ℝ) +
            Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 +
        p.gamma ^ 2 *
          (omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
            s * omega₆ p) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 := by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  let dz := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k
  let dz_prev := fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)
  let dv := fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k
  let dv0 := fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)
  let dF1 := F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)
  let dF0 := F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hG_diff :
      fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) -
          fastRFB_G M F p z₀ y₀ w₀ zStar lam s k =
        (fastRFB_E M F p z₀ y₀ w₀ zStar lam s (k + 1) -
          fastRFB_E M F p z₀ y₀ w₀ zStar lam s k) -
          2 * p.gamma *
            ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1) * ⟪dz, dF1⟫_ℝ -
              (omega₀ s * (k : ℝ) + 2 * omega₆ p) * (k : ℝ) * ⟪dz_prev, dF0⟫_ℝ) +
          p.gamma ^ 4 * p.L ^ 2 * p.c *
            ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
                Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ‖dv‖ ^ 2 -
              (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
                Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ‖dv0‖ ^ 2) +
          p.gamma ^ 3 * p.L *
            ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1 + p.alpha - p.c) *
                ‖dv‖ ^ 2 -
              (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) * ‖dv0‖ ^ 2) := by
    dsimp only [fastRFB_G, dz, dz_prev, dv, dv0, dF1, dF0]
    simp only [Nat.add_sub_cancel]
    rw [hcast]
    unfold omega₀ omega₆
    ring
  have hE := fastRFB_E_sub_le_of_bounds M F p z₀ y₀ w₀ zStar hlam1 hs1 k hk1
  have hinn := fastRFB_ene_inn_le M p hF_lip z₀ y₀ w₀ zStar hlam0 hk1
  have hmono := fastRFB_ene_mono_le M p hM hF_mono z₀ y₀ w₀ s hk hs2
  have hy1 := fastRFB_ene_young1_le M p hF_lip z₀ y₀ w₀ hs1 hs2 hk1
  have hy2 := fastRFB_ene_young2_le M p hF_lip z₀ y₀ w₀ hs2 hk
  have hcs := fastRFB_ene_cs_le M p hF_lip z₀ y₀ w₀ hs2 hk
  have hrt_dz :
      2 * (omega₃ p lam * (k : ℝ) + Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) =
        2 * omega₃ p lam * (k : ℝ) + 2 * Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) := by
    ring
  have hdz_extra :
      Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) * ‖dz‖ ^ 2 ≤
        2 * Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) * ‖dz‖ ^ 2 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) :=
      Real.sqrt_nonneg _
    nlinarith [sq_nonneg ‖dz‖]
  have hmu := fastRFB_mu_eq p s k
  have hmu_id :
      ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * p.gamma ^ 2 -
          (p.gamma ^ 2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) +
            p.gamma ^ 2 * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
              Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) +
            p.gamma ^ 4 * p.L ^ 2 * p.c *
              ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
                Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p)) +
            2 * p.gamma ^ 3 * p.L * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
              ((k : ℝ) + 1 + p.alpha - p.c)) =
        fastRFB_mu p s k * p.gamma ^ 2 := by
    rw [hmu]
    ring
  rw [hG_diff, hrt_dz]
  change _ ≤ (4 * (p.c - 1) ^ 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) * lam ^ 2 *
        ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2 -
      4 * (p.c - 1) * lam * p.gamma *
        ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar,
          fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1))⟫_ℝ +
      2 * p.gamma * (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) *
        ⟪dz, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ -
      fastRFB_mu p s k * p.gamma ^ 2 * ‖dv‖ ^ 2 +
      (2 * omega₃ p lam * (k : ℝ) + 2 * Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) *
        ‖dz‖ ^ 2 +
      p.gamma ^ 2 *
        (omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
          s * omega₆ p) *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2
  rw [← hmu_id]
  have h1 := hE
  have h2 := hinn
  have h3 := hmono
  have h4 := hy1
  have h5 := hy2
  have h6 := hcs
  change fastRFB_E M F p z₀ y₀ w₀ zStar lam s (k + 1) -
      fastRFB_E M F p z₀ y₀ w₀ zStar lam s k ≤ _ at h1
  change -(4 * (p.c - 1) * lam * p.gamma) *
      ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ ≤ _ at h2
  change -(2 * p.gamma * ((k : ℝ) + p.alpha) * (omega₀ s * (k : ℝ) + 2 * omega₆ p)) *
      ⟪dz, dv⟫_ℝ ≤
    2 * p.gamma * ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1) * ⟪dz, dF1⟫_ℝ -
      (omega₀ s * (k : ℝ) + 2 * omega₆ p) * (k : ℝ) * ⟪dz_prev, dF0⟫_ℝ) +
    2 * p.gamma * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) * ⟪dz, dF1⟫_ℝ +
    2 * p.gamma ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
      ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1), dF0⟫_ℝ +
    2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
      ⟪dv, dF0⟫_ℝ at h3
  change 2 * p.gamma * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) * ⟪dz, dF1⟫_ℝ ≤
    Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) * ‖dz‖ ^ 2 +
      p.gamma ^ 2 * (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
        Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) * ‖dv‖ ^ 2 at h4
  change 2 * p.gamma ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
      ⟪fastRFB_v M F p z₀ y₀ w₀ (k + 1), dF0⟫_ℝ ≤
    p.gamma ^ 4 * p.L ^ 2 * p.c *
        ((omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p)) * ‖dv0‖ ^ 2 +
      p.gamma ^ 2 * p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 at h5
  change 2 * p.gamma ^ 2 * ((k : ℝ) + p.alpha - p.c) * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
      ⟪dv, dF0⟫_ℝ ≤
    -(p.gamma ^ 3 * p.L *
        ((omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) * ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2 -
          (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) * ‖dv0‖ ^ 2)) +
      2 * p.gamma ^ 3 * p.L * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
        ((k : ℝ) + 1 + p.alpha - p.c) * ‖dv‖ ^ 2 at h6
  linarith

end Lemma25i

end Papers.arxiv_2412_11505
