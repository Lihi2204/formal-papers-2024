module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Scaling of the bulk
   polarization in extended and localized phases of a quasiperiodic model", arXiv:2408.16876
   (v1), https://arxiv.org/abs/2408.16876v1, DOI: https://doi.org/10.1103/PhysRevB.110.125124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2408_16876.AubryAndre
public import Papers.arxiv_2408_16876.GeometricBinder

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Widom Scaling and Ground-State Degeneracy in the Aubry–André Model

Formalization of Section IV (`Widom scaling in the Aubry-André model`, Eqs. 25–27) and Section V
(`Ground state degeneracy`, Eqs. 28–30 and line 282) of Balázs
Hetényi, *Scaling of the bulk polarization in extended and localized phases of a quasiperiodic
model* (`arXiv:2408.16876v1`).

## Main declarations

- `reducedPotential`, `criticalPotentialAA`: reduced quasiperiodic potential
  $w = (W - W_c) / t$ around the Aubry–André critical point $W_c = 2$.
- `susceptibility`, `IsWidomHomogeneous`, `susceptibility_widom_scaling`: $n$-th susceptibility
  $\chi^{(n)}(w, K) = i^{-n} \partial_K^n \Phi(w, K)$ (Eq. 25) and its homogeneous scaling law
  $\lambda^{n b} \chi^{(n)}(\lambda^a w, \lambda^b K) = \lambda \chi^{(n)}(w, K)$ under
  $\Phi(\lambda^a w, \lambda^b K) = \lambda \Phi(w, K)$.
- `susceptibility_two_axis_scaling`, `susceptibility_four_axis_scaling`,
  `susceptibility_critical_field_scaling`: power-law scaling along the $K = 0$ and $w = 0$ axes
  (Eq. 26).
- `widom_scaling_relation`, `widom_scaling_delta_two`: critical-exponent scaling relation
  $\alpha \delta = \beta (\delta + 2)$ (Eq. `\label{eqn:abd}`) and its specialization
  $\alpha = 2\beta$ at $\delta = 2$, satisfied by $(\alpha, \beta) = (2, 1)$.
- `latticeShift_comp_oneBodyTwist`, `oneBodyTwist_momentum_eigenstate`: Weyl commutation relation
  $T \hat{u}^q = e^{i 2\pi q / L} \hat{u}^q T$ showing that $\hat{u}^q$ shifts total crystal
  momentum by $2\pi q / L$.
- `nondegenerate_momentum_eigenstate_gbc`: vanishing $Z_q = 0$ ($1 \le q < L$) and geometric
  Binder cumulant $U_4 = 1/2$ ($L \ge 3$) for any normalized nondegenerate momentum eigenstate.
- `twoFoldDegenerateState`, `twoFoldDegenerateState_twist_and_gbc`: two-fold degenerate ground-state
  superposition $|\Psi\rangle = a |\Psi_{\pi/L}\rangle + b |\Psi_{-\pi/L}\rangle$ with
  $|a| = |b| = 2^{-1/2}$ (Eqs. 28–30), proving $Z_1 = a^* b$ ($|Z_1| = 1/2$), $Z_q = 0$ for
  $2 \le q \le L - 2$, and $U_4 = 2/3$ for $L \ge 5$.
- `twoGridGeometricBinderCumulant`: degeneracy-insensitive two-grid-point geometric Binder
  cumulant $\tilde{U}_4 = U_4(Z_2, Z_4)$ (line 282), proved equal to $1/2$ in both the
  nondegenerate ($L \ge 5$) and two-fold degenerate ($L \ge 6$) extended regimes.

## Source correspondence

- `artcl1_rxv.tex` Section IV (`Widom scaling in the Aubry-André model`, Eqs. 25–27):
  `reducedPotential`, `criticalPotentialAA`, `susceptibility`,
  `IsWidomHomogeneous`, `susceptibility_widom_scaling`, `susceptibility_two_axis_scaling`,
  `susceptibility_four_axis_scaling`, `susceptibility_critical_field_scaling`,
  `widom_scaling_relation`, `widom_scaling_delta_two`.
- `artcl1_rxv.tex` Section V (`Ground state degeneracy`, Eqs. 28–30 and line 282):
  `latticeShift_comp_oneBodyTwist`, `oneBodyTwist_momentum_eigenstate`,
  `nondegenerate_momentum_eigenstate_gbc`, `twoFoldDegenerateState`,
  `twoFoldDegenerateState_twist_and_gbc`, `twoGridGeometricBinderCumulant`.

## Formalization Notes

- In `artcl1_rxv.tex` Section V (lines 264 and 299), the geometric Binder cumulant for the
  two-fold degenerate extended ground state ($|Z_1| = 1/2$, $Z_2 = 0$) is printed as $U_4 = 1/3$
  rather than $U_4 = 2/3$ (see `GeometricBinder.lean`).
- In `artcl1_rxv.tex` Section IV (Eqs. 25–27), differentiating the homogeneous form
  $\Phi(\lambda^a w, \lambda^b K) = \lambda \Phi(w, K)$ $n$ times with respect to $K$ yields
  $\chi^{(n)}(\lambda^a w, \lambda^b K) = \lambda^{1 - n b} \chi^{(n)}(w, K)$, so the exponents in
  $\chi^{(2)}(w,0) \propto w^{-\beta}$, $\chi^{(4)}(w,0) \propto w^{-\alpha}$, and
  $\chi^{(2)}(0,K) \propto K^{-\delta}$ are $\beta = -(1 - 2b)/a = (2b - 1)/a$,
  $\alpha = -(1 - 4b)/a = (4b - 1)/a$, and $\delta = -(1 - 2b)/b = (2b - 1)/b$, which satisfy
  $\alpha \delta = \beta (\delta + 2)$ identically.
-/

public section

namespace Papers.arxiv_2408_16876

open Complex
open scoped Real InnerProductSpace

/-! ### Section IV: Widom Scaling in the Aubry–André Model (Eqs. 25–27) -/

/-- Reduced quasiperiodic potential strength $w = (W - W_c) / t$ around the localization
transition point $W_c$ (Section IV, line 242 of `arXiv:2408.16876v1`). -/
noncomputable def reducedPotential (W Wc t : ℝ) : ℝ :=
  (W - Wc) / t

lemma reducedPotential_def (W Wc t : ℝ) :
    reducedPotential W Wc t = (W - Wc) / t := by
  unfold reducedPotential; rfl

/-- Critical quasiperiodic potential strength $W_c = 2$ of the one-dimensional Aubry–André model
in units of the hopping amplitude $t = 1$ (Section IV, line 242 of `arXiv:2408.16876v1`). -/
def criticalPotentialAA : ℝ := 2

lemma criticalPotentialAA_def : criticalPotentialAA = 2 := by
  unfold criticalPotentialAA; rfl

/-- Vanishing of the reduced potential at the critical point $W = W_c$. -/
theorem reducedPotential_self (Wc t : ℝ) :
    reducedPotential Wc Wc t = 0 := by
  simp [reducedPotential_def]

/-- Generalized $n$-th susceptibility $\chi^{(n)}(w, K) = i^{-n} \frac{\partial^n \Phi(w, K)}
{\partial K^n}$ associated with the singular free energy $\Phi(w, K) = \ln Z(w, K)$
(Eq. 25 of `arXiv:2408.16876v1`). -/
noncomputable def susceptibility (Φ : ℝ → ℝ → ℂ) (n : ℕ) (w K : ℝ) : ℂ :=
  (Complex.I ^ n)⁻¹ * iteratedDeriv n (fun k ↦ Φ w k) K

lemma susceptibility_def (Φ : ℝ → ℝ → ℂ) (n : ℕ) (w K : ℝ) :
    susceptibility Φ n w K = (Complex.I ^ n)⁻¹ * iteratedDeriv n (fun k ↦ Φ w k) K := by
  unfold susceptibility; rfl

/-- Widom generalized homogeneity $\Phi(\lambda^a w, \lambda^b K) = \lambda \Phi(w, K)$ for all
scale factors $\lambda > 0$ (Section IV, line 252 of `arXiv:2408.16876v1`). -/
def IsWidomHomogeneous (Φ : ℝ → ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ (lam w K : ℝ), 0 < lam → Φ (lam ^ a * w) (lam ^ b * K) = (lam : ℂ) * Φ w K

lemma isWidomHomogeneous_def (Φ : ℝ → ℝ → ℂ) (a b : ℝ) :
    IsWidomHomogeneous Φ a b ↔
      ∀ (lam w K : ℝ), 0 < lam → Φ (lam ^ a * w) (lam ^ b * K) = (lam : ℂ) * Φ w K := by
  unfold IsWidomHomogeneous; rfl

/-- **Widom scaling of the $n$-th susceptibility**: differentiating
$\Phi(\lambda^a w, \lambda^b K) = \lambda \Phi(w, K)$ $n$ times with respect to $K$ yields
$\lambda^{n b} \chi^{(n)}(\lambda^a w, \lambda^b K) = \lambda \chi^{(n)}(w, K)$ for every
$\lambda > 0$. -/
theorem susceptibility_widom_scaling {Φ : ℝ → ℝ → ℂ} {a b : ℝ} (hΦ : IsWidomHomogeneous Φ a b)
    {n : ℕ} (hdiff : ∀ u, ContDiff ℝ n (Φ u)) {lam : ℝ} (hlam : 0 < lam) (w K : ℝ) :
    (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) * susceptibility Φ n (lam ^ a * w) (lam ^ b * K) =
      (lam : ℂ) * susceptibility Φ n w K := by
  have hfn : (fun k : ℝ ↦ Φ (lam ^ a * w) (lam ^ b * k)) =
      fun k : ℝ ↦ (lam : ℂ) * Φ w k :=
    funext fun k ↦ hΦ lam w k hlam
  have hderiv_lhs :
      iteratedDeriv n (fun k : ℝ ↦ Φ (lam ^ a * w) (lam ^ b * k)) K =
        (((lam ^ b) ^ n : ℝ) : ℂ) * iteratedDeriv n (Φ (lam ^ a * w)) (lam ^ b * K) := by
    have hsmul := congrFun (iteratedDeriv_comp_const_smul (hdiff (lam ^ a * w)) (lam ^ b)) K
    simpa [Complex.real_smul] using hsmul
  have hderiv_rhs :
      iteratedDeriv n (fun k : ℝ ↦ (lam : ℂ) * Φ w k) K =
        (lam : ℂ) * iteratedDeriv n (Φ w) K := by
    simp
  have hderiv_eq :
      (((lam ^ b) ^ n : ℝ) : ℂ) * iteratedDeriv n (Φ (lam ^ a * w)) (lam ^ b * K) =
        (lam : ℂ) * iteratedDeriv n (Φ w) K := by
    rw [← hderiv_lhs, hfn, hderiv_rhs]
  have hpow_real : ((lam ^ b) ^ n : ℝ) = lam ^ ((n : ℝ) * b) := by
    rw [← Real.rpow_natCast (lam ^ b) n, ← Real.rpow_mul (le_of_lt hlam) b (n : ℝ), mul_comm]
  have hpow_complex : (((lam ^ b) ^ n : ℝ) : ℂ) = (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) := by
    rw [hpow_real, Complex.ofReal_cpow (le_of_lt hlam)]
  rw [susceptibility_def, susceptibility_def, ← hpow_complex]
  calc (((lam ^ b) ^ n : ℝ) : ℂ) *
          ((Complex.I ^ n)⁻¹ * iteratedDeriv n (fun k ↦ Φ (lam ^ a * w) k) (lam ^ b * K))
      = (Complex.I ^ n)⁻¹ *
          ((((lam ^ b) ^ n : ℝ) : ℂ) * iteratedDeriv n (Φ (lam ^ a * w)) (lam ^ b * K)) := by
        ring
    _ = (Complex.I ^ n)⁻¹ * ((lam : ℂ) * iteratedDeriv n (Φ w) K) := by rw [hderiv_eq]
    _ = (lam : ℂ) * ((Complex.I ^ n)⁻¹ * iteratedDeriv n (fun k ↦ Φ w k) K) := by ring

private lemma susceptibility_axis_power_law {Φ : ℝ → ℝ → ℂ} {a b : ℝ}
    (hΦ : IsWidomHomogeneous Φ a b) {n : ℕ} (hdiff : ∀ u, ContDiff ℝ n (Φ u))
    (c : ℝ) {x : ℝ} (hx : 0 < x) (w₀ K₀ : ℝ) :
    susceptibility Φ n ((x ^ c⁻¹) ^ a * w₀) ((x ^ c⁻¹) ^ b * K₀) =
      (x : ℂ) ^ (((1 - (n : ℝ) * b) / c : ℝ) : ℂ) * susceptibility Φ n w₀ K₀ := by
  let lam : ℝ := x ^ c⁻¹
  have hlam : 0 < lam := Real.rpow_pos_of_pos hx c⁻¹
  have hscale := susceptibility_widom_scaling hΦ hdiff hlam w₀ K₀
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hlam_nb_ne : (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hlam_ne)
  have hratio :
      susceptibility Φ n (lam ^ a * w₀) (lam ^ b * K₀) =
        (((lam ^ (1 - (n : ℝ) * b) : ℝ)) : ℂ) * susceptibility Φ n w₀ K₀ := by
    have hsplit :
        (lam : ℂ) =
          (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) * (((lam ^ (1 - (n : ℝ) * b) : ℝ)) : ℂ) := by
      rw [Complex.ofReal_cpow (le_of_lt hlam), ← Complex.cpow_add _ _ hlam_ne]
      have hexp : (((n : ℝ) * b : ℝ) : ℂ) + (((1 - (n : ℝ) * b : ℝ)) : ℂ) = 1 := by
        push_cast; ring
      rw [hexp, Complex.cpow_one]
    have hmul :
        (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) *
            susceptibility Φ n (lam ^ a * w₀) (lam ^ b * K₀) =
          (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) *
            ((((lam ^ (1 - (n : ℝ) * b) : ℝ)) : ℂ) * susceptibility Φ n w₀ K₀) := by
      calc (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) *
              susceptibility Φ n (lam ^ a * w₀) (lam ^ b * K₀)
          = (lam : ℂ) * susceptibility Φ n w₀ K₀ := hscale
        _ = (lam : ℂ) ^ (((n : ℝ) * b : ℝ) : ℂ) *
              ((((lam ^ (1 - (n : ℝ) * b) : ℝ)) : ℂ) * susceptibility Φ n w₀ K₀) := by
          conv_lhs => rw [hsplit, mul_assoc]
    exact mul_left_cancel₀ hlam_nb_ne hmul
  have hexp_real : lam ^ (1 - (n : ℝ) * b) = x ^ ((1 - (n : ℝ) * b) / c) := by
    dsimp only [lam]
    rw [← Real.rpow_mul (le_of_lt hx) c⁻¹ (1 - (n : ℝ) * b), inv_mul_eq_div]
  have hexp_complex :
      (((lam ^ (1 - (n : ℝ) * b) : ℝ)) : ℂ) =
        (x : ℂ) ^ (((1 - (n : ℝ) * b) / c : ℝ) : ℂ) := by
    rw [hexp_real, Complex.ofReal_cpow (le_of_lt hx)]
  rw [hratio, hexp_complex]

/-- Power-law scaling of the second susceptibility along $K = 0$ for $w > 0$:
$\chi^{(2)}(w, 0) = w^{(1 - 2b)/a} \chi^{(2)}(1, 0) = w^{-\beta} \chi^{(2)}(1, 0)$ with
$\beta = -(1 - 2b)/a$ (Eq. 26 of `arXiv:2408.16876v1`). -/
theorem susceptibility_two_axis_scaling {Φ : ℝ → ℝ → ℂ} {a b : ℝ}
    (hΦ : IsWidomHomogeneous Φ a b) (hdiff : ∀ u, ContDiff ℝ 2 (Φ u))
    (ha : a ≠ 0) {w : ℝ} (hw : 0 < w) :
    susceptibility Φ 2 w 0 =
      (w : ℂ) ^ (((1 - 2 * b) / a : ℝ) : ℂ) * susceptibility Φ 2 1 0 := by
  have h := susceptibility_axis_power_law hΦ hdiff a hw 1 0
  have hwa : (w ^ a⁻¹) ^ a * 1 = w := by
    rw [← Real.rpow_mul (le_of_lt hw), inv_mul_cancel₀ ha, Real.rpow_one, mul_one]
  have h0 : (w ^ a⁻¹) ^ b * (0 : ℝ) = 0 := by ring
  rw [hwa, h0] at h
  simpa using h

/-- Power-law scaling of the fourth susceptibility along $K = 0$ for $w > 0$:
$\chi^{(4)}(w, 0) = w^{(1 - 4b)/a} \chi^{(4)}(1, 0) = w^{-\alpha} \chi^{(4)}(1, 0)$ with
$\alpha = -(1 - 4b)/a$ (Eq. 26 of `arXiv:2408.16876v1`). -/
theorem susceptibility_four_axis_scaling {Φ : ℝ → ℝ → ℂ} {a b : ℝ}
    (hΦ : IsWidomHomogeneous Φ a b) (hdiff : ∀ u, ContDiff ℝ 4 (Φ u))
    (ha : a ≠ 0) {w : ℝ} (hw : 0 < w) :
    susceptibility Φ 4 w 0 =
      (w : ℂ) ^ (((1 - 4 * b) / a : ℝ) : ℂ) * susceptibility Φ 4 1 0 := by
  have h := susceptibility_axis_power_law hΦ hdiff a hw 1 0
  have hwa : (w ^ a⁻¹) ^ a * 1 = w := by
    rw [← Real.rpow_mul (le_of_lt hw), inv_mul_cancel₀ ha, Real.rpow_one, mul_one]
  have h0 : (w ^ a⁻¹) ^ b * (0 : ℝ) = 0 := by ring
  rw [hwa, h0] at h
  simpa using h

/-- Power-law scaling of the second susceptibility along the critical line $w = 0$ for $K > 0$:
$\chi^{(2)}(0, K) = K^{(1 - 2b)/b} \chi^{(2)}(0, 1) = K^{-\delta} \chi^{(2)}(0, 1)$ with
$\delta = -(1 - 2b)/b$ (Eq. 26 of `arXiv:2408.16876v1`). -/
theorem susceptibility_critical_field_scaling {Φ : ℝ → ℝ → ℂ} {a b : ℝ}
    (hΦ : IsWidomHomogeneous Φ a b) (hdiff : ∀ u, ContDiff ℝ 2 (Φ u))
    (hb : b ≠ 0) {K : ℝ} (hK : 0 < K) :
    susceptibility Φ 2 0 K =
      (K : ℂ) ^ (((1 - 2 * b) / b : ℝ) : ℂ) * susceptibility Φ 2 0 1 := by
  have h := susceptibility_axis_power_law hΦ hdiff b hK 0 1
  have hKb : (K ^ b⁻¹) ^ b * 1 = K := by
    rw [← Real.rpow_mul (le_of_lt hK), inv_mul_cancel₀ hb, Real.rpow_one, mul_one]
  have h0 : (K ^ b⁻¹) ^ a * (0 : ℝ) = 0 := by ring
  rw [h0, hKb] at h
  simpa using h

/-- **Widom critical-exponent scaling relation** $\alpha \delta = \beta (\delta + 2)$
(Eq. `\label{eqn:abd}` of `arXiv:2408.16876v1`) for the homogeneity exponents
$\beta = -(1 - 2b)/a$, $\alpha = -(1 - 4b)/a$, and $\delta = -(1 - 2b)/b$. -/
theorem widom_scaling_relation {a b α β δ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hβ : β = -(1 - 2 * b) / a) (hα : α = -(1 - 4 * b) / a) (hδ : δ = -(1 - 2 * b) / b) :
    α * δ = β * (δ + 2) := by
  rw [hα, hβ, hδ]
  field_simp [ha, hb]
  ring

/-- Universal 1D specialization $\alpha = 2\beta$ when $\delta = 2$, satisfied by the
Aubry–André exponents $(\alpha, \beta) = (2, 1)$ (Section IV, line 257 of
`arXiv:2408.16876v1`). -/
theorem widom_scaling_delta_two {α β δ : ℝ} (hrel : α * δ = β * (δ + 2)) (hδ : δ = 2) :
    α = 2 * β ∧ (2 : ℝ) * 2 = (1 : ℝ) * (2 + 2) := by
  subst hδ
  refine ⟨by linarith, by norm_num⟩

/-! ### Section V: Ground-State Degeneracy and Two-Grid-Point GBC (Eqs. 28–30) -/

private lemma exp_twist_step (L : ℕ) [NeZero L] (q : ℤ) (j : Fin L) :
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ)) =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ))) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let q_div : ℕ := (j.val + 1) / L
  have hmod : ((j + 1).val : ℂ) + (L : ℂ) * (q_div : ℂ) = (j.val : ℂ) + 1 := by
    have hnat : (j + 1).val + L * q_div = j.val + 1 := by
      dsimp only [q_div]
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact Nat.mod_add_div (j.val + 1) L
    exact_mod_cast hnat
  have harg :
      Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ) +
        (q_div : ℂ) * ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ) +
        Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) := by
    have hsplit : ((j + 1).val : ℂ) = (j.val : ℂ) + 1 - (L : ℂ) * (q_div : ℂ) := by
      linear_combination hmod
    rw [hsplit]
    field_simp [hL]
    ring
  have hper :
      Complex.exp ((q_div : ℂ) * ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
    have hmul :
        (q_div : ℂ) * ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          (((q_div : ℤ) * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  calc Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ))
      = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ)) *
          Complex.exp ((q_div : ℂ) * ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
        rw [hper, mul_one]
    _ = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ) +
          (q_div : ℂ) * ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) :=
        (Complex.exp_add _ _).symm
    _ = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ))) := by
        rw [harg, Complex.exp_add]

/-- Weyl commutation relation between periodic lattice translation `latticeShift` and the
one-body twist operator `oneBodyTwist`:
$T \hat{u}^q = \exp\left(i \frac{2\pi q}{L}\right) \hat{u}^q T$. -/
theorem latticeShift_comp_oneBodyTwist (L : ℕ) [NeZero L] (q : ℤ) :
    (latticeShift L).comp (oneBodyTwist L q) =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ))) •
        (oneBodyTwist L q).comp (latticeShift L) := by
  ext ψ j
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, latticeShift_apply, oneBodyTwist_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [exp_twist_step]
  ring

/-- **Momentum-shift property of the twist operator (Section V, line 266 of
`arXiv:2408.16876v1`)**: if $\psi$ is a momentum eigenstate of `latticeShift L` with eigenvalue
$e^{i P}$, then $\hat{u}^q \psi$ is a momentum eigenstate with eigenvalue
$e^{i (P + 2\pi q / L)}$. -/
theorem oneBodyTwist_momentum_eigenstate (L : ℕ) [NeZero L] (q : ℤ)
    {ψ : EuclideanSpace ℂ (Fin L)} {P : ℝ}
    (hψ : latticeShift L ψ = Complex.exp (Complex.I * (P : ℂ)) • ψ) :
    latticeShift L (oneBodyTwist L q ψ) =
      Complex.exp (Complex.I * ((P + 2 * Real.pi * (q : ℝ) / (L : ℝ) : ℝ) : ℂ)) •
        oneBodyTwist L q ψ := by
  have hcomp := LinearMap.congr_fun (latticeShift_comp_oneBodyTwist L q) ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, hψ, map_smul, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma momentum_eigenstates_inner_eq_zero {L : ℕ} [NeZero L]
    {ψ χ : EuclideanSpace ℂ (Fin L)} {P₁ P₂ : ℝ}
    (hψ : latticeShift L ψ = Complex.exp (Complex.I * (P₁ : ℂ)) • ψ)
    (hχ : latticeShift L χ = Complex.exp (Complex.I * (P₂ : ℂ)) • χ)
    (hne : ∀ n : ℤ, P₂ - P₁ ≠ 2 * Real.pi * (n : ℝ)) :
    ⟪ψ, χ⟫_ℂ = 0 := by
  have hunit := latticeShift_inner L ψ χ
  rw [hψ, hχ, inner_smul_left, inner_smul_right] at hunit
  have hphase :
      starRingEnd ℂ (Complex.exp (Complex.I * (P₁ : ℂ))) * Complex.exp (Complex.I * (P₂ : ℂ)) =
        Complex.exp (Complex.I * ((P₂ - P₁ : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, hphase] at hunit
  have hexp_ne : Complex.exp (Complex.I * ((P₂ - P₁ : ℝ) : ℂ)) ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hmul_I :
        ((P₂ - P₁ : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      calc ((P₂ - P₁ : ℝ) : ℂ) * Complex.I
          = Complex.I * ((P₂ - P₁ : ℝ) : ℂ) := by ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hreal : P₂ - P₁ = 2 * Real.pi * (n : ℝ) :=
      Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hmul_I)
    exact hne n hreal
  have hprod :
      (1 - Complex.exp (Complex.I * ((P₂ - P₁ : ℝ) : ℂ))) * ⟪ψ, χ⟫_ℂ = 0 := by
    linear_combination -hunit
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hexp_ne.symm)

private lemma two_pi_frac_ne_two_pi_int {L : ℕ} [NeZero L] {k : ℤ}
    (hk1 : 1 ≤ k) (hkL : k < (L : ℤ)) (n : ℤ) :
    2 * Real.pi * (k : ℝ) / (L : ℝ) ≠ 2 * Real.pi * (n : ℝ) := by
  intro heq
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hdiv : (k : ℝ) / (L : ℝ) = (n : ℝ) := by
    apply mul_left_cancel₀ h2pi
    calc (2 * Real.pi) * ((k : ℝ) / (L : ℝ))
        = 2 * Real.pi * (k : ℝ) / (L : ℝ) := by ring
      _ = 2 * Real.pi * (n : ℝ) := heq
  have hk_real : (k : ℝ) = (n : ℝ) * (L : ℝ) := (div_eq_iff hL_pos.ne').mp hdiv
  have hk_int : k = n * (L : ℤ) := by exact_mod_cast hk_real
  have hL_int : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr (NeZero.pos L)
  rcases le_or_gt n 0 with hn0 | hn1
  · have : n * (L : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (le_of_lt hL_int)
    omega
  · have : (L : ℤ) ≤ n * (L : ℤ) := le_mul_of_one_le_left (le_of_lt hL_int) (by omega)
    omega

/-- **Nondegenerate ground-state geometric Binder cumulant (Section V, line 266 of
`arXiv:2408.16876v1`)**: if $\psi$ is a normalized momentum eigenstate of `latticeShift L`, then
$Z_q = \langle \psi | \hat{u}^q | \psi \rangle = 0$ for all $1 \le q < L$, and for $L \ge 3$,
$U_4(Z_1, Z_2) = 1/2$. -/
theorem nondegenerate_momentum_eigenstate_gbc (L : ℕ) [NeZero L]
    {ψ : EuclideanSpace ℂ (Fin L)} {P : ℝ} (_hnorm : ⟪ψ, ψ⟫_ℂ = 1)
    (hψ : latticeShift L ψ = Complex.exp (Complex.I * (P : ℂ)) • ψ) :
    (∀ q : ℤ, 1 ≤ q → q < (L : ℤ) → ⟪ψ, oneBodyTwist L q ψ⟫_ℂ = 0) ∧
      (3 ≤ L →
        geometricBinderCumulant (L : ℝ) ⟪ψ, oneBodyTwist L 1 ψ⟫_ℂ ⟪ψ, oneBodyTwist L 2 ψ⟫_ℂ =
          1 / 2) := by
  have horth : ∀ q : ℤ, 1 ≤ q → q < (L : ℤ) → ⟪ψ, oneBodyTwist L q ψ⟫_ℂ = 0 := by
    intro q hq1 hqL
    refine momentum_eigenstates_inner_eq_zero hψ (oneBodyTwist_momentum_eigenstate L q hψ) ?_
    intro n heq
    have hdiff : P + 2 * Real.pi * (q : ℝ) / (L : ℝ) - P = 2 * Real.pi * (q : ℝ) / (L : ℝ) := by
      ring
    rw [hdiff] at heq
    exact two_pi_frac_ne_two_pi_int hq1 hqL n heq
  refine ⟨horth, fun hL ↦ ?_⟩
  have hZ1 : ⟪ψ, oneBodyTwist L 1 ψ⟫_ℂ = 0 := horth 1 (by decide) (by omega)
  have hZ2 : ⟪ψ, oneBodyTwist L 2 ψ⟫_ℂ = 0 := horth 2 (by decide) (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hZ1, hZ2]
  exact geometricBinderCumulant_nondegenerate hL_ne

/-- Two-fold degenerate ground-state superposition
$|\Psi\rangle = a |\Psi_{P_0 + \pi/L}\rangle + b |\Psi_{P_0 - \pi/L}\rangle$
(Eq. 28 of `arXiv:2408.16876v1`). -/
def twoFoldDegenerateState {L : ℕ} (a b : ℂ)
    (ψ_plus ψ_minus : EuclideanSpace ℂ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  a • ψ_plus + b • ψ_minus

lemma twoFoldDegenerateState_def {L : ℕ} (a b : ℂ)
    (ψ_plus ψ_minus : EuclideanSpace ℂ (Fin L)) :
    twoFoldDegenerateState a b ψ_plus ψ_minus = a • ψ_plus + b • ψ_minus := by
  unfold twoFoldDegenerateState; rfl

/-- **Two-fold degenerate ground-state twist expectations and GBC (Eqs. 28–30 of
`arXiv:2408.16876v1`)**: for orthonormal momentum eigenstates $\psi_+, \psi_-$ with eigenvalues
$e^{i(P_0 \pm \pi/L)}$ and $\hat{u}^1 \psi_- = \psi_+$, the balanced superposition
$\psi = a \psi_+ + b \psi_-$ ($|a| = |b| = 2^{-1/2}$) satisfies $\langle \psi, \psi \rangle = 1$,
$Z_1 = \langle \psi, \hat{u}^1 \psi \rangle = a^* b$ ($|Z_1| = 1/2$), $Z_q = 0$ for
$2 \le q \le L - 2$, and $U_4(Z_1, Z_2) = 2/3$ for $L \ge 5$. -/
theorem twoFoldDegenerateState_twist_and_gbc (L : ℕ) [NeZero L] (hL : 5 ≤ L)
    {ψ_plus ψ_minus : EuclideanSpace ℂ (Fin L)} {P₀ : ℝ}
    (hplus_norm : ⟪ψ_plus, ψ_plus⟫_ℂ = 1) (hminus_norm : ⟪ψ_minus, ψ_minus⟫_ℂ = 1)
    (horth : ⟪ψ_plus, ψ_minus⟫_ℂ = 0)
    (hplus_mom :
      latticeShift L ψ_plus = Complex.exp (Complex.I * ((P₀ + Real.pi / (L : ℝ) : ℝ) : ℂ)) •
        ψ_plus)
    (hminus_mom :
      latticeShift L ψ_minus = Complex.exp (Complex.I * ((P₀ - Real.pi / (L : ℝ) : ℝ) : ℂ)) •
        ψ_minus)
    (htwist : oneBodyTwist L 1 ψ_minus = ψ_plus)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (ha : ‖a‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ))) (hb : ‖b‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    let ψ := twoFoldDegenerateState a b ψ_plus ψ_minus
    ⟪ψ, ψ⟫_ℂ = 1 ∧
      ⟪ψ, oneBodyTwist L 1 ψ⟫_ℂ = starRingEnd ℂ a * b ∧
      ‖⟪ψ, oneBodyTwist L 1 ψ⟫_ℂ‖ = 1 / 2 ∧
      (∀ q : ℤ, 2 ≤ q → q ≤ (L : ℤ) - 2 → ⟪ψ, oneBodyTwist L q ψ⟫_ℂ = 0) ∧
      geometricBinderCumulant (L : ℝ) ⟪ψ, oneBodyTwist L 1 ψ⟫_ℂ ⟪ψ, oneBodyTwist L 2 ψ⟫_ℂ =
        2 / 3 := by
  intro ψ
  have horth' : ⟪ψ_minus, ψ_plus⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have ha_sq : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hb_sq : b * starRingEnd ℂ b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hψ_norm : ⟪ψ, ψ⟫_ℂ = 1 := by
    dsimp only [ψ]
    rw [twoFoldDegenerateState_def]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hplus_norm, hminus_norm, horth, horth', mul_one, mul_zero, add_zero, zero_add]
    rw [ha_sq, hb_sq, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  have hpp : ∀ q : ℤ, 1 ≤ q → q < (L : ℤ) → ⟪ψ_plus, oneBodyTwist L q ψ_plus⟫_ℂ = 0 := by
    intro q hq1 hqL
    refine momentum_eigenstates_inner_eq_zero hplus_mom
      (oneBodyTwist_momentum_eigenstate L q hplus_mom) fun n heq ↦ ?_
    have hdiff :
        P₀ + Real.pi / (L : ℝ) + 2 * Real.pi * (q : ℝ) / (L : ℝ) - (P₀ + Real.pi / (L : ℝ)) =
          2 * Real.pi * (q : ℝ) / (L : ℝ) := by ring
    rw [hdiff] at heq
    exact two_pi_frac_ne_two_pi_int hq1 hqL n heq
  have hmm : ∀ q : ℤ, 1 ≤ q → q < (L : ℤ) → ⟪ψ_minus, oneBodyTwist L q ψ_minus⟫_ℂ = 0 := by
    intro q hq1 hqL
    refine momentum_eigenstates_inner_eq_zero hminus_mom
      (oneBodyTwist_momentum_eigenstate L q hminus_mom) fun n heq ↦ ?_
    have hdiff :
        P₀ - Real.pi / (L : ℝ) + 2 * Real.pi * (q : ℝ) / (L : ℝ) - (P₀ - Real.pi / (L : ℝ)) =
          2 * Real.pi * (q : ℝ) / (L : ℝ) := by ring
    rw [hdiff] at heq
    exact two_pi_frac_ne_two_pi_int hq1 hqL n heq
  have hmp : ∀ q : ℤ, 1 ≤ q → q ≤ (L : ℤ) - 2 → ⟪ψ_minus, oneBodyTwist L q ψ_plus⟫_ℂ = 0 := by
    intro q hq1 hqL
    refine momentum_eigenstates_inner_eq_zero hminus_mom
      (oneBodyTwist_momentum_eigenstate L q hplus_mom) fun n heq ↦ ?_
    have hdiff :
        P₀ + Real.pi / (L : ℝ) + 2 * Real.pi * (q : ℝ) / (L : ℝ) - (P₀ - Real.pi / (L : ℝ)) =
          2 * Real.pi * ((q + 1 : ℤ) : ℝ) / (L : ℝ) := by
      push_cast; ring
    rw [hdiff] at heq
    exact two_pi_frac_ne_two_pi_int (by omega) (by omega) n heq
  have hpm : ∀ q : ℤ, 2 ≤ q → q ≤ (L : ℤ) - 2 → ⟪ψ_plus, oneBodyTwist L q ψ_minus⟫_ℂ = 0 := by
    intro q hq2 hqL
    refine momentum_eigenstates_inner_eq_zero hplus_mom
      (oneBodyTwist_momentum_eigenstate L q hminus_mom) fun n heq ↦ ?_
    have hdiff :
        P₀ - Real.pi / (L : ℝ) + 2 * Real.pi * (q : ℝ) / (L : ℝ) - (P₀ + Real.pi / (L : ℝ)) =
          2 * Real.pi * ((q - 1 : ℤ) : ℝ) / (L : ℝ) := by
      push_cast; ring
    rw [hdiff] at heq
    exact two_pi_frac_ne_two_pi_int (by omega) (by omega) n heq
  have hZ1 : ⟪ψ, oneBodyTwist L 1 ψ⟫_ℂ = starRingEnd ℂ a * b := by
    dsimp only [ψ]
    rw [twoFoldDegenerateState_def, map_add, map_smul, map_smul, htwist]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hpp 1 (by decide) (by omega), hmp 1 (by decide) (by omega),
      hplus_norm, horth', mul_zero, mul_one, add_zero, zero_add]
    ring
  have hZ1_norm : ‖⟪ψ, oneBodyTwist L 1 ψ⟫_ℂ‖ = 1 / 2 := by
    rw [hZ1, norm_mul, Complex.norm_conj, ha, hb, ← Real.rpow_add two_pos]
    norm_num [Real.rpow_neg_one]
  have hZq : ∀ q : ℤ, 2 ≤ q → q ≤ (L : ℤ) - 2 → ⟪ψ, oneBodyTwist L q ψ⟫_ℂ = 0 := by
    intro q hq2 hqL
    dsimp only [ψ]
    rw [twoFoldDegenerateState_def, map_add, map_smul, map_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hpp q (by omega) (by omega), hmm q (by omega) (by omega),
      hmp q (by omega) hqL, hpm q hq2 hqL, mul_zero, add_zero]
  have hZ2 : ⟪ψ, oneBodyTwist L 2 ψ⟫_ℂ = 0 := hZq 2 le_rfl (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hψ_norm, hZ1, hZ1_norm, hZq, ?_⟩
  rw [hZ2]
  exact geometricBinderCumulant_degenerate hL_ne hZ1_norm

/-- Degeneracy-insensitive two-grid-point geometric Binder cumulant
$\tilde{U}_4(L, Z) = U_4(Z_2, Z_4)$ obtained by doubling the finite-difference grid spacing
$q \mapsto 2q$ in Eq. (Section V, line 282 of `arXiv:2408.16876v1`). -/
noncomputable def twoGridGeometricBinderCumulant (L : ℝ) (Z : ℤ → ℂ) : ℝ :=
  geometricBinderCumulant L (Z 2) (Z 4)

lemma twoGridGeometricBinderCumulant_def (L : ℝ) (Z : ℤ → ℂ) :
    twoGridGeometricBinderCumulant L Z = geometricBinderCumulant L (Z 2) (Z 4) := by
  unfold twoGridGeometricBinderCumulant; rfl

/-- Universal extended-phase value $\tilde{U}_4 = 1/2$ whenever $Z_2 = Z_4 = 0$ and $L \neq 0$. -/
theorem twoGridGeometricBinderCumulant_eq_half {L : ℝ} (hL : L ≠ 0) {Z : ℤ → ℂ}
    (hZ₂ : Z 2 = 0) (hZ₄ : Z 4 = 0) :
    twoGridGeometricBinderCumulant L Z = 1 / 2 := by
  rw [twoGridGeometricBinderCumulant_def, hZ₂, hZ₄]
  exact geometricBinderCumulant_nondegenerate hL

/-- Two-grid-point geometric Binder cumulant $\tilde{U}_4 = 1/2$ in the nondegenerate extended
regime ($L \ge 5$, where $Z_2 = Z_4 = 0$). -/
theorem twoGridGeometricBinderCumulant_nondegenerate (L : ℕ) [NeZero L] (hL : 5 ≤ L)
    {ψ : EuclideanSpace ℂ (Fin L)} {P : ℝ} (hnorm : ⟪ψ, ψ⟫_ℂ = 1)
    (hψ : latticeShift L ψ = Complex.exp (Complex.I * (P : ℂ)) • ψ) :
    twoGridGeometricBinderCumulant (L : ℝ) (fun q ↦ ⟪ψ, oneBodyTwist L q ψ⟫_ℂ) = 1 / 2 := by
  have horth := (nondegenerate_momentum_eigenstate_gbc L hnorm hψ).1
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact twoGridGeometricBinderCumulant_eq_half hL_ne
    (horth 2 (by decide) (by omega)) (horth 4 (by decide) (by omega))

/-- Two-grid-point geometric Binder cumulant $\tilde{U}_4 = 1/2$ in the two-fold degenerate
extended regime ($L \ge 6$, where $Z_2 = Z_4 = 0$, eliminating the $U_4 = 2/3$ degeneracy
artifact; Section V, line 282 of `arXiv:2408.16876v1`). -/
theorem twoGridGeometricBinderCumulant_twoFoldDegenerate (L : ℕ) [NeZero L] (hL : 6 ≤ L)
    {ψ_plus ψ_minus : EuclideanSpace ℂ (Fin L)} {P₀ : ℝ}
    (hplus_norm : ⟪ψ_plus, ψ_plus⟫_ℂ = 1) (hminus_norm : ⟪ψ_minus, ψ_minus⟫_ℂ = 1)
    (horth : ⟪ψ_plus, ψ_minus⟫_ℂ = 0)
    (hplus_mom :
      latticeShift L ψ_plus = Complex.exp (Complex.I * ((P₀ + Real.pi / (L : ℝ) : ℝ) : ℂ)) •
        ψ_plus)
    (hminus_mom :
      latticeShift L ψ_minus = Complex.exp (Complex.I * ((P₀ - Real.pi / (L : ℝ) : ℝ) : ℂ)) •
        ψ_minus)
    (htwist : oneBodyTwist L 1 ψ_minus = ψ_plus)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (ha : ‖a‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ))) (hb : ‖b‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    let ψ := twoFoldDegenerateState a b ψ_plus ψ_minus
    twoGridGeometricBinderCumulant (L : ℝ) (fun q ↦ ⟪ψ, oneBodyTwist L q ψ⟫_ℂ) = 1 / 2 := by
  intro ψ
  have hZq := (twoFoldDegenerateState_twist_and_gbc L (by omega) hplus_norm hminus_norm horth
    hplus_mom hminus_mom htwist hab ha hb).2.2.2.1
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact twoGridGeometricBinderCumulant_eq_half hL_ne
    (hZq 2 le_rfl (by omega)) (hZq 4 (by decide) (by omega))

end Papers.arxiv_2408_16876
