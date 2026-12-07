module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Core Definitions for $q$-Identities for Parafermion Theories

This module defines the shared functions, statistical interaction matrices, universal chiral
partition functions (UCPFs), parafermionic character formulas, and lattice orbifold characters
used throughout the formalization of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`).

## Main declarations

* `Papers.arxiv_2403_03464.qPow`: fractional nome $q^r = \exp(2\pi i r \tau)$ on $\mathbb{C}$,
  free of branch-cut ambiguities, together with algebraic and norm lemmas.
* `Papers.arxiv_2403_03464.eulerE`, `ramanujanPhi`, `ramanujanPsi`, `rogersG`, `rogersH`:
  Euler's infinite product $E(q) = (q; q)_\infty$, Ramanujan's theta functions $\phi(q), \psi(q)$,
  and the Rogers–Ramanujan functions $G(q), H(q)$.
* `Papers.arxiv_2403_03464.eta_eq_qPow_mul_eulerE`, `eta_mul_eq_qPow_mul_eulerE`:
  bridge between `ModularForm.eta` and `qPow`/`eulerE`.
* `Papers.arxiv_2403_03464.ucpf`, `matrixG2`, `matrixG3`, `matrixG4`, `quadFormG3`,
  `quadFormG4`: universal chiral partition functions and level-2 $\mathfrak{sl}_2, \mathfrak{sl}_3,
  \mathfrak{sl}_4$ statistical interaction matrices.
* `Papers.arxiv_2403_03464.bSl2_*`, `bSl3_*`, `bSl4_*`: explicit parafermionic character
  expressions from Sections 2.2, 2.3, and 2.4.
* `Papers.arxiv_2403_03464.chiA1_*`, `chiA2_*`: untwisted and twisted lattice orbifold
  characters from Section 4.

## Source correspondence

* Section 2.2–2.4: `bSl2_*`, `bSl3_*`, `bSl4_*`, `eulerE`.
* Section 3.1–3.4 (`\eqref{eq:G3-def}`, `\eqref{eq:G4-def}`): `ucpfExponent`, `ucpf`,
  `matrixG2`, `matrixG3`, `matrixG4`, `quadFormG3`, `quadFormG4`.
* Section 4.1–4.2 (`\eqref{eq:chi-gamma-0-T}`, `\eqref{eq:chi-gamma-1-T}`): `chiA1_*`, `chiA2_*`.
* Appendix A (`\eqref{eq:phi-def}`–`\eqref{eq:H-def}`): `ramanujanPhi`, `ramanujanPsi`,
  `rogersG`, `rogersH`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_03464

/-! ### Fractional nome $q^r = \exp(2\pi i r \tau)$ -/

section Nome

/-- The fractional modular nome $q^r = \exp(2\pi i r \tau)$ for $r \in \mathbb{Q}$ and
$\tau \in \mathbb{C}$. -/
noncomputable def qPow (r : ℚ) (τ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * τ)

/-- Unfolding lemma for `qPow`. -/
lemma qPow_def (r : ℚ) (τ : ℂ) :
    qPow r τ = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * τ) := rfl

/-- Zero exponent gives `1`. -/
@[simp] lemma qPow_zero (τ : ℂ) : qPow 0 τ = 1 := by
  simp [qPow_def]

/-- `qPow` is always nonzero. -/
lemma qPow_ne_zero (r : ℚ) (τ : ℂ) : qPow r τ ≠ 0 :=
  Complex.exp_ne_zero _

/-- Additive law for fractional nomes: `qPow r τ * qPow s τ = qPow (r + s) τ`. -/
lemma qPow_add (r s : ℚ) (τ : ℂ) : qPow (r + s) τ = qPow r τ * qPow s τ := by
  simp only [qPow_def, Rat.cast_add, ← Complex.exp_add]
  congr 1; ring

/-- Negation law for fractional nomes. -/
lemma qPow_neg (r : ℚ) (τ : ℂ) : qPow (-r) τ = (qPow r τ)⁻¹ := by
  simp only [qPow_def, Rat.cast_neg, ← Complex.exp_neg]
  congr 1; ring

/-- Subtraction law for fractional nomes. -/
lemma qPow_sub (r s : ℚ) (τ : ℂ) : qPow (r - s) τ = qPow r τ / qPow s τ := by
  rw [sub_eq_add_neg, qPow_add, qPow_neg, div_eq_mul_inv]

/-- Natural power law for fractional nomes: `(qPow r τ) ^ n = qPow (n * r) τ`. -/
lemma qPow_pow (r : ℚ) (τ : ℂ) (n : ℕ) : (qPow r τ) ^ n = qPow ((n : ℚ) * r) τ := by
  rw [qPow_def, qPow_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Integer power law for fractional nomes: `(qPow r τ) ^ n = qPow (n * r) τ`. -/
lemma qPow_zpow (r : ℚ) (τ : ℂ) (n : ℤ) : (qPow r τ) ^ n = qPow ((n : ℚ) * r) τ := by
  rw [qPow_def, qPow_def, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

/-- Scaling $\tau$ by a rational constant: `qPow r (c * τ) = qPow (c * r) τ`. -/
lemma qPow_mul_tau (r c : ℚ) (τ : ℂ) : qPow r ((c : ℂ) * τ) = qPow (c * r) τ := by
  simp only [qPow_def, Rat.cast_mul]; congr 1; ring

/-- Exact modulus `‖qPow r τ‖ = exp(-2π r Im τ)`. -/
lemma norm_qPow (r : ℚ) (τ : ℂ) :
    ‖qPow r τ‖ = Real.exp (-2 * Real.pi * (r : ℝ) * τ.im) := by
  rw [qPow_def, Complex.norm_exp]
  congr 1
  have hr : ((r : ℚ) : ℂ) = ((r : ℝ) : ℂ) := by norm_cast
  rw [hr]
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- Inside the upper half-plane, any positive rational power of the nome satisfies `‖qPow r τ‖ < 1`.
-/
lemma norm_qPow_lt_one {r : ℚ} (hr : 0 < r) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖qPow r τ‖ < 1 := by
  rw [norm_qPow, Real.exp_lt_one_iff]
  have hr' : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have h1 : (0 : ℝ) < 2 * Real.pi * (r : ℝ) * τ.im :=
    mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hr') hτ
  linarith

/-- For `τ` in the upper half-plane, `‖qPow 1 τ‖ < 1`. -/
lemma norm_qPow_one_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖qPow 1 τ‖ < 1 :=
  norm_qPow_lt_one zero_lt_one hτ

end Nome

/-! ### Euler function, Ramanujan theta functions, and Rogers–Ramanujan functions -/

section QFunctions

/-- Euler's infinite product $E(q) := (q; q)_\infty$. -/
noncomputable def eulerE (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q

/-- Unfolding lemma for `eulerE`. -/
lemma eulerE_def (q : ℂ) : eulerE q = TauCeti.qPochhammerInf q q := rfl

/-- Nonvanishing of `eulerE q` for `‖q‖ < 1`. -/
lemma eulerE_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : eulerE q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

/-- Nonvanishing of `eulerE (q ^ k)` for `‖q‖ < 1` and `k ≥ 1`. -/
lemma eulerE_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    eulerE (q ^ k) ≠ 0 := by
  refine eulerE_ne_zero ?_
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)

/-- Nonvanishing of `eulerE (qPow r τ)` for `r > 0` and `Im τ > 0`. -/
lemma eulerE_qPow_ne_zero {r : ℚ} (hr : 0 < r) {τ : ℂ} (hτ : 0 < τ.im) :
    eulerE (qPow r τ) ≠ 0 :=
  eulerE_ne_zero (norm_qPow_lt_one hr hτ)

/-- Infinite-product representation `eulerE q = ∏' n, (1 - q ^ (n + 1))` for `‖q‖ < 1`. -/
lemma eulerE_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  have h := TauCeti.tprod_one_sub_pow_mul_eq hq 1
  simpa only [mul_one, eulerE_def, TauCeti.qPochhammerInf_def] using h.symm

/-- Bridge between Dedekind's $\eta(\tau)$ and `qPow`/`eulerE`:
$\eta(\tau) = q^{1/24} E(q)$ for $\mathrm{Im} \tau > 0$. -/
theorem eta_eq_qPow_mul_eulerE {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ = qPow (1 / 24) τ * eulerE (qPow 1 τ) := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod τ, eulerE_eq_tprod (norm_qPow_one_lt_one hτ)]
  congr 1
  · rw [qPow_def]; congr 1; push_cast; ring
  · refine tprod_congr fun n ↦ ?_
    rw [qPow_def]; congr 3; push_cast; ring

/-- Scaled Dedekind eta product formula:
$\eta(c \tau) = q^{c/24} E(q^c)$ for rational $c > 0$ and $\mathrm{Im} \tau > 0$. -/
theorem eta_mul_eq_qPow_mul_eulerE {c : ℚ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((c : ℂ) * τ) = qPow (c / 24) τ * eulerE (qPow c τ) := by
  have hc_im : 0 < ((c : ℂ) * τ).im := by
    have hcR : ((c : ℚ) : ℂ) = ((c : ℝ) : ℂ) := by norm_cast
    rw [hcR, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (Rat.cast_pos.mpr hc) hτ
  rw [eta_eq_qPow_mul_eulerE hc_im, qPow_mul_tau, qPow_mul_tau, mul_one,
    show c * (1 / 24 : ℚ) = c / 24 by ring]

/-- Nonvanishing of `ModularForm.eta τ` on the upper half-plane. -/
lemma eta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : ModularForm.eta τ ≠ 0 := by
  rw [eta_eq_qPow_mul_eulerE hτ]
  exact mul_ne_zero (qPow_ne_zero _ τ) (eulerE_qPow_ne_zero zero_lt_one hτ)

/-- Nonvanishing of `ModularForm.eta (c * τ)` for rational $c > 0$ and $\mathrm{Im} \tau > 0$.
-/
lemma eta_mul_ne_zero_of_im_pos {c : ℚ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((c : ℂ) * τ) ≠ 0 := by
  rw [eta_mul_eq_qPow_mul_eulerE hc hτ]
  exact mul_ne_zero (qPow_ne_zero _ τ) (eulerE_qPow_ne_zero hc hτ)

/-- Ramanujan's theta function $\phi(q) := \sum_{n=-\infty}^\infty q^{n^2}$. -/
noncomputable def ramanujanPhi (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n.natAbs ^ 2)

/-- Unfolding lemma for `ramanujanPhi`. -/
lemma ramanujanPhi_def (q : ℂ) : ramanujanPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) := rfl

/-- Expression of `ramanujanPhi` using integer exponents `q ^ (n ^ 2)`. -/
lemma ramanujanPhi_eq_tsum_zpow (q : ℂ) : ramanujanPhi q = ∑' n : ℤ, q ^ (n ^ 2) := by
  rw [ramanujanPhi_def]
  refine tsum_congr fun n ↦ ?_
  rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq]

/-- Ramanujan's theta function $\psi(q) := \sum_{n=0}^\infty q^{n(n+1)/2}$. -/
noncomputable def ramanujanPsi (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2)

/-- Unfolding lemma for `ramanujanPsi`. -/
lemma ramanujanPsi_def (q : ℂ) : ramanujanPsi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := rfl

/-- The first Rogers–Ramanujan function $G(q) := 1 / (q, q^4; q^5)_\infty$. -/
noncomputable def rogersG (q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹

/-- Unfolding lemma for `rogersG`. -/
lemma rogersG_def (q : ℂ) :
    rogersG q = (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := rfl

/-- The second Rogers–Ramanujan function $H(q) := 1 / (q^2, q^3; q^5)_\infty$. -/
noncomputable def rogersH (q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹

/-- Unfolding lemma for `rogersH`. -/
lemma rogersH_def (q : ℂ) :
    rogersH q =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := rfl

/-- Nonvanishing of `rogersG q` for `‖q‖ < 1`. -/
lemma rogersG_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : rogersG q ≠ 0 := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [rogersG_def]
  exact inv_ne_zero (mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq4))

/-- Nonvanishing of `rogersH q` for `‖q‖ < 1`. -/
lemma rogersH_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : rogersH q ≠ 0 := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [rogersH_def]
  exact inv_ne_zero (mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq2)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq3))

end QFunctions

/-! ### Universal Chiral Partition Functions and Interaction Matrices -/

section UCPFDefs

/-- Quadratic-linear exponent $\frac{1}{2} \mathbf{N}^{\mathsf{T}} \mathbf{G} \mathbf{N}
- \mathbf{a} \cdot \mathbf{N}$ in the universal chiral partition function. -/
def ucpfExponent {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (a : Fin m → ℚ)
    (N : Fin m → ℕ) : ℚ :=
  (1 / 2 : ℚ) * (∑ i : Fin m, ∑ j : Fin m, (N i : ℚ) * G i j * (N j : ℚ)) -
    ∑ i : Fin m, a i * (N i : ℚ)

/-- Unfolding lemma for `ucpfExponent`. -/
lemma ucpfExponent_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (a : Fin m → ℚ)
    (N : Fin m → ℕ) :
    ucpfExponent G a N =
      (1 / 2 : ℚ) * (∑ i : Fin m, ∑ j : Fin m, (N i : ℚ) * G i j * (N j : ℚ)) -
        ∑ i : Fin m, a i * (N i : ℚ) := rfl

/-- Universal Chiral Partition Function $\mathrm{UCPF}(\mathbf{G}; \mathbf{a})$ with
prefactor $q^\delta$ evaluated at $\tau \in \mathbb{C}$. -/
noncomputable def ucpf {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (a : Fin m → ℚ)
    (δ : ℚ) (τ : ℂ) : ℂ :=
  qPow δ τ * ∑' N : Fin m → ℕ,
    qPow (ucpfExponent G a N) τ /
      ∏ i : Fin m, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i)

/-- Unfolding lemma for `ucpf`. -/
lemma ucpf_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (a : Fin m → ℚ)
    (δ : ℚ) (τ : ℂ) :
    ucpf G a δ τ =
      qPow δ τ * ∑' N : Fin m → ℕ,
        qPow (ucpfExponent G a N) τ /
          ∏ i : Fin m, TauCeti.qPochhammer (qPow 1 τ) (qPow 1 τ) (N i) := rfl

/-- The $1 \times 1$ statistical interaction matrix $\mathbf{G}_2 = \frac{1}{2}(2)$ for
$\mathrm{PF}_2(\mathfrak{sl}_2)$. -/
def matrixG2 : Matrix (Fin 1) (Fin 1) ℚ :=
  (1 / 2 : ℚ) • !![2]

/-- The $3 \times 3$ statistical interaction matrix $\mathbf{G}_3$ for
$\mathrm{PF}_2(\mathfrak{sl}_3)$ (`\eqref{eq:G3-def}`). -/
def matrixG3 : Matrix (Fin 3) (Fin 3) ℚ :=
  (1 / 2 : ℚ) • !![2, 1, 1; 1, 2, 1; 1, 1, 2]

/-- The $6 \times 6$ statistical interaction matrix $\mathbf{G}_4$ for
$\mathrm{PF}_2(\mathfrak{sl}_4)$ (`\eqref{eq:G4-def}`). -/
def matrixG4 : Matrix (Fin 6) (Fin 6) ℚ :=
  (1 / 2 : ℚ) • !![
    2, 1, 1, 0, 1, 1;
    1, 2, 1, 1, 0, 1;
    1, 1, 2, 1, 1, 2;
    0, 1, 1, 2, 1, 1;
    1, 0, 1, 1, 2, 1;
    1, 1, 2, 1, 1, 2]

/-- Explicit natural-number quadratic form $\mathbf{N}^{\mathsf{T}} \mathbf{G}_3 \mathbf{N}$ for
$N = (N_1, N_2, N_3)$. -/
def quadFormG3 (N₁ N₂ N₃ : ℕ) : ℕ :=
  N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₁ * N₂ + N₁ * N₃ + N₂ * N₃

/-- Unfolding lemma for `quadFormG3`. -/
lemma quadFormG3_def (N₁ N₂ N₃ : ℕ) :
    quadFormG3 N₁ N₂ N₃ = N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₁ * N₂ + N₁ * N₃ + N₂ * N₃ := rfl

/-- Explicit natural-number quadratic form $\mathbf{N}^{\mathsf{T}} \mathbf{G}_4 \mathbf{N}$ for
$N = (N_1, N_2, N_3, N_4, N_5, N_6)$. -/
def quadFormG4 (N₁ N₂ N₃ N₄ N₅ N₆ : ℕ) : ℕ :=
  N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₄ ^ 2 + N₅ ^ 2 + N₆ ^ 2 +
    N₁ * N₂ + N₁ * N₃ + N₁ * N₅ + N₁ * N₆ +
    N₂ * N₃ + N₂ * N₄ + N₂ * N₆ +
    N₃ * N₄ + N₃ * N₅ + 2 * N₃ * N₆ +
    N₄ * N₅ + N₄ * N₆ + N₅ * N₆

/-- Unfolding lemma for `quadFormG4`. -/
lemma quadFormG4_def (N₁ N₂ N₃ N₄ N₅ N₆ : ℕ) :
    quadFormG4 N₁ N₂ N₃ N₄ N₅ N₆ =
      N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 + N₄ ^ 2 + N₅ ^ 2 + N₆ ^ 2 +
        N₁ * N₂ + N₁ * N₃ + N₁ * N₅ + N₁ * N₆ +
        N₂ * N₃ + N₂ * N₄ + N₂ * N₆ +
        N₃ * N₄ + N₃ * N₅ + 2 * N₃ * N₆ +
        N₄ * N₅ + N₄ * N₆ + N₅ * N₆ := rfl

/-- Matrix quadratic form evaluation for `matrixG2`. -/
lemma sum_matrixG2_eq (N : Fin 1 → ℕ) :
    (∑ i : Fin 1, ∑ j : Fin 1, (N i : ℚ) * matrixG2 i j * (N j : ℚ)) = (N 0 : ℚ) ^ 2 := by
  simp [matrixG2]; ring

/-- Matrix quadratic form evaluation for `matrixG3` equals `quadFormG3`. -/
lemma sum_matrixG3_eq (N : Fin 3 → ℕ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (N i : ℚ) * matrixG3 i j * (N j : ℚ)) =
      (quadFormG3 (N 0) (N 1) (N 2) : ℚ) := by
  simp [matrixG3, quadFormG3, Fin.sum_univ_three]; ring

/-- Matrix quadratic form evaluation for `matrixG4` equals `quadFormG4`. -/
lemma sum_matrixG4_eq (N : Fin 6 → ℕ) :
    (∑ i : Fin 6, ∑ j : Fin 6, (N i : ℚ) * matrixG4 i j * (N j : ℚ)) =
      (quadFormG4 (N 0) (N 1) (N 2) (N 3) (N 4) (N 5) : ℚ) := by
  simp [matrixG4, quadFormG4, Fin.sum_univ_six]; ring

end UCPFDefs

/-! ### Explicit Parafermionic Character Expressions (Sections 2.2–2.4) -/

section ParafermionCharacters

/-- Character $b^{20}_{20}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_2)$ (Section 2.2). -/
noncomputable def bSl2_20_20 (τ : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    ((ModularForm.eta (2 * τ))⁻¹ * (ModularForm.eta (τ / 2))⁻¹ * (ModularForm.eta τ) ^ 2 +
      (ModularForm.eta τ)⁻¹ * ModularForm.eta (τ / 2))

/-- Unfolding lemma for `bSl2_20_20`. -/
lemma bSl2_20_20_def (τ : ℂ) :
    bSl2_20_20 τ =
      (1 / 2 : ℂ) *
        ((ModularForm.eta (2 * τ))⁻¹ * (ModularForm.eta (τ / 2))⁻¹ * (ModularForm.eta τ) ^ 2 +
          (ModularForm.eta τ)⁻¹ * ModularForm.eta (τ / 2)) := rfl

/-- Character $b^{20}_{02}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_2)$ (Section 2.2). -/
noncomputable def bSl2_20_02 (τ : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    ((ModularForm.eta (2 * τ))⁻¹ * (ModularForm.eta (τ / 2))⁻¹ * (ModularForm.eta τ) ^ 2 -
      (ModularForm.eta τ)⁻¹ * ModularForm.eta (τ / 2))

/-- Unfolding lemma for `bSl2_20_02`. -/
lemma bSl2_20_02_def (τ : ℂ) :
    bSl2_20_02 τ =
      (1 / 2 : ℂ) *
        ((ModularForm.eta (2 * τ))⁻¹ * (ModularForm.eta (τ / 2))⁻¹ * (ModularForm.eta τ) ^ 2 -
          (ModularForm.eta τ)⁻¹ * ModularForm.eta (τ / 2)) := rfl

/-- Character $b^{11}_{11}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_2)$ (Section 2.2). -/
noncomputable def bSl2_11_11 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ)⁻¹ * ModularForm.eta (2 * τ)

/-- Unfolding lemma for `bSl2_11_11`. -/
lemma bSl2_11_11_def (τ : ℂ) :
    bSl2_11_11 τ = (ModularForm.eta τ)⁻¹ * ModularForm.eta (2 * τ) := rfl

/-- Sum identity
$b^{20}_{20}(\tau) + b^{20}_{02}(\tau) = \eta(2\tau)^{-1}\eta(\tau/2)^{-1}\eta(\tau)^2$. -/
lemma bSl2_20_20_add_02 (τ : ℂ) :
    bSl2_20_20 τ + bSl2_20_02 τ =
      (ModularForm.eta (2 * τ))⁻¹ * (ModularForm.eta (τ / 2))⁻¹ * (ModularForm.eta τ) ^ 2 := by
  rw [bSl2_20_20_def, bSl2_20_02_def]; ring

/-- Character $b^{200}_{200}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_3)$
(`\eqref{eq:b200200}`). -/
noncomputable def bSl3_200_200 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (1 / 30) τ *
    (TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow (1 / 2) τ) *
      (TauCeti.qPochhammerInf (qPow 1 τ) (qPow (5 / 2) τ) *
        TauCeti.qPochhammerInf (qPow (3 / 2) τ) (qPow (5 / 2) τ) *
        TauCeti.qPochhammerInf (qPow (5 / 2) τ) (qPow (5 / 2) τ)) +
      qPow (1 / 2) τ * TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
        (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 10 τ) *
          TauCeti.qPochhammerInf (qPow 8 τ) (qPow 10 τ) *
          TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ)))

/-- Unfolding lemma for `bSl3_200_200`. -/
lemma bSl3_200_200_def (τ : ℂ) :
    bSl3_200_200 τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (1 / 30) τ *
        (TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow (1 / 2) τ) *
          (TauCeti.qPochhammerInf (qPow 1 τ) (qPow (5 / 2) τ) *
            TauCeti.qPochhammerInf (qPow (3 / 2) τ) (qPow (5 / 2) τ) *
            TauCeti.qPochhammerInf (qPow (5 / 2) τ) (qPow (5 / 2) τ)) +
          qPow (1 / 2) τ * TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
            (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 10 τ) *
              TauCeti.qPochhammerInf (qPow 8 τ) (qPow 10 τ) *
              TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ))) := rfl

/-- Character $b^{200}_{011}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_3)$
(`\eqref{eq:b200011}`). -/
noncomputable def bSl3_200_011 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (8 / 15) τ *
    TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
    (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 10 τ) *
      TauCeti.qPochhammerInf (qPow 8 τ) (qPow 10 τ) *
      TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ))

/-- Unfolding lemma for `bSl3_200_011`. -/
lemma bSl3_200_011_def (τ : ℂ) :
    bSl3_200_011 τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (8 / 15) τ *
        TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
        (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 10 τ) *
          TauCeti.qPochhammerInf (qPow 8 τ) (qPow 10 τ) *
          TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ)) := rfl

/-- Character $b^{110}_{110}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_3)$
(`\eqref{eq:b110110}`). -/
noncomputable def bSl3_110_110 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 15) τ *
    TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
    (TauCeti.qPochhammerInf (qPow 4 τ) (qPow 10 τ) *
      TauCeti.qPochhammerInf (qPow 6 τ) (qPow 10 τ) *
      TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ))

/-- Unfolding lemma for `bSl3_110_110`. -/
lemma bSl3_110_110_def (τ : ℂ) :
    bSl3_110_110 τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 15) τ *
        TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
        (TauCeti.qPochhammerInf (qPow 4 τ) (qPow 10 τ) *
          TauCeti.qPochhammerInf (qPow 6 τ) (qPow 10 τ) *
          TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ)) := rfl

/-- Character $b^{110}_{002}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_3)$
(`\eqref{eq:b110002}`). -/
noncomputable def bSl3_110_002 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 15) τ *
    (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
      (TauCeti.qPochhammerInf (qPow 4 τ) (qPow 10 τ) *
        TauCeti.qPochhammerInf (qPow 6 τ) (qPow 10 τ) *
        TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ)) -
      TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow (1 / 2) τ) *
        (TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow (5 / 2) τ) *
          TauCeti.qPochhammerInf (qPow 2 τ) (qPow (5 / 2) τ) *
          TauCeti.qPochhammerInf (qPow (5 / 2) τ) (qPow (5 / 2) τ)))

/-- Unfolding lemma for `bSl3_110_002`. -/
lemma bSl3_110_002_def (τ : ℂ) :
    bSl3_110_002 τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 15) τ *
        (TauCeti.qPochhammerInf (qPow 2 τ) (qPow 2 τ) *
          (TauCeti.qPochhammerInf (qPow 4 τ) (qPow 10 τ) *
            TauCeti.qPochhammerInf (qPow 6 τ) (qPow 10 τ) *
            TauCeti.qPochhammerInf (qPow 10 τ) (qPow 10 τ)) -
          TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow (1 / 2) τ) *
            (TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow (5 / 2) τ) *
              TauCeti.qPochhammerInf (qPow 2 τ) (qPow (5 / 2) τ) *
              TauCeti.qPochhammerInf (qPow (5 / 2) τ) (qPow (5 / 2) τ))) := rfl

/-- Sum expression $b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau)$ for
$\mathrm{PF}_2(\mathfrak{sl}_4)$ (Theorem `\ref{th:sl4strfun}`). -/
noncomputable def bSl4_2000_sum (τ : ℂ) : ℂ :=
  (ModularForm.eta (4 * τ)) ^ 4 * (ModularForm.eta (6 * τ)) ^ 8 /
      (ModularForm.eta τ * (ModularForm.eta (2 * τ)) ^ 4 * (ModularForm.eta (3 * τ)) ^ 3 *
        (ModularForm.eta (12 * τ)) ^ 4) +
    (ModularForm.eta (2 * τ)) ^ 8 * ModularForm.eta (3 * τ) * (ModularForm.eta (12 * τ)) ^ 4 /
      ((ModularForm.eta τ) ^ 5 * (ModularForm.eta (4 * τ)) ^ 4 * (ModularForm.eta (6 * τ)) ^ 4)

/-- Unfolding lemma for `bSl4_2000_sum`. -/
lemma bSl4_2000_sum_def (τ : ℂ) :
    bSl4_2000_sum τ =
      (ModularForm.eta (4 * τ)) ^ 4 * (ModularForm.eta (6 * τ)) ^ 8 /
          (ModularForm.eta τ * (ModularForm.eta (2 * τ)) ^ 4 * (ModularForm.eta (3 * τ)) ^ 3 *
            (ModularForm.eta (12 * τ)) ^ 4) +
        (ModularForm.eta (2 * τ)) ^ 8 * ModularForm.eta (3 * τ) * (ModularForm.eta (12 * τ)) ^ 4 /
          ((ModularForm.eta τ) ^ 5 * (ModularForm.eta (4 * τ)) ^ 4 *
            (ModularForm.eta (6 * τ)) ^ 4) := rfl

/-- Difference expression $b^{2000}_{2000}(\tau) - b^{2000}_{0020}(\tau)$ for
$\mathrm{PF}_2(\mathfrak{sl}_4)$ (Theorem `\ref{th:sl4strfun}`). -/
noncomputable def bSl4_2000_diff (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ 2 / (ModularForm.eta (2 * τ)) ^ 2

/-- Unfolding lemma for `bSl4_2000_diff`. -/
lemma bSl4_2000_diff_def (τ : ℂ) :
    bSl4_2000_diff τ = (ModularForm.eta τ) ^ 2 / (ModularForm.eta (2 * τ)) ^ 2 := rfl

/-- Character $b^{2000}_{2000}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
noncomputable def bSl4_2000_2000 (τ : ℂ) : ℂ :=
  (bSl4_2000_sum τ + bSl4_2000_diff τ) / 2

/-- Unfolding lemma for `bSl4_2000_2000`. -/
lemma bSl4_2000_2000_def (τ : ℂ) :
    bSl4_2000_2000 τ = (bSl4_2000_sum τ + bSl4_2000_diff τ) / 2 := rfl

/-- Character $b^{2000}_{0020}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
noncomputable def bSl4_2000_0020 (τ : ℂ) : ℂ :=
  (bSl4_2000_sum τ - bSl4_2000_diff τ) / 2

/-- Unfolding lemma for `bSl4_2000_0020`. -/
lemma bSl4_2000_0020_def (τ : ℂ) :
    bSl4_2000_0020 τ = (bSl4_2000_sum τ - bSl4_2000_diff τ) / 2 := rfl

/-- Character $b^{2000}_{0101}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
noncomputable def bSl4_2000_0101 (τ : ℂ) : ℂ :=
  (ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (6 * τ)) ^ 2 /
    ((ModularForm.eta τ) ^ 3 * ModularForm.eta (3 * τ))

/-- Unfolding lemma for `bSl4_2000_0101`. -/
lemma bSl4_2000_0101_def (τ : ℂ) :
    bSl4_2000_0101 τ =
      (ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (6 * τ)) ^ 2 /
        ((ModularForm.eta τ) ^ 3 * ModularForm.eta (3 * τ)) := rfl

/-- Character $b^{0101}_{2000}(\tau) = b^{0101}_{0020}(\tau)$ of
$\mathrm{PF}_2(\mathfrak{sl}_4)$ (printed with subscript $0002$ in `arXiv:2403.03464v2`; see
`README.md` under `## Formalization Notes`). -/
noncomputable def bSl4_0101_2000 (τ : ℂ) : ℂ :=
  3 * (ModularForm.eta (6 * τ)) ^ 3 / ((ModularForm.eta τ) ^ 2 * ModularForm.eta (2 * τ))

/-- Unfolding lemma for `bSl4_0101_2000`. -/
lemma bSl4_0101_2000_def (τ : ℂ) :
    bSl4_0101_2000 τ =
      3 * (ModularForm.eta (6 * τ)) ^ 3 /
        ((ModularForm.eta τ) ^ 2 * ModularForm.eta (2 * τ)) := rfl

/-- Character $b^{0101}_{0101}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
noncomputable def bSl4_0101_0101 (τ : ℂ) : ℂ :=
  (ModularForm.eta (2 * τ)) ^ 3 * (ModularForm.eta (3 * τ)) ^ 2 /
    ((ModularForm.eta τ) ^ 4 * ModularForm.eta (6 * τ))

/-- Unfolding lemma for `bSl4_0101_0101`. -/
lemma bSl4_0101_0101_def (τ : ℂ) :
    bSl4_0101_0101 τ =
      (ModularForm.eta (2 * τ)) ^ 3 * (ModularForm.eta (3 * τ)) ^ 2 /
        ((ModularForm.eta τ) ^ 4 * ModularForm.eta (6 * τ)) := rfl

/-- Character $b^{1100}_{1100}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
noncomputable def bSl4_1100_1100 (τ : ℂ) : ℂ :=
  (ModularForm.eta (4 * τ)) ^ 5 / ((ModularForm.eta τ) ^ 3 * (ModularForm.eta (8 * τ)) ^ 2)

/-- Unfolding lemma for `bSl4_1100_1100`. -/
lemma bSl4_1100_1100_def (τ : ℂ) :
    bSl4_1100_1100 τ =
      (ModularForm.eta (4 * τ)) ^ 5 /
        ((ModularForm.eta τ) ^ 3 * (ModularForm.eta (8 * τ)) ^ 2) := rfl

/-- Character $b^{1100}_{0011}(\tau)$ of $\mathrm{PF}_2(\mathfrak{sl}_4)$. -/
noncomputable def bSl4_1100_0011 (τ : ℂ) : ℂ :=
  2 * (ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (8 * τ)) ^ 2 /
    ((ModularForm.eta τ) ^ 3 * ModularForm.eta (4 * τ))

/-- Unfolding lemma for `bSl4_1100_0011`. -/
lemma bSl4_1100_0011_def (τ : ℂ) :
    bSl4_1100_0011 τ =
      2 * (ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (8 * τ)) ^ 2 /
        ((ModularForm.eta τ) ^ 3 * ModularForm.eta (4 * τ)) := rfl

/-- Sum relation `bSl4_2000_2000 τ + bSl4_2000_0020 τ = bSl4_2000_sum τ`. -/
lemma bSl4_2000_2000_add_0020 (τ : ℂ) :
    bSl4_2000_2000 τ + bSl4_2000_0020 τ = bSl4_2000_sum τ := by
  rw [bSl4_2000_2000_def, bSl4_2000_0020_def]; ring

/-- Difference relation `bSl4_2000_2000 τ - bSl4_2000_0020 τ = bSl4_2000_diff τ`. -/
lemma bSl4_2000_2000_sub_0020 (τ : ℂ) :
    bSl4_2000_2000 τ - bSl4_2000_0020 τ = bSl4_2000_diff τ := by
  rw [bSl4_2000_2000_def, bSl4_2000_0020_def]; ring

/-- Nonvanishing of `bSl4_2000_0101 τ` on the upper half-plane. -/
lemma bSl4_2000_0101_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : bSl4_2000_0101 τ ≠ 0 := by
  rw [bSl4_2000_0101_def]
  have h1 : ModularForm.eta τ ≠ 0 := eta_ne_zero_of_im_pos hτ
  have h2 : ModularForm.eta (2 * τ) ≠ 0 := by
    simpa using eta_mul_ne_zero_of_im_pos (c := 2) (by norm_num) hτ
  have h3 : ModularForm.eta (3 * τ) ≠ 0 := by
    simpa using eta_mul_ne_zero_of_im_pos (c := 3) (by norm_num) hτ
  have h6 : ModularForm.eta (6 * τ) ≠ 0 := by
    simpa using eta_mul_ne_zero_of_im_pos (c := 6) (by norm_num) hτ
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h6))
    (mul_ne_zero (pow_ne_zero 3 h1) h3)

end ParafermionCharacters

/-! ### Lattice Orbifold Characters (Section 4) -/

section LatticeOrbifoldCharacters

/-- Character $\chi_0(\tau)$ of the $A_1 / \sqrt{2}$ lattice CFT (Section 4.1). -/
noncomputable def chiA1_0 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ)⁻¹ * ∑' n : ℤ, qPow ((n : ℚ) ^ 2 / 2) τ

/-- Unfolding lemma for `chiA1_0`. -/
lemma chiA1_0_def (τ : ℂ) :
    chiA1_0 τ = (ModularForm.eta τ)⁻¹ * ∑' n : ℤ, qPow ((n : ℚ) ^ 2 / 2) τ := rfl

/-- Character $\chi_1(\tau)$ of the $A_1 / \sqrt{2}$ lattice CFT (Section 4.1). -/
noncomputable def chiA1_1 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ)⁻¹ * ∑' n : ℤ, qPow (((n : ℚ) + 1 / 2) ^ 2 / 2) τ

/-- Unfolding lemma for `chiA1_1`. -/
lemma chiA1_1_def (τ : ℂ) :
    chiA1_1 τ = (ModularForm.eta τ)⁻¹ * ∑' n : ℤ, qPow (((n : ℚ) + 1 / 2) ^ 2 / 2) τ := rfl

/-- Untwisted lattice orbifold character $\chi_{\gamma_0}(\tau)$ for $A_2 / \sqrt{2}$
(Section 4.2). -/
noncomputable def chiA2_gamma0 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) *
    ∑' p : ℤ × ℤ, qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ

/-- Unfolding lemma for `chiA2_gamma0`. -/
lemma chiA2_gamma0_def (τ : ℂ) :
    chiA2_gamma0 τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) *
        ∑' p : ℤ × ℤ,
          qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ := rfl

/-- Untwisted shifted lattice orbifold character $\chi_{\gamma_1}(\tau) = \chi_{\gamma_2}(\tau)$
for $A_2 / \sqrt{2}$ (Section 4.2). -/
noncomputable def chiA2_gamma1 (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 3) τ *
    ∑' p : ℤ × ℤ,
      qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2) τ

/-- Unfolding lemma for `chiA2_gamma1`. -/
lemma chiA2_gamma1_def (τ : ℂ) :
    chiA2_gamma1 τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 3) τ *
        ∑' p : ℤ × ℤ,
          qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2)
            τ := rfl

/-- Untwisted orbifold twisted-sector character $\chi_{\mathrm{orb}}(\tau)$ for
$A_2 / \sqrt{2}$ (Section 4.2). -/
noncomputable def chiA2_orb (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ 2 * (ModularForm.eta (τ / 2)) ^ (-2 : ℤ)

/-- Unfolding lemma for `chiA2_orb`. -/
lemma chiA2_orb_def (τ : ℂ) :
    chiA2_orb τ = (ModularForm.eta τ) ^ 2 * (ModularForm.eta (τ / 2)) ^ (-2 : ℤ) := rfl

/-- Twist-inserted character $\chi_{\gamma_0}^T(\tau)$ for $A_2 / \sqrt{2}$
(`\eqref{eq:chi-gamma-0-T}`). -/
noncomputable def chiA2_gamma0_T (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) *
    ∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
      qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ

/-- Unfolding lemma for `chiA2_gamma0_T`. -/
lemma chiA2_gamma0_T_def (τ : ℂ) :
    chiA2_gamma0_T τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) *
        ∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
          qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ)) / 2) τ := rfl

/-- Twist-inserted shifted character $\chi_{\gamma_1}^T(\tau) = \chi_{\gamma_2}^T(\tau)$ for
$A_2 / \sqrt{2}$ (`\eqref{eq:chi-gamma-1-T}`). -/
noncomputable def chiA2_gamma1_T (τ : ℂ) : ℂ :=
  (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 3) τ *
    ∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
      qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2) τ

/-- Unfolding lemma for `chiA2_gamma1_T`. -/
lemma chiA2_gamma1_T_def (τ : ℂ) :
    chiA2_gamma1_T τ =
      (ModularForm.eta τ) ^ (-2 : ℤ) * qPow (2 / 3) τ *
        ∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
          qPow (((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2 - (p.1 : ℚ) * (p.2 : ℚ) + 2 * (p.1 : ℚ)) / 2)
            τ := rfl

/-- Twist-inserted orbifold character $\chi_{\mathrm{orb}}^T(\tau)$ for $A_2 / \sqrt{2}$
(Section 4.2). -/
noncomputable def chiA2_orb_T (τ : ℂ) : ℂ :=
  (ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (τ / 2)) ^ 2 * (ModularForm.eta τ) ^ (-4 : ℤ)

/-- Unfolding lemma for `chiA2_orb_T`. -/
lemma chiA2_orb_T_def (τ : ℂ) :
    chiA2_orb_T τ =
      (ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (τ / 2)) ^ 2 *
        (ModularForm.eta τ) ^ (-4 : ℤ) := rfl

end LatticeOrbifoldCharacters

end Papers.arxiv_2403_03464
