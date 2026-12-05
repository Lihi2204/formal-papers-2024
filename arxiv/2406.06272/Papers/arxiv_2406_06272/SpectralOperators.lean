module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06272.FourierSpectral
public import Papers.arxiv_2406_06272.PhiFunctions

/-!
# Fourier-Space Spectral ETD Operators and Summation-by-Parts Identities

Formalizes the Fourier-space linear operators $e^{-\tau L_\kappa}$, $G_h$, $G^{(1)}_h$,
$G^{(2)}_h$, $G^{(0)}_h$, $G^{(3)}_h$, $G^{(4)}_h$, and $G^{(5)}_h$, their commutativity with
$\Delta_h$, and their Parseval summation-by-parts identities from Section 2.3 of Xiao Li,
Zhonghua Qiao, Cheng Wang, and Nan Zheng, *Global-in-time energy stability analysis for the
exponential time differencing Runge--Kutta scheme for the phase field crystal equation*
(`arXiv:2406.06272`).

## Main declarations

* `Papers.arxiv_2406_06272.spectralOp3D`, `Papers.arxiv_2406_06272.expNegTauLKappa`,
  `Papers.arxiv_2406_06272.opGh`, `Papers.arxiv_2406_06272.opGh1`,
  `Papers.arxiv_2406_06272.opGh2`, `Papers.arxiv_2406_06272.opGh0`,
  `Papers.arxiv_2406_06272.opGh3`, `Papers.arxiv_2406_06272.opGh4`,
  `Papers.arxiv_2406_06272.opGh5`: spectral multiplier operators for the ETDRK2 scheme.
* `Papers.arxiv_2406_06272.dft3D_spectralOp3D`, `Papers.arxiv_2406_06272.spectralOp3D_comp`,
  `Papers.arxiv_2406_06272.lapH_spectralOp3D`, `Papers.arxiv_2406_06272.innerH_spectralOp3D`,
  `Papers.arxiv_2406_06272.norm2H_sq_spectralOp3D`,
  `Papers.arxiv_2406_06272.innerH_opGh_eq`, `Papers.arxiv_2406_06272.innerH_opGh1_eq`,
  `Papers.arxiv_2406_06272.innerH_opGh1_eq_gh3`: Fourier diagonalization, commutativity, and
  summation-by-parts identities.

## Source correspondence

* `draft1.tex` (Section 2.3):
  * Equations (2.11)–(2.19): `opGh`, `opGh1`, `opGh2`, `opGh0`, `opGh3`, `opGh4`, `opGh5`,
    `innerH_opGh_eq`, `innerH_opGh1_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2406_06272

section SpectralOperators

/-- Real Fourier multiplier operator on $\mathcal{C}_{\mathrm{per}}$ with symbol `m`. -/
noncomputable def spectralOp3D (N : ℕ) [NeZero N] (m : GridIdx N → ℝ) (f : GridFun N) :
    GridFun N :=
  fun p ↦ (idft3D N (fun k ↦ (m k : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k) p).re

/-- Exact semigroup operator $e^{-\tau L_\kappa}$ in Fourier space. -/
noncomputable def expNegTauLKappa (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦ phi0 (τ * stabEig3D L κ N k)

/-- Fourier operator $G_h = \phi_1(\tau L_\kappa)$. -/
noncomputable def opGh (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦ phi1 (τ * stabEig3D L κ N k)

/-- Fourier operator $G^{(1)}_h = \phi_2(\tau L_\kappa)$. -/
noncomputable def opGh1 (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦ phi2 (τ * stabEig3D L κ N k)

/-- Fourier operator $G^{(2)}_h = \phi_1(\tau L_\kappa)^{-1} \phi_2(\tau L_\kappa)$. -/
noncomputable def opGh2 (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦ phiRatio21 (τ * stabEig3D L κ N k)

/-- Square-root operator $G^{(0)}_h = (G_h)^{1/2}$. -/
noncomputable def opGh0 (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦ Real.sqrt (phi1 (τ * stabEig3D L κ N k))

/-- Square-root operator $G^{(3)}_h = (G^{(1)}_h)^{1/2}$. -/
noncomputable def opGh3 (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦ Real.sqrt (phi2 (τ * stabEig3D L κ N k))

/-- Square-root operator $G^{(4)}_h = (G^{(2)}_h)^{1/2}$. -/
noncomputable def opGh4 (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦ Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k))

/-- Diffusion operator $G^{(5)}_h$ defined in Equation (2.19) with symbol
$\left(\frac{1 - e^{-\tau \Lambda_{\ell,m,n}}}{\tau}\right)^{1/2} \lambda_{\ell,m,n}$. -/
noncomputable def opGh5 (L κ τ : ℝ) (N : ℕ) [NeZero N] : GridFun N → GridFun N :=
  spectralOp3D N fun k ↦
    Real.sqrt ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k

lemma expNegTauLKappa_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    expNegTauLKappa L κ τ N = spectralOp3D N fun k ↦ phi0 (τ * stabEig3D L κ N k) := rfl

lemma opGh_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    opGh L κ τ N = spectralOp3D N fun k ↦ phi1 (τ * stabEig3D L κ N k) := rfl

lemma opGh1_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    opGh1 L κ τ N = spectralOp3D N fun k ↦ phi2 (τ * stabEig3D L κ N k) := rfl

lemma opGh2_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    opGh2 L κ τ N = spectralOp3D N fun k ↦ phiRatio21 (τ * stabEig3D L κ N k) := rfl

lemma opGh0_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    opGh0 L κ τ N = spectralOp3D N fun k ↦ Real.sqrt (phi1 (τ * stabEig3D L κ N k)) := rfl

lemma opGh3_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    opGh3 L κ τ N = spectralOp3D N fun k ↦ Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := rfl

lemma opGh4_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    opGh4 L κ τ N = spectralOp3D N fun k ↦ Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k)) := rfl

lemma opGh5_def (L κ τ : ℝ) (N : ℕ) [NeZero N] :
    opGh5 L κ τ N = spectralOp3D N fun k ↦
      Real.sqrt ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k := rfl

variable {N : ℕ} [NeZero N]

/-- For any even real multiplier (`m (-k) = m k`) and real grid function `f`, the inverse 3D DFT
of `m k * fhat k` is purely real. -/
theorem ofReal_spectralOp3D_of_even {m : GridIdx N → ℝ} (hm : ∀ k : GridIdx N, m (-k) = m k)
    (f : GridFun N) (p : GridIdx N) :
    (spectralOp3D N m f p : ℂ) =
      idft3D N (fun k ↦ (m k : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k) p := by
  let z := idft3D N (fun k ↦ (m k : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k) p
  suffices hstar : star z = z by
    have him : z.im = 0 := by
      have := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext rfl him.symm
  obtain ⟨i, j, l⟩ := p
  have hchar_star : ∀ (r x : ZMod N),
      star (ZMod.stdAddChar (r * x)) = ZMod.stdAddChar ((-r) * x) := fun r x ↦ by
    rw [star_stdAddChar, neg_mul]
  simp only [z, idft3D_def, ZMod.invDFT_apply, smul_eq_mul, star_mul, star_pow, star_natCast,
    star_inv₀, star_sum, Complex.star_def]
  simp only [Complex.star_def] at hchar_star
  simp_rw [hchar_star]
  have hterm : ∀ ℓ m' n : ZMod N,
      starRingEnd ℂ (dft3D N (fun q ↦ (f q : ℂ)) (ℓ, m', n)) *
          starRingEnd ℂ (m (ℓ, m', n) : ℂ) =
        (m (-ℓ, -m', -n) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (-ℓ, -m', -n) := fun ℓ m' n ↦ by
    have hneg : (-(ℓ, m', n) : GridIdx N) = (-ℓ, -m', -n) := rfl
    rw [← Complex.star_def, ← hneg, dft3D_ofReal_neg, Complex.star_def,
      Complex.conj_ofReal, hm, mul_comm]
  simp_rw [hterm]
  have hsum_neg : ∀ (g : ZMod N → ℂ), ∑ r : ZMod N, g (-r) = ∑ r : ZMod N, g r := fun g ↦
    Equiv.sum_comp (Equiv.neg (ZMod N)) g
  have hsum3 :
      (∑ x : ZMod N,
        (∑ x_1 : ZMod N,
          (∑ x_2 : ZMod N,
            (m (-x, -x_1, -x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (-x, -x_1, -x_2) *
              ZMod.stdAddChar (-x_2 * l)) * (N : ℂ)⁻¹ * ZMod.stdAddChar (-x_1 * j)) *
        (N : ℂ)⁻¹ * ZMod.stdAddChar (-x * i)) =
      ∑ x : ZMod N,
        ZMod.stdAddChar (x * i) *
          ((N : ℂ)⁻¹ * ∑ x_1 : ZMod N,
            ZMod.stdAddChar (x_1 * j) *
              ((N : ℂ)⁻¹ * ∑ x_2 : ZMod N,
                ZMod.stdAddChar (x_2 * l) *
                  ((m (x, x_1, x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (x, x_1, x_2)))) := by
    rw [hsum_neg (fun x ↦
      (∑ x_1 : ZMod N,
        (∑ x_2 : ZMod N,
          (m (x, -x_1, -x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (x, -x_1, -x_2) *
            ZMod.stdAddChar (-x_2 * l)) * (N : ℂ)⁻¹ * ZMod.stdAddChar (-x_1 * j)) *
      (N : ℂ)⁻¹ * ZMod.stdAddChar (x * i))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hsum_neg (fun x_1 ↦
      (∑ x_2 : ZMod N,
        (m (ℓ, x_1, -x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (ℓ, x_1, -x_2) *
          ZMod.stdAddChar (-x_2 * l)) * (N : ℂ)⁻¹ * ZMod.stdAddChar (x_1 * j))]
    have hmid :
        (∑ x_1 : ZMod N,
          (∑ x_2 : ZMod N,
            (m (ℓ, x_1, -x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (ℓ, x_1, -x_2) *
              ZMod.stdAddChar (-x_2 * l)) * (N : ℂ)⁻¹ * ZMod.stdAddChar (x_1 * j)) =
        ∑ x_1 : ZMod N,
          ZMod.stdAddChar (x_1 * j) *
            ((N : ℂ)⁻¹ * ∑ x_2 : ZMod N,
              ZMod.stdAddChar (x_2 * l) *
                ((m (ℓ, x_1, x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (ℓ, x_1, x_2))) := by
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [hsum_neg (fun x_2 ↦
        (m (ℓ, m', x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (ℓ, m', x_2) *
          ZMod.stdAddChar (x_2 * l))]
      have hin :
          (∑ x_2 : ZMod N,
            (m (ℓ, m', x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (ℓ, m', x_2) *
              ZMod.stdAddChar (x_2 * l)) =
          ∑ x_2 : ZMod N,
            ZMod.stdAddChar (x_2 * l) *
              ((m (ℓ, m', x_2) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) (ℓ, m', x_2)) :=
        Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hin]
      ring
    rw [hmid]
    ring
  rw [hsum3]
  ring

/-- Fourier symbol action of an even real spectral multiplier:
$\widehat{(M f)}_{\ell,m,n} = m_{\ell,m,n} \hat{f}_{\ell,m,n}$. -/
theorem dft3D_spectralOp3D {m : GridIdx N → ℝ} (hm : ∀ k : GridIdx N, m (-k) = m k)
    (f : GridFun N) (k : GridIdx N) :
    dft3D N (fun p ↦ (spectralOp3D N m f p : ℂ)) k =
      (m k : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k := by
  have hfun : (fun p ↦ (spectralOp3D N m f p : ℂ)) =
      idft3D N (fun k' ↦ (m k' : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k') :=
    funext fun p ↦ ofReal_spectralOp3D_of_even hm f p
  rw [hfun, dft3D_idft3D]

/-- Composition of two even spectral operators multiplies their Fourier symbols. -/
theorem spectralOp3D_comp {m₁ m₂ : GridIdx N → ℝ}
    (_hm₁ : ∀ k : GridIdx N, m₁ (-k) = m₁ k) (hm₂ : ∀ k : GridIdx N, m₂ (-k) = m₂ k)
    (f : GridFun N) :
    spectralOp3D N m₁ (spectralOp3D N m₂ f) = spectralOp3D N (fun k ↦ m₁ k * m₂ k) f := by
  ext p
  conv_lhs => rw [spectralOp3D]
  have hdft : (fun k ↦ (m₁ k : ℂ) * dft3D N (fun q ↦ (spectralOp3D N m₂ f q : ℂ)) k) =
      fun k ↦ ((m₁ k * m₂ k : ℝ) : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k := by
    ext k
    rw [dft3D_spectralOp3D hm₂, Complex.ofReal_mul, mul_assoc]
  rw [hdft]
  rfl

/-- Any even spectral operator commutes with the discrete Laplacian $\Delta_h$. -/
theorem lapH_spectralOp3D {L : ℝ} (hL : 0 < L) {m : GridIdx N → ℝ}
    (hm : ∀ k : GridIdx N, m (-k) = m k) (f : GridFun N) :
    lapH (meshSize L N) (spectralOp3D N m f) = spectralOp3D N m (lapH (meshSize L N) f) := by
  have hinj : Function.Injective (fun g : GridFun N ↦ dft3D N (fun p ↦ (g p : ℂ))) := by
    intro a b h
    ext p
    have h1 := congrFun (congrArg (idft3D N) h) p
    rw [idft3D_dft3D, idft3D_dft3D] at h1
    exact Complex.ofReal_injective h1
  apply hinj
  ext k
  dsimp only
  rw [dft3D_lapH hL, dft3D_spectralOp3D hm, dft3D_spectralOp3D hm, dft3D_lapH hL]
  ring

/-- Linearity of `spectralOp3D` under addition. -/
theorem spectralOp3D_add (m : GridIdx N → ℝ) (f g : GridFun N) :
    spectralOp3D N m (f + g) = spectralOp3D N m f + spectralOp3D N m g := by
  ext p
  have hdft : (fun q : GridIdx N ↦ ((f + g) q : ℂ)) =
      (fun q ↦ (f q : ℂ)) + fun q ↦ (g q : ℂ) := by
    ext q; simp
  have hidft : (fun k : GridIdx N ↦ (m k : ℂ) * dft3D N (fun q ↦ ((f + g) q : ℂ)) k) =
      (fun k ↦ (m k : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k) +
        fun k ↦ (m k : ℂ) * dft3D N (fun q ↦ (g q : ℂ)) k := by
    ext k
    rw [hdft, dft3D_add, Pi.add_apply, mul_add]
  conv_lhs => rw [spectralOp3D]
  rw [hidft, idft3D_add, Complex.add_re]
  rfl

/-- Linearity of `spectralOp3D` under scalar multiplication. -/
theorem spectralOp3D_smul (m : GridIdx N → ℝ) (c : ℝ) (f : GridFun N) :
    spectralOp3D N m (c • f) = c • spectralOp3D N m f := by
  ext p
  have hdft : (fun q : GridIdx N ↦ ((c • f) q : ℂ)) =
      (c : ℂ) • fun q ↦ (f q : ℂ) := by
    ext q; simp
  have hidft : (fun k : GridIdx N ↦ (m k : ℂ) * dft3D N (fun q ↦ ((c • f) q : ℂ)) k) =
      (c : ℂ) • fun k ↦ (m k : ℂ) * dft3D N (fun q ↦ (f q : ℂ)) k := by
    ext k
    rw [hdft, dft3D_smul, Pi.smul_apply, smul_eq_mul]
    ring
  conv_lhs => rw [spectralOp3D]
  rw [hidft, idft3D_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem spectralOp3D_sub (m : GridIdx N → ℝ) (f g : GridFun N) :
    spectralOp3D N m (f - g) = spectralOp3D N m f - spectralOp3D N m g := by
  rw [sub_eq_add_neg, spectralOp3D_add, show -g = (-1 : ℝ) • g by ext; simp,
    spectralOp3D_smul]
  ext p
  simp [sub_eq_add_neg]

/-- Parseval inner product with an even real spectral multiplier:
$\langle f, M g \rangle = L^3 \sum_{\ell,m,n} m_{\ell,m,n}
\mathrm{Re}(\hat{f}_{\ell,m,n} \overline{\hat{g}_{\ell,m,n}})$. -/
theorem innerH_spectralOp3D {L : ℝ} (_hL : 0 < L) {m : GridIdx N → ℝ}
    (hm : ∀ k : GridIdx N, m (-k) = m k) (f g : GridFun N) :
    innerH (meshSize L N) f (spectralOp3D N m g) =
      L ^ 3 * ∑ k : GridIdx N,
        m k * (dft3D N (fun p ↦ (f p : ℂ)) k * star (dft3D N (fun p ↦ (g p : ℂ)) k)).re := by
  rw [innerH_eq_sum_dft3D L]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft3D_spectralOp3D hm]
  have hstar : star ((m k : ℂ) * dft3D N (fun q ↦ (g q : ℂ)) k) =
      (m k : ℂ) * star (dft3D N (fun q ↦ (g q : ℂ)) k) := by
    simp
  rw [hstar]
  have hprod : dft3D N (fun p ↦ (f p : ℂ)) k *
      ((m k : ℂ) * star (dft3D N (fun q ↦ (g q : ℂ)) k)) =
      (m k : ℂ) * (dft3D N (fun p ↦ (f p : ℂ)) k *
        star (dft3D N (fun q ↦ (g q : ℂ)) k)) := by ring
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Parseval norm-square of an even real spectral multiplier:
$\|M f\|_2^2 = L^3 \sum_{\ell,m,n} m_{\ell,m,n}^2 |\hat{f}_{\ell,m,n}|^2$. -/
theorem norm2H_sq_spectralOp3D {L : ℝ} (hL : 0 < L) {m : GridIdx N → ℝ}
    (hm : ∀ k : GridIdx N, m (-k) = m k) (f : GridFun N) :
    norm2H (meshSize L N) (spectralOp3D N m f) ^ 2 =
      L ^ 3 * ∑ k : GridIdx N, m k ^ 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
  rw [norm2H_sq_eq_sum_dft3D hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft3D_spectralOp3D hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Equation (2.15)**: $\langle f, \phi_1(\tau L_\kappa) g \rangle =
\langle f, G_h g \rangle = \langle G^{(0)}_h f, G^{(0)}_h g \rangle$. -/
theorem innerH_opGh_eq {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f g : GridFun N) :
    innerH (meshSize L N) f (opGh L κ τ N g) =
      innerH (meshSize L N) (opGh0 L κ τ N f) (opGh0 L κ τ N g) := by
  have heven0 : ∀ k : GridIdx N,
      Real.sqrt (phi1 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi1 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have hcomp : opGh0 L κ τ N (opGh0 L κ τ N g) = opGh L κ τ N g := by
    rw [opGh0, spectralOp3D_comp heven0 heven0, opGh]
    congr 1
    ext k
    exact Real.mul_self_sqrt (phi1_pos (mul_nonneg hτ (stabEig3D_nonneg hκ k))).le
  have hsymm : innerH (meshSize L N) f (opGh0 L κ τ N (opGh0 L κ τ N g)) =
      innerH (meshSize L N) (opGh0 L κ τ N f) (opGh0 L κ τ N g) := by
    rw [opGh0, innerH_spectralOp3D hL heven0, innerH_comm (meshSize L N),
      innerH_spectralOp3D hL heven0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hconj : star (dft3D N (fun p ↦ (spectralOp3D N
        (fun k' ↦ Real.sqrt (phi1 (τ * stabEig3D L κ N k'))) g p : ℂ)) k *
        star (dft3D N (fun p ↦ (f p : ℂ)) k)) =
        dft3D N (fun p ↦ (f p : ℂ)) k *
          star (dft3D N (fun p ↦ (spectralOp3D N
            (fun k' ↦ Real.sqrt (phi1 (τ * stabEig3D L κ N k'))) g p : ℂ)) k) := by
      rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [← hcomp, hsymm]

/-- **Equation (2.18)**: $\langle f, \phi_2(\tau L_\kappa) g \rangle =
\langle f, G^{(1)}_h g \rangle = \langle G^{(0)}_h f, G^{(3)}_h G^{(4)}_h g \rangle$. -/
theorem innerH_opGh1_eq {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f g : GridFun N) :
    innerH (meshSize L N) f (opGh1 L κ τ N g) =
      innerH (meshSize L N) (opGh0 L κ τ N f) (opGh3 L κ τ N (opGh4 L κ τ N g)) := by
  have heven0 : ∀ k : GridIdx N,
      Real.sqrt (phi1 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi1 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have heven3 : ∀ k : GridIdx N,
      Real.sqrt (phi2 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have heven4 : ∀ k : GridIdx N,
      Real.sqrt (phiRatio21 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have hcomp : opGh0 L κ τ N (opGh3 L κ τ N (opGh4 L κ τ N g)) = opGh1 L κ τ N g := by
    rw [opGh3, opGh4, spectralOp3D_comp heven3 heven4, opGh0,
      spectralOp3D_comp heven0 (fun k ↦ by simp only [stabEig3D_neg hL]), opGh1]
    congr 1
    ext k
    have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
    have h1 := (phi1_pos hx).le
    have h2 := (phi2_pos hx).le
    calc Real.sqrt (phi1 (τ * stabEig3D L κ N k)) *
          (Real.sqrt (phi2 (τ * stabEig3D L κ N k)) *
            Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k)))
        = Real.sqrt (phi2 (τ * stabEig3D L κ N k)) *
            (Real.sqrt (phi1 (τ * stabEig3D L κ N k)) *
              Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k))) := by ring
      _ = Real.sqrt (phi2 (τ * stabEig3D L κ N k)) *
            Real.sqrt (phi1 (τ * stabEig3D L κ N k) *
              phiRatio21 (τ * stabEig3D L κ N k)) := by rw [← Real.sqrt_mul h1]
      _ = Real.sqrt (phi2 (τ * stabEig3D L κ N k)) *
            Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := by rw [phi1_mul_phiRatio21]
      _ = phi2 (τ * stabEig3D L κ N k) := Real.mul_self_sqrt h2
  have hsymm : innerH (meshSize L N) f (opGh0 L κ τ N (opGh3 L κ τ N (opGh4 L κ τ N g))) =
      innerH (meshSize L N) (opGh0 L κ τ N f) (opGh3 L κ τ N (opGh4 L κ τ N g)) := by
    rw [opGh0, innerH_spectralOp3D hL heven0, innerH_comm (meshSize L N),
      innerH_spectralOp3D hL heven0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hconj : star (dft3D N (fun p ↦ (opGh3 L κ τ N (opGh4 L κ τ N g) p : ℂ)) k *
        star (dft3D N (fun p ↦ (f p : ℂ)) k)) =
        dft3D N (fun p ↦ (f p : ℂ)) k *
          star (dft3D N (fun p ↦ (opGh3 L κ τ N (opGh4 L κ τ N g) p : ℂ)) k) := by
      rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [← hcomp, hsymm]

/-- Self-adjointness of $G^{(3)}_h$: $\langle f, G^{(1)}_h g \rangle =
\langle G^{(3)}_h f, G^{(3)}_h g \rangle$. -/
theorem innerH_opGh1_eq_gh3 {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f g : GridFun N) :
    innerH (meshSize L N) f (opGh1 L κ τ N g) =
      innerH (meshSize L N) (opGh3 L κ τ N f) (opGh3 L κ τ N g) := by
  have heven3 : ∀ k : GridIdx N,
      Real.sqrt (phi2 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have hcomp : opGh3 L κ τ N (opGh3 L κ τ N g) = opGh1 L κ τ N g := by
    rw [opGh3, spectralOp3D_comp heven3 heven3, opGh1]
    congr 1
    ext k
    exact Real.mul_self_sqrt (phi2_pos (mul_nonneg hτ (stabEig3D_nonneg hκ k))).le
  have hsymm : innerH (meshSize L N) f (opGh3 L κ τ N (opGh3 L κ τ N g)) =
      innerH (meshSize L N) (opGh3 L κ τ N f) (opGh3 L κ τ N g) := by
    rw [opGh3, innerH_spectralOp3D hL heven3, innerH_comm (meshSize L N),
      innerH_spectralOp3D hL heven3]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hconj : star (dft3D N (fun p ↦ (spectralOp3D N
        (fun k' ↦ Real.sqrt (phi2 (τ * stabEig3D L κ N k'))) g p : ℂ)) k *
        star (dft3D N (fun p ↦ (f p : ℂ)) k)) =
        dft3D N (fun p ↦ (f p : ℂ)) k *
          star (dft3D N (fun p ↦ (spectralOp3D N
            (fun k' ↦ Real.sqrt (phi2 (τ * stabEig3D L κ N k'))) g p : ℂ)) k) := by
      rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [← hcomp, hsymm]

end SpectralOperators

end Papers.arxiv_2406_06272
