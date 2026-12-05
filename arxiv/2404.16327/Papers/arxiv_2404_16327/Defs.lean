module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Du, Yi Jiang, "Generalized Step-Chirp
   Sequences With Flexible Bandwidth", arXiv:2404.16327 (v1), https://arxiv.org/abs/2404.16327v1,
   DOI: https://doi.org/10.1109/ISIT57864.2024.10619148. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.AperiodicCorrelation
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Generalized Step-Chirp Sequences With Flexible Bandwidth

This module defines the paper-specific objects, sequence families, passband intervals, phase
resolutions, and spectral metrics of Cheng Du and Yi Jiang,
*Generalized Step-Chirp Sequences With Flexible Bandwidth* (`arXiv:2404.16327v1`), built directly
on canonical `Mathlib` and `PaperLib` carriers (`InformationTheory.aperiodicAutoCorr`,
`InformationTheory.sequenceEnergy`, `InformationTheory.envelopePower`, and `MeasureTheory`
interval integrals) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_16327.omegaN`, `Papers.arxiv_2404_16327.omegaNExp`: the primitive $N$-th
  root of unity $\omega_N = e^{j 2\pi / N}$ and its continuous real-exponent extension
  $\omega_N^x = e^{j 2\pi x / N}$.
* `Papers.arxiv_2404_16327.RealModEq`, `Papers.arxiv_2404_16327.IsModIco`,
  `Papers.arxiv_2404_16327.modIco`: real modular congruence $x \equiv y \pmod s$ and canonical
  interval reduction $x = y \pmod{[s, t)}$.
* `Papers.arxiv_2404_16327.IsConstantModulus`, `Papers.arxiv_2404_16327.radiatedPower`,
  `Papers.arxiv_2404_16327.dftCodeword`, `Papers.arxiv_2404_16327.dftDirection`,
  `Papers.arxiv_2404_16327.dftDirectionSet`: ULA beamforming definitions from Section II-A.
* `Papers.arxiv_2404_16327.isl`, `Papers.arxiv_2404_16327.mowC`,
  `Papers.arxiv_2404_16327.MowSequence`, `Papers.arxiv_2404_16327.mowXi`,
  `Papers.arxiv_2404_16327.mowSeq`: integrated sidelobe level (on canonical
  `InformationTheory.aperiodicAutoCorr`) and Mow's chirp-like sequence family (Section II-B).
* `Papers.arxiv_2404_16327.stepFreq`, `Papers.arxiv_2404_16327.stepChirpPhase`,
  `Papers.arxiv_2404_16327.stepChirpSignal`, `Papers.arxiv_2404_16327.samplePhase`,
  `Papers.arxiv_2404_16327.stepChirpFourier`, `Papers.arxiv_2404_16327.analogPassbandLow`,
  `Papers.arxiv_2404_16327.analogPassbandHigh`: continuous step-chirp waveform and Fourier
  transform (Section III-A).
* `Papers.arxiv_2404_16327.gscZeta`, `Papers.arxiv_2404_16327.gscSeq`,
  `Papers.arxiv_2404_16327.gscOmega0`, `Papers.arxiv_2404_16327.gscPassband`,
  `Papers.arxiv_2404_16327.gscBeamDir`, `Papers.arxiv_2404_16327.gscBeamCoverage`:
  generalized step-chirp (GSC) sequence family, passband, and beam-pointing direction (Theorem 1).
* `Papers.arxiv_2404_16327.gcSeq`, `Papers.arxiv_2404_16327.gscPhaseRes`,
  `Papers.arxiv_2404_16327.gcPhaseRes`, `Papers.arxiv_2404_16327.mowPhaseRes`,
  `Papers.arxiv_2404_16327.nyquistGscPhaseRes`,
  `Papers.arxiv_2404_16327.nyquistGscHalfIntPhaseRes`: GC sequence and phase-resolution lattice
  step sizes (Sections III-B.2–III-B.3 and IV-B.2).
* `Papers.arxiv_2404_16327.dftSpectrum`, `Papers.arxiv_2404_16327.passbandNRMSE`,
  `Papers.arxiv_2404_16327.stopbandLeakageRatio`: $N'$-point DFT spectrum, passband NRMSE, and
  stopband leakage ratio (Section IV-B).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_16327

open scoped BigOperators
open MeasureTheory intervalIntegral PaperLib

/-! ### Section I: Roots of Unity and Real Modular Arithmetic -/

/-- The primitive $N$-th root of unity $\omega_N = \exp(2\pi i / N)$. -/
def omegaN (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

/-- Unfolding equation for `omegaN`. -/
theorem omegaN_def (N : ℕ) :
    omegaN N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) :=
  by rfl

/-- The continuous real-exponent power $\omega_N^x = \exp(i \cdot 2\pi x / N)$ of the $N$-th root
of unity $\omega_N$. -/
def omegaNExp (N : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * x / (N : ℝ)))

/-- Unfolding equation for `omegaNExp`. -/
theorem omegaNExp_def (N : ℕ) (x : ℝ) :
    omegaNExp N x = Complex.exp (Complex.I * (2 * Real.pi * x / (N : ℝ))) :=
  by rfl

/-- Real modular congruence $x \equiv y \pmod s$, meaning that $x - y$ is an integer multiple of
$s$. -/
def RealModEq (s x y : ℝ) : Prop :=
  ∃ z : ℤ, x - y = (z : ℝ) * s

/-- Unfolding characterization of `RealModEq`. -/
theorem realModEq_def (s x y : ℝ) :
    RealModEq s x y ↔ ∃ z : ℤ, x - y = (z : ℝ) * s :=
  by rfl

/-- The real interval-modulo relation $x = y \pmod{[s, t)}$, meaning that $y \in [s, t)$ and
$x - y$ is an integer multiple of $|s - t|$. -/
def IsModIco (s t x y : ℝ) : Prop :=
  y ∈ Set.Ico s t ∧ ∃ z : ℤ, x - y = (z : ℝ) * |s - t|

/-- Unfolding characterization of `IsModIco`. -/
theorem isModIco_def (s t x y : ℝ) :
    IsModIco s t x y ↔ y ∈ Set.Ico s t ∧ ∃ z : ℤ, x - y = (z : ℝ) * |s - t| :=
  by rfl

/-- The canonical representative of $x \bmod [s, t)$ in the half-open interval $[s, t)$ for
$s < t$. -/
def modIco (s t x : ℝ) : ℝ :=
  s + (x - s) - (⌊(x - s) / (t - s)⌋ : ℝ) * (t - s)

/-- Unfolding equation for `modIco`. -/
theorem modIco_def (s t x : ℝ) :
    modIco s t x = s + (x - s) - (⌊(x - s) / (t - s)⌋ : ℝ) * (t - s) :=
  by rfl

/-! ### Section II-A: Uniform Linear Array Beamforming and DFT Codebook -/

/-- A length-$N$ complex sequence $\mathbf{a} = [a_0, \dots, a_{N-1}]$ has constant modulus
$1 / \sqrt{N}$ if $|a_n| = 1 / \sqrt{N}$ for all $n \in \mathbb{Z}_N$. -/
def IsConstantModulus {N : ℕ} (a : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, ‖a n‖ = 1 / Real.sqrt (N : ℝ)

/-- Unfolding characterization of `IsConstantModulus`. -/
theorem isConstantModulus_def {N : ℕ} (a : Fin N → ℂ) :
    IsConstantModulus a ↔ ∀ n : Fin N, ‖a n‖ = 1 / Real.sqrt (N : ℝ) :=
  by rfl

/-- The radiated power spectrum $y(u) = \left|\sum_{n=0}^{N-1} a_n e^{-j \pi n u}\right|^2$
of a length-$N$ beamforming vector $\mathbf{a}$ at directional cosine $u \in \mathbb{R}$. -/
def radiatedPower {N : ℕ} (a : Fin N → ℂ) (u : ℝ) : ℝ :=
  ‖∑ n : Fin N, a n * Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * (u : ℂ))‖ ^ 2

/-- Unfolding equation for `radiatedPower`. -/
theorem radiatedPower_def {N : ℕ} (a : Fin N → ℂ) (u : ℝ) :
    radiatedPower a u =
      ‖∑ n : Fin N, a n * Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * (u : ℂ))‖ ^ 2 :=
  by rfl

/-- The DFT codeword $\mathbf{d}(u_0)$ pointing in direction $u_0 \in \mathbb{R}$, with entries
$d_n = \frac{1}{\sqrt{N}} e^{j \pi n u_0}$ for $n \in \mathbb{Z}_N$. -/
def dftCodeword (N : ℕ) (u₀ : ℝ) (n : Fin N) : ℂ :=
  (1 / Real.sqrt (N : ℝ) : ℝ) * Complex.exp (Complex.I * Real.pi * (n.1 : ℝ) * (u₀ : ℂ))

/-- Unfolding equation for `dftCodeword`. -/
theorem dftCodeword_def (N : ℕ) (u₀ : ℝ) (n : Fin N) :
    dftCodeword N u₀ n =
      (1 / Real.sqrt (N : ℝ) : ℝ) * Complex.exp (Complex.I * Real.pi * (n.1 : ℝ) * (u₀ : ℂ)) :=
  by rfl

/-- The $i$-th beam-pointing direction $u_0 = \frac{2i + 1}{N} - 1$ of the $N$-element DFT
codebook $\mathcal{T}$. -/
def dftDirection (N : ℕ) (i : Fin N) : ℝ :=
  (2 * (i.1 : ℝ) + 1) / (N : ℝ) - 1

/-- Unfolding equation for `dftDirection`. -/
theorem dftDirection_def (N : ℕ) (i : Fin N) :
    dftDirection N i = (2 * (i.1 : ℝ) + 1) / (N : ℝ) - 1 :=
  by rfl

/-- The finite set
$\mathcal{T} = \left\{\frac{2i + 1}{N} - 1 \;\middle|\; i \in \mathbb{Z}_N\right\}$
of DFT codebook beam directions. -/
def dftDirectionSet (N : ℕ) : Finset ℝ :=
  Finset.univ.image (dftDirection N)

/-- Unfolding equation for `dftDirectionSet`. -/
theorem dftDirectionSet_def (N : ℕ) :
    dftDirectionSet N = Finset.univ.image (dftDirection N) :=
  by rfl

/-! ### Section II-B: Integrated Sidelobe Level and Mow Sequences -/

/-- The integrated sidelobe level (ISL) $\mathrm{ISL}_a = \sum_{\tau \neq 0} |R_a(\tau)|^2$ of a
length-$N$ complex sequence $\mathbf{a}$, defined on canonical
`InformationTheory.aperiodicAutoCorr`. -/
def isl {N : ℕ} (a : Fin N → ℂ) : ℝ :=
  ∑ τ ∈ (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).erase 0,
    ‖InformationTheory.aperiodicAutoCorr a τ‖ ^ 2

/-- Unfolding equation for `isl`. -/
theorem isl_def {N : ℕ} (a : Fin N → ℂ) :
    isl a =
      ∑ τ ∈ (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).erase 0,
        ‖InformationTheory.aperiodicAutoCorr a τ‖ ^ 2 :=
  by rfl

/-- The parity multiplier $c(s)$ in Mow's unified sequence construction, equal to $1 / 2$ when $s$
is even and $1$ when $s$ is odd. -/
def mowC (s : ℕ) : ℝ :=
  if Even s then (1 / 2 : ℝ) else 1

/-- Unfolding equation for `mowC`. -/
theorem mowC_def (s : ℕ) : mowC s = if Even s then (1 / 2 : ℝ) else 1 :=
  by rfl

/-- A Mow sequence specification of length $N = s m^2$ (Definition 2, Mow 1996), where $s$ is
square-free, $m > 0$, $\alpha : \mathbb{Z}_m \to \{1, \dots, s\}$ is coprime to $s$ (so
$\alpha(l) \in \{1, \dots, s - 1\}$ whenever $s > 1$, and $\alpha(l) = 1$ in the $s = 1$
Frank/Milewski case), $\beta : \mathbb{Z}_m \to \mathbb{Z}_{s m}$ induces a permutation of
$\mathbb{Z}_m$ modulo $m$, and $f_0 : \mathbb{Z}_m \to \mathbb{Q}$. -/
@[ext]
structure MowSequence (s m : ℕ) where
  /-- The square-free part $s$ of the sequence length $N = s m^2$. -/
  hs_squarefree : Squarefree s
  /-- Positivity of the square part $m > 0$. -/
  hm_pos : 0 < m
  /-- Intra-block quadratic coefficient map $\alpha : \mathbb{Z}_m \to \mathbb{N}$. -/
  α : Fin m → ℕ
  /-- Lower bound $1 \le \alpha(l)$. -/
  hα_pos : ∀ l : Fin m, 1 ≤ α l
  /-- Upper bound $\alpha(l) \le s$ (strict when $s > 1$ by coprimality). -/
  hα_le : ∀ l : Fin m, α l ≤ s
  /-- Coprimality $\gcd(\alpha(l), s) = 1$. -/
  hα_coprime : ∀ l : Fin m, Nat.Coprime (α l) s
  /-- Intra-block linear coefficient map $\beta : \mathbb{Z}_m \to \mathbb{Z}_{s m}$. -/
  β : Fin m → ℕ
  /-- Range bound $\beta(l) < s m$. -/
  hβ_lt : ∀ l : Fin m, β l < s * m
  /-- Permutation condition: $l \mapsto \beta(l) \bmod m$ is a bijection on $\mathbb{Z}_m$. -/
  hβ_perm : Function.Bijective (fun l : Fin m ↦ (⟨β l % m, Nat.mod_lt _ hm_pos⟩ : Fin m))
  /-- Intra-block initial rational phase map $f_0 : \mathbb{Z}_m \to \mathbb{Q}$. -/
  f₀ : Fin m → ℚ

/-- The quadratic phase exponent $\xi_{k m + l} = m c(s) \alpha(l) k^2 + \beta(l) k + f_l(0)$ of a
Mow sequence for block index $k$ and intra-block index $l \in \mathbb{Z}_m$. -/
def mowXi {s m : ℕ} (M : MowSequence s m) (k : ℕ) (l : Fin m) : ℝ :=
  (m : ℝ) * mowC s * (M.α l : ℝ) * (k : ℝ) ^ 2 + (M.β l : ℝ) * (k : ℝ) + (M.f₀ l : ℝ)

/-- Unfolding equation for `mowXi`. -/
theorem mowXi_def {s m : ℕ} (M : MowSequence s m) (k : ℕ) (l : Fin m) :
    mowXi M k l =
      (m : ℝ) * mowC s * (M.α l : ℝ) * (k : ℝ) ^ 2 + (M.β l : ℝ) * (k : ℝ) + (M.f₀ l : ℝ) :=
  by rfl

/-- The Mow sequence of length $N = s m^2$ associated with `M`, with entries
$\frac{1}{\sqrt{s m^2}} \omega_{s m^2}^{m \xi_n}$ where $n = k m + l$ ($k = \lfloor n / m \rfloor$,
$l = n \bmod m$). -/
def mowSeq {s m : ℕ} (M : MowSequence s m) (n : Fin (s * m ^ 2)) : ℂ :=
  (1 / Real.sqrt ((s * m ^ 2 : ℕ) : ℝ) : ℝ) *
    omegaNExp (s * m ^ 2) ((m : ℝ) * mowXi M (n.1 / m) ⟨n.1 % m, Nat.mod_lt _ M.hm_pos⟩)

/-- Unfolding equation for `mowSeq`. -/
theorem mowSeq_def {s m : ℕ} (M : MowSequence s m) (n : Fin (s * m ^ 2)) :
    mowSeq M n =
      (1 / Real.sqrt ((s * m ^ 2 : ℕ) : ℝ) : ℝ) *
        omegaNExp (s * m ^ 2) ((m : ℝ) * mowXi M (n.1 / m) ⟨n.1 % m, Nat.mod_lt _ M.hm_pos⟩) :=
  by rfl

/-! ### Section III-A: Continuous Step-Chirp Signal and GSC Sequence Family -/

/-- Step-approximated instantaneous frequency $f(t) = a(\lfloor t \rfloor + b)$ of a continuous
step-chirp waveform with chirp slope $a$ and frequency offset $b$. -/
def stepFreq (a b t : ℝ) : ℝ :=
  a * ((⌊t⌋ : ℝ) + b)

/-- Unfolding equation for `stepFreq`. -/
theorem stepFreq_def (a b t : ℝ) : stepFreq a b t = a * ((⌊t⌋ : ℝ) + b) :=
  by rfl

/-- Accumulated phase $2\pi \int_0^t f(\tau)\,d\tau$ of the continuous step-chirp signal at time
$t$. -/
def stepChirpPhase (a b t : ℝ) : ℝ :=
  2 * Real.pi * ∫ τ in (0 : ℝ)..t, stepFreq a b τ

/-- Unfolding equation for `stepChirpPhase`. -/
theorem stepChirpPhase_def (a b t : ℝ) :
    stepChirpPhase a b t = 2 * Real.pi * ∫ τ in (0 : ℝ)..t, stepFreq a b τ :=
  by rfl

/-- Continuous-time step-chirp waveform $c(t) = e^{j 2\pi \int_0^t f(\tau)\,d\tau}$. -/
def stepChirpSignal (a b t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (stepChirpPhase a b t : ℂ))

/-- Unfolding equation for `stepChirpSignal`. -/
theorem stepChirpSignal_def (a b t : ℝ) :
    stepChirpSignal a b t = Complex.exp (Complex.I * (stepChirpPhase a b t : ℂ)) :=
  by rfl

/-- Sampled phase $\phi_n = 2\pi \int_0^{n/m} f(\tau)\,d\tau$ obtained by sampling the continuous
step-chirp signal at rate $m$. -/
def samplePhase (a b : ℝ) (m n : ℕ) : ℝ :=
  stepChirpPhase a b ((n : ℝ) / (m : ℝ))

/-- Unfolding equation for `samplePhase`. -/
theorem samplePhase_def (a b : ℝ) (m n : ℕ) :
    samplePhase a b m n = stepChirpPhase a b ((n : ℝ) / (m : ℝ)) :=
  by rfl

/-- Finite-duration continuous Fourier transform
$C(\nu) = \int_0^T c(t) e^{-j 2\pi \nu t}\,dt$ of the step-chirp signal over $[0, T]$. -/
def stepChirpFourier (a b : ℝ) (T : ℕ) (ν : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(T : ℝ),
    stepChirpSignal a b t * Complex.exp (-Complex.I * (2 * Real.pi * ν * t : ℝ))

/-- Unfolding equation for `stepChirpFourier`. -/
theorem stepChirpFourier_def (a b : ℝ) (T : ℕ) (ν : ℝ) :
    stepChirpFourier a b T ν =
      ∫ t in (0 : ℝ)..(T : ℝ),
        stepChirpSignal a b t * Complex.exp (-Complex.I * (2 * Real.pi * ν * t : ℝ)) :=
  by rfl

/-- Lower analog passband boundary frequency $f_0 = a(b - 1/2)$ of the continuous step-chirp
spectrum. -/
def analogPassbandLow (a b : ℝ) : ℝ :=
  a * (b - 1 / 2)

/-- Unfolding equation for `analogPassbandLow`. -/
theorem analogPassbandLow_def (a b : ℝ) :
    analogPassbandLow a b = a * (b - 1 / 2) :=
  by rfl

/-- Upper analog passband boundary frequency $f_1 = a(b - 1/2 + T)$ of the continuous step-chirp
spectrum on $[0, T]$. -/
def analogPassbandHigh (a b : ℝ) (T : ℕ) : ℝ :=
  a * (b - 1 / 2 + (T : ℝ))

/-- Unfolding equation for `analogPassbandHigh`. -/
theorem analogPassbandHigh_def (a b : ℝ) (T : ℕ) :
    analogPassbandHigh a b T = a * (b - 1 / 2 + (T : ℝ)) :=
  by rfl

/-- Discrete step-chirp phase exponent
$\zeta_n = \gamma \left(\frac{k(k - 1)}{2} m + k l + b n\right)$ with
$k = \lfloor n / m \rfloor$ and $l = n \bmod m = n - k m$. -/
def gscZeta (γ b : ℝ) (m n : ℕ) : ℝ :=
  γ * ((((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) - 1) / 2) * (m : ℝ) +
    ((n / m : ℕ) : ℝ) * ((n % m : ℕ) : ℝ) + b * (n : ℝ))

/-- Unfolding equation for `gscZeta`. -/
theorem gscZeta_def (γ b : ℝ) (m n : ℕ) :
    gscZeta γ b m n =
      γ * ((((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) - 1) / 2) * (m : ℝ) +
        ((n / m : ℕ) : ℝ) * ((n % m : ℕ) : ℝ) + b * (n : ℝ)) :=
  by rfl

/-- Generalized step-chirp (GSC) sequence of length $N$ with step-block divisor $m$, normalized
bandwidth $\gamma$, and frequency offset $b$, having entries
$g_n = \frac{1}{\sqrt{N}} \omega_N^{m \zeta_n}$ for $n \in \mathbb{Z}_N$. -/
def gscSeq (N m : ℕ) (γ b : ℝ) (n : Fin N) : ℂ :=
  (1 / Real.sqrt (N : ℝ) : ℝ) * omegaNExp N ((m : ℝ) * gscZeta γ b m n.1)

/-- Unfolding equation for `gscSeq`. -/
theorem gscSeq_def (N m : ℕ) (γ b : ℝ) (n : Fin N) :
    gscSeq N m γ b n =
      (1 / Real.sqrt (N : ℝ) : ℝ) * omegaNExp N ((m : ℝ) * gscZeta γ b m n.1) :=
  by rfl

/-- Lower digital passband edge $\omega_0 = \frac{2\pi}{N} m \gamma (b - 1/2)$ of the GSC sequence
power spectrum. -/
def gscOmega0 (N m : ℕ) (γ b : ℝ) : ℝ :=
  (2 * Real.pi / (N : ℝ)) * (m : ℝ) * γ * (b - 1 / 2)

/-- Unfolding equation for `gscOmega0`. -/
theorem gscOmega0_def (N m : ℕ) (γ b : ℝ) :
    gscOmega0 N m γ b = (2 * Real.pi / (N : ℝ)) * (m : ℝ) * γ * (b - 1 / 2) :=
  by rfl

/-- Digital passband $[\omega_0, \omega_0 + 2\pi\gamma]$ of the GSC sequence power spectrum. -/
def gscPassband (N m : ℕ) (γ b : ℝ) : Set ℝ :=
  Set.Icc (gscOmega0 N m γ b) (gscOmega0 N m γ b + 2 * Real.pi * γ)

/-- Unfolding equation for `gscPassband`. -/
theorem gscPassband_def (N m : ℕ) (γ b : ℝ) :
    gscPassband N m γ b = Set.Icc (gscOmega0 N m γ b) (gscOmega0 N m γ b + 2 * Real.pi * γ) :=
  by rfl

/-- Beam-pointing direction
$u_0 = \left(\frac{2}{N} m \gamma (b - 1/2) + \gamma\right) \bmod [-1, 1)$ in the directional
cosine domain. -/
def gscBeamDir (N m : ℕ) (γ b : ℝ) : ℝ :=
  modIco (-1) 1 ((2 / (N : ℝ)) * (m : ℝ) * γ * (b - 1 / 2) + γ)

/-- Unfolding equation for `gscBeamDir`. -/
theorem gscBeamDir_def (N m : ℕ) (γ b : ℝ) :
    gscBeamDir N m γ b = modIco (-1) 1 ((2 / (N : ℝ)) * (m : ℝ) * γ * (b - 1 / 2) + γ) :=
  by rfl

/-- Directional-cosine coverage interval $[u_0 - \gamma, u_0 + \gamma)$ of a GSC beam pointed at
$u_0$. -/
def gscBeamCoverage (N m : ℕ) (γ b : ℝ) : Set ℝ :=
  Set.Ico (gscBeamDir N m γ b - γ) (gscBeamDir N m γ b + γ)

/-- Unfolding equation for `gscBeamCoverage`. -/
theorem gscBeamCoverage_def (N m : ℕ) (γ b : ℝ) :
    gscBeamCoverage N m γ b = Set.Ico (gscBeamDir N m γ b - γ) (gscBeamDir N m γ b + γ) :=
  by rfl

/-! ### Sections III-B and IV: GC Sequence, Phase Resolutions, and Spectral Metrics -/

/-- The generalized chirp (GC) sequence of length $N$ with normalized bandwidth parameter $\gamma$
and offset parameter $b$, having entries
$g_n = \frac{1}{\sqrt{N}} \omega_N^{\gamma n(n + 2b - 1) / 2}$ for $n \in \mathbb{Z}_N$. -/
def gcSeq (N : ℕ) (γ b : ℝ) (n : Fin N) : ℂ :=
  (1 / Real.sqrt (N : ℝ) : ℝ) * omegaNExp N (γ * ((n.1 : ℝ) * ((n.1 : ℝ) + 2 * b - 1) / 2))

/-- Unfolding equation for `gcSeq`. -/
theorem gcSeq_def (N : ℕ) (γ b : ℝ) (n : Fin N) :
    gcSeq N γ b n =
      (1 / Real.sqrt (N : ℝ) : ℝ) *
        omegaNExp N (γ * ((n.1 : ℝ) * ((n.1 : ℝ) + 2 * b - 1) / 2)) :=
  by rfl

/-- Phase resolution $R_{\mathrm{gsc}} = \frac{2\pi}{N q / \gcd(N q, m p)}$ of a length-$N$ GSC
sequence with step divisor $m$, integer offset $b \in \mathbb{Z}$, and rational bandwidth
$\gamma = p / q$. -/
def gscPhaseRes (N m p q : ℕ) : ℝ :=
  2 * Real.pi / (((N * q) / Nat.gcd (N * q) (m * p) : ℕ) : ℝ)

/-- Unfolding equation for `gscPhaseRes`. -/
theorem gscPhaseRes_def (N m p q : ℕ) :
    gscPhaseRes N m p q = 2 * Real.pi / (((N * q) / Nat.gcd (N * q) (m * p) : ℕ) : ℝ) :=
  by rfl

/-- Phase resolution $R_{\mathrm{gc}} = \frac{2\pi}{N q / \gcd(N q, p)}$ of a length-$N$ GC
sequence ($m = 1$) with integer offset $b \in \mathbb{Z}$ and rational bandwidth
$\gamma = p / q$. -/
def gcPhaseRes (N p q : ℕ) : ℝ :=
  2 * Real.pi / (((N * q) / Nat.gcd (N * q) p : ℕ) : ℝ)

/-- Unfolding equation for `gcPhaseRes`. -/
theorem gcPhaseRes_def (N p q : ℕ) :
    gcPhaseRes N p q = 2 * Real.pi / (((N * q) / Nat.gcd (N * q) p : ℕ) : ℝ) :=
  by rfl

/-- Phase resolution $R_{\mathrm{mow}}$ of a Mow sequence of length $N = s m^2$ with integer initial
phases $f_l(0) \in \mathbb{Z}$, equal to $\frac{\pi}{s m}$ when $s$ is even and $m$ is odd, and
$\frac{2\pi}{s m}$ otherwise. -/
def mowPhaseRes (s m : ℕ) : ℝ :=
  if Even s ∧ Odd m then Real.pi / ((s * m : ℕ) : ℝ) else 2 * Real.pi / ((s * m : ℕ) : ℝ)

/-- Unfolding equation for `mowPhaseRes`. -/
theorem mowPhaseRes_def (s m : ℕ) :
    mowPhaseRes s m =
      if Even s ∧ Odd m then Real.pi / ((s * m : ℕ) : ℝ) else 2 * Real.pi / ((s * m : ℕ) : ℝ) :=
  by rfl

/-- Phase resolution $R_{\mathrm{gsc}} = \frac{2\pi}{N / m}$ of a Nyquist-sampled ($\gamma = 1$) GSC
sequence of length $N$ with block divisor $m$ and integer frequency offset $b \in \mathbb{Z}$. -/
def nyquistGscPhaseRes (N m : ℕ) : ℝ :=
  2 * Real.pi / ((N / m : ℕ) : ℝ)

/-- Unfolding equation for `nyquistGscPhaseRes`. -/
theorem nyquistGscPhaseRes_def (N m : ℕ) :
    nyquistGscPhaseRes N m = 2 * Real.pi / ((N / m : ℕ) : ℝ) :=
  by rfl

/-- Phase resolution $\frac{\pi}{N / m}$ of a Nyquist-sampled ($\gamma = 1$) GSC sequence of length
$N$ with block divisor $m$ and half-integer frequency offset $b = (2r + 1) / 2$ (as in the
Section IV-B.2 length-$462$ benchmark with $b = 1 / 2$). -/
def nyquistGscHalfIntPhaseRes (N m : ℕ) : ℝ :=
  Real.pi / ((N / m : ℕ) : ℝ)

/-- Unfolding equation for `nyquistGscHalfIntPhaseRes`. -/
theorem nyquistGscHalfIntPhaseRes_def (N m : ℕ) :
    nyquistGscHalfIntPhaseRes N m = Real.pi / ((N / m : ℕ) : ℝ) :=
  by rfl

/-- The $N'$-point discrete Fourier transform spectrum
$\sum_{n=0}^{N-1} g_n e^{-j \frac{2\pi}{N'} i n}$ of a length-$N$ sequence $\mathbf{g}$ at frequency
bin $i \in \mathbb{Z}_{N'}$. -/
def dftSpectrum {N : ℕ} (g : Fin N → ℂ) (N' : ℕ) (i : Fin N') : ℂ :=
  ∑ n : Fin N, g n * Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (n.1 : ℝ) / (N' : ℝ)))

/-- Unfolding equation for `dftSpectrum`. -/
theorem dftSpectrum_def {N : ℕ} (g : Fin N → ℂ) (N' : ℕ) (i : Fin N') :
    dftSpectrum g N' i =
      ∑ n : Fin N,
        g n * Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (n.1 : ℝ) / (N' : ℝ))) :=
  by rfl

/-- Normalized root mean square error (NRMSE) of the passband power spectrum over the passband
index set $\mathcal{I}_p \subseteq \mathbb{Z}_{N'}$:
$$\sqrt{\frac{1}{|\mathcal{I}_p|} \sum_{i \in \mathcal{I}_p}
  \left(\gamma \left|\sum_{n=0}^{N-1} g_n e^{-j \frac{2\pi}{N'} i n}\right|^2 - 1\right)^2}.$$ -/
def passbandNRMSE {N N' : ℕ} (g : Fin N → ℂ) (γ : ℝ) (Ip : Finset (Fin N')) : ℝ :=
  Real.sqrt ((1 / (Ip.card : ℝ)) * ∑ i ∈ Ip, (γ * ‖dftSpectrum g N' i‖ ^ 2 - 1) ^ 2)

/-- Unfolding equation for `passbandNRMSE`. -/
theorem passbandNRMSE_def {N N' : ℕ} (g : Fin N → ℂ) (γ : ℝ) (Ip : Finset (Fin N')) :
    passbandNRMSE g γ Ip =
      Real.sqrt ((1 / (Ip.card : ℝ)) * ∑ i ∈ Ip, (γ * ‖dftSpectrum g N' i‖ ^ 2 - 1) ^ 2) :=
  by rfl

/-- Stopband leakage ratio over the stopband index set
$\mathcal{I}_s = \mathbb{Z}_{N'} \setminus \mathcal{I}_p$:
$$\frac{1}{N'} \sum_{i \in \mathbb{Z}_{N'} \setminus \mathcal{I}_p}
  \left|\sum_{n=0}^{N-1} g_n e^{-j \frac{2\pi}{N'} i n}\right|^2.$$ -/
def stopbandLeakageRatio {N N' : ℕ} (g : Fin N → ℂ) (Ip : Finset (Fin N')) : ℝ :=
  (1 / (N' : ℝ)) * ∑ i ∈ Finset.univ \ Ip, ‖dftSpectrum g N' i‖ ^ 2

/-- Unfolding equation for `stopbandLeakageRatio`. -/
theorem stopbandLeakageRatio_def {N N' : ℕ} (g : Fin N → ℂ) (Ip : Finset (Fin N')) :
    stopbandLeakageRatio g Ip =
      (1 / (N' : ℝ)) * ∑ i ∈ Finset.univ \ Ip, ‖dftSpectrum g N' i‖ ^ 2 :=
  by rfl

end Papers.arxiv_2404_16327
