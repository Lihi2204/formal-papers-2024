module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Ilyoskhuja Sulaymonov,
   "Determining the order of time and spatial fractional derivatives", arXiv:2404.10403v1,
   https://arxiv.org/abs/2404.10403v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.ContinuousOn

/-!
# Shared Definitions for Space-Time Fractional Diffusion Inverse Problems

Core definitions for Ravshan Ashurov and Ilyoskhuja Sulaymonov,
*Determining the order of time and spatial fractional derivatives* (`arXiv:2404.10403v1`):
spectral fractional powers $A^\sigma$ on a separable real Hilbert space $H$, the Caputo
fractional derivative of order $\rho \in (0, 1)$, the forward space-time fractional Cauchy
problem, the one-parameter and two-parameter inverse problems, the Hankel contour integral
decomposition of $E_\rho(-\lambda^\sigma t^\rho)$, and the Jacobian determinant $\mathbb{D}$.

## Main declarations

- `Papers.arxiv_2404_10403.IsSpectralEigenvalues`: positive nondecreasing eigenvalues
  $0 < \lambda_1 \le \lambda_2 \le \dots \to +\infty$.
- `Papers.arxiv_2404_10403.fractionalPower`: spectral power
  $A^\sigma g = \sum_{k=0}^\infty \lambda_k^\sigma g_k v_k$ on $D(A^\sigma)$.
- `Papers.arxiv_2404_10403.caputoDerivFromZero`: Caputo derivative
  $D_t^\rho h(t) = \frac{1}{\Gamma(1 - \rho)} \frac{\mathrm{d}}{\mathrm{d}t}
  \int_0^t (t - \xi)^{-\rho} (h(\xi) - h(0))\,\mathrm{d}\xi$.
- `Papers.arxiv_2404_10403.IsForwardSolution`: strong solution predicate for the forward
  problem $D_t^\rho u(t) + A^\sigma u(t) = 0$, $u(0) = \varphi$.
- `Papers.arxiv_2404_10403.forwardSeries`: Fourier-Mittag-Leffler series candidate
  $u(t) = \sum_{k=0}^\infty \varphi_k E_\rho(-\lambda_k^\sigma t^\rho) v_k$.
- `Papers.arxiv_2404_10403.IsFirstInverseSolution`: solution pair $(u, \rho)$ for the
  one-parameter inverse problem with observation $|\langle v_1, u(t_0)\rangle| = d_0$.
- `Papers.arxiv_2404_10403.IsTwoParamInverseSolution`: solution triple $(u, \rho, \sigma)$
  for the two-parameter inverse problem with observations at $t_0$ and $t_1$.
- `Papers.arxiv_2404_10403.hankelKernel`, `Papers.arxiv_2404_10403.hankelRayPlus`,
  `Papers.arxiv_2404_10403.hankelRayMinus`, `Papers.arxiv_2404_10403.hankelArc`,
  `Papers.arxiv_2404_10403.mlPrincipalPart`, `Papers.arxiv_2404_10403.mlRemainderPart`:
  Hankel contour decomposition $E_\rho(-\lambda^\sigma t^\rho) = p(\rho, \sigma, t) +
  q(\rho, \sigma, t)$.
- `Papers.arxiv_2404_10403.inverseJacobianDet`: Jacobian determinant $\mathbb{D}(\rho, \sigma)$
  of the two-time observation map.

## Source correspondence

- Eq. (1.2) (`main.tex:101-105`): `Papers.arxiv_2404_10403.caputoDerivFromZero`.
- Eq. (2.1) (`main.tex:198-205`): `Papers.arxiv_2404_10403.fractionalPower`,
  `HilbertBasis.MemHilbertScale`.
- Eq. (2.2), Definition 2.1 (`main.tex:212-228`):
  `Papers.arxiv_2404_10403.IsForwardSolution`.
- Eq. (2.3) (`main.tex:234-236`): `Papers.arxiv_2404_10403.forwardSeries`.
- Eq. (2.4), Definition 2.4 (`main.tex:247-258`):
  `Papers.arxiv_2404_10403.IsFirstInverseSolution`.
- Eq. (2.6), Definition 2.6 (`main.tex:272-289`):
  `Papers.arxiv_2404_10403.IsTwoParamInverseSolution`.
- Eqs. (3.2)–(3.5) (`main.tex:309-387`):
  `Papers.arxiv_2404_10403.hankelKernel`, `Papers.arxiv_2404_10403.hankelRayPlus`,
  `Papers.arxiv_2404_10403.hankelRayMinus`, `Papers.arxiv_2404_10403.hankelArc`,
  `Papers.arxiv_2404_10403.mlPrincipalPart`, `Papers.arxiv_2404_10403.mlRemainderPart`.
- Eq. (5.2) (`main.tex:551-558`): `Papers.arxiv_2404_10403.inverseJacobianDet`.

## Formalization notes

- In Definition 2.1 (`main.tex:225`), the spatial regularity condition is
  written $Au(t) \in C((0, T]; H)$ instead of $A^\sigma u(t) \in C((0, T]; H)$ (as used in
  the proof at `main.tex:514`). `IsForwardSolution` uses $A^\sigma u(t) \in C((0, T]; H)$,
  while `IsStrictForwardSolution` records the literal $A u(t)$ condition for the counterexample
  in `Papers/arxiv_2404_10403/Errata.lean`.
-/

@[expose] public section

open scoped InnerProductSpace Real Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

section SpectralDefs

/-- Standing spectral condition on the eigenvalue sequence
$0 < \lambda_1 \le \lambda_2 \le \dots \to +\infty$ (0-indexed by `k : ℕ`). -/
def IsSpectralEigenvalues (eigval : ℕ → ℝ) : Prop :=
  0 < eigval 0 ∧ Monotone eigval ∧ Tendsto eigval atTop atTop

/-- Unfolding equivalence for `IsSpectralEigenvalues`. -/
@[simp, grind =]
theorem isSpectralEigenvalues_iff {eigval : ℕ → ℝ} :
    IsSpectralEigenvalues eigval ↔
      0 < eigval 0 ∧ Monotone eigval ∧ Tendsto eigval atTop atTop := Iff.rfl

/-- Every eigenvalue in a spectral sequence is strictly positive. -/
theorem IsSpectralEigenvalues.pos {eigval : ℕ → ℝ} (h : IsSpectralEigenvalues eigval) (k : ℕ) :
    0 < eigval k :=
  lt_of_lt_of_le h.1 (h.2.1 (Nat.zero_le k))

/-- Every eigenvalue in a spectral sequence is at least the first eigenvalue `eigval 0`. -/
theorem IsSpectralEigenvalues.first_le {eigval : ℕ → ℝ} (h : IsSpectralEigenvalues eigval)
    (k : ℕ) : eigval 0 ≤ eigval k :=
  h.2.1 (Nat.zero_le k)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fractional power $A^\sigma g = \sum_{k=0}^\infty \lambda_k^\sigma (g, v_k) v_k$ defined via
the orthonormal eigenbasis `b` and eigenvalues `eigval`. -/
noncomputable def fractionalPower (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (σ : ℝ)
    (g : H) : H :=
  ∑' k : ℕ, ((eigval k) ^ σ * b.repr g k) • b k

/-- Definitional unfolding of `fractionalPower`. -/
lemma fractionalPower_def (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (σ : ℝ) (g : H) :
    fractionalPower b eigval σ g = ∑' k : ℕ, ((eigval k) ^ σ * b.repr g k) • b k := rfl

/-- At `g = 0`, `fractionalPower` vanishes. -/
@[simp]
theorem fractionalPower_zero (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (σ : ℝ) :
    fractionalPower b eigval σ 0 = 0 := by
  simp [fractionalPower]

/-- On the $k$-th eigenfunction `b k`, `fractionalPower` acts as scalar multiplication by
`(eigval k) ^ σ`. -/
theorem fractionalPower_basis (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (σ : ℝ) (k : ℕ) :
    fractionalPower b eigval σ (b k) = (eigval k) ^ σ • b k := by
  rw [fractionalPower_def, tsum_eq_single k]
  · simp [b.repr_self]
  · intro i hik
    simp [b.repr_self, Pi.single_eq_of_ne hik]

/-- On $D(A^\sigma)$ (`b.MemHilbertScale eigval σ g`), the $k$-th Fourier coefficient of
`fractionalPower b eigval σ g` is `(eigval k) ^ σ * b.repr g k`. -/
theorem repr_fractionalPower_of_memHilbertScale (b : HilbertBasis ℕ ℝ H)
    {eigval : ℕ → ℝ} (heig : ∀ i, 0 ≤ eigval i) (σ : ℝ) {g : H}
    (hg : b.MemHilbertScale eigval σ g) (k : ℕ) :
    b.repr (fractionalPower b eigval σ g) k = (eigval k) ^ σ * b.repr g k := by
  have hmem : Memℓp (fun i : ℕ ↦ (eigval i) ^ σ * b.repr g i) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine hg.congr fun i ↦ ?_
    rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, mul_pow,
      mul_comm 2 σ, Real.rpow_mul (heig i), Real.rpow_two]
  have hhas : HasSum (fun i : ℕ ↦ ((eigval i) ^ σ * b.repr g i) • b i)
      (b.repr.symm ⟨fun i ↦ (eigval i) ^ σ * b.repr g i, hmem⟩) :=
    b.hasSum_repr_symm ⟨fun i ↦ (eigval i) ^ σ * b.repr g i, hmem⟩
  rw [fractionalPower_def, hhas.tsum_eq, b.repr.apply_symm_apply]

/-- Left-sided Caputo fractional derivative of order $\rho$ anchored at $0$:
$D_t^\rho h(t) = \frac{1}{\Gamma(1 - \rho)} \frac{\mathrm{d}}{\mathrm{d}t}
\int_0^t \frac{h(\xi) - h(0)}{(t - \xi)^\rho}\,\mathrm{d}\xi$. -/
noncomputable def caputoDerivFromZero (ρ : ℝ) (u : ℝ → H) (t : ℝ) : H :=
  MeasureTheory.riemannLiouvilleDeriv ρ 0 (fun s ↦ u s - u 0) t

/-- Definitional unfolding of `caputoDerivFromZero`. -/
lemma caputoDerivFromZero_def (ρ : ℝ) (u : ℝ → H) (t : ℝ) :
    caputoDerivFromZero ρ u t =
      MeasureTheory.riemannLiouvilleDeriv ρ 0 (fun s ↦ u s - u 0) t := rfl

/-- For a $C^1$ function on $[0, T]$, `caputoDerivFromZero` agrees on $(0, T)$ with
`MeasureTheory.caputoDeriv`. -/
theorem caputoDerivFromZero_eq_caputoDeriv [CompleteSpace H] {ρ T t : ℝ} {u : ℝ → H}
    (hρ : ρ < 1) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 T)) (ht : t ∈ Set.Ioo 0 T) :
    caputoDerivFromZero ρ u t = MeasureTheory.caputoDeriv ρ 0 u t := by
  have hsub : ContDiffOn ℝ 1 (fun s ↦ u s - u 0) (Set.Icc 0 T) := hu.sub contDiffOn_const
  rw [caputoDerivFromZero_def,
    MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add hρ hsub ht]
  simp only [sub_self, smul_zero, add_zero, MeasureTheory.caputoDeriv_def]
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs_nhds : Set.Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans ht.2)
  have hd1 : deriv (fun r ↦ u r - u 0) s = derivWithin (fun r ↦ u r - u 0) (Set.Icc 0 T) s :=
    (derivWithin_of_mem_nhds hs_nhds).symm
  have hd2 : deriv u s = derivWithin u (Set.Icc 0 T) s :=
    (derivWithin_of_mem_nhds hs_nhds).symm
  rw [hd1, hd2, derivWithin_sub_const]

/-- Strong solution predicate for the forward problem
$D_t^\rho u(t) + A^\sigma u(t) = 0$ ($0 < t \le T$), $u(0) = \varphi$. -/
def IsForwardSolution (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (φ : H) (ρ σ T : ℝ)
    (u : ℝ → H) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
  u 0 = φ ∧
  (∀ t ∈ Set.Ioc 0 T, b.MemHilbertScale eigval σ (u t)) ∧
  ContinuousOn (fun t ↦ fractionalPower b eigval σ (u t)) (Set.Ioc 0 T) ∧
  ContinuousOn (caputoDerivFromZero ρ u) (Set.Ioc 0 T) ∧
  ∀ t ∈ Set.Ioc 0 T, caputoDerivFromZero ρ u t + fractionalPower b eigval σ (u t) = 0

/-- Literal variant of `IsForwardSolution` requiring $u(t) \in D(A^1)$ and
$A u \in C((0, T]; H)$, used to exhibit the typo in `main.tex:225`. -/
def IsStrictForwardSolution (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (φ : H) (ρ σ T : ℝ)
    (u : ℝ → H) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
  u 0 = φ ∧
  (∀ t ∈ Set.Ioc 0 T, b.MemHilbertScale eigval 1 (u t)) ∧
  ContinuousOn (fun t ↦ fractionalPower b eigval 1 (u t)) (Set.Ioc 0 T) ∧
  ContinuousOn (caputoDerivFromZero ρ u) (Set.Ioc 0 T) ∧
  ∀ t ∈ Set.Ioc 0 T, caputoDerivFromZero ρ u t + fractionalPower b eigval σ (u t) = 0

/-- Explicit Fourier-Mittag-Leffler series candidate
$u(t) = \sum_{k=0}^\infty \varphi_k E_\rho(-\lambda_k^\sigma t^\rho) v_k$. -/
noncomputable def forwardSeries (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (φ : H)
    (ρ σ t : ℝ) : H :=
  ∑' k : ℕ, (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)) • b k

/-- Definitional unfolding of `forwardSeries`. -/
lemma forwardSeries_def (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (φ : H) (ρ σ t : ℝ) :
    forwardSeries b eigval φ ρ σ t =
      ∑' k : ℕ, (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)) • b k := rfl

/-- At `t = 0` with `0 < ρ`, `forwardSeries` evaluates to `φ`. -/
theorem forwardSeries_zero (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (φ : H)
    {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ) :
    forwardSeries b eigval φ ρ σ 0 = φ := by
  simp only [forwardSeries_def, Real.zero_rpow hρ.ne', mul_zero,
    Real.mittagLefflerOne_zero, mul_one]
  exact (b.hasSum_repr φ).tsum_eq

/-- Solution predicate for the first inverse problem: find $(u, \rho)$ with $\rho \in (0, 1)$
solving the forward problem and matching $|(u(t_0), v_1)| = d_0$. -/
def IsFirstInverseSolution (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (φ : H) (σ T t₀ d₀ : ℝ)
    (u : ℝ → H) (ρ : ℝ) : Prop :=
  ρ ∈ Set.Ioo 0 1 ∧ IsForwardSolution b eigval φ ρ σ T u ∧ |⟪b 0, u t₀⟫_ℝ| = d₀

/-- Solution predicate for the two-parameter inverse problem: find $(u, \rho, \sigma)$ with
$\rho \in (0, 1)$ and $\sigma > 0$ solving the forward problem and matching
$|(u(t_0), v_1)| = d_0$ and $|(u(t_1), v_1)| = d_1$. -/
def IsTwoParamInverseSolution (b : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (φ : H)
    (T t₀ t₁ d₀ d₁ : ℝ) (u : ℝ → H) (ρ σ : ℝ) : Prop :=
  ρ ∈ Set.Ioo 0 1 ∧ 0 < σ ∧ IsForwardSolution b eigval φ ρ σ T u ∧
    |⟪b 0, u t₀⟫_ℝ| = d₀ ∧ |⟪b 0, u t₁⟫_ℝ| = d₁

end SpectralDefs

section HankelAndJacobian

/-- Hankel contour integrand
$F(\xi, \rho) = \frac{1}{2\pi i \lambda^\sigma \rho t^\rho}
\frac{e^{\xi^{1/\rho}} \xi}{\xi + \lambda^\sigma t^\rho}$. -/
noncomputable def hankelKernel (lam σ t : ℝ) (ξ : ℂ) (ρ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I * ((lam ^ σ : ℝ) : ℂ) * (ρ : ℂ) *
    ((t ^ ρ : ℝ) : ℂ))) *
    (Complex.exp (ξ ^ ((1 / ρ : ℝ) : ℂ)) * ξ / (ξ + ((lam ^ σ * t ^ ρ : ℝ) : ℂ)))

/-- Definitional unfolding of `hankelKernel`. -/
lemma hankelKernel_def (lam σ t : ℝ) (ξ : ℂ) (ρ : ℝ) :
    hankelKernel lam σ t ξ ρ =
      (1 / (2 * (Real.pi : ℂ) * Complex.I * ((lam ^ σ : ℝ) : ℂ) * (ρ : ℂ) *
        ((t ^ ρ : ℝ) : ℂ))) *
        (Complex.exp (ξ ^ ((1 / ρ : ℝ) : ℂ)) * ξ / (ξ + ((lam ^ σ * t ^ ρ : ℝ) : ℂ))) := rfl

/-- Upper Hankel ray integral
$f_+(\rho) = e^{i\beta} \int_1^\infty F(s e^{i\beta}, \rho)\,\mathrm{d}s$
with $\beta = \frac{3\pi}{4}\rho$. -/
noncomputable def hankelRayPlus (lam σ t ρ : ℝ) : ℂ :=
  let β : ℂ := ((3 * Real.pi / 4 * ρ : ℝ) : ℂ)
  Complex.exp (Complex.I * β) *
    ∫ s in Set.Ioi (1 : ℝ),
      hankelKernel lam σ t ((s : ℂ) * Complex.exp (Complex.I * β)) ρ

/-- Definitional unfolding of `hankelRayPlus`. -/
lemma hankelRayPlus_def (lam σ t ρ : ℝ) :
    hankelRayPlus lam σ t ρ =
      let β : ℂ := ((3 * Real.pi / 4 * ρ : ℝ) : ℂ)
      Complex.exp (Complex.I * β) *
        ∫ s in Set.Ioi (1 : ℝ),
          hankelKernel lam σ t ((s : ℂ) * Complex.exp (Complex.I * β)) ρ := rfl

/-- Lower Hankel ray integral
$f_-(\rho) = e^{-i\beta} \int_1^\infty F(s e^{-i\beta}, \rho)\,\mathrm{d}s$
with $\beta = \frac{3\pi}{4}\rho$. -/
noncomputable def hankelRayMinus (lam σ t ρ : ℝ) : ℂ :=
  let β : ℂ := ((3 * Real.pi / 4 * ρ : ℝ) : ℂ)
  Complex.exp (-Complex.I * β) *
    ∫ s in Set.Ioi (1 : ℝ),
      hankelKernel lam σ t ((s : ℂ) * Complex.exp (-Complex.I * β)) ρ

/-- Definitional unfolding of `hankelRayMinus`. -/
lemma hankelRayMinus_def (lam σ t ρ : ℝ) :
    hankelRayMinus lam σ t ρ =
      let β : ℂ := ((3 * Real.pi / 4 * ρ : ℝ) : ℂ)
      Complex.exp (-Complex.I * β) *
        ∫ s in Set.Ioi (1 : ℝ),
          hankelKernel lam σ t ((s : ℂ) * Complex.exp (-Complex.I * β)) ρ := rfl

/-- Circular Hankel arc integral
$g(\rho) = i\beta \int_{-1}^1 F(e^{i\beta s}, \rho) e^{i\beta s}\,\mathrm{d}s$
with $\beta = \frac{3\pi}{4}\rho$. -/
noncomputable def hankelArc (lam σ t ρ : ℝ) : ℂ :=
  let β : ℂ := ((3 * Real.pi / 4 * ρ : ℝ) : ℂ)
  Complex.I * β *
    ∫ s in (-1 : ℝ)..(1 : ℝ),
      hankelKernel lam σ t (Complex.exp (Complex.I * β * (s : ℂ))) ρ *
        Complex.exp (Complex.I * β * (s : ℂ))

/-- Definitional unfolding of `hankelArc`. -/
lemma hankelArc_def (lam σ t ρ : ℝ) :
    hankelArc lam σ t ρ =
      let β : ℂ := ((3 * Real.pi / 4 * ρ : ℝ) : ℂ)
      Complex.I * β *
        ∫ s in (-1 : ℝ)..(1 : ℝ),
          hankelKernel lam σ t (Complex.exp (Complex.I * β * (s : ℂ))) ρ *
            Complex.exp (Complex.I * β * (s : ℂ)) := rfl

/-- Principal asymptotic term $p(\rho, \sigma, t) = \frac{1}{\Gamma(1 - \rho)\lambda^\sigma t^\rho}$
in the Hankel decomposition of $E_\rho(-\lambda^\sigma t^\rho)$. -/
noncomputable def mlPrincipalPart (lam σ t ρ : ℝ) : ℝ :=
  1 / (Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ)

/-- Definitional unfolding of `mlPrincipalPart`. -/
lemma mlPrincipalPart_def (lam σ t ρ : ℝ) :
    mlPrincipalPart lam σ t ρ = 1 / (Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ) := rfl

/-- Hankel remainder term
$q(\rho, \sigma, t) = -\int_{\delta(1; \beta)} F(\xi, \rho)\,\mathrm{d}\xi =
f_-(\rho) - f_+(\rho) - g(\rho)$. -/
noncomputable def mlRemainderPart (lam σ t ρ : ℝ) : ℂ :=
  hankelRayMinus lam σ t ρ - hankelRayPlus lam σ t ρ - hankelArc lam σ t ρ

/-- Definitional unfolding of `mlRemainderPart`. -/
lemma mlRemainderPart_def (lam σ t ρ : ℝ) :
    mlRemainderPart lam σ t ρ =
      hankelRayMinus lam σ t ρ - hankelRayPlus lam σ t ρ - hankelArc lam σ t ρ := rfl

/-- Jacobian determinant
$\mathbb{D}(\rho, \sigma) = \det \frac{\partial (E_\rho(-\lambda_1^\sigma t_0^\rho),
E_\rho(-\lambda_1^\sigma t_1^\rho))}{\partial (\rho, \sigma)}$
of the two-time observation map. -/
noncomputable def inverseJacobianDet (lam t₀ t₁ ρ σ : ℝ) : ℝ :=
  let f : ℝ → ℝ → ℝ → ℝ := fun r s t ↦ Real.mittagLefflerOne r (-lam ^ s * t ^ r)
  deriv (fun r ↦ f r σ t₀) ρ * deriv (fun s ↦ f ρ s t₁) σ -
    deriv (fun s ↦ f ρ s t₀) σ * deriv (fun r ↦ f r σ t₁) ρ

/-- Definitional unfolding of `inverseJacobianDet`. -/
lemma inverseJacobianDet_def (lam t₀ t₁ ρ σ : ℝ) :
    inverseJacobianDet lam t₀ t₁ ρ σ =
      deriv (fun r ↦ Real.mittagLefflerOne r (-lam ^ σ * t₀ ^ r)) ρ *
        deriv (fun s ↦ Real.mittagLefflerOne ρ (-lam ^ s * t₁ ^ ρ)) σ -
      deriv (fun s ↦ Real.mittagLefflerOne ρ (-lam ^ s * t₀ ^ ρ)) σ *
        deriv (fun r ↦ Real.mittagLefflerOne r (-lam ^ σ * t₁ ^ r)) ρ := rfl

end HankelAndJacobian

end Papers.arxiv_2404_10403
