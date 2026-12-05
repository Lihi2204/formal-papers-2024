module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Yosef Rinott, Tomer Shoham,
   "Random Circuit Sampling: Fourier Expansion and Statistics", arXiv:2404.00935 (v1),
   https://arxiv.org/abs/2404.00935. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Convolution
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Geometry.Convex.ConvexSpace.NNReal

/-!
# Fourier–Walsh Expansion and Noise Models for Random Circuit Sampling

Formalizes Sections 1, 2.1, 2.2, 2.3, 3, 4.4, and 5.2 of Kalai, Rinott, and Shoham
(`arXiv:2404.00935v1`): Fourier–Walsh characters, inner products, convolutions, and the noise
operator $T_\rho$ on the Boolean cube $\Omega_n = \{0, 1\}^n$ (`Fin n → Bool`); Born-rule quantum
circuit distributions; Google's basic depolarizing noise model; Formula (77) gate-and-readout
fidelity prediction; symmetric bit-flip readout noise; the two-parameter noise model
$s\,T_{1-2q}(\mathcal{P}_C) + (1 - s)/2^n$; and the decomposition into primary and secondary
readout signals.

## Main declarations

- `Papers.arxiv_2404_00935.walshChar_eq_neg_one_pow_sum`,
  `Papers.arxiv_2404_00935.walshChar_eq_prod_pmOne`,
  `Papers.arxiv_2404_00935.prop_fourierCoeff_noiseOp`,
  `Papers.arxiv_2404_00935.noiseOp_fin_one_false`,
  `Papers.arxiv_2404_00935.noiseOp_fin_one_true`: bitstring $\{0,1\}^n$ and $\{\pm 1\}^n$
  representations of Walsh characters, the $n = 1$ calculation, and Proposition 2.1
  ($\widehat{T_\rho f}(S) = \rho^{|S|}\,\widehat{f}(S)$).
- `Papers.arxiv_2404_00935.bornRuleDist`, `Papers.arxiv_2404_00935.bornRuleSimplex`,
  `Papers.arxiv_2404_00935.uniformCubeSimplex`, `Papers.arxiv_2404_00935.formula77`:
  Born-rule circuit distributions on $\Omega_n$, uniform bitstring distribution, and Formula (77).
- `Papers.arxiv_2404_00935.googleNoiseDist`, `Papers.arxiv_2404_00935.googleNoiseSimplex`,
  `Papers.arxiv_2404_00935.fourierCoeff_googleNoiseDist_empty`,
  `Papers.arxiv_2404_00935.fourierCoeff_googleNoiseDist_of_nonempty`: Google's basic noise model
  and its Walsh–Fourier spectrum.
- `Papers.arxiv_2404_00935.twoParamNoiseDist`, `Papers.arxiv_2404_00935.twoParamNoiseSimplex`,
  `Papers.arxiv_2404_00935.fourierCoeff_twoParamNoiseDist_empty`,
  `Papers.arxiv_2404_00935.fourierCoeff_twoParamNoiseDist_of_nonempty`: two-parameter noise
  model $s\,T_{1-2q}(P) + (1 - s)/2^n$ and exponential degree-$|S|$ Walsh–Fourier attenuation.
- `Papers.arxiv_2404_00935.paperSecondarySignal`,
  `Papers.arxiv_2404_00935.unnormReadoutSignal`, `Papers.arxiv_2404_00935.condReadoutDist`,
  `Papers.arxiv_2404_00935.condReadoutSimplex`,
  `Papers.arxiv_2404_00935.symmReadout_primary_secondary_decomp`,
  `Papers.arxiv_2404_00935.phiRo_eq_phi_mul_inv_pow_sub_one`,
  `Papers.arxiv_2404_00935.altPhi_eq_phi`: secondary readout signal, conditional readout
  distribution, exact mixture decomposition, and $\phi_{\mathrm{ro}}$ / $\mathrm{alt}\text{-}\phi$
  identities.

## Source correspondence

- `main.tex` (`arXiv:2404.00935v1`):
  - Section 1, `\label{e:noise-model-rho}` (lines 195–207): `twoParamNoiseDist`,
    `twoParamNoiseSimplex`.
  - Section 2.1, Proposition 2.1 `\label{e:trho2}`
    (lines 264–369): `walshChar_eq_neg_one_pow_sum`, `walshChar_eq_prod_pmOne`,
    `noiseKernel_hamming_fin`, `noiseOp_sum_kernel_fin`, `noiseOp_fin_one_false`,
    `noiseOp_fin_one_true`, `fourierCoeff_noiseOp_fin_one_empty`,
    `fourierCoeff_noiseOp_fin_one_singleton`, `prop_fourierCoeff_noiseOp`.
  - Section 2.2, `\label{e:77}` (lines 383–445): `bornRuleDist`,
    `bornRuleSimplex`, `googleNoiseDist`, `googleNoiseSimplex`, `formula77`,
    `formula77_uniform_readout`.
  - Section 2.3 `\label{e:secondary}` (line 482), Section 4.4 `\label{e:alt-phi}`,
    `\label{e:symm-readout}` (lines 940–960), and Section 5.2 `\label{eq:phi_ro}`
    (lines 1267–1272): `paperSecondarySignal`, `unnormReadoutSignal`, `condReadoutDist`,
    `condReadoutSimplex`, `symmReadout_primary_secondary_decomp`,
    `phiRo_eq_phi_mul_inv_pow_sub_one`, `altPhi_eq_phi`.
  - Section 3 `\label{s:rcs-four}`, `\label{eq:reference_readout}`
    (lines 528–600): `fourierCoeff_prob_empty`, `fourierCoeff_googleNoiseDist_empty`,
    `fourierCoeff_googleNoiseDist_of_nonempty`, `symmReadout_eq_noiseOp`,
    `fourierCoeff_symmReadout`, `fourierCoeff_twoParamNoiseDist_empty`,
    `fourierCoeff_twoParamNoiseDist_of_nonempty`.

## Formalization Notes

Equation `(7)` (`\label{e:secondary}`, `main.tex:482`) writes
$\mathcal{N}_C^{\mathrm{ro}}(x) = T_{1-2q}(\mathcal{P}_C)(x) - (1 - 2q)^n \mathcal{P}_C(x)$,
whereas under independent per-qubit readout error $q$ the zero-readout-error probability is
$(1 - q)^n$ (`main.tex:1267`) and conditioning on at least one readout error divides by
$1 - (1 - q)^n$ so that `condReadoutDist` is a normalized probability distribution satisfying
Equation `(13)` (`\label{e:symm-readout}`, `main.tex:959`). Both the literal expression
`paperSecondarySignal` and the normalized conditional distribution `condReadoutDist` are formalized
here; see `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_00935

open scoped BigOperators NNReal
open BooleanFunction Convexity
open CommunicationComplexity (boolSign_false boolSign_true)

/-! ### Section 2.1: Fourier–Walsh Basis, Convolutions, and Proposition 2.1 on $\Omega_n$ -/

section Section2FourierWalsh

/-- Sign map $u_i = 1 - 2 x_i \in \{\pm 1\}$ sending bit $0$ (`false`) to $+1$ and bit $1$ (`true`)
to $-1$. -/
def bitToPmOne (b : Bool) : ℝ :=
  1 - 2 * (b.toNat : ℝ)

lemma bitToPmOne_def (b : Bool) : bitToPmOne b = 1 - 2 * (b.toNat : ℝ) := by rfl

@[simp, grind =]
lemma bitToPmOne_false : bitToPmOne false = 1 := by
  simp [bitToPmOne_def]

@[simp, grind =]
lemma bitToPmOne_true : bitToPmOne true = -1 := by
  norm_num [bitToPmOne_def]

/-- Agreement of `CommunicationComplexity.boolSign` with `bitToPmOne`. -/
lemma boolSign_eq_bitToPmOne (b : Bool) :
    CommunicationComplexity.boolSign b = bitToPmOne b := by
  cases b <;> simp [boolSign_false, boolSign_true]

private lemma boolSign_eq_neg_one_pow_toNat (b : Bool) :
    CommunicationComplexity.boolSign b = (-1 : ℝ) ^ b.toNat := by
  cases b <;> simp [boolSign_false, boolSign_true]

/-- Bitstring exponent formula $W_S(x) = (-1)^{\sum_{i \in S} x_i}$ for Walsh–Fourier characters
on $\Omega_n = \{0, 1\}^n$. -/
theorem walshChar_eq_neg_one_pow_sum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x = (-1 : ℝ) ^ (∑ i ∈ S, (x i).toNat) := by
  rw [walshChar_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ boolSign_eq_neg_one_pow_toNat (x i)

/-- Square-free monomial representation $W_S(x) = \prod_{i \in S} (1 - 2 x_i)$ under the variable
change $u_i = 1 - 2 x_i \in \{\pm 1\}$. -/
theorem walshChar_eq_prod_pmOne {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x = ∏ i ∈ S, bitToPmOne (x i) := by
  rw [walshChar_def]
  exact Finset.prod_congr rfl fun i _ ↦ boolSign_eq_bitToPmOne (x i)

/-- Hamming-distance transition probability formula
$B_{\rho, x}(y) = (1/2 + \rho/2)^{n - d_{\mathrm{H}}(x, y)}\,(1/2 - \rho/2)^{d_{\mathrm{H}}(x, y)}$
for the Boolean noise kernel on $\Omega_n$. -/
theorem noiseKernel_hamming_fin {n : ℕ} (ρ : ℝ) (x y : Fin n → Bool) :
    noiseKernel ρ x y =
      (1 / 2 + ρ / 2) ^ (n - hammingDist x y) * (1 / 2 - ρ / 2) ^ hammingDist x y := by
  rw [noiseKernel_eq_pow_hammingDist, Fintype.card_fin]
  congr 2 <;> ring

private lemma univ_boolCube_eq (n : ℕ) :
    (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) := by
  ext x; simp [@Finset.mem_univ _ Pi.instFintype]

private lemma card_boolCube_fin (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

private lemma sum_fin_one_bool (g : (Fin 1 → Bool) → ℝ) :
    (∑ x : Fin 1 → Bool, g x) = g (fun _ ↦ false) + g (fun _ ↦ true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  exact add_comm _ _

/-- Expectation representation $T_\rho(f)(x) = \sum_{y \in \Omega_n} B_{\rho, x}(y)\,f(y)$ of the
noise operator on $\Omega_n$. -/
theorem noiseOp_sum_kernel_fin {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    noiseOp ρ f x = ∑ y : Fin n → Bool, noiseKernel ρ x y * f y := by
  rw [noiseOp_eq_sum_noiseKernel, univ_boolCube_eq]

/-- One-qubit ($n = 1$) empty-set Walsh–Fourier coefficient
$\widehat{f}(\emptyset) = (f(0) + f(1)) / 2$. -/
theorem fourierCoeff_fin_one_empty (f : (Fin 1 → Bool) → ℝ) :
    fourierCoeff f ∅ = (f (fun _ ↦ false) + f (fun _ ↦ true)) / 2 := by
  rw [fourierCoeff_empty, cubeExpect_def, Fintype.card_fin, pow_one, univ_boolCube_eq,
    sum_fin_one_bool]

/-- One-qubit ($n = 1$) singleton Walsh–Fourier coefficient
$\widehat{f}(\{0\}) = (f(0) - f(1)) / 2$. -/
theorem fourierCoeff_fin_one_singleton (f : (Fin 1 → Bool) → ℝ) :
    fourierCoeff f {0} = (f (fun _ ↦ false) - f (fun _ ↦ true)) / 2 := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, Fintype.card_fin, pow_one,
    univ_boolCube_eq, sum_fin_one_bool, walshChar_singleton, walshChar_singleton,
    boolSign_false, boolSign_true]
  ring

/-- One-qubit ($n = 1$) evaluation
$T_\rho(f)(0) = \frac{1 + \rho}{2} f(0) + \frac{1 - \rho}{2} f(1)$. -/
theorem noiseOp_fin_one_false (ρ : ℝ) (f : (Fin 1 → Bool) → ℝ) :
    noiseOp ρ f (fun _ ↦ false) =
      (1 + ρ) / 2 * f (fun _ ↦ false) + (1 - ρ) / 2 * f (fun _ ↦ true) := by
  rw [noiseOp_sum_kernel_fin, sum_fin_one_bool,
    noiseKernel_eq_pow_hammingDist, noiseKernel_eq_pow_hammingDist, Fintype.card_fin]
  have hd0 : hammingDist (fun _ : Fin 1 ↦ false) (fun _ : Fin 1 ↦ false) = 0 := by decide
  have hd1 : hammingDist (fun _ : Fin 1 ↦ false) (fun _ : Fin 1 ↦ true) = 1 := by decide
  rw [hd0, hd1]
  ring

/-- One-qubit ($n = 1$) evaluation
$T_\rho(f)(1) = \frac{1 + \rho}{2} f(1) + \frac{1 - \rho}{2} f(0)$. -/
theorem noiseOp_fin_one_true (ρ : ℝ) (f : (Fin 1 → Bool) → ℝ) :
    noiseOp ρ f (fun _ ↦ true) =
      (1 + ρ) / 2 * f (fun _ ↦ true) + (1 - ρ) / 2 * f (fun _ ↦ false) := by
  rw [noiseOp_sum_kernel_fin, sum_fin_one_bool,
    noiseKernel_eq_pow_hammingDist, noiseKernel_eq_pow_hammingDist, Fintype.card_fin]
  have hd0 : hammingDist (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false) = 1 := by decide
  have hd1 : hammingDist (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ true) = 0 := by decide
  rw [hd0, hd1]
  ring

/-- One-qubit ($n = 1$) empty-set Fourier multiplier identity
$\widehat{T_\rho f}(\emptyset) = \widehat{f}(\emptyset)$. -/
theorem fourierCoeff_noiseOp_fin_one_empty (ρ : ℝ) (f : (Fin 1 → Bool) → ℝ) :
    fourierCoeff (noiseOp ρ f) ∅ = fourierCoeff f ∅ := by
  rw [fourierCoeff_fin_one_empty, fourierCoeff_fin_one_empty,
    noiseOp_fin_one_false, noiseOp_fin_one_true]
  ring

/-- One-qubit ($n = 1$) singleton Fourier multiplier identity
$\widehat{T_\rho f}(\{0\}) = \rho\,\widehat{f}(\{0\})$. -/
theorem fourierCoeff_noiseOp_fin_one_singleton (ρ : ℝ) (f : (Fin 1 → Bool) → ℝ) :
    fourierCoeff (noiseOp ρ f) {0} = ρ * fourierCoeff f {0} := by
  rw [fourierCoeff_fin_one_singleton, fourierCoeff_fin_one_singleton,
    noiseOp_fin_one_false, noiseOp_fin_one_true]
  ring

/-- **Spectral diagonalization of the Boolean noise operator**: for every $f : \Omega_n \to
\mathbb{R}$ and $S \subseteq \{0, \dots, n - 1\}$,
$\widehat{T_\rho f}(S) = \rho^{|S|}\,\widehat{f}(S)$. -/
theorem prop_fourierCoeff_noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S :=
  fourierCoeff_noiseOp ρ f S

end Section2FourierWalsh

/-! ### Section 2.2: Born-Rule Distributions, Uniform Simplex, Google Noise Model, Formula (77) -/

section Section2Models

/-- Construct a `Convexity.StdSimplex ℝ≥0 X` on a finite type `X` from nonnegative real weights
summing to $1$. -/
def mkSimplexOfReal {X : Type*} [Fintype X] (p : X → ℝ) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x : X, p x = 1) : StdSimplex ℝ≥0 X where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ ⟨p x, hp_nonneg x⟩
  nonneg _ := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    ext
    push_cast
    exact hp_sum

@[simp, grind =]
lemma mkSimplexOfReal_weights_coe {X : Type*} [Fintype X] (p : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : X, p x = 1) (x : X) :
    ((mkSimplexOfReal p hp_nonneg hp_sum).weights x : ℝ) = p x := by
  change ((Finsupp.equivFunOnFinite.symm fun y ↦ (⟨p y, hp_nonneg y⟩ : ℝ≥0)) x : ℝ) = p x
  simp

/-- Uniform probability distribution $P_{\mathrm{unif}}(x) = 2^{-n}$ on $\Omega_n$ as an element
of `Convexity.StdSimplex ℝ≥0 (Fin n → Bool)`. -/
def uniformCubeSimplex (n : ℕ) : StdSimplex ℝ≥0 (Fin n → Bool) :=
  mkSimplexOfReal (fun _ ↦ ((2 : ℝ) ^ n)⁻¹) (fun _ ↦ by positivity) (by simp)

lemma uniformCubeSimplex_def (n : ℕ) :
    uniformCubeSimplex n =
      mkSimplexOfReal (fun _ ↦ ((2 : ℝ) ^ n)⁻¹) (fun _ ↦ by positivity) (by simp) := by rfl

@[simp, grind =]
lemma uniformCubeSimplex_weights_coe (n : ℕ) (x : Fin n → Bool) :
    ((uniformCubeSimplex n).weights x : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [uniformCubeSimplex_def, mkSimplexOfReal_weights_coe]

/-- Born-rule probability mass function $\mathcal{P}_C(x) = \|z(x)\|^2$ associated to a complex
state-amplitude vector $z : \Omega_n \to \mathbb{C}$. -/
def bornRuleDist {n : ℕ} (z : (Fin n → Bool) → ℂ) (x : Fin n → Bool) : ℝ :=
  ‖z x‖ ^ 2

lemma bornRuleDist_def {n : ℕ} (z : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    bornRuleDist z x = ‖z x‖ ^ 2 := by rfl

@[simp, grind =]
lemma bornRuleDist_apply {n : ℕ} (z : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    bornRuleDist z x = ‖z x‖ ^ 2 := by rfl

/-- Nonnegativity of `bornRuleDist z x`. -/
lemma bornRuleDist_nonneg {n : ℕ} (z : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    0 ≤ bornRuleDist z x := by
  rw [bornRuleDist_apply]
  exact sq_nonneg ‖z x‖

/-- Bundled `StdSimplex ℝ≥0` probability distribution of a normalized $n$-qubit amplitude vector
$z : \Omega_n \to \mathbb{C}$ satisfying $\sum_{x \in \Omega_n} \|z(x)\|^2 = 1$. -/
def bornRuleSimplex {n : ℕ} (z : (Fin n → Bool) → ℂ)
    (hz : ∑ x : Fin n → Bool, ‖z x‖ ^ 2 = 1) : StdSimplex ℝ≥0 (Fin n → Bool) :=
  mkSimplexOfReal (bornRuleDist z) (bornRuleDist_nonneg z) (by simpa using hz)

lemma bornRuleSimplex_def {n : ℕ} (z : (Fin n → Bool) → ℂ)
    (hz : ∑ x : Fin n → Bool, ‖z x‖ ^ 2 = 1) :
    bornRuleSimplex z hz =
      mkSimplexOfReal (bornRuleDist z) (bornRuleDist_nonneg z) (by simpa using hz) := by rfl

@[simp, grind =]
lemma bornRuleSimplex_weights_coe {n : ℕ} (z : (Fin n → Bool) → ℂ)
    (hz : ∑ x : Fin n → Bool, ‖z x‖ ^ 2 = 1) (x : Fin n → Bool) :
    ((bornRuleSimplex z hz).weights x : ℝ) = ‖z x‖ ^ 2 := by
  rw [bornRuleSimplex_def, mkSimplexOfReal_weights_coe, bornRuleDist_apply]

/-- Google's basic depolarizing noise model
$\mathbf{N}_C(x) = \phi\,P(x) + (1 - \phi)\,2^{-n}$ on $\Omega_n$. -/
def googleNoiseDist {n : ℕ} (φ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  φ * P x + (1 - φ) * ((2 : ℝ) ^ n)⁻¹

lemma googleNoiseDist_def {n : ℕ} (φ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    googleNoiseDist φ P x = φ * P x + (1 - φ) * ((2 : ℝ) ^ n)⁻¹ := by rfl

@[simp, grind =]
lemma googleNoiseDist_apply {n : ℕ} (φ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    googleNoiseDist φ P x = φ * P x + (1 - φ) * ((2 : ℝ) ^ n)⁻¹ := by rfl

/-- Nonnegativity of `googleNoiseDist φ P x` when $\phi \in [0, 1]$ and $P \ge 0$. -/
lemma googleNoiseDist_nonneg {n : ℕ} {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    {P : (Fin n → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x) (x : Fin n → Bool) :
    0 ≤ googleNoiseDist φ P x := by
  rw [googleNoiseDist_apply]
  exact add_nonneg (mul_nonneg hφ0 (hP x)) (mul_nonneg (sub_nonneg.mpr hφ1) (by positivity))

/-- Total mass conservation $\sum_{x \in \Omega_n} \mathbf{N}_C(x) = 1$ when
$\sum_x P(x) = 1$. -/
lemma sum_googleNoiseDist {n : ℕ} (φ : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, googleNoiseDist φ P x = 1 := by
  simp only [googleNoiseDist_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hP,
    Finset.sum_const, Finset.card_univ, card_boolCube_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]
  ring

/-- Bundled `StdSimplex ℝ≥0` probability distribution for Google's basic noise model
$\phi\,w(x) + (1 - \phi)\,2^{-n}$ when $\phi \in [0, 1]$. -/
def googleNoiseSimplex {n : ℕ} (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) : StdSimplex ℝ≥0 (Fin n → Bool) :=
  mkSimplexOfReal (googleNoiseDist φ (fun x ↦ (w.weights x : ℝ)))
    (googleNoiseDist_nonneg hφ0 hφ1 (fun _ ↦ NNReal.coe_nonneg _))
    (sum_googleNoiseDist φ w.sum_coe_weights)

lemma googleNoiseSimplex_def {n : ℕ} (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    googleNoiseSimplex φ hφ0 hφ1 w =
      mkSimplexOfReal (googleNoiseDist φ (fun x ↦ (w.weights x : ℝ)))
        (googleNoiseDist_nonneg hφ0 hφ1 (fun _ ↦ NNReal.coe_nonneg _))
        (sum_googleNoiseDist φ w.sum_coe_weights) := by rfl

@[simp, grind =]
lemma googleNoiseSimplex_weights_coe {n : ℕ} (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) (x : Fin n → Bool) :
    ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ) =
      φ * (w.weights x : ℝ) + (1 - φ) * ((2 : ℝ) ^ n)⁻¹ := by
  rw [googleNoiseSimplex_def, mkSimplexOfReal_weights_coe, googleNoiseDist_apply]

/-- Formula (77) a priori circuit fidelity predictor
$\widehat{\phi} = \prod_{g \in \mathcal{G}_1} (1 - e_g)
\prod_{g \in \mathcal{G}_2} (1 - e_g) \prod_{q \in \mathcal{Q}} (1 - e_q)$. -/
def formula77 {G₁ G₂ Q : Type*} (calG₁ : Finset G₁) (calG₂ : Finset G₂) (calQ : Finset Q)
    (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ) : ℝ :=
  (∏ g ∈ calG₁, (1 - e₁ g)) * (∏ g ∈ calG₂, (1 - e₂ g)) * (∏ q ∈ calQ, (1 - eQ q))

lemma formula77_def {G₁ G₂ Q : Type*} (calG₁ : Finset G₁) (calG₂ : Finset G₂) (calQ : Finset Q)
    (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ) :
    formula77 calG₁ calG₂ calQ e₁ e₂ eQ =
      (∏ g ∈ calG₁, (1 - e₁ g)) * (∏ g ∈ calG₂, (1 - e₂ g)) * (∏ q ∈ calQ, (1 - eQ q)) := by rfl

/-- Under constant per-qubit readout error $e_q = q$ across $n = |\mathcal{Q}|$ qubits, Formula
(77) factors as $\widehat{\phi} = \phi_g (1 - q)^n$, where
$\phi_g = \prod_{g \in \mathcal{G}_1} (1 - e_g) \prod_{g \in \mathcal{G}_2} (1 - e_g)$. -/
theorem formula77_uniform_readout {G₁ G₂ Q : Type*} (calG₁ : Finset G₁) (calG₂ : Finset G₂)
    (calQ : Finset Q) (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (q : ℝ) :
    formula77 calG₁ calG₂ calQ e₁ e₂ (fun _ ↦ q) =
      ((∏ g ∈ calG₁, (1 - e₁ g)) * (∏ g ∈ calG₂, (1 - e₂ g))) * (1 - q) ^ calQ.card := by
  rw [formula77_def, Finset.prod_const]

private lemma mul_le_one_of_Icc {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private lemma prod_one_sub_mem_Icc {α : Type*} (s : Finset α) {e : α → ℝ}
    (he : ∀ a ∈ s, 0 ≤ e a ∧ e a ≤ 1) :
    0 ≤ (∏ a ∈ s, (1 - e a)) ∧ (∏ a ∈ s, (1 - e a)) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have ha := he a (Finset.mem_insert_self a t)
    have ht := ih (fun b hb ↦ he b (Finset.mem_insert_of_mem hb))
    rw [Finset.prod_insert hat]
    exact ⟨mul_nonneg (sub_nonneg.mpr ha.2) ht.1,
      mul_le_one_of_Icc (sub_le_self 1 ha.1) ht.1 ht.2⟩

/-- Formula (77) lies in $[0, 1]$ whenever all individual component error probabilities lie in
$[0, 1]$. -/
theorem formula77_mem_Icc {G₁ G₂ Q : Type*} (calG₁ : Finset G₁) (calG₂ : Finset G₂)
    (calQ : Finset Q) {e₁ : G₁ → ℝ} {e₂ : G₂ → ℝ} {eQ : Q → ℝ}
    (he₁ : ∀ g ∈ calG₁, 0 ≤ e₁ g ∧ e₁ g ≤ 1)
    (he₂ : ∀ g ∈ calG₂, 0 ≤ e₂ g ∧ e₂ g ≤ 1)
    (heQ : ∀ q ∈ calQ, 0 ≤ eQ q ∧ eQ q ≤ 1) :
    0 ≤ formula77 calG₁ calG₂ calQ e₁ e₂ eQ ∧ formula77 calG₁ calG₂ calQ e₁ e₂ eQ ≤ 1 := by
  rw [formula77_def]
  have hp₁ := prod_one_sub_mem_Icc calG₁ he₁
  have hp₂ := prod_one_sub_mem_Icc calG₂ he₂
  have hpQ := prod_one_sub_mem_Icc calQ heQ
  exact ⟨mul_nonneg (mul_nonneg hp₁.1 hp₂.1) hpQ.1,
    mul_le_one_of_Icc (mul_le_one_of_Icc hp₁.2 hp₂.1 hp₂.2) hpQ.1 hpQ.2⟩

end Section2Models

/-! ### Section 3 & Section 5.2: Noise Spectra, Two-Parameter Readout Model, Secondary Signal -/

section Section3ReadoutAndFourier

private lemma sum_noiseOp_eq_one {n : ℕ} (ρ : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, noiseOp ρ P x = 1 := by
  have hexp := cubeExpect_noiseOp ρ P
  rw [cubeExpect_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, hP] at hexp
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact (div_left_inj₀ h2).mp hexp

/-- Empty-set Walsh–Fourier coefficient of any probability distribution on $\Omega_n$ equals
$2^{-n}$. -/
theorem fourierCoeff_prob_empty {n : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    fourierCoeff P ∅ = ((2 : ℝ) ^ n)⁻¹ := by
  rw [fourierCoeff_empty, cubeExpect_def, Fintype.card_fin, div_eq_mul_inv, univ_boolCube_eq,
    hP, one_mul]

/-- Empty-set Walsh–Fourier coefficient of Google's noise model:
$\widehat{N}(\emptyset) = \widehat{P}(\emptyset) = 2^{-n}$. -/
theorem fourierCoeff_googleNoiseDist_empty {n : ℕ} (φ : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    fourierCoeff (googleNoiseDist φ P) ∅ = ((2 : ℝ) ^ n)⁻¹ ∧
      fourierCoeff P ∅ = ((2 : ℝ) ^ n)⁻¹ :=
  ⟨fourierCoeff_prob_empty (sum_googleNoiseDist φ hP), fourierCoeff_prob_empty hP⟩

/-- Nonempty Walsh–Fourier coefficients of Google's noise model: for $S \ne \emptyset$,
$\widehat{N}(S) = \phi\,\widehat{P}(S)$. -/
theorem fourierCoeff_googleNoiseDist_of_nonempty {n : ℕ} (φ : ℝ) (P : (Fin n → Bool) → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    fourierCoeff (googleNoiseDist φ P) S = φ * fourierCoeff P S := by
  have hexp : googleNoiseDist φ P =
      fun x ↦ φ * P x + (1 - φ) * ((2 : ℝ) ^ n)⁻¹ := funext (googleNoiseDist_def φ P)
  rw [hexp, fourierCoeff_add, fourierCoeff_smul, fourierCoeff_const]
  simp [hS]

/-- Symmetric bit-flip readout channel with per-qubit flip rate $q$ equals the noise operator
$T_{1 - 2q}$:
$\sum_{y \in \Omega_n} P(x \oplus y)\,(1 - q)^{n - |y|}\,q^{|y|} = T_{1 - 2q}(P)(x)$. -/
theorem symmReadout_eq_noiseOp {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool,
      P (boolXor x y) *
        ((1 - q) ^ (n - hammingDist y (fun _ ↦ false)) *
          q ^ hammingDist y (fun _ ↦ false))) =
      noiseOp (1 - 2 * q) P x := by
  rw [noiseOp_one_sub_two_mul_eq_sum_boolXor, univ_boolCube_eq]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [bitFlipKernel_def, Fintype.card_fin]

/-- Exponential Walsh–Fourier attenuation under pure symmetric readout noise:
$\widehat{T_{1 - 2q} P}(S) = (1 - 2q)^{|S|}\,\widehat{P}(S)$. -/
theorem fourierCoeff_symmReadout {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (noiseOp (1 - 2 * q) P) S = (1 - 2 * q) ^ S.card * fourierCoeff P S :=
  fourierCoeff_noiseOp (1 - 2 * q) P S

/-- Two-parameter noise model
$M_{s, q}(P)(x) = s\,T_{1 - 2q}(P)(x) + \frac{1 - s}{2^n}$ combining effective gate survival $s$
and effective symmetric readout error $q$. -/
def twoParamNoiseDist {n : ℕ} (s q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  s * noiseOp (1 - 2 * q) P x + (1 - s) * ((2 : ℝ) ^ n)⁻¹

lemma twoParamNoiseDist_def {n : ℕ} (s q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    twoParamNoiseDist s q P x = s * noiseOp (1 - 2 * q) P x + (1 - s) * ((2 : ℝ) ^ n)⁻¹ := by rfl

@[simp, grind =]
lemma twoParamNoiseDist_apply {n : ℕ} (s q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    twoParamNoiseDist s q P x = s * noiseOp (1 - 2 * q) P x + (1 - s) * ((2 : ℝ) ^ n)⁻¹ := by rfl

/-- At $q = 0$, the two-parameter noise model reduces to Google's basic noise model with
fidelity $\phi = s$. -/
@[simp]
theorem twoParamNoiseDist_zero_readout {n : ℕ} (s : ℝ) (P : (Fin n → Bool) → ℝ) :
    twoParamNoiseDist s 0 P = googleNoiseDist s P := by
  ext x
  simp [twoParamNoiseDist_apply, googleNoiseDist_apply, noiseOp_one]

/-- Nonnegativity of `twoParamNoiseDist s q P x` when $s, q \in [0, 1]$ and $P \ge 0$. -/
lemma twoParamNoiseDist_nonneg {n : ℕ} {s q : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {P : (Fin n → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (x : Fin n → Bool) :
    0 ≤ twoParamNoiseDist s q P x := by
  rw [twoParamNoiseDist_apply]
  have hρ : |1 - 2 * q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact add_nonneg (mul_nonneg hs0 (noiseOp_nonneg hρ hP x))
    (mul_nonneg (sub_nonneg.mpr hs1) (by positivity))

/-- Total mass conservation $\sum_{x \in \Omega_n} M_{s, q}(P)(x) = 1$ when
$\sum_x P(x) = 1$. -/
lemma sum_twoParamNoiseDist {n : ℕ} (s q : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, twoParamNoiseDist s q P x = 1 := by
  have heq : twoParamNoiseDist s q P = googleNoiseDist s (noiseOp (1 - 2 * q) P) := by
    ext x; simp [twoParamNoiseDist_apply, googleNoiseDist_apply]
  rw [heq]
  exact sum_googleNoiseDist s (sum_noiseOp_eq_one (1 - 2 * q) hP)

/-- Bundled `StdSimplex ℝ≥0` probability distribution for the two-parameter noise model
$s\,T_{1 - 2q}(w)(x) + (1 - s)\,2^{-n}$ when $s \in [0, 1]$ and $q \in [0, 1]$ (in particular
for $q \in [0, 1/2]$). -/
def twoParamNoiseSimplex {n : ℕ} (s q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    StdSimplex ℝ≥0 (Fin n → Bool) :=
  mkSimplexOfReal (twoParamNoiseDist s q (fun x ↦ (w.weights x : ℝ)))
    (twoParamNoiseDist_nonneg hs0 hs1 hq0 hq1 (fun _ ↦ NNReal.coe_nonneg _))
    (sum_twoParamNoiseDist s q w.sum_coe_weights)

lemma twoParamNoiseSimplex_def {n : ℕ} (s q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    twoParamNoiseSimplex s q hs0 hs1 hq0 hq1 w =
      mkSimplexOfReal (twoParamNoiseDist s q (fun x ↦ (w.weights x : ℝ)))
        (twoParamNoiseDist_nonneg hs0 hs1 hq0 hq1 (fun _ ↦ NNReal.coe_nonneg _))
        (sum_twoParamNoiseDist s q w.sum_coe_weights) := by rfl

@[simp, grind =]
lemma twoParamNoiseSimplex_weights_coe {n : ℕ} (s q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) (x : Fin n → Bool) :
    ((twoParamNoiseSimplex s q hs0 hs1 hq0 hq1 w).weights x : ℝ) =
      s * noiseOp (1 - 2 * q) (fun y ↦ (w.weights y : ℝ)) x + (1 - s) * ((2 : ℝ) ^ n)⁻¹ := by
  rw [twoParamNoiseSimplex_def, mkSimplexOfReal_weights_coe, twoParamNoiseDist_apply]

/-- Empty-set Walsh–Fourier coefficient of the two-parameter noise model equals $2^{-n}$. -/
theorem fourierCoeff_twoParamNoiseDist_empty {n : ℕ} (s q : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    fourierCoeff (twoParamNoiseDist s q P) ∅ = ((2 : ℝ) ^ n)⁻¹ :=
  fourierCoeff_prob_empty (sum_twoParamNoiseDist s q hP)

/-- Nonempty Walsh–Fourier coefficients of the two-parameter / symmetric readout-and-gate noise
model: for $S \ne \emptyset$,
$\widehat{M_{s, q}(P)}(S) = s\,(1 - 2q)^{|S|}\,\widehat{P}(S)$. -/
theorem fourierCoeff_twoParamNoiseDist_of_nonempty {n : ℕ} (s q : ℝ) (P : (Fin n → Bool) → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    fourierCoeff (twoParamNoiseDist s q P) S =
      (s * (1 - 2 * q) ^ S.card) * fourierCoeff P S := by
  have heq : twoParamNoiseDist s q P = googleNoiseDist s (noiseOp (1 - 2 * q) P) := by
    ext x; simp [twoParamNoiseDist_apply, googleNoiseDist_apply]
  rw [heq, fourierCoeff_googleNoiseDist_of_nonempty s _ hS, fourierCoeff_noiseOp]
  ring

/-- Unnormalized secondary readout expression $T_{1 - 2q}(P)(x) - (1 - 2q)^n\,P(x)$. -/
def paperSecondarySignal {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  noiseOp (1 - 2 * q) P x - (1 - 2 * q) ^ n * P x

lemma paperSecondarySignal_def {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    paperSecondarySignal q P x = noiseOp (1 - 2 * q) P x - (1 - 2 * q) ^ n * P x := by rfl

/-- Unnormalized readout-error component $T_{1 - 2q}(P)(x) - (1 - q)^n\,P(x)$, representing the
sub-probability mass of outcomes experiencing at least one readout bit flip. -/
def unnormReadoutSignal {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  noiseOp (1 - 2 * q) P x - (1 - q) ^ n * P x

lemma unnormReadoutSignal_def {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    unnormReadoutSignal q P x = noiseOp (1 - 2 * q) P x - (1 - q) ^ n * P x := by rfl

@[simp, grind =]
lemma unnormReadoutSignal_apply {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    unnormReadoutSignal q P x = noiseOp (1 - 2 * q) P x - (1 - q) ^ n * P x := by rfl

/-- Walsh–Fourier coefficients of `unnormReadoutSignal`:
$\widehat{T_{1 - 2q} P - (1 - q)^n P}(S) = \bigl((1 - 2q)^{|S|} - (1 - q)^n\bigr)\,\widehat{P}(S)$.
-/
theorem fourierCoeff_unnormReadoutSignal {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (unnormReadoutSignal q P) S =
      ((1 - 2 * q) ^ S.card - (1 - q) ^ n) * fourierCoeff P S := by
  have hexp : unnormReadoutSignal q P =
      fun x ↦ noiseOp (1 - 2 * q) P x - (1 - q) ^ n * P x :=
    funext (unnormReadoutSignal_def q P)
  rw [hexp, fourierCoeff_sub, fourierCoeff_noiseOp, fourierCoeff_smul]
  ring

/-- Normalized conditional readout-error distribution
$\mathcal{N}_{C, \mathrm{cond}}^{\mathrm{ro}}(x) =
\frac{T_{1 - 2q}(P)(x) - (1 - q)^n\,P(x)}{1 - (1 - q)^n}$ conditioned on zero gate errors and at
least one readout error. -/
def condReadoutDist {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  unnormReadoutSignal q P x / (1 - (1 - q) ^ n)

lemma condReadoutDist_def {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    condReadoutDist q P x = unnormReadoutSignal q P x / (1 - (1 - q) ^ n) := by rfl

@[simp, grind =]
lemma condReadoutDist_apply {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    condReadoutDist q P x =
      (noiseOp (1 - 2 * q) P x - (1 - q) ^ n * P x) / (1 - (1 - q) ^ n) := by rfl

/-- Expansion of `unnormReadoutSignal` as a sum over nonzero bit-flip masks $y \ne 0$:
$T_{1 - 2q}(P)(x) - (1 - q)^n\,P(x) = \sum_{y \ne 0} P(x \oplus y)\,B_q(y)$. -/
theorem unnormReadoutSignal_eq_sum_ne_false {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    unnormReadoutSignal q P x =
      ∑ y ∈ (Finset.univ : Finset (Fin n → Bool)).erase (fun _ ↦ false),
        P (boolXor x y) * bitFlipKernel q y := by
  rw [unnormReadoutSignal_apply, noiseOp_one_sub_two_mul_eq_sum_boolXor, univ_boolCube_eq,
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n → Bool)) _
        (Finset.mem_univ (fun _ : Fin n ↦ false))]
  have h0 : P (boolXor x (fun _ : Fin n ↦ false)) * bitFlipKernel q (fun _ : Fin n ↦ false) =
      (1 - q) ^ n * P x := by
    rw [boolXor_false_right, bitFlipKernel_def, hammingDist_self, Fintype.card_fin, Nat.sub_zero,
      pow_zero, mul_one, mul_comm]
  rw [h0]
  ring

/-- Nonnegativity of `condReadoutDist q P x` when $n \ge 1$, $q \in (0, 1]$, and $P \ge 0$. -/
theorem condReadoutDist_nonneg {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {P : (Fin n → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x) (x : Fin n → Bool) :
    0 ≤ condReadoutDist q P x := by
  rw [condReadoutDist_def, unnormReadoutSignal_eq_sum_ne_false]
  have hnum : 0 ≤ ∑ y ∈ (Finset.univ : Finset (Fin n → Bool)).erase (fun _ ↦ false),
      P (boolXor x y) * bitFlipKernel q y :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP _) (bitFlipKernel_nonneg hq0.le hq1 y)
  have hpow : (1 - q) ^ n < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hq1) (by linarith) (Nat.ne_of_gt hn)
  exact div_nonneg hnum (sub_pos.mpr hpow).le

/-- Normalization $\sum_{x \in \Omega_n} \mathcal{N}_{C, \mathrm{cond}}^{\mathrm{ro}}(x) = 1$
when $n \ge 1$, $q \in (0, 1]$, and $\sum_x P(x) = 1$. -/
theorem sum_condReadoutDist {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {P : (Fin n → Bool) → ℝ} (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, condReadoutDist q P x = 1 := by
  have hpow : (1 - q) ^ n < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hq1) (by linarith) (Nat.ne_of_gt hn)
  have hden : 1 - (1 - q) ^ n ≠ 0 := (sub_pos.mpr hpow).ne'
  simp_rw [condReadoutDist_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_noiseOp_eq_one (1 - 2 * q) hP,
    ← Finset.mul_sum, hP, mul_one, mul_inv_cancel₀ hden]

/-- Bundled `StdSimplex ℝ≥0` probability distribution for `condReadoutDist` when $n \ge 1$ and
$q \in (0, 1]$. -/
def condReadoutSimplex {n : ℕ} (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) : StdSimplex ℝ≥0 (Fin n → Bool) :=
  mkSimplexOfReal (condReadoutDist q (fun x ↦ (w.weights x : ℝ)))
    (condReadoutDist_nonneg hn hq0 hq1 (fun _ ↦ NNReal.coe_nonneg _))
    (sum_condReadoutDist hn hq0 hq1 w.sum_coe_weights)

lemma condReadoutSimplex_def {n : ℕ} (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    condReadoutSimplex hn q hq0 hq1 w =
      mkSimplexOfReal (condReadoutDist q (fun x ↦ (w.weights x : ℝ)))
        (condReadoutDist_nonneg hn hq0 hq1 (fun _ ↦ NNReal.coe_nonneg _))
        (sum_condReadoutDist hn hq0 hq1 w.sum_coe_weights) := by rfl

@[simp, grind =]
lemma condReadoutSimplex_weights_coe {n : ℕ} (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) (x : Fin n → Bool) :
    ((condReadoutSimplex hn q hq0 hq1 w).weights x : ℝ) =
      condReadoutDist q (fun y ↦ (w.weights y : ℝ)) x := by
  rw [condReadoutSimplex_def, mkSimplexOfReal_weights_coe]

/-- **Primary and conditional secondary readout mixture decomposition**: for
$\phi = \phi_g (1 - q)^n$ with $n \ge 1$ and $q \in (0, 1]$,
$\phi\,P(x) + (\phi_g - \phi)\,\mathcal{N}_{C, \mathrm{cond}}^{\mathrm{ro}}(x) +
(1 - \phi_g)\,2^{-n} = \phi_g\,T_{1 - 2q}(P)(x) + (1 - \phi_g)\,2^{-n}$. -/
theorem symmReadout_primary_secondary_decomp {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (φg : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    let φ := φg * (1 - q) ^ n
    φ * P x + (φg - φ) * condReadoutDist q P x + (1 - φg) * ((2 : ℝ) ^ n)⁻¹ =
      twoParamNoiseDist φg q P x := by
  have hpow : (1 - q) ^ n < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hq1) (by linarith) (Nat.ne_of_gt hn)
  have hden : 1 - (1 - q) ^ n ≠ 0 := (sub_pos.mpr hpow).ne'
  dsimp only
  rw [condReadoutDist_apply, twoParamNoiseDist_apply]
  field_simp [hden]
  ring

/-- Relation $\phi_{\mathrm{ro}} = \phi\,\bigl((1 - q)^{-n} - 1\bigr)$ between
$\phi_{\mathrm{ro}} = \phi_g - \phi$ and $\phi = \phi_g (1 - q)^n$ for $q < 1$. -/
theorem phiRo_eq_phi_mul_inv_pow_sub_one {n : ℕ} {q : ℝ} (hq1 : q < 1) (φg : ℝ) :
    let φ := φg * (1 - q) ^ n
    let φro := φg - φ
    φro = φ * (((1 - q) ^ n)⁻¹ - 1) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
  have hpow : (1 - q) ^ n ≠ 0 := pow_ne_zero n h1q
  dsimp only
  field_simp [hpow]

/-- Alternative secondary-signal fidelity identity
$\mathrm{alt}\text{-}\phi := \phi_{\mathrm{ro}} / \bigl((1 - q)^{-n} - 1\bigr) = \phi$
when $\phi = \phi_g (1 - q)^n$, $\phi_{\mathrm{ro}} = \phi_g - \phi$, $n \ge 1$, and
$q \in (0, 1)$. -/
theorem altPhi_eq_phi {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (φg : ℝ) :
    let φ := φg * (1 - q) ^ n
    let φro := φg - φ
    φro / (((1 - q) ^ n)⁻¹ - 1) = φ := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hpow_pos : 0 < (1 - q) ^ n := pow_pos h1q_pos n
  have hpow_lt : (1 - q) ^ n < 1 :=
    pow_lt_one₀ h1q_pos.le (by linarith) (Nat.ne_of_gt hn)
  have hinv_gt : 1 < ((1 - q) ^ n)⁻¹ := one_lt_inv₀ hpow_pos |>.mpr hpow_lt
  have hden : ((1 - q) ^ n)⁻¹ - 1 ≠ 0 := (sub_pos.mpr hinv_gt).ne'
  dsimp only
  rw [phiRo_eq_phi_mul_inv_pow_sub_one hq1 φg, mul_div_cancel_right₀ _ hden]

end Section3ReadoutAndFourier

end Papers.arxiv_2404_00935
