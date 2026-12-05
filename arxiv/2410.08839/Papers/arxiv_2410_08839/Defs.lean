module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Agustin, Xavier Mestre, "Exploiting
   Multiple Polarizations in Extra Large Holographic MIMO", arXiv:2410.08839 (v1),
   https://arxiv.org/abs/2410.08839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Polarized Extra Large Holographic MIMO

Formalizes all standing system, channel, signal, capacity, and asymptotic geometric definitions from
Adrian Agustin and Xavier Mestre, *"Exploiting Multiple Polarizations in Extra Large Holographic
MIMO"* (`arXiv:2410.08839v1`).

## Main declarations

- **Array geometry and Green-function model** (`sec:system_model`): `UlaIdx`, `TxIdx`, `propVec`,
  `distSq`, `elemDist`, `dInf`, `alphaCoeff`, `betaCoeff`, `perpProj`, `reactiveMatrix`,
  `greenKernelMat`, `elemChannelMat`, `rotatedElemChannelMat`, `polSubmatrix`, `upaChannelMat`,
  `multiRxChannelMat`, `radiativeErrorMat`.
- **Gramians, SNR scaling, and waterfilling rate** (`sec:NumStreams`): `channelGramian`,
  `radiativeGramian`, `centerDist`, `normGramian`, `scaledTxPower`, `snr0`, `mimoRate`, `snrTh1`,
  `snrTh2`, `activeStreams3`.
- **ULA holographic quantities** (`sec:ULA`, `sec:proofsPropsULA`): `ulaFiniteSum2`–`ulaFiniteSum6`,
  `ulaPsi2`–`ulaPsi6`, `ulaAsymGram3x3`, `ulaAsymGram2x3`.
- **UPA holographic geometry and asymptotic Gramians** (`sec:UPA`, `sec:UPA3x32x3`): vertex
  distances `upaVertexDistPP`, `upaVertexDistPM`, `upaVertexDistMP`, `upaVertexDistMM`; edge view
  angles `upaGammaXPlus`, `upaGammaXMinus`, `upaGammaYPlus`, `upaGammaYMinus`; dihedral cosines
  and sines `upaCosXPlus`..`upaSinYMinus`, `upaBetaXPlus`..`upaBetaYMinus`; corner factors
  `upaSigmaPP`..`upaSigmaMM`; `upaPhi2`, `upaPsi2`–`upaPsi6`, `upaAsymGram3x3`, `upaAsymGram2x3`,
  and the singularity-free algebraic form `upaAsymGram2x3Smooth`.

## Source correspondence

- `bare_jrnl_Oct24.tex`: Section II,
  Lemma 1, Remark 1, Section III, Section IV, and Appendices
  A–C.

## Formalization Notes

- For `upaGammaYMinus`, the compiled inline display at `bare_jrnl_Oct24.tex:1369-1372` misprints
  `(L_x - x_0)^2` inside the denominator; `upaGammaYMinus` follows `fig:Angles` and Appendices
  A–C with `(L_x + x_0)^2` (`upaGammaYMinusText` captures the literal display misprint).
- For `upaPsi6`, the compiled display at `bare_jrnl_Oct24.tex:2769` misprints `R^2(x) - y_0^2`
  in the second-term numerator instead of `R^2(x) + L_y^2 - 2 y_0^2`; `upaPsi6` carries the
  exact integral expression matching `ulaPsi6` at `x = x_0 = 0` (`upaPsi6Text` records the
  literal display formula).
-/

public section

noncomputable section

open PaperLib
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2410_08839

/-! ### 1. Array Indexing and Propagation Geometry (`sec:system_model`) -/

section Geometry

/-- Symmetric 1D antenna index type `{-N, ..., N}` of cardinality `2 * N + 1`. -/
abbrev UlaIdx (N : ℕ) : Type := ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- 2D UPA antenna index type `{-K, ..., K} × {-M, ..., M}` of cardinality `(2K + 1)(2M + 1)`. -/
abbrev TxIdx (K M : ℕ) : Type := UlaIdx K × UlaIdx M

/-- Nonemptiness of the symmetric 1D antenna index `UlaIdx N` (witnessed by `0`). -/
instance instNonemptyUlaIdx (N : ℕ) : Nonempty (UlaIdx N) :=
  ⟨⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩

theorem card_ulaIdx (N : ℕ) : Fintype.card (UlaIdx N) = 2 * N + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

theorem card_txIdx (K M : ℕ) :
    Fintype.card (TxIdx K M) = (2 * K + 1) * (2 * M + 1) := by
  rw [Fintype.card_prod, card_ulaIdx, card_ulaIdx]

/-- Position vector `r_{k,m} = (k Δ_T - x₀, m Δ_T - y₀, -z₀)^T` from receiver `(x₀, y₀, z₀)` to
the `(k, m)`-th transmit dipole element at `(k Δ_T, m Δ_T, 0)`. -/
def propVec (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) : Fin 3 → ℝ :=
  ![(k : ℝ) * Δ_T - x₀, (m : ℝ) * Δ_T - y₀, -z₀]

lemma propVec_def (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    propVec Δ_T x₀ y₀ z₀ k m = ![(k : ℝ) * Δ_T - x₀, (m : ℝ) * Δ_T - y₀, -z₀] := by rfl

@[simp, grind =] theorem propVec_zero (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    propVec Δ_T x₀ y₀ z₀ k m 0 = (k : ℝ) * Δ_T - x₀ := by rfl

@[simp, grind =] theorem propVec_one (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    propVec Δ_T x₀ y₀ z₀ k m 1 = (m : ℝ) * Δ_T - y₀ := by rfl

@[simp, grind =] theorem propVec_two (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    propVec Δ_T x₀ y₀ z₀ k m 2 = -z₀ := by rfl

/-- Squared Euclidean distance `r_{k,m}^2 = (k Δ_T - x₀)^2 + (m Δ_T - y₀)^2 + z₀^2`. -/
def distSq (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) : ℝ :=
  ((k : ℝ) * Δ_T - x₀) ^ 2 + ((m : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2

lemma distSq_def (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    distSq Δ_T x₀ y₀ z₀ k m =
      ((k : ℝ) * Δ_T - x₀) ^ 2 + ((m : ℝ) * Δ_T - y₀) ^ 2 + z₀ ^ 2 := by rfl

theorem distSq_eq_sum (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    distSq Δ_T x₀ y₀ z₀ k m = ∑ i : Fin 3, (propVec Δ_T x₀ y₀ z₀ k m i) ^ 2 := by
  rw [Fin.sum_univ_three]
  simp [distSq_def]

theorem distSq_pos {z₀ : ℝ} (hz : 0 < z₀) (Δ_T x₀ y₀ : ℝ) (k m : ℤ) :
    0 < distSq Δ_T x₀ y₀ z₀ k m := by
  rw [distSq_def]; positivity

/-- Euclidean distance `r_{k,m} = ‖r_{k,m}‖` from receiver `(x₀, y₀, z₀)` to element `(k, m)`. -/
def elemDist (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) : ℝ :=
  Real.sqrt (distSq Δ_T x₀ y₀ z₀ k m)

lemma elemDist_def (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    elemDist Δ_T x₀ y₀ z₀ k m = Real.sqrt (distSq Δ_T x₀ y₀ z₀ k m) := by rfl

theorem elemDist_nonneg (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    0 ≤ elemDist Δ_T x₀ y₀ z₀ k m :=
  Real.sqrt_nonneg _

theorem elemDist_pos {z₀ : ℝ} (hz : 0 < z₀) (Δ_T x₀ y₀ : ℝ) (k m : ℤ) :
    0 < elemDist Δ_T x₀ y₀ z₀ k m :=
  Real.sqrt_pos.mpr (distSq_pos hz Δ_T x₀ y₀ k m)

@[simp] theorem elemDist_sq (Δ_T x₀ y₀ z₀ : ℝ) (k m : ℤ) :
    elemDist Δ_T x₀ y₀ z₀ k m ^ 2 = distSq Δ_T x₀ y₀ z₀ k m := by
  rw [elemDist_def, Real.sq_sqrt]
  rw [distSq_def]; positivity

/-- Minimum distance `d_inf = inf_{k,m} r_{k,m}` between the UPA and the receiver. -/
def dInf (K M : ℕ) (Δ_T x₀ y₀ z₀ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun km : TxIdx K M ↦ elemDist Δ_T x₀ y₀ z₀ km.1.1 km.2.1)

lemma dInf_def (K M : ℕ) (Δ_T x₀ y₀ z₀ : ℝ) :
    dInf K M Δ_T x₀ y₀ z₀ =
      Finset.univ.inf' Finset.univ_nonempty
        (fun km : TxIdx K M ↦ elemDist Δ_T x₀ y₀ z₀ km.1.1 km.2.1) := by rfl

theorem dInf_le (K M : ℕ) (Δ_T x₀ y₀ z₀ : ℝ) (km : TxIdx K M) :
    dInf K M Δ_T x₀ y₀ z₀ ≤ elemDist Δ_T x₀ y₀ z₀ km.1.1 km.2.1 :=
  Finset.inf'_le _ (Finset.mem_univ km)

theorem dInf_pos {z₀ : ℝ} (hz : 0 < z₀) (K M : ℕ) (Δ_T x₀ y₀ : ℝ) :
    0 < dInf K M Δ_T x₀ y₀ z₀ := by
  rw [dInf_def, Finset.lt_inf'_iff]
  exact fun km _ ↦ elemDist_pos hz Δ_T x₀ y₀ km.1.1 km.2.1

theorem dInf_eq_sInf (K M : ℕ) (Δ_T x₀ y₀ z₀ : ℝ) :
    dInf K M Δ_T x₀ y₀ z₀ =
      sInf (Set.range fun km : TxIdx K M ↦ elemDist Δ_T x₀ y₀ z₀ km.1.1 km.2.1) := by
  rw [dInf_def, Finset.inf'_eq_csInf_image]
  simp

/-- Distance `D = √(x₀^2 + y₀^2 + z₀^2)` from the receiver to the array center `(0, 0, 0)`. -/
def centerDist (x₀ y₀ z₀ : ℝ) : ℝ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2)

lemma centerDist_def (x₀ y₀ z₀ : ℝ) :
    centerDist x₀ y₀ z₀ = Real.sqrt (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) := by rfl

theorem centerDist_pos {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ : ℝ) : 0 < centerDist x₀ y₀ z₀ := by
  rw [centerDist_def]; exact Real.sqrt_pos.mpr (by positivity)

@[simp] theorem centerDist_sq (x₀ y₀ z₀ : ℝ) :
    centerDist x₀ y₀ z₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 := by
  rw [centerDist_def, Real.sq_sqrt (by positivity)]

end Geometry

/-! ### 2. Green Function Channel Matrices and Polarization Selection (`sec:system_model`) -/

section ChannelModel

/-- Radiative-plus-reactive Green coefficient
`α(λ, r) = 1 + (j λ 2π r - λ^2) / (2π r)^2`. -/
def alphaCoeff (lam r : ℝ) : ℂ :=
  1 + (Complex.I * (lam : ℂ) * (2 * Real.pi * r : ℝ) - ((lam : ℂ) ^ 2)) /
    (((2 * Real.pi * r : ℝ) : ℂ) ^ 2)

lemma alphaCoeff_def (lam r : ℝ) :
    alphaCoeff lam r =
      1 + (Complex.I * (lam : ℂ) * (2 * Real.pi * r : ℝ) - ((lam : ℂ) ^ 2)) /
        (((2 * Real.pi * r : ℝ) : ℂ) ^ 2) := by rfl

/-- Radiative-plus-reactive Green coefficient
`β(λ, r) = 1 + 3 (j λ 2π r - λ^2) / (2π r)^2`. -/
def betaCoeff (lam r : ℝ) : ℂ :=
  1 + 3 * ((Complex.I * (lam : ℂ) * (2 * Real.pi * r : ℝ) - ((lam : ℂ) ^ 2)) /
    (((2 * Real.pi * r : ℝ) : ℂ) ^ 2))

lemma betaCoeff_def (lam r : ℝ) :
    betaCoeff lam r =
      1 + 3 * ((Complex.I * (lam : ℂ) * (2 * Real.pi * r : ℝ) - ((lam : ℂ) ^ 2)) /
        (((2 * Real.pi * r : ℝ) : ℂ) ^ 2)) := by rfl

/-- Outer product `v v^H` as a complex `3 × 3` matrix for `v : Fin 3 → ℝ`. -/
def vecOuter (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (v i : ℂ) * (v j : ℂ)

lemma vecOuter_def (v : Fin 3 → ℝ) :
    vecOuter v = Matrix.of fun i j ↦ (v i : ℂ) * (v j : ℂ) := by rfl

@[simp, grind =] theorem vecOuter_apply (v : Fin 3 → ℝ) (i j : Fin 3) :
    vecOuter v i j = (v i : ℂ) * (v j : ℂ) := by rfl

/-- Normalized outer product `v v^H / ‖v‖^2` in `ℂ^{3×3}`. -/
def unitOuter (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (((∑ i : Fin 3, (v i) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • vecOuter v

lemma unitOuter_def (v : Fin 3 → ℝ) :
    unitOuter v = (((∑ i : Fin 3, (v i) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • vecOuter v := by rfl

@[simp, grind =] theorem unitOuter_apply (v : Fin 3 → ℝ) (i j : Fin 3) :
    unitOuter v i j =
      (((∑ a : Fin 3, (v a) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((v i : ℂ) * (v j : ℂ)) := by rfl

/-- Orthogonal projection matrix `P^⊥ = I₃ - v v^H / ‖v‖^2` onto the orthogonal complement of
`v`. -/
def perpProj (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) - unitOuter v

lemma perpProj_def (v : Fin 3 → ℝ) :
    perpProj v = (1 : Matrix (Fin 3) (Fin 3) ℂ) - unitOuter v := by rfl

@[simp, grind =] theorem perpProj_apply (v : Fin 3 → ℝ) (i j : Fin 3) :
    perpProj v i j = (if i = j then 1 else 0) - unitOuter v i j := by
  simp [perpProj_def, Matrix.one_apply]

/-- Near-field reactive matrix `\tilde{P} = I₃ - 3 v v^H / ‖v‖^2` appearing in Appendix A. -/
def reactiveMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) - (3 : ℂ) • unitOuter v

lemma reactiveMatrix_def (v : Fin 3 → ℝ) :
    reactiveMatrix v = (1 : Matrix (Fin 3) (Fin 3) ℂ) - (3 : ℂ) • unitOuter v := by rfl

@[simp, grind =] theorem reactiveMatrix_apply (v : Fin 3 → ℝ) (i j : Fin 3) :
    reactiveMatrix v i j = (if i = j then 1 else 0) - 3 * unitOuter v i j := by
  simp [reactiveMatrix_def, Matrix.one_apply]

/-- Full-polarization `3 × 3` matrix
`ℋ_{k,m} = α_{k,m} I₃ - β_{k,m} r_{k,m} r_{k,m}^H / r_{k,m}^2`. -/
def greenKernelMat (Δ_T x₀ y₀ z₀ lam : ℝ) (k m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r := elemDist Δ_T x₀ y₀ z₀ k m
  alphaCoeff lam r • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
    betaCoeff lam r • unitOuter (propVec Δ_T x₀ y₀ z₀ k m)

lemma greenKernelMat_def (Δ_T x₀ y₀ z₀ lam : ℝ) (k m : ℤ) :
    greenKernelMat Δ_T x₀ y₀ z₀ lam k m =
      let r := elemDist Δ_T x₀ y₀ z₀ k m
      alphaCoeff lam r • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        betaCoeff lam r • unitOuter (propVec Δ_T x₀ y₀ z₀ k m) := by rfl

/-- Full-polarization `3 × 3` channel matrix `H_{k,m}` between the `(k, m)`-th dipole and
receiver. -/
def elemChannelMat (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r := elemDist Δ_T x₀ y₀ z₀ k m
  ((xi / ((lam * r : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((2 * Real.pi / lam * r : ℝ) : ℂ))) •
    greenKernelMat Δ_T x₀ y₀ z₀ lam k m

lemma elemChannelMat_def (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ) :
    elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m =
      let r := elemDist Δ_T x₀ y₀ z₀ k m
      ((xi / ((lam * r : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi / lam * r : ℝ) : ℂ))) •
        greenKernelMat Δ_T x₀ y₀ z₀ lam k m := by rfl

/-- Rotated `3 × 3` channel matrix `Q H_{k,m}` for receive frame rotation
`Q : Matrix (Fin 3) (Fin 3) ℝ`. -/
def rotatedElemChannelMat (Q : Matrix (Fin 3) (Fin 3) ℝ) (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ)
    (k m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Q.map Complex.ofReal * elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m

lemma rotatedElemChannelMat_def (Q : Matrix (Fin 3) (Fin 3) ℝ) (Δ_T x₀ y₀ z₀ lam : ℝ)
    (xi : ℂ) (k m : ℤ) :
    rotatedElemChannelMat Q Δ_T x₀ y₀ z₀ lam xi k m =
      Q.map Complex.ofReal * elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m := by rfl

/-- Polarization-selected `r_pol × t_pol` upper-left submatrix `[A]_{1:r_pol, 1:t_pol}`. -/
def polSubmatrix {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin rPol) (Fin tPol) ℂ :=
  A.submatrix (Fin.castLE hr) (Fin.castLE ht)

lemma polSubmatrix_def {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    polSubmatrix ht hr A = A.submatrix (Fin.castLE hr) (Fin.castLE ht) := by rfl

@[simp, grind =] theorem polSubmatrix_apply {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin rPol) (j : Fin tPol) :
    polSubmatrix ht hr A i j = A (Fin.castLE hr i) (Fin.castLE ht j) := by rfl

/-- Stacked UPA channel matrix `H^{t_pol × r_pol} ∈ ℂ^{r_pol × (2K+1)(2M+1)t_pol}`. -/
def upaChannelMat (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) :
    Matrix (Fin rPol) (TxIdx K M × Fin tPol) ℂ :=
  Matrix.of fun i kmj ↦
    polSubmatrix ht hr (elemChannelMat Δ_T x₀ y₀ z₀ lam xi kmj.1.1.1 kmj.1.2.1) i kmj.2

lemma upaChannelMat_def (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) :
    upaChannelMat K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi =
      Matrix.of fun i kmj ↦
        polSubmatrix ht hr (elemChannelMat Δ_T x₀ y₀ z₀ lam xi kmj.1.1.1 kmj.1.2.1) i kmj.2 := by
  rfl

@[simp, grind =] theorem upaChannelMat_apply (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (i : Fin rPol) (kmj : TxIdx K M × Fin tPol) :
    upaChannelMat K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi i kmj =
      polSubmatrix ht hr (elemChannelMat Δ_T x₀ y₀ z₀ lam xi kmj.1.1.1 kmj.1.2.1) i kmj.2 := by
  rfl

/-- Multi-antenna receiver stacked channel matrix (`rem:expand_signal_model`) obtained by stacking
the single-element channel matrices vertically across `N_r` receiver positions. -/
def multiRxChannelMat (N_r K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T lam : ℝ) (xi : ℂ) (rxPos : Fin N_r → ℝ × ℝ × ℝ) :
    Matrix (Fin N_r × Fin rPol) (TxIdx K M × Fin tPol) ℂ :=
  Matrix.of fun ri kmj ↦
    let p := rxPos ri.1
    upaChannelMat K M tPol rPol ht hr Δ_T p.1 p.2.1 p.2.2 lam xi ri.2 kmj

lemma multiRxChannelMat_def (N_r K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T lam : ℝ) (xi : ℂ) (rxPos : Fin N_r → ℝ × ℝ × ℝ) :
    multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos =
      Matrix.of fun ri kmj ↦
        let p := rxPos ri.1
        upaChannelMat K M tPol rPol ht hr Δ_T p.1 p.2.1 p.2.2 lam xi ri.2 kmj := by rfl

@[simp, grind =] theorem multiRxChannelMat_apply (N_r K M tPol rPol : ℕ) (ht : tPol ≤ 3)
    (hr : rPol ≤ 3) (Δ_T lam : ℝ) (xi : ℂ) (rxPos : Fin N_r → ℝ × ℝ × ℝ)
    (ri : Fin N_r × Fin rPol) (kmj : TxIdx K M × Fin tPol) :
    multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos ri kmj =
      let p := rxPos ri.1
      upaChannelMat K M tPol rPol ht hr Δ_T p.1 p.2.1 p.2.2 lam xi ri.2 kmj := by rfl

/-- Radiative approximation error matrix `E_{k,m}^{t_pol × r_pol}` of Lemma 1
(`lemma:radiative`). -/
def radiativeErrorMat {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ) : Matrix (Fin rPol) (Fin rPol) ℂ :=
  let Hsub := polSubmatrix ht hr (elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m)
  let Psub := polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ k m))
  Hsub * Hsubᴴ - (((‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ k m : ℝ) : ℂ) • (Psub * Psubᴴ)

lemma radiativeErrorMat_def {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ) :
    radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi k m =
      let Hsub := polSubmatrix ht hr (elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m)
      let Psub := polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ k m))
      Hsub * Hsubᴴ -
        (((‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ k m : ℝ) : ℂ) • (Psub * Psubᴴ) := by rfl

end ChannelModel

/-! ### 3. Channel Gramians, Reference SNR, Achievable Rate, and DoF (`sec:NumStreams`) -/

section NumStreams

/-- Unnormalized channel Gramian `W_raw = H H^H` for any complex MIMO channel `H`. -/
def channelGramian {r c : Type*} [Fintype c] (H : Matrix r c ℂ) : Matrix r r ℂ :=
  H * Hᴴ

lemma channelGramian_def {r c : Type*} [Fintype c] (H : Matrix r c ℂ) :
    channelGramian H = H * Hᴴ := by rfl

/-- Radiative-approximation Gramian `𝒲^{t_pol × r_pol}` in eq. (894). -/
def radiativeGramian (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) : Matrix (Fin rPol) (Fin rPol) ℂ :=
  ∑ km : TxIdx K M,
    (((‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ km.1.1 km.2.1 : ℝ) : ℂ) •
      (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)) *
        (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)))ᴴ)

lemma radiativeGramian_def (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) :
    radiativeGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi =
      ∑ km : TxIdx K M,
        (((‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ km.1.1 km.2.1 : ℝ) : ℂ) •
          (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)) *
            (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)))ᴴ) := by rfl

/-- Normalized radiative Gramian `W^{t_pol × r_pol}` in eq. (983). -/
def normGramian (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ : ℝ) : Matrix (Fin rPol) (Fin rPol) ℂ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let N := ((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)
  ∑ km : TxIdx K M,
    (((Dsq / (N * distSq Δ_T x₀ y₀ z₀ km.1.1 km.2.1) : ℝ)) : ℂ) •
      (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)) *
        (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)))ᴴ)

lemma normGramian_def (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ : ℝ) :
    normGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let N := ((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)
      ∑ km : TxIdx K M,
        (((Dsq / (N * distSq Δ_T x₀ y₀ z₀ km.1.1 km.2.1) : ℝ)) : ℂ) •
          (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)) *
            (polSubmatrix ht hr (perpProj (propVec Δ_T x₀ y₀ z₀ km.1.1 km.2.1)))ᴴ) := by rfl

/-- Total transmit power scaled inversely with `(2M + 1)(2K + 1) t_pol`. -/
def scaledTxPower (Pbar : ℝ) (K M tPol : ℕ) : ℝ :=
  Pbar / ((((2 * M + 1 : ℕ) : ℝ) * ((2 * K + 1 : ℕ) : ℝ)) * (tPol : ℝ))

lemma scaledTxPower_def (Pbar : ℝ) (K M tPol : ℕ) :
    scaledTxPower Pbar K M tPol =
      Pbar / ((((2 * M + 1 : ℕ) : ℝ) * ((2 * K + 1 : ℕ) : ℝ)) * (tPol : ℝ)) := by rfl

/-- Reference SNR `SNR₀ = (Pbar / (σ^2 t_pol)) |ξ / λ|^2 / D^2` in eq. (967). -/
def snr0 (Pbar σSq : ℝ) (tPol : ℕ) (xi : ℂ) (lam D : ℝ) : ℝ :=
  (Pbar / (σSq * (tPol : ℝ))) * (‖xi‖ / lam) ^ 2 / D ^ 2

lemma snr0_def (Pbar σSq : ℝ) (tPol : ℕ) (xi : ℂ) (lam D : ℝ) :
    snr0 Pbar σSq tPol xi lam D =
      (Pbar / (σSq * (tPol : ℝ))) * (‖xi‖ / lam) ^ 2 / D ^ 2 := by rfl

/-- Achievable rate `log₂ det(I_r + σ^{-2} H F F^H H^H)` (in bits/s/Hz) for precoder `F`. -/
def mimoRate {r c : ℕ} (H : Matrix (Fin r) (Fin c) ℂ) (F : Matrix (Fin c) (Fin r) ℂ)
    (σSq : ℝ) : ℝ :=
  InformationTheory.mimoInstCapacity ((σSq⁻¹ : ℂ) • (H * F * Fᴴ * Hᴴ))

lemma mimoRate_def {r c : ℕ} (H : Matrix (Fin r) (Fin c) ℂ) (F : Matrix (Fin c) (Fin r) ℂ)
    (σSq : ℝ) :
    mimoRate H F σSq =
      InformationTheory.mimoInstCapacity ((σSq⁻¹ : ℂ) • (H * F * Fᴴ * Hᴴ)) := by rfl

/-- First active-stream SNR threshold `SNR_th^(1) = ρ₂⁻¹ - ρ₁⁻¹` (`sec:NumStreams`). -/
def snrTh1 (ρ₁ ρ₂ : ℝ) : ℝ := ρ₂⁻¹ - ρ₁⁻¹

lemma snrTh1_def (ρ₁ ρ₂ : ℝ) : snrTh1 ρ₁ ρ₂ = ρ₂⁻¹ - ρ₁⁻¹ := by rfl

/-- Second active-stream SNR threshold `SNR_th^(2) = 2 ρ₃⁻¹ - ρ₁⁻¹ - ρ₂⁻¹` (`sec:NumStreams`). -/
def snrTh2 (ρ₁ ρ₂ ρ₃ : ℝ) : ℝ := 2 * ρ₃⁻¹ - ρ₁⁻¹ - ρ₂⁻¹

lemma snrTh2_def (ρ₁ ρ₂ ρ₃ : ℝ) : snrTh2 ρ₁ ρ₂ ρ₃ = 2 * ρ₃⁻¹ - ρ₁⁻¹ - ρ₂⁻¹ := by rfl

/-- Number of active streams `n^+ ∈ {1, 2, 3}` when `r_pol = 3` from Section III. -/
def activeStreams3 (ρ : Fin 3 → ℝ) (snr : ℝ) : ℕ :=
  if snr < snrTh1 (ρ 0) (ρ 1) then 1
  else if snr < snrTh2 (ρ 0) (ρ 1) (ρ 2) then 2
  else 3

lemma activeStreams3_def (ρ : Fin 3 → ℝ) (snr : ℝ) :
    activeStreams3 ρ snr =
      if snr < snrTh1 (ρ 0) (ρ 1) then 1
      else if snr < snrTh2 (ρ 0) (ρ 1) (ρ 2) then 2
      else 3 := by rfl

end NumStreams

/-! ### 4. ULA Holographic Quantities (`sec:ULA`, `sec:proofsPropsULA`) -/

section ULA

/-- Finite ULA average `s_M^(k)` for even exponent `k` (`(2M+1)^{-1} ∑_{m=-M}^M r_m^{-k}`). -/
def ulaFiniteSumEven (M : ℕ) (Δ_T y₀ z₀ : ℝ) (k : ℕ) : ℝ :=
  (((2 * M + 1 : ℕ) : ℝ)⁻¹) *
    ∑ m : UlaIdx M, (distSq Δ_T 0 y₀ z₀ 0 m.1) ^ (-((k : ℝ) / 2))

lemma ulaFiniteSumEven_def (M : ℕ) (Δ_T y₀ z₀ : ℝ) (k : ℕ) :
    ulaFiniteSumEven M Δ_T y₀ z₀ k =
      (((2 * M + 1 : ℕ) : ℝ)⁻¹) *
        ∑ m : UlaIdx M, (distSq Δ_T 0 y₀ z₀ 0 m.1) ^ (-((k : ℝ) / 2)) := by rfl

/-- Finite ULA average `s_M^(k)` for odd `k` (`(2M+1)^{-1} ∑_{m=-M}^M (mΔ_T - y₀) r_m^{-(k+1)}`). -/
def ulaFiniteSumOdd (M : ℕ) (Δ_T y₀ z₀ : ℝ) (k : ℕ) : ℝ :=
  (((2 * M + 1 : ℕ) : ℝ)⁻¹) *
    ∑ m : UlaIdx M,
      (((m.1 : ℝ) * Δ_T - y₀) * (distSq Δ_T 0 y₀ z₀ 0 m.1) ^ (-(((k + 1 : ℕ) : ℝ) / 2)))

lemma ulaFiniteSumOdd_def (M : ℕ) (Δ_T y₀ z₀ : ℝ) (k : ℕ) :
    ulaFiniteSumOdd M Δ_T y₀ z₀ k =
      (((2 * M + 1 : ℕ) : ℝ)⁻¹) *
        ∑ m : UlaIdx M,
          (((m.1 : ℝ) * Δ_T - y₀) *
            (distSq Δ_T 0 y₀ z₀ 0 m.1) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) := by rfl

/-- Limit quantity `ψ₂(D, L, θ)` from eq. (1087). -/
def ulaPsi2 (D L θ : ℝ) : ℝ :=
  let ϱ := L / D
  (2 * D ^ 2 * ϱ * Real.cos θ)⁻¹ *
    (Real.arctan ((ϱ - Real.sin θ) / Real.cos θ) +
      Real.arctan ((ϱ + Real.sin θ) / Real.cos θ))

lemma ulaPsi2_def (D L θ : ℝ) :
    ulaPsi2 D L θ =
      let ϱ := L / D
      (2 * D ^ 2 * ϱ * Real.cos θ)⁻¹ *
        (Real.arctan ((ϱ - Real.sin θ) / Real.cos θ) +
          Real.arctan ((ϱ + Real.sin θ) / Real.cos θ)) := by rfl

/-- Limit quantity `ψ₃(D, L, θ)` from `prop:ULA3x3`. -/
def ulaPsi3 (D L θ : ℝ) : ℝ :=
  let ϱ := L / D
  (-(D ^ 3)⁻¹) * (Real.sin θ / ((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2))

lemma ulaPsi3_def (D L θ : ℝ) :
    ulaPsi3 D L θ =
      let ϱ := L / D
      (-(D ^ 3)⁻¹) * (Real.sin θ / ((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2)) := by rfl

/-- Limit quantity `ψ₄(D, L, θ)` from `prop:ULA3x3`. -/
def ulaPsi4 (D L θ : ℝ) : ℝ :=
  let ϱ := L / D
  (2 * D ^ 4 * (Real.cos θ) ^ 2)⁻¹ *
    (((1 + ϱ ^ 2) - 2 * (Real.sin θ) ^ 2) / ((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) +
      D ^ 2 * ulaPsi2 D L θ)

lemma ulaPsi4_def (D L θ : ℝ) :
    ulaPsi4 D L θ =
      let ϱ := L / D
      (2 * D ^ 4 * (Real.cos θ) ^ 2)⁻¹ *
        (((1 + ϱ ^ 2) - 2 * (Real.sin θ) ^ 2) / ((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) +
          D ^ 2 * ulaPsi2 D L θ) := by rfl

/-- Limit quantity `ψ₅(D, L, θ)` from eq. (1176) in `prop:ULA2x3`. -/
def ulaPsi5 (D L θ : ℝ) : ℝ :=
  let ϱ := L / D
  (-(D ^ 5)⁻¹) * (((1 + ϱ ^ 2) * Real.sin θ) / (((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) ^ 2))

lemma ulaPsi5_def (D L θ : ℝ) :
    ulaPsi5 D L θ =
      let ϱ := L / D
      (-(D ^ 5)⁻¹) *
        (((1 + ϱ ^ 2) * Real.sin θ) /
          (((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) ^ 2)) := by rfl

/-- Limit quantity `ψ₆(D, L, θ)` from eq. (1178)–(1183) in `prop:ULA2x3`. -/
def ulaPsi6 (D L θ : ℝ) : ℝ :=
  let ϱ := L / D
  (4 * D ^ 6 * (Real.cos θ) ^ 2)⁻¹ *
    (((1 + ϱ ^ 2) ^ 2 - 4 * (Real.sin θ) ^ 2) /
      (((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) ^ 2)) +
  (3 / (8 * D ^ 6 * (Real.cos θ) ^ 4)) *
    (((1 + ϱ ^ 2) - 2 * (Real.sin θ) ^ 2) / ((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) +
      D ^ 2 * ulaPsi2 D L θ)

lemma ulaPsi6_def (D L θ : ℝ) :
    ulaPsi6 D L θ =
      let ϱ := L / D
      (4 * D ^ 6 * (Real.cos θ) ^ 2)⁻¹ *
        (((1 + ϱ ^ 2) ^ 2 - 4 * (Real.sin θ) ^ 2) /
          (((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) ^ 2)) +
      (3 / (8 * D ^ 6 * (Real.cos θ) ^ 4)) *
        (((1 + ϱ ^ 2) - 2 * (Real.sin θ) ^ 2) / ((1 + ϱ ^ 2) ^ 2 - (2 * ϱ * Real.sin θ) ^ 2) +
          D ^ 2 * ulaPsi2 D L θ) := by rfl

/-- Asymptotic ULA normalized Gramian `\overline{W}^{3×3}` from `prop:ULA3x3`. -/
def ulaAsymGram3x3 (D L θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let dc := D * Real.cos θ
  let p2 := ulaPsi2 D L θ
  let p3 := ulaPsi3 D L θ
  let p4 := ulaPsi4 D L θ
  (((D ^ 2 : ℝ)) : ℂ) • Matrix.of ![![(p2 : ℂ), 0, 0],
    ![0, ((dc ^ 2 * p4 : ℝ) : ℂ), ((dc * p3 : ℝ) : ℂ)],
    ![0, ((dc * p3 : ℝ) : ℂ), ((p2 - dc ^ 2 * p4 : ℝ) : ℂ)]]

lemma ulaAsymGram3x3_def (D L θ : ℝ) :
    ulaAsymGram3x3 D L θ =
      let dc := D * Real.cos θ
      let p2 := ulaPsi2 D L θ
      let p3 := ulaPsi3 D L θ
      let p4 := ulaPsi4 D L θ
      (((D ^ 2 : ℝ)) : ℂ) • Matrix.of ![![(p2 : ℂ), 0, 0],
        ![0, ((dc ^ 2 * p4 : ℝ) : ℂ), ((dc * p3 : ℝ) : ℂ)],
        ![0, ((dc * p3 : ℝ) : ℂ), ((p2 - dc ^ 2 * p4 : ℝ) : ℂ)]] := by rfl

/-- Asymptotic ULA normalized Gramian `\overline{W}^{2×3}` from `prop:ULA2x3`. -/
def ulaAsymGram2x3 (D L θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let dc := D * Real.cos θ
  let p2 := ulaPsi2 D L θ
  let p4 := ulaPsi4 D L θ
  let p5 := ulaPsi5 D L θ
  let p6 := ulaPsi6 D L θ
  (((D ^ 2 : ℝ)) : ℂ) • Matrix.of ![![(p2 : ℂ), 0, 0],
    ![0, ((dc ^ 4 * p6 : ℝ) : ℂ), ((dc ^ 3 * p5 : ℝ) : ℂ)],
    ![0, ((dc ^ 3 * p5 : ℝ) : ℂ), ((dc ^ 2 * p4 - dc ^ 4 * p6 : ℝ) : ℂ)]]

lemma ulaAsymGram2x3_def (D L θ : ℝ) :
    ulaAsymGram2x3 D L θ =
      let dc := D * Real.cos θ
      let p2 := ulaPsi2 D L θ
      let p4 := ulaPsi4 D L θ
      let p5 := ulaPsi5 D L θ
      let p6 := ulaPsi6 D L θ
      (((D ^ 2 : ℝ)) : ℂ) • Matrix.of ![![(p2 : ℂ), 0, 0],
        ![0, ((dc ^ 4 * p6 : ℝ) : ℂ), ((dc ^ 3 * p5 : ℝ) : ℂ)],
        ![0, ((dc ^ 3 * p5 : ℝ) : ℂ), ((dc ^ 2 * p4 - dc ^ 4 * p6 : ℝ) : ℂ)]] := by rfl

end ULA

/-! ### 5. UPA Holographic Geometry and Asymptotic Gramians (`sec:UPA`, `sec:UPA3x32x3`) -/

section UPA

/-- Distance `d_{++}` from receiver to upper-right UPA vertex `(L_x, L_y, 0)`. -/
def upaVertexDistPP (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  Real.sqrt ((L_x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)

/-- Distance `d_{+-}` from receiver to lower-right UPA vertex `(L_x, -L_y, 0)`. -/
def upaVertexDistPM (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  Real.sqrt ((L_x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)

/-- Distance `d_{-+}` from receiver to upper-left UPA vertex `(-L_x, L_y, 0)`. -/
def upaVertexDistMP (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  Real.sqrt ((L_x + x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)

/-- Distance `d_{--}` from receiver to lower-left UPA vertex `(-L_x, -L_y, 0)`. -/
def upaVertexDistMM (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  Real.sqrt ((L_x + x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)

lemma upaVertexDistPP_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistPP L_x L_y x₀ y₀ z₀ =
      Real.sqrt ((L_x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaVertexDistPM_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistPM L_x L_y x₀ y₀ z₀ =
      Real.sqrt ((L_x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaVertexDistMP_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistMP L_x L_y x₀ y₀ z₀ =
      Real.sqrt ((L_x + x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaVertexDistMM_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistMM L_x L_y x₀ y₀ z₀ =
      Real.sqrt ((L_x + x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) := by rfl

/-- Angle `γ_x^+` subtended at the receiver by the upper horizontal edge `y = L_y`. -/
def upaGammaXPlus (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let den := Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2)
  Real.arctan ((L_x - x₀) / den) + Real.arctan ((L_x + x₀) / den)

/-- Angle `γ_x^-` subtended at the receiver by the lower horizontal edge `y = -L_y`. -/
def upaGammaXMinus (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let den := Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2)
  Real.arctan ((L_x - x₀) / den) + Real.arctan ((L_x + x₀) / den)

/-- Angle `γ_y^+` subtended at the receiver by the right vertical edge `x = L_x`. -/
def upaGammaYPlus (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let den := Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)
  Real.arctan ((L_y - y₀) / den) + Real.arctan ((L_y + y₀) / den)

/-- Angle `γ_y^-` subtended at the receiver by the left vertical edge `x = -L_x` (`fig:Angles`). -/
def upaGammaYMinus (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let den := Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2)
  Real.arctan ((L_y - y₀) / den) + Real.arctan ((L_y + y₀) / den)

/-- Literal printed display formula for `γ_y^-` at `bare_jrnl_Oct24.tex:1369-1372` (which
misprints `(L_x - x₀)^2` instead of `(L_x + x₀)^2`). -/
def upaGammaYMinusText (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let den := Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)
  Real.arctan ((L_y - y₀) / den) + Real.arctan ((L_y + y₀) / den)

lemma upaGammaXPlus_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaGammaXPlus L_x L_y x₀ y₀ z₀ =
      Real.arctan ((L_x - x₀) / Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2)) +
        Real.arctan ((L_x + x₀) / Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2)) := by rfl

lemma upaGammaXMinus_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaGammaXMinus L_x L_y x₀ y₀ z₀ =
      Real.arctan ((L_x - x₀) / Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2)) +
        Real.arctan ((L_x + x₀) / Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2)) := by rfl

lemma upaGammaYPlus_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaGammaYPlus L_x L_y x₀ y₀ z₀ =
      Real.arctan ((L_y - y₀) / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)) +
        Real.arctan ((L_y + y₀) / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)) := by rfl

lemma upaGammaYMinus_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaGammaYMinus L_x L_y x₀ y₀ z₀ =
      Real.arctan ((L_y - y₀) / Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2)) +
        Real.arctan ((L_y + y₀) / Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2)) := by rfl

lemma upaGammaYMinusText_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaGammaYMinusText L_x L_y x₀ y₀ z₀ =
      Real.arctan ((L_y - y₀) / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)) +
        Real.arctan ((L_y + y₀) / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)) := by rfl

/-- Cosine `c_x^+ = cos β_x^+` (`sec:UPA`). -/
def upaCosXPlus (L_x x₀ z₀ : ℝ) : ℝ :=
  (L_x - x₀) / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)

/-- Cosine `c_x^- = cos β_x^-` (`sec:UPA`). -/
def upaCosXMinus (L_x x₀ z₀ : ℝ) : ℝ :=
  (L_x + x₀) / Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2)

/-- Cosine `c_y^+ = cos β_y^+` (`sec:UPA`). -/
def upaCosYPlus (L_y y₀ z₀ : ℝ) : ℝ :=
  (L_y - y₀) / Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2)

/-- Cosine `c_y^- = cos β_y^-` (`sec:UPA`). -/
def upaCosYMinus (L_y y₀ z₀ : ℝ) : ℝ :=
  (L_y + y₀) / Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2)

/-- Sine `s_x^+ = sin β_x^+` (`sec:UPA`). -/
def upaSinXPlus (L_x x₀ z₀ : ℝ) : ℝ :=
  z₀ / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2)

/-- Sine `s_x^- = sin β_x^-` (`sec:UPA`). -/
def upaSinXMinus (L_x x₀ z₀ : ℝ) : ℝ :=
  z₀ / Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2)

/-- Sine `s_y^+ = sin β_y^+` (`sec:UPA`). -/
def upaSinYPlus (L_y y₀ z₀ : ℝ) : ℝ :=
  z₀ / Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2)

/-- Sine `s_y^- = sin β_y^-` (`sec:UPA`). -/
def upaSinYMinus (L_y y₀ z₀ : ℝ) : ℝ :=
  z₀ / Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2)

lemma upaCosXPlus_def (L_x x₀ z₀ : ℝ) :
    upaCosXPlus L_x x₀ z₀ = (L_x - x₀) / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaCosXMinus_def (L_x x₀ z₀ : ℝ) :
    upaCosXMinus L_x x₀ z₀ = (L_x + x₀) / Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaCosYPlus_def (L_y y₀ z₀ : ℝ) :
    upaCosYPlus L_y y₀ z₀ = (L_y - y₀) / Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaCosYMinus_def (L_y y₀ z₀ : ℝ) :
    upaCosYMinus L_y y₀ z₀ = (L_y + y₀) / Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaSinXPlus_def (L_x x₀ z₀ : ℝ) :
    upaSinXPlus L_x x₀ z₀ = z₀ / Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaSinXMinus_def (L_x x₀ z₀ : ℝ) :
    upaSinXMinus L_x x₀ z₀ = z₀ / Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaSinYPlus_def (L_y y₀ z₀ : ℝ) :
    upaSinYPlus L_y y₀ z₀ = z₀ / Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2) := by rfl

lemma upaSinYMinus_def (L_y y₀ z₀ : ℝ) :
    upaSinYMinus L_y y₀ z₀ = z₀ / Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2) := by rfl

/-- Dihedral angle `β_x^+` (`fig:Angles`). -/
def upaBetaXPlus (L_x x₀ z₀ : ℝ) : ℝ := Real.arccos (upaCosXPlus L_x x₀ z₀)

/-- Dihedral angle `β_x^-` (`fig:Angles`). -/
def upaBetaXMinus (L_x x₀ z₀ : ℝ) : ℝ := Real.arccos (upaCosXMinus L_x x₀ z₀)

/-- Dihedral angle `β_y^+` (`fig:Angles`). -/
def upaBetaYPlus (L_y y₀ z₀ : ℝ) : ℝ := Real.arccos (upaCosYPlus L_y y₀ z₀)

/-- Dihedral angle `β_y^-` (`fig:Angles`). -/
def upaBetaYMinus (L_y y₀ z₀ : ℝ) : ℝ := Real.arccos (upaCosYMinus L_y y₀ z₀)

lemma upaBetaXPlus_def (L_x x₀ z₀ : ℝ) :
    upaBetaXPlus L_x x₀ z₀ = Real.arccos (upaCosXPlus L_x x₀ z₀) := by rfl

lemma upaBetaXMinus_def (L_x x₀ z₀ : ℝ) :
    upaBetaXMinus L_x x₀ z₀ = Real.arccos (upaCosXMinus L_x x₀ z₀) := by rfl

lemma upaBetaYPlus_def (L_y y₀ z₀ : ℝ) :
    upaBetaYPlus L_y y₀ z₀ = Real.arccos (upaCosYPlus L_y y₀ z₀) := by rfl

lemma upaBetaYMinus_def (L_y y₀ z₀ : ℝ) :
    upaBetaYMinus L_y y₀ z₀ = Real.arccos (upaCosYMinus L_y y₀ z₀) := by rfl

/-- Corner factor `σ^{++} = (L_x - x₀)(L_y - y₀) / d_{++}^2` before `prop:UPA2x3`. -/
def upaSigmaPP (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  ((L_x - x₀) * (L_y - y₀)) / upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ 2

/-- Corner factor `σ^{+-} = (L_x - x₀)(L_y + y₀) / d_{+-}^2` before `prop:UPA2x3`. -/
def upaSigmaPM (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  ((L_x - x₀) * (L_y + y₀)) / upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ 2

/-- Corner factor `σ^{-+} = (L_x + x₀)(L_y - y₀) / d_{-+}^2` before `prop:UPA2x3`. -/
def upaSigmaMP (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  ((L_x + x₀) * (L_y - y₀)) / upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ 2

/-- Corner factor `σ^{--} = (L_x + x₀)(L_y + y₀) / d_{--}^2` before `prop:UPA2x3`. -/
def upaSigmaMM (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  ((L_x + x₀) * (L_y + y₀)) / upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ 2

lemma upaSigmaPP_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaSigmaPP L_x L_y x₀ y₀ z₀ =
      ((L_x - x₀) * (L_y - y₀)) / upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ 2 := by rfl

lemma upaSigmaPM_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaSigmaPM L_x L_y x₀ y₀ z₀ =
      ((L_x - x₀) * (L_y + y₀)) / upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ 2 := by rfl

lemma upaSigmaMP_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaSigmaMP L_x L_y x₀ y₀ z₀ =
      ((L_x + x₀) * (L_y - y₀)) / upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ 2 := by rfl

lemma upaSigmaMM_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaSigmaMM L_x L_y x₀ y₀ z₀ =
      ((L_x + x₀) * (L_y + y₀)) / upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ 2 := by rfl

/-- UPA double integral `Φ₂` from `prop:UPA3x3`. -/
def upaPhi2 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  (4 * L_x * L_y)⁻¹ *
    ∫ x in -L_x..L_x, ∫ y in -L_y..L_y,
      ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹

lemma upaPhi2_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaPhi2 L_x L_y x₀ y₀ z₀ =
      (4 * L_x * L_y)⁻¹ *
        ∫ x in -L_x..L_x, ∫ y in -L_y..L_y,
          ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ := by rfl

/-- Auxiliary 1D slice distance squared `R^2(x) = (x - x₀)^2 + y₀^2 + z₀^2` (`sec:UPA3x32x3`). -/
def upaRxSq (x₀ y₀ z₀ x : ℝ) : ℝ := (x - x₀) ^ 2 + y₀ ^ 2 + z₀ ^ 2

lemma upaRxSq_def (x₀ y₀ z₀ x : ℝ) :
    upaRxSq x₀ y₀ z₀ x = (x - x₀) ^ 2 + y₀ ^ 2 + z₀ ^ 2 := by rfl

/-- Slice function `ψ₂(x)` (`sec:UPA3x32x3`, L2592–2598). -/
def upaPsi2 (L_y x₀ y₀ z₀ x : ℝ) : ℝ :=
  let dxz := Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2)
  (2 * L_y * dxz)⁻¹ * (Real.arctan ((L_y - y₀) / dxz) + Real.arctan ((L_y + y₀) / dxz))

lemma upaPsi2_def (L_y x₀ y₀ z₀ x : ℝ) :
    upaPsi2 L_y x₀ y₀ z₀ x =
      let dxz := Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2)
      (2 * L_y * dxz)⁻¹ *
        (Real.arctan ((L_y - y₀) / dxz) + Real.arctan ((L_y + y₀) / dxz)) := by rfl

/-- Slice function `ψ₃(x)` (`sec:UPA3x32x3`, L2617). -/
def upaPsi3 (L_y x₀ y₀ z₀ x : ℝ) : ℝ :=
  let r2 := upaRxSq x₀ y₀ z₀ x
  (-y₀) / ((L_y ^ 2 + r2) ^ 2 - (2 * L_y * y₀) ^ 2)

lemma upaPsi3_def (L_y x₀ y₀ z₀ x : ℝ) :
    upaPsi3 L_y x₀ y₀ z₀ x =
      let r2 := upaRxSq x₀ y₀ z₀ x
      (-y₀) / ((L_y ^ 2 + r2) ^ 2 - (2 * L_y * y₀) ^ 2) := by rfl

/-- Slice function `ψ₄(x)` (`sec:UPA3x32x3`, L2619–2620). -/
def upaPsi4 (L_y x₀ y₀ z₀ x : ℝ) : ℝ :=
  let r2 := upaRxSq x₀ y₀ z₀ x
  (2 * (r2 - y₀ ^ 2))⁻¹ *
    ((L_y ^ 2 + r2 - 2 * y₀ ^ 2) / ((L_y ^ 2 + r2) ^ 2 - (2 * L_y * y₀) ^ 2) +
      upaPsi2 L_y x₀ y₀ z₀ x)

lemma upaPsi4_def (L_y x₀ y₀ z₀ x : ℝ) :
    upaPsi4 L_y x₀ y₀ z₀ x =
      let r2 := upaRxSq x₀ y₀ z₀ x
      (2 * (r2 - y₀ ^ 2))⁻¹ *
        ((L_y ^ 2 + r2 - 2 * y₀ ^ 2) / ((L_y ^ 2 + r2) ^ 2 - (2 * L_y * y₀) ^ 2) +
          upaPsi2 L_y x₀ y₀ z₀ x) := by rfl

/-- Slice function `ψ₅(x)` (`sec:UPA3x32x3`, L2764–2765). -/
def upaPsi5 (L_y x₀ y₀ z₀ x : ℝ) : ℝ :=
  let r2 := upaRxSq x₀ y₀ z₀ x
  (-y₀ * (r2 + L_y ^ 2)) / (((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) ^ 2)

lemma upaPsi5_def (L_y x₀ y₀ z₀ x : ℝ) :
    upaPsi5 L_y x₀ y₀ z₀ x =
      let r2 := upaRxSq x₀ y₀ z₀ x
      (-y₀ * (r2 + L_y ^ 2)) / (((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) ^ 2) := by rfl

/-- Slice function `ψ₆(x)` (`sec:UPA3x32x3`, L2766–2769, with `R^2(x) + L_y^2 - 2 y₀^2` in
the second-term numerator to match `(2 L_y)⁻¹ ∫_{-L_y}^{L_y} R(x, y)^{-6} dy` and `ulaPsi6`). -/
def upaPsi6 (L_y x₀ y₀ z₀ x : ℝ) : ℝ :=
  let r2 := upaRxSq x₀ y₀ z₀ x
  (4 * (r2 - y₀ ^ 2))⁻¹ *
    (((r2 + L_y ^ 2) ^ 2 - 4 * y₀ ^ 2 * r2) /
      (((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) ^ 2)) +
  (3 / (8 * (r2 - y₀ ^ 2) ^ 2)) *
    ((r2 + L_y ^ 2 - 2 * y₀ ^ 2) / ((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) +
      upaPsi2 L_y x₀ y₀ z₀ x)

lemma upaPsi6_def (L_y x₀ y₀ z₀ x : ℝ) :
    upaPsi6 L_y x₀ y₀ z₀ x =
      let r2 := upaRxSq x₀ y₀ z₀ x
      (4 * (r2 - y₀ ^ 2))⁻¹ *
        (((r2 + L_y ^ 2) ^ 2 - 4 * y₀ ^ 2 * r2) /
          (((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) ^ 2)) +
      (3 / (8 * (r2 - y₀ ^ 2) ^ 2)) *
        ((r2 + L_y ^ 2 - 2 * y₀ ^ 2) / ((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) +
          upaPsi2 L_y x₀ y₀ z₀ x) := by rfl

/-- Literal printed App. C formula for `ψ₆(x)` at `bare_jrnl_Oct24.tex:2769`, which misprints
`R^2(x) - y₀^2` instead of `R^2(x) + L_y^2 - 2 y₀^2`. -/
def upaPsi6Text (L_y x₀ y₀ z₀ x : ℝ) : ℝ :=
  let r2 := upaRxSq x₀ y₀ z₀ x
  (4 * (r2 - y₀ ^ 2))⁻¹ *
    (((r2 + L_y ^ 2) ^ 2 - 4 * y₀ ^ 2 * r2) /
      (((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) ^ 2)) +
  (3 / (8 * (r2 - y₀ ^ 2) ^ 2)) *
    ((r2 - y₀ ^ 2) / ((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) +
      upaPsi2 L_y x₀ y₀ z₀ x)

lemma upaPsi6Text_def (L_y x₀ y₀ z₀ x : ℝ) :
    upaPsi6Text L_y x₀ y₀ z₀ x =
      let r2 := upaRxSq x₀ y₀ z₀ x
      (4 * (r2 - y₀ ^ 2))⁻¹ *
        (((r2 + L_y ^ 2) ^ 2 - 4 * y₀ ^ 2 * r2) /
          (((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) ^ 2)) +
      (3 / (8 * (r2 - y₀ ^ 2) ^ 2)) *
        ((r2 - y₀ ^ 2) / ((r2 + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) +
          upaPsi2 L_y x₀ y₀ z₀ x) := by rfl

/-- Vertex-distance cross-ratio logarithm `log((d_{--} d_{++}) / (d_{+-} d_{-+}))` appearing in
both `\overline{W}^{3×3}` and `\overline{W}^{2×3}`. -/
def upaLogRatio (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  Real.log ((upaVertexDistMM L_x L_y x₀ y₀ z₀ * upaVertexDistPP L_x L_y x₀ y₀ z₀) /
    (upaVertexDistPM L_x L_y x₀ y₀ z₀ * upaVertexDistMP L_x L_y x₀ y₀ z₀))

lemma upaLogRatio_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaLogRatio L_x L_y x₀ y₀ z₀ =
      Real.log ((upaVertexDistMM L_x L_y x₀ y₀ z₀ * upaVertexDistPP L_x L_y x₀ y₀ z₀) /
        (upaVertexDistPM L_x L_y x₀ y₀ z₀ * upaVertexDistMP L_x L_y x₀ y₀ z₀)) := by rfl

/-- Closed-form asymptotic UPA normalized Gramian `\overline{W}^{3×3}` from eq. (1500)
(`prop:UPA3x3`). -/
def upaAsymGram3x3 (L_x L_y x₀ y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let p2 := upaPhi2 L_x L_y x₀ y₀ z₀ * Dsq
  let ρ := Dsq / (8 * L_x * L_y)
  let cxp := upaCosXPlus L_x x₀ z₀
  let cxm := upaCosXMinus L_x x₀ z₀
  let cyp := upaCosYPlus L_y y₀ z₀
  let cym := upaCosYMinus L_y y₀ z₀
  let sxp := upaSinXPlus L_x x₀ z₀
  let sxm := upaSinXMinus L_x x₀ z₀
  let syp := upaSinYPlus L_y y₀ z₀
  let sym := upaSinYMinus L_y y₀ z₀
  let gxp := upaGammaXPlus L_x L_y x₀ y₀ z₀
  let gxm := upaGammaXMinus L_x L_y x₀ y₀ z₀
  let gyp := upaGammaYPlus L_x L_y x₀ y₀ z₀
  let gym := upaGammaYMinus L_x L_y x₀ y₀ z₀
  let l := upaLogRatio L_x L_y x₀ y₀ z₀
  Matrix.of
    ![![(((p2 / 2 + ρ * (cxp * gyp + cxm * gym) : ℝ)) : ℂ),
        (((ρ * l : ℝ)) : ℂ),
        (((-(ρ * (sxp * gyp - sxm * gym)) : ℝ)) : ℂ)],
      ![(((ρ * l : ℝ)) : ℂ),
        (((p2 / 2 + ρ * (cyp * gxp + cym * gxm) : ℝ)) : ℂ),
        (((-(ρ * (syp * gxp - sym * gxm)) : ℝ)) : ℂ)],
      ![(((-(ρ * (sxp * gyp - sxm * gym)) : ℝ)) : ℂ),
        (((-(ρ * (syp * gxp - sym * gxm)) : ℝ)) : ℂ),
        (((p2 - ρ * (cxp * gyp + cxm * gym + cyp * gxp + cym * gxm) : ℝ)) : ℂ)]]

lemma upaAsymGram3x3_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaAsymGram3x3 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let p2 := upaPhi2 L_x L_y x₀ y₀ z₀ * Dsq
      let ρ := Dsq / (8 * L_x * L_y)
      let cxp := upaCosXPlus L_x x₀ z₀
      let cxm := upaCosXMinus L_x x₀ z₀
      let cyp := upaCosYPlus L_y y₀ z₀
      let cym := upaCosYMinus L_y y₀ z₀
      let sxp := upaSinXPlus L_x x₀ z₀
      let sxm := upaSinXMinus L_x x₀ z₀
      let syp := upaSinYPlus L_y y₀ z₀
      let sym := upaSinYMinus L_y y₀ z₀
      let gxp := upaGammaXPlus L_x L_y x₀ y₀ z₀
      let gxm := upaGammaXMinus L_x L_y x₀ y₀ z₀
      let gyp := upaGammaYPlus L_x L_y x₀ y₀ z₀
      let gym := upaGammaYMinus L_x L_y x₀ y₀ z₀
      let l := upaLogRatio L_x L_y x₀ y₀ z₀
      Matrix.of
        ![![(((p2 / 2 + ρ * (cxp * gyp + cxm * gym) : ℝ)) : ℂ),
            (((ρ * l : ℝ)) : ℂ),
            (((-(ρ * (sxp * gyp - sxm * gym)) : ℝ)) : ℂ)],
          ![(((ρ * l : ℝ)) : ℂ),
            (((p2 / 2 + ρ * (cyp * gxp + cym * gxm) : ℝ)) : ℂ),
            (((-(ρ * (syp * gxp - sym * gxm)) : ℝ)) : ℂ)],
          ![(((-(ρ * (sxp * gyp - sxm * gym)) : ℝ)) : ℂ),
            (((-(ρ * (syp * gxp - sym * gxm)) : ℝ)) : ℂ),
            (((p2 - ρ * (cxp * gyp + cxm * gym + cyp * gxp + cym * gxm) : ℝ)) : ℂ)]] := by rfl

/-- `(1, 1)` entry of `\overline{W}^{2×3}` (`prop:UPA2x3`). -/
def upaW2x3Entry11 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let ρ := Dsq / (32 * L_x * L_y)
  (upaPhi2 L_x L_y x₀ y₀ z₀ * Dsq) / 2 +
    ρ * (-upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
      (4 - upaCosXPlus L_x x₀ z₀ ^ 2) * upaCosXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
      (4 - upaCosXMinus L_x x₀ z₀ ^ 2) * upaCosXMinus L_x x₀ z₀ *
        upaGammaYMinus L_x L_y x₀ y₀ z₀ -
      upaCosYMinus L_y y₀ z₀ * upaGammaXMinus L_x L_y x₀ y₀ z₀ +
      upaSinXPlus L_x x₀ z₀ ^ 2 *
        (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) +
      upaSinXMinus L_x x₀ z₀ ^ 2 *
        (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀))

/-- `(1, 2)` entry of `\overline{W}^{2×3}` (`prop:UPA2x3`). -/
def upaW2x3Entry12 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  (Dsq / (32 * L_x * L_y)) *
    (4 * upaLogRatio L_x L_y x₀ y₀ z₀ -
      z₀ ^ 2 * (upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) +
        upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) -
        upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) -
        upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ)))

/-- `(2, 2)` entry of `\overline{W}^{2×3}` (`prop:UPA2x3`). -/
def upaW2x3Entry22 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let ρ := Dsq / (32 * L_x * L_y)
  (upaPhi2 L_x L_y x₀ y₀ z₀ * Dsq) / 2 +
    ρ * (-upaCosXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
      (4 - upaCosYPlus L_y y₀ z₀ ^ 2) * upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
      (4 - upaCosYMinus L_y y₀ z₀ ^ 2) * upaCosYMinus L_y y₀ z₀ *
        upaGammaXMinus L_x L_y x₀ y₀ z₀ -
      upaCosXMinus L_x x₀ z₀ * upaGammaYMinus L_x L_y x₀ y₀ z₀ +
      upaSinYPlus L_y y₀ z₀ ^ 2 *
        (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaMP L_x L_y x₀ y₀ z₀) +
      upaSinYMinus L_y y₀ z₀ ^ 2 *
        (upaSigmaPM L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀))

/-- `(3, 3)` entry of `\overline{W}^{2×3}` (`prop:UPA2x3`). -/
def upaW2x3Entry33 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  (Dsq / (32 * L_x * L_y)) *
    ((1 + upaCosYPlus L_y y₀ z₀ ^ 2) * upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
      (1 + upaCosYMinus L_y y₀ z₀ ^ 2) * upaCosYMinus L_y y₀ z₀ *
        upaGammaXMinus L_x L_y x₀ y₀ z₀ +
      (1 + upaCosXPlus L_x x₀ z₀ ^ 2) * upaCosXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
      (1 + upaCosXMinus L_x x₀ z₀ ^ 2) * upaCosXMinus L_x x₀ z₀ *
        upaGammaYMinus L_x L_y x₀ y₀ z₀ -
      upaSinXPlus L_x x₀ z₀ ^ 2 *
        (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) -
      upaSinXMinus L_x x₀ z₀ ^ 2 *
        (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀) -
      upaSinYPlus L_y y₀ z₀ ^ 2 *
        (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaMP L_x L_y x₀ y₀ z₀) -
      upaSinYMinus L_y y₀ z₀ ^ 2 *
        (upaSigmaPM L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀))

/-- Literal `(1, 3)` entry of `\overline{W}^{2×3}` (`prop:UPA2x3`, dividing by `c_x^±`). -/
def upaW2x3Entry13 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  (Dsq / (32 * L_x * L_y)) *
    ((upaSinXMinus L_x x₀ z₀ ^ 3 / upaCosXMinus L_x x₀ z₀) *
        (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀) -
      (upaSinXPlus L_x x₀ z₀ ^ 3 / upaCosXPlus L_x x₀ z₀) *
        (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) +
      upaSinXMinus L_x x₀ z₀ ^ 3 * upaGammaYMinus L_x L_y x₀ y₀ z₀ -
      upaSinXPlus L_x x₀ z₀ ^ 3 * upaGammaYPlus L_x L_y x₀ y₀ z₀)

/-- Literal `(2, 3)` entry of `\overline{W}^{2×3}` (`prop:UPA2x3`, dividing by `c_y^±`). -/
def upaW2x3Entry23 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  (Dsq / (32 * L_x * L_y)) *
    ((upaSinYMinus L_y y₀ z₀ ^ 3 / upaCosYMinus L_y y₀ z₀) *
        (upaSigmaPM L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀) -
      (upaSinYPlus L_y y₀ z₀ ^ 3 / upaCosYPlus L_y y₀ z₀) *
        (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaMP L_x L_y x₀ y₀ z₀) +
      upaSinYMinus L_y y₀ z₀ ^ 3 * upaGammaXMinus L_x L_y x₀ y₀ z₀ -
      upaSinYPlus L_y y₀ z₀ ^ 3 * upaGammaXPlus L_x L_y x₀ y₀ z₀)

/-- Singularity-free `(1, 3)` entry of `\overline{W}^{2×3}` valid for all `x₀, y₀` and `z₀ > 0`. -/
def upaW2x3SmoothEntry13 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let t13m := (z₀ ^ 3 / ((L_x + x₀) ^ 2 + z₀ ^ 2)) *
    ((L_y - y₀) / upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ 2 +
      (L_y + y₀) / upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ 2)
  let t13p := (z₀ ^ 3 / ((L_x - x₀) ^ 2 + z₀ ^ 2)) *
    ((L_y - y₀) / upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ 2 +
      (L_y + y₀) / upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ 2)
  (Dsq / (32 * L_x * L_y)) *
    (t13m - t13p + upaSinXMinus L_x x₀ z₀ ^ 3 * upaGammaYMinus L_x L_y x₀ y₀ z₀ -
      upaSinXPlus L_x x₀ z₀ ^ 3 * upaGammaYPlus L_x L_y x₀ y₀ z₀)

/-- Singularity-free `(2, 3)` entry of `\overline{W}^{2×3}` valid for all `x₀, y₀` and `z₀ > 0`. -/
def upaW2x3SmoothEntry23 (L_x L_y x₀ y₀ z₀ : ℝ) : ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let t23m := (z₀ ^ 3 / ((L_y + y₀) ^ 2 + z₀ ^ 2)) *
    ((L_x - x₀) / upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ 2 +
      (L_x + x₀) / upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ 2)
  let t23p := (z₀ ^ 3 / ((L_y - y₀) ^ 2 + z₀ ^ 2)) *
    ((L_x - x₀) / upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ 2 +
      (L_x + x₀) / upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ 2)
  (Dsq / (32 * L_x * L_y)) *
    (t23m - t23p + upaSinYMinus L_y y₀ z₀ ^ 3 * upaGammaXMinus L_x L_y x₀ y₀ z₀ -
      upaSinYPlus L_y y₀ z₀ ^ 3 * upaGammaXPlus L_x L_y x₀ y₀ z₀)

lemma upaW2x3Entry11_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3Entry11 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let ρ := Dsq / (32 * L_x * L_y)
      (upaPhi2 L_x L_y x₀ y₀ z₀ * Dsq) / 2 +
        ρ * (-upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosXPlus L_x x₀ z₀ ^ 2) * upaCosXPlus L_x x₀ z₀ *
            upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosXMinus L_x x₀ z₀ ^ 2) * upaCosXMinus L_x x₀ z₀ *
            upaGammaYMinus L_x L_y x₀ y₀ z₀ -
          upaCosYMinus L_y y₀ z₀ * upaGammaXMinus L_x L_y x₀ y₀ z₀ +
          upaSinXPlus L_x x₀ z₀ ^ 2 *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) +
          upaSinXMinus L_x x₀ z₀ ^ 2 *
            (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀)) := by rfl

lemma upaW2x3Entry12_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3Entry12 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      (Dsq / (32 * L_x * L_y)) *
        (4 * upaLogRatio L_x L_y x₀ y₀ z₀ -
          z₀ ^ 2 * (upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) +
            upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) -
            upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) -
            upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ))) := by rfl

lemma upaW2x3Entry22_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3Entry22 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let ρ := Dsq / (32 * L_x * L_y)
      (upaPhi2 L_x L_y x₀ y₀ z₀ * Dsq) / 2 +
        ρ * (-upaCosXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosYPlus L_y y₀ z₀ ^ 2) * upaCosYPlus L_y y₀ z₀ *
            upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosYMinus L_y y₀ z₀ ^ 2) * upaCosYMinus L_y y₀ z₀ *
            upaGammaXMinus L_x L_y x₀ y₀ z₀ -
          upaCosXMinus L_x x₀ z₀ * upaGammaYMinus L_x L_y x₀ y₀ z₀ +
          upaSinYPlus L_y y₀ z₀ ^ 2 *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaMP L_x L_y x₀ y₀ z₀) +
          upaSinYMinus L_y y₀ z₀ ^ 2 *
            (upaSigmaPM L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀)) := by rfl

lemma upaW2x3Entry33_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3Entry33 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      (Dsq / (32 * L_x * L_y)) *
        ((1 + upaCosYPlus L_y y₀ z₀ ^ 2) * upaCosYPlus L_y y₀ z₀ *
            upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          (1 + upaCosYMinus L_y y₀ z₀ ^ 2) * upaCosYMinus L_y y₀ z₀ *
            upaGammaXMinus L_x L_y x₀ y₀ z₀ +
          (1 + upaCosXPlus L_x x₀ z₀ ^ 2) * upaCosXPlus L_x x₀ z₀ *
            upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          (1 + upaCosXMinus L_x x₀ z₀ ^ 2) * upaCosXMinus L_x x₀ z₀ *
            upaGammaYMinus L_x L_y x₀ y₀ z₀ -
          upaSinXPlus L_x x₀ z₀ ^ 2 *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) -
          upaSinXMinus L_x x₀ z₀ ^ 2 *
            (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀) -
          upaSinYPlus L_y y₀ z₀ ^ 2 *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaMP L_x L_y x₀ y₀ z₀) -
          upaSinYMinus L_y y₀ z₀ ^ 2 *
            (upaSigmaPM L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀)) := by rfl

lemma upaW2x3Entry13_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3Entry13 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      (Dsq / (32 * L_x * L_y)) *
        ((upaSinXMinus L_x x₀ z₀ ^ 3 / upaCosXMinus L_x x₀ z₀) *
            (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀) -
          (upaSinXPlus L_x x₀ z₀ ^ 3 / upaCosXPlus L_x x₀ z₀) *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) +
          upaSinXMinus L_x x₀ z₀ ^ 3 * upaGammaYMinus L_x L_y x₀ y₀ z₀ -
          upaSinXPlus L_x x₀ z₀ ^ 3 * upaGammaYPlus L_x L_y x₀ y₀ z₀) := by rfl

lemma upaW2x3Entry23_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3Entry23 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      (Dsq / (32 * L_x * L_y)) *
        ((upaSinYMinus L_y y₀ z₀ ^ 3 / upaCosYMinus L_y y₀ z₀) *
            (upaSigmaPM L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀) -
          (upaSinYPlus L_y y₀ z₀ ^ 3 / upaCosYPlus L_y y₀ z₀) *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaMP L_x L_y x₀ y₀ z₀) +
          upaSinYMinus L_y y₀ z₀ ^ 3 * upaGammaXMinus L_x L_y x₀ y₀ z₀ -
          upaSinYPlus L_y y₀ z₀ ^ 3 * upaGammaXPlus L_x L_y x₀ y₀ z₀) := by rfl

lemma upaW2x3SmoothEntry13_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3SmoothEntry13 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let t13m := (z₀ ^ 3 / ((L_x + x₀) ^ 2 + z₀ ^ 2)) *
        ((L_y - y₀) / upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ 2 +
          (L_y + y₀) / upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ 2)
      let t13p := (z₀ ^ 3 / ((L_x - x₀) ^ 2 + z₀ ^ 2)) *
        ((L_y - y₀) / upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ 2 +
          (L_y + y₀) / upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ 2)
      (Dsq / (32 * L_x * L_y)) *
        (t13m - t13p + upaSinXMinus L_x x₀ z₀ ^ 3 * upaGammaYMinus L_x L_y x₀ y₀ z₀ -
          upaSinXPlus L_x x₀ z₀ ^ 3 * upaGammaYPlus L_x L_y x₀ y₀ z₀) := by rfl

lemma upaW2x3SmoothEntry23_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaW2x3SmoothEntry23 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let t23m := (z₀ ^ 3 / ((L_y + y₀) ^ 2 + z₀ ^ 2)) *
        ((L_x - x₀) / upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ 2 +
          (L_x + x₀) / upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ 2)
      let t23p := (z₀ ^ 3 / ((L_y - y₀) ^ 2 + z₀ ^ 2)) *
        ((L_x - x₀) / upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ 2 +
          (L_x + x₀) / upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ 2)
      (Dsq / (32 * L_x * L_y)) *
        (t23m - t23p + upaSinYMinus L_y y₀ z₀ ^ 3 * upaGammaXMinus L_x L_y x₀ y₀ z₀ -
          upaSinYPlus L_y y₀ z₀ ^ 3 * upaGammaXPlus L_x L_y x₀ y₀ z₀) := by rfl

/-- Literal closed-form asymptotic UPA normalized Gramian `\overline{W}^{2×3}` from `prop:UPA2x3`
(uses explicit division by `c_x^±, c_y^±`, hence directly meaningful off `x₀ = ±L_x, y₀ = ±L_y`). -/
def upaAsymGram2x3 (L_x L_y x₀ y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let w11 : ℝ := upaW2x3Entry11 L_x L_y x₀ y₀ z₀
  let w12 : ℝ := upaW2x3Entry12 L_x L_y x₀ y₀ z₀
  let w13 : ℝ := upaW2x3Entry13 L_x L_y x₀ y₀ z₀
  let w22 : ℝ := upaW2x3Entry22 L_x L_y x₀ y₀ z₀
  let w23 : ℝ := upaW2x3Entry23 L_x L_y x₀ y₀ z₀
  let w33 : ℝ := upaW2x3Entry33 L_x L_y x₀ y₀ z₀
  Matrix.of
    ![![(w11 : ℂ), (w12 : ℂ), (w13 : ℂ)],
      ![(w12 : ℂ), (w22 : ℂ), (w23 : ℂ)],
      ![(w13 : ℂ), (w23 : ℂ), (w33 : ℂ)]]

lemma upaAsymGram2x3_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaAsymGram2x3 L_x L_y x₀ y₀ z₀ =
      Matrix.of
        ![![(upaW2x3Entry11 L_x L_y x₀ y₀ z₀ : ℂ), (upaW2x3Entry12 L_x L_y x₀ y₀ z₀ : ℂ),
            (upaW2x3Entry13 L_x L_y x₀ y₀ z₀ : ℂ)],
          ![(upaW2x3Entry12 L_x L_y x₀ y₀ z₀ : ℂ), (upaW2x3Entry22 L_x L_y x₀ y₀ z₀ : ℂ),
            (upaW2x3Entry23 L_x L_y x₀ y₀ z₀ : ℂ)],
          ![(upaW2x3Entry13 L_x L_y x₀ y₀ z₀ : ℂ), (upaW2x3Entry23 L_x L_y x₀ y₀ z₀ : ℂ),
            (upaW2x3Entry33 L_x L_y x₀ y₀ z₀ : ℂ)]] := by rfl

/-- Singularity-free form of `\overline{W}^{2×3}` obtained by algebraically cancelling
`L_x ± x₀` in `(s_x^±)^3 σ / c_x^±` and `L_y ± y₀` in `(s_y^±)^3 σ / c_y^±`, valid for all
`(x₀, y₀) ∈ ℝ^2` and `z₀ > 0` (including the edge-aligned planes `x₀ = ±L_x`, `y₀ = ±L_y`). -/
def upaAsymGram2x3Smooth (L_x L_y x₀ y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let w11 : ℝ := upaW2x3Entry11 L_x L_y x₀ y₀ z₀
  let w12 : ℝ := upaW2x3Entry12 L_x L_y x₀ y₀ z₀
  let w13 : ℝ := upaW2x3SmoothEntry13 L_x L_y x₀ y₀ z₀
  let w22 : ℝ := upaW2x3Entry22 L_x L_y x₀ y₀ z₀
  let w23 : ℝ := upaW2x3SmoothEntry23 L_x L_y x₀ y₀ z₀
  let w33 : ℝ := upaW2x3Entry33 L_x L_y x₀ y₀ z₀
  Matrix.of
    ![![(w11 : ℂ), (w12 : ℂ), (w13 : ℂ)],
      ![(w12 : ℂ), (w22 : ℂ), (w23 : ℂ)],
      ![(w13 : ℂ), (w23 : ℂ), (w33 : ℂ)]]

lemma upaAsymGram2x3Smooth_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀ =
      Matrix.of
        ![![(upaW2x3Entry11 L_x L_y x₀ y₀ z₀ : ℂ), (upaW2x3Entry12 L_x L_y x₀ y₀ z₀ : ℂ),
            (upaW2x3SmoothEntry13 L_x L_y x₀ y₀ z₀ : ℂ)],
          ![(upaW2x3Entry12 L_x L_y x₀ y₀ z₀ : ℂ), (upaW2x3Entry22 L_x L_y x₀ y₀ z₀ : ℂ),
            (upaW2x3SmoothEntry23 L_x L_y x₀ y₀ z₀ : ℂ)],
          ![(upaW2x3SmoothEntry13 L_x L_y x₀ y₀ z₀ : ℂ),
            (upaW2x3SmoothEntry23 L_x L_y x₀ y₀ z₀ : ℂ),
            (upaW2x3Entry33 L_x L_y x₀ y₀ z₀ : ℂ)]] := by rfl

end UPA

end Papers.arxiv_2410_08839

end
