module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "On the construction of a quantum channel corresponding to non-commutative graph for a qubit
   interacting with quantum oscillator", arXiv:2403.06733 (v1),
   https://arxiv.org/abs/2403.06733v1, DOI: https://doi.org/10.1134/S1995080221100036. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Jaynes–Cummings Model: Hilbert Space, Eigenbasis, Unitary Evolution, and Spectral Partition

This module formalizes the Hilbert-space architecture, dressed eigenbasis, unitary evolution
group, and orthogonal spectral partition of the Jaynes–Cummings model from Section 3 of
G. G. Amosov, A. S. Mokeev, and A. N. Pechen, *"On the construction of a quantum channel
corresponding to non-commutative graph for a qubit interacting with quantum oscillator"*
(`arXiv:2403.06733v1`).

## Main declarations

- `Papers.arxiv_2403_06733.OscillatorSpace`, `Papers.arxiv_2403_06733.QubitSpace`,
  `Papers.arxiv_2403_06733.JCHilbertSpace`: oscillator `ℓ²(ℕ, ℂ)`, qubit `ℂ²`, and completed
  Hilbert tensor product `H = H_f ⊗ H_s`, with orthonormal Hilbert bases `fockHilbertBasis`,
  `qubitBasis`, and `jcProdBasis`.
- `Papers.arxiv_2403_06733.JCParams`: model parameters `(ω_f, ω_s, κ)`, detuning `Δ = ω_f - ω_s`,
  eigenenergies `groundEnergy`, `energyPlus`, `energyMinus`, mixing angles/coefficients, dressed
  eigenstates `dressedPlus`, `dressedMinus`, and completeSpace orthonormal Hilbert basis
  `dressedBasis`.
- `Papers.arxiv_2403_06733.JCParams.unitaryEvolution`: unitary group `U_t = exp(-i t H)`
  diagonalized on `dressedBasis` (`unitaryEvolution_add`, `unitaryEvolution_zero`,
  `unitaryEvolution_inner`).
- `Papers.arxiv_2403_06733.JCParams.thresholdM0`,
  `Papers.arxiv_2403_06733.JCParams.thresholdK0`,
  `Papers.arxiv_2403_06733.JCParams.subspace1`,
  `Papers.arxiv_2403_06733.JCParams.subspace2`,
  `Papers.arxiv_2403_06733.JCParams.subspace3`: threshold `\label{K0}`, strict monotonicity of
  `E_{k + 1, +}` and `E_{k + K₀, -}`, orthogonal decomposition `H = H₁ ⊕ H₂ ⊕ H₃` with
  `P₁ + P₂ + P₃ = I`, `dim H₃ = K₀ ≥ 3`, and `U_t`-invariance.

## Source correspondence

Corresponds to Section 3 (Hilbert space, dressed states, threshold `\label{K0}`, and spectral
splitting) of `main.tex` (`arXiv:2403.06733v1`):
- Displays `\label{dressedstates}` and eigenenergies `E_{0, g}`, `E_{n, ±}`.
- Equation `\label{K0}` and orthogonal splitting `H = H₁ ⊕ H₂ ⊕ H₃`.

## Formalization Notes

See `README.md#formalization-notes` and `JaynesCummingsHamiltonian.lean` for the exact
Hamiltonian eigenvalue verification and sign conventions (`E_{0, g}` and `Δ > 0` mixing angle).
-/

@[expose] public section

noncomputable section

open ComplexConjugate Real Submodule
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2403_06733

section SpacesAndParameters

/-- Oscillator Hilbert space `H_f = ℓ²(ℕ, ℂ)`. -/
abbrev OscillatorSpace : Type := ℓ²(ℕ, ℂ)

/-- Qubit Hilbert space `H_s = ℂ²`. -/
abbrev QubitSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Composite Hilbert space `H = H_f ⊗ H_s` of the Jaynes–Cummings model. -/
abbrev JCHilbertSpace : Type := HilbertTensor ℂ OscillatorSpace QubitSpace

/-- Fock basis vector `|k⟩` (`k : ℕ`) in `OscillatorSpace`. -/
def fockVec (k : ℕ) : OscillatorSpace := lp.single 2 k (1 : ℂ)

/-- Orthonormality of Fock basis vectors `{|k⟩}`. -/
lemma fockVec_orthonormal : Orthonormal ℂ fockVec := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [fockVec, fockVec, lp.inner_single_left, lp.single_apply]
  split_ifs with h <;> simp [h]

/-- Completeness of Fock basis vectors `{|k⟩}` in `OscillatorSpace`. -/
lemma fockVec_orthogonal_eq_bot :
    (span ℂ (Set.range fockVec))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  ext k
  have hk : ⟪fockVec k, ψ⟫_ℂ = 0 := hψ (fockVec k) (subset_span ⟨k, rfl⟩)
  rw [fockVec, lp.inner_single_left] at hk
  have hk' : starRingEnd ℂ (ψ k) = 0 := by simpa using hk
  exact (starRingEnd ℂ).injective (by simpa using hk')

/-- Canonical Hilbert basis `{|k⟩}_{k : ℕ}` of `OscillatorSpace`. -/
def fockHilbertBasis : HilbertBasis ℕ ℂ OscillatorSpace :=
  HilbertBasis.mkOfOrthogonalEqBot fockVec_orthonormal fockVec_orthogonal_eq_bot

/-- Evaluation of `fockHilbertBasis` at `k : ℕ`. -/
@[simp, grind =]
theorem fockHilbertBasis_apply (k : ℕ) : fockHilbertBasis k = fockVec k := by
  rw [fockHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Orthonormality inner product `⟪|j⟩, |k⟩⟫ = δ_{jk}`. -/
@[simp]
theorem inner_fockVec (j k : ℕ) :
    ⟪fockVec j, fockVec k⟫_ℂ = if j = k then 1 else 0 := by
  rw [← fockHilbertBasis_apply j, ← fockHilbertBasis_apply k]
  exact (orthonormal_iff_ite.mp fockHilbertBasis.orthonormal) j k

/-- Qubit ground state `|g⟩` (`EuclideanSpace.single 0 1`). -/
def qubitGround : QubitSpace := EuclideanSpace.basisFun (Fin 2) ℂ 0

/-- Definitional unfolding of `qubitGround`. -/
theorem qubitGround_def : qubitGround = EuclideanSpace.basisFun (Fin 2) ℂ 0 := rfl

/-- Qubit excited state `|e⟩` (`EuclideanSpace.single 1 1`). -/
def qubitExcited : QubitSpace := EuclideanSpace.basisFun (Fin 2) ℂ 1

/-- Definitional unfolding of `qubitExcited`. -/
theorem qubitExcited_def : qubitExcited = EuclideanSpace.basisFun (Fin 2) ℂ 1 := rfl

/-- Canonical orthonormal basis `{|g⟩, |e⟩}` of `QubitSpace`. -/
def qubitBasis : HilbertBasis (Fin 2) ℂ QubitSpace :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis

/-- Evaluation of `qubitBasis` on `Fin 2`. -/
@[simp]
theorem qubitBasis_zero : qubitBasis 0 = qubitGround := by
  simp [qubitBasis, qubitGround]

/-- Evaluation of `qubitBasis` on `Fin 2`. -/
@[simp]
theorem qubitBasis_one : qubitBasis 1 = qubitExcited := by
  simp [qubitBasis, qubitExcited]

/-- Unit self-inner-product `⟪|g⟩, |g⟩⟫ = 1`. -/
theorem inner_qubitGround_self : ⟪qubitGround, qubitGround⟫_ℂ = 1 :=
  (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal) 0 0

/-- Unit self-inner-product `⟪|e⟩, |e⟩⟫ = 1`. -/
theorem inner_qubitExcited_self : ⟪qubitExcited, qubitExcited⟫_ℂ = 1 :=
  (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal) 1 1

/-- Unit norm `‖|g⟩‖ = 1`. -/
@[simp]
theorem norm_qubitGround : ‖qubitGround‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0

/-- Unit norm `‖|e⟩‖ = 1`. -/
@[simp]
theorem norm_qubitExcited : ‖qubitExcited‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 1

@[simp]
theorem inner_qubitGround_excited : ⟪qubitGround, qubitExcited⟫_ℂ = 0 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 (by decide)

@[simp]
theorem inner_qubitExcited_ground : ⟪qubitExcited, qubitGround⟫_ℂ = 0 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 (by decide)

/-- Separable state `|k, g⟩ = |k⟩ ⊗ |g⟩` in `JCHilbertSpace`. -/
def stateGround (k : ℕ) : JCHilbertSpace := HilbertTensor.tmul ℂ (fockVec k) qubitGround

/-- Definitional unfolding of `stateGround`. -/
theorem stateGround_def (k : ℕ) :
    stateGround k = HilbertTensor.tmul ℂ (fockVec k) qubitGround := rfl

/-- Separable state `|k, e⟩ = |k⟩ ⊗ |e⟩` in `JCHilbertSpace`. -/
def stateExcited (k : ℕ) : JCHilbertSpace := HilbertTensor.tmul ℂ (fockVec k) qubitExcited

/-- Definitional unfolding of `stateExcited`. -/
theorem stateExcited_def (k : ℕ) :
    stateExcited k = HilbertTensor.tmul ℂ (fockVec k) qubitExcited := rfl

/-- Product vector family `(k, s) ↦ |k, s⟩` in `JCHilbertSpace`. -/
def jcProdVec : ℕ × Fin 2 → JCHilbertSpace
  | (k, 0) => stateGround k
  | (k, 1) => stateExcited k

/-- Evaluation of `jcProdVec` on ground component. -/
@[simp]
theorem jcProdVec_zero (k : ℕ) : jcProdVec (k, 0) = stateGround k := rfl

/-- Evaluation of `jcProdVec` on excited component. -/
@[simp]
theorem jcProdVec_one (k : ℕ) : jcProdVec (k, 1) = stateExcited k := rfl

/-- Inner product identities for `stateGround` and `stateExcited`. -/
@[simp]
theorem inner_stateGround_stateGround (j k : ℕ) :
    ⟪stateGround j, stateGround k⟫_ℂ = if j = k then 1 else 0 := by
  rw [stateGround, stateGround, HilbertTensor.inner_tmul, inner_fockVec,
    inner_qubitGround_self, mul_one]

@[simp]
theorem inner_stateExcited_stateExcited (j k : ℕ) :
    ⟪stateExcited j, stateExcited k⟫_ℂ = if j = k then 1 else 0 := by
  rw [stateExcited, stateExcited, HilbertTensor.inner_tmul, inner_fockVec,
    inner_qubitExcited_self, mul_one]

@[simp]
theorem inner_stateGround_stateExcited (j k : ℕ) :
    ⟪stateGround j, stateExcited k⟫_ℂ = 0 := by
  rw [stateGround, stateExcited, HilbertTensor.inner_tmul, inner_qubitGround_excited, mul_zero]

@[simp]
theorem inner_stateExcited_stateGround (j k : ℕ) :
    ⟪stateExcited j, stateGround k⟫_ℂ = 0 := by
  rw [stateExcited, stateGround, HilbertTensor.inner_tmul, inner_qubitExcited_ground, mul_zero]

/-- Orthonormality of the separable product vectors `{|k, s⟩}` in `JCHilbertSpace`. -/
lemma jcProdVec_orthonormal : Orthonormal ℂ jcProdVec := by
  rw [orthonormal_iff_ite]
  rintro ⟨j, a⟩ ⟨k, b⟩
  fin_cases a <;> fin_cases b <;> simp [jcProdVec]

/-- Density of the linear span of `{|k, s⟩}` in `JCHilbertSpace` (`(span jcProdVec)ᗮ = ⊥`). -/
lemma jcProdVec_span_orthogonal_eq_bot :
    (span ℂ (Set.range jcProdVec))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  refine HilbertTensor.ext_inner_tmul_left fun u v ↦ ?_
  rw [inner_zero_right]
  have hv_decomp : v = ⟪qubitGround, v⟫_ℂ • qubitGround + ⟪qubitExcited, v⟫_ℂ • qubitExcited := by
    have hrep : ∑ i : Fin 2, qubitBasis.repr v i • qubitBasis i = v :=
      (hasSum_fintype _).unique (qubitBasis.hasSum_repr v)
    rw [Fin.sum_univ_two] at hrep
    simp only [HilbertBasis.repr_apply_apply, qubitBasis,
      OrthonormalBasis.coe_toHilbertBasis] at hrep
    exact hrep.symm
  have htmul_orth : ∀ k : ℕ, ⟪HilbertTensor.tmul ℂ (fockVec k) v, ψ⟫_ℂ = 0 := by
    intro k
    have hk_lin : HilbertTensor.tmul ℂ (fockVec k) v =
        ⟪qubitGround, v⟫_ℂ • stateGround k + ⟪qubitExcited, v⟫_ℂ • stateExcited k := by
      calc
        HilbertTensor.tmul ℂ (fockVec k) v
          = HilbertTensor.tmul ℂ (fockVec k)
              (⟪qubitGround, v⟫_ℂ • qubitGround + ⟪qubitExcited, v⟫_ℂ • qubitExcited) := by
              rw [← hv_decomp]
        _ = ⟪qubitGround, v⟫_ℂ • stateGround k + ⟪qubitExcited, v⟫_ℂ • stateExcited k := by
              rw [HilbertTensor.tmul_add, HilbertTensor.tmul_smul, HilbertTensor.tmul_smul,
                stateGround, stateExcited]
    rw [hk_lin, inner_add_left, inner_smul_left, inner_smul_left]
    have hg : ⟪stateGround k, ψ⟫_ℂ = 0 := hψ (stateGround k) (subset_span ⟨(k, 0), rfl⟩)
    have he : ⟪stateExcited k, ψ⟫_ℂ = 0 := hψ (stateExcited k) (subset_span ⟨(k, 1), rfl⟩)
    rw [hg, he, mul_zero, mul_zero, add_zero]
  let L : OscillatorSpace →L[ℂ] ℂ :=
    (InnerProductSpace.toDual ℂ JCHilbertSpace ψ) ∘L HilbertTensor.tmulLeft ℂ v
  have hL : ∀ k : ℕ, L (fockHilbertBasis k) = 0 := fun k ↦ by
    have hinner := inner_eq_zero_symm.mpr (htmul_orth k)
    simpa [L, HilbertTensor.tmulLeft_apply, fockHilbertBasis_apply] using hinner
  have hL_zero : L u = 0 := by
    have hhas := fockHilbertBasis.hasSum_repr u
    have hmap := hhas.map L L.continuous
    have h0 : (L ∘ fun i ↦ fockHilbertBasis.repr u i • fockHilbertBasis i) = fun _ ↦ 0 := by
      ext k
      simp only [Function.comp_apply, map_smul, smul_eq_mul, hL k, mul_zero]
    rw [h0] at hmap
    exact hmap.unique hasSum_zero
  exact inner_eq_zero_symm.mp (by simpa [L, HilbertTensor.tmulLeft_apply] using hL_zero)

/-- Product Hilbert basis `{|k, s⟩}` on `JCHilbertSpace` indexed by `ℕ × Fin 2`. -/
def jcProdBasis : HilbertBasis (ℕ × Fin 2) ℂ JCHilbertSpace :=
  HilbertBasis.mkOfOrthogonalEqBot jcProdVec_orthonormal jcProdVec_span_orthogonal_eq_bot

/-- Identification of `jcProdBasis (k, 0)` with `|k, g⟩`. -/
@[simp, grind =]
theorem jcProdBasis_zero (k : ℕ) : jcProdBasis (k, 0) = stateGround k := by
  rw [jcProdBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, jcProdVec]

/-- Identification of `jcProdBasis (k, 1)` with `|k, e⟩`. -/
@[simp, grind =]
theorem jcProdBasis_one (k : ℕ) : jcProdBasis (k, 1) = stateExcited k := by
  rw [jcProdBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, jcProdVec]

/-- Physical parameters of the rotating-wave Jaynes–Cummings model: oscillator frequency
`ω_f > 0`, qubit frequency `ω_s > 0`, and coupling strength `κ ≥ 0`. -/
@[ext]
structure JCParams where
  /-- Oscillator mode frequency `ω_f`. -/
  ωf : ℝ
  /-- Qubit transition frequency `ω_s`. -/
  ωs : ℝ
  /-- Rotating-wave coupling constant `κ`. -/
  κ : ℝ
  /-- Positivity of oscillator frequency `ω_f > 0`. -/
  hωf : 0 < ωf
  /-- Positivity of qubit frequency `ω_s > 0`. -/
  hωs : 0 < ωs
  /-- Nonnegativity of coupling `κ ≥ 0`. -/
  hκ : 0 ≤ κ

namespace JCParams

/-- Detuning parameter `Δ = ω_f - ω_s`. -/
def detuning (p : JCParams) : ℝ := p.ωf - p.ωs

/-- Unfolding lemma for `JCParams.detuning`. -/
theorem detuning_def (p : JCParams) : p.detuning = p.ωf - p.ωs := rfl

/-- Ground-state eigenenergy `E_{0, g} = -(ω_s / 2) = (Δ - ω_f) / 2` of the Jaynes–Cummings
Hamiltonian on `|0, g⟩`. -/
def groundEnergy (p : JCParams) : ℝ := -(p.ωs / 2)

/-- Unfolding lemma for `JCParams.groundEnergy`. -/
theorem groundEnergy_def (p : JCParams) : p.groundEnergy = -(p.ωs / 2) := rfl

/-- Dressed eigenenergy `E_{n, +} = ω_f (n - 1 / 2) + (1 / 2) √(Δ² + κ² n)`. -/
def energyPlus (p : JCParams) (n : ℕ) : ℝ :=
  p.ωf * ((n : ℝ) - 1 / 2) + (1 / 2) * Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))

/-- Unfolding lemma for `JCParams.energyPlus`. -/
theorem energyPlus_def (p : JCParams) (n : ℕ) :
    p.energyPlus n =
      p.ωf * ((n : ℝ) - 1 / 2) + (1 / 2) * Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ)) :=
  rfl

/-- Lower-branch dressed eigenenergy `E_{n, -} = ω_f (n - 1 / 2) - (1 / 2) √(Δ² + κ² n)`. -/
def energyMinus (p : JCParams) (n : ℕ) : ℝ :=
  p.ωf * ((n : ℝ) - 1 / 2) - (1 / 2) * Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))

/-- Unfolding lemma for `JCParams.energyMinus`. -/
theorem energyMinus_def (p : JCParams) (n : ℕ) :
    p.energyMinus n =
      p.ωf * ((n : ℝ) - 1 / 2) - (1 / 2) * Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ)) :=
  rfl

/-- Exact identity `E_{0, g} = (Δ - ω_f) / 2`. -/
theorem groundEnergy_eq (p : JCParams) : p.groundEnergy = (p.detuning - p.ωf) / 2 := by
  rw [groundEnergy, detuning_def]; ring

/-- Strict monotonicity of the upper-branch eigenvalues `J_k = E_{k + 1, +}`. -/
theorem energyPlus_strictMono (p : JCParams) :
    StrictMono (fun k : ℕ ↦ p.energyPlus (k + 1)) := by
  intro j k hjk
  simp only [energyPlus]
  have h1 : p.ωf * (((j + 1 : ℕ) : ℝ) - 1 / 2) < p.ωf * (((k + 1 : ℕ) : ℝ) - 1 / 2) := by
    apply mul_lt_mul_of_pos_left _ p.hωf
    exact sub_lt_sub_right (Nat.cast_lt.mpr (Nat.add_lt_add_right hjk 1)) _
  have h2 : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((j + 1 : ℕ) : ℝ)) ≤
      Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((k + 1 : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt; gcongr
  linarith

/-- Exact Jaynes–Cummings mixing angle `α_n ∈ [0, π]`:
- `π / 2` when `Δ = 0` (resonant case);
- `arccos(-Δ / √(Δ² + κ² n))` when `Δ ≠ 0` (`-θ_n` when `Δ < 0`, `π - θ_n` when `Δ > 0`, where
  `θ_n = arctan(κ √n / Δ)`). -/
def mixingAngle (p : JCParams) (n : ℕ) : ℝ :=
  if p.detuning = 0 then Real.pi / 2
  else Real.arccos (-p.detuning / Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ)))

/-- Unfolding lemma for `JCParams.mixingAngle`. -/
theorem mixingAngle_def (p : JCParams) (n : ℕ) :
    p.mixingAngle n =
      if p.detuning = 0 then Real.pi / 2
      else Real.arccos (-p.detuning / Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))) :=
  rfl

/-- Real unit coefficient pair `(c_n, s_n)` determining the dressed eigenstates:
- for `Δ ≠ 0`, `c_n = cos(α_n / 2)` and `s_n = sin(α_n / 2)`;
- for `Δ = 0`, `c_n = s_n = 1 / √2` (normalized resonant eigenstates). -/
def mixingCoeffs (p : JCParams) (n : ℕ) : ℝ × ℝ :=
  if p.detuning = 0 then
    (1 / Real.sqrt 2, 1 / Real.sqrt 2)
  else
    (Real.cos (p.mixingAngle n / 2), Real.sin (p.mixingAngle n / 2))

/-- Normalization `c_n² + s_n² = 1`. -/
theorem mixingCoeffs_norm_sq (p : JCParams) (n : ℕ) :
    (p.mixingCoeffs n).1 ^ 2 + (p.mixingCoeffs n).2 ^ 2 = 1 := by
  rw [mixingCoeffs]
  split_ifs with hΔ
  · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
  · exact Real.cos_sq_add_sin_sq _

/-- Exact double-angle identity `√(Δ² + κ² n) * (c_n² - s_n²) = -Δ`. -/
theorem sqrt_mul_mixingCoeffs_sq_sub (p : JCParams) (n : ℕ) :
    Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ)) *
        ((p.mixingCoeffs n).1 ^ 2 - (p.mixingCoeffs n).2 ^ 2) =
      -p.detuning := by
  by_cases hΔ : p.detuning = 0
  · simp [mixingCoeffs, hΔ]
  · set R : ℝ := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))
    have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : R ^ 2 = p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hsq : |-p.detuning| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs, hR2]
      nlinarith [sq_nonneg p.κ, Nat.cast_nonneg (α := ℝ) n]
    have habs : |-p.detuning| ≤ R := (sq_le_sq₀ (abs_nonneg _) hRpos.le).mp hsq
    have hneg1 : -1 ≤ -p.detuning / R := by
      rw [le_div_iff₀ hRpos, neg_one_mul]
      exact (abs_le.mp habs).1
    have hpos1 : -p.detuning / R ≤ 1 := by
      rw [div_le_one hRpos]
      exact (abs_le.mp habs).2
    have hcs : (p.mixingCoeffs n).1 ^ 2 - (p.mixingCoeffs n).2 ^ 2 =
        Real.cos (p.mixingAngle n) := by
      simp only [mixingCoeffs, hΔ, ↓reduceIte]
      have h2 := Real.cos_two_mul (p.mixingAngle n / 2)
      have h1 := Real.cos_sq_add_sin_sq (p.mixingAngle n / 2)
      rw [show 2 * (p.mixingAngle n / 2) = p.mixingAngle n by ring] at h2
      linarith
    rw [hcs]
    simp only [mixingAngle, hΔ, ↓reduceIte]
    rw [Real.cos_arccos hneg1 hpos1]
    field_simp [hRpos.ne']

/-- Exact double-angle identity `√(Δ² + κ² n) * (2 * c_n * s_n) = κ * √n`. -/
theorem sqrt_mul_two_mul_mixingCoeffs (p : JCParams) (n : ℕ) :
    Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ)) *
        (2 * (p.mixingCoeffs n).1 * (p.mixingCoeffs n).2) =
      p.κ * Real.sqrt (n : ℝ) := by
  by_cases hΔ : p.detuning = 0
  · simp only [mixingCoeffs, hΔ, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    have h1 : 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    rw [h1, mul_one, Real.sqrt_mul (sq_nonneg p.κ), Real.sqrt_sq p.hκ]
  · set R : ℝ := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))
    have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : R ^ 2 = p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hsin : 2 * (p.mixingCoeffs n).1 * (p.mixingCoeffs n).2 =
        Real.sin (p.mixingAngle n) := by
      simp only [mixingCoeffs, hΔ, ↓reduceIte]
      have h2 := Real.sin_two_mul (p.mixingAngle n / 2)
      rw [show 2 * (p.mixingAngle n / 2) = p.mixingAngle n by ring] at h2
      linarith
    rw [hsin]
    simp only [mixingAngle, hΔ, ↓reduceIte, Real.sin_arccos]
    have hsq_rad : 1 - (-p.detuning / R) ^ 2 = (p.κ * Real.sqrt n / R) ^ 2 := by
      have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp [hRpos.ne']
      nlinarith [hR2, hnsq]
    rw [hsq_rad, Real.sqrt_sq (div_nonneg (mul_nonneg p.hκ (Real.sqrt_nonneg _)) hRpos.le)]
    field_simp [hRpos.ne']

/-- Upper dressed eigenstate `|n, +⟩ = c_n |n - 1, e⟩ + s_n |n, g⟩`. -/
def dressedPlus (p : JCParams) (n : ℕ) : JCHilbertSpace :=
  ((p.mixingCoeffs n).1 : ℂ) • stateExcited (n - 1) +
    ((p.mixingCoeffs n).2 : ℂ) • stateGround n

/-- Unfolding lemma for `JCParams.dressedPlus`. -/
theorem dressedPlus_def (p : JCParams) (n : ℕ) :
    p.dressedPlus n =
      ((p.mixingCoeffs n).1 : ℂ) • stateExcited (n - 1) +
        ((p.mixingCoeffs n).2 : ℂ) • stateGround n :=
  rfl

/-- Lower dressed eigenstate `|n, -⟩ = s_n |n - 1, e⟩ - c_n |n, g⟩`. -/
def dressedMinus (p : JCParams) (n : ℕ) : JCHilbertSpace :=
  ((p.mixingCoeffs n).2 : ℂ) • stateExcited (n - 1) -
    ((p.mixingCoeffs n).1 : ℂ) • stateGround n

/-- Unfolding lemma for `JCParams.dressedMinus`. -/
theorem dressedMinus_def (p : JCParams) (n : ℕ) :
    p.dressedMinus n =
      ((p.mixingCoeffs n).2 : ℂ) • stateExcited (n - 1) -
        ((p.mixingCoeffs n).1 : ℂ) • stateGround n :=
  rfl

/-- Non-resonant expression (`Δ ≠ 0`) for `|n, +⟩`. -/
theorem dressedPlus_of_detuning_ne_zero (p : JCParams) (n : ℕ) (hΔ : p.detuning ≠ 0) :
    p.dressedPlus n =
      (Real.cos (p.mixingAngle n / 2) : ℂ) • stateExcited (n - 1) +
        (Real.sin (p.mixingAngle n / 2) : ℂ) • stateGround n := by
  simp [dressedPlus, mixingCoeffs, hΔ]

/-- Non-resonant expression (`Δ ≠ 0`) for `|n, -⟩`. -/
theorem dressedMinus_of_detuning_ne_zero (p : JCParams) (n : ℕ) (hΔ : p.detuning ≠ 0) :
    p.dressedMinus n =
      (Real.sin (p.mixingAngle n / 2) : ℂ) • stateExcited (n - 1) -
        (Real.cos (p.mixingAngle n / 2) : ℂ) • stateGround n := by
  simp [dressedMinus, mixingCoeffs, hΔ]

/-- Resonant expression (`Δ = 0`, normalized by `1 / √2`) for `|n, +⟩`. -/
theorem dressedPlus_of_detuning_eq_zero (p : JCParams) (n : ℕ) (hΔ : p.detuning = 0) :
    p.dressedPlus n =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (stateExcited (n - 1) + stateGround n) := by
  simp [dressedPlus, mixingCoeffs, hΔ, smul_add]

/-- Resonant expression (`Δ = 0`, normalized by `1 / √2`) for `|n, -⟩`. -/
theorem dressedMinus_of_detuning_eq_zero (p : JCParams) (n : ℕ) (hΔ : p.detuning = 0) :
    p.dressedMinus n =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (stateExcited (n - 1) - stateGround n) := by
  simp [dressedMinus, mixingCoeffs, hΔ, smul_sub]

/-- Index type for the completeSpace dressed eigenbasis: `Unit` (`|0, g⟩`), `ℕ` (`|n + 1, +⟩`), and
`ℕ` (`|n + 1, -⟩`). -/
abbrev DressedIndex : Type := Unit ⊕ ℕ ⊕ ℕ

/-- Vector family `{|0, g⟩} ∪ {|n + 1, +⟩, |n + 1, -⟩}_{n ≥ 0}`. -/
def dressedVec (p : JCParams) : DressedIndex → JCHilbertSpace
  | .inl () => stateGround 0
  | .inr (.inl k) => p.dressedPlus (k + 1)
  | .inr (.inr k) => p.dressedMinus (k + 1)

/-- Eigenenergy sequence matching `dressedVec`. -/
def dressedEnergy (p : JCParams) : DressedIndex → ℝ
  | .inl () => p.groundEnergy
  | .inr (.inl k) => p.energyPlus (k + 1)
  | .inr (.inr k) => p.energyMinus (k + 1)

private lemma inner_dressedPlus_dressedPlus (p : JCParams) {j k : ℕ} :
    ⟪p.dressedPlus (j + 1), p.dressedPlus (k + 1)⟫_ℂ = if j = k then 1 else 0 := by
  rw [dressedPlus, dressedPlus]
  simp only [Nat.add_sub_cancel, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_stateExcited_stateExcited, inner_stateGround_stateGround,
    inner_stateExcited_stateGround, inner_stateGround_stateExcited, Complex.conj_ofReal,
    mul_zero, add_zero, zero_add]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hnorm := p.mixingCoeffs_norm_sq (j + 1)
    rw [sq, sq] at hnorm
    exact_mod_cast hnorm
  · simp [hjk]

private lemma inner_dressedMinus_dressedMinus (p : JCParams) {j k : ℕ} :
    ⟪p.dressedMinus (j + 1), p.dressedMinus (k + 1)⟫_ℂ = if j = k then 1 else 0 := by
  rw [dressedMinus, dressedMinus]
  simp only [Nat.add_sub_cancel, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_stateExcited_stateExcited, inner_stateGround_stateGround,
    inner_stateExcited_stateGround, inner_stateGround_stateExcited, Complex.conj_ofReal,
    mul_zero, sub_zero, zero_sub]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, mul_one]
    have hnorm := p.mixingCoeffs_norm_sq (j + 1)
    rw [sq, sq] at hnorm
    have hreal : (p.mixingCoeffs (j + 1)).2 * (p.mixingCoeffs (j + 1)).2 -
        (p.mixingCoeffs (j + 1)).1 * -(p.mixingCoeffs (j + 1)).1 = 1 := by linarith
    exact_mod_cast hreal
  · simp [hjk]

private lemma inner_dressedPlus_dressedMinus (p : JCParams) {j k : ℕ} :
    ⟪p.dressedPlus (j + 1), p.dressedMinus (k + 1)⟫_ℂ = 0 := by
  rw [dressedPlus, dressedMinus]
  simp only [Nat.add_sub_cancel, inner_add_left, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_stateExcited_stateExcited, inner_stateGround_stateGround,
    inner_stateExcited_stateGround, inner_stateGround_stateExcited, Complex.conj_ofReal,
    mul_zero, zero_add]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, mul_one]; ring
  · simp [hjk]

/-- Orthonormality of the dressed eigenfamily `dressedVec`. -/
theorem orthonormal_dressedVec (p : JCParams) : Orthonormal ℂ p.dressedVec := by
  rw [orthonormal_iff_ite]
  rintro (u | j | j) (v | k | k)
  · have hnorm : ‖stateGround 0‖ = 1 := by
      rw [stateGround, HilbertTensor.norm_tmul]
      have hf : ‖fockVec 0‖ = 1 := by simp [fockVec]
      have hq : ‖qubitGround‖ = 1 := by simp [qubitGround]
      rw [hf, hq, mul_one]
    simp [dressedVec, hnorm]
  · simp only [dressedVec, dressedPlus, Nat.add_sub_cancel, inner_add_right, inner_smul_right,
      inner_stateGround_stateExcited, inner_stateGround_stateGround, Nat.zero_ne_add_one,
      ↓reduceIte, mul_zero, add_zero, reduceCtorEq]
  · simp only [dressedVec, dressedMinus, Nat.add_sub_cancel, inner_sub_right, inner_smul_right,
      inner_stateGround_stateExcited, inner_stateGround_stateGround, Nat.zero_ne_add_one,
      ↓reduceIte, mul_zero, sub_zero, reduceCtorEq]
  · simp only [dressedVec, dressedPlus, Nat.add_sub_cancel, inner_add_left, inner_smul_left,
      inner_stateExcited_stateGround, inner_stateGround_stateGround, Nat.add_one_ne_zero,
      ↓reduceIte, mul_zero, add_zero, reduceCtorEq]
  · simpa [dressedVec] using p.inner_dressedPlus_dressedPlus (j := j) (k := k)
  · simpa [dressedVec] using p.inner_dressedPlus_dressedMinus (j := j) (k := k)
  · simp only [dressedVec, dressedMinus, Nat.add_sub_cancel, inner_sub_left, inner_smul_left,
      inner_stateExcited_stateGround, inner_stateGround_stateGround, Nat.add_one_ne_zero,
      ↓reduceIte, mul_zero, sub_zero, reduceCtorEq]
  · have hsym : ⟪p.dressedMinus (j + 1), p.dressedPlus (k + 1)⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      exact p.inner_dressedPlus_dressedMinus (j := k) (k := j)
    simpa [dressedVec] using hsym
  · simpa [dressedVec] using p.inner_dressedMinus_dressedMinus (j := j) (k := k)

/-- Completeness of the dressed eigenfamily `dressedVec` in `JCHilbertSpace`. -/
theorem orthogonal_span_dressedVec_eq_bot (p : JCParams) :
    (span ℂ (Set.range p.dressedVec))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  have hprod_in_span : ∀ q : ℕ × Fin 2, jcProdBasis q ∈ span ℂ (Set.range p.dressedVec) := by
    rintro ⟨n, i⟩
    fin_cases i
    · change jcProdBasis (n, 0) ∈ _
      rw [jcProdBasis_zero]
      rcases n with _ | m
      · exact subset_span ⟨.inl (), rfl⟩
      · have hplus : p.dressedPlus (m + 1) ∈ span ℂ (Set.range p.dressedVec) :=
          subset_span ⟨.inr (.inl m), rfl⟩
        have hminus : p.dressedMinus (m + 1) ∈ span ℂ (Set.range p.dressedVec) :=
          subset_span ⟨.inr (.inr m), rfl⟩
        have hlin : ((p.mixingCoeffs (m + 1)).2 : ℂ) • p.dressedPlus (m + 1) -
            ((p.mixingCoeffs (m + 1)).1 : ℂ) • p.dressedMinus (m + 1) = stateGround (m + 1) := by
          rw [dressedPlus, dressedMinus, Nat.add_sub_cancel, smul_add, smul_sub, smul_smul,
            smul_smul, smul_smul, smul_smul]
          let c := ((p.mixingCoeffs (m + 1)).1 : ℂ)
          let s := ((p.mixingCoeffs (m + 1)).2 : ℂ)
          have hnorm : c ^ 2 + s ^ 2 = 1 := by
            dsimp [c, s]; exact_mod_cast p.mixingCoeffs_norm_sq (m + 1)
          calc
            (s * c) • stateExcited m + (s * s) • stateGround (m + 1) -
                ((c * s) • stateExcited m - (c * c) • stateGround (m + 1))
              = (c ^ 2 + s ^ 2) • stateGround (m + 1) := by
                  rw [add_smul, show s * c = c * s by ring, show c ^ 2 = c * c by ring,
                    show s ^ 2 = s * s by ring]
                  abel
            _ = stateGround (m + 1) := by rw [hnorm, one_smul]
        rw [← hlin]
        exact sub_mem (smul_mem _ _ hplus) (smul_mem _ _ hminus)
    · change jcProdBasis (n, 1) ∈ _
      rw [jcProdBasis_one]
      have hplus : p.dressedPlus (n + 1) ∈ span ℂ (Set.range p.dressedVec) :=
        subset_span ⟨.inr (.inl n), rfl⟩
      have hminus : p.dressedMinus (n + 1) ∈ span ℂ (Set.range p.dressedVec) :=
        subset_span ⟨.inr (.inr n), rfl⟩
      have hlin : ((p.mixingCoeffs (n + 1)).1 : ℂ) • p.dressedPlus (n + 1) +
          ((p.mixingCoeffs (n + 1)).2 : ℂ) • p.dressedMinus (n + 1) = stateExcited n := by
        rw [dressedPlus, dressedMinus, Nat.add_sub_cancel, smul_add, smul_sub, smul_smul,
          smul_smul, smul_smul, smul_smul]
        let c := ((p.mixingCoeffs (n + 1)).1 : ℂ)
        let s := ((p.mixingCoeffs (n + 1)).2 : ℂ)
        have hnorm : c ^ 2 + s ^ 2 = 1 := by
          dsimp [c, s]; exact_mod_cast p.mixingCoeffs_norm_sq (n + 1)
        calc
          (c * c) • stateExcited n + (c * s) • stateGround (n + 1) +
              ((s * s) • stateExcited n - (s * c) • stateGround (n + 1))
            = (c ^ 2 + s ^ 2) • stateExcited n := by
                rw [add_smul, show s * c = c * s by ring, show c ^ 2 = c * c by ring,
                  show s ^ 2 = s * s by ring]
                abel
          _ = stateExcited n := by rw [hnorm, one_smul]
      rw [← hlin]
      exact add_mem (smul_mem _ _ hplus) (smul_mem _ _ hminus)
  exact jcProdBasis.repr.injective (by
    ext q
    have hk : ⟪jcProdBasis q, ψ⟫_ℂ = 0 := hψ (jcProdBasis q) (hprod_in_span q)
    simpa [HilbertBasis.repr_apply_apply] using hk)

/-- Complete orthonormal Hilbert basis `{|0, g⟩} ∪ {|n + 1, +⟩, |n + 1, -⟩}_{n ≥ 0}` of
`JCHilbertSpace`. -/
def dressedBasis (p : JCParams) : HilbertBasis DressedIndex ℂ JCHilbertSpace :=
  HilbertBasis.mkOfOrthogonalEqBot p.orthonormal_dressedVec p.orthogonal_span_dressedVec_eq_bot

/-- Evaluation of `dressedBasis`. -/
@[simp, grind =]
theorem dressedBasis_apply (p : JCParams) (idx : DressedIndex) :
    p.dressedBasis idx = p.dressedVec idx := by
  rw [dressedBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Unitary multiplier sequence `idx ↦ exp(-i E_{idx} t)` as an `ℓ^∞` element. -/
def evolutionSeq (p : JCParams) (t : ℝ) : ℓ^∞(DressedIndex, ℂ) :=
  ⟨fun idx ↦ Complex.exp (-Complex.I * ((p.dressedEnergy idx : ℝ) : ℂ) * t), by
    refine memℓp_infty ⟨1, fun x hx ↦ ?_⟩
    rcases hx with ⟨idx, rfl⟩
    change ‖Complex.exp (-Complex.I * ((p.dressedEnergy idx : ℝ) : ℂ) * t)‖ ≤ 1
    rw [show (-Complex.I * ((p.dressedEnergy idx : ℝ) : ℂ) * t) =
        ((-(p.dressedEnergy idx * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]⟩

@[simp]
theorem evolutionSeq_apply (p : JCParams) (t : ℝ) (idx : DressedIndex) :
    p.evolutionSeq t idx = Complex.exp (-Complex.I * ((p.dressedEnergy idx : ℝ) : ℂ) * t) :=
  rfl

/-- Unitary time-evolution operator `U_t = exp(-i t H)`, defined via spectral
diagonalization on the completeSpace dressed eigenbasis `dressedBasis`. -/
def unitaryEvolution (p : JCParams) (t : ℝ) : JCHilbertSpace →L[ℂ] JCHilbertSpace :=
  (p.dressedBasis.repr.symm : ℓ²(DressedIndex, ℂ) →L[ℂ] JCHilbertSpace) ∘L
    lp.diagonalCLM (p := 2) (p.evolutionSeq t) ∘L
    (p.dressedBasis.repr : JCHilbertSpace →L[ℂ] ℓ²(DressedIndex, ℂ))

/-- Exact unitary action on every dressed basis vector:
`U_t |idx⟩ = exp(-i E_idx t) |idx⟩`. -/
@[simp]
theorem unitaryEvolution_dressedVec (p : JCParams) (t : ℝ) (idx : DressedIndex) :
    p.unitaryEvolution t (p.dressedVec idx) =
      Complex.exp (-Complex.I * ((p.dressedEnergy idx : ℝ) : ℂ) * t) • p.dressedVec idx := by
  classical
  rw [unitaryEvolution, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← p.dressedBasis_apply idx]
  change p.dressedBasis.repr.symm
      (lp.diagonalCLM (p := 2) (p.evolutionSeq t) (p.dressedBasis.repr (p.dressedBasis idx))) = _
  rw [p.dressedBasis.repr_self, lp.diagonalCLM_single, evolutionSeq_apply]
  let c : ℂ := Complex.exp (-Complex.I * ((p.dressedEnergy idx : ℝ) : ℂ) * t)
  have h1 : lp.single (p := (2 : ℝ≥0∞)) idx (c * (1 : ℂ)) =
      c • (lp.single (p := (2 : ℝ≥0∞)) idx (1 : ℂ) : ℓ²(DressedIndex, ℂ)) := by
    rw [mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  change p.dressedBasis.repr.symm (lp.single (p := (2 : ℝ≥0∞)) idx (c * (1 : ℂ))) =
    c • p.dressedBasis idx
  rw [h1, map_smul, p.dressedBasis.repr_symm_single]

/-- Group law `U_{t₁ + t₂} = U_{t₁} ∘ U_{t₂}` for the Jaynes–Cummings unitary evolution. -/
theorem unitaryEvolution_add (p : JCParams) (t₁ t₂ : ℝ) :
    p.unitaryEvolution (t₁ + t₂) = p.unitaryEvolution t₁ ∘L p.unitaryEvolution t₂ := by
  have hseq : p.evolutionSeq (t₁ + t₂) = p.evolutionSeq t₁ * p.evolutionSeq t₂ := by
    ext idx
    change p.evolutionSeq (t₁ + t₂) idx = p.evolutionSeq t₁ idx * p.evolutionSeq t₂ idx
    rw [evolutionSeq_apply, evolutionSeq_apply, evolutionSeq_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [unitaryEvolution, hseq, lp.diagonalCLM_mul, unitaryEvolution, unitaryEvolution]
  ext ψ
  simp only [ContinuousLinearMap.comp_apply]
  change p.dressedBasis.repr.symm ((lp.diagonalCLM (p := 2) (p.evolutionSeq t₁))
      ((lp.diagonalCLM (p := 2) (p.evolutionSeq t₂)) (p.dressedBasis.repr ψ))) =
    p.dressedBasis.repr.symm ((lp.diagonalCLM (p := 2) (p.evolutionSeq t₁))
      (p.dressedBasis.repr (p.dressedBasis.repr.symm
        ((lp.diagonalCLM (p := 2) (p.evolutionSeq t₂)) (p.dressedBasis.repr ψ)))))
  rw [p.dressedBasis.repr.apply_symm_apply]

/-- Identity at `t = 0`: `U_0 = I`. -/
@[simp]
theorem unitaryEvolution_zero (p : JCParams) :
    p.unitaryEvolution 0 = ContinuousLinearMap.id ℂ JCHilbertSpace := by
  have h1 : p.evolutionSeq 0 = (1 : ℓ^∞(DressedIndex, ℂ)) := by
    ext idx; change p.evolutionSeq 0 idx = 1; rw [evolutionSeq_apply]; simp
  rw [unitaryEvolution, h1, lp.diagonalCLM_one]
  ext ψ; simp

/-- Unitarity (inner product preservation) of `U_t`: `⟪U_t φ, U_t ψ⟫ = ⟪φ, ψ⟫`. -/
theorem unitaryEvolution_inner (p : JCParams) (t : ℝ) (φ ψ : JCHilbertSpace) :
    ⟪p.unitaryEvolution t φ, p.unitaryEvolution t ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  change ⟪p.dressedBasis.repr.symm
      (lp.diagonalCLM (p := 2) (p.evolutionSeq t) (p.dressedBasis.repr φ)),
    p.dressedBasis.repr.symm
      (lp.diagonalCLM (p := 2) (p.evolutionSeq t) (p.dressedBasis.repr ψ))⟫_ℂ = ⟪φ, ψ⟫_ℂ
  rw [LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum]
  have hterm : ∀ idx : DressedIndex,
      ⟪lp.diagonalCLM (p := 2) (p.evolutionSeq t) (p.dressedBasis.repr φ) idx,
        lp.diagonalCLM (p := 2) (p.evolutionSeq t) (p.dressedBasis.repr ψ) idx⟫_ℂ =
      ⟪p.dressedBasis.repr φ idx, p.dressedBasis.repr ψ idx⟫_ℂ := by
    intro idx
    rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, RCLike.inner_apply, RCLike.inner_apply]
    have hconj : starRingEnd ℂ (p.evolutionSeq t idx) * p.evolutionSeq t idx = 1 := by
      have hre : (-Complex.I * ((p.dressedEnergy idx : ℝ) : ℂ) * t) =
          ((-(p.dressedEnergy idx * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [evolutionSeq_apply, hre, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      ring_nf; simp
    calc
      (p.evolutionSeq t idx * p.dressedBasis.repr ψ idx) *
          (starRingEnd ℂ) (p.evolutionSeq t idx * p.dressedBasis.repr φ idx)
        = (starRingEnd ℂ (p.evolutionSeq t idx) * p.evolutionSeq t idx) *
            (p.dressedBasis.repr ψ idx * (starRingEnd ℂ) (p.dressedBasis.repr φ idx)) := by
            simp [map_mul]; ring
      _ = p.dressedBasis.repr ψ idx * (starRingEnd ℂ) (p.dressedBasis.repr φ idx) := by
            rw [hconj, one_mul]
  simp_rw [hterm]
  rw [← lp.inner_eq_tsum, LinearIsometryEquiv.inner_map_map]

/-- Lower-branch monotonicity threshold condition on `m : ℕ`:
- if `κ = 0`, satisfied automatically for all `m` (minimal index `0`);
- if `κ > 0`, `(√(Δ² + κ²(m + 1)) + √(Δ² + κ² m))⁻¹ < 2 ω_f / κ²`. -/
def satisfiesThresholdCond (p : JCParams) (m : ℕ) : Prop :=
  if p.κ = 0 then True
  else (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
    Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ)))⁻¹ < 2 * p.ωf / p.κ ^ 2

/-- Existence of a natural number satisfying `satisfiesThresholdCond`. -/
theorem exists_satisfiesThresholdCond (p : JCParams) :
    ∃ m : ℕ, p.satisfiesThresholdCond m := by
  by_cases hκ : p.κ = 0
  · exact ⟨0, by simp [satisfiesThresholdCond, hκ]⟩
  · have hκpos : 0 < p.κ := lt_of_le_of_ne p.hκ (Ne.symm hκ)
    have hCpos : 0 < 2 * p.ωf / p.κ ^ 2 := by have := p.hωf; positivity
    obtain ⟨m, hm⟩ := exists_nat_gt ((p.κ ^ 2 / (2 * p.ωf)) ^ 2 / p.κ ^ 2)
    refine ⟨m, ?_⟩
    simp only [satisfiesThresholdCond, hκ, ↓reduceIte]
    have hrad_gt : p.κ ^ 2 / (2 * p.ωf) <
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) := by
      have hsq_lt : (p.κ ^ 2 / (2 * p.ωf)) ^ 2 <
          p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ) := by
        have h1 : (p.κ ^ 2 / (2 * p.ωf)) ^ 2 < p.κ ^ 2 * (m : ℝ) := by
          have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hκpos
          rw [div_lt_iff₀ hκ2] at hm
          linarith
        have h2 : p.κ ^ 2 * (m : ℝ) < p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith [sq_nonneg p.detuning, sq_pos_of_pos hκpos]
        linarith
      exact Real.lt_sqrt_of_sq_lt hsq_lt
    have hden_pos : 0 < Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ)) := by
      have h1 : 0 < Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      linarith [Real.sqrt_nonneg (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ))]
    have hden_gt : p.κ ^ 2 / (2 * p.ωf) <
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
          Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ)) := by
      linarith [Real.sqrt_nonneg (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ))]
    have hprod_gt : 1 < (2 * p.ωf / p.κ ^ 2) *
        (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
          Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ))) := by
      calc
        (1 : ℝ) = (p.κ ^ 2 / (2 * p.ωf)) * (2 * p.ωf / p.κ ^ 2) := by
          field_simp [hκ, p.hωf.ne']
        _ < (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
              Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ))) * (2 * p.ωf / p.κ ^ 2) :=
          mul_lt_mul_of_pos_right hden_gt hCpos
        _ = (2 * p.ωf / p.κ ^ 2) *
            (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
              Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ))) := mul_comm _ _
    exact (inv_lt_iff_one_lt_mul₀ hden_pos).mpr hprod_gt

/-- Minimal natural number `M₀` satisfying `satisfiesThresholdCond`. -/
def thresholdM0 (p : JCParams) : ℕ := by classical exact Nat.find p.exists_satisfiesThresholdCond

/-- `thresholdM0` satisfies `satisfiesThresholdCond`. -/
theorem thresholdM0_spec (p : JCParams) : p.satisfiesThresholdCond p.thresholdM0 := by
  classical exact Nat.find_spec p.exists_satisfiesThresholdCond

/-- Splitting index `K₀ = max 3 M₀` (`≥ 3`, `≥ M₀`). -/
def thresholdK0 (p : JCParams) : ℕ := max 3 p.thresholdM0

/-- Definitional unfolding of `JCParams.thresholdK0`. -/
theorem thresholdK0_def (p : JCParams) : p.thresholdK0 = max 3 p.thresholdM0 := rfl

/-- Lower bound `3 ≤ K₀`. -/
theorem three_le_thresholdK0 (p : JCParams) : 3 ≤ p.thresholdK0 :=
  le_max_left 3 p.thresholdM0

/-- Bound `M₀ ≤ K₀`. -/
theorem thresholdM0_le_thresholdK0 (p : JCParams) : p.thresholdM0 ≤ p.thresholdK0 :=
  le_max_right 3 p.thresholdM0

/-- Monotonicity preservation of `satisfiesThresholdCond`: if `m` satisfies
`satisfiesThresholdCond` and `m ≤ n`, then `n` also satisfies `satisfiesThresholdCond`. -/
theorem satisfiesThresholdCond_mono (p : JCParams) {m n : ℕ} (hm : p.satisfiesThresholdCond m)
    (hmn : m ≤ n) : p.satisfiesThresholdCond n := by
  by_cases hκ : p.κ = 0
  · simp [satisfiesThresholdCond, hκ]
  · simp only [satisfiesThresholdCond, hκ, ↓reduceIte] at hm ⊢
    have hpos_m : 0 < Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ)) := by
      have h1 : 0 < Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      linarith [Real.sqrt_nonneg (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ))]
    have hle : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ)) +
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (m : ℝ)) ≤
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((n + 1 : ℕ) : ℝ)) +
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ)) := by gcongr
    exact (inv_anti₀ hpos_m hle).trans_lt hm

/-- Single-step strict increase `E_{n, -} < E_{n + 1, -}` whenever `n ≥ M₀`. -/
theorem energyMinus_lt_succ_of_ge (p : JCParams) {n : ℕ} (hn : p.thresholdM0 ≤ n) :
    p.energyMinus n < p.energyMinus (n + 1) := by
  have hcond := p.satisfiesThresholdCond_mono p.thresholdM0_spec hn
  rw [energyMinus, energyMinus]
  by_cases hκ : p.κ = 0
  · have hsqrt : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((n + 1 : ℕ) : ℝ)) =
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ)) := by simp [hκ]
    rw [hsqrt]
    have h1 : p.ωf * ((n : ℝ) - 1 / 2) < p.ωf * (((n + 1 : ℕ) : ℝ) - 1 / 2) := by
      apply mul_lt_mul_of_pos_left _ p.hωf; push_cast; linarith
    linarith
  · simp only [satisfiesThresholdCond, hκ, ↓reduceIte] at hcond
    have hκpos : 0 < p.κ := lt_of_le_of_ne p.hκ (Ne.symm hκ)
    let a := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((n + 1 : ℕ) : ℝ))
    let b := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < a + b := by
      linarith [Real.sqrt_nonneg (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))]
    have hdiff_mul : (a - b) * (a + b) = p.κ ^ 2 := by
      have ha2 : a ^ 2 = p.detuning ^ 2 + p.κ ^ 2 * ((n + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
      calc
        (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
        _ = p.κ ^ 2 * (((n + 1 : ℕ) : ℝ) - (n : ℝ)) := by rw [ha2, hb2]; ring
        _ = p.κ ^ 2 := by push_cast; ring
    have hsub_lt : (a - b) / 2 < p.ωf := by
      have h1 : a - b = p.κ ^ 2 * (a + b)⁻¹ := by
        field_simp [hden_pos.ne']; linarith [hdiff_mul]
      rw [h1]
      have h2 : p.κ ^ 2 * (a + b)⁻¹ < p.κ ^ 2 * (2 * p.ωf / p.κ ^ 2) :=
        mul_lt_mul_of_pos_left hcond (sq_pos_of_pos hκpos)
      have h3 : p.κ ^ 2 * (2 * p.ωf / p.κ ^ 2) = 2 * p.ωf := by field_simp [hκ]
      linarith
    have hstep : p.ωf * (((n + 1 : ℕ) : ℝ) - 1 / 2) - p.ωf * ((n : ℝ) - 1 / 2) = p.ωf := by
      push_cast; ring
    change p.ωf * ((n : ℝ) - 1 / 2) - 1 / 2 * b <
        p.ωf * (((n + 1 : ℕ) : ℝ) - 1 / 2) - 1 / 2 * a
    linarith

/-- Strict monotonicity of the lower-branch shifted sequence `S_{k + K₀} = E_{k + K₀, -}`
for all `k ≥ 0`. -/
theorem energyMinus_strictMono_from_K0 (p : JCParams) :
    StrictMono (fun k : ℕ ↦ p.energyMinus (k + p.thresholdK0)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk : p.thresholdM0 ≤ k + p.thresholdK0 := by
    have : p.thresholdM0 ≤ p.thresholdK0 := le_max_right 3 p.thresholdM0; omega
  simpa [Nat.add_assoc, Nat.add_comm 1 p.thresholdK0] using p.energyMinus_lt_succ_of_ge hk

/-- Spectral subspace `H₁ = closed span {|k + 1, +⟩ : k ≥ 0}` of `JCHilbertSpace`. -/
def subspace1 (p : JCParams) : Submodule ℂ JCHilbertSpace :=
  (Submodule.span ℂ (Set.range fun k : ℕ ↦ p.dressedPlus (k + 1))).topologicalClosure

/-- Spectral subspace `H₂ = closed span {|k + K₀, -⟩ : k ≥ 0}` of `JCHilbertSpace`. -/
def subspace2 (p : JCParams) : Submodule ℂ JCHilbertSpace :=
  (Submodule.span ℂ (Set.range fun k : ℕ ↦ p.dressedMinus (k + p.thresholdK0))).topologicalClosure

/-- Finite-dimensional spectral subspace `H₃ = span ({|0, g⟩} ∪ {|m, -⟩ : 1 ≤ m < K₀})`
of dimension `K₀`, serving as the quantum error-correcting code. -/
def subspace3 (p : JCParams) : Submodule ℂ JCHilbertSpace := by
  classical
  exact Submodule.span ℂ
    (insert (stateGround 0)
      ((Finset.Ico 1 p.thresholdK0).image (fun m ↦ p.dressedMinus m) : Set JCHilbertSpace))

/-- Completeness of `subspace1` so orthogonal projection `P₁` exists. -/
theorem completeSpace_subspace1 (p : JCParams) : CompleteSpace p.subspace1 :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Completeness of `subspace2` so orthogonal projection `P₂` exists. -/
theorem completeSpace_subspace2 (p : JCParams) : CompleteSpace p.subspace2 :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Finite-dimensionality of `subspace3` so orthogonal projection `P₃` exists. -/
theorem finiteDimensional_subspace3 (p : JCParams) : FiniteDimensional ℂ p.subspace3 := by
  classical
  refine FiniteDimensional.span_of_finite ℂ ?_
  exact Set.Finite.insert (stateGround 0) (Finset.finite_toSet _)

/-- Orthogonal projection instance on `subspace1`. -/
instance instHasOrthogonalProjectionSubspace1 (p : JCParams) :
    p.subspace1.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ JCHilbertSpace _ _ _ p.subspace1
    p.completeSpace_subspace1

/-- Orthogonal projection instance on `subspace2`. -/
instance instHasOrthogonalProjectionSubspace2 (p : JCParams) :
    p.subspace2.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ JCHilbertSpace _ _ _ p.subspace2
    p.completeSpace_subspace2

/-- Orthogonal projection instance on `subspace3`. -/
instance instHasOrthogonalProjectionSubspace3 (p : JCParams) :
    p.subspace3.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ JCHilbertSpace _ _ _ p.subspace3
    (p.finiteDimensional_subspace3.completeSpace ℂ p.subspace3)

/-- Orthonormal basis of `subspace3` (`|0, g⟩` together with `|m, -⟩` for `1 ≤ m < K₀`). -/
def subspace3BasisVec (p : JCParams) : Fin p.thresholdK0 → JCHilbertSpace :=
  fun i ↦ if i.1 = 0 then stateGround 0 else p.dressedMinus i.1

/-- Orthonormality of `subspace3BasisVec` in `JCHilbertSpace`. -/
theorem orthonormal_subspace3BasisVec (p : JCParams) :
    Orthonormal ℂ p.subspace3BasisVec := by
  let f : Fin p.thresholdK0 → DressedIndex := fun i ↦
    if i.1 = 0 then (Sum.inl () : DressedIndex) else Sum.inr (Sum.inr (i.1 - 1))
  have hinj : Function.Injective f := by
    intro i j hij; ext
    rcases Nat.eq_zero_or_pos i.1 with hi | hi <;> rcases Nat.eq_zero_or_pos j.1 with hj | hj
    · omega
    · simp [f, hi, hj.ne'] at hij
    · simp [f, hi.ne', hj] at hij
    · simp only [f, hi.ne', hj.ne', ↓reduceIte, Sum.inr.injEq] at hij; omega
  have hcomp : p.subspace3BasisVec = p.dressedVec ∘ f := by
    ext i
    rcases Nat.eq_zero_or_pos i.1 with hi | hi
    · simp [subspace3BasisVec, f, hi, dressedVec]
    · simp [subspace3BasisVec, f, hi.ne', dressedVec, Nat.sub_add_cancel hi]
  rw [hcomp]
  exact p.orthonormal_dressedVec.comp f hinj

private lemma subspace3_eq_span_basis (p : JCParams) :
    Submodule.span ℂ (Set.range p.subspace3BasisVec) = p.subspace3 := by
  classical
  rw [subspace3]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.eq_zero_or_pos i.1 with hi | hi
    · left; simp [subspace3BasisVec, hi]
    · right; exact ⟨i.1, ⟨hi, i.2⟩, by simp [subspace3BasisVec, hi.ne']⟩
  · rintro (rfl | ⟨m, ⟨hm1, hmK⟩, rfl⟩)
    · have h0 : 0 < p.thresholdK0 := lt_of_lt_of_le (by norm_num) (le_max_left 3 p.thresholdM0)
      exact ⟨⟨0, h0⟩, by simp [subspace3BasisVec]⟩
    · have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
      exact ⟨⟨m, hmK⟩, by simp [subspace3BasisVec, hm0]⟩

/-- Exact dimension `dim H₃ = K₀` (with `K₀ ≥ 3`). -/
theorem finrank_subspace3 (p : JCParams) : Module.finrank ℂ p.subspace3 = p.thresholdK0 := by
  rw [← p.subspace3_eq_span_basis,
    finrank_span_eq_card (p.orthonormal_subspace3BasisVec.linearIndependent), Fintype.card_fin]

/-- Non-triviality `subspace3 ≠ ⊥` (`dim H₃ = K₀ ≥ 3`). -/
theorem subspace3_ne_bot (p : JCParams) : p.subspace3 ≠ ⊥ := by
  intro hbot
  have hfin := p.finrank_subspace3
  rw [hbot, finrank_bot] at hfin
  have hK : 3 ≤ p.thresholdK0 := le_max_left 3 p.thresholdM0
  omega

private lemma dressedVec_mem_sup_subspaces (p : JCParams) (idx : DressedIndex) :
    p.dressedVec idx ∈ p.subspace1 ⊔ p.subspace2 ⊔ p.subspace3 := by
  classical
  rcases idx with ⟨⟩ | k | k
  · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl rfl))
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  · by_cases hk : k + 1 < p.thresholdK0
    · refine Submodule.mem_sup_right ?_
      apply Submodule.subset_span; right
      exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_Ico.mpr ⟨Nat.succ_pos _, hk⟩, rfl⟩
    · have hk_ge : p.thresholdK0 ≤ k + 1 := Nat.le_of_not_lt hk
      refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      refine ⟨k + 1 - p.thresholdK0, ?_⟩
      simp [dressedVec, show k + 1 - p.thresholdK0 + p.thresholdK0 = k + 1 by omega]

private lemma basis_inner_zero {idx₁ idx₂ : DressedIndex} (hne : idx₁ ≠ idx₂) (p : JCParams) :
    ⟪p.dressedVec idx₁, p.dressedVec idx₂⟫_ℂ = 0 :=
  p.orthonormal_dressedVec.2 hne

private lemma isOrtho_closure_of_basis
    {S₁ S₂ : Set JCHilbertSpace}
    (hS : ∀ a ∈ S₁, ∀ b ∈ S₂, ⟪a, b⟫_ℂ = 0) :
    (Submodule.span ℂ S₁).topologicalClosure ⟂ (Submodule.span ℂ S₂).topologicalClosure := by
  have hsp : Submodule.span ℂ S₁ ⟂ Submodule.span ℂ S₂ := Submodule.isOrtho_span.mpr hS
  rw [Submodule.isOrtho_iff_le] at hsp ⊢
  rw [Submodule.orthogonal_closure]
  exact Submodule.topologicalClosure_minimal (Submodule.span ℂ S₁) hsp
    (Submodule.isClosed_orthogonal (K := Submodule.span ℂ S₂))

/-- Pairwise orthogonality `H₁ ⊥ H₂`. -/
theorem subspace1_orthogonal_subspace2 (p : JCParams) :
    ∀ u ∈ p.subspace1, ∀ v ∈ p.subspace2, ⟪u, v⟫_ℂ = 0 := by
  have ho : p.subspace1 ⟂ p.subspace2 := by
    refine isOrtho_closure_of_basis ?_
    rintro a ⟨j, rfl⟩ b ⟨k, rfl⟩
    have hK : 1 ≤ p.thresholdK0 := by
      have : 3 ≤ p.thresholdK0 := le_max_left 3 p.thresholdM0; omega
    have ha : (fun m : ℕ ↦ p.dressedPlus (m + 1)) j = p.dressedVec (.inr (.inl j)) := rfl
    have hb : (fun m : ℕ ↦ p.dressedMinus (m + p.thresholdK0)) k =
        p.dressedVec (.inr (.inr (k + p.thresholdK0 - 1))) := by
      simp [dressedVec, show k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 by omega]
    rw [ha, hb]
    exact p.basis_inner_zero (by simp)
  exact fun u hu v hv ↦ ho.inner_eq hu hv

/-- Pairwise orthogonality `H₁ ⊥ H₃`. -/
theorem subspace1_orthogonal_subspace3 (p : JCParams) :
    ∀ u ∈ p.subspace1, ∀ v ∈ p.subspace3, ⟪u, v⟫_ℂ = 0 := by
  classical
  have ho : p.subspace1 ⟂ p.subspace3 := by
    rw [Submodule.isOrtho_iff_le]
    have hle : Submodule.span ℂ (Set.range fun k : ℕ ↦ p.dressedPlus (k + 1)) ≤ p.subspace3ᗮ := by
      rw [← Submodule.isOrtho_iff_le]
      refine Submodule.isOrtho_span.mpr ?_
      rintro a ⟨k, rfl⟩ b (rfl | hb)
      · exact p.basis_inner_zero (idx₁ := .inr (.inl k)) (idx₂ := .inl ()) (by simp)
      · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Ico] at hb
        obtain ⟨m, hm, rfl⟩ := hb
        have hm1 : 1 ≤ m := hm.1
        have hb' : p.dressedMinus m = p.dressedVec (.inr (.inr (m - 1))) := by
          simp [dressedVec, Nat.sub_add_cancel hm1]
        rw [hb']
        exact p.basis_inner_zero (idx₁ := .inr (.inl k)) (idx₂ := .inr (.inr (m - 1))) (by simp)
    exact Submodule.topologicalClosure_minimal _ hle
      (Submodule.isClosed_orthogonal (K := p.subspace3))
  exact fun u hu v hv ↦ ho.inner_eq hu hv

/-- Pairwise orthogonality `H₂ ⊥ H₃`. -/
theorem subspace2_orthogonal_subspace3 (p : JCParams) :
    ∀ u ∈ p.subspace2, ∀ v ∈ p.subspace3, ⟪u, v⟫_ℂ = 0 := by
  classical
  have ho : p.subspace2 ⟂ p.subspace3 := by
    rw [Submodule.isOrtho_iff_le]
    have hK : 1 ≤ p.thresholdK0 := by
      have : 3 ≤ p.thresholdK0 := le_max_left 3 p.thresholdM0; omega
    have hle : Submodule.span ℂ (Set.range fun k : ℕ ↦ p.dressedMinus (k + p.thresholdK0)) ≤
        p.subspace3ᗮ := by
      rw [← Submodule.isOrtho_iff_le]
      refine Submodule.isOrtho_span.mpr ?_
      rintro a ⟨k, rfl⟩ b (rfl | hb)
      · have ha : (fun m : ℕ ↦ p.dressedMinus (m + p.thresholdK0)) k =
            p.dressedVec (.inr (.inr (k + p.thresholdK0 - 1))) := by
          simp [dressedVec, show k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 by omega]
        rw [ha]
        exact p.basis_inner_zero (idx₁ := .inr (.inr (k + p.thresholdK0 - 1)))
          (idx₂ := .inl ()) (by simp)
      · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Ico] at hb
        obtain ⟨m, hm, rfl⟩ := hb
        obtain ⟨hm1, hmK⟩ := hm
        have ha : (fun m : ℕ ↦ p.dressedMinus (m + p.thresholdK0)) k =
            p.dressedVec (.inr (.inr (k + p.thresholdK0 - 1))) := by
          simp [dressedVec, show k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 by omega]
        have hb' : p.dressedMinus m = p.dressedVec (.inr (.inr (m - 1))) := by
          simp [dressedVec, Nat.sub_add_cancel hm1]
        rw [ha, hb']
        refine p.basis_inner_zero ?_
        intro h
        simp only [Sum.inr.injEq] at h
        omega
    exact Submodule.topologicalClosure_minimal _ hle
      (Submodule.isClosed_orthogonal (K := p.subspace3))
  exact fun u hu v hv ↦ ho.inner_eq hu hv

/-- Completeness of the direct-sum partition `H = H₁ ⊕ H₂ ⊕ H₃`:
any vector orthogonal to `H₁ ⊔ H₂ ⊔ H₃` is `0`. -/
theorem orthogonal_sup_subspaces_eq_bot (p : JCParams) :
    (p.subspace1 ⊔ p.subspace2 ⊔ p.subspace3)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  rw [← p.orthogonal_span_dressedVec_eq_bot]
  intro v hv
  refine hψ v ?_
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨idx, rfl⟩ := hw
    exact p.dressedVec_mem_sup_subspaces idx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- Orthogonal projection composition vanishes between distinct partition subspaces: `P₁ P₂ = 0`. -/
theorem starProjection_comp_subspace1_subspace2 (p : JCParams) :
    p.subspace1.starProjection ∘L p.subspace2.starProjection = 0 := by
  rw [Submodule.starProjection_comp_starProjection_eq_zero_iff, Submodule.isOrtho_iff_inner_eq]
  exact p.subspace1_orthogonal_subspace2

/-- Orthogonal projection composition vanishes between distinct partition subspaces: `P₁ P₃ = 0`. -/
theorem starProjection_comp_subspace1_subspace3 (p : JCParams) :
    p.subspace1.starProjection ∘L p.subspace3.starProjection = 0 := by
  rw [Submodule.starProjection_comp_starProjection_eq_zero_iff, Submodule.isOrtho_iff_inner_eq]
  exact p.subspace1_orthogonal_subspace3

/-- Orthogonal projection composition vanishes between distinct partition subspaces: `P₂ P₃ = 0`. -/
theorem starProjection_comp_subspace2_subspace3 (p : JCParams) :
    p.subspace2.starProjection ∘L p.subspace3.starProjection = 0 := by
  rw [Submodule.starProjection_comp_starProjection_eq_zero_iff, Submodule.isOrtho_iff_inner_eq]
  exact p.subspace2_orthogonal_subspace3

/-- **Resolution of the identity for the spectral splitting `H = H₁ ⊕ H₂ ⊕ H₃`**:
`P₁ + P₂ + P₃ = I`. -/
theorem starProjection_add_subspaces (p : JCParams) :
    p.subspace1.starProjection + p.subspace2.starProjection + p.subspace3.starProjection =
      ContinuousLinearMap.id ℂ JCHilbertSpace := by
  ext ψ
  have hrem : ψ - (p.subspace1.starProjection ψ + p.subspace2.starProjection ψ +
      p.subspace3.starProjection ψ) ∈ (p.subspace1 ⊔ p.subspace2 ⊔ p.subspace3)ᗮ := by
    rw [← Submodule.inf_orthogonal, ← Submodule.inf_orthogonal]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u hu
      have hu1 : ⟪u, ψ - p.subspace1.starProjection ψ⟫_ℂ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal ψ u hu
      have hu2 : ⟪u, p.subspace2.starProjection ψ⟫_ℂ = 0 :=
        p.subspace1_orthogonal_subspace2 u hu _ (Submodule.starProjection_apply_mem _ ψ)
      have hu3 : ⟪u, p.subspace3.starProjection ψ⟫_ℂ = 0 :=
        p.subspace1_orthogonal_subspace3 u hu _ (Submodule.starProjection_apply_mem _ ψ)
      have hvec : ψ - (p.subspace1.starProjection ψ + p.subspace2.starProjection ψ +
          p.subspace3.starProjection ψ) =
          (ψ - p.subspace1.starProjection ψ) - p.subspace2.starProjection ψ -
            p.subspace3.starProjection ψ := by abel
      rw [hvec, inner_sub_right, inner_sub_right, hu1, hu2, hu3, sub_zero, sub_zero]
    · intro u hu
      have hu1 : ⟪u, p.subspace1.starProjection ψ⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact p.subspace1_orthogonal_subspace2 _ (Submodule.starProjection_apply_mem _ ψ) u hu
      have hu2 : ⟪u, ψ - p.subspace2.starProjection ψ⟫_ℂ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal ψ u hu
      have hu3 : ⟪u, p.subspace3.starProjection ψ⟫_ℂ = 0 :=
        p.subspace2_orthogonal_subspace3 u hu _ (Submodule.starProjection_apply_mem _ ψ)
      have hvec : ψ - (p.subspace1.starProjection ψ + p.subspace2.starProjection ψ +
          p.subspace3.starProjection ψ) =
          (ψ - p.subspace2.starProjection ψ) - p.subspace1.starProjection ψ -
            p.subspace3.starProjection ψ := by abel
      rw [hvec, inner_sub_right, inner_sub_right, hu2, hu1, hu3, sub_zero, sub_zero]
    · intro u hu
      have hu1 : ⟪u, p.subspace1.starProjection ψ⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact p.subspace1_orthogonal_subspace3 _ (Submodule.starProjection_apply_mem _ ψ) u hu
      have hu2 : ⟪u, p.subspace2.starProjection ψ⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact p.subspace2_orthogonal_subspace3 _ (Submodule.starProjection_apply_mem _ ψ) u hu
      have hu3 : ⟪u, ψ - p.subspace3.starProjection ψ⟫_ℂ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal ψ u hu
      have hvec : ψ - (p.subspace1.starProjection ψ + p.subspace2.starProjection ψ +
          p.subspace3.starProjection ψ) =
          (ψ - p.subspace3.starProjection ψ) - p.subspace1.starProjection ψ -
            p.subspace2.starProjection ψ := by abel
      rw [hvec, inner_sub_right, inner_sub_right, hu3, hu1, hu2, sub_zero, sub_zero]
  rw [p.orthogonal_sup_subspaces_eq_bot, Submodule.mem_bot] at hrem
  have := sub_eq_zero.mp hrem
  simpa using this.symm

/-- Invariance of `subspace1` under the unitary group `U_t = exp(-i t H)`. -/
theorem unitaryEvolution_mem_subspace1 (p : JCParams) (t : ℝ) {ψ : JCHilbertSpace}
    (hψ : ψ ∈ p.subspace1) : p.unitaryEvolution t ψ ∈ p.subspace1 := by
  let S := Submodule.span ℂ (Set.range fun k : ℕ ↦ p.dressedPlus (k + 1))
  have hS : ∀ v ∈ S, p.unitaryEvolution t v ∈ p.subspace1 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      change p.unitaryEvolution t (p.dressedVec (.inr (.inl k))) ∈ p.subspace1
      rw [p.unitaryEvolution_dressedVec]
      exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨k, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  let T : Submodule ℂ JCHilbertSpace :=
    Submodule.comap (p.unitaryEvolution t).toLinearMap p.subspace1
  have hT_closed : IsClosed (T : Set JCHilbertSpace) :=
    (Submodule.isClosed_topologicalClosure _).preimage (p.unitaryEvolution t).continuous
  exact Submodule.topologicalClosure_minimal S hS hT_closed hψ

/-- Invariance of `subspace2` under the unitary group `U_t = exp(-i t H)`. -/
theorem unitaryEvolution_mem_subspace2 (p : JCParams) (t : ℝ) {ψ : JCHilbertSpace}
    (hψ : ψ ∈ p.subspace2) : p.unitaryEvolution t ψ ∈ p.subspace2 := by
  let S := Submodule.span ℂ (Set.range fun k : ℕ ↦ p.dressedMinus (k + p.thresholdK0))
  have hK : 1 ≤ p.thresholdK0 := by
    have : 3 ≤ p.thresholdK0 := le_max_left 3 p.thresholdM0; omega
  have hS : ∀ v ∈ S, p.unitaryEvolution t v ∈ p.subspace2 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      have hvec : p.dressedMinus (k + p.thresholdK0) =
          p.dressedVec (.inr (.inr (k + p.thresholdK0 - 1))) := by
        simp [dressedVec, show k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 by omega]
      change p.unitaryEvolution t (p.dressedMinus (k + p.thresholdK0)) ∈ p.subspace2
      rw [hvec, p.unitaryEvolution_dressedVec]
      refine Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨k, ?_⟩))
      simp [dressedVec, show k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 by omega]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  let T : Submodule ℂ JCHilbertSpace :=
    Submodule.comap (p.unitaryEvolution t).toLinearMap p.subspace2
  have hT_closed : IsClosed (T : Set JCHilbertSpace) :=
    (Submodule.isClosed_topologicalClosure _).preimage (p.unitaryEvolution t).continuous
  exact Submodule.topologicalClosure_minimal S hS hT_closed hψ

/-- Invariance of `subspace3` under the unitary group `U_t = exp(-i t H)`. -/
theorem unitaryEvolution_mem_subspace3 (p : JCParams) (t : ℝ) {ψ : JCHilbertSpace}
    (hψ : ψ ∈ p.subspace3) : p.unitaryEvolution t ψ ∈ p.subspace3 := by
  classical
  rw [subspace3] at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem w hw =>
    rcases hw with rfl | hb
    · change p.unitaryEvolution t (p.dressedVec (.inl ())) ∈ _
      rw [p.unitaryEvolution_dressedVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Ico] at hb
      obtain ⟨m, hm, rfl⟩ := hb
      have hm1 : 1 ≤ m := hm.1
      have hvec : p.dressedMinus m = p.dressedVec (.inr (.inr (m - 1))) := by
        simp [dressedVec, Nat.sub_add_cancel hm1]
      rw [hvec, p.unitaryEvolution_dressedVec]
      refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ?_))
      simpa only [Finset.mem_coe, Finset.mem_image, Finset.mem_Ico] using
        ⟨m, hm, by simp [dressedVec, Nat.sub_add_cancel hm1]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Every upper-branch dressed state `|k + 1, +⟩` belongs to `H₁`. -/
theorem dressedPlus_mem_subspace1 (p : JCParams) (k : ℕ) :
    p.dressedPlus (k + 1) ∈ p.subspace1 :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Every shifted lower-branch dressed state `|k + K₀, -⟩` belongs to `H₂`. -/
theorem dressedMinus_mem_subspace2 (p : JCParams) (k : ℕ) :
    p.dressedMinus (k + p.thresholdK0) ∈ p.subspace2 :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Ground state `|0, g⟩` belongs to `H₃`. -/
theorem stateGround_zero_mem_subspace3 (p : JCParams) :
    stateGround 0 ∈ p.subspace3 :=
  Submodule.subset_span (Or.inl rfl)

/-- Lower-branch dressed state `|m, -⟩` belongs to `H₃` whenever `1 ≤ m < K₀`. -/
theorem dressedMinus_mem_subspace3 (p : JCParams) {m : ℕ} (hm1 : 1 ≤ m)
    (hmK : m < p.thresholdK0) : p.dressedMinus m ∈ p.subspace3 := by
  classical
  refine Submodule.subset_span (Or.inr ?_)
  exact Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm1, hmK⟩, rfl⟩

/-- Unit norm `‖|n + 1, +⟩‖ = 1`. -/
@[simp]
theorem norm_dressedPlus_succ (p : JCParams) (k : ℕ) :
    ‖p.dressedPlus (k + 1)‖ = 1 :=
  p.orthonormal_dressedVec.norm_eq_one (.inr (.inl k))

/-- Unit norm `‖|n + 1, -⟩‖ = 1`. -/
@[simp]
theorem norm_dressedMinus_succ (p : JCParams) (k : ℕ) :
    ‖p.dressedMinus (k + 1)‖ = 1 :=
  p.orthonormal_dressedVec.norm_eq_one (.inr (.inr k))

/-- Unit norm `‖|0, g⟩‖ = 1`. -/
@[simp]
theorem norm_stateGround_zero : ‖stateGround 0‖ = 1 := by
  rw [stateGround, HilbertTensor.norm_tmul]
  have hf : ‖fockVec 0‖ = 1 := by simp [fockVec]
  have hq : ‖qubitGround‖ = 1 := by simp [qubitGround]
  rw [hf, hq, mul_one]

/-- Inverse law `U_{-t} ∘ U_t = I`. -/
@[simp]
theorem unitaryEvolution_neg_comp (p : JCParams) (t : ℝ) :
    p.unitaryEvolution (-t) ∘L p.unitaryEvolution t = ContinuousLinearMap.id ℂ JCHilbertSpace := by
  rw [← p.unitaryEvolution_add (-t) t, neg_add_cancel, p.unitaryEvolution_zero]

/-- Inverse law `U_t ∘ U_{-t} = I`. -/
@[simp]
theorem unitaryEvolution_comp_neg (p : JCParams) (t : ℝ) :
    p.unitaryEvolution t ∘L p.unitaryEvolution (-t) = ContinuousLinearMap.id ℂ JCHilbertSpace := by
  rw [← p.unitaryEvolution_add t (-t), add_neg_cancel, p.unitaryEvolution_zero]

/-- Adjoint identity `adjoint (U_t) = U_{-t}`. -/
@[simp]
theorem adjoint_unitaryEvolution (p : JCParams) (t : ℝ) :
    ContinuousLinearMap.adjoint (p.unitaryEvolution t) = p.unitaryEvolution (-t) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun φ ψ ↦ ?_).symm
  have h := p.unitaryEvolution_inner (-t) φ (p.unitaryEvolution t ψ)
  have hcomp : p.unitaryEvolution (-t) (p.unitaryEvolution t ψ) = ψ := by
    rw [← ContinuousLinearMap.comp_apply, p.unitaryEvolution_neg_comp, ContinuousLinearMap.id_apply]
  rw [hcomp] at h
  exact h

/-- Any vector in `H₁` vanishes under `P₃`: `P₃ ∘ P₁ = 0`. -/
@[simp]
theorem starProjection_subspace3_comp_subspace1 (p : JCParams) :
    p.subspace3.starProjection ∘L p.subspace1.starProjection = 0 := by
  rw [Submodule.starProjection_comp_starProjection_eq_zero_iff, Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [inner_eq_zero_symm]
  exact p.subspace1_orthogonal_subspace3 v hv u hu

/-- `P₃ ∘ P₂ = 0`. -/
@[simp]
theorem starProjection_subspace3_comp_subspace2 (p : JCParams) :
    p.subspace3.starProjection ∘L p.subspace2.starProjection = 0 := by
  rw [Submodule.starProjection_comp_starProjection_eq_zero_iff, Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [inner_eq_zero_symm]
  exact p.subspace2_orthogonal_subspace3 v hv u hu

/-- `P₁ x = 0` for every `x ∈ H₃`. -/
theorem starProjection_subspace1_of_mem_subspace3 (p : JCParams) {x : JCHilbertSpace}
    (hx : x ∈ p.subspace3) : p.subspace1.starProjection x = 0 := by
  have hx3 : p.subspace3.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
  rw [← hx3, ← ContinuousLinearMap.comp_apply, p.starProjection_comp_subspace1_subspace3,
    zero_apply]

/-- `P₂ x = 0` for every `x ∈ H₃`. -/
theorem starProjection_subspace2_of_mem_subspace3 (p : JCParams) {x : JCHilbertSpace}
    (hx : x ∈ p.subspace3) : p.subspace2.starProjection x = 0 := by
  have hx3 : p.subspace3.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
  rw [← hx3, ← ContinuousLinearMap.comp_apply, p.starProjection_comp_subspace2_subspace3,
    zero_apply]

/-- `P₃ x = 0` for every `x ∈ H₁`. -/
theorem starProjection_subspace3_of_mem_subspace1 (p : JCParams) {x : JCHilbertSpace}
    (hx : x ∈ p.subspace1) : p.subspace3.starProjection x = 0 := by
  have hx1 : p.subspace1.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
  rw [← hx1, ← ContinuousLinearMap.comp_apply, p.starProjection_subspace3_comp_subspace1,
    zero_apply]

/-- `P₃ x = 0` for every `x ∈ H₂`. -/
theorem starProjection_subspace3_of_mem_subspace2 (p : JCParams) {x : JCHilbertSpace}
    (hx : x ∈ p.subspace2) : p.subspace3.starProjection x = 0 := by
  have hx2 : p.subspace2.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
  rw [← hx2, ← ContinuousLinearMap.comp_apply, p.starProjection_subspace3_comp_subspace2,
    zero_apply]

end JCParams

end SpacesAndParameters

end Papers.arxiv_2403_06733

end
