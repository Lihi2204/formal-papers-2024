module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_15596.ReducedDensity
public import Papers.arxiv_2403_15596.SlaterOrbitals
public import Papers.arxiv_2403_15596.SuperoperatorSchur
public import Papers.arxiv_2403_15596.TdciPropagation

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# One-Electron Paired Basis Setup and Exact `B̃` / `B̃⁺` Algebra (Appendix C.1–C.2)

This module formalizes the one-electron paired Slater determinant basis, Kronecker-sum
Hamiltonian, marginalized outer-product kernel, and exact `B̃` / `B̃⁺` pseudoinverse algebra from
Appendix C.1–C.2 (`\label{sect:oneelectron}`, lines 1063–1277, 1350–1370) of
`mainREVISED.tex` (Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka,
and Christine M. Isborn, *Incorporating Memory into Propagation of 1-Electron Reduced Density
Matrices*, `arXiv:2403.15596v4`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15596.pairedDetIdx`, `Papers.arxiv_2403_15596.pairedDetEmb`,
  `Papers.arxiv_2403_15596.oneElectronH1`, `Papers.arxiv_2403_15596.oneElectronFullHam`
- `Papers.arxiv_2403_15596.oneElectron_marginalKernel_eq_kronecker`,
  `Papers.arxiv_2403_15596.oneElectron_sto3g_coreSL`
- `Papers.arxiv_2403_15596.pairedScriptBTensor`, `Papers.arxiv_2403_15596.pairedScriptBMatrix`,
  `Papers.arxiv_2403_15596.pairedBMatrix`, `Papers.arxiv_2403_15596.pairedScriptGramInv`,
  `Papers.arxiv_2403_15596.pairedScriptBPinv`, `Papers.arxiv_2403_15596.pairedBPinv`
- `Papers.arxiv_2403_15596.pairedScriptBMatrix_mul_pairedScriptBPinv`,
  `Papers.arxiv_2403_15596.pairedScriptBPinv_isMoorePenrose`,
  `Papers.arxiv_2403_15596.pairedBPinv_isMoorePenrose`
- `Papers.arxiv_2403_15596.pairedScriptBMatrix_mulVec_kronSum`,
  `Papers.arxiv_2403_15596.pairedScriptBPinv_mulVec_kronSum`,
  `Papers.arxiv_2403_15596.pairedScriptBPinv_mulVec_vecCol`

## Source correspondence

- `\label{sect:oneelectron}`, `\label{eqn:fullham}`, `\label{eqn:H1t}`:
  `pairedDetEmb`, `oneElectronH1`, `oneElectronFullHam`, `oneElectronFullHam_isHermitian`.
- `\label{eqn:coreSLresult}`, `\label{eqn:slmatgen}`:
  `oneElectron_marginalKernel_eq_kronecker`, `oneElectron_sto3g_coreSL`.
- `\label{eqn:bplus}`, `\label{eqn:baction}`, `\label{eqn:newBBplus}`:
  `pairedScriptBMatrix`, `pairedScriptBPinv`, `pairedScriptBMatrix_mul_pairedScriptBPinv`,
  `pairedScriptBPinv_isMoorePenrose`, `pairedBPinv_isMoorePenrose`,
  `pairedScriptBMatrix_mulVec_kronSum`, `pairedScriptBPinv_mulVec_kronSum`,
  `pairedScriptBPinv_mulVec_vecCol`.

## Formalization notes

See `Papers.arxiv_2403_15596.OneElectron` (`appC_sto3g_erratum_counterexample`,
`appC_631g_erratum_counterexample`) for the counterexamples to the trace-free literal formulas
`4 W + 4 I` and `8 W + 4 I`. In addition, line 1090 writes `\mathbf{i}(3) = (3,2)` and
`\mathbf{i}(2) = (1,4)` whereas lines 1095–1096 use `\mathbf{i}(2) = (3,2)` and
`\mathbf{i}(3) = (1,4)`, and lines 1212–1246 transpose off-diagonal `(q, q')` vs `(b, c)` blocks
relative to column-major `vecCol`.
-/

public section

open MeasureTheory
open scoped Matrix Kronecker ComplexOrder

namespace Papers.arxiv_2403_15596

/-! ### 1. Paired Opposite-Spin Slater Determinants and 1-Electron Hamiltonians -/

section Setup

private lemma spinUpIdx_ne_spinDownIdx_oe {K : ℕ} (a b : Fin K) :
    spinUpIdx a ≠ spinDownIdx b := by
  intro h
  have hp := congrArg spinOrbitalSpinParity h
  simp at hp

private lemma spinUpIdx_inj_oe {K : ℕ} {a b : Fin K} (h : spinUpIdx a = spinUpIdx b) :
    a = b := by
  have hs := congrArg spinOrbitalSpatialIdx h
  simpa using hs

private lemma spinDownIdx_inj_oe {K : ℕ} {a b : Fin K} (h : spinDownIdx a = spinDownIdx b) :
    a = b := by
  have hs := congrArg spinOrbitalSpatialIdx h
  simpa using hs

/-- 0-indexed `K × K` product index flattened to `Fin (K * K)` via row-major `finProdFinEquiv`. -/
def pairedDetIdx (K : ℕ) : Fin K × Fin K ≃ Fin (K * K) :=
  finProdFinEquiv

theorem pairedDetIdx_def (K : ℕ) : pairedDetIdx K = finProdFinEquiv := by rfl

/-- Opposite-spin two-electron Slater embedding `(2 * a, 2 * b + 1)` into `Fin (2 * K)` for
`(a, b) ∈ Fin K × Fin K` (`\label{sect:oneelectron}`): `0`-th spin-orbital is spin-up `α` in MO
`a`, `1`-st is spin-down `β` in MO `b`. -/
def pairedDetEmb {K : ℕ} (ab : Fin K × Fin K) : Fin 2 ↪ Fin (2 * K) where
  toFun j := if j = 0 then spinUpIdx ab.1 else spinDownIdx ab.2
  inj' j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd h (spinUpIdx_ne_spinDownIdx_oe ab.1 ab.2)
    · exact absurd h.symm (spinUpIdx_ne_spinDownIdx_oe ab.1 ab.2)
    · rfl

@[simp, grind =] theorem pairedDetEmb_zero {K : ℕ} (ab : Fin K × Fin K) :
    pairedDetEmb ab 0 = spinUpIdx ab.1 := by rfl

@[simp, grind =] theorem pairedDetEmb_one {K : ℕ} (ab : Fin K × Fin K) :
    pairedDetEmb ab 1 = spinDownIdx ab.2 := by rfl

/-- Distinct `(a, b)` pairs yield Slater embeddings with distinct ranges. -/
theorem pairedDetEmb_range_ne {K : ℕ} {p q : Fin K × Fin K} (hpq : p ≠ q) :
    Set.range (pairedDetEmb p) ≠ Set.range (pairedDetEmb q) := by
  intro hEq
  have hp0 : pairedDetEmb p 0 ∈ Set.range (pairedDetEmb q) := hEq ▸ Set.mem_range_self 0
  have hp1 : pairedDetEmb p 1 ∈ Set.range (pairedDetEmb q) := hEq ▸ Set.mem_range_self 1
  obtain ⟨j0, hj0⟩ := hp0
  obtain ⟨j1, hj1⟩ := hp1
  have ha : p.1 = q.1 := by
    fin_cases j0
    · exact spinUpIdx_inj_oe (by simpa using hj0.symm)
    · exact absurd (by simpa using hj0.symm) (spinUpIdx_ne_spinDownIdx_oe p.1 q.2)
  have hb : p.2 = q.2 := by
    fin_cases j1
    · exact absurd (by simpa using hj1) (spinUpIdx_ne_spinDownIdx_oe q.1 p.2)
    · exact spinDownIdx_inj_oe (by simpa using hj1.symm)
  exact hpq (Prod.ext ha hb)

/-- The flattened family `Fin (K * K) → (Fin 2 ↪ Fin (2 * K))` has pairwise distinct ranges. -/
theorem pairedDetEmb_flat_range_ne {K : ℕ} {q q' : Fin (K * K)} (hqq' : q ≠ q') :
    Set.range (pairedDetEmb ((pairedDetIdx K).symm q)) ≠
      Set.range (pairedDetEmb ((pairedDetIdx K).symm q')) :=
  pairedDetEmb_range_ne fun h ↦ hqq' ((pairedDetIdx K).symm.injective h)

/-- One-electron Kronecker-sum matrix `H₁ = h ⊗ I + I ⊗ h` on `Fin K × Fin K` (`eqn:H1t`). -/
def oneElectronH1 {K : ℕ} (h : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
  h ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ) + (1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ h

theorem oneElectronH1_def {K : ℕ} (h : Matrix (Fin K) (Fin K) ℂ) :
    oneElectronH1 h = h ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ) +
      (1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ h := by rfl

@[simp, grind =] theorem oneElectronH1_apply {K : ℕ} (h : Matrix (Fin K) (Fin K) ℂ)
    (p q : Fin K × Fin K) :
    oneElectronH1 h p q =
      h p.1 q.1 * (if p.2 = q.2 then (1 : ℂ) else 0) +
        (if p.1 = q.1 then (1 : ℂ) else 0) * h p.2 q.2 := by
  simp [oneElectronH1_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- When `h` is Hermitian, `oneElectronH1 h` is Hermitian. -/
theorem oneElectronH1_isHermitian {K : ℕ} {h : Matrix (Fin K) (Fin K) ℂ} (hh : h.IsHermitian) :
    (oneElectronH1 h).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, oneElectronH1_apply, oneElectronH1_apply, star_add, star_mul,
    star_mul]
  have h1 : star (h q.1 p.1) = h p.1 q.1 := by simpa using Matrix.IsHermitian.apply hh p.1 q.1
  have h2 : star (h q.2 p.2) = h p.2 q.2 := by simpa using Matrix.IsHermitian.apply hh p.2 q.2
  rw [h1, h2]
  by_cases hp1 : p.1 = q.1 <;> by_cases hp2 : p.2 = q.2 <;> simp [hp1, hp2, eq_comm]

/-- Full CI non-interacting Hamiltonian `H(t) = \overline{C} (h(t) ⊗ I + I ⊗ h(t)) C^T` in the CI
basis `\Psi_a^{CI} = \sum_q C_{aq} \psi_q^{SL}` (matches `(C H_1 Cᴴ)^T` at line 1166 for
Hermitian `h`, and `C H_1 Cᴴ` at line 1171 when `C` is real). -/
def oneElectronFullHam {K : ℕ} (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (h : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
  (Cᴴ)ᵀ * oneElectronH1 h * Cᵀ

theorem oneElectronFullHam_def {K : ℕ} (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (h : Matrix (Fin K) (Fin K) ℂ) :
    oneElectronFullHam C h = (Cᴴ)ᵀ * oneElectronH1 h * Cᵀ := by rfl

/-- When `h` is Hermitian, `oneElectronFullHam C h` is Hermitian for any `C`. -/
theorem oneElectronFullHam_isHermitian {K : ℕ} (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    {h : Matrix (Fin K) (Fin K) ℂ} (hh : h.IsHermitian) :
    (oneElectronFullHam C h).IsHermitian := by
  rw [oneElectronFullHam_def, show Cᵀ = ((Cᴴ)ᵀ)ᴴ by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]]
  exact Matrix.isHermitian_mul_mul_conjTranspose (Cᴴ)ᵀ (oneElectronH1_isHermitian hh)

/-- When `C` has real entries (line 1173), `oneElectronFullHam C h = C * oneElectronH1 h * Cᴴ`. -/
theorem oneElectronFullHam_eq_of_real {K : ℕ}
    {C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ} (hC : ∀ i j, (C i j).im = 0)
    (h : Matrix (Fin K) (Fin K) ℂ) :
    oneElectronFullHam C h = C * oneElectronH1 h * Cᴴ := by
  have h1 : (Cᴴ)ᵀ = C := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def]
    exact Complex.ext (by simp) (by simp [hC i j])
  have h2 : Cᵀ = Cᴴ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def]
    exact Complex.ext (by simp) (by simp [hC j i])
  rw [oneElectronFullHam_def, h1, h2]

end Setup

/-! ### 2. Marginalized Slater Outer Product and Exact Paired `B̃` / `B̃⁺` Algebra -/

section PairedBAlgebra

/-- Outer-product matrix `Φ(r, r')_{b, c} = φ b r * star (φ c r')` (`eqn:slmatgen`). -/
def spatialOuterMatrix {R : Type*} {K : ℕ} (φ : Fin K → R → ℂ) (r r' : R) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun b c ↦ φ b r * star (φ c r')

@[simp, grind =] theorem spatialOuterMatrix_apply {R : Type*} {K : ℕ} (φ : Fin K → R → ℂ)
    (r r' : R) (b c : Fin K) :
    spatialOuterMatrix φ r r' b c = φ b r * star (φ c r') := by rfl

/-- Closed-form combinatorial `slaterMarginalCoeff` for paired opposite-spin determinants
`(a₁, b₁)` and `(a₂, b₂)`: equals
`δ_{b₁, b₂} δ_{a₁, b} δ_{a₂, c} + δ_{a₁, a₂} δ_{b₁, b} δ_{b₂, c}`. -/
theorem slaterMarginalCoeff_pairedDetEmb {K : ℕ} (p q : Fin K × Fin K) (b c : Fin K) :
    slaterMarginalCoeff (pairedDetEmb p) (pairedDetEmb q) b c =
      (if p.2 = q.2 ∧ p.1 = b ∧ q.1 = c then (1 : ℂ) else 0) +
        (if p.1 = q.1 ∧ p.2 = b ∧ q.2 = c then (1 : ℂ) else 0) := by
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    subst hpq
    rw [slaterMarginalCoeff_self (pairedDetEmb p) b c, Fin.sum_univ_two]
    simp only [pairedDetEmb_zero, pairedDetEmb_one, spinOrbitalSpatialIdx_spinUpIdx,
      spinOrbitalSpatialIdx_spinDownIdx]
    by_cases hbc : b = c <;> by_cases hp1 : p.1 = b <;> by_cases hp2 : p.2 = b <;>
      simp [hbc, hp1, hp2, eq_comm]
  · rw [slaterMarginalCoeff_single_exc (pairedDetEmb_range_ne (fun h ↦ h2 (congrArg Prod.snd h)))
      (σ₀ := Equiv.swap 0 1) (τ₀ := Equiv.swap 0 1)
      (fun j hj ↦ by fin_cases j <;> [exact (hj rfl).elim; simp [h1]])
      (by simp [spinOrbitalSpinParity_spinDownIdx]) b c]
    simp [h1, h2]
  · rw [slaterMarginalCoeff_single_exc (pairedDetEmb_range_ne (fun h ↦ h1 (congrArg Prod.fst h)))
      (σ₀ := 1) (τ₀ := 1)
      (fun j hj ↦ by fin_cases j <;> [exact (hj rfl).elim; simp [h2]])
      (by simp [spinOrbitalSpinParity_spinUpIdx]) b c]
    simp [h1, h2]
  · have hno : ¬ ∃ σ τ : Equiv.Perm (Fin 2),
        (∀ j ≠ 0, pairedDetEmb p (σ j) = pairedDetEmb q (τ j)) ∧
          spinOrbitalSpinParity (pairedDetEmb p (σ 0)) =
            spinOrbitalSpinParity (pairedDetEmb q (τ 0)) := by
      rintro ⟨σ, τ, hrest, _⟩
      have h1' := hrest 1 (by decide)
      rcases Fin.eq_zero_or_eq_succ (σ 1) with hs | ⟨e, he⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (τ 1) with ht | ⟨f, hf⟩
      · rw [hs, ht] at h1'
        exact h1 (spinUpIdx_inj_oe (by simpa [pairedDetEmb_zero] using h1'))
      · have hf1 : f = 0 := Subsingleton.elim _ _
        subst hf1; rw [hs, hf] at h1'
        exact spinUpIdx_ne_spinDownIdx_oe p.1 q.2
          (by simpa [pairedDetEmb_zero, pairedDetEmb_one] using h1')
      · have he1 : e = 0 := Subsingleton.elim _ _
        subst he1; rw [he, ht] at h1'
        exact spinUpIdx_ne_spinDownIdx_oe q.1 p.2
          (by simpa [pairedDetEmb_one, pairedDetEmb_zero] using h1'.symm)
      · have he1 : e = 0 := Subsingleton.elim _ _
        have hf1 : f = 0 := Subsingleton.elim _ _
        subst he1; subst hf1; rw [he, hf] at h1'
        exact h2 (spinDownIdx_inj_oe (by simpa [pairedDetEmb_one] using h1'))
    rw [slaterMarginalCoeff_eq_zero hno b c]
    simp [h1, h2]

/-- General `K` formula for the marginalized outer product of paired Slater determinants
(`eqn:slmatgen`):
`marginalKernel (slaterDet (pairedDetEmb p)) (slaterDet (pairedDetEmb q)) r r' =
(1/2) * (Φ(r, r') ⊗ I + I ⊗ Φ(r, r')) p q`. -/
theorem oneElectron_marginalKernel_eq_kronecker {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ)
    (hS : IsSpinBasis μS α β) (p q : Fin K × Fin K) (r r' : R) :
    marginalKernel μR μS (slaterDet (spinOrbital φ α β) (pairedDetEmb p))
        (slaterDet (spinOrbital φ α β) (pairedDetEmb q)) r r' =
      (1 / 2 : ℂ) * oneElectronH1 (spatialOuterMatrix φ r r') p q := by
  rw [oneElectronH1_apply, spatialOuterMatrix_apply, spatialOuterMatrix_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    subst hpq
    rw [marginalKernel_slaterDet_self hφ hS (pairedDetEmb p) r r', Fin.sum_univ_two]
    simp only [pairedDetEmb_zero, pairedDetEmb_one, spinOrbitalSpatialIdx_spinUpIdx,
      spinOrbitalSpatialIdx_spinDownIdx, Nat.cast_ofNat, ↓reduceIte]
    ring
  · have heq := marginalKernel_slaterDet_single_exc hφ hS (i := pairedDetEmb p)
      (i' := pairedDetEmb q) (pairedDetEmb_range_ne (fun h ↦ h2 (congrArg Prod.snd h)))
      (σ₀ := Equiv.swap 0 1) (τ₀ := Equiv.swap 0 1)
      (fun j hj ↦ by
        fin_cases j
        · exact (hj rfl).elim
        · simp [h1])
      (by simp [spinOrbitalSpinParity_spinDownIdx]) r r'
    simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
      mul_neg, neg_mul, one_mul, neg_neg, Int.cast_one, Nat.cast_ofNat, Equiv.swap_apply_left,
      pairedDetEmb_one, spinOrbitalSpatialIdx_spinDownIdx] at heq
    rw [heq]; simp [h1, h2]; ring
  · have heq := marginalKernel_slaterDet_single_exc hφ hS (i := pairedDetEmb p)
      (i' := pairedDetEmb q) (pairedDetEmb_range_ne (fun h ↦ h1 (congrArg Prod.fst h)))
      (σ₀ := 1) (τ₀ := 1)
      (fun j hj ↦ by
        fin_cases j
        · exact (hj rfl).elim
        · simp [h2])
      (by simp [spinOrbitalSpinParity_spinUpIdx]) r r'
    simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, Int.cast_one, Nat.cast_ofNat,
      Equiv.Perm.coe_one, id_eq, pairedDetEmb_zero, spinOrbitalSpatialIdx_spinUpIdx] at heq
    rw [heq]; simp [h1, h2]; ring
  · have hno : ¬ ∃ σ τ : Equiv.Perm (Fin 2),
        (∀ j ≠ 0, pairedDetEmb p (σ j) = pairedDetEmb q (τ j)) ∧
          spinOrbitalSpinParity (pairedDetEmb p (σ 0)) =
            spinOrbitalSpinParity (pairedDetEmb q (τ 0)) := by
      rintro ⟨σ, τ, hrest, hpar⟩
      have h1' := hrest 1 (by decide)
      rcases Fin.eq_zero_or_eq_succ (σ 1) with hs | ⟨e, he⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (τ 1) with ht | ⟨f, hf⟩
      · rw [hs, ht] at h1'
        exact h1 (spinUpIdx_inj_oe (by simpa [pairedDetEmb_zero] using h1'))
      · have hf1 : f = 0 := Subsingleton.elim _ _
        subst hf1
        rw [hs, hf] at h1'
        exact spinUpIdx_ne_spinDownIdx_oe p.1 q.2
          (by simpa [pairedDetEmb_zero, pairedDetEmb_one] using h1')
      · have he1 : e = 0 := Subsingleton.elim _ _
        subst he1
        rw [he, ht] at h1'
        exact spinUpIdx_ne_spinDownIdx_oe q.1 p.2
          (by simpa [pairedDetEmb_one, pairedDetEmb_zero] using h1'.symm)
      · have he1 : e = 0 := Subsingleton.elim _ _
        have hf1 : f = 0 := Subsingleton.elim _ _
        subst he1; subst hf1
        rw [he, hf] at h1'
        exact h2 (spinDownIdx_inj_oe (by simpa [pairedDetEmb_one] using h1'))
    rw [marginalKernel_slaterDet_eq_zero hφ hS hno r r']
    simp [h1, h2]

/-- **STO-3G verification (`K = 2`, `eqn:coreSLresult`)**: explicit entrywise agreement of
`oneElectron_marginalKernel_eq_kronecker` with the `4 × 4` table in `eqn:coreSLresult`. -/
theorem oneElectron_sto3g_coreSL {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {φ : Fin 2 → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (r r' : R) :
    let K_mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q ↦ marginalKernel μR μS (slaterDet (spinOrbital φ α β) (pairedDetEmb p))
        (slaterDet (spinOrbital φ α β) (pairedDetEmb q)) r r'
    K_mat (0, 0) (0, 0) = φ 0 r * star (φ 0 r') ∧
    K_mat (0, 0) (0, 1) = (1 / 2 : ℂ) * (φ 0 r * star (φ 1 r')) ∧
    K_mat (0, 0) (1, 0) = (1 / 2 : ℂ) * (φ 0 r * star (φ 1 r')) ∧
    K_mat (0, 0) (1, 1) = 0 ∧
    K_mat (0, 1) (0, 1) = (1 / 2 : ℂ) * (φ 0 r * star (φ 0 r') + φ 1 r * star (φ 1 r')) ∧
    K_mat (0, 1) (1, 0) = 0 ∧
    K_mat (1, 1) (1, 1) = φ 1 r * star (φ 1 r') := by
  intro K_mat
  simp only [K_mat, Matrix.of_apply, oneElectron_marginalKernel_eq_kronecker hφ hS,
    oneElectronH1_apply, spatialOuterMatrix_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- Exact Slater `B` tensor for the paired opposite-spin basis `(Fin K × Fin K)` (`\mathscr{B}`). -/
noncomputable def pairedScriptBTensor (K : ℕ) :
    (Fin K × Fin K) → (Fin K × Fin K) → Fin K → Fin K → ℂ :=
  fun k l b c ↦ slaterMarginalCoeff (pairedDetEmb k) (pairedDetEmb l) b c

@[simp, grind =] theorem pairedScriptBTensor_apply (K : ℕ) (k l : Fin K × Fin K) (b c : Fin K) :
    pairedScriptBTensor K k l b c =
      (if k.2 = l.2 ∧ k.1 = b ∧ l.1 = c then (1 : ℂ) else 0) +
        (if k.1 = l.1 ∧ k.2 = b ∧ l.2 = c then (1 : ℂ) else 0) :=
  slaterMarginalCoeff_pairedDetEmb k l b c

/-- Exact Slater `B̃` matrix (`\widetilde{\mathscr{B}}`) over `Fin K × Fin K` determinants. -/
noncomputable def pairedScriptBMatrix (K : ℕ) :
    Matrix (Fin K × Fin K) ((Fin K × Fin K) × (Fin K × Fin K)) ℂ :=
  Matrix.of fun cb lk ↦ pairedScriptBTensor K lk.2 lk.1 cb.2 cb.1

@[simp, grind =] theorem pairedScriptBMatrix_apply (K : ℕ) (cb : Fin K × Fin K)
    (lk : (Fin K × Fin K) × (Fin K × Fin K)) :
    pairedScriptBMatrix K cb lk = pairedScriptBTensor K lk.2 lk.1 cb.2 cb.1 := by rfl

/-- Exact CI-basis `B̃` matrix built from `bTensor` over `pairedDetEmb` and `C`. -/
noncomputable def pairedBMatrix {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {K : ℕ} (φ : Fin K → R → ℂ) (α β : S → ℂ)
    (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :
    Matrix (Fin K × Fin K) ((Fin K × Fin K) × (Fin K × Fin K)) ℂ :=
  let ι : Fin (K * K) → (Fin 2 ↪ Fin (2 * K)) :=
    fun q ↦ pairedDetEmb ((pairedDetIdx K).symm q)
  let C_flat : Matrix (Fin (K * K)) (Fin (K * K)) ℂ :=
    Matrix.of fun k l ↦ C ((pairedDetIdx K).symm k) ((pairedDetIdx K).symm l)
  Matrix.of fun cb lk ↦
    bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C_flat) φ
      (pairedDetIdx K lk.2) (pairedDetIdx K lk.1) cb.2 cb.1

/-- Relation between `pairedBMatrix` and `pairedScriptBMatrix` via `Cᴴ ⊗ₖ Cᵀ` in column-major
`vecCol` order (`eqn:Btendef`, line 1196). -/
theorem pairedBMatrix_eq_mul_kronecker {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ)
    (hS : IsSpinBasis μS α β) (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :
    pairedBMatrix μR μS φ α β C =
      pairedScriptBMatrix K * (Cᴴ ⊗ₖ Cᵀ) := by
  ext cb ⟨l, k⟩
  dsimp only [pairedBMatrix]
  rw [Matrix.of_apply, bTensor_eq_sum_slater hφ hS _ _]
  simp only [Matrix.mul_apply, pairedScriptBMatrix_apply, pairedScriptBTensor,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  have hsum_k :
      (∑ q : Fin (K * K), ∑ q' : Fin (K * K),
        C k ((pairedDetIdx K).symm q) * star (C l ((pairedDetIdx K).symm q')) *
          slaterMarginalCoeff (pairedDetEmb ((pairedDetIdx K).symm q))
            (pairedDetEmb ((pairedDetIdx K).symm q')) cb.2 cb.1) =
      ∑ q : Fin K × Fin K, ∑ q' : Fin K × Fin K,
        C k q * star (C l q') *
          slaterMarginalCoeff (pairedDetEmb q) (pairedDetEmb q') cb.2 cb.1 := by
    rw [← (pairedDetIdx K).symm.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← (pairedDetIdx K).symm.sum_comp]
  rw [hsum_k, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
    Finset.sum_congr rfl fun q'₁ _ ↦ Finset.sum_congr rfl fun q'₂ _ ↦ ?_
  simp only [RCLike.star_def, mul_comm, mul_left_comm]

/-- Closed-form inverse of the `K² × K²` Gram matrix `B̃ * B̃ᴴ = 2K • I + 2 • v_I v_Iᴴ` for
arbitrary `K ≥ 1`: `(1/(2K)) I - (1/(4 K²)) v_I v_Iᴴ`. -/
noncomputable def pairedScriptGramInv (K : ℕ) :
    Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
  Matrix.of fun cb c'b' ↦
    (if cb = c'b' then ((2 * (K : ℂ))⁻¹) else 0) -
      (if cb.2 = cb.1 ∧ c'b'.2 = c'b'.1 then ((4 * (K : ℂ) ^ 2)⁻¹) else 0)

@[simp, grind =] theorem pairedScriptGramInv_apply (K : ℕ) (cb c'b' : Fin K × Fin K) :
    pairedScriptGramInv K cb c'b' =
      (if cb = c'b' then ((2 * (K : ℂ))⁻¹) else 0) -
        (if cb.2 = cb.1 ∧ c'b'.2 = c'b'.1 then ((4 * (K : ℂ) ^ 2)⁻¹) else 0) := by rfl

/-- Exact Moore–Penrose pseudoinverse `\widetilde{\mathscr{B}}^+` for arbitrary `K ≥ 1`:
`(pairedScriptBMatrix K)ᴴ * pairedScriptGramInv K`. -/
noncomputable def pairedScriptBPinv (K : ℕ) :
    Matrix ((Fin K × Fin K) × (Fin K × Fin K)) (Fin K × Fin K) ℂ :=
  (pairedScriptBMatrix K)ᴴ * pairedScriptGramInv K

/-- Exact Moore–Penrose pseudoinverse `\widetilde{B}^+` (`eqn:Bplus`, line 1260):
`((Cᴴ ⊗ₖ Cᵀ)ᴴ * pairedScriptBPinv K) = (C ⊗ₖ (Cᴴ)ᵀ) * pairedScriptBPinv K`. -/
noncomputable def pairedBPinv (K : ℕ) (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :
    Matrix ((Fin K × Fin K) × (Fin K × Fin K)) (Fin K × Fin K) ℂ :=
  ((Cᴴ ⊗ₖ Cᵀ)ᴴ) * pairedScriptBPinv K

theorem pairedBPinv_def (K : ℕ) (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :
    pairedBPinv K C = ((Cᴴ ⊗ₖ Cᵀ)ᴴ) * pairedScriptBPinv K := by rfl

private lemma conjTranspose_kronecker_oe {m n p q : Type*}
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, star_mul']

/-- Entrywise expansion of the paired Slater Gram matrix
`(pairedScriptBMatrix K) * (pairedScriptBMatrix K)ᴴ`: `2K * δ_{cb, c'b'} + 2 * δ_{b,c} δ_{b',c'}`.
-/
theorem pairedScriptBMatrix_mul_conjTranspose (K : ℕ) :
    pairedScriptBMatrix K * (pairedScriptBMatrix K)ᴴ =
      Matrix.of fun cb c'b' : Fin K × Fin K ↦
        (if cb = c'b' then (2 * (K : ℂ)) else 0) +
          (if cb.2 = cb.1 ∧ c'b'.2 = c'b'.1 then (2 : ℂ) else 0) := by
  ext ⟨c, b⟩ ⟨c', b'⟩
  simp only [Matrix.mul_apply, pairedScriptBMatrix_apply, Matrix.conjTranspose_apply,
    pairedScriptBTensor_apply, Matrix.of_apply]
  have hstar : ∀ x y : Fin K × Fin K, ∀ b₁ c₁ : Fin K,
      star ((if x.2 = y.2 ∧ x.1 = b₁ ∧ y.1 = c₁ then (1 : ℂ) else 0) +
        (if x.1 = y.1 ∧ x.2 = b₁ ∧ y.2 = c₁ then (1 : ℂ) else 0)) =
      (if x.2 = y.2 ∧ x.1 = b₁ ∧ y.1 = c₁ then (1 : ℂ) else 0) +
        (if x.1 = y.1 ∧ x.2 = b₁ ∧ y.2 = c₁ then (1 : ℂ) else 0) := fun x y b₁ c₁ ↦ by
    have hite : ∀ p : Prop, ∀ [Decidable p], star (if p then (1 : ℂ) else 0) =
        if p then (1 : ℂ) else 0 := fun p _ ↦ by by_cases hp : p <;> simp [hp]
    rw [star_add, hite, hite]
  simp only [Fintype.sum_prod_type]
  simp_rw [show ∀ k₁ k₂ l₁ l₂ : Fin K,
      star ((if k₂ = l₂ ∧ k₁ = b' ∧ l₁ = c' then (1 : ℂ) else 0) +
        (if k₁ = l₁ ∧ k₂ = b' ∧ l₂ = c' then (1 : ℂ) else 0)) =
      (if k₂ = l₂ ∧ k₁ = b' ∧ l₁ = c' then (1 : ℂ) else 0) +
        (if k₁ = l₁ ∧ k₂ = b' ∧ l₂ = c' then (1 : ℂ) else 0) from
    fun k₁ k₂ l₁ l₂ ↦ hstar (k₁, k₂) (l₁, l₂) b' c']
  rw [show (∑ l₁ : Fin K, ∑ l₂ : Fin K, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
      ((if k₂ = l₂ ∧ k₁ = b ∧ l₁ = c then (1 : ℂ) else 0) +
        (if k₁ = l₁ ∧ k₂ = b ∧ l₂ = c then (1 : ℂ) else 0)) *
      ((if k₂ = l₂ ∧ k₁ = b' ∧ l₁ = c' then (1 : ℂ) else 0) +
        (if k₁ = l₁ ∧ k₂ = b' ∧ l₂ = c' then (1 : ℂ) else 0))) =
      ∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K,
      ((if k.2 = l.2 ∧ k.1 = b ∧ l.1 = c then (1 : ℂ) else 0) +
        (if k.1 = l.1 ∧ k.2 = b ∧ l.2 = c then (1 : ℂ) else 0)) *
      ((if k.2 = l.2 ∧ k.1 = b' ∧ l.1 = c' then (1 : ℂ) else 0) +
        (if k.1 = l.1 ∧ k.2 = b' ∧ l.2 = c' then (1 : ℂ) else 0)) by
    simp only [Fintype.sum_prod_type]]
  have hsum : ∀ F₁ F₂ G₁ G₂ : Fin K × Fin K → Fin K × Fin K → ℂ,
      (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K, (F₁ k l + F₂ k l) * (G₁ k l + G₂ k l)) =
      (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K, F₁ k l * G₁ k l) +
      (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K, F₁ k l * G₂ k l) +
      (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K, F₂ k l * G₁ k l) +
      (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K, F₂ k l * G₂ k l) := fun F₁ F₂ G₁ G₂ ↦ by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]; ring
  rw [hsum]
  have s11 : (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K,
      (if k.2 = l.2 ∧ k.1 = b ∧ l.1 = c then (1 : ℂ) else 0) *
      (if k.2 = l.2 ∧ k.1 = b' ∧ l.1 = c' then (1 : ℂ) else 0)) =
      if (c, b) = (c', b') then (K : ℂ) else 0 := by
    simp only [Fintype.sum_prod_type]
    by_cases hbc : b = b' ∧ c = c'
    · rcases hbc with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single c (fun l₁ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ (hl h.2.2).elim), zero_mul]) (by simp)]
      have hmid : ∀ l₂ : Fin K, (∑ k₁ : Fin K, ∑ k₂ : Fin K,
          (if k₂ = l₂ ∧ k₁ = b ∧ c = c then (1 : ℂ) else 0) *
          (if k₂ = l₂ ∧ k₁ = b ∧ c = c then (1 : ℂ) else 0)) = 1 := fun l₂ ↦ by
        rw [Finset.sum_eq_single b (fun k₁ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ (hk h.2.1).elim), zero_mul]) (by simp),
          Finset.sum_eq_single l₂ (fun k₂ _ hk ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ (hk h.1).elim), zero_mul]) (by simp)]
        simp
      rw [Finset.sum_congr rfl fun l₂ _ ↦ hmid l₂]
      simp
    · have hne : (c, b) ≠ (c', b') := fun h ↦ by
        rw [Prod.mk.injEq] at h; exact hbc ⟨h.2, h.1⟩
      have hzero : ∀ l₁ l₂ k₁ k₂ : Fin K,
          (if k₂ = l₂ ∧ k₁ = b ∧ l₁ = c then (1 : ℂ) else 0) *
          (if k₂ = l₂ ∧ k₁ = b' ∧ l₁ = c' then (1 : ℂ) else 0) = 0 := fun l₁ l₂ k₁ k₂ ↦ by
        by_cases h1 : k₂ = l₂ ∧ k₁ = b ∧ l₁ = c
        · have h2 : ¬(k₂ = l₂ ∧ k₁ = b' ∧ l₁ = c') := fun h2 ↦
            hbc ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
          exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hn ↦ (h2 hn).elim)
        · exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun hn ↦ (h1 hn).elim) _
      simp [hzero, hne]
  have s22 : (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K,
      (if k.1 = l.1 ∧ k.2 = b ∧ l.2 = c then (1 : ℂ) else 0) *
      (if k.1 = l.1 ∧ k.2 = b' ∧ l.2 = c' then (1 : ℂ) else 0)) =
      if (c, b) = (c', b') then (K : ℂ) else 0 := by
    simp only [Fintype.sum_prod_type]
    by_cases hbc : b = b' ∧ c = c'
    · rcases hbc with ⟨rfl, rfl⟩
      have hmid : ∀ l₁ : Fin K, (∑ l₂ : Fin K, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          (if k₁ = l₁ ∧ k₂ = b ∧ l₂ = c then (1 : ℂ) else 0) *
          (if k₁ = l₁ ∧ k₂ = b ∧ l₂ = c then (1 : ℂ) else 0)) = 1 := fun l₁ ↦ by
        rw [Finset.sum_eq_single c (fun l₂ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦
              mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ (hl h.2.2).elim) _) (by simp),
          Finset.sum_eq_single l₁ (fun k₁ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦
            mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ (hk h.1).elim) _) (by simp),
          Finset.sum_eq_single b (fun k₂ _ hk ↦
            mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ (hk h.2.1).elim) _) (by simp)]
        simp
      simp_rw [hmid]
      simp
    · have hne : (c, b) ≠ (c', b') := fun h ↦ by
        rw [Prod.mk.injEq] at h; exact hbc ⟨h.2, h.1⟩
      have hzero : ∀ l₁ l₂ k₁ k₂ : Fin K,
          (if k₁ = l₁ ∧ k₂ = b ∧ l₂ = c then (1 : ℂ) else 0) *
          (if k₁ = l₁ ∧ k₂ = b' ∧ l₂ = c' then (1 : ℂ) else 0) = 0 := fun l₁ l₂ k₁ k₂ ↦ by
        by_cases h1 : k₁ = l₁ ∧ k₂ = b ∧ l₂ = c
        · have h2 : ¬(k₁ = l₁ ∧ k₂ = b' ∧ l₂ = c') := fun h2 ↦
            hbc ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
          exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hn ↦ (h2 hn).elim)
        · exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun hn ↦ (h1 hn).elim) _
      simp [hzero, hne]
  have s12 : (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K,
      (if k.2 = l.2 ∧ k.1 = b ∧ l.1 = c then (1 : ℂ) else 0) *
      (if k.1 = l.1 ∧ k.2 = b' ∧ l.2 = c' then (1 : ℂ) else 0)) =
      if b = c ∧ b' = c' then (1 : ℂ) else 0 := by
    simp only [Fintype.sum_prod_type]
    by_cases hbc : b = c ∧ b' = c'
    · rcases hbc with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single b (fun l₁ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ (hl h.2.2).elim) _) (by simp),
        Finset.sum_eq_single b' (fun l₂ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦
            mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ (hl h.2.2).elim)) (by simp),
        Finset.sum_eq_single b (fun k₁ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦
          mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ (hk h.2.1).elim) _) (by simp),
        Finset.sum_eq_single b' (fun k₂ _ hk ↦
          mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ (hk h.2.1).elim)) (by simp)]
      simp
    · have hzero : ∀ l₁ l₂ k₁ k₂ : Fin K,
          (if k₂ = l₂ ∧ k₁ = b ∧ l₁ = c then (1 : ℂ) else 0) *
          (if k₁ = l₁ ∧ k₂ = b' ∧ l₂ = c' then (1 : ℂ) else 0) = 0 := fun l₁ l₂ k₁ k₂ ↦ by
        by_cases h1 : k₂ = l₂ ∧ k₁ = b ∧ l₁ = c
        · have h2 : ¬(k₁ = l₁ ∧ k₂ = b' ∧ l₂ = c') := fun h2 ↦
            hbc ⟨h1.2.1.symm.trans (h2.1.trans h1.2.2), h2.2.1.symm.trans (h1.1.trans h2.2.2)⟩
          exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hn ↦ (h2 hn).elim)
        · exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun hn ↦ (h1 hn).elim) _
      simp [hzero, hbc]
  have s21 : (∑ l : Fin K × Fin K, ∑ k : Fin K × Fin K,
      (if k.1 = l.1 ∧ k.2 = b ∧ l.2 = c then (1 : ℂ) else 0) *
      (if k.2 = l.2 ∧ k.1 = b' ∧ l.1 = c' then (1 : ℂ) else 0)) =
      if b = c ∧ b' = c' then (1 : ℂ) else 0 := by
    simp only [Fintype.sum_prod_type]
    by_cases hbc : b = c ∧ b' = c'
    · rcases hbc with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single b' (fun l₁ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ (hl h.2.2).elim)) (by simp),
        Finset.sum_eq_single b (fun l₂ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦
            mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ (hl h.2.2).elim) _) (by simp),
        Finset.sum_eq_single b' (fun k₁ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦
          mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ (hk h.2.1).elim)) (by simp),
        Finset.sum_eq_single b (fun k₂ _ hk ↦
          mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ (hk h.2.1).elim) _) (by simp)]
      simp
    · have hzero : ∀ l₁ l₂ k₁ k₂ : Fin K,
          (if k₁ = l₁ ∧ k₂ = b ∧ l₂ = c then (1 : ℂ) else 0) *
          (if k₂ = l₂ ∧ k₁ = b' ∧ l₁ = c' then (1 : ℂ) else 0) = 0 := fun l₁ l₂ k₁ k₂ ↦ by
        by_cases h1 : k₁ = l₁ ∧ k₂ = b ∧ l₂ = c
        · have h2 : ¬(k₂ = l₂ ∧ k₁ = b' ∧ l₁ = c') := fun h2 ↦
            hbc ⟨h1.2.1.symm.trans (h2.1.trans h1.2.2), h2.2.1.symm.trans (h1.1.trans h2.2.2)⟩
          exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hn ↦ (h2 hn).elim)
        · exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun hn ↦ (h1 hn).elim) _
      simp [hzero, hbc]
  rw [s11, s22, s12, s21]
  split_ifs <;> ring

/-- Sherman–Morrison right inverse identity `(B̃ * B̃ᴴ) * pairedScriptGramInv K = 1` for `K ≥ 1`. -/
theorem pairedScriptBMatrix_mul_conjTranspose_mul_gramInv {K : ℕ} (hK : 0 < K) :
    (pairedScriptBMatrix K * (pairedScriptBMatrix K)ᴴ) * pairedScriptGramInv K = 1 := by
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [pairedScriptBMatrix_mul_conjTranspose]
  ext ⟨c, b⟩ ⟨c', b'⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, pairedScriptGramInv_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hpart1 : (∑ x : Fin K, ∑ y : Fin K,
      (if (c, b) = (x, y) then (2 * (K : ℂ)) else 0) *
      ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
        if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) =
      (if (c, b) = (c', b') then (1 : ℂ) else 0) -
        (if b = c ∧ b' = c' then (2 * (K : ℂ))⁻¹ else 0) := by
    have hsplit : ∀ x y : Fin K,
        (if (c, b) = (x, y) then (2 * (K : ℂ)) else 0) *
          ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
            if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0) =
        if x = c ∧ y = b then
          (if (c, b) = (c', b') then (2 * (K : ℂ)) * (2 * (K : ℂ))⁻¹ else 0) -
            (if b = c ∧ b' = c' then (2 * (K : ℂ)) * (4 * (K : ℂ) ^ 2)⁻¹ else 0)
        else 0 := fun x y ↦ by
      by_cases hx : x = c <;> by_cases hy : y = b
      · rw [hx, hy]
        by_cases hcb : (c, b) = (c', b') <;> by_cases hd : b = c ∧ b' = c' <;>
          simp [hcb, hd, mul_sub]
      · have hne : (c, b) ≠ (x, y) := fun h ↦ hy ((Prod.mk.injEq _ _ _ _).mp h).2.symm
        simp [hne, hy]
      · have hne : (c, b) ≠ (x, y) := fun h ↦ hx ((Prod.mk.injEq _ _ _ _).mp h).1.symm
        simp [hne, hx]
      · have hne : (c, b) ≠ (x, y) := fun h ↦ hx ((Prod.mk.injEq _ _ _ _).mp h).1.symm
        simp [hne, hx]
    simp_rw [hsplit]
    rw [Finset.sum_eq_single c (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
      (by simp), Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp only [and_self, ↓reduceIte]
    by_cases hcb : (c, b) = (c', b') <;> by_cases hd : b = c ∧ b' = c' <;>
      simp [hcb, hd] <;> field_simp [hKc] <;> ring
  have hpart2 : (∑ x : Fin K, ∑ y : Fin K,
      (if b = c ∧ y = x then (2 : ℂ) else 0) *
      ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
        if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) =
      if b = c ∧ b' = c' then (2 * (K : ℂ))⁻¹ else 0 := by
    by_cases hbc : b = c
    · subst hbc
      by_cases hbc' : b' = c'
      · subst hbc'
        have hex : ∀ x : Fin K, (∑ y : Fin K, (if b = b ∧ y = x then (2 : ℂ) else 0) *
            ((if (x, y) = (b', b') then (2 * (K : ℂ))⁻¹ else 0) -
              if y = x ∧ b' = b' then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) =
            (if x = b' then 2 * (2 * (K : ℂ))⁻¹ else 0) - 2 * (4 * (K : ℂ) ^ 2)⁻¹ := fun x ↦ by
          rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
          by_cases hxb : x = b' <;> simp [hxb, Prod.mk.injEq, mul_sub]
        have hsum_ite : (∑ x : Fin K, if x = b' then 2 * (2 * (K : ℂ))⁻¹ else 0) =
            2 * (2 * (K : ℂ))⁻¹ := by
          rw [Finset.sum_eq_single b' (fun x _ hx ↦ by simp [hx]) (by simp)]
          simp
        simp only [true_and, ↓reduceIte]
        have hsum_eq : (∑ x : Fin K, ∑ y : Fin K, (if y = x then (2 : ℂ) else 0) *
            ((if (x, y) = (b', b') then (2 * (K : ℂ))⁻¹ else 0) -
              if y = x ∧ True then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) =
            ∑ x : Fin K, ((if x = b' then 2 * (2 * (K : ℂ))⁻¹ else 0) - 2 * (4 * (K : ℂ) ^ 2)⁻¹) :=
          Finset.sum_congr rfl fun x _ ↦ by simpa using hex x
        rw [hsum_eq, Finset.sum_sub_distrib, hsum_ite, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKc]; ring
      · have h0 : ∀ x y : Fin K, (if b = b ∧ y = x then (2 : ℂ) else 0) *
            ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
              if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0) = 0 := fun x y ↦ by
          by_cases hyx : y = x
          · subst hyx
            have hne : (y, y) ≠ (c', b') := fun h ↦ by
              rw [Prod.mk.injEq] at h; exact hbc' (h.2.symm.trans h.1)
            simp [hne, hbc']
          · simp [hyx]
        have hzero : (∑ x : Fin K, ∑ y : Fin K, (if b = b ∧ y = x then (2 : ℂ) else 0) *
            ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
              if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ h0 x y
        rw [hzero]
        simp [hbc']
    · have h0 : ∀ x y : Fin K, (if b = c ∧ y = x then (2 : ℂ) else 0) *
          ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
            if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0) = 0 := fun x y ↦ by
        simp [hbc]
      simp_rw [h0]
      simp only [Finset.sum_const_zero, hbc, false_and, ↓reduceIte]
  have hsum : (∑ x : Fin K, ∑ y : Fin K,
      ((if (c, b) = (x, y) then (2 * (K : ℂ)) else 0) +
        (if b = c ∧ y = x then (2 : ℂ) else 0)) *
      ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
        if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) =
      (∑ x : Fin K, ∑ y : Fin K,
        (if (c, b) = (x, y) then (2 * (K : ℂ)) else 0) *
        ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
          if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) +
      (∑ x : Fin K, ∑ y : Fin K,
        (if b = c ∧ y = x then (2 : ℂ) else 0) *
        ((if (x, y) = (c', b') then (2 * (K : ℂ))⁻¹ else 0) -
          if y = x ∧ b' = c' then (4 * (K : ℂ) ^ 2)⁻¹ else 0)) := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsum, hpart1, hpart2]; ring

/-- Right-inverse identity `\widetilde{\mathscr{B}} \widetilde{\mathscr{B}}^+ = I` for
arbitrary `K ≥ 1`. -/
theorem pairedScriptBMatrix_mul_pairedScriptBPinv {K : ℕ} (hK : 0 < K) :
    pairedScriptBMatrix K * pairedScriptBPinv K = 1 := by
  rw [pairedScriptBPinv, ← Matrix.mul_assoc, pairedScriptBMatrix_mul_conjTranspose_mul_gramInv hK]

private lemma pairedScriptGramInv_isHermitian (K : ℕ) : (pairedScriptGramInv K).IsHermitian := by
  ext ⟨c, b⟩ ⟨c', b'⟩
  simp only [Matrix.conjTranspose_apply, pairedScriptGramInv_apply, star_sub]
  have h1 : star (if (c', b') = (c, b) then ((2 * (K : ℂ))⁻¹) else 0) =
      if (c, b) = (c', b') then ((2 * (K : ℂ))⁻¹) else 0 := by
    by_cases h : (c, b) = (c', b')
    · have h' : (c', b') = (c, b) := h.symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim), ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      simp only [star_inv₀, star_mul', Complex.star_def, Complex.conj_natCast, star_ofNat]
    · have hs : (c', b') ≠ (c, b) := fun h' ↦ h h'.symm
      simp [h, hs]
  have h2 : star (if b' = c' ∧ b = c then ((4 * (K : ℂ) ^ 2)⁻¹) else 0) =
      if b = c ∧ b' = c' then ((4 * (K : ℂ) ^ 2)⁻¹) else 0 := by
    by_cases h : b = c ∧ b' = c'
    · have hs : b' = c' ∧ b = c := ⟨h.2, h.1⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hs).elim), ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      simp only [star_inv₀, star_mul', star_pow, Complex.star_def, Complex.conj_natCast, star_ofNat]
    · have hs : ¬(b' = c' ∧ b = c) := fun h' ↦ h ⟨h'.2, h'.1⟩
      simp [h, hs]
  rw [h1, h2]

private lemma isHermitian_conjTranspose_mul_self_oe {m n : Type*} [Fintype m]
    (B : Matrix m n ℂ) (G : Matrix m m ℂ) (hG : G.IsHermitian) :
    (Bᴴ * G * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG.eq,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `pairedScriptBPinv K` is the exact Moore–Penrose pseudoinverse of `pairedScriptBMatrix K`
for every `K ≥ 1` (and hence equals `(pairedScriptBMatrix K).pinv`). -/
theorem pairedScriptBPinv_isMoorePenrose {K : ℕ} (hK : 0 < K) :
    Matrix.IsMoorePenroseInverse (pairedScriptBMatrix K) (pairedScriptBPinv K) ∧
      pairedScriptBPinv K = (pairedScriptBMatrix K).pinv := by
  have hmul := pairedScriptBMatrix_mul_pairedScriptBPinv hK
  have h1 : pairedScriptBMatrix K * pairedScriptBPinv K * pairedScriptBMatrix K =
      pairedScriptBMatrix K := by rw [hmul, Matrix.one_mul]
  have h2 : pairedScriptBPinv K * pairedScriptBMatrix K * pairedScriptBPinv K =
      pairedScriptBPinv K := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  have h3 : (pairedScriptBMatrix K * pairedScriptBPinv K).IsHermitian := by
    rw [hmul]; exact Matrix.isHermitian_one
  have h4 : (pairedScriptBPinv K * pairedScriptBMatrix K).IsHermitian := by
    rw [pairedScriptBPinv]
    exact isHermitian_conjTranspose_mul_self_oe (pairedScriptBMatrix K)
      (pairedScriptGramInv K) (pairedScriptGramInv_isHermitian K)
  have hmp : Matrix.IsMoorePenroseInverse (pairedScriptBMatrix K) (pairedScriptBPinv K) :=
    Matrix.isMoorePenroseInverse_iff.mpr ⟨h1, h2, h3, h4⟩
  exact ⟨hmp, (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hmp).symm⟩

/-- `pairedBPinv K C` is the exact Moore–Penrose pseudoinverse of `pairedBMatrix μR μS φ α β C`
for any unitary CI matrix `C` and any `K ≥ 1` (lines 1260–1276). -/
theorem pairedBPinv_isMoorePenrose {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} (hK : 0 < K) {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin K × Fin K) ℂ) :
    let Btilde := pairedBMatrix μR μS φ α β C
    Btilde * pairedBPinv K C = 1 ∧
      Matrix.IsMoorePenroseInverse Btilde (pairedBPinv K C) ∧
      pairedBPinv K C = Btilde.pinv := by
  intro Btilde
  have hCC : C * Cᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC
  have hC'C : Cᴴ * C = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC
  have hCTC : Cᵀ * (Cᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      hC'C, Matrix.transpose_one]
  let U := Cᴴ ⊗ₖ Cᵀ
  have hUU : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker_oe, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_conjTranspose,
      hC'C, hCTC, Matrix.one_kronecker_one]
  have hB : Btilde = pairedScriptBMatrix K * U := pairedBMatrix_eq_mul_kronecker hφ hS C
  have hBp : pairedBPinv K C = Uᴴ * pairedScriptBPinv K := rfl
  have hmul : Btilde * pairedBPinv K C = 1 := by
    calc Btilde * pairedBPinv K C
        = pairedScriptBMatrix K * (U * Uᴴ) * pairedScriptBPinv K := by
          rw [hB, hBp]; simp only [Matrix.mul_assoc]
      _ = pairedScriptBMatrix K * pairedScriptBPinv K := by rw [hUU, Matrix.mul_one]
      _ = 1 := pairedScriptBMatrix_mul_pairedScriptBPinv hK
  have h4s : (pairedScriptBPinv K * pairedScriptBMatrix K).IsHermitian :=
    (Matrix.isMoorePenroseInverse_iff.mp (pairedScriptBPinv_isMoorePenrose hK).1).2.2.2
  have h4 : (pairedBPinv K C * Btilde).IsHermitian := by
    rw [hB, hBp]
    have hassoc : Uᴴ * pairedScriptBPinv K * (pairedScriptBMatrix K * U) =
        Uᴴ * (pairedScriptBPinv K * pairedScriptBMatrix K) * U := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact isHermitian_conjTranspose_mul_self_oe U _ h4s
  have hmp : Matrix.IsMoorePenroseInverse Btilde (pairedBPinv K C) :=
    Matrix.isMoorePenroseInverse_iff.mpr
      ⟨by rw [hmul, Matrix.one_mul], by rw [Matrix.mul_assoc, hmul, Matrix.mul_one],
       by rw [hmul]; exact Matrix.isHermitian_one, h4⟩
  exact ⟨hmul, hmp, (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hmp).symm⟩

/-- **Sharp forward image formula for `oneElectronH1` (`eqn:baction`, `eqn:newBBplus` repaired)**:
for any `K ≥ 1` and any `K × K` matrix `W`,
`pairedScriptBMatrix K *ᵥ vecCol (W ⊗ I + I ⊗ W) = vecCol ((2 * K) • W + (2 * W.trace) • 1)`. -/
theorem pairedScriptBMatrix_mulVec_kronSum {K : ℕ} (W : Matrix (Fin K) (Fin K) ℂ) :
    pairedScriptBMatrix K *ᵥ vecCol (oneElectronH1 W) =
      vecCol (((2 * (K : ℂ)) • W) + ((2 * W.trace) • (1 : Matrix (Fin K) (Fin K) ℂ))) := by
  ext ⟨c, b⟩
  simp only [Matrix.mulVec, dotProduct, pairedScriptBMatrix_apply, pairedScriptBTensor_apply,
    vecCol_apply, oneElectronH1_apply, Fintype.sum_prod_type, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  simp only [add_mul, Finset.sum_add_distrib]
  have hT1 : (∑ l₁ : Fin K, ∑ l₂ : Fin K, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
      (if k₂ = l₂ ∧ k₁ = b ∧ l₁ = c then (1 : ℂ) else 0) *
        (W k₁ l₁ * (if k₂ = l₂ then (1 : ℂ) else 0) +
          (if k₁ = l₁ then (1 : ℂ) else 0) * W k₂ l₂)) =
      (K : ℂ) * W b c + (if b = c then ∑ x : Fin K, W x x else 0) := by
    have hpt : ∀ l₁ l₂ k₁ k₂ : Fin K,
        (if k₂ = l₂ ∧ k₁ = b ∧ l₁ = c then (1 : ℂ) else 0) *
          (W k₁ l₁ * (if k₂ = l₂ then (1 : ℂ) else 0) +
            (if k₁ = l₁ then (1 : ℂ) else 0) * W k₂ l₂) =
        if k₁ = b ∧ l₁ = c ∧ k₂ = l₂ then
          W b c + (if b = c then W k₂ k₂ else 0) else 0 := fun l₁ l₂ k₁ k₂ ↦ by
      by_cases h1 : k₂ = l₂ <;> by_cases h2 : k₁ = b <;> by_cases h3 : l₁ = c
      · subst h1; subst h2; subst h3; by_cases hbc : k₁ = l₁ <;> simp [hbc]
      all_goals simp [h1, h2, h3]
    simp_rw [hpt]
    have hs : ∀ l₁ l₂ k₁ : Fin K, (∑ k₂ : Fin K,
        if k₁ = b ∧ l₁ = c ∧ k₂ = l₂ then W b c + (if b = c then W k₂ k₂ else 0) else 0) =
        if k₁ = b ∧ l₁ = c then W b c + (if b = c then W l₂ l₂ else 0) else 0 :=
      fun l₁ l₂ k₁ ↦ by
        by_cases h : k₁ = b ∧ l₁ = c
        · rcases h with ⟨rfl, rfl⟩
          rw [Finset.sum_eq_single l₂ (fun k₂ _ hk ↦ by simp [hk]) (by simp)]
          simp
        · have h' : ∀ k₂ : Fin K, ¬(k₁ = b ∧ l₁ = c ∧ k₂ = l₂) := fun _ hk ↦ h ⟨hk.1, hk.2.1⟩
          simp [h, h']
    simp_rw [hs]
    rw [Finset.sum_comm]
    have hfin : (∑ l₂ : Fin K, ∑ l₁ : Fin K, ∑ k₁ : Fin K,
        if k₁ = b ∧ l₁ = c then W b c + (if b = c then W l₂ l₂ else 0) else 0) =
        ∑ l₂ : Fin K, (W b c + (if b = c then W l₂ l₂ else 0)) := by
      refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [Finset.sum_eq_single c (fun l₁ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hl])
        (by simp), Finset.sum_eq_single b (fun k₁ _ hk ↦ by simp [hk]) (by simp)]
      simp
    rw [hfin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    by_cases hbc : b = c <;> simp [hbc]
  have hT2 : (∑ l₁ : Fin K, ∑ l₂ : Fin K, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
      (if k₁ = l₁ ∧ k₂ = b ∧ l₂ = c then (1 : ℂ) else 0) *
        (W k₁ l₁ * (if k₂ = l₂ then (1 : ℂ) else 0) +
          (if k₁ = l₁ then (1 : ℂ) else 0) * W k₂ l₂)) =
      (if b = c then ∑ x : Fin K, W x x else 0) + (K : ℂ) * W b c := by
    have hpt : ∀ l₁ l₂ k₁ k₂ : Fin K,
        (if k₁ = l₁ ∧ k₂ = b ∧ l₂ = c then (1 : ℂ) else 0) *
          (W k₁ l₁ * (if k₂ = l₂ then (1 : ℂ) else 0) +
            (if k₁ = l₁ then (1 : ℂ) else 0) * W k₂ l₂) =
        if k₂ = b ∧ l₂ = c ∧ k₁ = l₁ then
          (if b = c then W k₁ k₁ else 0) + W b c else 0 := fun l₁ l₂ k₁ k₂ ↦ by
      by_cases h1 : k₁ = l₁ <;> by_cases h2 : k₂ = b <;> by_cases h3 : l₂ = c
      · subst h1; subst h2; subst h3; by_cases hbc : k₂ = l₂ <;> simp [hbc]
      all_goals simp [h1, h2, h3]
    simp_rw [hpt]
    have hs : ∀ l₁ l₂ k₁ : Fin K, (∑ k₂ : Fin K,
        if k₂ = b ∧ l₂ = c ∧ k₁ = l₁ then (if b = c then W k₁ k₁ else 0) + W b c else 0) =
        if l₂ = c ∧ k₁ = l₁ then (if b = c then W k₁ k₁ else 0) + W b c else 0 :=
      fun l₁ l₂ k₁ ↦ by
        by_cases h : l₂ = c ∧ k₁ = l₁
        · rcases h with ⟨rfl, rfl⟩
          rw [Finset.sum_eq_single b (fun k₂ _ hk ↦ by simp [hk]) (by simp)]
          simp
        · simp [h]
    simp_rw [hs]
    have hfin : (∑ l₁ : Fin K, ∑ l₂ : Fin K, ∑ k₁ : Fin K,
        if l₂ = c ∧ k₁ = l₁ then (if b = c then W k₁ k₁ else 0) + W b c else 0) =
        ∑ l₁ : Fin K, ((if b = c then W l₁ l₁ else 0) + W b c) := by
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.sum_eq_single c (fun l₂ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hl])
        (by simp), Finset.sum_eq_single l₁ (fun k₁ _ hk ↦ by simp [hk]) (by simp)]
      simp
    rw [hfin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    by_cases hbc : b = c <;> simp [hbc]
  rw [hT1, hT2]
  by_cases hbc : b = c
  · simp [hbc]; ring
  · simp [hbc]; ring

/-- `vecCol (oneElectronH1 W)` lies in the column space of `(pairedScriptBMatrix K)ᴴ`. -/
private lemma pairedScriptBPinv_mul_bMatrix_kronSum {K : ℕ} (hK : 0 < K)
    (W : Matrix (Fin K) (Fin K) ℂ) :
    pairedScriptBPinv K *ᵥ (pairedScriptBMatrix K *ᵥ vecCol (oneElectronH1 W)) =
      vecCol (oneElectronH1 W) := by
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [pairedScriptBMatrix_mulVec_kronSum]
  let Q := ((2 * (K : ℂ)) • W) + ((2 * W.trace) • (1 : Matrix (Fin K) (Fin K) ℂ))
  change pairedScriptBPinv K *ᵥ vecCol Q = vecCol (oneElectronH1 W)
  ext ⟨q, q'⟩
  rw [pairedScriptBPinv, ← Matrix.mulVec_mulVec]
  have hgv : pairedScriptGramInv K *ᵥ vecCol Q = vecCol W := by
    ext ⟨c, b⟩
    simp only [Matrix.mulVec, dotProduct, pairedScriptGramInv_apply, vecCol_apply,
      Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hsum1 : (∑ x : Fin K, ∑ y : Fin K,
        (if (c, b) = (x, y) then (2 * (K : ℂ))⁻¹ else 0) *
          (2 * (K : ℂ) * W y x + 2 * W.trace * if y = x then 1 else 0)) =
        W b c + (if b = c then W.trace / (K : ℂ) else 0) := by
      rw [Finset.sum_eq_single c (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
          have hne : (c, b) ≠ (x, y) := fun h ↦ hx ((Prod.mk.injEq _ _ _ _).mp h).1.symm
          simp [hne]) (by simp),
        Finset.sum_eq_single b (fun y _ hy ↦ by
          have hne : (c, b) ≠ (c, y) := fun h ↦ hy ((Prod.mk.injEq _ _ _ _).mp h).2.symm
          simp [hne]) (by simp)]
      simp only [↓reduceIte]
      by_cases hbc : b = c
      · simp [hbc]; field_simp [hKc]
      · simp [hbc]; field_simp [hKc]
    have hsum2 : (∑ x : Fin K, ∑ y : Fin K,
        (if b = c ∧ y = x then (4 * (K : ℂ) ^ 2)⁻¹ else 0) *
          (2 * (K : ℂ) * W y x + 2 * W.trace * if y = x then 1 else 0)) =
        if b = c then W.trace / (K : ℂ) else 0 := by
      by_cases hbc : b = c
      · subst hbc
        have hex : ∀ x : Fin K, (∑ y : Fin K,
            (if b = b ∧ y = x then (4 * (K : ℂ) ^ 2)⁻¹ else 0) *
              (2 * (K : ℂ) * W y x + 2 * W.trace * if y = x then 1 else 0)) =
            (4 * (K : ℂ) ^ 2)⁻¹ * (2 * (K : ℂ) * W x x + 2 * W.trace) := fun x ↦ by
          rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
          simp
        rw [Finset.sum_congr rfl fun x _ ↦ hex x]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have htr : ∑ x : Fin K, W x x = W.trace := rfl
        rw [htr]
        simp only [↓reduceIte]
        field_simp [hKc]; ring
      · simp [hbc]
    rw [hsum1, hsum2]
    by_cases hbc : b = c <;> simp [hbc]
  rw [hgv]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, pairedScriptBMatrix_apply,
    pairedScriptBTensor_apply, vecCol_apply, oneElectronH1_apply, Fintype.sum_prod_type]
  have hstar : ∀ c b : Fin K,
      star ((if q'.2 = q.2 ∧ q'.1 = b ∧ q.1 = c then (1 : ℂ) else 0) +
        (if q'.1 = q.1 ∧ q'.2 = b ∧ q.2 = c then (1 : ℂ) else 0)) =
      (if q'.2 = q.2 ∧ q'.1 = b ∧ q.1 = c then (1 : ℂ) else 0) +
        (if q'.1 = q.1 ∧ q'.2 = b ∧ q.2 = c then (1 : ℂ) else 0) := fun c b ↦ by
    by_cases h1 : q'.2 = q.2 ∧ q'.1 = b ∧ q.1 = c <;>
      by_cases h2 : q'.1 = q.1 ∧ q'.2 = b ∧ q.2 = c <;> simp [h1, h2]
  simp_rw [hstar]
  have hsum : (∑ c : Fin K, ∑ b : Fin K,
      ((if q'.2 = q.2 ∧ q'.1 = b ∧ q.1 = c then (1 : ℂ) else 0) +
        (if q'.1 = q.1 ∧ q'.2 = b ∧ q.2 = c then (1 : ℂ) else 0)) * W b c) =
      (∑ c : Fin K, ∑ b : Fin K,
        (if q'.2 = q.2 ∧ q'.1 = b ∧ q.1 = c then (1 : ℂ) else 0) * W b c) +
      (∑ c : Fin K, ∑ b : Fin K,
        (if q'.1 = q.1 ∧ q'.2 = b ∧ q.2 = c then (1 : ℂ) else 0) * W b c) := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsum]
  have hT1 : (∑ c : Fin K, ∑ b : Fin K,
      (if q'.2 = q.2 ∧ q'.1 = b ∧ q.1 = c then (1 : ℂ) else 0) * W b c) =
      (if q'.2 = q.2 then W q'.1 q.1 else 0) := by
    by_cases h2 : q'.2 = q.2
    · simp only [h2, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single q.1 (fun c _ hc ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [hc.symm]) (by simp), Finset.sum_eq_single q'.1 (fun b _ hb ↦ by
        simp [hb.symm]) (by simp)]
      simp
    · simp [h2]
  have hT2 : (∑ c : Fin K, ∑ b : Fin K,
      (if q'.1 = q.1 ∧ q'.2 = b ∧ q.2 = c then (1 : ℂ) else 0) * W b c) =
      (if q'.1 = q.1 then W q'.2 q.2 else 0) := by
    by_cases h1 : q'.1 = q.1
    · simp only [h1, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single q.2 (fun c _ hc ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [hc.symm]) (by simp), Finset.sum_eq_single q'.2 (fun b _ hb ↦ by
        simp [hb.symm]) (by simp)]
      simp
    · simp [h1]
  rw [hT1, hT2]
  by_cases h1 : q'.1 = q.1 <;> by_cases h2 : q'.2 = q.2 <;> simp [h1, h2]

/-- **Sharp inverse image formula for `\widetilde{\mathscr{B}}^+` (`eqn:bplus`, `eqn:newBBplus`
repaired)**: for any `K ≥ 1` and any `K × K` matrix `W`,
`pairedScriptBPinv K *ᵥ vecCol ((2 * K) • W + (2 * W.trace) • 1) = vecCol (W ⊗ I + I ⊗ W)`. -/
theorem pairedScriptBPinv_mulVec_kronSum {K : ℕ} (hK : 0 < K) (W : Matrix (Fin K) (Fin K) ℂ) :
    pairedScriptBPinv K *ᵥ
        vecCol (((2 * (K : ℂ)) • W) + ((2 * W.trace) • (1 : Matrix (Fin K) (Fin K) ℂ))) =
      vecCol (oneElectronH1 W) := by
  rw [← pairedScriptBMatrix_mulVec_kronSum, pairedScriptBPinv_mul_bMatrix_kronSum hK]

/-- **Universal 1RDM lift formula for any `K × K` matrix `Q`**: setting
`Qtilde = (2 * (K : ℂ))⁻¹ • (Q - (Q.trace / (2 * K)) • 1)`, we have
`pairedScriptBPinv K *ᵥ vecCol Q = vecCol (Qtilde ⊗ I + I ⊗ Qtilde)` and
`((2 * K) • Qtilde + (2 * Qtilde.trace) • 1) = Q`. -/
theorem pairedScriptBPinv_mulVec_vecCol {K : ℕ} (hK : 0 < K) (Q : Matrix (Fin K) (Fin K) ℂ) :
    let Qtilde := ((2 * (K : ℂ))⁻¹) •
      (Q - (Q.trace / (2 * (K : ℂ))) • (1 : Matrix (Fin K) (Fin K) ℂ))
    pairedScriptBPinv K *ᵥ vecCol Q = vecCol (oneElectronH1 Qtilde) ∧
      ((2 * (K : ℂ)) • Qtilde + (2 * Qtilde.trace) • (1 : Matrix (Fin K) (Fin K) ℂ)) = Q := by
  intro Qtilde
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have htr : Qtilde.trace = Q.trace / (4 * (K : ℂ)) := by
    simp only [Qtilde, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    field_simp [hKc]; ring
  have hQeq : ((2 * (K : ℂ)) • Qtilde) +
      ((2 * Qtilde.trace) • (1 : Matrix (Fin K) (Fin K) ℂ)) = Q := by
    ext i j
    simp only [Qtilde, htr, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij] <;> field_simp [hKc]; ring
  refine ⟨?_, hQeq⟩
  conv_lhs => rw [← hQeq]
  exact pairedScriptBPinv_mulVec_kronSum hK Qtilde

end PairedBAlgebra

end Papers.arxiv_2403_15596
