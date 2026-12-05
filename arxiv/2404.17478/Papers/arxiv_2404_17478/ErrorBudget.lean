module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17478.ResonanceIntegrals
public import Papers.arxiv_2404_17478.SpinFock
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Magnus Error Budget: Exact `Z_1, Z_2` and Table I Rows 1–3 (`arXiv:2404.17478`, Secs. III–IV)

This module defines the shaped- and rectangular-pulse Dyson/Magnus operators on the exact
untruncated composite algebra `CompositeOp = TwoQubitOp ⊗[ℂ] Module.End ℂ FockSpace`, derives the
exact all-order-in-`η` second-order Laguerre form factors (Section III.B & Appendix A,
`main.tex:322–365, 768–790`), proves the Fock-space commutator identities needed at orders 2–4, and
proves Table I Rows 1–3 (`Gate`, `Z_2^{(m=1)}`, `Z_2^{(m=2)}`, `main.tex:399–417, 464–485`).

## Main definitions

* `muSet`, `rectMset`, `rectCoeff`, `sidebandSet`: laser-detuning sign set `{-1, 1}`, rectangular
  Fourier spectrum `{0}`, and symmetric sideband cutoff `{-m_max, …, m_max}`.
* `fockDiagOp`, `formFactorDx`, `formFactorDy`: exact diagonal Fock operator and Laguerre form
  factors `d_x^{(n)}, d_y^{(n)}` (`main.tex:357–364, 787–789`, repaired `±` sign).
* `dysonP1Op`, `dysonP2Op`, `magnusZ1Op`, `magnusZ2Op`: exact all-order-in-`η` first- and
  second-order Dyson/Magnus operators for arbitrary finite-bandwidth shaped pulses.
* `dysonP2Coeff`, `dysonP3Coeff`, `dysonP4Coeff`, `magnusZ2Coeff`, `magnusZ3Coeff`,
  `magnusZ4Coeff`: exact `η^r` Lamb–Dicke Taylor coefficients of `P_k` and `Z_k` (`k = 2, 3, 4`),
  including the full Salzman subtraction `Z_4 = i (P_4 - (1/2) P_2^2)`.

## Main results

* `magnusZ1Op_eq_zero`: exact vanishing of `Z_1` under `N(M, m, μ) ≠ 0` (`eq:Z1`, `eq:Z1 shaped`).
* `magnusZ2Op_eq_diag_laguerre`: exact operator identity
  `Z_2 = J_x^2 ⊗ diag(d_x) + J_y^2 ⊗ diag(d_y)` for any symmetric real pulse (`eq:Z2`,
  `eq:Z2 coeffs`, `eq:Z2 coeffs shaped`).
* `eqZ2_general_printed_prefactor_counterexample`, `eqZ2_coeffs_printed_sign_counterexample`:
  Case-1 witnesses for the printed `+i/2` in `main.tex:325` and `∓` in `main.tex:361, 787`.
* Fock-space commutator identities: `sideband_m1_order2_comm`, `sideband_m1_order4_comm`,
  `sideband_m2_order4_comm`, `double_comm_create_order3_zero`, `double_comm_annih_order3_zero`,
  `double_comm_create_order5`, `double_comm_annih_order5`.
* **Table I, Rows 1–3 (Columns 2–3)**: `dysonP2Coeff_rect_zero`, `dysonP2Coeff_rect_one`,
  `magnusZ2_rect_gate` (Row 1), `magnusZ2_rect_m1` (Row 2), `magnusZ2_rect_m2` (Row 3), and
  `magnusZ2_rect_order_four_full`.
-/

public section

noncomputable section

open Complex
open scoped TensorProduct

namespace Papers.arxiv_2404_17478

/-! ### Index Sets, Diagonal Fock Operators, and Dyson/Magnus Operators -/

/-- Laser-detuning sign set `μ ∈ {-1, 1}` for the bichromatic drive (`main.tex:207, 266`). -/
@[expose] def muSet : Finset ℤ := {-1, 1}

/-- Fourier harmonic set `{0}` for a rectangular pulse `Ω(t) = Ω`. -/
@[expose] def rectMset : Finset ℤ := {0}

/-- Fourier coefficients `c_M = δ_{M, 0}` for a rectangular pulse. -/
@[expose] def rectCoeff (M : ℤ) : ℂ := if M = 0 then 1 else 0

/-- Symmetric sideband truncation `{-m_max, …, m_max}`. -/
@[expose] def sidebandSet (mmax : ℕ) : Finset ℤ := Finset.Icc (-(mmax : ℤ)) (mmax : ℤ)

/-- Diagonal Fock-space operator `∑_n d(n) |n⟩⟨n|` acting by `|n⟩ ↦ d(n) • |n⟩`. -/
def fockDiagOp (d : ℕ → ℂ) : Module.End ℂ FockSpace :=
  Finsupp.lsum ℂ fun n ↦ LinearMap.toSpanSingleton ℂ FockSpace (d n • fockKet n)

@[simp]
theorem fockDiagOp_ket (d : ℕ → ℂ) (n : ℕ) : fockDiagOp d (fockKet n) = d n • fockKet n := by
  rw [fockDiagOp, lsum_fockKet]
  simp

/-- Exact second-order even-sideband Laguerre form factor `d_x^{(n)}` (`main.tex:361, 787`,
repaired `+` sign matching Table I row 3). -/
def formFactorDx (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T η : ℝ) (n : ℕ) : ℂ :=
  ((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) * (Real.exp (-(η ^ 2)) : ℂ) *
    ∑ m ∈ mset.filter Even, ∑ M ∈ Mset, ∑ μ ∈ muSet,
      if (n : ℤ) < m then 0
      else
        let n' : ℕ := ((n : ℤ) - m).toNat
        ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ)) *
          (-(η ^ 2 : ℂ)) ^ m.natAbs *
          (((assocLaguerre (min n n') m.natAbs (η ^ 2)) ^ 2 : ℝ) : ℂ) *
          (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ))

/-- Exact second-order odd-sideband Laguerre form factor `d_y^{(n)}` (`main.tex:361, 787`,
repaired `-` sign matching Table I rows 1–2). -/
def formFactorDy (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T η : ℝ) (n : ℕ) : ℂ :=
  -((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) * (Real.exp (-(η ^ 2)) : ℂ) *
    ∑ m ∈ mset.filter (fun m ↦ ¬ Even m), ∑ M ∈ Mset, ∑ μ ∈ muSet,
      if (n : ℤ) < m then 0
      else
        let n' : ℕ := ((n : ℤ) - m).toNat
        ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ)) *
          (-(η ^ 2 : ℂ)) ^ m.natAbs *
          (((assocLaguerre (min n n') m.natAbs (η ^ 2)) ^ 2 : ℝ) : ℂ) *
          (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ))

/-- First-order Dyson operator `P_1(T)` for a pulse with Fourier coefficients `cM` on `Mset`
and sidebands `mset` (`main.tex:298, 754`). -/
def dysonP1Op (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T η : ℝ) : CompositeOp :=
  ∑ M ∈ Mset, ∑ m ∈ mset, ∑ μ ∈ muSet,
    ((-Complex.I * (Ω : ℂ)) * dysonIntegral T [beatNoteShaped K L M m μ] * cM M) •
      (spinJm m ⊗ₜ[ℂ] sidebandOp m η)

/-- First-order Magnus operator `Z_1 = i P_1` (`main.tex:298, 754`). -/
def magnusZ1Op (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T η : ℝ) : CompositeOp :=
  Complex.I • dysonP1Op Mset mset cM K L Ω T η

/-- Second-order Dyson operator `P_2(T)` for a pulse with Fourier coefficients `cM` on `Mset`
and sidebands `mset` (`main.tex:325, 769`). -/
def dysonP2Op (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T η : ℝ) : CompositeOp :=
  ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet,
    ((-Complex.I * (Ω : ℂ)) ^ 2 *
      dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
      cM M₁ * cM M₂) •
      ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp m₂ η))

/-- Second-order Magnus operator `Z_2 = i P_2` (valid whenever `Z_1 = 0`, by
`magnusZ2_eq_I_mul_dysonTermP_two`; `main.tex:125, 325, 357`). -/
def magnusZ2Op (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T η : ℝ) : CompositeOp :=
  Complex.I • dysonP2Op Mset mset cM K L Ω T η

/-! ### Exact Order-by-Order Lamb–Dicke Coefficients `P_k^{[r]}` and `Z_k^{[r]}` -/

/-- Exact `η^r` Lamb–Dicke Taylor coefficient `P_2^{[r]}` of `P_2`. -/
@[expose] def dysonP2Coeff (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    CompositeOp :=
  ∑ r₁ ∈ Finset.range (r + 1),
    ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet,
      ((-Complex.I * (Ω : ℂ)) ^ 2 *
        dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
        cM M₁ * cM M₂) •
        ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ (r - r₁)))

/-- Exact `η^r` Lamb–Dicke Taylor coefficient `P_3^{[r]}` of `P_3`. -/
@[expose] def dysonP3Coeff (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    CompositeOp :=
  ∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
    ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ M₃ ∈ Mset,
      ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset,
        ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
          ((-Complex.I * (Ω : ℂ)) ^ 3 *
            dysonIntegral T
              [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
               beatNoteShaped K L M₃ m₃ μ₃] *
            cM M₁ * cM M₂ * cM M₃) •
            ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
              (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (r - r₁ - r₂)))

/-- Exact `η^r` Lamb–Dicke Taylor coefficient `P_4^{[r]}` of `P_4`. -/
@[expose] def dysonP4Coeff (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    CompositeOp :=
  ∑ r₁ ∈ Finset.range (r + 1),
    ∑ r₂ ∈ Finset.range (r + 1 - r₁),
      ∑ r₃ ∈ Finset.range (r + 1 - r₁ - r₂),
        ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ M₃ ∈ Mset, ∑ M₄ ∈ Mset,
          ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset, ∑ m₄ ∈ mset,
            ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet, ∑ μ₄ ∈ muSet,
              ((-Complex.I * (Ω : ℂ)) ^ 4 *
                dysonIntegral T
                  [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
                   beatNoteShaped K L M₃ m₃ μ₃, beatNoteShaped K L M₄ m₄ μ₄] *
                cM M₁ * cM M₂ * cM M₃ * cM M₄) •
                ((spinJm m₁ * spinJm m₂ * spinJm m₃ * spinJm m₄) ⊗ₜ[ℂ]
                  (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ r₃ *
                    sidebandCoeff m₄ (r - r₁ - r₂ - r₃)))

/-- Exact `η^r` Lamb–Dicke coefficient `Z_2^{[r]} = i P_2^{[r]}` (`Z_1 = 0`). -/
@[expose] def magnusZ2Coeff (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    CompositeOp :=
  Complex.I • dysonP2Coeff Mset mset cM K L Ω T r

/-- Exact `η^r` Lamb–Dicke coefficient `Z_3^{[r]} = i P_3^{[r]}` (`Z_1 = 0`). -/
@[expose] def magnusZ3Coeff (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    CompositeOp :=
  Complex.I • dysonP3Coeff Mset mset cM K L Ω T r

/-- Exact `η^r` Lamb–Dicke coefficient `Z_4^{[r]} = i (P_4^{[r]} - (1/2) ∑_s P_2^{[s]} P_2^{[r-s]})`
including the full Salzman nonlinear subtraction (`main.tex:125–129`). -/
@[expose] def magnusZ4Coeff (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    CompositeOp :=
  Complex.I •
    (dysonP4Coeff Mset mset cM K L Ω T r -
      ((1 : ℂ) / 2) • ∑ s ∈ Finset.range (r + 1),
        dysonP2Coeff Mset mset cM K L Ω T s * dysonP2Coeff Mset mset cM K L Ω T (r - s))

/-- Membership characterization for the bichromatic detuning-sign set `muSet = {-1, 1}`. -/
theorem mem_muSet {μ : ℤ} : μ ∈ muSet ↔ μ = -1 ∨ μ = 1 := by
  simp [muSet]

/-- Sum over the bichromatic detuning-sign set `muSet = {-1, 1}`. -/
theorem sum_muSet {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ μ ∈ muSet, f μ = f (-1) + f 1 := by
  unfold muSet
  rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]

/-- Sum over the single-harmonic rectangular-pulse support `rectMset = {0}`. -/
theorem sum_rectMset {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ M ∈ rectMset, f M = f 0 :=
  Finset.sum_singleton _ _

/-- Zero-harmonic Fourier coefficient of a rectangular pulse equals `1`. -/
theorem rectCoeff_zero : rectCoeff 0 = 1 := by
  simp [rectCoeff]

/-- Membership characterization for the symmetric sideband truncation `sidebandSet mmax`. -/
theorem mem_sidebandSet {mmax : ℕ} {m : ℤ} :
    m ∈ sidebandSet mmax ↔ -(mmax : ℤ) ≤ m ∧ m ≤ (mmax : ℤ) :=
  Finset.mem_Icc

/-- Explicit enumeration of `sidebandSet 1 = {-1, 0, 1}`. -/
theorem sidebandSet_one_eq : sidebandSet 1 = {-1, 0, 1} := by decide

/-- Explicit enumeration of `sidebandSet 2 = {-2, -1, 0, 1, 2}`. -/
theorem sidebandSet_two_eq : sidebandSet 2 = {-2, -1, 0, 1, 2} := by decide

/-- Relation `Z_2^{[r]} = i P_2^{[r]}` (`Z_1 = 0`). -/
theorem magnusZ2Coeff_eq_I_smul (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ)
    (r : ℕ) :
    magnusZ2Coeff Mset mset cM K L Ω T r = Complex.I • dysonP2Coeff Mset mset cM K L Ω T r :=
  rfl

/-- Relation `Z_3^{[r]} = i P_3^{[r]}` (`Z_1 = 0`). -/
theorem magnusZ3Coeff_eq_I_smul (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ)
    (r : ℕ) :
    magnusZ3Coeff Mset mset cM K L Ω T r = Complex.I • dysonP3Coeff Mset mset cM K L Ω T r :=
  rfl

/-- Salzman nonlinear subtraction formula for `Z_4^{[r]}` from `P_4^{[r]}` and `P_2^{[s]}`. -/
theorem magnusZ4Coeff_eq_sub (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    magnusZ4Coeff Mset mset cM K L Ω T r =
      Complex.I •
        (dysonP4Coeff Mset mset cM K L Ω T r -
          ((1 : ℂ) / 2) • ∑ s ∈ Finset.range (r + 1),
            dysonP2Coeff Mset mset cM K L Ω T s * dysonP2Coeff Mset mset cM K L Ω T (r - s)) :=
  rfl

/-- Factoring the `(M, μ)` resonance-integral sum inside `P_2^{[r]}` out of the spin-Fock tensor
product. -/
theorem dysonP2Coeff_factor_int (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    dysonP2Coeff Mset mset cM K L Ω T r =
      ∑ r₁ ∈ Finset.range (r + 1), ∑ m₁ ∈ mset, ∑ m₂ ∈ mset,
        ((-Complex.I * (Ω : ℂ)) ^ 2 *
          (∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet,
            dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
              cM M₁ * cM M₂)) •
          ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ (r - r₁))) := by
  unfold dysonP2Coeff
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  trans ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet,
      ((-Complex.I * (Ω : ℂ)) ^ 2 *
        dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
        cM M₁ * cM M₂) •
        ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ (r - r₁)))
  · simp_rw [Finset.sum_comm (s := Mset) (t := mset)]
  · refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp_rw [← Finset.sum_smul]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Factoring the `(M, μ)` resonance-integral sum inside `P_3^{[r]}` out of the spin-Fock tensor
product. -/
theorem dysonP3Coeff_factor_int (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    dysonP3Coeff Mset mset cM K L Ω T r =
      ∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
        ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset,
          ((-Complex.I * (Ω : ℂ)) ^ 3 *
            (∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ M₃ ∈ Mset,
              ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
                dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
                  beatNoteShaped K L M₃ m₃ μ₃] * cM M₁ * cM M₂ * cM M₃)) •
            ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
              (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (r - r₁ - r₂))) := by
  unfold dysonP3Coeff
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  trans ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset,
      ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ M₃ ∈ Mset, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
        ((-Complex.I * (Ω : ℂ)) ^ 3 *
          dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
            beatNoteShaped K L M₃ m₃ μ₃] * cM M₁ * cM M₂ * cM M₃) •
          ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
            (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (r - r₁ - r₂)))
  · simp_rw [Finset.sum_comm (s := Mset) (t := mset)]
  · refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
      Finset.sum_congr rfl fun m₃ _ ↦ ?_
    simp_rw [← Finset.sum_smul]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_comm_four {α β γ : Type*} [AddCommMonoid γ] (s : Finset α) (t : Finset β)
    (f : α → α → α → α → β → γ) :
    (∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ a₄ ∈ s, ∑ b ∈ t, f a₁ a₂ a₃ a₄ b) =
      ∑ b ∈ t, ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ a₄ ∈ s, f a₁ a₂ a₃ a₄ b := by
  calc
    (∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ a₄ ∈ s, ∑ b ∈ t, f a₁ a₂ a₃ a₄ b)
      = ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ b ∈ t, ∑ a₄ ∈ s, f a₁ a₂ a₃ a₄ b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ b ∈ t, ∑ a₃ ∈ s, ∑ a₄ ∈ s, f a₁ a₂ a₃ a₄ b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₁ ∈ s, ∑ b ∈ t, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ a₄ ∈ s, f a₁ a₂ a₃ a₄ b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b ∈ t, ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ a₄ ∈ s, f a₁ a₂ a₃ a₄ b := Finset.sum_comm

/-- Factoring the `(M, μ)` resonance-integral sum inside `P_4^{[r]}` out of the spin-Fock tensor
product. -/
theorem dysonP4Coeff_factor_int (Mset mset : Finset ℤ) (cM : ℤ → ℂ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    dysonP4Coeff Mset mset cM K L Ω T r =
      ∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
        ∑ r₃ ∈ Finset.range (r + 1 - r₁ - r₂),
          ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset, ∑ m₄ ∈ mset,
            ((-Complex.I * (Ω : ℂ)) ^ 4 *
              (∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ M₃ ∈ Mset, ∑ M₄ ∈ Mset,
                ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet, ∑ μ₄ ∈ muSet,
                  dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
                    beatNoteShaped K L M₃ m₃ μ₃, beatNoteShaped K L M₄ m₄ μ₄] *
                    cM M₁ * cM M₂ * cM M₃ * cM M₄)) •
              ((spinJm m₁ * spinJm m₂ * spinJm m₃ * spinJm m₄) ⊗ₜ[ℂ]
                (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ r₃ *
                  sidebandCoeff m₄ (r - r₁ - r₂ - r₃))) := by
  unfold dysonP4Coeff
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
    Finset.sum_congr rfl fun r₃ _ ↦ ?_
  trans ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset, ∑ m₄ ∈ mset,
      ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ M₃ ∈ Mset, ∑ M₄ ∈ Mset,
        ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet, ∑ μ₄ ∈ muSet,
          ((-Complex.I * (Ω : ℂ)) ^ 4 *
            dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
              beatNoteShaped K L M₃ m₃ μ₃, beatNoteShaped K L M₄ m₄ μ₄] *
              cM M₁ * cM M₂ * cM M₃ * cM M₄) •
            ((spinJm m₁ * spinJm m₂ * spinJm m₃ * spinJm m₄) ⊗ₜ[ℂ]
              (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ r₃ *
                sidebandCoeff m₄ (r - r₁ - r₂ - r₃)))
  · rw [sum_comm_four Mset mset]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [sum_comm_four Mset mset]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [sum_comm_four Mset mset]
    refine Finset.sum_congr rfl fun m₃ _ ↦ ?_
    rw [sum_comm_four Mset mset]
  · refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
      Finset.sum_congr rfl fun m₃ _ ↦ Finset.sum_congr rfl fun m₄ _ ↦ ?_
    simp_rw [← Finset.sum_smul]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Exact First- and Second-Order Theorems (`eq:Z1`, `eq:Z2`, `eq:Z2 coeffs`, Appendix A) -/

/-- **First-order Magnus vanishing (`main.tex:298–303, 754`, Eqs. `eq:Z1`, `eq:Z1 shaped`)**:
whenever every active beat note `N(M, m, μ) = M + K m + L μ` is nonzero, `Z_1 = 0`. -/
theorem magnusZ1Op_eq_zero {Mset mset : Finset ℤ} {cM : ℤ → ℂ} {K L : ℤ} {Ω T η : ℝ}
    (hT : T ≠ 0)
    (hN : ∀ M ∈ Mset, ∀ m ∈ mset, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0) :
    magnusZ1Op Mset mset cM K L Ω T η = 0 := by
  unfold magnusZ1Op dysonP1Op
  have hsum :
      (∑ M ∈ Mset, ∑ m ∈ mset, ∑ μ ∈ muSet,
        ((-Complex.I * (Ω : ℂ)) * dysonIntegral T [beatNoteShaped K L M m μ] * cM M) •
          (spinJm m ⊗ₜ[ℂ] sidebandOp m η)) = 0 := by
    refine Finset.sum_eq_zero fun M hM ↦ Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero
      fun μ hμ ↦ ?_
    rw [dysonIntegral_one hT]
    simp only [hN M hM m hm μ hμ, ↓reduceIte, mul_zero, zero_mul, zero_smul]
  rw [hsum, smul_zero]

/-- **Exact second-order Magnus operator with Laguerre form factors (`main.tex:357–364, 787–789`,
Eqs. `eq:Z2`, `eq:Z2 coeffs`, `eq:Z2 coeffs shaped`)**:
under the two-photon resonance condition `N₁ + N₂ = 0 ↔ M₁ = -M₂ ∧ m₁ = -m₂ ∧ μ₁ = -μ₂` on a
symmetric real pulse (`c_{-M} = conj(c_M)`), `Z_2` is exactly diagonal in the Fock basis:
`Z_2 = J_x^2 ⊗ diag(d_x) + J_y^2 ⊗ diag(d_y)`. -/
theorem magnusZ2Op_eq_diag_laguerre {Mset mset : Finset ℤ} {cM : ℤ → ℂ} {K L : ℤ} {Ω T η : ℝ}
    (hT : T ≠ 0)
    (hM_symm : ∀ M ∈ Mset, -M ∈ Mset)
    (hm_symm : ∀ m ∈ mset, -m ∈ mset)
    (hreal : ∀ M ∈ Mset, cM (-M) = star (cM M))
    (hN : ∀ M ∈ Mset, ∀ m ∈ mset, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0)
    (hres : ∀ M₁ ∈ Mset, ∀ M₂ ∈ Mset, ∀ m₁ ∈ mset, ∀ m₂ ∈ mset,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
          M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0) :
    magnusZ2Op Mset mset cM K L Ω T η =
      (spinJx ^ 2) ⊗ₜ[ℂ] fockDiagOp (formFactorDx Mset mset cM K L Ω T η) +
      (spinJy ^ 2) ⊗ₜ[ℂ] fockDiagOp (formFactorDy Mset mset cM K L Ω T η) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hμ_symm : ∀ μ ∈ muSet, -μ ∈ muSet := by
    intro μ hμ
    simp only [muSet, Finset.mem_insert, Finset.mem_singleton] at hμ ⊢
    omega
  have hcollapse :
      magnusZ2Op Mset mset cM K L Ω T η =
        ∑ m ∈ mset, ∑ M ∈ Mset, ∑ μ ∈ muSet,
          (((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
            ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ))) •
            ((spinJm m * spinJm (-m)) ⊗ₜ[ℂ] (sidebandOp m η * sidebandOp (-m) η)) := by
    unfold magnusZ2Op dysonP2Op
    rw [Finset.smul_sum]
    conv_lhs =>
      arg 2; ext M₁; rw [Finset.smul_sum]
      arg 2; ext M₂; rw [Finset.smul_sum]
      arg 2; ext m₁; rw [Finset.smul_sum]
      arg 2; ext m₂; rw [Finset.smul_sum]
      arg 2; ext μ₁; rw [Finset.smul_sum]
    have hinner : ∀ M₁ ∈ Mset, ∀ m₁ ∈ mset, ∀ μ₁ ∈ muSet,
        (∑ M₂ ∈ Mset, ∑ m₂ ∈ mset, ∑ μ₂ ∈ muSet,
          Complex.I •
            (((-Complex.I * (Ω : ℂ)) ^ 2 *
              dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
              cM M₁ * cM M₂) •
              ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp m₂ η)))) =
        (((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
          ((Complex.normSq (cM M₁) : ℂ) / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ))) •
          ((spinJm m₁ * spinJm (-m₁)) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp (-m₁) η)) := by
      intro M₁ hM₁ m₁ hm₁ μ₁ hμ₁
      have hterm : ∀ M₂ ∈ Mset, ∀ m₂ ∈ mset, ∀ μ₂ ∈ muSet,
          Complex.I •
            (((-Complex.I * (Ω : ℂ)) ^ 2 *
              dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
              cM M₁ * cM M₂) •
              ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp m₂ η))) =
          if M₂ = -M₁ ∧ m₂ = -m₁ ∧ μ₂ = -μ₁ then
            (((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
              ((Complex.normSq (cM M₁) : ℂ) / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ))) •
              ((spinJm m₁ * spinJm (-m₁)) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp (-m₁) η))
          else 0 := by
        intro M₂ hM₂ m₂ hm₂ μ₂ hμ₂
        rw [dysonIntegral_two_of_ne_zero hT (hN M₁ hM₁ m₁ hm₁ μ₁ hμ₁) (hN M₂ hM₂ m₂ hm₂ μ₂ hμ₂)]
        have hres' := hres M₁ hM₁ M₂ hM₂ m₁ hm₁ m₂ hm₂ μ₁ hμ₁ μ₂ hμ₂
        by_cases hcond : M₂ = -M₁ ∧ m₂ = -m₁ ∧ μ₂ = -μ₁
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          have h0 : beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L (-M₁) (-m₁) (-μ₁) = 0 :=
            hres'.mpr ⟨by omega, by omega, by omega⟩
          simp only [h0, and_self, ↓reduceIte, smul_smul]
          congr 1
          have hneg : beatNoteShaped K L (-M₁) (-m₁) (-μ₁) = -beatNoteShaped K L M₁ m₁ μ₁ :=
            beatNoteShaped_neg K L M₁ m₁ μ₁
          have hN1 : ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ) ≠ 0 :=
            Int.cast_ne_zero.mpr (hN M₁ hM₁ m₁ hm₁ μ₁ hμ₁)
          have hns : cM M₁ * star (cM M₁) = (Complex.normSq (cM M₁) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          rw [hneg, Int.cast_neg, hreal M₁ hM₁, mul_assoc _ (cM M₁), hns, gateFreq_eq]
          field_simp [hpi, hTc, hN1]
          ring_nf
          simp
        · have h0 : beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ ≠ 0 := by
            intro heq
            have ⟨h1, h2, h3⟩ := hres'.mp heq
            exact hcond ⟨by omega, by omega, by omega⟩
          simp only [hcond, h0, ↓reduceIte, mul_zero, zero_mul, zero_smul, smul_zero]
      rw [Finset.sum_congr rfl fun M₂ hM₂ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦
        Finset.sum_congr rfl fun μ₂ hμ₂ ↦ hterm M₂ hM₂ m₂ hm₂ μ₂ hμ₂]
      rw [Finset.sum_eq_single (-M₁)]
      · rw [Finset.sum_eq_single (-m₁)]
        · rw [Finset.sum_eq_single (-μ₁)]
          · simp
          · intro μ₂ _ hne; simp [hne]
          · intro hnot; exact (hnot (hμ_symm μ₁ hμ₁)).elim
        · intro m₂ _ hne; exact Finset.sum_eq_zero fun μ₂ _ ↦ by simp [hne]
        · intro hnot; exact (hnot (hm_symm m₁ hm₁)).elim
      · intro M₂ _ hne
        exact Finset.sum_eq_zero fun m₂ _ ↦ Finset.sum_eq_zero fun μ₂ _ ↦ by simp [hne]
      · intro hnot; exact (hnot (hM_symm M₁ hM₁)).elim
    calc
      ∑ M₁ ∈ Mset, ∑ M₂ ∈ Mset, ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet,
          Complex.I •
            (((-Complex.I * (Ω : ℂ)) ^ 2 *
              dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
              cM M₁ * cM M₂) •
              ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp m₂ η)))
        = ∑ M₁ ∈ Mset, ∑ m₁ ∈ mset, ∑ μ₁ ∈ muSet,
            ∑ M₂ ∈ Mset, ∑ m₂ ∈ mset, ∑ μ₂ ∈ muSet,
              Complex.I •
                (((-Complex.I * (Ω : ℂ)) ^ 2 *
                  dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
                  cM M₁ * cM M₂) •
                  ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp m₂ η))) := by
          refine Finset.sum_congr rfl fun M₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          conv_lhs => arg 2; ext M₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ M₁ ∈ Mset, ∑ m₁ ∈ mset, ∑ μ₁ ∈ muSet,
            (((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
              ((Complex.normSq (cM M₁) : ℂ) / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ))) •
              ((spinJm m₁ * spinJm (-m₁)) ⊗ₜ[ℂ] (sidebandOp m₁ η * sidebandOp (-m₁) η)) := by
          exact Finset.sum_congr rfl fun M₁ hM₁ ↦ Finset.sum_congr rfl fun m₁ hm₁ ↦
            Finset.sum_congr rfl fun μ₁ hμ₁ ↦ hinner M₁ hM₁ m₁ hm₁ μ₁ hμ₁
      _ = ∑ m ∈ mset, ∑ M ∈ Mset, ∑ μ ∈ muSet,
            (((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
              ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ))) •
              ((spinJm m * spinJm (-m)) ⊗ₜ[ℂ] (sidebandOp m η * sidebandOp (-m) η)) := by
          rw [Finset.sum_comm]
  rw [hcollapse, ← Finset.sum_filter_add_sum_filter_not mset Even]
  have hdiag : ∀ m : ℤ, sidebandOp m η * sidebandOp (-m) η =
      fockDiagOp fun n ↦
        if (n : ℤ) < m then 0
        else
          let n' : ℕ := ((n : ℤ) - m).toNat
          (Real.exp (-(η ^ 2)) : ℂ) * (-(η ^ 2 : ℂ)) ^ m.natAbs *
            (((assocLaguerre (min n n') m.natAbs (η ^ 2)) ^ 2 : ℝ) : ℂ) *
            (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ)) := by
    intro m
    apply fockEnd_ext
    intro n
    rw [sidebandOp_mul_neg_ket, fockDiagOp_ket]
    split_ifs
    · simp
    · rfl
  have hpull : ∀ (S : TwoQubitOp) (s : Finset ℤ) (f : ℤ → Module.End ℂ FockSpace),
      (∑ a ∈ s, S ⊗ₜ[ℂ] f a) = S ⊗ₜ[ℂ] (∑ a ∈ s, f a) :=
    fun S s f ↦ (TensorProduct.tmul_sum (m := S) (s := s) (n := f)).symm
  have hfock_sum : ∀ (s : Finset ℤ) (f : ℤ → ℕ → ℂ),
      (∑ a ∈ s, fockDiagOp (f a)) = fockDiagOp (fun n ↦ ∑ a ∈ s, f a n) := by
    intro s f
    apply fockEnd_ext
    intro n
    rw [LinearMap.sum_apply, fockDiagOp_ket, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ fockDiagOp_ket (f a) n
  have hfock_smul : ∀ (c : ℂ) (f : ℕ → ℂ), c • fockDiagOp f = fockDiagOp (fun n ↦ c * f n) := by
    intro c f
    apply fockEnd_ext
    intro n
    simp [smul_smul]
  congr 1
  · have heven : ∀ m ∈ mset.filter Even,
        ∑ M ∈ Mset, ∑ μ ∈ muSet,
          (((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
            ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ))) •
            ((spinJm m * spinJm (-m)) ⊗ₜ[ℂ] (sidebandOp m η * sidebandOp (-m) η)) =
        (spinJx ^ 2) ⊗ₜ[ℂ]
          fockDiagOp fun n ↦
            ((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) * (Real.exp (-(η ^ 2)) : ℂ) *
              ∑ M ∈ Mset, ∑ μ ∈ muSet,
                if (n : ℤ) < m then 0
                else
                  let n' : ℕ := ((n : ℤ) - m).toNat
                  ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ)) *
                    (-(η ^ 2 : ℂ)) ^ m.natAbs *
                    (((assocLaguerre (min n n') m.natAbs (η ^ 2)) ^ 2 : ℝ) : ℂ) *
                    (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ)) := by
      intro m hm
      have hm_ev : Even m := (Finset.mem_filter.mp hm).2
      have hJm : spinJm m * spinJm (-m) = spinJx ^ 2 := by
        rw [spinJm_mul_neg]; simp only [hm_ev, ↓reduceIte]
      simp_rw [hJm, hdiag m, ← TensorProduct.tmul_smul, hfock_smul, hpull, hfock_sum]
      congr 1
      apply fockEnd_ext
      intro n
      rw [fockDiagOp_ket, fockDiagOp_ket]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl heven, hpull, hfock_sum]
    congr 1
    apply fockEnd_ext
    intro n
    rw [fockDiagOp_ket, fockDiagOp_ket]
    congr 1
    unfold formFactorDx
    rw [Finset.mul_sum]
  · have hodd : ∀ m ∈ mset.filter (fun m ↦ ¬ Even m),
        ∑ M ∈ Mset, ∑ μ ∈ muSet,
          (((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
            ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ))) •
            ((spinJm m * spinJm (-m)) ⊗ₜ[ℂ] (sidebandOp m η * sidebandOp (-m) η)) =
        (spinJy ^ 2) ⊗ₜ[ℂ]
          fockDiagOp fun n ↦
            -((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) * (Real.exp (-(η ^ 2)) : ℂ) *
              ∑ M ∈ Mset, ∑ μ ∈ muSet,
                if (n : ℤ) < m then 0
                else
                  let n' : ℕ := ((n : ℤ) - m).toNat
                  ((Complex.normSq (cM M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ)) *
                    (-(η ^ 2 : ℂ)) ^ m.natAbs *
                    (((assocLaguerre (min n n') m.natAbs (η ^ 2)) ^ 2 : ℝ) : ℂ) *
                    (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ)) := by
      intro m hm
      have hm_odd : ¬ Even m := (Finset.mem_filter.mp hm).2
      have hJm : spinJm m * spinJm (-m) = -(spinJy ^ 2) := by
        rw [spinJm_mul_neg]; simp only [hm_odd, ↓reduceIte]
      simp_rw [hJm, hdiag m, TensorProduct.neg_tmul, smul_neg, ← neg_smul,
        ← TensorProduct.tmul_smul, hfock_smul, hpull, hfock_sum]
      congr 1
      apply fockEnd_ext
      intro n
      rw [fockDiagOp_ket, fockDiagOp_ket]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hodd, hpull, hfock_sum]
    congr 1
    apply fockEnd_ext
    intro n
    rw [fockDiagOp_ket, fockDiagOp_ket]
    congr 1
    unfold formFactorDy
    rw [Finset.mul_sum]

/-! ### Case-1 Witnesses for `eq:Z2 general` (`main.tex:325`) and `eq:Z2 coeffs` (`361, 787`) -/

private def eval0011_00 : CompositeOp →ₗ[ℂ] ℂ :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℂ
      (fun (A : TwoQubitOp) (B : Module.End ℂ FockSpace) ↦
        A (0, 0) (1, 1) * fockInner (fockKet 0) (B (fockKet 0)))
      (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [fockInner_ket_apply, mul_add])
      (fun _ _ _ ↦ by simp [fockInner_ket_apply, mul_left_comm])

private lemma eval0011_00_tmul (A : TwoQubitOp) (B : Module.End ℂ FockSpace) :
    eval0011_00 (A ⊗ₜ[ℂ] B) = A (0, 0) (1, 1) * fockInner (fockKet 0) (B (fockKet 0)) := rfl

/-- Counterexample showing that the printed prefactor `+i/2` in `eq:Z2 general` (`main.tex:325`)
differs by `-1/2` from the true `Z_2 = i P_2 = -i Ω^2 ∑ J_{N₁,N₂} ...` (verified at
`K = 28, L = 25, Ω = 1, T = 1, η = 1`). -/
theorem eqZ2_general_printed_prefactor_counterexample :
    ((Complex.I / 2) • (-dysonP2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1)) ≠
      magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 := by
  have hZ2 := magnusZ2Op_eq_diag_laguerre (Mset := rectMset) (mset := sidebandSet 1)
    (cM := rectCoeff) (K := 28) (L := 25) (Ω := 1) (T := 1) (η := 1) one_ne_zero
    (by intro M hM; simp only [rectMset, Finset.mem_singleton] at hM ⊢; omega)
    (by intro m hm; simp only [sidebandSet, Finset.mem_Icc] at hm ⊢; omega)
    (by intro M hM; simp only [rectMset, Finset.mem_singleton] at hM; subst hM; simp [rectCoeff])
    (by intro M hM m hm μ hμ
        simp only [rectMset, sidebandSet, muSet, Finset.mem_singleton, Finset.mem_Icc,
          Finset.mem_insert] at hM hm hμ
        rw [beatNoteShaped_eq]; subst hM; rcases hμ with rfl | rfl <;> omega)
    (by intro M₁ hM₁ M₂ hM₂ m₁ hm₁ m₂ hm₂ μ₁ hμ₁ μ₂ hμ₂
        simp only [rectMset, sidebandSet, muSet, Finset.mem_singleton, Finset.mem_Icc,
          Finset.mem_insert] at hM₁ hM₂ hm₁ hm₂ hμ₁ hμ₂
        rw [beatNoteShaped_eq, beatNoteShaped_eq]; subst hM₁; subst hM₂
        rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> omega)
  have hne : magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 ≠ 0 := by
    intro h0
    rw [hZ2] at h0
    have hbil := congrArg eval0011_00 h0
    simp only [map_add, map_zero, eval0011_00_tmul, fockDiagOp_ket, fockInner_ket_apply,
      Finsupp.smul_apply, fockKet_apply, ↓reduceIte, smul_eq_mul, mul_one] at hbil
    have hJx0011 : (spinJx ^ 2) (0, 0) (1, 1) = (1 : ℂ) / 2 := by
      rw [spinJx_sq_eq_bell_projectors, Matrix.add_apply, projPhiPlus_apply, projPsiPlus_apply]
      norm_num
    have hJy0011 : (spinJy ^ 2) (0, 0) (1, 1) = -((1 : ℂ) / 2) := by
      rw [spinJy_sq_eq_bell_projectors, Matrix.add_apply, projPhiMinus_apply, projPsiPlus_apply]
      norm_num
    rw [hJx0011, hJy0011] at hbil
    have hdx0 : formFactorDx rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 0 = 0 := by
      have hf : (sidebandSet 1).filter Even = {0} := by decide
      unfold formFactorDx
      rw [hf]
      simp [rectMset, muSet, rectCoeff, beatNoteShaped_eq]
    have hdy0 : formFactorDy rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 0 =
        -(Real.exp (-1) : ℂ) * (28 : ℂ) / (159 * (Real.pi : ℂ)) := by
      have hf : (sidebandSet 1).filter (fun m ↦ ¬ Even m) = {-1, 1} := by decide
      unfold formFactorDy
      rw [hf]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp [rectMset, muSet, rectCoeff, beatNoteShaped_eq]
      field_simp [hpi]
      ring
    rw [hdx0, hdy0] at hbil
    have hexp : (Real.exp (-1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : (Real.exp (-1) : ℂ) * 14 / (159 * (Real.pi : ℂ)) = 0 := by
      linear_combination hbil
    exact div_ne_zero (mul_ne_zero hexp (by norm_num)) (mul_ne_zero (by norm_num) hpi) hmul
  intro heq
  have hrel : (-(1 : ℂ) / 2) • magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 =
      magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 := by
    unfold magnusZ2Op at heq ⊢
    rw [smul_smul]
    convert heq using 1
    rw [smul_neg, ← neg_smul]
    congr 1
    ring
  have h32 : ((3 : ℂ) / 2) • magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 = 0 := by
    calc
      ((3 : ℂ) / 2) • magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1
        = (1 : ℂ) • magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 -
            (-(1 : ℂ) / 2) • magnusZ2Op rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 := by
          rw [← sub_smul]; congr 1; ring
      _ = 0 := by rw [one_smul, hrel, sub_self]
  exact hne ((smul_eq_zero.mp h32).resolve_left (by norm_num))

/-- Counterexample showing that the printed `∓` sign in `eq:Z2 coeffs` (`main.tex:361, 787`)
gives the wrong sign for `d_y^{(0)}` (producing `+` instead of `-` for the Gate term at
`K = 28, L = 25, Ω = 1, T = 1, η = 1`). -/
theorem eqZ2_coeffs_printed_sign_counterexample :
    formFactorDy rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 0 =
      -(Real.exp (-1) : ℂ) * (28 : ℂ) / (159 * (Real.pi : ℂ)) ∧
    -formFactorDy rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 0 ≠
      formFactorDy rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 0 := by
  have hval : formFactorDy rectMset (sidebandSet 1) rectCoeff 28 25 1 1 1 0 =
      -(Real.exp (-1) : ℂ) * (28 : ℂ) / (159 * (Real.pi : ℂ)) := by
    have hf : (sidebandSet 1).filter (fun m ↦ ¬ Even m) = {-1, 1} := by decide
    unfold formFactorDy
    rw [hf]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [rectMset, muSet, rectCoeff, beatNoteShaped_eq]
    field_simp [hpi]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h
  have hexp : (Real.exp (-1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0 : (Real.exp (-1) : ℂ) * 56 / (159 * (Real.pi : ℂ)) = 0 := by
    linear_combination h
  exact div_ne_zero (mul_ne_zero hexp (by norm_num)) (mul_ne_zero (by norm_num) hpi) h0

/-! ### Exact Fock-Ket Actions & Commutator Lemmas for Low-Order `sidebandCoeff` -/

private lemma fockEnd_mul_apply (A B : Module.End ℂ FockSpace) (x : FockSpace) :
    (A * B) x = A (B x) := rfl

private lemma fockEnd_one_apply (x : FockSpace) : (1 : Module.End ℂ FockSpace) x = x := rfl

private lemma sqrt_mul_self_cast (k : ℕ) :
    (Real.sqrt (k + 1) : ℂ) * (Real.sqrt (k + 1) : ℂ) = ((k : ℂ) + 1) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

private lemma sqrt_two_mul_self_cast : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma sidebandCoeff_one_one_ket (n : ℕ) :
    sidebandCoeff 1 1 (fockKet n) = (Complex.I * (Real.sqrt (n + 1) : ℂ)) • fockKet (n + 1) := by
  rw [sidebandCoeff_one_one, LinearMap.smul_apply, fockCreate_ket, smul_smul]

private lemma sidebandCoeff_neg_one_one_ket_zero :
    sidebandCoeff (-1) 1 (fockKet 0) = 0 := by
  rw [sidebandCoeff_neg_one_one, LinearMap.smul_apply, fockAnnih_ket_zero, smul_zero]

private lemma sidebandCoeff_neg_one_one_ket_succ (n : ℕ) :
    sidebandCoeff (-1) 1 (fockKet (n + 1)) =
      (Complex.I * (Real.sqrt (n + 1) : ℂ)) • fockKet n := by
  rw [sidebandCoeff_neg_one_one, LinearMap.smul_apply, fockAnnih_ket_succ, smul_smul]

private lemma sidebandCoeff_one_three_ket (n : ℕ) :
    sidebandCoeff 1 3 (fockKet n) =
      ((-Complex.I / 2) * ((n : ℂ) + 1) * (Real.sqrt (n + 1) : ℂ)) • fockKet (n + 1) := by
  rw [sidebandCoeff_one_three, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    sq, fockEnd_mul_apply, fockEnd_mul_apply]
  cases n with
  | zero =>
    simp [fockCreate_ket, fockAnnih_ket_zero]
  | succ k =>
    simp only [fockCreate_ket, fockAnnih_ket_succ, map_smul, smul_smul, ← add_smul]
    congr 1
    have hsq := sqrt_mul_self_cast k
    rw [hsq]
    push_cast
    ring

private lemma sidebandCoeff_neg_one_three_ket_zero :
    sidebandCoeff (-1) 3 (fockKet 0) = 0 := by
  rw [sidebandCoeff_neg_one_three]
  simp [sq]

private lemma sidebandCoeff_neg_one_three_ket_succ (n : ℕ) :
    sidebandCoeff (-1) 3 (fockKet (n + 1)) =
      ((-Complex.I / 2) * ((n : ℂ) + 1) * (Real.sqrt (n + 1) : ℂ)) • fockKet n := by
  rw [sidebandCoeff_neg_one_three, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    sq, fockEnd_mul_apply, fockEnd_mul_apply]
  cases n with
  | zero =>
    simp [fockAnnih_ket_succ, fockAnnih_ket_zero]
  | succ k =>
    simp only [fockAnnih_ket_succ, fockCreate_ket, map_smul, smul_smul, ← add_smul]
    congr 1
    have hsq := sqrt_mul_self_cast k
    rw [mul_assoc (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ), hsq]
    push_cast
    ring

private lemma sidebandCoeff_two_two_ket (n : ℕ) :
    sidebandCoeff 2 2 (fockKet n) =
      ((-(1 : ℂ) / 2) * (Real.sqrt (n + 1) : ℂ) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ)) •
        fockKet (n + 2) := by
  rw [sidebandCoeff_two_two, LinearMap.smul_apply, sq, fockEnd_mul_apply, fockCreate_ket,
    map_smul, fockCreate_ket, smul_smul, smul_smul]

private lemma sidebandCoeff_neg_two_two_ket_zero : sidebandCoeff (-2) 2 (fockKet 0) = 0 := by
  rw [sidebandCoeff_neg_two_two]; simp [sq]

private lemma sidebandCoeff_neg_two_two_ket_one : sidebandCoeff (-2) 2 (fockKet 1) = 0 := by
  rw [sidebandCoeff_neg_two_two]; simp [sq]

private lemma sidebandCoeff_neg_two_two_ket_add_two (n : ℕ) :
    sidebandCoeff (-2) 2 (fockKet (n + 2)) =
      ((-(1 : ℂ) / 2) * (Real.sqrt (n + 1) : ℂ) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ)) •
        fockKet n := by
  rw [sidebandCoeff_neg_two_two, LinearMap.smul_apply, sq, fockEnd_mul_apply,
    show n + 2 = (n + 1) + 1 from rfl, fockAnnih_ket_succ, map_smul, fockAnnih_ket_succ,
    smul_smul, smul_smul]
  congr 1
  ring

/-- `[A_{1, 1}, A_{-1, 1}] = 1` on `FockSpace`. -/
theorem sideband_m1_order2_comm :
    sidebandCoeff 1 1 * sidebandCoeff (-1) 1 - sidebandCoeff (-1) 1 * sidebandCoeff 1 1 = 1 := by
  rw [sidebandCoeff_one_one, sidebandCoeff_neg_one_one, smul_mul_smul_comm, smul_mul_smul_comm,
    Complex.I_mul_I]
  simp only [neg_one_smul, neg_sub_neg]
  exact fockAnnih_mul_fockCreate_sub

/-- Order-`η^4` commutator `[A_1, A_{-1}]^{[4]} = -(2 a† a + 1)` yielding Table I row 2. -/
theorem sideband_m1_order4_comm :
    (sidebandCoeff 1 1 * sidebandCoeff (-1) 3 + sidebandCoeff 1 3 * sidebandCoeff (-1) 1) -
      (sidebandCoeff (-1) 1 * sidebandCoeff 1 3 + sidebandCoeff (-1) 3 * sidebandCoeff 1 1) =
      -((2 : ℂ) • fockNumber + 1) := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    fockEnd_mul_apply, fockEnd_one_apply, fockNumber_ket, smul_smul]
  cases n with
  | zero =>
    simp only [sidebandCoeff_neg_one_one_ket_zero, sidebandCoeff_neg_one_three_ket_zero,
      sidebandCoeff_one_one_ket, sidebandCoeff_one_three_ket, map_zero, map_smul,
      sidebandCoeff_neg_one_one_ket_succ, sidebandCoeff_neg_one_three_ket_succ, smul_smul,
      Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, mul_zero, zero_smul,
      zero_sub, ← add_smul, ← neg_smul]
    conv_rhs => rw [← one_smul ℂ (fockKet 0), ← neg_smul]
    congr 1
    ring_nf
    simp
  | succ k =>
    simp only [sidebandCoeff_neg_one_one_ket_succ, sidebandCoeff_neg_one_three_ket_succ,
      sidebandCoeff_one_one_ket, sidebandCoeff_one_three_ket, map_smul, smul_smul]
    have hR : -((2 * ((k + 1 : ℕ) : ℂ)) • fockKet (k + 1) + fockKet (k + 1)) =
        (-(2 * ((k + 1 : ℕ) : ℂ) + 1)) • fockKet (k + 1) := by
      rw [neg_smul, add_smul, one_smul]
    rw [hR, ← add_smul, ← add_smul, ← sub_smul]
    congr 1
    have h1 := sqrt_mul_self_cast k
    have h2 := sqrt_mul_self_cast (k + 1)
    calc
      _ = -(Complex.I ^ 2) * ((k : ℂ) + 1) *
              ((Real.sqrt (k + 1) : ℂ) * (Real.sqrt (k + 1) : ℂ)) +
            (Complex.I ^ 2) * (((k + 1 : ℕ) : ℂ) + 1) *
              ((Real.sqrt ((k + 1 : ℕ) + 1) : ℂ) * (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ)) := by ring
      _ = -(-1) * ((k : ℂ) + 1) * ((k : ℂ) + 1) +
            (-1) * (((k + 1 : ℕ) : ℂ) + 1) * (((k + 1 : ℕ) : ℂ) + 1) := by
          rw [Complex.I_sq, h1, h2]
      _ = -(2 * ((k + 1 : ℕ) : ℂ) + 1) := by push_cast; ring

/-- Order-`η^4` commutator `[A_{2, 2}, A_{-2, 2}] = -(1/2) (2 a† a + 1)` yielding Table I row 3. -/
theorem sideband_m2_order4_comm :
    sidebandCoeff 2 2 * sidebandCoeff (-2) 2 - sidebandCoeff (-2) 2 * sidebandCoeff 2 2 =
      (-((1 : ℂ) / 2)) • ((2 : ℂ) • fockNumber + 1) := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, fockEnd_mul_apply,
    fockEnd_one_apply, fockNumber_ket, smul_smul]
  rcases n with _ | _ | k
  · simp only [sidebandCoeff_neg_two_two_ket_zero, sidebandCoeff_two_two_ket, map_zero, map_smul,
      sidebandCoeff_neg_two_two_ket_add_two, smul_smul, Nat.cast_zero, zero_add,
      Real.sqrt_one, Complex.ofReal_one, mul_zero, zero_smul, zero_sub, ← neg_smul]
    congr 1
    have h2 := sqrt_two_mul_self_cast
    have h11 : ((1 : ℝ) + 1) = (2 : ℝ) := by norm_num
    rw [Nat.cast_one, h11]
    calc
      _ = -(1 / 4 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
      _ = -(1 / 4 : ℂ) * 2 := by rw [h2]
      _ = -(1 / 2) := by ring
  · rw [show (0 + 1 : ℕ) = 1 from rfl]
    simp only [sidebandCoeff_neg_two_two_ket_one, sidebandCoeff_two_two_ket, map_zero, map_smul,
      sidebandCoeff_neg_two_two_ket_add_two, smul_smul, Nat.cast_one, zero_sub, ← neg_smul]
    have hR : (-(1 / 2 : ℂ)) • ((2 * (1 : ℂ)) • fockKet 1 + fockKet 1) =
        (-(1 / 2 : ℂ) * (2 * 1 + 1)) • fockKet 1 := by
      rw [smul_add, smul_smul, ← add_smul]; congr 1; ring
    rw [hR]
    congr 1
    have h1 := sqrt_mul_self_cast 1
    have h2 := sqrt_mul_self_cast 2
    calc
      _ = -(1 / 4 : ℂ) * ((Real.sqrt ((1 : ℕ) + 1) : ℂ) * (Real.sqrt ((1 : ℕ) + 1) : ℂ)) *
            ((Real.sqrt ((2 : ℕ) + 1) : ℂ) * (Real.sqrt ((2 : ℕ) + 1) : ℂ)) := by
          norm_num; ring
      _ = -(1 / 4 : ℂ) * (((1 : ℕ) : ℂ) + 1) * (((2 : ℕ) : ℂ) + 1) := by rw [h1, h2]
      _ = -(1 / 2) * (2 * 1 + 1) := by norm_num
  · rw [show k + 1 + 1 = k + 2 from rfl]
    simp only [sidebandCoeff_neg_two_two_ket_add_two, sidebandCoeff_two_two_ket, map_smul,
      smul_smul]
    have hR : (-(1 / 2 : ℂ)) • ((2 * ((k + 2 : ℕ) : ℂ)) • fockKet (k + 2) + fockKet (k + 2)) =
        (-(1 / 2 : ℂ) * (2 * ((k + 2 : ℕ) : ℂ) + 1)) • fockKet (k + 2) := by
      rw [smul_add, smul_smul, ← add_smul]; congr 1; ring
    rw [hR, ← sub_smul]
    congr 1
    have h1 := sqrt_mul_self_cast k
    have h2 := sqrt_mul_self_cast (k + 1)
    have h3 := sqrt_mul_self_cast (k + 2)
    have h4 := sqrt_mul_self_cast (k + 3)
    calc
      _ = (1 / 4 : ℂ) * ((Real.sqrt (k + 1) : ℂ) * (Real.sqrt (k + 1) : ℂ)) *
              ((Real.sqrt ((k + 1 : ℕ) + 1) : ℂ) * (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ)) -
            (1 / 4 : ℂ) * ((Real.sqrt ((k + 2 : ℕ) + 1) : ℂ) * (Real.sqrt ((k + 2 : ℕ) + 1) : ℂ)) *
              ((Real.sqrt ((k + 3 : ℕ) + 1) : ℂ) * (Real.sqrt ((k + 3 : ℕ) + 1) : ℂ)) := by ring
      _ = (1 / 4 : ℂ) * ((k : ℂ) + 1) * (((k + 1 : ℕ) : ℂ) + 1) -
            (1 / 4 : ℂ) * (((k + 2 : ℕ) : ℂ) + 1) * (((k + 3 : ℕ) : ℂ) + 1) := by
          rw [h1, h2, h3, h4]
      _ = -(1 / 2) * (2 * ((k + 2 : ℕ) : ℂ) + 1) := by push_cast; ring

/-- Order-`η^3` double commutator `[A_{1, 1}, [A_{1, 1}, A_{-1, 1}]] = 0`. -/
theorem double_comm_create_order3_zero :
    sidebandCoeff 1 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
      (2 : ℂ) • (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1) +
      sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff 1 1 = 0 := by
  have hc := sideband_m1_order2_comm
  have h1 : sidebandCoeff 1 1 * (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
      sidebandCoeff (-1) 1 * sidebandCoeff 1 1) -
      (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 - sidebandCoeff (-1) 1 * sidebandCoeff 1 1) *
        sidebandCoeff 1 1 = 0 := by
    rw [hc, mul_one, one_mul, sub_self]
  rw [← h1, two_smul]
  noncomm_ring

/-- Order-`η^3` double commutator `[A_{-1, 1}, [A_{-1, 1}, A_{1, 1}]] = 0`. -/
theorem double_comm_annih_order3_zero :
    sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1 -
      (2 : ℂ) • (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1) +
      sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1 = 0 := by
  have hc : sidebandCoeff (-1) 1 * sidebandCoeff 1 1 -
      sidebandCoeff 1 1 * sidebandCoeff (-1) 1 = -1 := by
    rw [← neg_sub, sideband_m1_order2_comm]
  have h1 : sidebandCoeff (-1) 1 * (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 -
      sidebandCoeff 1 1 * sidebandCoeff (-1) 1) -
      (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 - sidebandCoeff 1 1 * sidebandCoeff (-1) 1) *
        sidebandCoeff (-1) 1 = 0 := by
    rw [hc, mul_neg_one, neg_one_mul, sub_self]
  rw [← h1, two_smul]
  noncomm_ring

/-- Order-`η^5` creation double commutator yielding the `a†` half of `Z_3^{(m=1)}`
(Table I row 4). -/
theorem double_comm_create_order5 :
    let dcomm := fun A B C : Module.End ℂ FockSpace ↦
      A * B * C - (2 : ℂ) • (A * C * B) + C * A * B
    dcomm (sidebandCoeff 1 1) (sidebandCoeff 1 3) (sidebandCoeff (-1) 1) +
    dcomm (sidebandCoeff 1 3) (sidebandCoeff 1 1) (sidebandCoeff (-1) 1) +
    dcomm (sidebandCoeff 1 1) (sidebandCoeff 1 1) (sidebandCoeff (-1) 3) =
      ((2 : ℂ) * Complex.I) • fockCreate := by
  dsimp only
  apply fockEnd_ext
  intro n
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, fockEnd_mul_apply,
    fockCreate_ket, smul_smul]
  cases n with
  | zero =>
    simp only [sidebandCoeff_neg_one_one_ket_zero, sidebandCoeff_neg_one_three_ket_zero,
      sidebandCoeff_one_one_ket, sidebandCoeff_one_three_ket, map_zero, map_smul,
      sidebandCoeff_neg_one_one_ket_succ, sidebandCoeff_neg_one_three_ket_succ, smul_smul,
      Nat.cast_zero, zero_add, zero_sub, ← neg_smul, ← add_smul, Real.sqrt_one, Complex.ofReal_one]
    congr 1
    have h2 := sqrt_two_mul_self_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have h11 : ((1 : ℝ) + 1) = (2 : ℝ) := by norm_num
    rw [Nat.cast_one, h11]
    calc
      _ = (Complex.I * Complex.I ^ 2) *
            (3 - (5 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) := by ring
      _ = (Complex.I * (-1)) * (3 - (5 / 2 : ℂ) * 2) := by rw [hI, h2]
      _ = 2 * Complex.I * 1 := by ring
  | succ k =>
    simp only [sidebandCoeff_neg_one_one_ket_succ, sidebandCoeff_neg_one_three_ket_succ,
      sidebandCoeff_one_one_ket, sidebandCoeff_one_three_ket, map_smul, smul_smul,
      ← sub_smul, ← add_smul]
    congr 1
    have h1 := sqrt_mul_self_cast k
    have h2 := sqrt_mul_self_cast (k + 1)
    have h3 := sqrt_mul_self_cast (k + 2)
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    set s := (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ)
    set r1 := (Real.sqrt (k + 1) : ℂ)
    set r3 := (Real.sqrt ((k + 2 : ℕ) + 1) : ℂ)
    calc
      _ = (Complex.I * Complex.I ^ 2 / 2) * s *
            (-(2 * ((k : ℂ) + 1) + (((k + 1 : ℕ) : ℂ) + 1)) * (r1 * r1) +
              6 * (((k + 1 : ℕ) : ℂ) + 1) * (s * s) -
              ((((k + 1 : ℕ) : ℂ) + 1) + 2 * (((k + 2 : ℕ) : ℂ) + 1)) * (r3 * r3)) := by
          push_cast; ring
      _ = (Complex.I * (-1) / 2) * s *
            (-(2 * ((k : ℂ) + 1) + (((k + 1 : ℕ) : ℂ) + 1)) * ((k : ℂ) + 1) +
              6 * (((k + 1 : ℕ) : ℂ) + 1) * (((k + 1 : ℕ) : ℂ) + 1) -
              ((((k + 1 : ℕ) : ℂ) + 1) + 2 * (((k + 2 : ℕ) : ℂ) + 1)) * (((k + 2 : ℕ) : ℂ) +
                1)) := by
          rw [hI, h1, h2, h3]
      _ = 2 * Complex.I * s := by push_cast; ring

/-- Order-`η^5` annihilation double commutator yielding the `a` half of `Z_3^{(m=1)}`
(Table I row 4). -/
theorem double_comm_annih_order5 :
    let dcomm := fun A B C : Module.End ℂ FockSpace ↦
      A * B * C - (2 : ℂ) • (A * C * B) + C * A * B
    dcomm (sidebandCoeff (-1) 1) (sidebandCoeff (-1) 3) (sidebandCoeff 1 1) +
    dcomm (sidebandCoeff (-1) 3) (sidebandCoeff (-1) 1) (sidebandCoeff 1 1) +
    dcomm (sidebandCoeff (-1) 1) (sidebandCoeff (-1) 1) (sidebandCoeff 1 3) =
      ((2 : ℂ) * Complex.I) • fockAnnih := by
  dsimp only
  apply fockEnd_ext
  intro n
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, fockEnd_mul_apply]
  rcases n with _ | _ | k
  · simp [sidebandCoeff_neg_one_one_ket_zero, sidebandCoeff_neg_one_three_ket_zero,
      sidebandCoeff_one_one_ket, sidebandCoeff_one_three_ket,
      sidebandCoeff_neg_one_one_ket_succ, sidebandCoeff_neg_one_three_ket_succ]
  · simp only [sidebandCoeff_one_one_ket, sidebandCoeff_one_three_ket,
      sidebandCoeff_neg_one_one_ket_succ, sidebandCoeff_neg_one_three_ket_succ,
      sidebandCoeff_neg_one_one_ket_zero, sidebandCoeff_neg_one_three_ket_zero,
      fockAnnih_ket_succ, map_zero, map_smul, smul_zero, smul_smul, Nat.cast_zero, zero_add,
      add_zero, ← sub_smul, ← add_smul, Real.sqrt_one, Complex.ofReal_one]
    congr 1
    have h2 := sqrt_two_mul_self_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have h11 : ((1 : ℝ) + 1) = (2 : ℝ) := by norm_num
    rw [Nat.cast_one, h11]
    calc
      _ = (Complex.I * Complex.I ^ 2) *
            (3 - (5 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) := by ring
      _ = (Complex.I * (-1)) * (3 - (5 / 2 : ℂ) * 2) := by rw [hI, h2]
      _ = 2 * Complex.I * 1 := by ring
  · simp only [fockAnnih_ket_succ, sidebandCoeff_one_one_ket, sidebandCoeff_one_three_ket,
      sidebandCoeff_neg_one_one_ket_succ, sidebandCoeff_neg_one_three_ket_succ,
      map_smul, smul_smul, ← sub_smul, ← add_smul]
    congr 1
    have h1 := sqrt_mul_self_cast k
    have h2 := sqrt_mul_self_cast (k + 1)
    have h3 := sqrt_mul_self_cast (k + 2)
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    set s := (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ)
    set r1 := (Real.sqrt (k + 1) : ℂ)
    set r3 := (Real.sqrt ((k + 2 : ℕ) + 1) : ℂ)
    calc
      _ = (Complex.I * Complex.I ^ 2 / 2) * s *
            (-(2 * (((k + 2 : ℕ) : ℂ) + 1) + (((k + 1 : ℕ) : ℂ) + 1)) * (r3 * r3) +
              6 * (((k + 1 : ℕ) : ℂ) + 1) * (s * s) -
              ((((k + 1 : ℕ) : ℂ) + 1) + 2 * ((k : ℂ) + 1)) * (r1 * r1)) := by
          push_cast; ring
      _ = (Complex.I * (-1) / 2) * s *
            (-(2 * (((k + 2 : ℕ) : ℂ) + 1) + (((k + 1 : ℕ) : ℂ) + 1)) * (((k + 2 : ℕ) : ℂ) + 1) +
              6 * (((k + 1 : ℕ) : ℂ) + 1) * (((k + 1 : ℕ) : ℂ) + 1) -
              ((((k + 1 : ℕ) : ℂ) + 1) + 2 * ((k : ℂ) + 1)) * ((k : ℂ) + 1)) := by
          rw [hI, h1, h2, h3]
      _ = 2 * Complex.I * s := by push_cast; ring

/-! ### Shared Non-Degeneracy Helpers and Second-Order Resonance Sums -/

/-- Under `0 < K`, `L < K`, and `4 (K - L) < K`, a linear combination `j K + l L` with `|l| ≤ 4`
vanishes iff `j = 0 ∧ l = 0`. -/
theorem linComb_eq_zero_iff {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) {j l : ℤ} (hl : |l| ≤ 4) :
    j * K + l * L = 0 ↔ j = 0 ∧ l = 0 := by
  constructor
  · intro heq
    by_cases hl0 : l = 0
    · subst hl0
      simp only [zero_mul, add_zero, mul_eq_zero] at heq
      exact ⟨heq.resolve_right (by omega), rfl⟩
    · exfalso
      have hne := no_spurious_resonance_of_detuning_bound hK hLK h4 (j := j) (l := -l)
        (by rw [abs_neg]; exact abs_pos.mpr hl0) (by rw [abs_neg]; exact hl)
      apply hne
      linarith
  · rintro ⟨rfl, rfl⟩; ring

/-- Every rectangular beat note `beatNote K L m μ` (`μ ∈ {-1, 1}`) is nonzero under
`0 < K`, `L < K`, `4 (K - L) < K`. -/
theorem beatNote_ne_zero_of_bound {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) (m : ℤ) {μ : ℤ} (hμ : μ ∈ muSet) :
    beatNote K L m μ ≠ 0 := by
  simp only [muSet, Finset.mem_insert, Finset.mem_singleton] at hμ
  intro h0
  have h1 : m * K + μ * L = 0 := by rw [beatNote_eq] at h0; linarith
  have h2 := (linComb_eq_zero_iff hK hLK h4 (by rcases hμ with rfl | rfl <;> norm_num)).mp h1
  rcases hμ with rfl | rfl <;> omega

/-- Nonzero complex denominator facts implied by `0 < K`, `L < K`, `4 (K - L) < K`. -/
theorem denom_ne_zero_of_bound {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) :
    (L : ℂ) ≠ 0 ∧ (K : ℂ) + (L : ℂ) ≠ 0 ∧ (K : ℂ) - (L : ℂ) ≠ 0 ∧
    (K : ℂ) + 2 * (L : ℂ) ≠ 0 ∧ (K : ℂ) - 2 * (L : ℂ) ≠ 0 ∧
    (K : ℂ) ^ 2 - (L : ℂ) ^ 2 ≠ 0 ∧ (K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2 ≠ 0 ∧
    4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2 ≠ 0 ∧ (K : ℂ) ≠ 0 ∧
    2 * (K : ℂ) + (L : ℂ) ≠ 0 ∧ 2 * (K : ℂ) - (L : ℂ) ≠ 0 ∧
    (K : ℂ) + 3 * (L : ℂ) ≠ 0 ∧ (K : ℂ) - 3 * (L : ℂ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by omega : L ≠ 0)
  · exact_mod_cast (by omega : K + L ≠ 0)
  · exact_mod_cast (by omega : K - L ≠ 0)
  · exact_mod_cast (by omega : K + 2 * L ≠ 0)
  · exact_mod_cast (by omega : K - 2 * L ≠ 0)
  · rw [sq_sub_sq]; exact mul_ne_zero (by exact_mod_cast (by omega : K + L ≠ 0))
      (by exact_mod_cast (by omega : K - L ≠ 0))
  · rw [show (K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2 = ((K : ℂ) + 2 * (L : ℂ)) * ((K : ℂ) - 2 * (L : ℂ))
      from by ring]
    exact mul_ne_zero (by exact_mod_cast (by omega : K + 2 * L ≠ 0))
      (by exact_mod_cast (by omega : K - 2 * L ≠ 0))
  · rw [show 4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2 = (2 * (K : ℂ) + (L : ℂ)) * (2 * (K : ℂ) - (L : ℂ))
      from by ring]
    exact mul_ne_zero (by exact_mod_cast (by omega : 2 * K + L ≠ 0))
      (by exact_mod_cast (by omega : 2 * K - L ≠ 0))
  · exact_mod_cast (by omega : K ≠ 0)
  · exact_mod_cast (by omega : 2 * K + L ≠ 0)
  · exact_mod_cast (by omega : 2 * K - L ≠ 0)
  · exact_mod_cast (by omega : K + 3 * L ≠ 0)
  · exact_mod_cast (by omega : K - 3 * L ≠ 0)

/-- Sum of second-order resonance integrals over `μ₁, μ₂ ∈ {-1, 1}`. -/
def rectIntSum2 (K L : ℤ) (T : ℝ) (m₁ m₂ : ℤ) : ℂ :=
  ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, dysonIntegral T [beatNote K L m₁ μ₁, beatNote K L m₂ μ₂]

/-- Exact closed form of `rectIntSum2` under `0 < K`, `L < K`, `4 (K - L) < K`. -/
theorem rectIntSum2_eval {K L : ℤ} {T : ℝ} (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) (m₁ m₂ : ℤ) :
    rectIntSum2 K L T m₁ m₂ =
      if m₁ + m₂ = 0 then
        Complex.I * (T : ℂ) ^ 2 * (m₁ : ℂ) * (K : ℂ) /
          ((Real.pi : ℂ) * (((m₁ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2))
      else 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  unfold rectIntSum2 muSet
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (-1 : ℤ) ≠ 1 by decide, not_false_eq_true]
  have hN : ∀ m : ℤ, ∀ μ ∈ muSet, beatNote K L m μ ≠ 0 := fun m _ hμ ↦
    beatNote_ne_zero_of_bound hK hLK h4 m hμ
  rw [dysonIntegral_two_of_ne_zero hT (hN m₁ (-1) (by decide)) (hN m₂ (-1) (by decide)),
      dysonIntegral_two_of_ne_zero hT (hN m₁ (-1) (by decide)) (hN m₂ 1 (by decide)),
      dysonIntegral_two_of_ne_zero hT (hN m₁ 1 (by decide)) (hN m₂ (-1) (by decide)),
      dysonIntegral_two_of_ne_zero hT (hN m₁ 1 (by decide)) (hN m₂ 1 (by decide))]
  have hcond : ∀ u v : ℤ, |u + v| ≤ 4 →
      (beatNote K L m₁ u + beatNote K L m₂ v = 0 ↔ m₁ + m₂ = 0 ∧ u + v = 0) := by
    intro u v huv
    have : beatNote K L m₁ u + beatNote K L m₂ v = (m₁ + m₂) * K + (u + v) * L := by
      rw [beatNote_eq, beatNote_eq]; ring
    rw [this]
    exact linComb_eq_zero_iff hK hLK h4 huv
  simp only [hcond (-1) (-1) (by norm_num), hcond (-1) 1 (by norm_num),
    hcond 1 (-1) (by norm_num), hcond 1 1 (by norm_num)]
  by_cases hm : m₁ + m₂ = 0
  · have hm2 : m₂ = -m₁ := by omega
    subst hm2
    simp only [hm, and_true, show (-1 : ℤ) + -1 ≠ 0 by decide, show (-1 : ℤ) + 1 = 0 by decide,
      show (1 : ℤ) + -1 = 0 by decide, show (1 : ℤ) + 1 ≠ 0 by decide, and_false, ↓reduceIte,
      zero_add, add_zero]
    have hd1 : (m₁ : ℂ) * (K : ℂ) + (L : ℂ) ≠ 0 := by
      have h0 : m₁ * K + L ≠ 0 := by
        have := hN m₁ 1 (by decide); rw [beatNote_eq] at this; intro h; apply this; linarith
      exact_mod_cast h0
    have hd2 : (m₁ : ℂ) * (K : ℂ) - (L : ℂ) ≠ 0 := by
      have h0 : m₁ * K - L ≠ 0 := by
        have := hN m₁ (-1) (by decide); rw [beatNote_eq] at this; intro h; apply this; linarith
      exact_mod_cast h0
    have hd3 : ((m₁ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero hd1 hd2
    have hd3' : (m₁ : ℂ) ^ 2 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2 ≠ 0 := by
      rw [← mul_pow]; exact hd3
    have hbn1 : ((beatNote K L (-m₁) 1 : ℤ) : ℂ) = -((m₁ : ℂ) * (K : ℂ) - (L : ℂ)) := by
      rw [beatNote_eq]; push_cast; ring
    have hbn2 : ((beatNote K L (-m₁) (-1) : ℤ) : ℂ) = -((m₁ : ℂ) * (K : ℂ) + (L : ℂ)) := by
      rw [beatNote_eq]; push_cast; ring
    rw [hbn1, hbn2, gateFreq_eq]
    field_simp [hpi, hTc, hd1, hd2, hd3, hd3']
    ring_nf
    simp
    ring
  · simp [hm]

private lemma dysonP2Coeff_rect_factor (mset : Finset ℤ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    dysonP2Coeff rectMset mset rectCoeff K L Ω T r =
      ∑ r₁ ∈ Finset.range (r + 1), ∑ m₁ ∈ mset, ∑ m₂ ∈ mset,
        ((-Complex.I * (Ω : ℂ)) ^ 2 * rectIntSum2 K L T m₁ m₂) •
          ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ (r - r₁))) := by
  rw [dysonP2Coeff_factor_int]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦
    Finset.sum_congr rfl fun m₂ _ ↦ ?_
  simp only [sum_rectMset, rectCoeff_zero, beatNoteShaped_zero_harmonic, mul_one]
  rfl

/-! ### Table I, Rows 1–3: Exact Lamb–Dicke Coefficients of `Z_2` (`main.tex:399–417, 464–485`) -/

/-- Exact vanishing of `P_2^{[0]}` for a rectangular pulse on any sideband truncation `mset`. -/
theorem dysonP2Coeff_rect_zero {mset : Finset ℤ} {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    dysonP2Coeff rectMset mset rectCoeff K L Ω T 0 = 0 := by
  rw [dysonP2Coeff_rect_factor]
  refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun m₁ _ ↦
    Finset.sum_eq_zero fun m₂ _ ↦ ?_
  have hr1 : r₁ = 0 := by simp at hr₁; omega
  subst hr1
  rw [rectIntSum2_eval hT hK hLK h4]
  by_cases hm1 : m₁ = 0
  · subst hm1; simp
  · rw [sidebandCoeff_eq_zero_of_lt_natAbs (Int.natAbs_pos.mpr hm1), zero_mul,
      TensorProduct.tmul_zero, smul_zero]

/-- Exact vanishing of `P_2^{[1]}` for a rectangular pulse on any sideband truncation `mset`. -/
theorem dysonP2Coeff_rect_one {mset : Finset ℤ} {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    dysonP2Coeff rectMset mset rectCoeff K L Ω T 1 = 0 := by
  rw [dysonP2Coeff_rect_factor]
  refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun m₁ _ ↦
    Finset.sum_eq_zero fun m₂ _ ↦ ?_
  have hr1 : r₁ = 0 ∨ r₁ = 1 := by simp at hr₁; omega
  rw [rectIntSum2_eval hT hK hLK h4]
  by_cases hm : m₁ + m₂ = 0
  · have hm2 : m₂ = -m₁ := by omega
    subst hm2
    rcases hr1 with rfl | rfl
    · by_cases hm1 : m₁ = 0
      · subst hm1; simp
      · rw [sidebandCoeff_eq_zero_of_lt_natAbs (Int.natAbs_pos.mpr hm1), zero_mul,
          TensorProduct.tmul_zero, smul_zero]
    · by_cases hm1 : m₁ = 0
      · subst hm1; simp
      · have hne : -m₁ ≠ 0 := by omega
        rw [sidebandCoeff_eq_zero_of_lt_natAbs (Int.natAbs_pos.mpr hne), mul_zero,
          TensorProduct.tmul_zero, smul_zero]
  · simp [hm]

/-- **Table I, Row 1 (`Gate`, `main.tex:399–400, 464`)**:
`Z_2^{[2]} = - (K Ω^2 T^2 / (π (K^2 - L^2))) J_y^2 ⊗ 1` for rectangular pulses with `|m| ≤ 1`. -/
theorem magnusZ2_rect_gate {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ2Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 2 =
      (-((K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 /
        ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) •
        ((spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
  have hs1 : sidebandSet 1 = {-1, 0, 1} := by decide
  have hr2 : Finset.range 3 = {0, 1, 2} := by decide
  unfold magnusZ2Coeff
  rw [dysonP2Coeff_rect_factor, hs1, hr2]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, show (-1 : ℤ) ≠ 0 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide]
  simp only [rectIntSum2_eval hT hK hLK h4, sidebandCoeff_one_zero, sidebandCoeff_neg_one_zero,
    sidebandCoeff_one_two, sidebandCoeff_neg_one_two, sidebandCoeff_zero_one]
  have hsm_neg1 : spinJm (-1) * spinJm 1 = -(spinJy ^ 2) := by
    simpa using spinJm_mul_neg (-1)
  norm_num [spinJm_mul_neg, hsm_neg1, TensorProduct.neg_tmul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨_, _, _, _, _, hK2L2, _, _, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  set C : ℂ := (K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 /
    ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
  have hc :
      Complex.I * ((Complex.I * (Ω : ℂ)) ^ 2 *
        (Complex.I * (T : ℂ) ^ 2 * (K : ℂ) / ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) =
          C := by
    dsimp only [C]; field_simp [hpi, hK2L2]; ring_nf; simp
  have hneg_c :
      Complex.I * ((Complex.I * (Ω : ℂ)) ^ 2 *
        (-(Complex.I * (T : ℂ) ^ 2 * (K : ℂ)) / ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) =
      -C := by
    dsimp only [C]; field_simp [hpi, hK2L2]; ring_nf; simp
  simp only [smul_smul, hc, hneg_c, neg_smul, neg_neg]
  calc
    C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) +
        -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 1 1 * sidebandCoeff (-1) 1)))
      = (-C) • ((spinJy ^ 2) ⊗ₜ[ℂ]
          (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
            sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) := by
        rw [TensorProduct.tmul_sub, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]; abel
    _ = (-C) • ((spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
        rw [sideband_m1_order2_comm]
    _ = -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace))) := neg_smul C _

/-- **Table I, Row 2 (`Z_2^{(m=1)}`, `main.tex:405–407, 478`, Eq. `eq:Z2 m1`)**:
`Z_2^{[4]}(|m| ≤ 1) = + (K Ω^2 T^2 / (π (K^2 - L^2))) J_y^2 ⊗ (2 a† a + 1)`. -/
theorem magnusZ2_rect_m1 {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ2Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 4 =
      ((K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 /
        ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))) •
        ((spinJy ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
  have hs1 : sidebandSet 1 = {-1, 0, 1} := by decide
  have hr4 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  unfold magnusZ2Coeff
  rw [dysonP2Coeff_rect_factor, hs1, hr4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, show (-1 : ℤ) ≠ 0 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide]
  simp only [rectIntSum2_eval hT hK hLK h4, sidebandCoeff_one_zero, sidebandCoeff_neg_one_zero,
    sidebandCoeff_one_two, sidebandCoeff_neg_one_two,
    sidebandCoeff_eq_zero_of_odd_diff (m := 1) (r := 4) (by decide),
    sidebandCoeff_eq_zero_of_odd_diff (m := -1) (r := 4) (by decide)]
  have hsm_neg1 : spinJm (-1) * spinJm 1 = -(spinJy ^ 2) := by
    simpa using spinJm_mul_neg (-1)
  norm_num [spinJm_mul_neg, hsm_neg1, TensorProduct.neg_tmul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨_, _, _, _, _, hK2L2, _, _, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  set C : ℂ := (K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 /
    ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
  have hc :
      Complex.I * ((Complex.I * (Ω : ℂ)) ^ 2 *
        (Complex.I * (T : ℂ) ^ 2 * (K : ℂ) / ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) =
          C := by
    dsimp only [C]; field_simp [hpi, hK2L2]; ring_nf; simp
  have hneg_c :
      Complex.I * ((Complex.I * (Ω : ℂ)) ^ 2 *
        (-(Complex.I * (T : ℂ) ^ 2 * (K : ℂ)) / ((Real.pi : ℂ) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) =
      -C := by
    dsimp only [C]; field_simp [hpi, hK2L2]; ring_nf; simp
  simp only [smul_smul, hc, hneg_c, neg_smul, neg_neg]
  calc
    C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-1) 1 * sidebandCoeff 1 3)) +
        -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 1 1 * sidebandCoeff (-1) 3))) +
        (C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-1) 3 * sidebandCoeff 1 1)) +
        -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 1 3 * sidebandCoeff (-1) 1))))
      = (-C) • ((spinJy ^ 2) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 1 * sidebandCoeff (-1) 3 + sidebandCoeff 1 3 * sidebandCoeff (-1) 1) -
           (sidebandCoeff (-1) 1 * sidebandCoeff 1 3 +
             sidebandCoeff (-1) 3 * sidebandCoeff 1 1))) := by
        simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, smul_sub, smul_add, neg_smul]
        abel
    _ = C • ((spinJy ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
        rw [sideband_m1_order4_comm, TensorProduct.tmul_neg, smul_neg, neg_smul, neg_neg]

/-- **Table I, Row 3 (`Z_2^{(m=2)}`, `main.tex:412–414, 483`, Eq. `eq:Z2 m2`)**:
`Z_2^{[4]}(|m| = 2) = - (K Ω^2 T^2 / (π (4 K^2 - L^2))) J_x^2 ⊗ (2 a† a + 1)`. -/
theorem magnusZ2_rect_m2 {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ2Coeff rectMset ({-2, 2} : Finset ℤ) rectCoeff K L Ω T 4 =
      (-((K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 /
        ((Real.pi : ℂ) * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) •
        ((spinJx ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
  have hr4 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  unfold magnusZ2Coeff
  rw [dysonP2Coeff_rect_factor, hr4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, show (-2 : ℤ) ≠ 2 by decide]
  simp only [rectIntSum2_eval hT hK hLK h4,
    sidebandCoeff_eq_zero_of_lt_natAbs (m := 2) (r := 0) (by decide),
    sidebandCoeff_eq_zero_of_lt_natAbs (m := 2) (r := 1) (by decide),
    sidebandCoeff_eq_zero_of_lt_natAbs (m := -2) (r := 0) (by decide),
    sidebandCoeff_eq_zero_of_lt_natAbs (m := -2) (r := 1) (by decide),
    sidebandCoeff_eq_zero_of_odd_diff (m := 2) (r := 3) (by decide),
    sidebandCoeff_eq_zero_of_odd_diff (m := -2) (r := 3) (by decide)]
  have hsm_neg2 : spinJm (-2) * spinJm 2 = spinJx ^ 2 := by
    simpa using spinJm_mul_neg (-2)
  norm_num [spinJm_mul_neg, hsm_neg2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨_, _, _, _, _, _, _, h4K2L2, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  set C : ℂ := (K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 /
    ((Real.pi : ℂ) * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2))
  have hc :
      Complex.I * ((Complex.I * (Ω : ℂ)) ^ 2 *
        (Complex.I * (T : ℂ) ^ 2 * 2 * (K : ℂ) /
          ((Real.pi : ℂ) * ((2 * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)))) = 2 * C := by
    dsimp only [C]; field_simp [hpi, h4K2L2]; ring_nf; simp
  have hneg_c :
      Complex.I * ((Complex.I * (Ω : ℂ)) ^ 2 *
        (-(Complex.I * (T : ℂ) ^ 2 * 2 * (K : ℂ)) /
          ((Real.pi : ℂ) * ((2 * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)))) = -(2 * C) := by
    dsimp only [C]; field_simp [hpi, h4K2L2]; ring_nf; simp
  rw [smul_smul, smul_smul, hc, hneg_c]
  calc
    (-(2 * C)) • ((spinJx ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-2) 2 * sidebandCoeff 2 2)) +
        (2 * C) • ((spinJx ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 2 2 * sidebandCoeff (-2) 2))
      = (2 * C) • ((spinJx ^ 2) ⊗ₜ[ℂ]
          (sidebandCoeff 2 2 * sidebandCoeff (-2) 2 -
            sidebandCoeff (-2) 2 * sidebandCoeff 2 2)) := by
        rw [TensorProduct.tmul_sub, smul_sub, neg_smul]; abel
    _ = (-C) • ((spinJx ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
        rw [sideband_m2_order4_comm, TensorProduct.tmul_smul, smul_smul]
        congr 1; ring
    _ = -(C • ((spinJx ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1))) := neg_smul C _

/-- Full `|m| ≤ 2` order-`η^4` second-order Magnus term equals Row 2 (`m = ±1`) + Row 3
(`m = ±2`) of Table I. -/
theorem magnusZ2_rect_order_four_full {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ2Coeff rectMset (sidebandSet 2) rectCoeff K L Ω T 4 =
      magnusZ2Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 4 +
      magnusZ2Coeff rectMset ({-2, 2} : Finset ℤ) rectCoeff K L Ω T 4 := by
  have hunion : sidebandSet 2 = sidebandSet 1 ∪ ({-2, 2} : Finset ℤ) := by decide
  have hdisj : Disjoint (sidebandSet 1) ({-2, 2} : Finset ℤ) := by decide
  unfold magnusZ2Coeff
  rw [dysonP2Coeff_rect_factor, dysonP2Coeff_rect_factor, dysonP2Coeff_rect_factor,
    ← smul_add, hunion]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.sum_union hdisj]
  simp_rw [Finset.sum_union hdisj]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross1 :
      (∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ ({-2, 2} : Finset ℤ),
        ((-Complex.I * (Ω : ℂ)) ^ 2 * rectIntSum2 K L T m₁ m₂) •
          ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ]
            (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ (4 - r₁)))) = 0 := by
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
    rw [rectIntSum2_eval hT hK hLK h4]
    have hne : m₁ + m₂ ≠ 0 := by
      simp only [sidebandSet, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      omega
    simp [hne]
  have hcross2 :
      (∑ m₁ ∈ ({-2, 2} : Finset ℤ), ∑ m₂ ∈ sidebandSet 1,
        ((-Complex.I * (Ω : ℂ)) ^ 2 * rectIntSum2 K L T m₁ m₂) •
          ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ]
            (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ (4 - r₁)))) = 0 := by
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
    rw [rectIntSum2_eval hT hK hLK h4]
    have hne : m₁ + m₂ ≠ 0 := by
      simp only [sidebandSet, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      omega
    simp [hne]
  rw [hcross1, hcross2, add_zero, zero_add]

end Papers.arxiv_2404_17478
