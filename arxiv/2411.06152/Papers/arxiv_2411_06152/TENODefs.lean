module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Deng, Zhen-hua Jiang, Omar K. Matar,
   Chao Yan, "On the convection boundedness of numerical schemes across discontinuities",
   arXiv:2411.06152, https://arxiv.org/abs/2411.06152v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06152.Criterion
public import PaperLib.NumericalAnalysis.FiniteVolume.TENO

/-!
# Fifth-Order TENO Definitions and Canonical NVD Branches

Definitions, stencil properties, scale-independence, and canonical normalised variable diagram
(NVD) formulas for the fifth-order Targeted Essentially Non-Oscillatory (TENO5) scheme in
Section 3.2 of Xi Deng, Zhen-hua Jiang, Omar K. Matar, and Chao Yan, *"On the convection
boundedness of numerical schemes across discontinuities"* (`arXiv:2411.06152v1`):

1. **TENO5 candidate stencils, smoothness indicators, and cut-off weights**: candidate third-order
   reconstructions `teno5StencilRecon`, optimal linear weights `teno5IdealWeights`, Jiang–Shu
   smoothness indicators `teno5Smoothness` ($IS_0, IS_1, IS_2$), global scale-separation measure
   `teno5Tau` ($\tau_5 = |IS_0 - IS_2|$), unnormalized weights `teno5Gamma`, normalized smoothness
   indicators `teno5Chi`, sharp binary cut-offs `teno5Delta` via
   `NumericalAnalysis.FiniteVolume.tenoCutoff`, nonlinear weights `teno5Weights`, and the TENO5
   reconstruction `teno5Recon` (with default parameters $C = 1, q = 6$). We establish the
   five-point finite-stencil property on `Finset.Icc (-2 : ℤ) 2` (`hasFiniteStencil_teno5Recon`),
   constant consistency (`isConstantConsistent_teno5Recon`), and exact scale independence at
   $\varepsilon = 0$ on non-degenerate isolated discontinuity profiles (`teno5_scale_independent`).
2. **Canonical TENO5 NVD function and closed-form branches**: `teno5NVD` on $(0, 1)$, exact
   rational linear pieces across active stencil subsets, and exact agreement with the normalised
   interface variable of `teno5Recon 1 6 cT 0` (`teno5NVD_eq_normalisedInterfaceVal`).

## Main declarations

- `Papers.arxiv_2411_06152`: `teno5DefaultC`, `teno5DefaultC_def`, `teno5DefaultQ`,
  `teno5DefaultQ_def`, `teno5StencilRecon`, `teno5StencilRecon_def`, `teno5IdealWeights`,
  `teno5IdealWeights_def`, `teno5Smoothness`, `teno5Smoothness_def`, `teno5Tau`, `teno5Tau_def`,
  `teno5Gamma`, `teno5Gamma_def`, `teno5Chi`, `teno5Chi_def`, `teno5Delta`, `teno5Delta_def`,
  `teno5Weights`, `teno5Weights_def`, `teno5Recon`, `teno5Recon_def`, `teno5DefaultRecon`,
  `teno5DefaultRecon_def`, `hasFiniteStencil_teno5Recon`, `isConstantConsistent_teno5Recon`,
  `teno5_scale_independent`, `teno5NVDSmoothness`, `teno5NVDSmoothness_def`, `teno5NVDTau`,
  `teno5NVDTau_def`, `teno5NVDGamma`, `teno5NVDGamma_def`, `teno5NVDChi`, `teno5NVDChi_def`,
  `teno5NVDDelta`, `teno5NVDDelta_def`, `teno5NVDStencil`, `teno5NVDStencil_def`, `teno5NVD`,
  `teno5NVD_def`, `teno5NVD_eq_of_delta_100`, `teno5NVD_eq_of_delta_110`,
  `teno5NVD_eq_of_delta_111`, `teno5NVD_eq_of_delta_011`, `teno5NVD_eq_of_delta_001`,
  `teno5NVD_eq_of_delta_010`, `teno5NVD_eq_of_delta_101`, `teno5NVD_eq_of_delta_000`,
  `not_teno5NVDDelta_000_of_le`, `teno5NVD_eq_normalisedInterfaceVal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Section 3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_06152

open NumericalAnalysis.FiniteVolume

/-! ### 1. TENO5 Candidate Stencils, Smoothness Indicators, and Cut-Off Weights -/

section TENO5Definition

/-- Default TENO5 scale-separation constant `C = 1`. -/
@[expose] def teno5DefaultC : ℝ := 1

theorem teno5DefaultC_def : teno5DefaultC = 1 := rfl

/-- Default TENO5 scale-separation exponent `q = 6`. -/
@[expose] def teno5DefaultQ : ℕ := 6

theorem teno5DefaultQ_def : teno5DefaultQ = 6 := rfl

/-- Candidate third-order interface reconstructions $\phi_{i+1/2, k}$ ($k \in \{0, 1, 2\}$) for
fifth-order TENO on cell-average profile `φ` at interface $i + 1/2$. -/
@[expose] noncomputable def teno5StencilRecon (φ : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ
  | 0 => (1 / 3 : ℝ) * φ (i - 2) - (7 / 6 : ℝ) * φ (i - 1) + (11 / 6 : ℝ) * φ i
  | 1 => -(1 / 6 : ℝ) * φ (i - 1) + (5 / 6 : ℝ) * φ i + (1 / 3 : ℝ) * φ (i + 1)
  | 2 => (1 / 3 : ℝ) * φ i + (5 / 6 : ℝ) * φ (i + 1) - (1 / 6 : ℝ) * φ (i + 2)

theorem teno5StencilRecon_def (φ : ℤ → ℝ) (i : ℤ) :
    teno5StencilRecon φ i =
      ![(1 / 3 : ℝ) * φ (i - 2) - (7 / 6 : ℝ) * φ (i - 1) + (11 / 6 : ℝ) * φ i,
        -(1 / 6 : ℝ) * φ (i - 1) + (5 / 6 : ℝ) * φ i + (1 / 3 : ℝ) * φ (i + 1),
        (1 / 3 : ℝ) * φ i + (5 / 6 : ℝ) * φ (i + 1) - (1 / 6 : ℝ) * φ (i + 2)] := by
  ext k
  fin_cases k <;> rfl

@[simp, grind =]
theorem teno5StencilRecon_zero (φ : ℤ → ℝ) (i : ℤ) :
    teno5StencilRecon φ i 0 =
      (1 / 3 : ℝ) * φ (i - 2) - (7 / 6 : ℝ) * φ (i - 1) + (11 / 6 : ℝ) * φ i := rfl

@[simp, grind =]
theorem teno5StencilRecon_one (φ : ℤ → ℝ) (i : ℤ) :
    teno5StencilRecon φ i 1 =
      -(1 / 6 : ℝ) * φ (i - 1) + (5 / 6 : ℝ) * φ i + (1 / 3 : ℝ) * φ (i + 1) := rfl

@[simp, grind =]
theorem teno5StencilRecon_two (φ : ℤ → ℝ) (i : ℤ) :
    teno5StencilRecon φ i 2 =
      (1 / 3 : ℝ) * φ i + (5 / 6 : ℝ) * φ (i + 1) - (1 / 6 : ℝ) * φ (i + 2) := rfl

/-- Optimal fifth-order linear weights `(1/10, 6/10, 3/10)` for TENO5. -/
@[expose] noncomputable def teno5IdealWeights : Fin 3 → ℝ :=
  ![(1 / 10 : ℝ), (6 / 10 : ℝ), (3 / 10 : ℝ)]

theorem teno5IdealWeights_def :
    teno5IdealWeights = ![(1 / 10 : ℝ), (6 / 10 : ℝ), (3 / 10 : ℝ)] := rfl

@[simp, grind =]
theorem teno5IdealWeights_zero : teno5IdealWeights 0 = 1 / 10 := rfl

@[simp, grind =]
theorem teno5IdealWeights_one : teno5IdealWeights 1 = 6 / 10 := rfl

@[simp, grind =]
theorem teno5IdealWeights_two : teno5IdealWeights 2 = 3 / 10 := rfl

theorem sum_teno5IdealWeights : ∑ k : Fin 3, teno5IdealWeights k = 1 := by
  rw [Fin.sum_univ_three]
  norm_num

theorem teno5IdealWeights_nonneg (k : Fin 3) : 0 ≤ teno5IdealWeights k := by
  fin_cases k <;> norm_num

theorem teno5IdealWeights_pos (k : Fin 3) : 0 < teno5IdealWeights k := by
  fin_cases k <;> norm_num

/-- Jiang–Shu local smoothness indicators $IS_0, IS_1, IS_2$ for fifth-order reconstruction. -/
@[expose] noncomputable def teno5Smoothness (φ : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ
  | 0 => (13 / 12 : ℝ) * (φ (i - 2) - 2 * φ (i - 1) + φ i) ^ 2 +
      (1 / 4 : ℝ) * (φ (i - 2) - 4 * φ (i - 1) + 3 * φ i) ^ 2
  | 1 => (13 / 12 : ℝ) * (φ (i - 1) - 2 * φ i + φ (i + 1)) ^ 2 +
      (1 / 4 : ℝ) * (φ (i - 1) - φ (i + 1)) ^ 2
  | 2 => (13 / 12 : ℝ) * (φ i - 2 * φ (i + 1) + φ (i + 2)) ^ 2 +
      (1 / 4 : ℝ) * (3 * φ i - 4 * φ (i + 1) + φ (i + 2)) ^ 2

theorem teno5Smoothness_def (φ : ℤ → ℝ) (i : ℤ) :
    teno5Smoothness φ i =
      ![(13 / 12 : ℝ) * (φ (i - 2) - 2 * φ (i - 1) + φ i) ^ 2 +
          (1 / 4 : ℝ) * (φ (i - 2) - 4 * φ (i - 1) + 3 * φ i) ^ 2,
        (13 / 12 : ℝ) * (φ (i - 1) - 2 * φ i + φ (i + 1)) ^ 2 +
          (1 / 4 : ℝ) * (φ (i - 1) - φ (i + 1)) ^ 2,
        (13 / 12 : ℝ) * (φ i - 2 * φ (i + 1) + φ (i + 2)) ^ 2 +
          (1 / 4 : ℝ) * (3 * φ i - 4 * φ (i + 1) + φ (i + 2)) ^ 2] := by
  ext k
  fin_cases k <;> rfl

@[simp, grind =]
theorem teno5Smoothness_zero (φ : ℤ → ℝ) (i : ℤ) :
    teno5Smoothness φ i 0 =
      (13 / 12 : ℝ) * (φ (i - 2) - 2 * φ (i - 1) + φ i) ^ 2 +
        (1 / 4 : ℝ) * (φ (i - 2) - 4 * φ (i - 1) + 3 * φ i) ^ 2 := rfl

@[simp, grind =]
theorem teno5Smoothness_one (φ : ℤ → ℝ) (i : ℤ) :
    teno5Smoothness φ i 1 =
      (13 / 12 : ℝ) * (φ (i - 1) - 2 * φ i + φ (i + 1)) ^ 2 +
        (1 / 4 : ℝ) * (φ (i - 1) - φ (i + 1)) ^ 2 := rfl

@[simp, grind =]
theorem teno5Smoothness_two (φ : ℤ → ℝ) (i : ℤ) :
    teno5Smoothness φ i 2 =
      (13 / 12 : ℝ) * (φ i - 2 * φ (i + 1) + φ (i + 2)) ^ 2 +
        (1 / 4 : ℝ) * (3 * φ i - 4 * φ (i + 1) + φ (i + 2)) ^ 2 := rfl

@[elab_as_elim]
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (k : Fin 3) :
    P k := by
  fin_cases k <;> assumption

theorem teno5Smoothness_nonneg (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    0 ≤ teno5Smoothness φ i k := by
  cases k using forall_fin3
  · rw [teno5Smoothness_zero]; positivity
  · rw [teno5Smoothness_one]; positivity
  · rw [teno5Smoothness_two]; positivity

/-- Global fifth-order smoothness reference indicator $\tau_5 = |IS_0 - IS_2|$. -/
@[expose] noncomputable def teno5Tau (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  |teno5Smoothness φ i 0 - teno5Smoothness φ i 2|

theorem teno5Tau_def (φ : ℤ → ℝ) (i : ℤ) :
    teno5Tau φ i = |teno5Smoothness φ i 0 - teno5Smoothness φ i 2| := rfl

theorem teno5Tau_nonneg (φ : ℤ → ℝ) (i : ℤ) : 0 ≤ teno5Tau φ i :=
  abs_nonneg _

/-- Unnormalized TENO5 scale-separation weight
$\gamma_k = \left(C + \frac{\tau_5}{IS_k + \varepsilon}\right)^q$. -/
@[expose]
noncomputable def teno5Gamma (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  (C + teno5Tau φ i / (teno5Smoothness φ i k + ε)) ^ q

theorem teno5Gamma_def (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5Gamma C q ε φ i k = (C + teno5Tau φ i / (teno5Smoothness φ i k + ε)) ^ q := rfl

theorem teno5Gamma_pos {C : ℝ} (hC : 0 < C) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) (hreg : 0 < ε ∨ 0 < teno5Smoothness φ i k) :
    0 < teno5Gamma C q ε φ i k := by
  rw [teno5Gamma_def]
  have hden_pos : 0 < teno5Smoothness φ i k + ε := by
    rcases hreg with hεpos | hsmpos
    · linarith [teno5Smoothness_nonneg φ i k]
    · linarith
  have hdiv : 0 ≤ teno5Tau φ i / (teno5Smoothness φ i k + ε) :=
    div_nonneg (teno5Tau_nonneg φ i) hden_pos.le
  exact pow_pos (by linarith) q

/-- Normalized TENO5 smoothness indicator $\chi_k = \gamma_k / \sum_{\ell=0}^2 \gamma_\ell$. -/
@[expose] noncomputable def teno5Chi (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  teno5Gamma C q ε φ i k / ∑ l : Fin 3, teno5Gamma C q ε φ i l

theorem teno5Chi_def (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5Chi C q ε φ i k =
      teno5Gamma C q ε φ i k / ∑ l : Fin 3, teno5Gamma C q ε φ i l := rfl

theorem sum_teno5Chi_eq_one {C : ℝ} (hC : 0 < C) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : ℤ → ℝ) (i : ℤ) (hreg : 0 < ε ∨ ∀ k, 0 < teno5Smoothness φ i k) :
    ∑ k : Fin 3, teno5Chi C q ε φ i k = 1 := by
  simp only [teno5Chi_def, ← Finset.sum_div]
  have hsum : 0 < ∑ l : Fin 3, teno5Gamma C q ε φ i l :=
    Finset.sum_pos (fun l _ ↦ teno5Gamma_pos hC q hε φ i l (hreg.imp_right (· l)))
      Finset.univ_nonempty
  exact div_self hsum.ne'

/-- Sharp binary TENO5 cut-off $\delta_k \in \{0, 1\}$ at threshold `cT`. -/
@[expose] noncomputable def teno5Delta (cT : ℝ) (χ : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  NumericalAnalysis.FiniteVolume.tenoCutoff cT χ k

theorem teno5Delta_def (cT : ℝ) (χ : Fin 3 → ℝ) (k : Fin 3) :
    teno5Delta cT χ k = NumericalAnalysis.FiniteVolume.tenoCutoff cT χ k := rfl

@[simp, grind =]
theorem teno5Delta_eq_zero_iff {cT : ℝ} {χ : Fin 3 → ℝ} {k : Fin 3} :
    teno5Delta cT χ k = 0 ↔ χ k < cT :=
  tenoCutoff_eq_zero_iff

@[simp, grind =]
theorem teno5Delta_eq_one_iff {cT : ℝ} {χ : Fin 3 → ℝ} {k : Fin 3} :
    teno5Delta cT χ k = 1 ↔ cT ≤ χ k :=
  tenoCutoff_eq_one_iff

theorem teno5Delta_nonneg (cT : ℝ) (χ : Fin 3 → ℝ) (k : Fin 3) :
    0 ≤ teno5Delta cT χ k :=
  tenoCutoff_nonneg cT χ k

/-- Nonlinear TENO5 stencil weights
$\omega_k = \frac{d_k \delta_k}{\sum_{\ell=0}^2 d_\ell \delta_\ell}$. -/
@[expose] noncomputable def teno5Weights (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ)
    (k : Fin 3) : ℝ :=
  (teno5IdealWeights k * teno5Delta cT (teno5Chi C q ε φ i) k) /
    ∑ l : Fin 3, teno5IdealWeights l * teno5Delta cT (teno5Chi C q ε φ i) l

theorem teno5Weights_def (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5Weights C q cT ε φ i k =
      (teno5IdealWeights k * teno5Delta cT (teno5Chi C q ε φ i) k) /
        ∑ l : Fin 3, teno5IdealWeights l * teno5Delta cT (teno5Chi C q ε φ i) l := rfl

theorem sum_teno5Weights_eq_one {C : ℝ} (hC : 0 < C) (q : ℕ) {cT : ℝ} (hcT : cT ≤ 1 / 3)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : ℤ → ℝ) (i : ℤ)
    (hreg : 0 < ε ∨ ∀ k, 0 < teno5Smoothness φ i k) :
    ∑ k : Fin 3, teno5Weights C q cT ε φ i k = 1 := by
  obtain ⟨k₀, hk₀⟩ :=
    exists_ge_inv_card_of_sum_eq_one (by decide : 0 < 3) (sum_teno5Chi_eq_one hC q hε φ i hreg)
  have hk₀_delta : teno5Delta cT (teno5Chi C q ε φ i) k₀ = 1 :=
    teno5Delta_eq_one_iff.mpr (hcT.trans (by simpa using hk₀))
  have hterm_pos : 0 < teno5IdealWeights k₀ * teno5Delta cT (teno5Chi C q ε φ i) k₀ := by
    rw [hk₀_delta, mul_one]
    exact teno5IdealWeights_pos k₀
  have hsum_pos :
      0 < ∑ l : Fin 3, teno5IdealWeights l * teno5Delta cT (teno5Chi C q ε φ i) l :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (teno5IdealWeights_nonneg l) (teno5Delta_nonneg _ _ l))
        (Finset.mem_univ k₀))
  simp only [teno5Weights_def, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Fifth-order TENO interface reconstruction $\phi_{i+1/2} = \sum_{k=0}^2 \omega_k \phi_{i+1/2,k}$.
-/
@[expose] noncomputable def teno5Recon (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ k : Fin 3, teno5Weights C q cT ε φ i k * teno5StencilRecon φ i k

theorem teno5Recon_def (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    teno5Recon C q cT ε φ i =
      ∑ k : Fin 3, teno5Weights C q cT ε φ i k * teno5StencilRecon φ i k := rfl

/-- Standard TENO5 interface reconstruction with $C = 1$ and $q = 6$. -/
@[expose] noncomputable def teno5DefaultRecon (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  teno5Recon teno5DefaultC teno5DefaultQ cT ε φ i

theorem teno5DefaultRecon_def (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    teno5DefaultRecon cT ε φ i = teno5Recon teno5DefaultC teno5DefaultQ cT ε φ i := rfl

private lemma teno5StencilRecon_congr {φ ψ : ℤ → ℝ} {i : ℤ}
    (h : ∀ k ∈ Finset.Icc (-2 : ℤ) 2, φ (i + k) = ψ (i + k)) :
    teno5StencilRecon φ i = teno5StencilRecon ψ i := by
  have hm2 : φ (i - 2) = ψ (i - 2) := by simpa [sub_eq_add_neg] using h (-2) (by decide)
  have hm1 : φ (i - 1) = ψ (i - 1) := by simpa [sub_eq_add_neg] using h (-1) (by decide)
  have h0 : φ i = ψ i := by simpa using h 0 (by decide)
  have h1 : φ (i + 1) = ψ (i + 1) := h 1 (by decide)
  have h2 : φ (i + 2) = ψ (i + 2) := h 2 (by decide)
  ext k
  fin_cases k <;> simp [hm2, hm1, h0, h1, h2]

private lemma teno5Smoothness_congr {φ ψ : ℤ → ℝ} {i : ℤ}
    (h : ∀ k ∈ Finset.Icc (-2 : ℤ) 2, φ (i + k) = ψ (i + k)) :
    teno5Smoothness φ i = teno5Smoothness ψ i := by
  have hm2 : φ (i - 2) = ψ (i - 2) := by simpa [sub_eq_add_neg] using h (-2) (by decide)
  have hm1 : φ (i - 1) = ψ (i - 1) := by simpa [sub_eq_add_neg] using h (-1) (by decide)
  have h0 : φ i = ψ i := by simpa using h 0 (by decide)
  have h1 : φ (i + 1) = ψ (i + 1) := h 1 (by decide)
  have h2 : φ (i + 2) = ψ (i + 2) := h 2 (by decide)
  ext k
  fin_cases k <;> simp [hm2, hm1, h0, h1, h2]

/-- `teno5Recon C q cT ε` uses the five-cell stencil `{-2, -1, 0, 1, 2}`. -/
theorem hasFiniteStencil_teno5Recon (C : ℝ) (q : ℕ) (cT ε : ℝ) :
    HasFiniteStencil (Finset.Icc (-2 : ℤ) 2) (teno5Recon C q cT ε) := by
  rw [hasFiniteStencil_iff]
  intro φ ψ j h
  have hst := teno5StencilRecon_congr h
  have hsm := teno5Smoothness_congr h
  have htau : teno5Tau φ j = teno5Tau ψ j := by rw [teno5Tau_def, teno5Tau_def, hsm]
  have hgam : teno5Gamma C q ε φ j = teno5Gamma C q ε ψ j := by
    ext k
    rw [teno5Gamma_def, teno5Gamma_def, htau, hsm]
  have hchi : teno5Chi C q ε φ j = teno5Chi C q ε ψ j := by
    ext k
    rw [teno5Chi_def, teno5Chi_def, hgam]
  rw [teno5Recon_def, teno5Recon_def]
  simp_rw [teno5Weights_def, hchi, hst]

/-- `teno5Recon C q cT ε` is constant-consistent whenever `0 < C`, `cT ≤ 1 / 3`, and `0 < ε`. -/
theorem isConstantConsistent_teno5Recon {C : ℝ} (hC : 0 < C) (q : ℕ) {cT : ℝ}
    (hcT : cT ≤ 1 / 3) {ε : ℝ} (hε : 0 < ε) :
    IsConstantConsistent (teno5Recon C q cT ε) := by
  rw [isConstantConsistent_iff]
  intro v j
  have hst : ∀ k : Fin 3, teno5StencilRecon (fun _ ↦ v) j k = v := fun k ↦ by
    fin_cases k <;> simp <;> ring
  rw [teno5Recon_def]
  simp_rw [hst, ← Finset.sum_mul, sum_teno5Weights_eq_one hC q hcT hε.le (fun _ ↦ v) j (Or.inl hε),
    one_mul]

private lemma teno5StencilRecon_affine (s a : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5StencilRecon (fun j ↦ s * φ j + a) i k = s * teno5StencilRecon φ i k + a := by
  fin_cases k <;> simp <;> ring

private lemma teno5Smoothness_affine (s a : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5Smoothness (fun j ↦ s * φ j + a) i k = s ^ 2 * teno5Smoothness φ i k := by
  fin_cases k <;> simp <;> ring

private lemma teno5Tau_affine (s a : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    teno5Tau (fun j ↦ s * φ j + a) i = s ^ 2 * teno5Tau φ i := by
  rw [teno5Tau_def, teno5Tau_def, teno5Smoothness_affine, teno5Smoothness_affine, ← mul_sub,
    abs_mul, abs_of_nonneg (sq_nonneg s)]

private lemma teno5Weights_affine_zero_eps (C : ℝ) (q : ℕ) (cT : ℝ) {s : ℝ} (hs : s ≠ 0)
    (a : ℝ) {φ : ℤ → ℝ} {i : ℤ} (hsm : ∀ k : Fin 3, teno5Smoothness φ i k ≠ 0) :
    teno5Weights C q cT 0 (fun j ↦ s * φ j + a) i = teno5Weights C q cT 0 φ i := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hgam : teno5Gamma C q 0 (fun j ↦ s * φ j + a) i = teno5Gamma C q 0 φ i := by
    ext k
    have hsmk : teno5Smoothness φ i k ≠ 0 := hsm k
    rw [teno5Gamma_def, teno5Gamma_def, add_zero, add_zero, teno5Tau_affine,
      teno5Smoothness_affine]
    congr 1
    field_simp [hs2, hsmk]
  have hchi : teno5Chi C q 0 (fun j ↦ s * φ j + a) i = teno5Chi C q 0 φ i := by
    ext k
    rw [teno5Chi_def, teno5Chi_def, hgam]
  ext k
  rw [teno5Weights_def, teno5Weights_def, hchi]

private lemma isolatedDiscontinuityProfile_eq_affine {a b : ℝ} (hab : a ≠ b) (m : ℝ) (i j : ℤ) :
    isolatedDiscontinuityProfile a m b i j =
      (b - a) * isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0 (j - i) + a := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rcases lt_trichotomy j i with hij | rfl | hij
  · have h1 : j ≤ i - 1 := by omega
    have h2 : j - i ≤ (0 : ℤ) - 1 := by omega
    rw [isolatedDiscontinuityProfile_of_le a m b h1,
      isolatedDiscontinuityProfile_of_le 0 ((m - a) / (b - a)) 1 h2]
    ring
  · rw [isolatedDiscontinuityProfile_self, sub_self, isolatedDiscontinuityProfile_self,
      mul_div_cancel₀ _ hba]
    ring
  · have h1 : i + 1 ≤ j := by omega
    have h2 : (0 : ℤ) + 1 ≤ j - i := by omega
    rw [isolatedDiscontinuityProfile_of_ge a m b h1,
      isolatedDiscontinuityProfile_of_ge 0 ((m - a) / (b - a)) 1 h2]
    ring

private lemma teno5Smoothness_shift (φ : ℤ → ℝ) (i : ℤ) :
    teno5Smoothness (fun j ↦ φ (j - i)) i = teno5Smoothness φ 0 := by
  ext k
  cases k using forall_fin3
  · simp
  · simp
  · simp

private lemma teno5Recon_shift (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    teno5Recon C q cT ε (fun j ↦ φ (j - i)) i = teno5Recon C q cT ε φ 0 := by
  have hst : teno5StencilRecon (fun j ↦ φ (j - i)) i = teno5StencilRecon φ 0 := by
    ext k
    cases k using forall_fin3
    · simp
    · simp
    · simp
  have hsm := teno5Smoothness_shift φ i
  have htau : teno5Tau (fun j ↦ φ (j - i)) i = teno5Tau φ 0 := by
    rw [teno5Tau_def, teno5Tau_def, hsm]
  have hgam : teno5Gamma C q ε (fun j ↦ φ (j - i)) i = teno5Gamma C q ε φ 0 := by
    ext k
    rw [teno5Gamma_def, teno5Gamma_def, htau, hsm]
  have hchi : teno5Chi C q ε (fun j ↦ φ (j - i)) i = teno5Chi C q ε φ 0 := by
    ext k
    rw [teno5Chi_def, teno5Chi_def, hgam]
  rw [teno5Recon_def, teno5Recon_def]
  simp_rw [teno5Weights_def, hchi, hst]

private lemma teno5Smoothness_unit_zero_two_ne {a m b : ℝ} (hab : a ≠ b) (hma : m ≠ a)
    (hmb : m ≠ b) :
    teno5Smoothness (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0 0 ≠ 0 ∧
      teno5Smoothness (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0 2 ≠ 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have ht0 : (m - a) / (b - a) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hma) hba
  have ht1 : 1 - (m - a) / (b - a) ≠ 0 := by
    have h1 : (1 : ℝ) - (m - a) / (b - a) = (b - m) / (b - a) := by field_simp [hba]; ring
    rw [h1]
    exact div_ne_zero (sub_ne_zero.mpr hmb.symm) hba
  refine ⟨?_, ?_⟩
  · rw [teno5Smoothness_zero, isolatedDiscontinuityProfile_of_le _ _ _ (by omega),
      isolatedDiscontinuityProfile_of_le _ _ _ (by omega), isolatedDiscontinuityProfile_self]
    have hval : (13 / 12 : ℝ) * (0 - 2 * 0 + (m - a) / (b - a)) ^ 2 +
        (1 / 4 : ℝ) * (0 - 4 * 0 + 3 * ((m - a) / (b - a))) ^ 2 =
        (10 / 3 : ℝ) * ((m - a) / (b - a)) ^ 2 := by ring
    rw [hval]
    positivity
  · rw [teno5Smoothness_two, isolatedDiscontinuityProfile_self,
      isolatedDiscontinuityProfile_of_ge _ _ _ (by omega),
      isolatedDiscontinuityProfile_of_ge _ _ _ (by omega)]
    have hval : (13 / 12 : ℝ) * ((m - a) / (b - a) - 2 * 1 + 1) ^ 2 +
        (1 / 4 : ℝ) * (3 * ((m - a) / (b - a)) - 4 * 1 + 1) ^ 2 =
        (10 / 3 : ℝ) * (1 - (m - a) / (b - a)) ^ 2 := by ring
    rw [hval]
    positivity

/-- Unnormalized scale-and-shift relation for `teno5Recon` at `ε = 0` across any non-degenerate
three-value isolated discontinuity profile `isolatedDiscontinuityProfile a m b i` with `a ≠ b`
and `m ∉ {a, b}`. -/
theorem teno5Recon_isolatedDiscontinuityProfile_zero_eps {C : ℝ} (hC : 0 < C) (q : ℕ)
    {cT : ℝ} (hcT : cT ≤ 1 / 3) {a b : ℝ} (hab : a ≠ b) (m : ℝ) (hma : m ≠ a) (hmb : m ≠ b)
    (i : ℤ) :
    teno5Recon C q cT 0 (isolatedDiscontinuityProfile a m b i) i =
      a + (b - a) *
        teno5Recon C q cT 0 (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0 := by
  set t : ℝ := (m - a) / (b - a)
  set ψ : ℤ → ℝ := fun j ↦ isolatedDiscontinuityProfile 0 t 1 0 (j - i)
  have hprof : isolatedDiscontinuityProfile a m b i = fun j ↦ (b - a) * ψ j + a :=
    funext fun j ↦ isolatedDiscontinuityProfile_eq_affine hab m i j
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨hS0_ne, hS2_ne⟩ := teno5Smoothness_unit_zero_two_ne hab hma hmb
  have hsm_ne : ∀ k : Fin 3, teno5Smoothness ψ i k ≠ 0 := by
    intro k
    dsimp only [ψ]
    rw [teno5Smoothness_shift (isolatedDiscontinuityProfile 0 t 1 0) i]
    cases k using forall_fin3
    · exact hS0_ne
    · rw [teno5Smoothness_one, isolatedDiscontinuityProfile_of_le _ _ _ (by omega),
        isolatedDiscontinuityProfile_self, isolatedDiscontinuityProfile_of_ge _ _ _ (by omega)]
      positivity
    · exact hS2_ne
  rw [hprof, teno5Recon_def]
  simp_rw [teno5Weights_affine_zero_eps C q cT hba a hsm_ne, teno5StencilRecon_affine]
  have hsum :
      ∑ k : Fin 3, teno5Weights C q cT 0 ψ i k * ((b - a) * teno5StencilRecon ψ i k + a) =
        (b - a) * (∑ k : Fin 3, teno5Weights C q cT 0 ψ i k * teno5StencilRecon ψ i k) +
          (∑ k : Fin 3, teno5Weights C q cT 0 ψ i k) * a := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  have hsm_pos : ∀ k : Fin 3, 0 < teno5Smoothness ψ i k :=
    fun k ↦ lt_of_le_of_ne (teno5Smoothness_nonneg ψ i k) (hsm_ne k).symm
  rw [hsum, sum_teno5Weights_eq_one hC q hcT le_rfl ψ i (Or.inr hsm_pos), one_mul,
    ← teno5Recon_def, teno5Recon_shift]
  ring

/-- Scale independence of TENO5 at $\varepsilon = 0$: on a non-degenerate
`isolatedDiscontinuityProfile a m b i` with `a ≠ b` and `m ∉ {a, b}`, the normalised
reconstructed interface variable depends only on the normalised cell average
$t = (m - a) / (b - a)$. -/
theorem teno5_scale_independent {C : ℝ} (hC : 0 < C) (q : ℕ) {cT : ℝ} (hcT : cT ≤ 1 / 3)
    {a b : ℝ} (hab : a ≠ b) (m : ℝ) (hma : m ≠ a) (hmb : m ≠ b) (i : ℤ) :
    normalisedInterfaceVal (isolatedDiscontinuityProfile a m b i)
        (teno5Recon C q cT 0 (isolatedDiscontinuityProfile a m b i) i) i =
      normalisedInterfaceVal (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0)
        (teno5Recon C q cT 0 (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0) 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨hS0_ne, hS2_ne⟩ := teno5Smoothness_unit_zero_two_ne hab hma hmb
  rw [teno5Recon_isolatedDiscontinuityProfile_zero_eps hC q hcT hab m hma hmb i,
    normalisedInterfaceVal_def, normalisedInterfaceVal_def,
    isolatedDiscontinuityProfile_of_le a m b le_rfl,
    isolatedDiscontinuityProfile_of_ge a m b le_rfl,
    isolatedDiscontinuityProfile_of_le 0 ((m - a) / (b - a)) 1 le_rfl,
    isolatedDiscontinuityProfile_of_ge 0 ((m - a) / (b - a)) 1 le_rfl]
  field_simp [hba, hS0_ne, hS2_ne]
  ring

end TENO5Definition

/-! ### 2. Canonical TENO5 NVD Function and Exact Closed-Form Branches -/

section TENO5NVD

/-- Smoothness indicators $IS_0(t), IS_1(t), IS_2(t)$ on the canonical isolated discontinuity
profile `(0, t, 1)` at cell `0`. -/
@[expose] noncomputable def teno5NVDSmoothness (t : ℝ) : Fin 3 → ℝ
  | 0 => (10 / 3 : ℝ) * t ^ 2
  | 1 => (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4
  | 2 => (10 / 3 : ℝ) * (1 - t) ^ 2

theorem teno5NVDSmoothness_def (t : ℝ) :
    teno5NVDSmoothness t =
      ![(10 / 3 : ℝ) * t ^ 2,
        (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4,
        (10 / 3 : ℝ) * (1 - t) ^ 2] := by
  ext k
  fin_cases k <;> rfl

@[simp, grind =]
theorem teno5NVDSmoothness_zero (t : ℝ) :
    teno5NVDSmoothness t 0 = (10 / 3 : ℝ) * t ^ 2 := rfl

@[simp, grind =]
theorem teno5NVDSmoothness_one (t : ℝ) :
    teno5NVDSmoothness t 1 = (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4 := rfl

@[simp, grind =]
theorem teno5NVDSmoothness_two (t : ℝ) :
    teno5NVDSmoothness t 2 = (10 / 3 : ℝ) * (1 - t) ^ 2 := rfl

theorem teno5NVDSmoothness_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : Fin 3) :
    0 < teno5NVDSmoothness t k := by
  cases k using forall_fin3
  · rw [teno5NVDSmoothness_zero]; positivity
  · rw [teno5NVDSmoothness_one]; positivity
  · rw [teno5NVDSmoothness_two]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    positivity

/-- Global reference smoothness indicator $\tau_5(t) = |IS_0(t) - IS_2(t)| = \frac{10}{3}|2t - 1|$
on `(0, t, 1)`. -/
@[expose] noncomputable def teno5NVDTau (t : ℝ) : ℝ :=
  (10 / 3 : ℝ) * |2 * t - 1|

theorem teno5NVDTau_def (t : ℝ) :
    teno5NVDTau t = (10 / 3 : ℝ) * |2 * t - 1| := rfl

theorem teno5NVDTau_nonneg (t : ℝ) : 0 ≤ teno5NVDTau t := by
  rw [teno5NVDTau_def]
  positivity

/-- Unnormalized scale-separation weight $\gamma_k(t) = (1 + \tau_5(t) / IS_k(t))^6$ on
`(0, t, 1)`. -/
@[expose] noncomputable def teno5NVDGamma (t : ℝ) (k : Fin 3) : ℝ :=
  (1 + teno5NVDTau t / teno5NVDSmoothness t k) ^ 6

theorem teno5NVDGamma_def (t : ℝ) (k : Fin 3) :
    teno5NVDGamma t k = (1 + teno5NVDTau t / teno5NVDSmoothness t k) ^ 6 := rfl

theorem teno5NVDGamma_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (k : Fin 3) :
    0 < teno5NVDGamma t k := by
  rw [teno5NVDGamma_def]
  have hsm_pos : 0 < teno5NVDSmoothness t k := teno5NVDSmoothness_pos ht.1 ht.2 k
  have hdiv : 0 ≤ teno5NVDTau t / teno5NVDSmoothness t k :=
    div_nonneg (teno5NVDTau_nonneg t) hsm_pos.le
  exact pow_pos (by linarith) 6

/-- Normalized TENO5 indicator $\chi_k(t) = \gamma_k(t) / \sum_{\ell=0}^2 \gamma_\ell(t)$ on
`(0, t, 1)`. -/
@[expose] noncomputable def teno5NVDChi (t : ℝ) (k : Fin 3) : ℝ :=
  teno5NVDGamma t k / ∑ l : Fin 3, teno5NVDGamma t l

theorem teno5NVDChi_def (t : ℝ) (k : Fin 3) :
    teno5NVDChi t k = teno5NVDGamma t k / ∑ l : Fin 3, teno5NVDGamma t l := rfl

/-- Binary TENO5 cut-off $\delta_k(C_T, t) \in \{0, 1\}$ on `(0, t, 1)`. -/
@[expose] noncomputable def teno5NVDDelta (cT t : ℝ) (k : Fin 3) : ℝ :=
  teno5Delta cT (teno5NVDChi t) k

theorem teno5NVDDelta_def (cT t : ℝ) (k : Fin 3) :
    teno5NVDDelta cT t k = teno5Delta cT (teno5NVDChi t) k := rfl

@[simp, grind =]
theorem teno5NVDDelta_eq_zero_iff {cT t : ℝ} {k : Fin 3} :
    teno5NVDDelta cT t k = 0 ↔ teno5NVDChi t k < cT :=
  teno5Delta_eq_zero_iff

@[simp, grind =]
theorem teno5NVDDelta_eq_one_iff {cT t : ℝ} {k : Fin 3} :
    teno5NVDDelta cT t k = 1 ↔ cT ≤ teno5NVDChi t k :=
  teno5Delta_eq_one_iff

/-- Candidate stencil reconstructions on `(0, t, 1)` at cell `0`. -/
@[expose] noncomputable def teno5NVDStencil (t : ℝ) : Fin 3 → ℝ
  | 0 => (11 / 6 : ℝ) * t
  | 1 => (5 / 6 : ℝ) * t + 1 / 3
  | 2 => (1 / 3 : ℝ) * t + 2 / 3

theorem teno5NVDStencil_def (t : ℝ) :
    teno5NVDStencil t =
      ![(11 / 6 : ℝ) * t, (5 / 6 : ℝ) * t + 1 / 3, (1 / 3 : ℝ) * t + 2 / 3] := by
  ext k
  fin_cases k <;> rfl

@[simp, grind =]
theorem teno5NVDStencil_zero (t : ℝ) : teno5NVDStencil t 0 = (11 / 6 : ℝ) * t := rfl

@[simp, grind =]
theorem teno5NVDStencil_one (t : ℝ) : teno5NVDStencil t 1 = (5 / 6 : ℝ) * t + 1 / 3 := rfl

@[simp, grind =]
theorem teno5NVDStencil_two (t : ℝ) : teno5NVDStencil t 2 = (1 / 3 : ℝ) * t + 2 / 3 := rfl

/-- Canonical normalised variable diagram (NVD) function $\tilde{\phi}_{i+1/2}(C_T, t)$ for TENO5
with $C = 1$, $q = 6$, and $\varepsilon = 0$. -/
@[expose] noncomputable def teno5NVD (cT t : ℝ) : ℝ :=
  (∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k) /
    ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k

theorem teno5NVD_def (cT t : ℝ) :
    teno5NVD cT t =
      (∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k) /
        ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k := rfl

private lemma teno5NVD_eq_of_deltas {cT t d0 d1 d2 : ℝ}
    (h0 : teno5NVDDelta cT t 0 = d0) (h1 : teno5NVDDelta cT t 1 = d1)
    (h2 : teno5NVDDelta cT t 2 = d2) :
    teno5NVD cT t =
      ((1 / 10 : ℝ) * d0 * ((11 / 6 : ℝ) * t) +
        (6 / 10 : ℝ) * d1 * ((5 / 6 : ℝ) * t + 1 / 3) +
        (3 / 10 : ℝ) * d2 * ((1 / 3 : ℝ) * t + 2 / 3)) /
        ((1 / 10 : ℝ) * d0 + (6 / 10 : ℝ) * d1 + (3 / 10 : ℝ) * d2) := by
  rw [teno5NVD_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [h0, h1, h2]

/-- Closed-form NVD branch on active stencil set `δ = (1, 0, 0)`. -/
theorem teno5NVD_eq_of_delta_100 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 1) (h1 : teno5NVDDelta cT t 1 = 0)
    (h2 : teno5NVDDelta cT t 2 = 0) :
    teno5NVD cT t = (11 / 6 : ℝ) * t := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- Closed-form NVD branch on active stencil set `δ = (1, 1, 0)`. -/
theorem teno5NVD_eq_of_delta_110 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 1) (h1 : teno5NVDDelta cT t 1 = 1)
    (h2 : teno5NVDDelta cT t 2 = 0) :
    teno5NVD cT t = (41 * t + 12) / 42 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- Closed-form NVD branch on active stencil set `δ = (1, 1, 1)`. -/
theorem teno5NVD_eq_of_delta_111 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 1) (h1 : teno5NVDDelta cT t 1 = 1)
    (h2 : teno5NVDDelta cT t 2 = 1) :
    teno5NVD cT t = (47 * t + 24) / 60 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- Closed-form NVD branch on active stencil set `δ = (0, 1, 1)`. -/
theorem teno5NVD_eq_of_delta_011 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 0) (h1 : teno5NVDDelta cT t 1 = 1)
    (h2 : teno5NVDDelta cT t 2 = 1) :
    teno5NVD cT t = (6 * t + 4) / 9 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- Closed-form NVD branch on active stencil set `δ = (0, 0, 1)`. -/
theorem teno5NVD_eq_of_delta_001 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 0) (h1 : teno5NVDDelta cT t 1 = 0)
    (h2 : teno5NVDDelta cT t 2 = 1) :
    teno5NVD cT t = (1 / 3 : ℝ) * t + 2 / 3 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- Closed-form NVD branch on active stencil set `δ = (0, 1, 0)`. -/
theorem teno5NVD_eq_of_delta_010 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 0) (h1 : teno5NVDDelta cT t 1 = 1)
    (h2 : teno5NVDDelta cT t 2 = 0) :
    teno5NVD cT t = (5 / 6 : ℝ) * t + 1 / 3 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- Closed-form NVD branch on active stencil set `δ = (1, 0, 1)`. -/
theorem teno5NVD_eq_of_delta_101 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 1) (h1 : teno5NVDDelta cT t 1 = 0)
    (h2 : teno5NVDDelta cT t 2 = 1) :
    teno5NVD cT t = (17 * t + 12) / 24 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- Degenerate NVD branch on empty active stencil set `δ = (0, 0, 0)` (which can only occur for
non-standard cut-offs `1 / 3 < cT`, where the weight denominator vanishes and division in `ℝ`
totalizes `0 / 0 = 0`; see `not_teno5NVDDelta_000_of_le`). -/
theorem teno5NVD_eq_of_delta_000 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 0) (h1 : teno5NVDDelta cT t 1 = 0)
    (h2 : teno5NVDDelta cT t 2 = 0) :
    teno5NVD cT t = 0 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- For every valid cut-off threshold `cT ≤ 1 / 3` and every `t : ℝ`, at least one TENO5 stencil
is active, so the empty-stencil branch `δ = (0, 0, 0)` never occurs. -/
theorem not_teno5NVDDelta_000_of_le {cT t : ℝ} (hcT : cT ≤ 1 / 3) :
    ¬ (teno5NVDDelta cT t 0 = 0 ∧ teno5NVDDelta cT t 1 = 0 ∧ teno5NVDDelta cT t 2 = 0) := by
  rintro ⟨h0, h1, h2⟩
  have hsm_nonneg : ∀ k : Fin 3, 0 ≤ teno5NVDSmoothness t k := fun k ↦ by
    cases k using forall_fin3
    · rw [teno5NVDSmoothness_zero]; positivity
    · rw [teno5NVDSmoothness_one]; positivity
    · rw [teno5NVDSmoothness_two]; positivity
  have hgam_ge_one : ∀ k : Fin 3, 1 ≤ teno5NVDGamma t k := fun k ↦ by
    rw [teno5NVDGamma_def]
    have hdiv : 0 ≤ teno5NVDTau t / teno5NVDSmoothness t k :=
      div_nonneg (teno5NVDTau_nonneg t) (hsm_nonneg k)
    exact one_le_pow₀ (by linarith)
  have hsum_pos : 0 < ∑ l : Fin 3, teno5NVDGamma t l := by
    rw [Fin.sum_univ_three]
    linarith [hgam_ge_one 0, hgam_ge_one 1, hgam_ge_one 2]
  have hchi_sum : ∑ k : Fin 3, teno5NVDChi t k = 1 := by
    simp only [teno5NVDChi_def, ← Finset.sum_div]
    exact div_self hsum_pos.ne'
  rw [Fin.sum_univ_three] at hchi_sum
  have hc0 : teno5NVDChi t 0 < cT := teno5NVDDelta_eq_zero_iff.mp h0
  have hc1 : teno5NVDChi t 1 < cT := teno5NVDDelta_eq_zero_iff.mp h1
  have hc2 : teno5NVDChi t 2 < cT := teno5NVDDelta_eq_zero_iff.mp h2
  linarith

/-- `teno5NVD cT t` agrees identically with the normalised reconstructed interface variable of
`teno5Recon 1 6 cT 0` on the canonical step profile `isolatedDiscontinuityProfile 0 t 1 0`
whenever `cT ≤ 1 / 3` and `t ∈ Set.Ioo (0 : ℝ) 1` (ensuring strictly positive smoothness indicators
and at least one active stencil). -/
theorem teno5NVD_eq_normalisedInterfaceVal {cT t : ℝ} (hcT : cT ≤ 1 / 3)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    teno5NVD cT t =
      normalisedInterfaceVal (isolatedDiscontinuityProfile 0 t 1 0)
        (teno5Recon 1 6 cT 0 (isolatedDiscontinuityProfile 0 t 1 0) 0) 0 := by
  have _ := hcT
  have _ := ht
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 t 1 0
  have hm2 : φ (-2) = 0 := isolatedDiscontinuityProfile_of_le 0 t 1 (by decide)
  have hm1 : φ (-1) = 0 := isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl
  have h0 : φ 0 = t := isolatedDiscontinuityProfile_self 0 t 1 0
  have h1 : φ 1 = 1 := isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl
  have h2 : φ 2 = 1 := isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide)
  have hst : teno5StencilRecon φ 0 = teno5NVDStencil t := by
    ext k
    cases k using forall_fin3
    · simp [hm2, hm1, h0]
    · simp [hm1, h0, h1]
    · simp [h0, h1, h2]; ring
  have hsm : teno5Smoothness φ 0 = teno5NVDSmoothness t := by
    ext k
    cases k using forall_fin3
    · simp [hm2, hm1, h0]; ring
    · simp [hm1, h0, h1]; ring
    · simp [h0, h1, h2]; ring
  have htau : teno5Tau φ 0 = teno5NVDTau t := by
    rw [teno5Tau_def, teno5NVDTau_def, hsm, teno5NVDSmoothness_zero, teno5NVDSmoothness_two]
    have hdiff :
        (10 / 3 : ℝ) * t ^ 2 - (10 / 3 : ℝ) * (1 - t) ^ 2 = (10 / 3 : ℝ) * (2 * t - 1) := by
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 3)]
  have hgam : teno5Gamma 1 6 0 φ 0 = teno5NVDGamma t := by
    ext k
    rw [teno5Gamma_def, teno5NVDGamma_def, htau, hsm, add_zero]
  have hchi : teno5Chi 1 6 0 φ 0 = teno5NVDChi t := by
    ext k
    rw [teno5Chi_def, teno5NVDChi_def, hgam]
  have hdel : teno5Delta cT (teno5Chi 1 6 0 φ 0) = teno5NVDDelta cT t := by
    ext k
    rw [teno5NVDDelta_def, hchi]
  have h0m1 : (0 : ℤ) - 1 = -1 := by omega
  have h0p1 : (0 : ℤ) + 1 = 1 := by omega
  rw [normalisedInterfaceVal_def, h0m1, h0p1, hm1, h1, sub_zero, sub_zero, div_one,
    teno5Recon_def, teno5NVD_def]
  simp_rw [teno5Weights_def, hdel, hst, div_mul_eq_mul_div, ← Finset.sum_div]

end TENO5NVD

end Papers.arxiv_2411_06152
