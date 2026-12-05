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
# Convection Boundedness Evaluation of Fifth-Order TENO Schemes

Formalization of the fifth-order Targeted Essentially Non-Oscillatory (TENO5) evaluation in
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
   $\varepsilon = 0$ on isolated discontinuity profiles (`teno5_scale_independent`).
2. **Canonical TENO5 NVD function and closed-form branches**: `teno5NVD` on $(0, 1)$, exact
   rational linear pieces across active stencil subsets, and exact agreement with the normalised
   interface variable of `teno5Recon 1 6 cT 0` (`teno5NVD_eq_normalisedInterfaceVal`).
3. **Evaluation of TENO5 with $C_T = 10^{-7}$**: proof that $\mathrm{teno5NVD}(10^{-7}, 21/25) =
   1058/1000 > 1$ (`teno5_ct7_violates_top`), yielding a discrete overshoot on
   `isolatedDiscontinuityProfile 0 (21 / 25) 1 0` for every Courant number $c \in (0, 1)$
   (`teno5_ct7_discrete_overshoot_all_cfl`, including $c = 1/10$), and proof that $C_T = 10^{-7}$
   requires a stricter CFL condition than $C_T = 10^{-5}$ at $\tilde{\phi}_i = 3/25$ for $c = 3/10$
   (`teno5_ct7_stricter_cfl_than_ct5`).
4. **Counterexamples and repaired cut-off threshold for $C_T = 10^{-5}$**: explicit rational
   counterexamples showing that $C_T = 10^{-5}$ violates both the $\mathrm{CFL} = 0.5$ bound at
   $\tilde{\phi}_i = 1/5$ (`teno5_ct5_violates_cfl05`) and the upper bound
   $\tilde{\phi}_{i+1/2} \le 1$ at $\tilde{\phi}_i = 39/50$ for all $c \in (0, 1)$
   (`teno5_ct5_violates_top`), together with the repaired upper-bound theorem
   `teno5NVD_le_one_of_le_cutoff` proving $\mathrm{teno5NVD}(C_T, t) \le 1$ for all
   $t \in (0, 1)$ whenever $C_T \ge 10^{-4}$ (and concretely for $C_T = 10^{-4}$).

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
  `teno5NVD_eq_normalisedInterfaceVal`, `teno5_ct7_violates_top`,
  `teno5_ct7_discrete_overshoot_step`, `teno5_ct7_discrete_overshoot_all_cfl`,
  `teno5_ct7_discrete_overshoot_cfl01`, `teno5_ct7_stricter_cfl_than_ct5`,
  `teno5_ct5_cfl05_nvd`, `teno5_ct5_violates_cfl05`, `teno5_ct5_top_nvd`,
  `teno5_ct5_violates_top`, `one_add_teno5NVDTau_div_smoothness2`, `teno5NVDChi_zero_lt`,
  `teno5NVDChi_one_lt`, `teno5NVD_le_one_of_le_cutoff`, `teno5NVD_ct4_le_one`,
  `teno5Recon_normalisedInterfaceVal_le_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Section 3.2.

## Formalization Notes

In Section 3.2 of `main.tex` (`arXiv:2411.06152v1`), the NVD curve
for TENO5 with cut-off parameter $C_T = 10^{-5}$ is sampled at 100 uniform points in $(0, 1)$, and
the text concludes that TENO5 with $C_T = 10^{-5}$ is convection bounded at $\mathrm{CFL} = 0.5$
while avoiding violations of $\tilde{\phi}_{i+1/2} \le 1$. Both conclusions admit exact rational
counterexamples:
1. At $\tilde{\phi}_i = 1/5$, the active stencil set for $C_T = 10^{-5}$ is $\delta = (1, 1, 0)$,
   yielding $\tilde{\phi}_{i+1/2} = 101/210 > 2/5 = \frac{1}{0.5}\tilde{\phi}_i$ and a discrete
   undershoot $\bar{\phi}_0^{n+1} = -17/420 < 0$ at $c = 1/2$ (`teno5_ct5_violates_cfl05`).
2. At $\tilde{\phi}_i = 39/50$, the active stencil set for $C_T = 10^{-5}$ is $\delta = (1, 1, 1)$,
   yielding $\tilde{\phi}_{i+1/2} = 1011/1000 > 1$ and a discrete overshoot
   $\bar{\phi}_1^{n+1} = 1 + (11/1000)c > 1$ for every Courant number $c \in (0, 1)$
   (`teno5_ct5_violates_top`).
3. Increasing the cut-off parameter to $C_T \ge 10^{-4}$ (above the exact transition threshold
   $\chi_0(36/47) \approx 3.17 \times 10^{-5}$) restores $\tilde{\phi}_{i+1/2} \le 1$ across all
   $\tilde{\phi}_i \in (0, 1)$ (`teno5NVD_le_one_of_le_cutoff`).
-/

@[expose] public section

namespace Papers.arxiv_2411_06152

open NumericalAnalysis.FiniteVolume

/-! ### 1. TENO5 Candidate Stencils, Smoothness Indicators, and Cut-Off Weights -/

section TENO5Definition

/-- Default TENO5 scale-separation constant `C = 1`. -/
def teno5DefaultC : ℝ := 1

theorem teno5DefaultC_def : teno5DefaultC = 1 := rfl

/-- Default TENO5 scale-separation exponent `q = 6`. -/
def teno5DefaultQ : ℕ := 6

theorem teno5DefaultQ_def : teno5DefaultQ = 6 := rfl

/-- Candidate third-order interface reconstructions $\phi_{i+1/2, k}$ ($k \in \{0, 1, 2\}$) for
fifth-order TENO on cell-average profile `φ` at interface $i + 1/2$. -/
noncomputable def teno5StencilRecon (φ : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ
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
noncomputable def teno5IdealWeights : Fin 3 → ℝ :=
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
noncomputable def teno5Smoothness (φ : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ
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
noncomputable def teno5Tau (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  |teno5Smoothness φ i 0 - teno5Smoothness φ i 2|

theorem teno5Tau_def (φ : ℤ → ℝ) (i : ℤ) :
    teno5Tau φ i = |teno5Smoothness φ i 0 - teno5Smoothness φ i 2| := rfl

theorem teno5Tau_nonneg (φ : ℤ → ℝ) (i : ℤ) : 0 ≤ teno5Tau φ i :=
  abs_nonneg _

/-- Unnormalized TENO5 scale-separation weight
$\gamma_k = \left(C + \frac{\tau_5}{IS_k + \varepsilon}\right)^q$. -/
noncomputable def teno5Gamma (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  (C + teno5Tau φ i / (teno5Smoothness φ i k + ε)) ^ q

theorem teno5Gamma_def (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5Gamma C q ε φ i k = (C + teno5Tau φ i / (teno5Smoothness φ i k + ε)) ^ q := rfl

theorem teno5Gamma_pos {C : ℝ} (hC : 0 < C) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    0 < teno5Gamma C q ε φ i k := by
  rw [teno5Gamma_def]
  have hdiv : 0 ≤ teno5Tau φ i / (teno5Smoothness φ i k + ε) :=
    div_nonneg (teno5Tau_nonneg φ i) (add_nonneg (teno5Smoothness_nonneg φ i k) hε)
  exact pow_pos (by linarith) q

/-- Normalized TENO5 smoothness indicator $\chi_k = \gamma_k / \sum_{\ell=0}^2 \gamma_\ell$. -/
noncomputable def teno5Chi (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  teno5Gamma C q ε φ i k / ∑ l : Fin 3, teno5Gamma C q ε φ i l

theorem teno5Chi_def (C : ℝ) (q : ℕ) (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5Chi C q ε φ i k =
      teno5Gamma C q ε φ i k / ∑ l : Fin 3, teno5Gamma C q ε φ i l := rfl

theorem sum_teno5Chi_eq_one {C : ℝ} (hC : 0 < C) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : ℤ → ℝ) (i : ℤ) :
    ∑ k : Fin 3, teno5Chi C q ε φ i k = 1 := by
  simp only [teno5Chi_def, ← Finset.sum_div]
  have hsum : 0 < ∑ l : Fin 3, teno5Gamma C q ε φ i l :=
    Finset.sum_pos (fun l _ ↦ teno5Gamma_pos hC q hε φ i l) Finset.univ_nonempty
  exact div_self hsum.ne'

/-- Sharp binary TENO5 cut-off $\delta_k \in \{0, 1\}$ at threshold `cT`. -/
noncomputable def teno5Delta (cT : ℝ) (χ : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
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
noncomputable def teno5Weights (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ)
    (k : Fin 3) : ℝ :=
  (teno5IdealWeights k * teno5Delta cT (teno5Chi C q ε φ i) k) /
    ∑ l : Fin 3, teno5IdealWeights l * teno5Delta cT (teno5Chi C q ε φ i) l

theorem teno5Weights_def (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    teno5Weights C q cT ε φ i k =
      (teno5IdealWeights k * teno5Delta cT (teno5Chi C q ε φ i) k) /
        ∑ l : Fin 3, teno5IdealWeights l * teno5Delta cT (teno5Chi C q ε φ i) l := rfl

theorem sum_teno5Weights_eq_one {C : ℝ} (hC : 0 < C) (q : ℕ) {cT : ℝ} (hcT : cT ≤ 1 / 3)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : ℤ → ℝ) (i : ℤ) :
    ∑ k : Fin 3, teno5Weights C q cT ε φ i k = 1 := by
  obtain ⟨k₀, hk₀⟩ :=
    exists_ge_inv_card_of_sum_eq_one (by decide : 0 < 3) (sum_teno5Chi_eq_one hC q hε φ i)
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
noncomputable def teno5Recon (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ k : Fin 3, teno5Weights C q cT ε φ i k * teno5StencilRecon φ i k

theorem teno5Recon_def (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    teno5Recon C q cT ε φ i =
      ∑ k : Fin 3, teno5Weights C q cT ε φ i k * teno5StencilRecon φ i k := rfl

/-- Standard TENO5 interface reconstruction with $C = 1$ and $q = 6$. -/
noncomputable def teno5DefaultRecon (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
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
  simp_rw [hst, ← Finset.sum_mul, sum_teno5Weights_eq_one hC q hcT hε.le (fun _ ↦ v) j, one_mul]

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
    (a : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    teno5Weights C q cT 0 (fun j ↦ s * φ j + a) i = teno5Weights C q cT 0 φ i := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hgam : teno5Gamma C q 0 (fun j ↦ s * φ j + a) i = teno5Gamma C q 0 φ i := by
    ext k
    rw [teno5Gamma_def, teno5Gamma_def, add_zero, add_zero, teno5Tau_affine,
      teno5Smoothness_affine, mul_div_mul_left _ _ hs2]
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

private lemma teno5Recon_shift (C : ℝ) (q : ℕ) (cT ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    teno5Recon C q cT ε (fun j ↦ φ (j - i)) i = teno5Recon C q cT ε φ 0 := by
  have hst : teno5StencilRecon (fun j ↦ φ (j - i)) i = teno5StencilRecon φ 0 := by
    ext k
    cases k using forall_fin3
    · simp
    · simp
    · simp
  have hsm : teno5Smoothness (fun j ↦ φ (j - i)) i = teno5Smoothness φ 0 := by
    ext k
    cases k using forall_fin3
    · simp
    · simp
    · simp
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

/-- Unnormalized scale-and-shift relation for `teno5Recon` at `ε = 0` across any three-value
isolated discontinuity profile `isolatedDiscontinuityProfile a m b i` with `a ≠ b`. -/
theorem teno5Recon_isolatedDiscontinuityProfile_zero_eps {C : ℝ} (hC : 0 < C) (q : ℕ)
    {cT : ℝ} (hcT : cT ≤ 1 / 3) {a b : ℝ} (hab : a ≠ b) (m : ℝ) (i : ℤ) :
    teno5Recon C q cT 0 (isolatedDiscontinuityProfile a m b i) i =
      a + (b - a) *
        teno5Recon C q cT 0 (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0 := by
  set t : ℝ := (m - a) / (b - a)
  set ψ : ℤ → ℝ := fun j ↦ isolatedDiscontinuityProfile 0 t 1 0 (j - i)
  have hprof : isolatedDiscontinuityProfile a m b i = fun j ↦ (b - a) * ψ j + a :=
    funext fun j ↦ isolatedDiscontinuityProfile_eq_affine hab m i j
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [hprof, teno5Recon_def]
  simp_rw [teno5Weights_affine_zero_eps C q cT hba a ψ i, teno5StencilRecon_affine]
  have hsum :
      ∑ k : Fin 3, teno5Weights C q cT 0 ψ i k * ((b - a) * teno5StencilRecon ψ i k + a) =
        (b - a) * (∑ k : Fin 3, teno5Weights C q cT 0 ψ i k * teno5StencilRecon ψ i k) +
          (∑ k : Fin 3, teno5Weights C q cT 0 ψ i k) * a := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  rw [hsum, sum_teno5Weights_eq_one hC q hcT le_rfl ψ i, one_mul, ← teno5Recon_def,
    teno5Recon_shift]
  ring

/-- Scale independence of TENO5 at $\varepsilon = 0$: on `isolatedDiscontinuityProfile a m b i`
with `a ≠ b`, the normalised reconstructed interface variable depends only on the normalised cell
average $t = (m - a) / (b - a)$. -/
theorem teno5_scale_independent {C : ℝ} (hC : 0 < C) (q : ℕ) {cT : ℝ} (hcT : cT ≤ 1 / 3)
    {a b : ℝ} (hab : a ≠ b) (m : ℝ) (i : ℤ) :
    normalisedInterfaceVal (isolatedDiscontinuityProfile a m b i)
        (teno5Recon C q cT 0 (isolatedDiscontinuityProfile a m b i) i) i =
      normalisedInterfaceVal (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0)
        (teno5Recon C q cT 0 (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0) 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [teno5Recon_isolatedDiscontinuityProfile_zero_eps hC q hcT hab m i,
    normalisedInterfaceVal_def, normalisedInterfaceVal_def,
    isolatedDiscontinuityProfile_of_le a m b le_rfl,
    isolatedDiscontinuityProfile_of_ge a m b le_rfl,
    isolatedDiscontinuityProfile_of_le 0 ((m - a) / (b - a)) 1 le_rfl,
    isolatedDiscontinuityProfile_of_ge 0 ((m - a) / (b - a)) 1 le_rfl]
  field_simp [hba]
  ring

end TENO5Definition

/-! ### 2. Canonical TENO5 NVD Function and Exact Closed-Form Branches -/

section TENO5NVD

/-- Smoothness indicators $IS_0(t), IS_1(t), IS_2(t)$ on the canonical isolated discontinuity
profile `(0, t, 1)` at cell `0`. -/
noncomputable def teno5NVDSmoothness (t : ℝ) : Fin 3 → ℝ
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
noncomputable def teno5NVDTau (t : ℝ) : ℝ :=
  (10 / 3 : ℝ) * |2 * t - 1|

theorem teno5NVDTau_def (t : ℝ) :
    teno5NVDTau t = (10 / 3 : ℝ) * |2 * t - 1| := rfl

theorem teno5NVDTau_nonneg (t : ℝ) : 0 ≤ teno5NVDTau t := by
  rw [teno5NVDTau_def]
  positivity

/-- Unnormalized scale-separation weight $\gamma_k(t) = (1 + \tau_5(t) / IS_k(t))^6$ on
`(0, t, 1)`. -/
noncomputable def teno5NVDGamma (t : ℝ) (k : Fin 3) : ℝ :=
  (1 + teno5NVDTau t / teno5NVDSmoothness t k) ^ 6

theorem teno5NVDGamma_def (t : ℝ) (k : Fin 3) :
    teno5NVDGamma t k = (1 + teno5NVDTau t / teno5NVDSmoothness t k) ^ 6 := rfl

theorem teno5NVDGamma_pos (t : ℝ) (k : Fin 3) : 0 < teno5NVDGamma t k := by
  rw [teno5NVDGamma_def]
  have hsm_nonneg : 0 ≤ teno5NVDSmoothness t k := by
    cases k using forall_fin3
    · rw [teno5NVDSmoothness_zero]; positivity
    · rw [teno5NVDSmoothness_one]; positivity
    · rw [teno5NVDSmoothness_two]; positivity
  have hdiv : 0 ≤ teno5NVDTau t / teno5NVDSmoothness t k :=
    div_nonneg (teno5NVDTau_nonneg t) hsm_nonneg
  exact pow_pos (by linarith) 6

/-- Normalized TENO5 indicator $\chi_k(t) = \gamma_k(t) / \sum_{\ell=0}^2 \gamma_\ell(t)$ on
`(0, t, 1)`. -/
noncomputable def teno5NVDChi (t : ℝ) (k : Fin 3) : ℝ :=
  teno5NVDGamma t k / ∑ l : Fin 3, teno5NVDGamma t l

theorem teno5NVDChi_def (t : ℝ) (k : Fin 3) :
    teno5NVDChi t k = teno5NVDGamma t k / ∑ l : Fin 3, teno5NVDGamma t l := rfl

/-- Binary TENO5 cut-off $\delta_k(C_T, t) \in \{0, 1\}$ on `(0, t, 1)`. -/
noncomputable def teno5NVDDelta (cT t : ℝ) (k : Fin 3) : ℝ :=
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
noncomputable def teno5NVDStencil (t : ℝ) : Fin 3 → ℝ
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
noncomputable def teno5NVD (cT t : ℝ) : ℝ :=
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

/-- Closed-form NVD branch on empty active stencil set `δ = (0, 0, 0)`. -/
theorem teno5NVD_eq_of_delta_000 {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 0) (h1 : teno5NVDDelta cT t 1 = 0)
    (h2 : teno5NVDDelta cT t 2 = 0) :
    teno5NVD cT t = 0 := by
  rw [teno5NVD_eq_of_deltas h0 h1 h2]
  ring

/-- `teno5NVD cT t` agrees identically with the normalised reconstructed interface variable of
`teno5Recon 1 6 cT 0` on the canonical step profile `isolatedDiscontinuityProfile 0 t 1 0`. -/
theorem teno5NVD_eq_normalisedInterfaceVal (cT t : ℝ) :
    teno5NVD cT t =
      normalisedInterfaceVal (isolatedDiscontinuityProfile 0 t 1 0)
        (teno5Recon 1 6 cT 0 (isolatedDiscontinuityProfile 0 t 1 0) 0) 0 := by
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

/-! ### 3. Evaluation of TENO5 with Cut-Off $C_T = 10^{-7}$ -/

section TENO5Cutoff1e7

private lemma teno5NVDDelta_eq_triple {cT t d0 d1 d2 : ℝ}
    (h0 : teno5NVDDelta cT t 0 = d0) (h1 : teno5NVDDelta cT t 1 = d1)
    (h2 : teno5NVDDelta cT t 2 = d2) :
    teno5NVDDelta cT t = ![d0, d1, d2] := by
  ext k
  fin_cases k <;> simp [h0, h1, h2]

private lemma teno5NVDChi_eval_eq (t : ℝ) (k : Fin 3) :
    teno5NVDChi t k =
      (1 + (10 / 3 : ℝ) * |2 * t - 1| / teno5NVDSmoothness t k) ^ 6 /
        ((1 + (10 / 3 : ℝ) * |2 * t - 1| / ((10 / 3 : ℝ) * t ^ 2)) ^ 6 +
         (1 + (10 / 3 : ℝ) * |2 * t - 1| / ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4)) ^ 6 +
         (1 + (10 / 3 : ℝ) * |2 * t - 1| / ((10 / 3 : ℝ) * (1 - t) ^ 2)) ^ 6) := by
  rw [teno5NVDChi_def, Fin.sum_univ_three]
  simp only [teno5NVDGamma_def, teno5NVDTau_def, teno5NVDSmoothness_zero,
    teno5NVDSmoothness_one, teno5NVDSmoothness_two]

private lemma teno5Smoothness_eq_of_vals {φ : ℤ → ℝ} {i : ℤ} {vm2 vm1 v0 v1 v2 : ℝ}
    (hm2 : φ (i - 2) = vm2) (hm1 : φ (i - 1) = vm1) (h0 : φ i = v0)
    (h1 : φ (i + 1) = v1) (h2 : φ (i + 2) = v2) :
    teno5Smoothness φ i 0 =
      (13 / 12 : ℝ) * (vm2 - 2 * vm1 + v0) ^ 2 + (1 / 4 : ℝ) * (vm2 - 4 * vm1 + 3 * v0) ^ 2 ∧
    teno5Smoothness φ i 1 =
      (13 / 12 : ℝ) * (vm1 - 2 * v0 + v1) ^ 2 + (1 / 4 : ℝ) * (vm1 - v1) ^ 2 ∧
    teno5Smoothness φ i 2 =
      (13 / 12 : ℝ) * (v0 - 2 * v1 + v2) ^ 2 + (1 / 4 : ℝ) * (3 * v0 - 4 * v1 + v2) ^ 2 :=
  ⟨by rw [teno5Smoothness_zero, hm2, hm1, h0],
   by rw [teno5Smoothness_one, hm1, h0, h1],
   by rw [teno5Smoothness_two, h0, h1, h2]⟩

private lemma teno5StencilRecon_eq_of_vals {φ : ℤ → ℝ} {i : ℤ} {vm2 vm1 v0 v1 v2 : ℝ}
    (hm2 : φ (i - 2) = vm2) (hm1 : φ (i - 1) = vm1) (h0 : φ i = v0)
    (h1 : φ (i + 1) = v1) (h2 : φ (i + 2) = v2) :
    teno5StencilRecon φ i 0 = (1 / 3 : ℝ) * vm2 - (7 / 6 : ℝ) * vm1 + (11 / 6 : ℝ) * v0 ∧
    teno5StencilRecon φ i 1 = -(1 / 6 : ℝ) * vm1 + (5 / 6 : ℝ) * v0 + (1 / 3 : ℝ) * v1 ∧
    teno5StencilRecon φ i 2 = (1 / 3 : ℝ) * v0 + (5 / 6 : ℝ) * v1 - (1 / 6 : ℝ) * v2 :=
  ⟨by rw [teno5StencilRecon_zero, hm2, hm1, h0],
   by rw [teno5StencilRecon_one, hm1, h0, h1],
   by rw [teno5StencilRecon_two, h0, h1, h2]⟩

private lemma teno5Chi_eval_of_sm {C : ℝ} {q : ℕ} {ε : ℝ} {φ : ℤ → ℝ} {i : ℤ}
    {s0 s1 s2 : ℝ} (h0 : teno5Smoothness φ i 0 = s0) (h1 : teno5Smoothness φ i 1 = s1)
    (h2 : teno5Smoothness φ i 2 = s2) (k : Fin 3) :
    teno5Chi C q ε φ i k =
      (C + |s0 - s2| / (teno5Smoothness φ i k + ε)) ^ q /
        ((C + |s0 - s2| / (s0 + ε)) ^ q + (C + |s0 - s2| / (s1 + ε)) ^ q +
         (C + |s0 - s2| / (s2 + ε)) ^ q) := by
  rw [teno5Chi_def, Fin.sum_univ_three]
  simp only [teno5Gamma_def, teno5Tau_def, h0, h1, h2]

private lemma teno5Recon_eq_of_deltas {C : ℝ} {q : ℕ} {cT ε : ℝ} {φ : ℤ → ℝ} {i : ℤ}
    {d0 d1 d2 : ℝ}
    (h0 : teno5Delta cT (teno5Chi C q ε φ i) 0 = d0)
    (h1 : teno5Delta cT (teno5Chi C q ε φ i) 1 = d1)
    (h2 : teno5Delta cT (teno5Chi C q ε φ i) 2 = d2) :
    teno5Recon C q cT ε φ i =
      ((1 / 10 : ℝ) * d0 * teno5StencilRecon φ i 0 +
        (6 / 10 : ℝ) * d1 * teno5StencilRecon φ i 1 +
        (3 / 10 : ℝ) * d2 * teno5StencilRecon φ i 2) /
        ((1 / 10 : ℝ) * d0 + (6 / 10 : ℝ) * d1 + (3 / 10 : ℝ) * d2) := by
  rw [teno5Recon_def, Fin.sum_univ_three]
  simp only [teno5Weights_def, Fin.sum_univ_three, h0, h1, h2, teno5IdealWeights_zero,
    teno5IdealWeights_one, teno5IdealWeights_two]
  ring

/-- At $C_T = 10^{-7}$ and $\tilde{\phi}_i = 21/25$, all three TENO5 stencils remain active
(`δ = (1, 1, 1)`) and $\mathrm{teno5NVD}(10^{-7}, 21/25) = 1058/1000 > 1$, violating the NVD
upper bound $\tilde{\phi}_{i+1/2} \le 1$. -/
theorem teno5_ct7_violates_top :
    teno5NVDDelta (1 / 10 ^ 7) (21 / 25) = ![1, 1, 1] ∧
      teno5NVD (1 / 10 ^ 7) (21 / 25) = 1058 / 1000 ∧
      1 < teno5NVD (1 / 10 ^ 7) (21 / 25) := by
  have hd0 : teno5NVDDelta (1 / 10 ^ 7) (21 / 25) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd1 : teno5NVDDelta (1 / 10 ^ 7) (21 / 25) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd2 : teno5NVDDelta (1 / 10 ^ 7) (21 / 25) 2 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd : teno5NVD (1 / 10 ^ 7) (21 / 25) = 1058 / 1000 := by
    rw [teno5NVD_eq_of_delta_111 hd0 hd1 hd2]
    norm_num
  refine ⟨teno5NVDDelta_eq_triple hd0 hd1 hd2, hnvd, ?_⟩
  rw [hnvd]
  norm_num

private lemma teno5Gamma_lt_64_of_tau_eq {φ : ℤ → ℝ} {i : ℤ} {k : Fin 3}
    (htau : teno5Tau φ i = teno5Smoothness φ i k) :
    teno5Gamma 1 6 (1 / 10 ^ 6) φ i k < 64 := by
  rw [teno5Gamma_def, htau]
  have hnonneg := teno5Smoothness_nonneg φ i k
  have hdiv : teno5Smoothness φ i k / (teno5Smoothness φ i k + 1 / 10 ^ 6) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  calc (1 + teno5Smoothness φ i k / (teno5Smoothness φ i k + 1 / 10 ^ 6)) ^ 6
      < (1 + 1 : ℝ) ^ 6 := pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    _ = 64 := by norm_num

private lemma teno5Chi_lt_of_bound {φ : ℤ → ℝ} {i : ℤ} {k : Fin 3} {num den cT : ℝ}
    (hnum : teno5Gamma 1 6 (1 / 10 ^ 6) φ i k < num) (hnum_pos : 0 < num)
    (hden : den < ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ i l) (hden_pos : 0 < den)
    (hfrac : num / den < cT) :
    teno5Chi 1 6 (1 / 10 ^ 6) φ i k < cT := by
  rw [teno5Chi_def]
  calc teno5Gamma 1 6 (1 / 10 ^ 6) φ i k / ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ i l
      < num / ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ i l :=
        div_lt_div_of_pos_right hnum (lt_trans hden_pos hden)
    _ < num / den := div_lt_div_of_pos_left hnum_pos hden_pos hden
    _ < cT := hfrac

private lemma teno5Recon_one_two_of_vals {φ : ℤ → ℝ} {t cT : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 22 / 25)
    (hcT0 : 1 / 10 ^ 7 ≤ cT) (hcT1 : cT ≤ 1 / 3) (hm1 : φ (-1) = 0) (h0 : φ 0 = t)
    (h1 : φ 1 = 1) (h2 : φ 2 = 1) (h3 : φ 3 = 1) (h4 : φ 4 = 1) :
    teno5Recon 1 6 cT (1 / 10 ^ 6) φ 1 = 1 ∧ teno5Recon 1 6 cT (1 / 10 ^ 6) φ 2 = 1 := by
  obtain ⟨h1_sm0, h1_sm1, h1_sm2⟩ :=
    teno5Smoothness_eq_of_vals (i := 1) hm1 h0 h1 h2 h3
  have h1_sm2' : teno5Smoothness φ 1 2 = 0 := by rw [h1_sm2]; norm_num
  have h1_tau : teno5Tau φ 1 = teno5Smoothness φ 1 0 := by
    rw [teno5Tau_def, h1_sm2', sub_zero, abs_of_nonneg (teno5Smoothness_nonneg φ 1 0)]
  have h1_gam0_pos : 0 < teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 0 :=
    teno5Gamma_pos zero_lt_one 6 (by norm_num) φ 1 0
  have h1_gam1_pos : 0 < teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 1 :=
    teno5Gamma_pos zero_lt_one 6 (by norm_num) φ 1 1
  have h1_sm0_ge : (1 / 8 : ℝ) ≤ teno5Smoothness φ 1 0 := by
    rw [h1_sm0]; nlinarith [sq_nonneg (50 * t - 31 : ℝ)]
  have h1_gam2_gt : (125001 : ℝ) ^ 6 ≤ teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 2 := by
    rw [teno5Gamma_def, h1_tau, h1_sm2', zero_add]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have h1_sum_gt : (125001 : ℝ) ^ 6 < ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 l := by
    rw [Fin.sum_univ_three]
    linarith only [h1_gam0_pos, h1_gam1_pos, h1_gam2_gt]
  have h1_chi0 : teno5Chi 1 6 (1 / 10 ^ 6) φ 1 0 < cT :=
    teno5Chi_lt_of_bound (teno5Gamma_lt_64_of_tau_eq h1_tau) (by norm_num) h1_sum_gt
      (by positivity) (lt_of_lt_of_le (by norm_num) hcT0)
  have h1_chi1 : teno5Chi 1 6 (1 / 10 ^ 6) φ 1 1 < cT := by
    have hsm0_nonneg := teno5Smoothness_nonneg φ 1 0
    have hsm1_nonneg := teno5Smoothness_nonneg φ 1 1
    have hsm0_le : teno5Smoothness φ 1 0 ≤ 12 := by rw [h1_sm0]; nlinarith
    have hsm1_ge : (12 / 625 : ℝ) ≤ teno5Smoothness φ 1 1 := by rw [h1_sm1]; nlinarith
    have hgam1_lt : teno5Gamma 1 6 (1 / 10 ^ 6) φ 1 1 < 626 ^ 6 := by
      rw [teno5Gamma_def, h1_tau]
      have hdiv : teno5Smoothness φ 1 0 / (teno5Smoothness φ 1 1 + 1 / 10 ^ 6) < 625 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hnonneg :
          0 ≤ 1 + teno5Smoothness φ 1 0 / (teno5Smoothness φ 1 1 + 1 / 10 ^ 6) := by
        linarith [div_nonneg hsm0_nonneg (by linarith : 0 ≤ teno5Smoothness φ 1 1 + 1 / 10 ^ 6)]
      exact pow_lt_pow_left₀ (by linarith) hnonneg (by decide)
    exact teno5Chi_lt_of_bound hgam1_lt (by positivity) h1_sum_gt (by positivity)
      (lt_of_lt_of_le (by norm_num) hcT0)
  have h1_chi2 : cT ≤ teno5Chi 1 6 (1 / 10 ^ 6) φ 1 2 := by
    have hsum1 : ∑ k : Fin 3, teno5Chi 1 6 (1 / 10 ^ 6) φ 1 k = 1 :=
      sum_teno5Chi_eq_one zero_lt_one 6 (by norm_num) φ 1
    rw [Fin.sum_univ_three] at hsum1
    linarith only [hsum1, h1_chi0, h1_chi1, hcT1]
  obtain ⟨_, _, h1_st2⟩ := teno5StencilRecon_eq_of_vals (i := 1) hm1 h0 h1 h2 h3
  have hR1 : teno5Recon 1 6 cT (1 / 10 ^ 6) φ 1 = 1 := by
    rw [teno5Recon_eq_of_deltas (teno5Delta_eq_zero_iff.mpr h1_chi0)
      (teno5Delta_eq_zero_iff.mpr h1_chi1) (teno5Delta_eq_one_iff.mpr h1_chi2), h1_st2]
    ring
  obtain ⟨h2_sm0, h2_sm1, h2_sm2⟩ :=
    teno5Smoothness_eq_of_vals (i := 2) h0 h1 h2 h3 h4
  have h2_sm1' : teno5Smoothness φ 2 1 = 0 := by rw [h2_sm1]; norm_num
  have h2_sm2' : teno5Smoothness φ 2 2 = 0 := by rw [h2_sm2]; norm_num
  have h2_gam_eq : teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 1 = teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 2 := by
    rw [teno5Gamma_def, teno5Gamma_def, h2_sm1', h2_sm2']
  have h2_chi_eq : teno5Chi 1 6 (1 / 10 ^ 6) φ 2 1 = teno5Chi 1 6 (1 / 10 ^ 6) φ 2 2 := by
    rw [teno5Chi_def, teno5Chi_def, h2_gam_eq]
  have h2_tau : teno5Tau φ 2 = teno5Smoothness φ 2 0 := by
    rw [teno5Tau_def, h2_sm2', sub_zero, abs_of_nonneg (teno5Smoothness_nonneg φ 2 0)]
  have h2_gam0_pos : 0 < teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 0 :=
    teno5Gamma_pos zero_lt_one 6 (by norm_num) φ 2 0
  have h2_sum_gt : (19201 : ℝ) ^ 6 < ∑ l : Fin 3, teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 l := by
    have h2_gam2_gt : (19201 : ℝ) ^ 6 ≤ teno5Gamma 1 6 (1 / 10 ^ 6) φ 2 2 := by
      rw [teno5Gamma_def, h2_tau, h2_sm2', zero_add]
      have hsm0_ge : (12 / 625 : ℝ) ≤ teno5Smoothness φ 2 0 := by rw [h2_sm0]; nlinarith
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 6
    rw [Fin.sum_univ_three, h2_gam_eq]
    linarith only [h2_gam0_pos, h2_gam2_gt]
  have h2_chi0 : teno5Chi 1 6 (1 / 10 ^ 6) φ 2 0 < cT :=
    teno5Chi_lt_of_bound (teno5Gamma_lt_64_of_tau_eq h2_tau) (by norm_num) h2_sum_gt
      (by positivity) (lt_of_lt_of_le (by norm_num) hcT0)
  have h2_chi2 : cT ≤ teno5Chi 1 6 (1 / 10 ^ 6) φ 2 2 := by
    have hsum2 : ∑ k : Fin 3, teno5Chi 1 6 (1 / 10 ^ 6) φ 2 k = 1 :=
      sum_teno5Chi_eq_one zero_lt_one 6 (by norm_num) φ 2
    rw [Fin.sum_univ_three, h2_chi_eq] at hsum2
    linarith only [hsum2, h2_chi0, hcT1]
  obtain ⟨_, h2_st1, h2_st2⟩ := teno5StencilRecon_eq_of_vals (i := 2) h0 h1 h2 h3 h4
  have hR2 : teno5Recon 1 6 cT (1 / 10 ^ 6) φ 2 = 1 := by
    rw [teno5Recon_eq_of_deltas (teno5Delta_eq_zero_iff.mpr h2_chi0)
      (teno5Delta_eq_one_iff.mpr (h2_chi_eq ▸ h2_chi2))
      (teno5Delta_eq_one_iff.mpr h2_chi2), h2_st1, h2_st2]
    ring
  exact ⟨hR1, hR2⟩

private lemma teno5_overshoot_step_of_isolated {cT t r0 : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 22 / 25)
    (hcT0 : 1 / 10 ^ 7 ≤ cT) (hcT1 : cT ≤ 1 / 3)
    (hR0 : teno5Recon 1 6 cT (1 / 10 ^ 6) (isolatedDiscontinuityProfile 0 t 1 0) 0 = r0)
    (c : ℝ) :
    advectionSchemeStep c (teno5Recon 1 6 cT (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 t 1 0) 1 = 1 + (r0 - 1) * c ∧
      advectionSchemeStep c (teno5Recon 1 6 cT (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 t 1 0) 2 = 1 := by
  obtain ⟨hR1, hR2⟩ := teno5Recon_one_two_of_vals ht0 ht1 hcT0 hcT1
    (isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl)
    (isolatedDiscontinuityProfile_self 0 t 1 0)
    (isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl)
    (isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide))
    (isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide))
    (isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide))
  have h1 : isolatedDiscontinuityProfile 0 t 1 0 1 = 1 :=
    isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl
  have h2 : isolatedDiscontinuityProfile 0 t 1 0 2 = 1 :=
    isolatedDiscontinuityProfile_of_ge 0 t 1 (by decide)
  have h11 : (1 : ℤ) - 1 = 0 := by omega
  have h21 : (2 : ℤ) - 1 = 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [advectionSchemeStep_def, advectionStep_def, h1, h11, hR1, hR0]; ring
  · rw [advectionSchemeStep_def, advectionStep_def, h2, h21, hR2, hR1]; ring

/-- Exact updated cell values at cells `1` and `2` for TENO5 with $C_T = 10^{-7}$ and
$\varepsilon = 10^{-6}$ on `isolatedDiscontinuityProfile 0 (21 / 25) 1 0`. -/
theorem teno5_ct7_discrete_overshoot_step (c : ℝ) :
    advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 1 = 1 + (29 / 500) * c ∧
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 2 = 1 := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (21 / 25) 1 0
  have hm2 : φ (-2) = 0 := isolatedDiscontinuityProfile_of_le 0 (21 / 25) 1 (by decide)
  have hm1 : φ (-1) = 0 := isolatedDiscontinuityProfile_of_le 0 (21 / 25) 1 le_rfl
  have h0 : φ 0 = 21 / 25 := isolatedDiscontinuityProfile_self 0 (21 / 25) 1 0
  have h1 : φ 1 = 1 := isolatedDiscontinuityProfile_of_ge 0 (21 / 25) 1 le_rfl
  have h2 : φ 2 = 1 := isolatedDiscontinuityProfile_of_ge 0 (21 / 25) 1 (by decide)
  obtain ⟨hsm0, hsm1, hsm2⟩ := teno5Smoothness_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hd0 : teno5Delta (1 / 10 ^ 7) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm0]; norm_num)
  have hd1 : teno5Delta (1 / 10 ^ 7) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 1 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm1]; norm_num)
  have hd2 : teno5Delta (1 / 10 ^ 7) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 2 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm2]; norm_num)
  obtain ⟨hst0, hst1, hst2⟩ := teno5StencilRecon_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hR0 : teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6) φ 0 = 529 / 500 := by
    rw [teno5Recon_eq_of_deltas hd0 hd1 hd2, hst0, hst1, hst2]
    norm_num
  have hstep := teno5_overshoot_step_of_isolated
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0 c
  have hcoeff : ((529 / 500 : ℝ) - 1) = 29 / 500 := by norm_num
  rwa [hcoeff] at hstep

/-- For every Courant number $c \in (0, 1)$, TENO5 with $C_T = 10^{-7}$ and $\varepsilon = 10^{-6}$
violates the convection boundedness criterion across `isolatedDiscontinuityProfile 0 (21 / 25) 1 0`
because cell `1` overshoots cell `2`. -/
theorem teno5_ct7_discrete_overshoot_all_cfl {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)
        (advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)) 0 := by
  intro hcb
  obtain ⟨hstep1, hstep2⟩ := teno5_ct7_discrete_overshoot_step c
  have hle :
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 1 ≤
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (21 / 25) 1 0) 2 := by
    simpa using hcb.2.2.2.1
  rw [hstep1, hstep2] at hle
  linarith [hc.1]

/-- Concrete witness at $c = 1/10$: reducing the Courant number to $0.1$ does not eliminate the
overshoot for TENO5 with $C_T = 10^{-7}$. -/
theorem teno5_ct7_discrete_overshoot_cfl01 :
    ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)
        (advectionSchemeStep (1 / 10) (teno5Recon 1 6 (1 / 10 ^ 7) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (21 / 25) 1 0)) 0 :=
  teno5_ct7_discrete_overshoot_all_cfl (by constructor <;> norm_num)

/-- At $\tilde{\phi}_i = 3/25$ and $c = 3/10$, TENO5 with $C_T = 10^{-7}$ activates
$\delta = (1, 1, 0)$ and violates $\tilde{\phi}_{i+1/2} \le \frac{1}{c}\tilde{\phi}_i$
($141/350 > 2/5$), whereas $C_T = 10^{-5}$ activates $\delta = (1, 0, 0)$ and satisfies
$11/50 \le 2/5$. -/
theorem teno5_ct7_stricter_cfl_than_ct5 :
    teno5NVDDelta (1 / 10 ^ 7) (3 / 25) = ![1, 1, 0] ∧
      teno5NVD (1 / 10 ^ 7) (3 / 25) = 141 / 350 ∧
      (1 / (3 / 10 : ℝ)) * (3 / 25) < teno5NVD (1 / 10 ^ 7) (3 / 25) ∧
      teno5NVDDelta (1 / 10 ^ 5) (3 / 25) = ![1, 0, 0] ∧
      teno5NVD (1 / 10 ^ 5) (3 / 25) = 11 / 50 ∧
      teno5NVD (1 / 10 ^ 5) (3 / 25) ≤ (1 / (3 / 10 : ℝ)) * (3 / 25) := by
  have hd7_0 : teno5NVDDelta (1 / 10 ^ 7) (3 / 25) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd7_1 : teno5NVDDelta (1 / 10 ^ 7) (3 / 25) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd7_2 : teno5NVDDelta (1 / 10 ^ 7) (3 / 25) 2 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd5_0 : teno5NVDDelta (1 / 10 ^ 5) (3 / 25) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd5_1 : teno5NVDDelta (1 / 10 ^ 5) (3 / 25) 1 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd5_2 : teno5NVDDelta (1 / 10 ^ 5) (3 / 25) 2 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd7 : teno5NVD (1 / 10 ^ 7) (3 / 25) = 141 / 350 := by
    rw [teno5NVD_eq_of_delta_110 hd7_0 hd7_1 hd7_2]; norm_num
  have hnvd5 : teno5NVD (1 / 10 ^ 5) (3 / 25) = 11 / 50 := by
    rw [teno5NVD_eq_of_delta_100 hd5_0 hd5_1 hd5_2]; norm_num
  refine ⟨teno5NVDDelta_eq_triple hd7_0 hd7_1 hd7_2, hnvd7, ?_,
    teno5NVDDelta_eq_triple hd5_0 hd5_1 hd5_2, hnvd5, ?_⟩
  · rw [hnvd7]; norm_num
  · rw [hnvd5]; norm_num

end TENO5Cutoff1e7

/-! ### 4. Counterexamples and Repaired Cut-Off Bound for $C_T = 10^{-5}$ -/

section TENO5Cutoff1e5AndRepair

/-- NVD counterexample to $\mathrm{CFL} = 0.5$ convection boundedness for TENO5 with
$C_T = 10^{-5}$: at $\tilde{\phi}_i = 1/5$, $\delta = (1, 1, 0)$ and
$\mathrm{teno5NVD}(10^{-5}, 1/5) = 101/210 > 2/5$. -/
theorem teno5_ct5_cfl05_nvd :
    teno5NVDDelta (1 / 10 ^ 5) (1 / 5) = ![1, 1, 0] ∧
      teno5NVD (1 / 10 ^ 5) (1 / 5) = 101 / 210 ∧
      (1 / (1 / 2 : ℝ)) * (1 / 5) < teno5NVD (1 / 10 ^ 5) (1 / 5) := by
  have hd0 : teno5NVDDelta (1 / 10 ^ 5) (1 / 5) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd1 : teno5NVDDelta (1 / 10 ^ 5) (1 / 5) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd2 : teno5NVDDelta (1 / 10 ^ 5) (1 / 5) 2 = 0 :=
    teno5NVDDelta_eq_zero_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd : teno5NVD (1 / 10 ^ 5) (1 / 5) = 101 / 210 := by
    rw [teno5NVD_eq_of_delta_110 hd0 hd1 hd2]; norm_num
  refine ⟨teno5NVDDelta_eq_triple hd0 hd1 hd2, hnvd, ?_⟩
  rw [hnvd]; norm_num

/-- Discrete counterexample disproving convection boundedness of TENO5 with $C_T = 10^{-5}$ at
$\mathrm{CFL} = 0.5$: on `isolatedDiscontinuityProfile 0 (1 / 5) 1 0` with $\varepsilon = 10^{-6}$,
the updated value at cell `0` is $-17/420 < 0$. -/
theorem teno5_ct5_violates_cfl05 :
    advectionSchemeStep (1 / 2) (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (1 / 5) 1 0) 0 = -(17 / 420) ∧
      advectionSchemeStep (1 / 2) (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (1 / 5) 1 0) 0 < 0 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 5) 1 0)
        (advectionSchemeStep (1 / 2) (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (1 / 5) 1 0)) 0 := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (1 / 5) 1 0
  set R : (ℤ → ℝ) → ℤ → ℝ := teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)
  have hm3 : φ (-3) = 0 := isolatedDiscontinuityProfile_of_le 0 (1 / 5) 1 (by decide)
  have hm2 : φ (-2) = 0 := isolatedDiscontinuityProfile_of_le 0 (1 / 5) 1 (by decide)
  have hm1 : φ (-1) = 0 := isolatedDiscontinuityProfile_of_le 0 (1 / 5) 1 le_rfl
  have h0 : φ 0 = 1 / 5 := isolatedDiscontinuityProfile_self 0 (1 / 5) 1 0
  have h1 : φ 1 = 1 := isolatedDiscontinuityProfile_of_ge 0 (1 / 5) 1 le_rfl
  have h2 : φ 2 = 1 := isolatedDiscontinuityProfile_of_ge 0 (1 / 5) 1 (by decide)
  obtain ⟨hm1_sm0, hm1_sm1, hm1_sm2⟩ := teno5Smoothness_eq_of_vals (i := -1) hm3 hm2 hm1 h0 h1
  have hm1_d0 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ (-1)) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr
      (by rw [teno5Chi_eval_of_sm hm1_sm0 hm1_sm1 hm1_sm2, hm1_sm0]; norm_num)
  have hm1_d1 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ (-1)) 1 = 0 :=
    teno5Delta_eq_zero_iff.mpr
      (by rw [teno5Chi_eval_of_sm hm1_sm0 hm1_sm1 hm1_sm2, hm1_sm1]; norm_num)
  have hm1_d2 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ (-1)) 2 = 0 :=
    teno5Delta_eq_zero_iff.mpr
      (by rw [teno5Chi_eval_of_sm hm1_sm0 hm1_sm1 hm1_sm2, hm1_sm2]; norm_num)
  obtain ⟨hm1_st0, _, _⟩ := teno5StencilRecon_eq_of_vals (i := -1) hm3 hm2 hm1 h0 h1
  have hRm1 : R φ (-1) = 0 := by
    change teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6) φ (-1) = 0
    rw [teno5Recon_eq_of_deltas hm1_d0 hm1_d1 hm1_d2, hm1_st0]; ring
  obtain ⟨h0_sm0, h0_sm1, h0_sm2⟩ := teno5Smoothness_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have h0_d0 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm h0_sm0 h0_sm1 h0_sm2, h0_sm0]; norm_num)
  have h0_d1 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 1 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm h0_sm0 h0_sm1 h0_sm2, h0_sm1]; norm_num)
  have h0_d2 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 2 = 0 :=
    teno5Delta_eq_zero_iff.mpr (by rw [teno5Chi_eval_of_sm h0_sm0 h0_sm1 h0_sm2, h0_sm2]; norm_num)
  obtain ⟨h0_st0, h0_st1, _⟩ := teno5StencilRecon_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hR0 : R φ 0 = 101 / 210 := by
    change teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6) φ 0 = 101 / 210
    rw [teno5Recon_eq_of_deltas h0_d0 h0_d1 h0_d2, h0_st0, h0_st1]; norm_num
  have h01 : (0 : ℤ) - 1 = -1 := by omega
  have hstep0 : advectionSchemeStep (1 / 2) R φ 0 = -(17 / 420) := by
    rw [advectionSchemeStep_def, advectionStep_def, h0, h01, hR0, hRm1]; norm_num
  have hneg : advectionSchemeStep (1 / 2) R φ 0 < 0 := by rw [hstep0]; norm_num
  refine ⟨hstep0, hneg, fun hcb ↦ ?_⟩
  have hle : advectionSchemeStep (1 / 2) R φ (-1) ≤ advectionSchemeStep (1 / 2) R φ 0 := by
    simpa using hcb.2.1
  have hleft : advectionSchemeStep (1 / 2) R φ (-1) = 0 := by
    have h1 := hcb.left_eq (by decide : (-1 : ℤ) ≤ 0 - 1)
    have hidx : (0 : ℤ) - 2 = -2 := by omega
    rwa [hidx, hm2] at h1
  linarith

/-- NVD counterexample showing that TENO5 with $C_T = 10^{-5}$ violates
$\tilde{\phi}_{i+1/2} \le 1$: at $\tilde{\phi}_i = 39/50$, $\delta = (1, 1, 1)$ and
$\mathrm{teno5NVD}(10^{-5}, 39/50) = 1011/1000 > 1$. -/
theorem teno5_ct5_top_nvd :
    teno5NVDDelta (1 / 10 ^ 5) (39 / 50) = ![1, 1, 1] ∧
      teno5NVD (1 / 10 ^ 5) (39 / 50) = 1011 / 1000 ∧
      1 < teno5NVD (1 / 10 ^ 5) (39 / 50) := by
  have hd0 : teno5NVDDelta (1 / 10 ^ 5) (39 / 50) 0 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd1 : teno5NVDDelta (1 / 10 ^ 5) (39 / 50) 1 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hd2 : teno5NVDDelta (1 / 10 ^ 5) (39 / 50) 2 = 1 :=
    teno5NVDDelta_eq_one_iff.mpr (by rw [teno5NVDChi_eval_eq]; simp; norm_num)
  have hnvd : teno5NVD (1 / 10 ^ 5) (39 / 50) = 1011 / 1000 := by
    rw [teno5NVD_eq_of_delta_111 hd0 hd1 hd2]; norm_num
  refine ⟨teno5NVDDelta_eq_triple hd0 hd1 hd2, hnvd, ?_⟩
  rw [hnvd]; norm_num

/-- Discrete overshoot counterexample showing that TENO5 with $C_T = 10^{-5}$ and
$\varepsilon = 10^{-6}$ violates convection boundedness on
`isolatedDiscontinuityProfile 0 (39 / 50) 1 0` for every Courant number $c \in (0, 1)$, with
updated value $1 + \frac{11}{1000}c > 1$ at cell `1`. -/
theorem teno5_ct5_violates_top {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (39 / 50) 1 0) 1 = 1 + (11 / 1000) * c ∧
      1 < advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (39 / 50) 1 0) 1 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (39 / 50) 1 0)
        (advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (39 / 50) 1 0)) 0 := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (39 / 50) 1 0
  have hm2 : φ (-2) = 0 := isolatedDiscontinuityProfile_of_le 0 (39 / 50) 1 (by decide)
  have hm1 : φ (-1) = 0 := isolatedDiscontinuityProfile_of_le 0 (39 / 50) 1 le_rfl
  have h0 : φ 0 = 39 / 50 := isolatedDiscontinuityProfile_self 0 (39 / 50) 1 0
  have h1 : φ 1 = 1 := isolatedDiscontinuityProfile_of_ge 0 (39 / 50) 1 le_rfl
  have h2 : φ 2 = 1 := isolatedDiscontinuityProfile_of_ge 0 (39 / 50) 1 (by decide)
  obtain ⟨hsm0, hsm1, hsm2⟩ := teno5Smoothness_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hd0 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 0 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm0]; norm_num)
  have hd1 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 1 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm1]; norm_num)
  have hd2 : teno5Delta (1 / 10 ^ 5) (teno5Chi 1 6 (1 / 10 ^ 6) φ 0) 2 = 1 :=
    teno5Delta_eq_one_iff.mpr (by rw [teno5Chi_eval_of_sm hsm0 hsm1 hsm2, hsm2]; norm_num)
  obtain ⟨hst0, hst1, hst2⟩ := teno5StencilRecon_eq_of_vals (i := 0) hm2 hm1 h0 h1 h2
  have hR0 : teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6) φ 0 = 1011 / 1000 := by
    rw [teno5Recon_eq_of_deltas hd0 hd1 hd2, hst0, hst1, hst2]; norm_num
  have hstep := teno5_overshoot_step_of_isolated
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0 c
  have hcoeff : ((1011 / 1000 : ℝ) - 1) = 11 / 1000 := by norm_num
  rw [hcoeff] at hstep
  obtain ⟨hstep1, hstep2⟩ := hstep
  have hgt : 1 < advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)) φ 1 := by
    rw [hstep1]; linarith [hc.1]
  refine ⟨hstep1, hgt, fun hcb ↦ ?_⟩
  have hle :
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)) φ 1 ≤
      advectionSchemeStep c (teno5Recon 1 6 (1 / 10 ^ 5) (1 / 10 ^ 6)) φ 2 := by
    simpa using hcb.2.2.2.1
  linarith

/-- Exact algebraic identity $1 + \tau_5(t) / IS_2(t) = t^2 / (1 - t)^2$ for $1/2 \le t < 1$. -/
theorem one_add_teno5NVDTau_div_smoothness2 {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    1 + teno5NVDTau t / teno5NVDSmoothness t 2 = t ^ 2 / (1 - t) ^ 2 := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
  rw [teno5NVDTau_def, teno5NVDSmoothness_two, habs]
  field_simp [h1t]
  ring

/-- Sharp upper bound on $\chi_0(t)$ for $t \in (36/47, 1)$:
$\chi_0(t) < 64 \left(\frac{1 - t}{t}\right)^{12} < 10^{-4}$. -/
theorem teno5NVDChi_zero_lt {t : ℝ} (ht : t ∈ Set.Ioo (36 / 47 : ℝ) 1) :
    teno5NVDChi t 0 < 64 * ((1 - t) / t) ^ 12 ∧
      (64 * ((1 - t) / t) ^ 12 : ℝ) < 1 / 10 ^ 4 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hgam0_pos : 0 < teno5NVDGamma t 0 := teno5NVDGamma_pos t 0
  have hgam1_pos : 0 < teno5NVDGamma t 1 := teno5NVDGamma_pos t 1
  have hgam2_pos : 0 < teno5NVDGamma t 2 := teno5NVDGamma_pos t 2
  have hsum_gt : teno5NVDGamma t 2 < ∑ l : Fin 3, teno5NVDGamma t l := by
    rw [Fin.sum_univ_three]
    linarith
  have hchi_lt_div : teno5NVDChi t 0 < teno5NVDGamma t 0 / teno5NVDGamma t 2 := by
    rw [teno5NVDChi_def]
    exact div_lt_div_of_pos_left hgam0_pos hgam2_pos hsum_gt
  have hbase0 : 0 < 1 + teno5NVDTau t / teno5NVDSmoothness t 0 := by
    have hdiv := div_nonneg (teno5NVDTau_nonneg t) (teno5NVDSmoothness_pos ht0 ht1 0).le
    linarith
  have hbase0_lt : 1 + teno5NVDTau t / teno5NVDSmoothness t 0 < 2 := by
    have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith [ht.1])
    rw [teno5NVDTau_def, teno5NVDSmoothness_zero, habs]
    have hnum : (10 / 3 : ℝ) * t ^ 2 + (10 / 3 : ℝ) * (2 * t - 1) <
        2 * ((10 / 3 : ℝ) * t ^ 2) := by
      nlinarith
    rw [one_add_div (by positivity), div_lt_iff₀ (by positivity)]
    exact hnum
  have hbase2 : 1 + teno5NVDTau t / teno5NVDSmoothness t 2 = t ^ 2 / (1 - t) ^ 2 :=
    one_add_teno5NVDTau_div_smoothness2 (by linarith [ht.1]) ht1
  have hratio_lt :
      (1 + teno5NVDTau t / teno5NVDSmoothness t 0) /
        (1 + teno5NVDTau t / teno5NVDSmoothness t 2) < 2 * ((1 - t) / t) ^ 2 := by
    rw [hbase2, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hmul :
        (1 + teno5NVDTau t / teno5NVDSmoothness t 0) * (1 - t) ^ 2 < 2 * (1 - t) ^ 2 :=
      mul_lt_mul_of_pos_right hbase0_lt (sq_pos_of_pos h1t)
    have hrhs : 2 * ((1 - t) / t) ^ 2 * t ^ 2 = 2 * (1 - t) ^ 2 := by
      field_simp [ht0.ne']
    linarith
  have hpow_lt : teno5NVDGamma t 0 / teno5NVDGamma t 2 < 64 * ((1 - t) / t) ^ 12 := by
    rw [teno5NVDGamma_def, teno5NVDGamma_def, ← div_pow]
    have hdiv_nonneg : 0 ≤
        (1 + teno5NVDTau t / teno5NVDSmoothness t 0) /
          (1 + teno5NVDTau t / teno5NVDSmoothness t 2) := by
      rw [hbase2]
      exact div_nonneg hbase0.le (by positivity)
    calc ((1 + teno5NVDTau t / teno5NVDSmoothness t 0) /
            (1 + teno5NVDTau t / teno5NVDSmoothness t 2)) ^ 6
        < (2 * ((1 - t) / t) ^ 2) ^ 6 :=
          pow_lt_pow_left₀ hratio_lt hdiv_nonneg (by decide)
      _ = 64 * ((1 - t) / t) ^ 12 := by ring
  have hquot_lt : (1 - t) / t < 11 / 36 := by
    rw [div_lt_iff₀ ht0]
    linarith [ht.1]
  have hbound_lt : (64 * ((1 - t) / t) ^ 12 : ℝ) < 1 / 10 ^ 4 := by
    have hpow12 : ((1 - t) / t) ^ 12 < (11 / 36 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ hquot_lt (div_nonneg h1t.le ht0.le) (by decide)
    calc (64 * ((1 - t) / t) ^ 12 : ℝ)
        < 64 * (11 / 36 : ℝ) ^ 12 := by linarith
      _ < 1 / 10 ^ 4 := by norm_num
  exact ⟨lt_trans hchi_lt_div hpow_lt, hbound_lt⟩

/-- Sharp upper bound on $\chi_1(t)$ for $t \in (5/6, 1)$:
$\chi_1(t) < \left(\frac{319}{1975}\right)^6 < 10^{-4}$. -/
theorem teno5NVDChi_one_lt {t : ℝ} (ht : t ∈ Set.Ioo (5 / 6 : ℝ) 1) :
    teno5NVDChi t 1 < (319 / 1975 : ℝ) ^ 6 ∧
      ((319 / 1975 : ℝ) ^ 6 : ℝ) < 1 / 10 ^ 4 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hgam0_pos : 0 < teno5NVDGamma t 0 := teno5NVDGamma_pos t 0
  have hgam1_pos : 0 < teno5NVDGamma t 1 := teno5NVDGamma_pos t 1
  have hgam2_pos : 0 < teno5NVDGamma t 2 := teno5NVDGamma_pos t 2
  have hsum_gt : teno5NVDGamma t 2 < ∑ l : Fin 3, teno5NVDGamma t l := by
    rw [Fin.sum_univ_three]
    linarith
  have hchi_lt_div : teno5NVDChi t 1 < teno5NVDGamma t 1 / teno5NVDGamma t 2 := by
    rw [teno5NVDChi_def]
    exact div_lt_div_of_pos_left hgam1_pos hgam2_pos hsum_gt
  have hsm1_pos : 0 < teno5NVDSmoothness t 1 := teno5NVDSmoothness_pos ht0 ht1 1
  have hbase1 : 0 < 1 + teno5NVDTau t / teno5NVDSmoothness t 1 := by
    linarith [div_nonneg (teno5NVDTau_nonneg t) hsm1_pos.le]
  have hbase2 : 1 + teno5NVDTau t / teno5NVDSmoothness t 2 = t ^ 2 / (1 - t) ^ 2 :=
    one_add_teno5NVDTau_div_smoothness2 (by linarith [ht.1]) ht1
  have hsm1_den_pos : 0 < 13 * t ^ 2 - 13 * t + 4 := by
    have hsm1_eq : teno5NVDSmoothness t 1 = (13 * t ^ 2 - 13 * t + 4) / 3 := by
      rw [teno5NVDSmoothness_one]
      ring
    linarith
  have hbase1_eq : 1 + teno5NVDTau t / teno5NVDSmoothness t 1 =
      (13 * t ^ 2 + 7 * t - 6) / (13 * t ^ 2 - 13 * t + 4) := by
    have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith [ht.1])
    have hsm1_eq : teno5NVDSmoothness t 1 = (13 * t ^ 2 - 13 * t + 4) / 3 := by
      rw [teno5NVDSmoothness_one]
      ring
    rw [teno5NVDTau_def, habs, hsm1_eq,
      one_add_div (div_ne_zero hsm1_den_pos.ne' (by norm_num))]
    field_simp [hsm1_den_pos.ne']
    ring
  have hratio_lt :
      (1 + teno5NVDTau t / teno5NVDSmoothness t 1) /
        (1 + teno5NVDTau t / teno5NVDSmoothness t 2) < 319 / 1975 := by
    rw [hbase1_eq, hbase2, div_div_eq_mul_div, div_lt_iff₀ (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ hsm1_den_pos]
    have ha : 0 < 6 * t - 5 := by linarith [ht.1]
    have hid :
        319 * t ^ 2 * (13 * t ^ 2 - 13 * t + 4) -
          (13 * t ^ 2 + 7 * t - 6) * (1 - t) ^ 2 * 1975 =
        1276 * (6 * t - 5) ^ 4 + 23925 * (6 * t - 5) ^ 3 * (1 - t) +
          141101 * (6 * t - 5) ^ 2 * (1 - t) ^ 2 + 264510 * (6 * t - 5) * (1 - t) ^ 3 := by
      ring
    have hpoly_pos :
        0 < 319 * t ^ 2 * (13 * t ^ 2 - 13 * t + 4) -
          (13 * t ^ 2 + 7 * t - 6) * (1 - t) ^ 2 * 1975 := by
      rw [hid]
      positivity
    linarith
  have hpow_lt : teno5NVDGamma t 1 / teno5NVDGamma t 2 < (319 / 1975 : ℝ) ^ 6 := by
    rw [teno5NVDGamma_def, teno5NVDGamma_def, ← div_pow]
    have hdiv_nonneg : 0 ≤
        (1 + teno5NVDTau t / teno5NVDSmoothness t 1) /
          (1 + teno5NVDTau t / teno5NVDSmoothness t 2) := by
      rw [hbase2]
      exact div_nonneg hbase1.le (by positivity)
    exact pow_lt_pow_left₀ hratio_lt hdiv_nonneg (by decide)
  exact ⟨lt_trans hchi_lt_div hpow_lt, by norm_num⟩

private lemma teno5NVD_le_one_of_active_le {cT t : ℝ}
    (h0 : teno5NVDDelta cT t 0 = 1 → teno5NVDStencil t 0 ≤ 1)
    (h1 : teno5NVDDelta cT t 1 = 1 → teno5NVDStencil t 1 ≤ 1)
    (h2 : teno5NVDDelta cT t 2 = 1 → teno5NVDStencil t 2 ≤ 1) :
    teno5NVD cT t ≤ 1 := by
  have hterm : ∀ k : Fin 3,
      teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k ≤
        teno5IdealWeights k * teno5NVDDelta cT t k := by
    intro k
    rcases eq_or_ne (teno5NVDDelta cT t k) 1 with hk1 | hk_ne
    · have hst : teno5NVDStencil t k ≤ 1 := by
        fin_cases k
        · exact h0 hk1
        · exact h1 hk1
        · exact h2 hk1
      have hw : 0 ≤ teno5IdealWeights k * teno5NVDDelta cT t k :=
        mul_nonneg (teno5IdealWeights_nonneg k) (teno5Delta_nonneg _ _ k)
      calc teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k
          ≤ teno5IdealWeights k * teno5NVDDelta cT t k * 1 := mul_le_mul_of_nonneg_left hst hw
        _ = teno5IdealWeights k * teno5NVDDelta cT t k := mul_one _
    · have hk0 : teno5NVDDelta cT t k = 0 := by
        rw [teno5NVDDelta_def, teno5Delta_def, tenoCutoff_def] at hk_ne ⊢
        split_ifs at hk_ne ⊢ with hlt
        · rfl
        · exact absurd rfl hk_ne
      simp [hk0]
  have hsum_le :
      ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k * teno5NVDStencil t k ≤
        ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have hden_nonneg : 0 ≤ ∑ k : Fin 3, teno5IdealWeights k * teno5NVDDelta cT t k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (teno5IdealWeights_nonneg k) (teno5Delta_nonneg _ _ k)
  rw [teno5NVD_def]
  rcases eq_or_lt_of_le hden_nonneg with hden0 | hden_pos
  · rw [← hden0, div_zero]
    norm_num
  · exact (div_le_one hden_pos).mpr hsum_le

private lemma teno5NVDChi_lt_of_smoothness_lt {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t < 1)
    {j k : Fin 3} (hsm : teno5NVDSmoothness t k < teno5NVDSmoothness t j) :
    teno5NVDChi t j < teno5NVDChi t k := by
  have hsmk_pos : 0 < teno5NVDSmoothness t k := teno5NVDSmoothness_pos (by linarith) ht1 k
  have hsmj_pos : 0 < teno5NVDSmoothness t j := teno5NVDSmoothness_pos (by linarith) ht1 j
  have htau_pos : 0 < teno5NVDTau t := by
    rw [teno5NVDTau_def, abs_of_pos (by linarith)]
    exact mul_pos (by norm_num) (by linarith)
  have hdiv_lt : teno5NVDTau t / teno5NVDSmoothness t j <
      teno5NVDTau t / teno5NVDSmoothness t k :=
    div_lt_div_of_pos_left htau_pos hsmk_pos hsm
  have hgam_lt : teno5NVDGamma t j < teno5NVDGamma t k := by
    rw [teno5NVDGamma_def, teno5NVDGamma_def]
    have hnonneg : 0 ≤ 1 + teno5NVDTau t / teno5NVDSmoothness t j :=
      by linarith [div_nonneg htau_pos.le hsmj_pos.le]
    exact pow_lt_pow_left₀ (by linarith) hnonneg (by decide)
  have hsum_pos : 0 < ∑ l : Fin 3, teno5NVDGamma t l :=
    Finset.sum_pos (fun l _ ↦ teno5NVDGamma_pos t l) Finset.univ_nonempty
  rw [teno5NVDChi_def, teno5NVDChi_def]
  exact div_lt_div_of_pos_right hgam_lt hsum_pos

/-- Repaired TENO5 NVD upper-bound theorem: for any cut-off threshold $C_T \ge 10^{-4}$,
$\mathrm{teno5NVD}(C_T, t) \le 1$ holds for every $t \in (0, 1)$. -/
theorem teno5NVD_le_one_of_le_cutoff {cT : ℝ} (hcT : 1 / 10 ^ 4 ≤ cT) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, teno5NVD cT t ≤ 1 := by
  intro t ht
  have ht1 : t < 1 := ht.2
  by_cases hhalf : t ≤ 1 / 2
  · refine teno5NVD_le_one_of_active_le (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
    · rw [teno5NVDStencil_zero]; linarith
    · rw [teno5NVDStencil_one]; linarith
    · rw [teno5NVDStencil_two]; linarith
  · push Not at hhalf
    have hchi01 : teno5NVDChi t 0 < teno5NVDChi t 1 := by
      refine teno5NVDChi_lt_of_smoothness_lt hhalf ht1 ?_
      rw [teno5NVDSmoothness_one, teno5NVDSmoothness_zero]
      have hdiff : (10 / 3 : ℝ) * t ^ 2 - ((13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4) =
          (4 - t) * (3 * t - 1) / 3 := by ring
      have hpos : 0 < (4 - t) * (3 * t - 1) / 3 :=
        div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      linarith
    have hchi02 : teno5NVDChi t 0 < teno5NVDChi t 2 := by
      refine teno5NVDChi_lt_of_smoothness_lt hhalf ht1 ?_
      rw [teno5NVDSmoothness_two, teno5NVDSmoothness_zero]
      nlinarith
    by_cases h36 : t ≤ 36 / 47
    · by_cases hd0 : teno5NVDDelta cT t 0 = 1
      · have hchi0_ge : cT ≤ teno5NVDChi t 0 := teno5NVDDelta_eq_one_iff.mp hd0
        have hd1 : teno5NVDDelta cT t 1 = 1 :=
          teno5NVDDelta_eq_one_iff.mpr (hchi0_ge.trans hchi01.le)
        have hd2 : teno5NVDDelta cT t 2 = 1 :=
          teno5NVDDelta_eq_one_iff.mpr (hchi0_ge.trans hchi02.le)
        rw [teno5NVD_eq_of_delta_111 hd0 hd1 hd2]
        linarith
      · refine teno5NVD_le_one_of_active_le (fun h ↦ absurd h hd0) (fun _ ↦ ?_) (fun _ ↦ ?_)
        · rw [teno5NVDStencil_one]; linarith
        · rw [teno5NVDStencil_two]; linarith
    · push Not at h36
      obtain ⟨hchi0_lt, hbound0_lt⟩ := teno5NVDChi_zero_lt ⟨h36, ht1⟩
      have hd0 : teno5NVDDelta cT t 0 = 0 :=
        teno5NVDDelta_eq_zero_iff.mpr ((hchi0_lt.trans hbound0_lt).trans_le hcT)
      by_cases h56 : t ≤ 5 / 6
      · by_cases hd1 : teno5NVDDelta cT t 1 = 1
        · have hchi12 : teno5NVDChi t 1 < teno5NVDChi t 2 := by
            refine teno5NVDChi_lt_of_smoothness_lt hhalf ht1 ?_
            rw [teno5NVDSmoothness_two, teno5NVDSmoothness_one]
            have hdiff :
                (13 / 12 : ℝ) * (1 - 2 * t) ^ 2 + 1 / 4 - (10 / 3 : ℝ) * (1 - t) ^ 2 =
                  (3 + t) * (3 * t - 2) / 3 := by ring
            have hpos : 0 < (3 + t) * (3 * t - 2) / 3 :=
              div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
            linarith
          have hchi1_ge : cT ≤ teno5NVDChi t 1 := teno5NVDDelta_eq_one_iff.mp hd1
          have hd2 : teno5NVDDelta cT t 2 = 1 :=
            teno5NVDDelta_eq_one_iff.mpr (hchi1_ge.trans hchi12.le)
          rw [teno5NVD_eq_of_delta_011 hd0 hd1 hd2]
          linarith
        · refine teno5NVD_le_one_of_active_le (fun h ↦ absurd h (by rw [hd0]; norm_num))
            (fun h ↦ absurd h hd1) (fun _ ↦ ?_)
          rw [teno5NVDStencil_two]; linarith
      · push Not at h56
        obtain ⟨hchi1_lt, hbound1_lt⟩ := teno5NVDChi_one_lt ⟨h56, ht1⟩
        have hd1 : teno5NVDDelta cT t 1 = 0 :=
          teno5NVDDelta_eq_zero_iff.mpr ((hchi1_lt.trans hbound1_lt).trans_le hcT)
        refine teno5NVD_le_one_of_active_le (fun h ↦ absurd h (by rw [hd0]; norm_num))
          (fun h ↦ absurd h (by rw [hd1]; norm_num)) (fun _ ↦ ?_)
        rw [teno5NVDStencil_two]; linarith

/-- Concrete repaired NVD upper bound at $C_T = 10^{-4}$: for all $t \in (0, 1)$,
$\mathrm{teno5NVD}(10^{-4}, t) \le 1$. -/
theorem teno5NVD_ct4_le_one :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, teno5NVD (1 / 10 ^ 4) t ≤ 1 :=
  teno5NVD_le_one_of_le_cutoff le_rfl

/-- End-to-end scale-independent NVD upper bound for TENO5 on any strictly increasing isolated
discontinuity profile `isolatedDiscontinuityProfile a m b i` (`a < m < b`) when
$10^{-4} \le C_T \le 1/3$ and $\varepsilon = 0$. -/
theorem teno5Recon_normalisedInterfaceVal_le_one {cT : ℝ}
    (hcT0 : 1 / 10 ^ 4 ≤ cT) (hcT1 : cT ≤ 1 / 3)
    {a m b : ℝ} (ham : a < m) (hmb : m < b) (i : ℤ) :
    normalisedInterfaceVal (isolatedDiscontinuityProfile a m b i)
        (teno5Recon 1 6 cT 0 (isolatedDiscontinuityProfile a m b i) i) i ≤ 1 := by
  have hab : a ≠ b := (ham.trans hmb).ne
  have hba : 0 < b - a := sub_pos.mpr (ham.trans hmb)
  have ht0 : 0 < (m - a) / (b - a) := div_pos (sub_pos.mpr ham) hba
  have ht1 : (m - a) / (b - a) < 1 := (div_lt_one hba).mpr (sub_lt_sub_right hmb a)
  rw [teno5_scale_independent zero_lt_one 6 hcT1 hab m i,
    ← teno5NVD_eq_normalisedInterfaceVal cT ((m - a) / (b - a))]
  exact teno5NVD_le_one_of_le_cutoff hcT0 ((m - a) / (b - a)) ⟨ht0, ht1⟩

end TENO5Cutoff1e5AndRepair

end Papers.arxiv_2411_06152
