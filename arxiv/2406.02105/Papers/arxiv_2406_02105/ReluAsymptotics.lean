module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v3),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02105.ReluKernels
public import Papers.arxiv_2406_02105.RatioConcentration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Expected Kernel NC1 Asymptotics for 1D Two-Class ReLU NNGP and NTK

Formalizes Section 5.3 (`subsec:1d_2c_gmm`, Theorem 5.1, Eq. (16)) and Appendix D
(`app:thm:exp_nc_nngp_1d_relu`, Eqs. (46)–(57)) of Vignesh Kothapalli and Tom Tirer, *"Can Kernel
Methods Explain How the Data Affects Neural Collapse?"* (`arXiv:2406.02105v3`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2406_02105.reluLeadingNc1`, `Papers.arxiv_2406_02105.reluPaperMainTextNc1`,
  `Papers.arxiv_2406_02105.reluProportionalNc1`: leading large-$n_c$ expected
  $\mathcal{N}\mathcal{C}_1$ formulas (Appendix D Eq. (48) and Section 5.3 Eq. (16)).
* `Papers.arxiv_2406_02105.paperExpectedTraceWithin_relu_eq`,
  `Papers.arxiv_2406_02105.paperExpectedTraceBetween_relu_eq`,
  `Papers.arxiv_2406_02105.exactExpectedTraceWithin_relu_eq`,
  `Papers.arxiv_2406_02105.exactExpectedTraceBetween_relu_eq`: exact finite-$n_c$ expected trace
  formulas and the remainder comparison `paperExpectedTrace_ratio_relu_sub_leading_eq`.
* `Papers.arxiv_2406_02105.tendsto_relu_expected_trace_ratio_atTop`,
  `Papers.arxiv_2406_02105.tendsto_relu_balanced_expected_trace_ratio_atTop`,
  `Papers.arxiv_2406_02105.tendsto_relu_exact_expected_trace_ratio_atTop`: asymptotic convergence
  of expected trace ratios under proportional and balanced sample counts.
* `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_relu1D_proportional_atTop`,
  `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_ntkRelu1D_proportional_atTop`,
  `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_relu1D_atTop`,
  `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_ntkRelu1D_atTop`: full expected
  $\mathcal{N}\mathcal{C}_1$ ratio convergence under uniform fourth-moment bounds and almost-sure
  sign separation (covering unbounded sign-conditioned / shifted half-normal Gaussian laws).
* `Papers.arxiv_2406_02105.reluLeadingNc1_balanced`,
  `Papers.arxiv_2406_02105.exists_relu_section5_eq12_mismatch`,
  `Papers.arxiv_2406_02105.exists_nontrivial_relu1D_signSeparated_witness`: balanced-class
  limit, Section 5.3 Eq. (16) cross-mean sign-mismatch witness, and unbounded shifted half-normal
  non-vacuity ensemble witness.

## Source correspondence

* Section 5.3 (`subsec:1d_2c_gmm`, Theorem 5.1, Eq. (16)): `reluLeadingNc1`,
  `reluPaperMainTextNc1`, `reluPaperMainTextNc1_balanced`,
  `tendsto_integral_kernelNc1_relu1D_atTop`, `tendsto_integral_kernelNc1_ntkRelu1D_atTop`,
  `reluLeadingNc1_balanced`, `exists_relu_section5_eq12_mismatch`.
* Appendix D.1–D.2 (`app:thm:exp_nc_nngp_1d_relu`, `app:relative_nc1_ntk_relu`, Eqs. (46)–(57)):
  `paperExpectedTraceWithin_relu_eq`, `paperExpectedTraceBetween_relu_eq`,
  `paperExpectedTrace_ratio_relu_sub_leading_eq`, `tendsto_relu_expected_trace_ratio_atTop`,
  `tendsto_integral_kernelNc1_relu1D_proportional_atTop`,
  `exists_nontrivial_relu1D_signSeparated_witness`.

## Formalization Notes

In `arXiv:2406.02105v3`, Section 5.3 (Theorem 5.1, Eq. (16)) includes an extraneous cross-mean term
$-\frac{2}{N^2}\prod_{c=1}^2 n_c \mu_c$ in the leading $\mathcal{N}\mathcal{C}_1$ denominator
and states the balanced specialization $2(\sigma_1^2 + \sigma_2^2) / (\mu_1 - \mu_2)^2$. As shown
in Appendix D.1 (Eqs. (46)–(48)), $Q_{GP-ReLU}^{(1)}(x^{1,i}, x^{2,j}) = 0$ for opposite-sign
classes, so $V^{(3)}(1, 2) = 0$, the cross-mean term drops out (`reluLeadingNc1`), and the
balanced limit is $2(\sigma_1^2 + \sigma_2^2) / (\mu_1^2 + \mu_2^2)$ (`reluLeadingNc1_balanced`,
`exists_relu_section5_eq12_mismatch`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace Papers.arxiv_2406_02105

private theorem kernelTraceWithin_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceWithin n Q X = (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
      (1 / (totalSamples n : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ)) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩) := rfl

private theorem kernelTraceBetween_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceBetween n Q X = (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
      (2 / ((C : ℝ) * (totalSamples n : ℝ))) *
        (∑ c : Fin C, (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩) (X p)) +
      (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) := rfl

/-! ### Section 3: Closed-Form Finite-$n_c$ and Asymptotic $\mathcal{N}\mathcal{C}_1$ Formulas -/

/-- Leading large-$n_c$ expression for expected kernel $\mathcal{N}\mathcal{C}_1$ under
zero-bias $1$-dimensional $\mathrm{ReLU}$ NNGP and NTK kernels without cross-mean terms. -/
def reluLeadingNc1 (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) : ℝ :=
  (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
    μ c ^ 2 / 2)) /
  (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2))

theorem reluLeadingNc1_def (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    reluLeadingNc1 n μ σ =
      (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
        μ c ^ 2 / 2)) /
      (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) := rfl

/-- Variant expected kernel $\mathcal{N}\mathcal{C}_1$ expression retaining the extraneous
cross-mean term $-\frac{2}{N^2}\prod_{c=1}^2 n_c \mu_c$ in the denominator. -/
def reluPaperMainTextNc1 (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) : ℝ :=
  (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
    μ c ^ 2 / 2)) /
  ((∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) -
    (2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1)))

theorem reluPaperMainTextNc1_def (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    reluPaperMainTextNc1 n μ σ =
      (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
        μ c ^ 2 / 2)) /
      ((∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) -
        (2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1))) := rfl

/-- Proportional large-sample limit of `reluLeadingNc1` for class-count ratio $a : b$. -/
def reluProportionalNc1 (a b : ℝ) (μ σ : Fin 2 → ℝ) : ℝ :=
  (((a * μ 0 ^ 2 + a * σ 0 ^ 2) / (a + b) - μ 0 ^ 2 / 2) +
    ((b * μ 1 ^ 2 + b * σ 1 ^ 2) / (a + b) - μ 1 ^ 2 / 2)) /
  ((μ 0 ^ 2 / 2 - a ^ 2 * μ 0 ^ 2 / (a + b) ^ 2) +
    (μ 1 ^ 2 / 2 - b ^ 2 * μ 1 ^ 2 / (a + b) ^ 2))

theorem reluProportionalNc1_def (a b : ℝ) (μ σ : Fin 2 → ℝ) :
    reluProportionalNc1 a b μ σ =
      (((a * μ 0 ^ 2 + a * σ 0 ^ 2) / (a + b) - μ 0 ^ 2 / 2) +
        ((b * μ 1 ^ 2 + b * σ 1 ^ 2) / (a + b) - μ 1 ^ 2 / 2)) /
      ((μ 0 ^ 2 / 2 - a ^ 2 * μ 0 ^ 2 / (a + b) ^ 2) +
        (μ 1 ^ 2 / 2 - b ^ 2 * μ 1 ^ 2 / (a + b) ^ 2)) := rfl

/-- Exact finite-$n_c$ formula for `paperExpectedTraceWithin` under zero-bias $1$-dimensional
$\mathrm{ReLU}$ NNGP moments. -/
theorem paperExpectedTraceWithin_relu_eq (σ_w : ℝ) {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (μ σ : Fin 2 → ℝ) :
    paperExpectedTraceWithin n
        (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
        (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) =
      (σ_w ^ 2 / 2) * ∑ c : Fin 2,
        (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
          μ c ^ 2 / 2 - σ c ^ 2 / (2 * (n c : ℝ))) := by
  rw [paperExpectedTraceWithin_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'; field_simp [hnc]; ring

/-- Exact finite-$n_c$ formula for `paperExpectedTraceBetween` under zero-bias $1$-dimensional
$\mathrm{ReLU}$ NNGP moments ($V_3 = 0$). -/
theorem paperExpectedTraceBetween_relu_eq (σ_w : ℝ) {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (μ σ : Fin 2 → ℝ) :
    paperExpectedTraceBetween n
        (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
        (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 =
      (σ_w ^ 2 / 2) * ∑ c : Fin 2,
        ((μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2) +
          σ c ^ 2 * (1 / (2 * (n c : ℝ)) - (n c : ℝ) / (totalSamples n : ℝ) ^ 2)) := by
  rw [paperExpectedTraceBetween_def, mul_zero, sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'; field_simp [hnc]; ring

/-- Exact finite-$n_c$ formula for `exactExpectedTraceWithin` under zero-bias $1$-dimensional
$\mathrm{ReLU}$ NNGP moments. -/
theorem exactExpectedTraceWithin_relu_eq (σ_w : ℝ) {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (μ σ : Fin 2 → ℝ) :
    exactExpectedTraceWithin n
        (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
        (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) =
      (σ_w ^ 2 / 2) * ∑ c : Fin 2, (((n c : ℝ) - 1) * σ c ^ 2 / (totalSamples n : ℝ)) := by
  rw [exactExpectedTraceWithin_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'; field_simp [hnc]; ring

private lemma cast_totalSamples_two (n : Fin 2 → ℕ) :
    (totalSamples n : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := by
  rw [totalSamples_succ, totalSamples_succ, totalSamples_zero, add_zero]; push_cast; ring

/-- Exact finite-$n_c$ formula for `exactExpectedTraceBetween` under zero-bias $1$-dimensional
$\mathrm{ReLU}$ NNGP moments. -/
theorem exactExpectedTraceBetween_relu_eq (σ_w : ℝ) {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (μ σ : Fin 2 → ℝ) :
    exactExpectedTraceBetween n
        (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
        (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 =
      (σ_w ^ 2 / 2) *
        ((((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)) *
            (μ 0 ^ 2 + μ 1 ^ 2) +
          ∑ c : Fin 2, σ c ^ 2 *
            (1 / (2 * (n c : ℝ)) - 1 / (totalSamples n : ℝ) +
              (n c : ℝ) / (totalSamples n : ℝ) ^ 2)) := by
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hN := cast_totalSamples_two n
  have hN_ne : (totalSamples n : ℝ) ≠ 0 := cast_totalSamples_ne_zero two_pos hn
  rw [exactExpectedTraceBetween_def]
  simp only [Fin.sum_univ_two, mul_zero, add_zero, hN] at hN_ne ⊢
  field_simp [hn0, hn1, hN_ne]; ring

/-- Explicit finite-sample remainder identity comparing
`paperExpectedTraceWithin / paperExpectedTraceBetween` to `reluLeadingNc1`. -/
theorem paperExpectedTrace_ratio_relu_sub_leading_eq {σ_w : ℝ} (hσ_w : σ_w ≠ 0)
    {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c) (μ σ : Fin 2 → ℝ)
    (hden₀ : (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) ≠ 0)
    (hden :
      (∑ c : Fin 2, ((μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2) +
        σ c ^ 2 * (1 / (2 * (n c : ℝ)) - (n c : ℝ) / (totalSamples n : ℝ) ^ 2))) ≠ 0) :
    paperExpectedTraceWithin n
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) /
        paperExpectedTraceBetween n
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 -
      reluLeadingNc1 n μ σ =
      -((∑ c : Fin 2, σ c ^ 2 / (2 * (n c : ℝ))) *
          (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) +
        (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
          μ c ^ 2 / 2)) *
          (∑ c : Fin 2, σ c ^ 2 *
            (1 / (2 * (n c : ℝ)) - (n c : ℝ) / (totalSamples n : ℝ) ^ 2))) /
      ((∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) *
        (∑ c : Fin 2, ((μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2) +
          σ c ^ 2 * (1 / (2 * (n c : ℝ)) - (n c : ℝ) / (totalSamples n : ℝ) ^ 2)))) := by
  rw [paperExpectedTraceWithin_relu_eq σ_w hn μ σ, paperExpectedTraceBetween_relu_eq σ_w hn μ σ,
    mul_div_mul_left _ _ (by positivity), reluLeadingNc1_def]
  set S₁ := ∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
    μ c ^ 2 / 2)
  set S₂ := ∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)
  set S₃ := ∑ c : Fin 2, σ c ^ 2 / (2 * (n c : ℝ))
  set S₄ := ∑ c : Fin 2, σ c ^ 2 * (1 / (2 * (n c : ℝ)) - (n c : ℝ) / (totalSamples n : ℝ) ^ 2)
  have hsumW : (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
      μ c ^ 2 / 2 - σ c ^ 2 / (2 * (n c : ℝ)))) = S₁ - S₃ := by
    dsimp only [S₁, S₃]; simp only [Fin.sum_univ_two]; ring
  have hsumB : (∑ c : Fin 2, ((μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2) +
      σ c ^ 2 * (1 / (2 * (n c : ℝ)) - (n c : ℝ) / (totalSamples n : ℝ) ^ 2))) = S₂ + S₄ := by
    dsimp only [S₂, S₄]; simp only [Fin.sum_univ_two]; ring
  rw [hsumW, hsumB]; rw [hsumB] at hden
  change (S₁ - S₃) / (S₂ + S₄) - S₁ / S₂ = -(S₃ * S₂ + S₁ * S₄) / (S₂ * (S₂ + S₄))
  change S₂ ≠ 0 at hden₀; field_simp [hden₀, hden]; ring

private lemma totalSamples_prop_counts (a b m : ℕ) :
    (totalSamples ![a * m, b * m] : ℝ) = ((a : ℝ) + (b : ℝ)) * (m : ℝ) := by
  rw [cast_totalSamples_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul]; ring

private lemma tendsto_add_mul_natCast_inv (c₀ c₁ : ℝ) :
    Tendsto (fun m : ℕ => c₀ + c₁ * ((m : ℝ)⁻¹)) atTop (𝓝 c₀) := by
  simpa using tendsto_const_nhds.add
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c₁)

private lemma tendsto_sub_mul_natCast_inv (c₀ c₁ : ℝ) :
    Tendsto (fun m : ℕ => c₀ - c₁ * ((m : ℝ)⁻¹)) atTop (𝓝 c₀) := by
  simpa using tendsto_const_nhds.sub
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c₁)

private lemma tendsto_ratio_sub_add_inv {f : ℕ → ℝ} {numLim denLim : ℝ} (cW cB : ℝ)
    (hden : denLim ≠ 0)
    (hev : ∀ᶠ m : ℕ in atTop,
      f m = (numLim - cW * ((m : ℝ)⁻¹)) / (denLim + cB * ((m : ℝ)⁻¹))) :
    Tendsto f atTop (𝓝 (numLim / denLim)) :=
  ((tendsto_sub_mul_natCast_inv numLim cW).div
    (tendsto_add_mul_natCast_inv denLim cB) hden).congr' (hev.mono fun _ h => h.symm)

/-- Asymptotic convergence of `paperExpectedTraceWithin / paperExpectedTraceBetween` for
proportional two-class sample counts `![a * m, b * m]` ($a, b > 0$). -/
theorem tendsto_relu_expected_trace_ratio_atTop {σ_w : ℝ} (hσ_w : σ_w ≠ 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (μ σ : Fin 2 → ℝ)
    (hden : (μ 0 ^ 2 / 2 - (a : ℝ) ^ 2 * μ 0 ^ 2 / ((a : ℝ) + (b : ℝ)) ^ 2) +
      (μ 1 ^ 2 / 2 - (b : ℝ) ^ 2 * μ 1 ^ 2 / ((a : ℝ) + (b : ℝ)) ^ 2) ≠ 0) :
    Tendsto (fun m : ℕ =>
      paperExpectedTraceWithin ![a * m, b * m]
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) /
        paperExpectedTraceBetween ![a * m, b * m]
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0)
      atTop (𝓝 (reluProportionalNc1 a b μ σ)) := by
  let A : ℝ := a; let B : ℝ := b
  have hA : 0 < A := Nat.cast_pos.mpr ha
  have hB : 0 < B := Nat.cast_pos.mpr hb
  have hAB : 0 < A + B := by positivity
  rw [reluProportionalNc1_def]
  refine tendsto_ratio_sub_add_inv
    (σ 0 ^ 2 / (2 * A) + σ 1 ^ 2 / (2 * B))
    (σ 0 ^ 2 * (1 / (2 * A) - A / (A + B) ^ 2) + σ 1 ^ 2 * (1 / (2 * B) - B / (A + B) ^ 2))
    hden ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have hn : ∀ c : Fin 2, 0 < (![a * m, b * m] : Fin 2 → ℕ) c := by
    intro c; fin_cases c <;> simp [ha, hb, show 0 < m by omega]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [paperExpectedTraceWithin_relu_eq σ_w hn μ σ, paperExpectedTraceBetween_relu_eq σ_w hn μ σ,
    mul_div_mul_left _ _ (by positivity)]
  simp only [Fin.sum_univ_two, totalSamples_prop_counts, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_mul]
  dsimp only [A, B]; field_simp [hA.ne', hB.ne', hAB.ne', hm_ne]; ring

/-- Balanced-class specialization ($n_0 = n_1 = m \to \infty$) of
`tendsto_relu_expected_trace_ratio_atTop`. -/
theorem tendsto_relu_balanced_expected_trace_ratio_atTop {σ_w : ℝ} (hσ_w : σ_w ≠ 0)
    {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ 0 ∨ μ 1 ≠ 0) :
    Tendsto (fun m : ℕ =>
      paperExpectedTraceWithin ![m, m]
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) /
        paperExpectedTraceBetween ![m, m]
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0)
      atTop (𝓝 (2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  have hμ_sq_pos : 0 < μ 0 ^ 2 + μ 1 ^ 2 := by
    rcases hμ with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (μ 1)]
    · linarith [sq_nonneg (μ 0), sq_pos_of_ne_zero h1]
  have hden : (μ 0 ^ 2 / 2 - ((1 : ℕ) : ℝ) ^ 2 * μ 0 ^ 2 / (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) ^ 2) +
      (μ 1 ^ 2 / 2 - ((1 : ℕ) : ℝ) ^ 2 * μ 1 ^ 2 / (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) ^ 2) ≠ 0 := by
    have heq : (μ 0 ^ 2 / 2 - ((1 : ℕ) : ℝ) ^ 2 * μ 0 ^ 2 / (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) ^ 2) +
        (μ 1 ^ 2 / 2 - ((1 : ℕ) : ℝ) ^ 2 * μ 1 ^ 2 / (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) ^ 2) =
        (μ 0 ^ 2 + μ 1 ^ 2) / 4 := by norm_num; ring
    rw [heq]; positivity
  have hprop : reluProportionalNc1 1 1 μ σ = 2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2) := by
    rw [reluProportionalNc1_def]; field_simp [hμ_sq_pos.ne']; ring
  have h1m (m : ℕ) : (![1 * m, 1 * m] : Fin 2 → ℕ) = ![m, m] := by simp
  simpa only [Nat.cast_one, h1m, hprop] using
    tendsto_relu_expected_trace_ratio_atTop hσ_w zero_lt_one zero_lt_one μ σ hden

/-- Asymptotic convergence of `exactExpectedTraceWithin / exactExpectedTraceBetween` for
proportional positive class counts `![a * m, b * m]` as $m \to \infty$. -/
theorem tendsto_relu_exact_expected_trace_ratio_atTop {σ_w : ℝ} (hσ_w : σ_w ≠ 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ 0 ∨ μ 1 ≠ 0) :
    Tendsto (fun m : ℕ =>
      exactExpectedTraceWithin ![a * m, b * m]
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) /
        exactExpectedTraceBetween ![a * m, b * m]
          (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
          (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0)
      atTop
      (𝓝 (2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 ^ 2 + μ 1 ^ 2)))) := by
  let A : ℝ := a; let B : ℝ := b
  have hA : 0 < A := Nat.cast_pos.mpr ha
  have hB : 0 < B := Nat.cast_pos.mpr hb
  have hAB : 0 < A + B := by positivity
  have hAB2 : 0 < A ^ 2 + B ^ 2 := by positivity
  have hμ_sq_pos : 0 < μ 0 ^ 2 + μ 1 ^ 2 := by
    rcases hμ with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (μ 1)]
    · linarith [sq_nonneg (μ 0), sq_pos_of_ne_zero h1]
  let numLim : ℝ := (A * σ 0 ^ 2 + B * σ 1 ^ 2) / (A + B)
  let denLim : ℝ := ((A ^ 2 + B ^ 2) / (2 * (A + B) ^ 2)) * (μ 0 ^ 2 + μ 1 ^ 2)
  have hden_pos : 0 < denLim := by dsimp only [denLim]; positivity
  have hlim_eq :
      2 * (A + B) * (A * σ 0 ^ 2 + B * σ 1 ^ 2) / ((A ^ 2 + B ^ 2) * (μ 0 ^ 2 + μ 1 ^ 2)) =
        numLim / denLim := by
    dsimp only [numLim, denLim]; field_simp [hAB.ne', hAB2.ne', hμ_sq_pos.ne']
  rw [hlim_eq]
  refine tendsto_ratio_sub_add_inv ((σ 0 ^ 2 + σ 1 ^ 2) / (A + B))
    (σ 0 ^ 2 * (1 / (2 * A) - 1 / (A + B) + A / (A + B) ^ 2) +
      σ 1 ^ 2 * (1 / (2 * B) - 1 / (A + B) + B / (A + B) ^ 2)) hden_pos.ne' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have hn : ∀ c : Fin 2, 0 < (![a * m, b * m] : Fin 2 → ℕ) c := by
    intro c; fin_cases c <;> simp [ha, hb, show 0 < m by omega]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exactExpectedTraceWithin_relu_eq σ_w hn μ σ, exactExpectedTraceBetween_relu_eq σ_w hn μ σ,
    mul_div_mul_left _ _ (by positivity)]
  simp only [Fin.sum_univ_two, totalSamples_prop_counts, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_mul]
  dsimp only [numLim, denLim, A, B]; field_simp [hA.ne', hB.ne', hAB.ne', hm_ne]; ring

/-! ### Seltman Ratio Expectation Convergence for ReLU NNGP and NTK -/

private lemma sum_block_relu1D {σ_w : ℝ} (hσ : σ_w ≠ 0) {n : Fin 2 → ℕ}
    {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X) (c : Fin 2)
    (hnc : (n c : ℝ) ≠ 0) :
    (∑ i : Fin (n c), ∑ j : Fin (n c), relu1DKernel σ_w (X ⟨c, i⟩) (X ⟨c, j⟩)) =
      (σ_w ^ 2 / 2) * ((n c : ℝ) ^ 2 * sampleMean n X c ^ 2) := by
  simp only [relu1DKernel_eq_signSeparated_of_signSeparated hσ hsep, reluSignSeparatedKernel_mk,
    ite_true, ← Finset.mul_sum, ← Finset.sum_mul, sampleMean_def]; field_simp [hnc]

private lemma kernelTraceWithin_relu1D_eq_of_signSeparated {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c) {X : ((c : Fin 2) × Fin (n c)) → ℝ}
    (hsep : IsSignSeparated1D X) :
    kernelTraceWithin n (relu1DKernel σ_w) X =
      (σ_w ^ 2 / 2) *
        (((n 0 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 0 - sampleMean n X 0 ^ 2) +
          ((n 1 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 1 - sampleMean n X 1 ^ 2)) := by
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hN_ne : (totalSamples n : ℝ) ≠ 0 := cast_totalSamples_ne_zero two_pos hn
  have hdiag : (∑ p, relu1DKernel σ_w (X p) (X p)) =
      (σ_w ^ 2 / 2) * ((n 0 : ℝ) * sampleMeanSq n X 0 + (n 1 : ℝ) * sampleMeanSq n X 1) := by
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have hc (c : Fin 2) (hnc : (n c : ℝ) ≠ 0) :
        (∑ i : Fin (n c), relu1DKernel σ_w (X ⟨c, i⟩) (X ⟨c, i⟩)) =
          (σ_w ^ 2 / 2) * ((n c : ℝ) * sampleMeanSq n X c) := by
      simp only [relu1DKernel_eq_signSeparated_of_signSeparated hσ hsep, reluSignSeparatedKernel_mk,
        ite_true, ← sq, ← Finset.mul_sum, sampleMeanSq_def]; field_simp [hnc]
    rw [hc 0 hn0, hc 1 hn1]; ring
  rw [kernelTraceWithin_eq, hdiag, Fin.sum_univ_two, sum_block_relu1D hσ hsep 0 hn0,
    sum_block_relu1D hσ hsep 1 hn1]
  field_simp [hn0, hn1, hN_ne]; ring

private lemma kernelTraceBetween_relu1D_eq_of_signSeparated {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c) {X : ((c : Fin 2) × Fin (n c)) → ℝ}
    (hsep : IsSignSeparated1D X) :
    kernelTraceBetween n (relu1DKernel σ_w) X =
      (σ_w ^ 2 / 2) * (((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)) *
        (sampleMean n X 0 ^ 2 + sampleMean n X 1 ^ 2) := by
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hN := cast_totalSamples_two n
  have hN_ne : (totalSamples n : ℝ) ≠ 0 := cast_totalSamples_ne_zero two_pos hn
  have hcross {c c' : Fin 2} (hcc : c ≠ c') :
      (∑ i : Fin (n c), ∑ j : Fin (n c'), relu1DKernel σ_w (X ⟨c, i⟩) (X ⟨c', j⟩)) = 0 := by
    simp only [relu1DKernel_eq_signSeparated_of_signSeparated hσ hsep, reluSignSeparatedKernel_mk,
      hcc, ite_false, Finset.sum_const_zero]
  have hrow0 : (∑ i : Fin (n 0), ∑ p, relu1DKernel σ_w (X ⟨0, i⟩) (X p)) =
      (σ_w ^ 2 / 2) * ((n 0 : ℝ) ^ 2 * sampleMean n X 0 ^ 2) := by
    simp_rw [Fintype.sum_sigma (f := fun p => relu1DKernel σ_w (X ⟨0, _⟩) (X p)), Fin.sum_univ_two,
      Finset.sum_add_distrib, hcross (by decide : (0 : Fin 2) ≠ 1), add_zero]
    exact sum_block_relu1D hσ hsep 0 hn0
  have hrow1 : (∑ i : Fin (n 1), ∑ p, relu1DKernel σ_w (X ⟨1, i⟩) (X p)) =
      (σ_w ^ 2 / 2) * ((n 1 : ℝ) ^ 2 * sampleMean n X 1 ^ 2) := by
    simp_rw [Fintype.sum_sigma (f := fun p => relu1DKernel σ_w (X ⟨1, _⟩) (X p)), Fin.sum_univ_two,
      Finset.sum_add_distrib, hcross (by decide : (1 : Fin 2) ≠ 0), zero_add]
    exact sum_block_relu1D hσ hsep 1 hn1
  have hall : (∑ p, ∑ q, relu1DKernel σ_w (X p) (X q)) =
      (σ_w ^ 2 / 2) * ((n 0 : ℝ) ^ 2 * sampleMean n X 0 ^ 2 +
        (n 1 : ℝ) ^ 2 * sampleMean n X 1 ^ 2) := by
    rw [Fintype.sum_sigma (f := fun p => ∑ q, relu1DKernel σ_w (X p) (X q)), Fin.sum_univ_two,
      hrow0, hrow1]; ring
  rw [kernelTraceBetween_eq, Nat.cast_ofNat, Fin.sum_univ_two, Fin.sum_univ_two,
    sum_block_relu1D hσ hsep 0 hn0, sum_block_relu1D hσ hsep 1 hn1, hrow0, hrow1, hall]
  rw [hN] at hN_ne ⊢; field_simp [hn0, hn1, hN_ne]; ring

private lemma aestronglyMeasurable_relu1DKernel_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : Fin 2 → ℕ} {X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ} {σ_w : ℝ}
    (hσ_w : σ_w ≠ 0) (hmeas : ∀ p, AEMeasurable (X p) P)
    (hsep : ∀ᵐ ω ∂P, IsSignSeparated1D (fun p => X p ω)) (p q : (c : Fin 2) × Fin (n c)) :
    AEStronglyMeasurable (fun ω => relu1DKernel σ_w (X p ω) (X q ω)) P := by
  refine AEStronglyMeasurable.congr ?_
    (hsep.mono fun _ hω => (relu1DKernel_eq_signSeparated_of_signSeparated hσ_w hω p q).symm)
  by_cases hpq : p.1 = q.1
  · rw [show (fun ω => reluSignSeparatedKernel σ_w ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ (X p ω) (X q ω)) =
      fun ω => (σ_w ^ 2 / 2) * (X p ω * X q ω) from funext fun _ =>
        reluSignSeparatedKernel_of_fst_eq σ_w (p := ⟨p.1, p.2.1⟩) (q := ⟨q.1, q.2.1⟩) hpq _ _]
    exact (((hmeas p).mul (hmeas q)).const_mul _).aestronglyMeasurable
  · rw [show (fun ω => reluSignSeparatedKernel σ_w ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ (X p ω) (X q ω)) =
      fun _ => 0 from funext fun _ =>
        reluSignSeparatedKernel_of_fst_ne σ_w (p := ⟨p.1, p.2.1⟩) (q := ⟨q.1, q.2.1⟩) hpq _ _]
    exact aestronglyMeasurable_const

private lemma aestronglyMeasurable_relu1D_traces {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : Fin 2 → ℕ} {X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ} {σ_w : ℝ}
    (hσ_w : σ_w ≠ 0) (hmeas : ∀ p, AEMeasurable (X p) P)
    (hsep : ∀ᵐ ω ∂P, IsSignSeparated1D (fun p => X p ω)) :
    AEStronglyMeasurable
        (fun ω => kernelTraceWithin n (relu1DKernel σ_w) (fun p => X p ω)) P ∧
      AEStronglyMeasurable
        (fun ω => kernelTraceBetween n (relu1DKernel σ_w) (fun p => X p ω)) P := by
  have hq := aestronglyMeasurable_relu1DKernel_entry hσ_w hmeas hsep
  have hblk (c : Fin 2) : AEMeasurable
      (fun ω => ∑ i : Fin (n c), ∑ j : Fin (n c), relu1DKernel σ_w (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω)) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hq ⟨c, i⟩ ⟨c, j⟩).aemeasurable
  refine ⟨?_, ?_⟩
  · simp_rw [kernelTraceWithin_eq]
    exact (((Finset.aemeasurable_fun_sum Finset.univ fun p _ =>
        (hq p p).aemeasurable).const_mul _).sub
      ((Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (hblk c).const_mul _).const_mul _)).aestronglyMeasurable
  · simp_rw [kernelTraceBetween_eq]
    exact ((((Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (hblk c).const_mul _).const_mul _).sub
      ((Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        ((Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
          Finset.aemeasurable_fun_sum Finset.univ fun p _ =>
            (hq ⟨c, i⟩ p).aemeasurable).const_mul _)).const_mul _)).add
      ((Finset.aemeasurable_fun_sum Finset.univ fun p _ =>
        Finset.aemeasurable_fun_sum Finset.univ fun q _ => (hq p q).aemeasurable).const_mul _)
      ).aestronglyMeasurable

private lemma relu1D_trace_props {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    {X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ} {σ_w M₄ : ℝ} (hσ_w : σ_w ≠ 0)
    (hindep : iIndepFun (fun p ω => X p ω) P)
    (hsep : ∀ᵐ ω ∂P, IsSignSeparated1D (fun p => X p ω))
    (hmem4 : ∀ p, MemLp (X p) 4 P)
    (hmom4 : ∀ p, (∫ ω, X p ω ^ 4 ∂P) ≤ M₄)
    {μ σ : Fin 2 → ℝ}
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, X ⟨c, i⟩ ω ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)), variance (fun ω => X ⟨c, i⟩ ω) P = σ c ^ 2) :
    MemLp (fun ω => kernelTraceWithin n (relu1DKernel σ_w) (fun p => X p ω)) 2 P ∧
      MemLp (fun ω => kernelTraceBetween n (relu1DKernel σ_w) (fun p => X p ω)) 2 P ∧
      variance (fun ω => kernelTraceWithin n (relu1DKernel σ_w) (fun p => X p ω)) P ≤
        4 * (σ_w ^ 2 / 2) ^ 2 *
          ((M₄ + (96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2)) / (n 0 : ℝ) +
            (M₄ + (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2)) / (n 1 : ℝ)) ∧
      variance (fun ω => kernelTraceBetween n (relu1DKernel σ_w) (fun p => X p ω)) P ≤
        2 * (σ_w ^ 2 / 2) ^ 2 *
          ((96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2) / (n 0 : ℝ) +
            (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2) / (n 1 : ℝ)) := by
  have hp0 := sampleMean_props_fourth_moment hindep hmem4 hmom4 hmean hvar 0 (hn 0)
  have hp1 := sampleMean_props_fourth_moment hindep hmem4 hmom4 hmean hvar 1 (hn 1)
  set s := σ_w ^ 2 / 2
  have hN_eq := cast_totalSamples_two n
  have hN_pos : (0 : ℝ) < (totalSamples n : ℝ) := Nat.cast_pos.mpr (totalSamples_pos two_pos hn)
  have hw_le (c : Fin 2) :
      0 ≤ (n c : ℝ) / (totalSamples n : ℝ) ∧ (n c : ℝ) / (totalSamples n : ℝ) ≤ 1 := by
    refine ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩; rw [hN_eq]; fin_cases c <;> simp
  have hcoef : ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity), hN_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) (n 0), Nat.cast_nonneg (α := ℝ) (n 1)]
  have hM1sq_0 := hp0.2.1
  have hM2_0 := hp0.2.2.1
  have hM1sq_1 := hp1.2.1
  have hM2_1 := hp1.2.2.1
  have haeW : (fun ω => kernelTraceWithin n (relu1DKernel σ_w) (fun p => X p ω)) =ᵐ[P]
      fun ω => s * (((n 0 : ℝ) / (totalSamples n : ℝ)) *
          (sampleMeanSq n (fun p => X p ω) 0 - sampleMean n (fun p => X p ω) 0 ^ 2) +
        ((n 1 : ℝ) / (totalSamples n : ℝ)) *
          (sampleMeanSq n (fun p => X p ω) 1 - sampleMean n (fun p => X p ω) 1 ^ 2)) :=
    hsep.mono fun _ hω => kernelTraceWithin_relu1D_eq_of_signSeparated hσ_w hn hω
  set coef : ℝ := ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)
  have haeB : (fun ω => kernelTraceBetween n (relu1DKernel σ_w) (fun p => X p ω)) =ᵐ[P]
      fun ω => (s * coef) *
        (sampleMean n (fun p => X p ω) 0 ^ 2 + sampleMean n (fun p => X p ω) 1 ^ 2) :=
    hsep.mono fun _ hω => kernelTraceBetween_relu1D_eq_of_signSeparated hσ_w hn hω
  have hW_mem2 : MemLp (fun ω => kernelTraceWithin n (relu1DKernel σ_w) (fun p => X p ω)) 2 P :=
    ((((hM2_0.sub hM1sq_0).const_mul ((n 0 : ℝ) / (totalSamples n : ℝ))).add
      ((hM2_1.sub hM1sq_1).const_mul ((n 1 : ℝ) / (totalSamples n : ℝ)))).const_mul s).ae_eq
      haeW.symm
  have hB_mem2 : MemLp (fun ω => kernelTraceBetween n (relu1DKernel σ_w) (fun p => X p ω)) 2 P :=
    ((hM1sq_0.add hM1sq_1).const_mul (s * coef)).ae_eq haeB.symm
  refine ⟨hW_mem2, hB_mem2, ?_, ?_⟩
  · rw [variance_congr haeW, variance_const_mul]
    have hsum := variance_linear_comb_le (hM2_0.sub hM1sq_0) (hM2_1.sub hM1sq_1)
      ((n 0 : ℝ) / (totalSamples n : ℝ)) ((n 1 : ℝ) / (totalSamples n : ℝ))
    have hd0 := variance_diff_le_two_mul hM2_0 hM1sq_0
    have hd1 := variance_diff_le_two_mul hM2_1 hM1sq_1
    have hw_sq (c : Fin 2) : ((n c : ℝ) / (totalSamples n : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [(hw_le c).1, (hw_le c).2]
    have h0_b : variance (fun ω => sampleMeanSq n (fun p => X p ω) 0 -
        sampleMean n (fun p => X p ω) 0 ^ 2) P ≤
        2 * ((M₄ + (96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2)) / (n 0 : ℝ)) := by
      have h1 := hp0.2.2.2.2.2; have h2 := hp0.2.2.2.2.1; ring_nf at h1 h2 ⊢; linarith
    have h1_b : variance (fun ω => sampleMeanSq n (fun p => X p ω) 1 -
        sampleMean n (fun p => X p ω) 1 ^ 2) P ≤
        2 * ((M₄ + (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2)) / (n 1 : ℝ)) := by
      have h1 := hp1.2.2.2.2.2; have h2 := hp1.2.2.2.2.1; ring_nf at h1 h2 ⊢; linarith
    have hle0 := mul_le_mul (hw_sq 0) h0_b (variance_nonneg _ _) zero_le_one
    have hle1 := mul_le_mul (hw_sq 1) h1_b (variance_nonneg _ _) zero_le_one
    have hvar_in : variance (fun ω =>
        ((n 0 : ℝ) / (totalSamples n : ℝ)) *
          (sampleMeanSq n (fun p => X p ω) 0 - sampleMean n (fun p => X p ω) 0 ^ 2) +
        ((n 1 : ℝ) / (totalSamples n : ℝ)) *
          (sampleMeanSq n (fun p => X p ω) 1 - sampleMean n (fun p => X p ω) 1 ^ 2)) P ≤
        4 * ((M₄ + (96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2)) / (n 0 : ℝ) +
          (M₄ + (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2)) / (n 1 : ℝ)) := by
      have hsum' : variance (fun ω =>
          ((n 0 : ℝ) / (totalSamples n : ℝ)) *
            (sampleMeanSq n (fun p => X p ω) 0 - sampleMean n (fun p => X p ω) 0 ^ 2) +
          ((n 1 : ℝ) / (totalSamples n : ℝ)) *
            (sampleMeanSq n (fun p => X p ω) 1 - sampleMean n (fun p => X p ω) 1 ^ 2)) P ≤
          2 * ((n 0 : ℝ) / (totalSamples n : ℝ)) ^ 2 *
            variance (fun ω => sampleMeanSq n (fun p => X p ω) 0 -
              sampleMean n (fun p => X p ω) 0 ^ 2) P +
          2 * ((n 1 : ℝ) / (totalSamples n : ℝ)) ^ 2 *
            variance (fun ω => sampleMeanSq n (fun p => X p ω) 1 -
              sampleMean n (fun p => X p ω) 1 ^ 2) P := hsum
      linarith
    exact (mul_le_mul_of_nonneg_left hvar_in (sq_nonneg s)).trans_eq (by ring)
  · rw [variance_congr haeB, variance_const_mul]
    have hsum := variance_linear_comb_le hM1sq_0 hM1sq_1 1 1
    simp only [one_mul, one_pow, mul_one] at hsum
    have hcoef_bd : 0 ≤ coef ∧ coef ≤ 1 := ⟨by dsimp only [coef]; positivity, hcoef⟩
    have hcoef_sq : (s * coef) ^ 2 ≤ s ^ 2 := by
      have hc2 : coef ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hc2 (sq_nonneg s)).trans_eq (mul_one _)
    have h0_b := hp0.2.2.2.2.1; have h1_b := hp1.2.2.2.2.1
    have hvar_sum : variance (fun ω => sampleMean n (fun p => X p ω) 0 ^ 2 +
        sampleMean n (fun p => X p ω) 1 ^ 2) P ≤
        2 * ((96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2) / (n 0 : ℝ) +
          (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2) / (n 1 : ℝ)) := by linarith
    have hle := mul_le_mul hcoef_sq hvar_sum (variance_nonneg _ _) (sq_nonneg s)
    linarith

/-- Under `IsSignSeparated1D X`, all entries in class `c` share a strict sign, so
`sampleMeanSq n X c ≤ (n c : ℝ) * sampleMean n X c ^ 2`. -/
theorem sampleMeanSq_le_card_mul_sampleMean_sq_of_signSeparated {n : Fin 2 → ℕ}
    {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X)
    (c : Fin 2) (hc : 0 < n c) :
    sampleMeanSq n X c ≤ (n c : ℝ) * sampleMean n X c ^ 2 :=
  sampleMeanSq_le_card_mul_sampleMean_sq_of_signSeparated_aux
    (fun i => (hsep.1 i).le) (fun j => (hsep.2 j).le) c hc

/-- Under $\sigma_w \ne 0$, positive class sizes `∀ c, 0 < n c`, and sign separation
`IsSignSeparated1D X`, `kernelNc1 n (relu1DKernel σ_w) X` satisfies
$0 \le \mathcal{N}\mathcal{C}_1 \le 4 N$. -/
theorem kernelNc1_relu1D_nonneg_and_le {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X) :
    0 ≤ kernelNc1 n (relu1DKernel σ_w) X ∧
      kernelNc1 n (relu1DKernel σ_w) X ≤ 4 * (totalSamples n : ℝ) := by
  set s := σ_w ^ 2 / 2
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hN_eq : (totalSamples n : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := cast_totalSamples_two n
  have hN_pos : (0 : ℝ) < (totalSamples n : ℝ) := Nat.cast_pos.mpr (totalSamples_pos two_pos hn)
  have hd0 := sampleMean_sq_le_sampleMeanSq X 0 (hn 0)
  have hd1 := sampleMean_sq_le_sampleMeanSq X 1 (hn 1)
  have hm0_le := sampleMeanSq_le_card_mul_sampleMean_sq_of_signSeparated hsep 0 (hn 0)
  have hm1_le := sampleMeanSq_le_card_mul_sampleMean_sq_of_signSeparated hsep 1 (hn 1)
  set M1sq : ℝ := sampleMean n X 0 ^ 2 + sampleMean n X 1 ^ 2
  have hM1sq_nn : 0 ≤ M1sq := by dsimp only [M1sq]; positivity
  have hW_nn : 0 ≤ kernelTraceWithin n (relu1DKernel σ_w) X := by
    rw [kernelTraceWithin_relu1D_eq_of_signSeparated hσ hn hsep]
    exact mul_nonneg hs_pos.le (add_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr hd0))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hd1)))
  have hB_nn : 0 ≤ kernelTraceBetween n (relu1DKernel σ_w) X := by
    rw [kernelTraceBetween_relu1D_eq_of_signSeparated hσ hn hsep]; positivity
  have hB_ge : s * (1 / 4) * M1sq ≤ kernelTraceBetween n (relu1DKernel σ_w) X := by
    rw [kernelTraceBetween_relu1D_eq_of_signSeparated hσ hn hsep]
    have hcoef :
        (1 / 4 : ℝ) ≤ ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), hN_eq]; nlinarith [sq_nonneg ((n 0 : ℝ) - (n 1 : ℝ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hs_pos.le) hM1sq_nn
  have hc_le (c : Fin 2) (hmc : sampleMeanSq n X c ≤ (n c : ℝ) * sampleMean n X c ^ 2) :
      ((n c : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X c - sampleMean n X c ^ 2) ≤
        (totalSamples n : ℝ) * sampleMean n X c ^ 2 := by
    have hsub : sampleMeanSq n X c - sampleMean n X c ^ 2 ≤ (n c : ℝ) * sampleMean n X c ^ 2 := by
      linarith [sq_nonneg (sampleMean n X c)]
    have hm := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (n c : ℝ) / (totalSamples n : ℝ))
    refine hm.trans ?_
    have hnsq : ((n c : ℝ) / (totalSamples n : ℝ)) * (n c : ℝ) ≤ (totalSamples n : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos, hN_eq]
      have h0 : (0 : ℝ) ≤ (n 0 : ℝ) := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (n 1 : ℝ) := Nat.cast_nonneg _
      fin_cases c
      · change (n 0 : ℝ) * (n 0 : ℝ) ≤ ((n 0 : ℝ) + (n 1 : ℝ)) * ((n 0 : ℝ) + (n 1 : ℝ))
        nlinarith
      · change (n 1 : ℝ) * (n 1 : ℝ) ≤ ((n 0 : ℝ) + (n 1 : ℝ)) * ((n 0 : ℝ) + (n 1 : ℝ))
        nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnsq (sq_nonneg _)
  have hW_le : kernelTraceWithin n (relu1DKernel σ_w) X ≤ s * (totalSamples n : ℝ) * M1sq := by
    rw [kernelTraceWithin_relu1D_eq_of_signSeparated hσ hn hsep]
    calc s * (((n 0 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 0 - sampleMean n X 0 ^ 2) +
          ((n 1 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 1 - sampleMean n X 1 ^ 2))
        ≤ s * ((totalSamples n : ℝ) * sampleMean n X 0 ^ 2 +
            (totalSamples n : ℝ) * sampleMean n X 1 ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (hc_le 0 hm0_le) (hc_le 1 hm1_le)) hs_pos.le
      _ = s * (totalSamples n : ℝ) * M1sq := by dsimp only [M1sq]; ring
  have hmul :
      kernelTraceWithin n (relu1DKernel σ_w) X ≤
        4 * (totalSamples n : ℝ) * kernelTraceBetween n (relu1DKernel σ_w) X := by
    calc kernelTraceWithin n (relu1DKernel σ_w) X
        ≤ s * (totalSamples n : ℝ) * M1sq := hW_le
      _ = (4 * (totalSamples n : ℝ)) * (s * (1 / 4) * M1sq) := by ring
      _ ≤ (4 * (totalSamples n : ℝ)) * kernelTraceBetween n (relu1DKernel σ_w) X :=
          mul_le_mul_of_nonneg_left hB_ge (by positivity)
  refine ⟨by rw [kernelNc1_def]; exact div_nonneg hW_nn hB_nn, ?_⟩
  rw [kernelNc1_def]
  exact div_le_of_le_mul₀ hB_nn (by positivity) hmul

/-- Proportional-class convergence of the full expected $\mathcal{N}\mathcal{C}_1$ ratio
$\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP})]$ under proportional sample counts
`![a * m, b * m]` ($a, b > 0$) on a sign-separated ensemble with uniformly bounded fourth moments
$\mathbb{E}[X_{m,p}^4] \le M_4$ (covering unbounded sign-conditioned Gaussian ensembles). -/
theorem tendsto_integral_kernelNc1_relu1D_proportional_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![a * m, b * m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ 0 ∨ μ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      ∫ ω, kernelNc1 ![a * m, b * m] (relu1DKernel σ_w) (fun p => X m p ω) ∂(P m))
      atTop
      (𝓝 (2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 ^ 2 + μ 1 ^ 2)))) := by
  let W : (m : ℕ) → Ω m → ℝ :=
    fun m ω => kernelTraceWithin ![a * m, b * m] (relu1DKernel σ_w) (fun p => X m p ω)
  let B : (m : ℕ) → Ω m → ℝ :=
    fun m ω => kernelTraceBetween ![a * m, b * m] (relu1DKernel σ_w) (fun p => X m p ω)
  let V₁ : Fin 2 → ℝ := fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2)
  let V₂ : Fin 2 → ℝ := fun c => (σ_w ^ 2 / 2) * μ c ^ 2
  let A : ℝ := a; let B_c : ℝ := b
  have hA : 0 < A := Nat.cast_pos.mpr ha
  have hBc : 0 < B_c := Nat.cast_pos.mpr hb
  have hAB : 0 < A + B_c := by positivity
  have hAB2 : 0 < A ^ 2 + B_c ^ 2 := by positivity
  have hμ_sq_pos : 0 < μ 0 ^ 2 + μ 1 ^ 2 := by
    rcases hμ with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (μ 1)]
    · linarith [sq_nonneg (μ 0), sq_pos_of_ne_zero h1]
  let s : ℝ := σ_w ^ 2 / 2
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  let μ_W : ℝ := s * ((A * σ 0 ^ 2 + B_c * σ 1 ^ 2) / (A + B_c))
  let μ_B : ℝ := s * (((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2)) * (μ 0 ^ 2 + μ 1 ^ 2))
  have hμB_pos : 0 < μ_B := by dsimp only [μ_B]; positivity
  have hn_pos (m : ℕ) (hm : 1 ≤ m) : ∀ c : Fin 2, 0 < (![a * m, b * m] : Fin 2 → ℕ) c := by
    have hm0 : 0 < m := hm; intro c; fin_cases c <;> simp [ha, hb, hm0]
  have hmeas (m : ℕ) (p : _) : AEMeasurable (X m p) (P m) := (hmem4 m p).aemeasurable
  have hmom (m : ℕ) : HasTwoClassKernelMoments (P m) ![a * m, b * m] (relu1DKernel σ_w)
      (fun p ω => X m p ω) V₁ V₂ 0 :=
    hasTwoClassKernelMoments_relu1D_of_signSeparated_rv hσ_w (X m) (hindep m) (hsep m)
      (fun p => (hmem4 m p).mono_exponent (by norm_num)) (hmean m) (hvar m)
  have hEW : Tendsto (fun m : ℕ => ∫ ω, W m ω ∂(P m)) atTop (𝓝 μ_W) := by
    simp_rw [show ∀ m, (∫ ω, W m ω ∂(P m)) = exactExpectedTraceWithin ![a * m, b * m] V₁ V₂ from
      fun m => integral_kernelTraceWithin (hmom m)]
    refine ((tendsto_sub_mul_natCast_inv ((A * σ 0 ^ 2 + B_c * σ 1 ^ 2) / (A + B_c))
      ((σ 0 ^ 2 + σ 1 ^ 2) / (A + B_c))).const_mul s).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [exactExpectedTraceWithin_relu_eq σ_w (hn_pos m hm) μ σ]
    simp only [Fin.sum_univ_two, totalSamples_prop_counts, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_mul, s, A, B_c]; field_simp [hAB.ne', hm_ne]; ring
  have hEB : Tendsto (fun m : ℕ => ∫ ω, B m ω ∂(P m)) atTop (𝓝 μ_B) := by
    simp_rw [show ∀ m, (∫ ω, B m ω ∂(P m)) = exactExpectedTraceBetween ![a * m, b * m] V₁ V₂ 0 from
      fun m => integral_kernelTraceBetween (hmom m)]
    let cB : ℝ := σ 0 ^ 2 * (1 / (2 * A) - 1 / (A + B_c) + A / (A + B_c) ^ 2) +
      σ 1 ^ 2 * (1 / (2 * B_c) - 1 / (A + B_c) + B_c / (A + B_c) ^ 2)
    refine ((tendsto_add_mul_natCast_inv (((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2)) *
      (μ 0 ^ 2 + μ 1 ^ 2)) cB).const_mul s).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [exactExpectedTraceBetween_relu_eq σ_w (hn_pos m hm) μ σ]
    simp only [Fin.sum_univ_two, totalSamples_prop_counts, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_mul, s, cB, A, B_c]
    field_simp [hA.ne', hBc.ne', hAB.ne', hm_ne]
  have htr (m : ℕ) (hm : 1 ≤ m) :=
    relu1D_trace_props (hn_pos m hm) hσ_w (hindep m) (hsep m) (hmem4 m) (hmom4 m) (hmean m) (hvar m)
  have hVW : Tendsto (fun m => variance (W m) (P m)) atTop (𝓝 0) := by
    refine tendsto_variance_zero_of_le_const_mul_inv P W
      (4 * s ^ 2 *
        ((M₄ + (96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2)) / A +
          (M₄ + (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2)) / B_c)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hv := (htr m hm).2.2.1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul, s, A, B_c] at hv ⊢
    exact hv.trans_eq (by field_simp [hA.ne', hBc.ne', hm_ne])
  have hVB : Tendsto (fun m => variance (B m) (P m)) atTop (𝓝 0) := by
    refine tendsto_variance_zero_of_le_const_mul_inv P B
      (2 * s ^ 2 *
        ((96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2) / A +
          (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2) / B_c)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hv := (htr m hm).2.2.2
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul, s, A, B_c] at hv ⊢
    exact hv.trans_eq (by field_simp [hA.ne', hBc.ne', hm_ne])
  have hB_meas (m : ℕ) := (aestronglyMeasurable_relu1D_traces hσ_w (hmeas m) (hsep m)).2
  have hratio_bd : ∀ᶠ m in atTop, ∀ᵐ ω ∂(P m), |W m ω / B m ω| ≤ (4 * (A + B_c)) * (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    filter_upwards [hsep m] with ω hω
    have hbd_ω := kernelNc1_relu1D_nonneg_and_le hσ_w (hn_pos m hm) hω
    have hnc1_eq :
        W m ω / B m ω =
          kernelNc1 ![a * m, b * m] (relu1DKernel σ_w) (fun p => X m p ω) :=
      rfl
    rw [hnc1_eq, abs_of_nonneg hbd_ω.1]
    exact hbd_ω.2.trans_eq (by rw [totalSamples_prop_counts]; dsimp only [A, B_c]; ring)
  have htail : Tendsto (fun m : ℕ =>
      (m : ℝ) * (P m).real {ω | (hB_meas m).mk (B m) ω < μ_B / 4}) atTop (𝓝 0) := by
    let ε₀ : ℝ := Real.sqrt ((μ 0 ^ 2 + μ 1 ^ 2) / 8)
    have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
    have hclass_tail (c : Fin 2) {k : ℕ} (hk : 0 < k)
        (hc_eq : ∀ m, (![a * m, b * m] : Fin 2 → ℕ) c = k * m) :
        Tendsto (fun m : ℕ => (m : ℝ) * (P m).real
          {ω | ε₀ ≤ |sampleMean ![a * m, b * m] (fun p => X m p ω) c - μ c|})
          atTop (𝓝 0) := by
      let Y : (m : ℕ) → Fin (k * m) → Ω m → ℝ :=
        fun m i ω => X m ⟨c, i.cast (hc_eq m).symm⟩ ω
      have hY_indep (m : ℕ) : iIndepFun (fun i ω => Y m i ω) (P m) :=
        (hindep m).precomp (g := fun i : Fin (k * m) =>
          (⟨c, i.cast (hc_eq m).symm⟩ :
            (c' : Fin 2) × Fin ((![a * m, b * m] : Fin 2 → ℕ) c')))
          fun i j hij => by
            have hcast : i.cast (hc_eq m).symm = j.cast (hc_eq m).symm :=
              eq_of_heq (Sigma.mk.inj_iff.mp hij).2
            exact Fin.ext (by simpa using congrArg Fin.val hcast)
      have ht := tendsto_mul_measureReal_avg_sub_ge_zero_of_fourth_moment P hk Y hε₀_pos
        hY_indep (fun m i => hmem4 m _) (fun m i => hmom4 m _) (fun m i => hmean m c _)
      refine ht.congr fun m => ?_
      congr 2; ext ω
      simp only [Set.mem_ofPred_eq, sampleMean_def, Y]
      have hsum : (∑ i : Fin (k * m), X m ⟨c, i.cast (hc_eq m).symm⟩ ω) =
          ∑ i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c), X m ⟨c, i⟩ ω := by
        refine Finset.sum_equiv (Fin.castOrderIso (hc_eq m).symm).toEquiv
          (fun _ => by simp) (fun i _ => by rfl)
      have hcast_eq : (((![a * m, b * m] : Fin 2 → ℕ) c : ℕ) : ℝ) = ((k * m : ℕ) : ℝ) :=
        congrArg Nat.cast (hc_eq m)
      rw [hsum, hcast_eq]
    have ht0 := hclass_tail 0 ha (fun _ => rfl)
    have ht1 := hclass_tail 1 hb (fun _ => rfl)
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (by simpa using ht0.add ht1)
    filter_upwards [eventually_ge_atTop 1] with m hm
    let S₀ : Set (Ω m) := {ω | ε₀ ≤ |sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0|}
    let S₁ : Set (Ω m) := {ω | ε₀ ≤ |sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1|}
    have hsub_ae : {ω | (hB_meas m).mk (B m) ω < μ_B / 4} ≤ᵐ[P m] (S₀ ∪ S₁) := by
      filter_upwards [(hB_meas m).ae_eq_mk, hsep m] with ω hmk hsep_ω hlt
      have hB_lt : B m ω < μ_B / 4 := by
        have hlt' : (hB_meas m).mk (B m) ω < μ_B / 4 := hlt
        linarith
      dsimp only [B] at hB_lt
      rw [kernelTraceBetween_relu1D_eq_of_signSeparated hσ_w (hn_pos m hm) hsep_ω] at hB_lt
      have hcoef_eq :
          ((((![a * m, b * m] : Fin 2 → ℕ) 0 : ℝ) ^ 2 +
            ((![a * m, b * m] : Fin 2 → ℕ) 1 : ℝ) ^ 2) /
              (2 * (totalSamples ![a * m, b * m] : ℝ) ^ 2)) =
            (A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2) := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [totalSamples_prop_counts]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul, A, B_c]
        field_simp [hAB.ne', hm_ne]
      rw [hcoef_eq] at hB_lt
      have hpre_pos : 0 < s * ((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2)) := by positivity
      have hsum_lt :
          sampleMean ![a * m, b * m] (fun p => X m p ω) 0 ^ 2 +
            sampleMean ![a * m, b * m] (fun p => X m p ω) 1 ^ 2 <
              (μ 0 ^ 2 + μ 1 ^ 2) / 4 := by
        have hB_lt' :
            (s * ((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2))) *
              (sampleMean ![a * m, b * m] (fun p => X m p ω) 0 ^ 2 +
                sampleMean ![a * m, b * m] (fun p => X m p ω) 1 ^ 2) <
            (s * ((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2))) * ((μ 0 ^ 2 + μ 1 ^ 2) / 4) := by
          dsimp only [μ_B, s] at hB_lt ⊢
          linarith
        exact lt_of_mul_lt_mul_of_nonneg_left hB_lt' hpre_pos.le
      have hdev_sq :
          (μ 0 ^ 2 + μ 1 ^ 2) / 4 <
            (sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0) ^ 2 +
              (sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1) ^ 2 := by
        nlinarith [sq_nonneg (2 * sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0),
          sq_nonneg (2 * sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1)]
      rcases lt_or_ge ((μ 0 ^ 2 + μ 1 ^ 2) / 8)
          ((sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0) ^ 2) with h0 | h0
      · exact Or.inl (by
          dsimp only [S₀]; simp only [Set.mem_ofPred_eq, ε₀]
          exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; exact h0.le⟩)
      · exact Or.inr (by
          dsimp only [S₁]; simp only [Set.mem_ofPred_eq, ε₀]
          exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; linarith⟩)
    have hreal_le : (P m).real {ω | (hB_meas m).mk (B m) ω < μ_B / 4} ≤
        (P m).real S₀ + (P m).real S₁ :=
      (ENNReal.toReal_mono (measure_ne_top (P m) _) (measure_mono_ae hsub_ae)).trans
        (measureReal_union_le S₀ S₁)
    calc (m : ℝ) * (P m).real {ω | (hB_meas m).mk (B m) ω < μ_B / 4}
        ≤ (m : ℝ) * ((P m).real S₀ + (P m).real S₁) :=
          mul_le_mul_of_nonneg_left hreal_le (Nat.cast_nonneg m)
      _ = (m : ℝ) * (P m).real S₀ + (m : ℝ) * (P m).real S₁ := by ring
  have hlim_eq :
      2 * (A + B_c) * (A * σ 0 ^ 2 + B_c * σ 1 ^ 2) / ((A ^ 2 + B_c ^ 2) * (μ 0 ^ 2 + μ 1 ^ 2)) =
        μ_W / μ_B := by
    dsimp only [μ_W, μ_B]; field_simp [hs_pos.ne', hAB.ne', hAB2.ne', hμ_sq_pos.ne']
  rw [hlim_eq]
  simpa only [kernelNc1_def] using
    tendsto_integral_ratio_of_linear_bound_and_tail P W B
      ((eventually_ge_atTop 1).mono fun m hm => (htr m hm).1)
      ((eventually_ge_atTop 1).mono fun m hm => (htr m hm).2.1)
      hB_meas hratio_bd hμB_pos hEW hEB hVW hVB htail

private lemma integral_kernelNc1_cast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n₁ n₂ : Fin 2 → ℕ} (hn : n₁ = n₂) (Q : ℝ → ℝ → ℝ)
    (X : ((c : Fin 2) × Fin (n₂ c)) → Ω → ℝ) :
    (∫ ω, kernelNc1 n₁ Q (fun p => X ⟨p.1, p.2.cast (congrFun hn p.1)⟩ ω) ∂P) =
      ∫ ω, kernelNc1 n₂ Q (fun p => X p ω) ∂P := by subst hn; rfl

private lemma iIndepFun_cast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n₁ n₂ : Fin 2 → ℕ} (hn : n₁ = n₂) (X : ((c : Fin 2) × Fin (n₂ c)) → Ω → ℝ)
    (h : iIndepFun (fun p ω => X p ω) P) :
    iIndepFun (fun (p : (c : Fin 2) × Fin (n₁ c)) ω =>
      X ⟨p.1, p.2.cast (congrFun hn p.1)⟩ ω) P := by subst hn; exact h

private lemma isSignSeparated1D_cast {n₁ n₂ : Fin 2 → ℕ} (hn : n₁ = n₂)
    {X : ((c : Fin 2) × Fin (n₂ c)) → ℝ} (h : IsSignSeparated1D X) :
    IsSignSeparated1D (fun (p : (c : Fin 2) × Fin (n₁ c)) =>
      X ⟨p.1, p.2.cast (congrFun hn p.1)⟩) := by subst hn; exact h

/-- Proportional-class convergence of the full expected $\mathcal{N}\mathcal{C}_1$ ratio
$\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{NTK})]$ for 1D zero-bias $\mathrm{ReLU}$
NTK kernels under uniform fourth-moment bounds and almost-sure sign separation. -/
theorem tendsto_integral_kernelNc1_ntkRelu1D_proportional_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![a * m, b * m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ 0 ∨ μ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      ∫ ω, kernelNc1 ![a * m, b * m] (ntkRelu1DKernel σ_w) (fun p => X m p ω) ∂(P m))
      atTop
      (𝓝 (2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 ^ 2 + μ 1 ^ 2)))) := by
  simp_rw [fun m => integral_kernelNc1_ntkRelu1D_eq_relu1D (P m) σ_w (X m)]
  exact tendsto_integral_kernelNc1_relu1D_proportional_atTop P ha hb X hσ_w hμ hindep hsep
    hmem4 hmom4 hmean hvar

/-- Balanced-class ($n_0 = n_1 = m \to \infty$) convergence of the full expected
$\mathcal{N}\mathcal{C}_1$ ratio $\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP})]$
to $2(\sigma_0^2 + \sigma_1^2) / (\mu_0^2 + \mu_1^2)$ on a sign-separated ensemble with uniformly
bounded fourth moments. -/
theorem tendsto_integral_kernelNc1_relu1D_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ 0 ∨ μ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      ∫ ω, kernelNc1 ![m, m] (relu1DKernel σ_w) (fun p => X m p ω) ∂(P m))
      atTop (𝓝 (2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  have hμ_sq_pos : 0 < μ 0 ^ 2 + μ 1 ^ 2 := by
    rcases hμ with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (μ 1)]
    · linarith [sq_nonneg (μ 0), sq_pos_of_ne_zero h1]
  have h1m (m : ℕ) : (![1 * m, 1 * m] : Fin 2 → ℕ) = ![m, m] := by simp
  let X' : (m : ℕ) → ((c : Fin 2) × Fin ((![1 * m, 1 * m] : Fin 2 → ℕ) c)) → Ω m → ℝ :=
    fun m (p : (c : Fin 2) × Fin ((![1 * m, 1 * m] : Fin 2 → ℕ) c)) ω =>
      X m ⟨p.1, p.2.cast (congrFun (h1m m) p.1)⟩ ω
  have h := tendsto_integral_kernelNc1_relu1D_proportional_atTop P zero_lt_one zero_lt_one
    X' hσ_w hμ (fun m => iIndepFun_cast (P m) (h1m m) (X m) (hindep m))
    (fun m => (hsep m).mono fun _ hω => isSignSeparated1D_cast (h1m m) hω)
    (fun m _ => hmem4 m _) (fun m _ => hmom4 m _) (fun m c _ => hmean m c _)
    (fun m c _ => hvar m c _)
  have hlim :
      2 * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) * σ 0 ^ 2 + ((1 : ℕ) : ℝ) * σ 1 ^ 2) /
        ((((1 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) * (μ 0 ^ 2 + μ 1 ^ 2)) =
      2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2) := by
    simp only [Nat.cast_one]; field_simp [hμ_sq_pos.ne']
  have hfun :
      (fun m : ℕ =>
        ∫ ω, kernelNc1 ![1 * m, 1 * m] (relu1DKernel σ_w) (fun p => X' m p ω) ∂(P m)) =
      fun m : ℕ =>
        ∫ ω, kernelNc1 ![m, m] (relu1DKernel σ_w) (fun p => X m p ω) ∂(P m) :=
    funext fun m => integral_kernelNc1_cast (P m) (h1m m) (relu1DKernel σ_w) (X m)
  rwa [hfun, hlim] at h

/-- Balanced-class ($n_0 = n_1 = m \to \infty$) convergence of the full expected
$\mathcal{N}\mathcal{C}_1$ ratio $\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{NTK})]$
to $2(\sigma_0^2 + \sigma_1^2) / (\mu_0^2 + \mu_1^2)$ on a sign-separated ensemble with uniformly
bounded fourth moments. -/
theorem tendsto_integral_kernelNc1_ntkRelu1D_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ 0 ∨ μ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      ∫ ω, kernelNc1 ![m, m] (ntkRelu1DKernel σ_w) (fun p => X m p ω) ∂(P m))
      atTop (𝓝 (2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  simp_rw [fun m => integral_kernelNc1_ntkRelu1D_eq_relu1D (P m) σ_w (X m)]
  exact tendsto_integral_kernelNc1_relu1D_atTop P X hσ_w hμ hindep hsep hmem4 hmom4 hmean hvar

/-! ### Balanced Specialization, Cross-Mean Sign Mismatch, and Unbounded Gaussian Witness -/

/-- Under balanced class counts `n = ![m, m]` ($m > 0$) and nonzero class means
$\mu_0^2 + \mu_1^2 \ne 0$, `reluLeadingNc1` simplifies to
$2(\sigma_0^2 + \sigma_1^2) / (\mu_0^2 + \mu_1^2)$. -/
theorem reluLeadingNc1_balanced {m : ℕ} (hm : 0 < m) {μ : Fin 2 → ℝ}
    (hμ : μ 0 ≠ 0 ∨ μ 1 ≠ 0) (σ : Fin 2 → ℝ) :
    reluLeadingNc1 ![m, m] μ σ = 2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμ_sq : μ 0 ^ 2 + μ 1 ^ 2 ≠ 0 := by
    rcases hμ with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (μ 1)]
    · linarith [sq_nonneg (μ 0), sq_pos_of_ne_zero h1]
  have htot : (totalSamples ![m, m] : ℝ) = 2 * (m : ℝ) := by
    rw [cast_totalSamples_two]; simp; ring
  have hden_eq :
      (∑ c : Fin 2,
          (μ c ^ 2 / 2 - (![m, m] c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples ![m, m] : ℝ) ^ 2)) =
        (μ 0 ^ 2 + μ 1 ^ 2) / 4 := by
    simp only [Fin.sum_univ_two, htot, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm_ne]; ring
  have hden_ne : (μ 0 ^ 2 + μ 1 ^ 2) / 4 ≠ 0 := div_ne_zero hμ_sq (by norm_num)
  rw [reluLeadingNc1_def, hden_eq, div_eq_div_iff hden_ne hμ_sq]
  simp only [Fin.sum_univ_two, htot, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm_ne]; ring

/-- Under balanced class counts `n = ![m, m]` ($m > 0$) and distinct class means $\mu_0 \ne \mu_1$,
`reluPaperMainTextNc1` simplifies to $2(\sigma_0^2 + \sigma_1^2) / (\mu_0 - \mu_1)^2$. -/
theorem reluPaperMainTextNc1_balanced {m : ℕ} (hm : 0 < m) {μ : Fin 2 → ℝ}
    (hμ : μ 0 ≠ μ 1) (σ : Fin 2 → ℝ) :
    reluPaperMainTextNc1 ![m, m] μ σ = 2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 - μ 1) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiff : (μ 0 - μ 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμ)
  have htot : (totalSamples ![m, m] : ℝ) = 2 * (m : ℝ) := by
    rw [cast_totalSamples_two]; simp; ring
  have hden_eq :
      ((∑ c : Fin 2, (μ c ^ 2 / 2 -
          (![m, m] c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples ![m, m] : ℝ) ^ 2)) -
        (2 / (totalSamples ![m, m] : ℝ) ^ 2) *
          ((![m, m] 0 : ℝ) * μ 0 * ((![m, m] 1 : ℝ) * μ 1))) =
        (μ 0 - μ 1) ^ 2 / 4 := by
    simp only [Fin.sum_univ_two, htot, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm_ne]; ring
  have hden_ne : (μ 0 - μ 1) ^ 2 / 4 ≠ 0 := div_ne_zero hdiff (by norm_num)
  rw [reluPaperMainTextNc1_def, hden_eq, div_eq_div_iff hden_ne hdiff]
  simp only [Fin.sum_univ_two, htot, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm_ne]; ring

/-- Whenever $\mu_0 < 0 < \mu_1$ and $\sigma_0^2 + \sigma_1^2 > 0$, `reluPaperMainTextNc1`
strictly underestimates `reluLeadingNc1` on any balanced dataset `n = ![m, m]` ($m > 0$). -/
theorem reluPaperMainTextNc1_lt_reluLeadingNc1_of_opposite_signs {m : ℕ} (hm : 0 < m)
    {μ σ : Fin 2 → ℝ} (hμ0 : μ 0 < 0) (hμ1 : 0 < μ 1) (hσ : σ 0 ≠ 0 ∨ σ 1 ≠ 0) :
    reluPaperMainTextNc1 ![m, m] μ σ < reluLeadingNc1 ![m, m] μ σ := by
  rw [reluPaperMainTextNc1_balanced hm (hμ0.trans hμ1).ne,
    reluLeadingNc1_balanced hm (Or.inl hμ0.ne)]
  have hnum : 0 < 2 * (σ 0 ^ 2 + σ 1 ^ 2) := by
    rcases hσ with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (σ 1)]
    · linarith [sq_nonneg (σ 0), sq_pos_of_ne_zero h1]
  have hden1 : 0 < μ 0 ^ 2 + μ 1 ^ 2 := by
    linarith [sq_pos_of_ne_zero hμ0.ne, sq_pos_of_ne_zero hμ1.ne']
  have hprod_neg : μ 0 * μ 1 < 0 := mul_neg_of_neg_of_pos hμ0 hμ1
  exact div_lt_div_of_pos_left hnum hden1 (by nlinarith)

/-- Explicit counterexample witness to the cross-mean denominator discrepancy: for
$\mu = (-2, 2)$, $\sigma = (1/2, 1/2)$, and $n = (m, m)$ ($m > 0$), `reluLeadingNc1` equals
$1 / 8$ whereas `reluPaperMainTextNc1` equals $1 / 16$. -/
theorem exists_relu_section5_eq12_mismatch :
    ∃ (μ σ : Fin 2 → ℝ),
      μ = ![-2, 2] ∧ σ = ![1 / 2, 1 / 2] ∧
      μ 0 < 0 ∧ 0 < μ 1 ∧
      ∀ {m : ℕ}, 0 < m →
        reluLeadingNc1 ![m, m] μ σ = 1 / 8 ∧
        reluPaperMainTextNc1 ![m, m] μ σ = 1 / 16 := by
  refine ⟨![-2, 2], ![1 / 2, 1 / 2], rfl, rfl, by norm_num, by norm_num, fun {m} hm => ?_⟩
  rw [reluLeadingNc1_balanced hm (Or.inl (by norm_num)),
    reluPaperMainTextNc1_balanced hm (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Shifted half-normal coordinate law on $(-\infty, -2]$ (for class `0`) or $[2, \infty)$ (for
class `1`), defined as the pushforward of `gaussianReal 0 1` under `z ↦ -(2 + |z|)` or
`z ↦ 2 + |z|`. -/
def shiftedHalfNormalLaw (c : Fin 2) : Measure ℝ :=
  (gaussianReal 0 1).map (fun z : ℝ => if c = 0 then -(2 + |z|) else 2 + |z|)

/-- Probability-measure instance for `shiftedHalfNormalLaw`. -/
instance instIsProbabilityMeasureShiftedHalfNormalLaw (c : Fin 2) :
    IsProbabilityMeasure (shiftedHalfNormalLaw c) := by
  have hg : Measurable (fun z : ℝ => if c = 0 then -(2 + |z|) else 2 + |z|) := by
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]; exact (measurable_const.add continuous_abs.measurable).neg
    · simp only [hc, ↓reduceIte]; exact measurable_const.add continuous_abs.measurable
  refine ⟨?_⟩
  rw [shiftedHalfNormalLaw, Measure.map_apply hg MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Every coordinate law `shiftedHalfNormalLaw c` is genuinely unbounded: for every threshold
$R \in \mathbb{R}$, the tail `{x | R < |x|}` has strictly positive probability. -/
theorem shiftedHalfNormalLaw_unbounded (c : Fin 2) (R : ℝ) :
    0 < (shiftedHalfNormalLaw c).real {x : ℝ | R < |x|} := by
  let g : ℝ → ℝ := fun z => if c = 0 then -(2 + |z|) else 2 + |z|
  have hg_meas : Measurable g := by
    by_cases hc : c = 0
    · simp only [g, hc, ↓reduceIte]; exact (measurable_const.add continuous_abs.measurable).neg
    · simp only [g, hc, ↓reduceIte]; exact measurable_const.add continuous_abs.measurable
  let s : ℝ := max 0 R
  have hs_nn : 0 ≤ s := le_max_left 0 R
  have hsub : (fun z : ℝ => |z|) ⁻¹' Set.Ioi s ⊆ g ⁻¹' {x : ℝ | R < |x|} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq] at hz ⊢
    have hRs : R ≤ s := le_max_right 0 R
    have habs_g : |g z| = 2 + |z| := by
      dsimp only [g]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte]; rw [abs_neg, abs_of_nonneg (by positivity)]
      · simp only [hc, ↓reduceIte]; rw [abs_of_nonneg (by positivity)]
    rw [habs_g]; linarith
  have hmeas_set : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hmap_eq : (shiftedHalfNormalLaw c).real {x : ℝ | R < |x|} =
      (gaussianReal 0 1).real (g ⁻¹' {x : ℝ | R < |x|}) := by
    change ((gaussianReal 0 1).map g).real {x : ℝ | R < |x|} = _
    rw [measureReal_def, measureReal_def, Measure.map_apply hg_meas hmeas_set]
  have habs_eq : ((gaussianReal 0 1).map fun z => |z|).real (Set.Ioi s) =
      (gaussianReal 0 1).real ((fun z : ℝ => |z|) ⁻¹' Set.Ioi s) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply continuous_abs.measurable measurableSet_Ioi]
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (s + 1) :=
    gaussianPDFReal_pos (μ := 0) (v := 1) (s + 1) one_ne_zero
  have htail := TauCeti.Probability.gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi hs_nn
  rw [hmap_eq]
  exact hpdf_pos.trans_le (htail.trans (habs_eq.le.trans (measureReal_mono hsub)))

/-- Coordinate moments, fourth-moment integrability, and strict sign separation for
`shiftedHalfNormalLaw`: class `0` is supported on $(-\infty, -2]$ with mean
$-(2 + \sqrt{2/\pi})$, class `1` on $[2, \infty)$ with mean $2 + \sqrt{2/\pi}$, both have
variance $1 - 2/\pi$ and fourth moment at most $152$. -/
theorem shiftedHalfNormalLaw_props (c : Fin 2) :
    MemLp (id : ℝ → ℝ) 4 (shiftedHalfNormalLaw c) ∧
      (∫ x : ℝ, x ^ 4 ∂shiftedHalfNormalLaw c) ≤ 152 ∧
      (∫ x : ℝ, x ∂shiftedHalfNormalLaw c) =
        (if c = 0 then -(2 + Real.sqrt (2 / Real.pi)) else 2 + Real.sqrt (2 / Real.pi)) ∧
      variance (id : ℝ → ℝ) (shiftedHalfNormalLaw c) = 1 - 2 / Real.pi ∧
      (∀ᵐ x ∂shiftedHalfNormalLaw c, if c = 0 then x < 0 else 0 < x) := by
  let a0 : ℝ := Real.sqrt (2 / Real.pi)
  have ha0_eq : (∫ z : ℝ, |z| ∂gaussianReal 0 1) = a0 := by
    simpa [a0] using TauCeti.Probability.integral_abs_gaussianReal 1
  have ha0_sq : a0 ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  let g : ℝ → ℝ := fun z => if c = 0 then -(2 + |z|) else 2 + |z|
  have hg_meas : Measurable g := by
    by_cases hc : c = 0
    · simp only [g, hc, ↓reduceIte]; exact (measurable_const.add continuous_abs.measurable).neg
    · simp only [g, hc, ↓reduceIte]; exact measurable_const.add continuous_abs.measurable
  have hlaw_eq : shiftedHalfNormalLaw c = (gaussianReal 0 1).map g := rfl
  have hid_mem4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have habs_mem4 : MemLp (fun z : ℝ => |z|) 4 (gaussianReal 0 1) := hid_mem4.norm
  have hg_mem4 : MemLp g 4 (gaussianReal 0 1) := by
    have h2abs : MemLp (fun z : ℝ => (2 : ℝ) + |z|) 4 (gaussianReal 0 1) :=
      (memLp_const (2 : ℝ)).add habs_mem4
    by_cases hc : c = 0
    · simp only [g, hc, ↓reduceIte]; exact h2abs.neg
    · simp only [g, hc, ↓reduceIte]; exact h2abs
  have hcoord_mem4 : MemLp (id : ℝ → ℝ) 4 (shiftedHalfNormalLaw c) := by
    rw [hlaw_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hg_meas.aemeasurable).mpr hg_mem4
  have hgauss_sq : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hgauss_4 : (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hcoord_mom4 : (∫ x : ℝ, x ^ 4 ∂shiftedHalfNormalLaw c) ≤ 152 := by
    rw [hlaw_eq]
    have hmap := integral_map (μ := gaussianReal 0 1) (f := fun x : ℝ => x ^ 4)
      hg_meas.aemeasurable (measurable_id.pow_const 4).aestronglyMeasurable
    rw [hmap]
    have hpt (z : ℝ) : g z ^ 4 ≤ 128 + 8 * z ^ 4 := by
      have habs4 : |z| ^ 4 = z ^ 4 := by
        rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]; ring
      have hsq : g z ^ 4 = (2 + |z|) ^ 4 := by dsimp only [g]; split_ifs <;> ring
      rw [hsq]
      nlinarith [sq_nonneg (4 - |z| ^ 2), sq_nonneg (2 - |z|), sq_nonneg (|z| * (2 - |z|)),
        abs_nonneg z, habs4]
    have hg4_int : Integrable (fun z : ℝ => g z ^ 4) (gaussianReal 0 1) := by
      have h := hg_mem4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
      have heq : (fun z : ℝ => ‖g z‖ ^ 4) = fun z => g z ^ 4 := by
        funext z; rw [Real.norm_eq_abs, show |g z| ^ 4 = (|g z| ^ 2) ^ 2 by ring, sq_abs]; ring
      rwa [heq] at h
    have hz4_int : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
      have h := hid_mem4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
      have heq : (fun z : ℝ => ‖id z‖ ^ 4) = fun z => z ^ 4 := by
        funext z; rw [id_eq, Real.norm_eq_abs,
          show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]; ring
      rwa [heq] at h
    calc (∫ z : ℝ, g z ^ 4 ∂gaussianReal 0 1)
        ≤ ∫ z : ℝ, (128 + 8 * z ^ 4) ∂gaussianReal 0 1 :=
          integral_mono_ae hg4_int
            ((integrable_const _).add (hz4_int.const_mul 8)) (ae_of_all _ hpt)
      _ = 128 + 8 * (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) := by
          rw [integral_add (integrable_const _) (hz4_int.const_mul 8),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ = 152 := by rw [hgauss_4]; norm_num
  have hcoord_mean : (∫ x : ℝ, x ∂shiftedHalfNormalLaw c) =
      if c = 0 then -(2 + a0) else 2 + a0 := by
    rw [hlaw_eq]
    have hmap := integral_map (μ := gaussianReal 0 1) (f := fun x : ℝ => x)
      hg_meas.aemeasurable aestronglyMeasurable_id
    rw [hmap]
    have habs_int : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
      (habs_mem4.mono_exponent (by norm_num)).integrable one_le_two
    have hint2 : (∫ z : ℝ, (2 + |z|) ∂gaussianReal 0 1) = 2 + a0 := by
      rw [integral_add (integrable_const (2 : ℝ)) habs_int, integral_const, probReal_univ,
        one_smul, ha0_eq]
    by_cases hc : c = 0
    · simp only [g, hc, ↓reduceIte]; rw [integral_neg, hint2]
    · simp only [g, hc, ↓reduceIte]; exact hint2
  have hcoord_sq : (∫ x : ℝ, x ^ 2 ∂shiftedHalfNormalLaw c) = 5 + 4 * a0 := by
    rw [hlaw_eq]
    have hmap := integral_map (μ := gaussianReal 0 1) (f := fun x : ℝ => x ^ 2)
      hg_meas.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hmap]
    have habs_int : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
      (habs_mem4.mono_exponent (by norm_num)).integrable one_le_two
    have hsq_int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
      (hid_mem4.mono_exponent (by norm_num)).integrable_sq
    have h4_int : Integrable (fun z : ℝ => (4 : ℝ) + 4 * |z|) (gaussianReal 0 1) :=
      (integrable_const (4 : ℝ)).add (habs_int.const_mul 4)
    have hrew : (fun z : ℝ => g z ^ 2) = fun z => (4 + 4 * |z|) + z ^ 2 := by
      funext z; dsimp only [g]; split_ifs <;> nlinarith [sq_abs z]
    rw [hrew, integral_add h4_int hsq_int,
      integral_add (integrable_const (4 : ℝ)) (habs_int.const_mul 4), integral_const,
      probReal_univ, one_smul, integral_const_mul, ha0_eq, hgauss_sq]
    ring
  have hcoord_var : variance (id : ℝ → ℝ) (shiftedHalfNormalLaw c) = 1 - 2 / Real.pi := by
    rw [variance_eq_sub (hcoord_mem4.mono_exponent (by norm_num))]
    change (∫ x : ℝ, x ^ 2 ∂shiftedHalfNormalLaw c) - (∫ x : ℝ, x ∂shiftedHalfNormalLaw c) ^ 2 =
      1 - 2 / Real.pi
    rw [hcoord_sq, hcoord_mean]
    split_ifs <;> nlinarith [ha0_sq]
  have hsupp : ∀ᵐ x ∂shiftedHalfNormalLaw c, if c = 0 then x < 0 else 0 < x := by
    rw [hlaw_eq]
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
      have h1 : ∀ᵐ z ∂gaussianReal 0 1, g z < 0 :=
        ae_of_all _ fun z => by simp only [g, hc, ↓reduceIte]; linarith [abs_nonneg z]
      exact (ae_map_iff hg_meas.aemeasurable measurableSet_Iio).mpr h1
    · simp only [hc, ↓reduceIte]
      have h1 : ∀ᵐ z ∂gaussianReal 0 1, 0 < g z :=
        ae_of_all _ fun z => by simp only [g, hc, ↓reduceIte]; linarith [abs_nonneg z]
      exact (ae_map_iff hg_meas.aemeasurable measurableSet_Ioi).mpr h1
  exact ⟨hcoord_mem4, hcoord_mom4, hcoord_mean, hcoord_var, hsupp⟩

/-- Non-vacuity witness on a genuine **unbounded** continuous Gaussian-derived sign-separated
ensemble: class `0` is drawn from `-(2 + |Z|)` and class `1` from `2 + |Z|` with
$Z \sim \mathcal{N}(0, 1)$ (means $\mu = \mp (2 + \sqrt{2 / \pi})$, variances
$\sigma^2 = 1 - 2 / \pi$, unbounded support on $(-\infty, -2]$ and $[2, \infty)$). Both NNGP and
NTK expected $\mathcal{N}\mathcal{C}_1$ converge to
$2(1 - 2/\pi) / (2 + \sqrt{2/\pi})^2$. -/
theorem exists_nontrivial_relu1D_signSeparated_witness :
    ∃ (P : (m : ℕ) → Measure (((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → ℝ))
      (μ σ : Fin 2 → ℝ),
      (∀ m, IsProbabilityMeasure (P m)) ∧
      (∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => ω p)) ∧
      (∀ (m : ℕ) (p : (c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) (R : ℝ),
        0 < (P m).real {ω | R < |ω p|}) ∧
      μ 0 = -(2 + Real.sqrt (2 / Real.pi)) ∧
      μ 1 = 2 + Real.sqrt (2 / Real.pi) ∧
      σ 0 ^ 2 = 1 - 2 / Real.pi ∧
      σ 1 ^ 2 = 1 - 2 / Real.pi ∧
      (∀ m, HasTwoClassKernelMoments (P m) ![m, m] (relu1DKernel 2) (fun p ω => ω p)
        (fun c => (2 ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
        (fun c => (2 ^ 2 / 2) * μ c ^ 2) 0) ∧
      Tendsto (fun m =>
        ∫ ω, kernelNc1 ![m, m] (relu1DKernel 2) (fun p => ω p) ∂(P m))
        atTop (𝓝 (2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2))) ∧
      Tendsto (fun m =>
        ∫ ω, kernelNc1 ![m, m] (ntkRelu1DKernel 2) (fun p => ω p) ∂(P m))
        atTop (𝓝 (2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  let a0 : ℝ := Real.sqrt (2 / Real.pi)
  have hvar_pos : 0 < 1 - 2 / Real.pi := by
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hlt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hpi
    linarith
  let s0 : ℝ := Real.sqrt (1 - 2 / Real.pi)
  have hs0_sq : s0 ^ 2 = 1 - 2 / Real.pi := Real.sq_sqrt hvar_pos.le
  let μ : Fin 2 → ℝ := ![-(2 + a0), 2 + a0]
  let σ : Fin 2 → ℝ := ![s0, s0]
  let P_coord : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Measure ℝ :=
    fun _ p => shiftedHalfNormalLaw p.1
  let P : (m : ℕ) → Measure (((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → ℝ) :=
    fun m => Measure.pi (P_coord m)
  let X : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) →
      (((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → ℝ) → ℝ := fun _ p ω => ω p
  have hindep (m : ℕ) : iIndepFun (fun p ω => X m p ω) (P m) :=
    iIndepFun_pi (μ := P_coord m) (X := fun _ => id) fun _ => aemeasurable_id
  have hsep (m : ℕ) : ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω) := by
    have hsupp0 : ∀ᵐ x ∂shiftedHalfNormalLaw 0, x < 0 := by
      simpa using (shiftedHalfNormalLaw_props 0).2.2.2.2
    have hsupp1 : ∀ᵐ x ∂shiftedHalfNormalLaw 1, 0 < x := by
      simpa using (shiftedHalfNormalLaw_props 1).2.2.2.2
    have hboth : ∀ᵐ ω ∂(P m), (∀ i, ω ⟨0, i⟩ < 0) ∧ (∀ j, 0 < ω ⟨1, j⟩) := by
      rw [eventually_and, ae_all_iff, ae_all_iff]
      exact ⟨fun i => (measurePreserving_eval (P_coord m) ⟨0, i⟩).quasiMeasurePreserving.ae hsupp0,
        fun j => (measurePreserving_eval (P_coord m) ⟨1, j⟩).quasiMeasurePreserving.ae hsupp1⟩
    exact hboth.mono fun _ hω => hω
  have hmem4 (m : ℕ) (p : (c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) :
      MemLp (X m p) 4 (P m) :=
    (shiftedHalfNormalLaw_props p.1).1.comp_measurePreserving (measurePreserving_eval (P_coord m) p)
  have hmom4 (m : ℕ) (p : (c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) :
      (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ 152 := by
    have hmp := measurePreserving_eval (P_coord m) p
    calc (∫ ω, X m p ω ^ 4 ∂(P m))
        = ∫ x : ℝ, x ^ 4 ∂((P m).map (fun ω => ω p)) :=
          (integral_map hmp.aemeasurable (measurable_id.pow_const 4).aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 4 ∂(P_coord m p) := by rw [hmp.map_eq]
      _ ≤ 152 := (shiftedHalfNormalLaw_props p.1).2.1
  have hmean (m : ℕ) (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)) :
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c := by
    have hmp := measurePreserving_eval (P_coord m) ⟨c, i⟩
    calc (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = ∫ x, id x ∂((P m).map (fun ω => ω ⟨c, i⟩)) :=
          (integral_map hmp.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, id x ∂(P_coord m ⟨c, i⟩) := by rw [hmp.map_eq]
      _ = μ c := by
          change (∫ x : ℝ, x ∂shiftedHalfNormalLaw c) = μ c
          rw [(shiftedHalfNormalLaw_props c).2.2.1]
          fin_cases c <;> simp [μ, a0]
  have hvar (m : ℕ) (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)) :
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2 := by
    have hmp := measurePreserving_eval (P_coord m) ⟨c, i⟩
    change variance (fun ω => id (ω ⟨c, i⟩)) (P m) = σ c ^ 2
    rw [hmp.variance_fun_comp aemeasurable_id]
    change variance (id : ℝ → ℝ) (shiftedHalfNormalLaw c) = σ c ^ 2
    rw [(shiftedHalfNormalLaw_props c).2.2.2.1]
    fin_cases c <;> exact hs0_sq.symm
  have hunb (m : ℕ) (p : (c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) (R : ℝ) :
      0 < (P m).real {ω | R < |ω p|} := by
    have hmp := measurePreserving_eval (P_coord m) p
    have hset : MeasurableSet {x : ℝ | R < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    change 0 < (P m).real ((fun ω => ω p) ⁻¹' {x : ℝ | R < |x|})
    rw [measureReal_def, hmp.measure_preimage hset.nullMeasurableSet, ← measureReal_def]
    exact shiftedHalfNormalLaw_unbounded p.1 R
  have hμ_ne : μ 0 ≠ 0 ∨ μ 1 ≠ 0 := Or.inr (by
    change (2 + a0 : ℝ) ≠ 0; linarith [Real.sqrt_nonneg (2 / Real.pi)])
  have ht_relu := tendsto_integral_kernelNc1_relu1D_atTop P X (σ_w := 2) (by norm_num)
    hμ_ne hindep hsep hmem4 (M₄ := 152) hmom4 hmean hvar
  have ht_ntk := tendsto_integral_kernelNc1_ntkRelu1D_atTop P X (σ_w := 2) (by norm_num)
    hμ_ne hindep hsep hmem4 (M₄ := 152) hmom4 hmean hvar
  exact ⟨P, μ, σ, fun m => inferInstance, hsep, hunb, rfl, rfl, hs0_sq, hs0_sq,
    fun m => hasTwoClassKernelMoments_relu1D_of_signSeparated (by norm_num) (hindep m) (hsep m)
      (fun p => (hmem4 m p).mono_exponent (by norm_num)) (hmean m) (hvar m),
    ht_relu, ht_ntk⟩

end Papers.arxiv_2406_02105

