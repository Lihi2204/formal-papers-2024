module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12626.Defs
public import Papers.arxiv_2401_12626.Determinant
public import Papers.arxiv_2401_12626.Spectra
public import Papers.arxiv_2401_12626.Eigenvectors
public import Papers.arxiv_2401_12626.Pseudospectra
public import Papers.arxiv_2401_12626.PseudospectraTheorem
public import Papers.arxiv_2401_12626.CapacitanceMatrix

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Topological Origin of the Skin Effect in Polymer Systems of Subwavelength Resonators

Formalization of Section 4 (`Topological_origin.tex`, Theorem 4.2, region `(4.5)`, Remark 4.3,
same-sign union characterization, and joint physical `k = 2` dimer skin-effect witness) of
Ammari--Barandun--De Bruijn--Liu--Thalhammer (`arXiv:2401.12626v1`):

- **Matrix entries and transpose symmetry of `T^α(f)`**: `perturbedTridiagToeplitzOp_single_apply`
  and `inner_single_perturbedTridiagToeplitzOp_single`, proving that `perturbedTridiagToeplitzOp`
  for `(a, c, b)` is the exact matrix transpose of `(a, b, c)`.
- **Theorem 4.2 (`thm_exponential_decay_capacitance_operators`)**: for any `k ≥ 1`,
  `∏ b_i ≠ 0`, `∏ c_i ≠ 0`, and `μ ∉ σ_ess(T^{α₀}(f))`, gives `α`-independent `0 < ρ < 1` and
  `C > 0` such that:
  - if `μ ∈ omegaUpper hk a b c 1` (`wind < 0`), every `T^α(f)` admits a `μ`-eigenvector with
    both `0`-indexed and `1`-indexed ceiling exponential decay;
  - if `μ ∈ omegaLower hk a b c 1` (`wind > 0`), every `T^α(f) - μ I` has non-dense range, its
    Hilbert adjoint `(T^α(f))^*` has a decaying `star μ`-eigenvector, and the transposed operator
    `T^α(f^T)` has a decaying `μ`-eigenvector.
  Also provides eigenvalue-loop (`_of_eigenvalueLoops`) and monodromy-branch
  (`_of_eigenvalueBranches`) variants directly matching `∑ wind(λ_j(𝕋), λ) < 0` / `> 0`.
- **Region `G` `(4.5)`, skin-effect theorem, Remark 4.3, and same-sign union**: `regionG`,
  `regionG_eq_sigmaWind`, `regionG_eq_omegaLower_union_omegaUpper`,
  `mem_regionG_iff_sum_eigenvalueLoops`, `mem_regionG_iff_sum_eigenvalueBranches`,
  `thm_skin_effect_regionG`, `regionG_eq_laurent_detConstPoly`, and
  `mem_regionG_iff_exists_winding_ne_zero_of_sameSign`.
- **Joint physical `k = 2, s = ![1, 2]` dimer non-vacuity (`dimerSkin_nonvacuity`)**: proves
  jointly for the explicit physical dimer resonator chain (`ℓ = 1`, `s = ![1, 2]`, `N = 2n ≥ 2`)
  at `μ₀ = 7 / (4 * (1 - exp(-1)))` that `C^1 *ᵥ 1 = 0`, `C^1 = A_{2n}^{(a, b)}`,
  `μ₀ ∈ regionG \ σ_ess(T^α(f))`, Theorem 4.2 yields decaying `μ₀`-eigenvectors for all `α`,
  and Theorem 3.2 at `r = 5 / 6, ρ = 11 / 12` yields pseudospectrum localization for `A_{2n}`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `Topological_origin.tex` (`arXiv:2401.12626v1`):
- `\label{thm: exponential_decay_capacitance_operators}`, `\label{eq: bound on eigenvectorN}`:
  `thm_exponential_decay_capacitance_operators`,
  `thm_exponential_decay_capacitance_operators_of_eigenvalueLoops`,
  `thm_exponential_decay_capacitance_operators_of_eigenvalueBranches`.
- `\label{equ:nonzerowindingregion1}`: `regionG`, `thm_skin_effect_regionG`,
  `mem_regionG_iff_exists_winding_ne_zero_of_sameSign`.
- Remark 4.3: `regionG_eq_laurent_detConstPoly`.
- Figure 2 (`Winding_plot_with_spectrum_pseudo_1_2_fixed.pdf`, `k = 2, s = (1, 2)`):
  `dimerSkin_nonvacuity`.

## Formalization Notes

See `CapacitanceMatrix.lean` and `README.md#formalization-notes` for Erratum 4.1 on Definition
4.1 (`(4.3)`). Theorem 4.2 and region `(4.5)` themselves hold unconditionally as stated.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise unitInterval

namespace Papers.arxiv_2401_12626

/-! ### 1. Matrix Entries and Transpose Symmetry of `T^α(f)` -/

/-- Coordinate action of `perturbedTridiagToeplitzOp hk a b c α` on the standard orthonormal
basis vector `lp.single 2 j (1 : ℂ)` of `ℓ²(ℕ, ℂ)`. -/
theorem perturbedTridiagToeplitzOp_single_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (α : ℂ) (i j : ℕ) :
    (perturbedTridiagToeplitzOp hk a b c α (lp.single 2 j 1)) i =
      tridiagCoeff hk a b c i j + (if i = 0 ∧ j = 0 then α else 0) := by
  cases i with
  | zero =>
    rw [perturbedTridiagToeplitzOp_apply_zero, tridiagCoeff_def]
    simp only [lp.single_apply, Pi.single_apply]
    cases j with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ n => simp
  | succ m =>
    rw [perturbedTridiagToeplitzOp_apply_succ, tridiagToeplitzOp_single_apply]
    simp

/-- Inner-product matrix-entry and exact transpose formula for `perturbedTridiagToeplitzOp` in the
standard orthonormal basis `lp.single 2 · (1 : ℂ)` of `ℓ²(ℕ, ℂ)`. -/
theorem inner_single_perturbedTridiagToeplitzOp_single {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (α : ℂ) (i j : ℕ) :
    ⟪lp.single 2 i (1 : ℂ), perturbedTridiagToeplitzOp hk a b c α (lp.single 2 j 1)⟫_ℂ =
      tridiagCoeff hk a b c i j + (if i = 0 ∧ j = 0 then α else 0) ∧
    ⟪lp.single 2 i (1 : ℂ), perturbedTridiagToeplitzOp hk a b c α (lp.single 2 j 1)⟫_ℂ =
      ⟪lp.single 2 j (1 : ℂ), perturbedTridiagToeplitzOp hk a c b α (lp.single 2 i 1)⟫_ℂ := by
  have h1 :
      ⟪lp.single 2 i (1 : ℂ), perturbedTridiagToeplitzOp hk a b c α (lp.single 2 j 1)⟫_ℂ =
        tridiagCoeff hk a b c i j + (if i = 0 ∧ j = 0 then α else 0) := by
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
      perturbedTridiagToeplitzOp_single_apply]
  have h2 :
      ⟪lp.single 2 j (1 : ℂ), perturbedTridiagToeplitzOp hk a c b α (lp.single 2 i 1)⟫_ℂ =
        tridiagCoeff hk a c b j i + (if j = 0 ∧ i = 0 then α else 0) := by
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
      perturbedTridiagToeplitzOp_single_apply]
  have hcoeff : tridiagCoeff hk a b c i j = tridiagCoeff hk a c b j i := by
    rw [tridiagCoeff_def, tridiagCoeff_def]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      by_cases h12 : i + 1 = j
      · have h21 : ¬ j + 1 = i := by omega
        simp [hij, hji, h12, h21]
      · by_cases h21 : j + 1 = i
        · simp [hij, hji, h12, h21]
        · simp [hij, hji, h12, h21]
  have hand : (i = 0 ∧ j = 0) ↔ (j = 0 ∧ i = 0) := and_comm
  refine ⟨h1, ?_⟩
  rw [h1, h2, hcoeff]
  simp only [hand]

/-! ### 2. Theorem 4.2: Exponential Decay of Eigenvectors of $T^a(f)$ -/

private lemma perturbed_neg_winding_decay {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ : ℂ}
    (hμ : μ ∈ omegaUpper hk a b c 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ α : ℂ,
      ∃ x : lp (fun _ : ℕ ↦ ℂ) 2,
        x ≠ 0 ∧ perturbedTridiagToeplitzOp hk a b c α x = μ • x ∧
        (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
          ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
        (∀ j : ℕ, 1 ≤ j →
          ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
            C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
              ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) := by
  obtain ⟨u₁, u₂, ρ, C₀, hρ₀, hρ₁, hC₀, hu_li, ht₁, ht₂, hd₁, hd₂⟩ :=
    exists_two_linIndep_tail_solutions hk a b c hb hc hμ
  obtain ⟨C, hC, hα⟩ := exists_eigenvector_of_tail_span hk a b c hC₀ hρ₀ hu_li ht₁ ht₂ hd₁ hd₂
  refine ⟨ρ, C, hρ₀, hρ₁, hC, fun α ↦ ?_⟩
  obtain ⟨x, hx_ne, hx_eig, i₀, hi₀_max, hi₀_pos, hdecay⟩ := hα α
  exact ⟨x, hx_ne, hx_eig, ⟨i₀, hi₀_max, hi₀_pos, hdecay⟩,
    (exists_ceil_decay_of_block_decay hk hi₀_max hdecay).2⟩

private lemma denseRange_iff_ker_adjoint_eq_bot' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    DenseRange T ↔ LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap = ⊥ := by
  have h1 : DenseRange T ↔ T.range.topologicalClosure = ⊤ := by
    rw [← SetLike.coe_set_eq, Submodule.topologicalClosure_coe, Submodule.top_coe]
    exact dense_iff_closure_eq
  rw [h1, Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range]

private lemma not_denseRange_of_adjoint_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) {μ : ℂ} {y : H}
    (hy_ne : y ≠ 0) (hy_adj : ContinuousLinearMap.adjoint T y = star μ • y) :
    ¬ DenseRange (T - μ • (1 : H →L[ℂ] H)) := by
  intro hdense
  have hker : (ContinuousLinearMap.adjoint (T - μ • (1 : H →L[ℂ] H))) y = 0 := by
    rw [map_sub, map_smulₛₗ, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply, hy_adj, starRingEnd_apply, sub_self]
  have hbot : LinearMap.ker
      (ContinuousLinearMap.adjoint (T - μ • (1 : H →L[ℂ] H))).toLinearMap = ⊥ :=
    (denseRange_iff_ker_adjoint_eq_bot' _).mp hdense
  have hmem : y ∈ LinearMap.ker
      (ContinuousLinearMap.adjoint (T - μ • (1 : H →L[ℂ] H))).toLinearMap := hker
  rw [hbot] at hmem
  exact hy_ne hmem

private lemma tridiagSymbolCircle_det_ne_zero_of_notMem_essentialSpectrum {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) {μ α₀ : ℂ}
    (hμ_ess :
      μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (perturbedTridiagToeplitzOp hk a b c α₀)) :
    ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0 := by
  rw [essentialSpectrum_perturbedTridiagToeplitzOp, essentialSpectrum_tridiagToeplitzOp,
    mem_sigmaDet_iff] at hμ_ess
  push Not at hμ_ess
  exact hμ_ess

/-- **Theorem 4.2 (`thm: exponential_decay_capacitance_operators`)**, `(4.4)`–
`(eq: bound on eigenvectorN)`: for `k ≥ 1`, `∏ b_i ≠ 0`, `∏ c_i ≠ 0`, and
`μ ∉ σ_ess(T^{α₀}(f))`:
- if `μ ∈ omegaUpper hk a b c 1` (`wind < 0`), there exist `α`-independent `0 < ρ < 1` and
  `C > 0` such that for every boundary perturbation `α : ℂ`, `T^α(f)` has a nonzero `μ`-eigenvector
  `x` satisfying both `0`-indexed and `1`-indexed ceiling exponential decay;
- if `μ ∈ omegaLower hk a b c 1` (`wind > 0`), for every `α : ℂ`, `T^α(f) - μ I` has non-dense
  range, its Hilbert adjoint `(T^α(f))^*` has a decaying `star μ`-eigenvector (`α`-independent
  `ρ₁, C₁`), and its transpose `T^α(f^T)` (`perturbedTridiagToeplitzOp hk a c b α`) has a decaying
  `μ`-eigenvector (`α`-independent `ρ₂, C₂`). -/
theorem thm_exponential_decay_capacitance_operators {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ α₀ : ℂ}
    (hμ_ess :
      μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (perturbedTridiagToeplitzOp hk a b c α₀)) :
    (μ ∈ omegaUpper hk a b c 1 →
      ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ α : ℂ,
        ∃ x : lp (fun _ : ℕ ↦ ℂ) 2,
          x ≠ 0 ∧ perturbedTridiagToeplitzOp hk a b c α x = μ • x ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
            ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
              C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
    (μ ∈ omegaLower hk a b c 1 →
      (∃ ρ₁ C₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 0 < C₁ ∧ ∀ α : ℂ,
        ¬ DenseRange (perturbedTridiagToeplitzOp hk a b c α -
            μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        ∃ y : lp (fun _ : ℕ ↦ ℂ) 2,
          y ≠ 0 ∧ (ContinuousLinearMap.adjoint (perturbedTridiagToeplitzOp hk a b c α)) y =
            star μ • y ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖y i‖ ≤ ‖y i₀‖) ∧ 0 < ‖y i₀‖ ∧
            ∀ j : ℕ, ‖y j‖ / ‖y i₀‖ ≤ C₁ * ((j / k + 1 : ℕ) : ℝ) * ρ₁ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖y (j - 1)‖ / (⨆ i : ℕ, ‖y i‖) ≤
              C₁ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₁ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
      (∃ ρ₂ C₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < 1 ∧ 0 < C₂ ∧ ∀ α : ℂ,
        ∃ w : lp (fun _ : ℕ ↦ ℂ) 2,
          w ≠ 0 ∧ perturbedTridiagToeplitzOp hk a c b α w = μ • w ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖w i‖ ≤ ‖w i₀‖) ∧ 0 < ‖w i₀‖ ∧
            ∀ j : ℕ, ‖w j‖ / ‖w i₀‖ ≤ C₂ * ((j / k + 1 : ℕ) : ℝ) * ρ₂ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖w (j - 1)‖ / (⨆ i : ℕ, ‖w i‖) ≤
              C₂ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₂ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)))) := by
  have hdet_circ := tridiagSymbolCircle_det_ne_zero_of_notMem_essentialSpectrum hk a b c hμ_ess
  have hdet_scaled : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0 := by
    simpa [tridiagSymbolScaledCircle_one] using hdet_circ
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨h₀, hneg₀⟩ := (mem_omegaUpper_iff).mp hμ
    have hneg : Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
        hdet_scaled < 0 :=
      (Toeplitz.unitCircleWinding_congr hdet_scaled h₀ fun _ ↦ rfl).trans_lt hneg₀
    exact perturbed_neg_winding_decay hk a b c hb hc ((mem_omegaUpper_iff).mpr ⟨hdet_scaled, hneg⟩)
  · obtain ⟨h₀, hpos₀⟩ := (mem_omegaLower_iff).mp hμ
    have hpos : 0 < Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
        hdet_scaled :=
      lt_of_lt_of_eq hpos₀ (Toeplitz.unitCircleWinding_congr h₀ hdet_scaled fun _ ↦ rfl)
    have hμ_low : μ ∈ omegaLower hk a b c 1 := (mem_omegaLower_iff).mpr ⟨hdet_scaled, hpos⟩
    have hstar_b : ∏ i : Fin k, (star ∘ b) i ≠ 0 := by
      simpa [Function.comp_apply, star_prod] using star_ne_zero.mpr hb
    have hstar_c : ∏ i : Fin k, (star ∘ c) i ≠ 0 := by
      simpa [Function.comp_apply, star_prod] using star_ne_zero.mpr hc
    obtain ⟨ρ₁, C₁, hρ₁₀, hρ₁₁, hC₁, hy⟩ := perturbed_neg_winding_decay hk (star ∘ a) (star ∘ c)
      (star ∘ b) hstar_c hstar_b (star_mem_omegaUpper_of_mem_omegaLower hk a b c hμ_low)
    obtain ⟨ρ₂, C₂, hρ₂₀, hρ₂₁, hC₂, hw⟩ := perturbed_neg_winding_decay hk a c b hc hb
      (mem_omegaUpper_transpose_of_mem_omegaLower hk a b c hμ_low)
    refine ⟨⟨ρ₁, C₁, hρ₁₀, hρ₁₁, hC₁, fun α ↦ ?_⟩, ⟨ρ₂, C₂, hρ₂₀, hρ₂₁, hC₂, hw⟩⟩
    obtain ⟨y, hy_ne, hy_eig, hy_bd0, hy_bd1⟩ := hy (star α)
    have hy_adj :
        (ContinuousLinearMap.adjoint (perturbedTridiagToeplitzOp hk a b c α)) y = star μ • y := by
      rwa [adjoint_perturbedTridiagToeplitzOp]
    exact ⟨not_denseRange_of_adjoint_eigenvector _ hy_ne hy_adj, y, hy_ne, hy_adj, hy_bd0, hy_bd1⟩

private lemma unitCircleWinding_scaled_one_eq_sum_eigenvalueLoops {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (μ : ℂ) (eig : Fin k → C(UnitAddCircle, ℂ))
    (hfac : ∀ (t : UnitAddCircle) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c t - μ' • 1).det = ∏ j : Fin k, (eig j t - μ'))
    (hdet_circ : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0) :
    ∃ (hdet_scaled : ∀ t : UnitAddCircle,
        (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0)
      (hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0),
      Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
        hdet_scaled =
      ∑ j : Fin k,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) := by
  have hdet_scaled : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0 := by
    simpa [tridiagSymbolScaledCircle_one] using hdet_circ
  obtain ⟨hlam, hwind_eq⟩ := unitCircleWinding_det_eq_sum_eigenvalueLoops hk a b c μ eig hfac
    hdet_circ
  refine ⟨hdet_scaled, hlam, ?_⟩
  rw [Toeplitz.unitCircleWinding_congr
      (φ := ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩)
      (ψ := ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
        ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩)
      hdet_scaled hdet_circ fun t ↦ by simp [tridiagSymbolScaledCircle_one],
    hwind_eq]

/-- **Theorem 4.2 via single-valued eigenvalue loops**: handles both `∑ j, wind(eig j, μ) < 0`
(right eigenvectors for all `α`) and `0 < ∑ j, wind(eig j, μ)` (non-dense range, adjoint
eigenvectors, and transpose eigenvectors for all `α`). -/
theorem thm_exponential_decay_capacitance_operators_of_eigenvalueLoops {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ α₀ : ℂ}
    (hμ_ess :
      μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (perturbedTridiagToeplitzOp hk a b c α₀))
    (eig : Fin k → C(UnitAddCircle, ℂ))
    (hfac : ∀ (t : UnitAddCircle) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c t - μ' • 1).det = ∏ j : Fin k, (eig j t - μ')) :
    ((∃ hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0,
        ∑ j : Fin k,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) < 0) →
      ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ α : ℂ,
        ∃ x : lp (fun _ : ℕ ↦ ℂ) 2,
          x ≠ 0 ∧ perturbedTridiagToeplitzOp hk a b c α x = μ • x ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
            ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
              C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
    ((∃ hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0,
        0 < ∑ j : Fin k,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j)) →
      (∃ ρ₁ C₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 0 < C₁ ∧ ∀ α : ℂ,
        ¬ DenseRange (perturbedTridiagToeplitzOp hk a b c α -
            μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        ∃ y : lp (fun _ : ℕ ↦ ℂ) 2,
          y ≠ 0 ∧ (ContinuousLinearMap.adjoint (perturbedTridiagToeplitzOp hk a b c α)) y =
            star μ • y ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖y i‖ ≤ ‖y i₀‖) ∧ 0 < ‖y i₀‖ ∧
            ∀ j : ℕ, ‖y j‖ / ‖y i₀‖ ≤ C₁ * ((j / k + 1 : ℕ) : ℝ) * ρ₁ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖y (j - 1)‖ / (⨆ i : ℕ, ‖y i‖) ≤
              C₁ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₁ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
      (∃ ρ₂ C₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < 1 ∧ 0 < C₂ ∧ ∀ α : ℂ,
        ∃ w : lp (fun _ : ℕ ↦ ℂ) 2,
          w ≠ 0 ∧ perturbedTridiagToeplitzOp hk a c b α w = μ • w ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖w i‖ ≤ ‖w i₀‖) ∧ 0 < ‖w i₀‖ ∧
            ∀ j : ℕ, ‖w j‖ / ‖w i₀‖ ≤ C₂ * ((j / k + 1 : ℕ) : ℝ) * ρ₂ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖w (j - 1)‖ / (⨆ i : ℕ, ‖w i‖) ≤
              C₂ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₂ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)))) := by
  have hdet_circ := tridiagSymbolCircle_det_ne_zero_of_notMem_essentialSpectrum hk a b c hμ_ess
  obtain ⟨hdet_scaled, hlam', hwind_eq⟩ :=
    unitCircleWinding_scaled_one_eq_sum_eigenvalueLoops hk a b c μ eig hfac hdet_circ
  have hmain := thm_exponential_decay_capacitance_operators hk a b c hb hc hμ_ess
  refine ⟨fun ⟨_, hneg⟩ ↦ hmain.1 ((mem_omegaUpper_iff).mpr ⟨hdet_scaled, by rwa [hwind_eq]⟩),
    fun ⟨_, hpos⟩ ↦ hmain.2 ((mem_omegaLower_iff).mpr ⟨hdet_scaled, by rwa [hwind_eq]⟩)⟩

private lemma unitCircleWinding_scaled_one_eq_sum_eigenvalueBranches {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (μ : ℂ) (branch : Fin k → C(unitInterval, ℂ))
    (perm : Equiv.Perm (Fin k)) (hmono : ∀ j : Fin k, branch j 1 = branch (perm j) 0)
    (hfac : ∀ (t : unitInterval) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c ((t : ℝ) : UnitAddCircle) - μ' • 1).det =
        ∏ j : Fin k, (branch j t - μ'))
    (hdet_circ : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0)
    (θ : Fin k → C(unitInterval, ℝ))
    (hθ_lift : ∀ (j : Fin k) (t : unitInterval),
      branch j t - μ = (‖branch j t - μ‖ : ℂ) * Complex.exp ((θ j t : ℂ) * Complex.I)) :
    ∃ hdet_scaled : ∀ t : UnitAddCircle,
        (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0,
      2 * Real.pi *
          (Toeplitz.unitCircleWinding
            ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
              ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub
                continuous_const).matrix_det⟩
            hdet_scaled : ℝ) =
        ∑ j : Fin k, (θ j 1 - θ j 0) := by
  have hm_ex : ∀ j : Fin k, ∃ m : ℤ, θ j 1 - θ (perm j) 0 = 2 * Real.pi * (m : ℝ) := by
    intro j
    have hlam_p0 : branch (perm j) 0 - μ ≠ 0 := fun h0 ↦
      (hdet_circ ((0 : ℝ) : UnitAddCircle)) (by
        have hval := hfac 0 μ
        rw [Finset.prod_eq_zero (Finset.mem_univ (perm j)) h0] at hval
        exact hval)
    have hnorm : (‖branch (perm j) 0 - μ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hlam_p0)
    have h1' : (‖branch (perm j) 0 - μ‖ : ℂ) * Complex.exp ((θ j 1 : ℂ) * Complex.I) =
        (‖branch (perm j) 0 - μ‖ : ℂ) * Complex.exp ((θ (perm j) 0 : ℂ) * Complex.I) := by
      rw [← hθ_lift (perm j) 0, ← hmono j]
      exact (hθ_lift j 1).symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp
      (Circle.ext (by simpa [Circle.coe_exp] using mul_left_cancel₀ hnorm h1'))
    exact ⟨m, by linarith⟩
  choose m hm using hm_ex
  let Θ : ℝ → ℝ := fun t ↦ ∑ j : Fin k, θ j (Set.projIcc 0 1 zero_le_one t)
  have hΘ_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (tridiagSymbolCircle hk a b c (t : UnitAddCircle) - μ • 1).det =
        (‖(tridiagSymbolCircle hk a b c (t : UnitAddCircle) - μ • 1).det‖ : ℂ) *
          Complex.exp ((Θ t : ℂ) * Complex.I) := fun t ht ↦ by
    let ti : unitInterval := ⟨t, ht⟩
    rw [hfac ti μ]
    have hprod : ∏ j : Fin k, (branch j ti - μ) = (∏ j : Fin k, (‖branch j ti - μ‖ : ℂ)) *
        ∏ j : Fin k, Complex.exp ((θ j ti : ℂ) * Complex.I) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ hθ_lift j ti
    have hexp : ∏ j : Fin k, Complex.exp ((θ j ti : ℂ) * Complex.I) =
        Complex.exp ((Θ t : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum]
      congr 1
      simp only [Θ, Set.projIcc_of_mem zero_le_one ht, ti, Complex.ofReal_sum, Finset.sum_mul]
    rw [hprod, hexp]
    congr 1
    have hnp : ‖(∏ j : Fin k, (‖branch j ti - μ‖ : ℂ)) * Complex.exp ((Θ t : ℂ) * Complex.I)‖ =
        ∏ j : Fin k, ‖branch j ti - μ‖ := by
      rw [norm_mul, norm_prod, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hnp, Complex.ofReal_prod]
  have hΘ_sub : Θ 1 - Θ 0 = 2 * Real.pi * ((∑ j : Fin k, m j : ℤ) : ℝ) := by
    calc Θ 1 - Θ 0 = ∑ j : Fin k, θ j 1 - ∑ j : Fin k, θ j 0 := by
          simp only [Θ, Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one),
            Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one)]; rfl
      _ = ∑ j : Fin k, θ j 1 - ∑ j : Fin k, θ (perm j) 0 := by
          rw [(Equiv.sum_comp perm fun j ↦ θ j 0).symm]
      _ = ∑ j : Fin k, (θ j 1 - θ (perm j) 0) := by rw [Finset.sum_sub_distrib]
      _ = 2 * Real.pi * ((∑ j : Fin k, m j : ℤ) : ℝ) := by
          simp_rw [hm, ← Finset.mul_sum]; push_cast; rfl
  have hwind_eq := Toeplitz.unitCircleWinding_eq_of_argLift
    ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
      ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩
    hdet_circ (Continuous.continuousOn (by fun_prop)) hΘ_lift hΘ_sub
  have hdet_scaled : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0 := by
    simpa [tridiagSymbolScaledCircle_one] using hdet_circ
  refine ⟨hdet_scaled, ?_⟩
  rw [Toeplitz.unitCircleWinding_congr
      (φ := ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩)
      (ψ := ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
        ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩)
      hdet_scaled hdet_circ fun t ↦ by simp [tridiagSymbolScaledCircle_one],
    hwind_eq, ← hΘ_sub]
  simp [Θ, Finset.sum_sub_distrib]

/-- **Theorem 4.2 via continuous `[0, 1]` eigenvalue branches with monodromy**: handles both
`∑ j, (θ j 1 - θ j 0) < 0` and `0 < ∑ j, (θ j 1 - θ j 0)`. -/
theorem thm_exponential_decay_capacitance_operators_of_eigenvalueBranches {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ α₀ : ℂ}
    (hμ_ess :
      μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (perturbedTridiagToeplitzOp hk a b c α₀))
    (branch : Fin k → C(unitInterval, ℂ)) (perm : Equiv.Perm (Fin k))
    (hmono : ∀ j : Fin k, branch j 1 = branch (perm j) 0)
    (hfac : ∀ (t : unitInterval) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c ((t : ℝ) : UnitAddCircle) - μ' • 1).det =
        ∏ j : Fin k, (branch j t - μ')) :
    ((∃ θ : Fin k → C(unitInterval, ℝ),
        (∀ (j : Fin k) (t : unitInterval),
          branch j t - μ = (‖branch j t - μ‖ : ℂ) * Complex.exp ((θ j t : ℂ) * Complex.I)) ∧
        ∑ j : Fin k, (θ j 1 - θ j 0) < 0) →
      ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ α : ℂ,
        ∃ x : lp (fun _ : ℕ ↦ ℂ) 2,
          x ≠ 0 ∧ perturbedTridiagToeplitzOp hk a b c α x = μ • x ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
            ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
              C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
    ((∃ θ : Fin k → C(unitInterval, ℝ),
        (∀ (j : Fin k) (t : unitInterval),
          branch j t - μ = (‖branch j t - μ‖ : ℂ) * Complex.exp ((θ j t : ℂ) * Complex.I)) ∧
        0 < ∑ j : Fin k, (θ j 1 - θ j 0)) →
      (∃ ρ₁ C₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 0 < C₁ ∧ ∀ α : ℂ,
        ¬ DenseRange (perturbedTridiagToeplitzOp hk a b c α -
            μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        ∃ y : lp (fun _ : ℕ ↦ ℂ) 2,
          y ≠ 0 ∧ (ContinuousLinearMap.adjoint (perturbedTridiagToeplitzOp hk a b c α)) y =
            star μ • y ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖y i‖ ≤ ‖y i₀‖) ∧ 0 < ‖y i₀‖ ∧
            ∀ j : ℕ, ‖y j‖ / ‖y i₀‖ ≤ C₁ * ((j / k + 1 : ℕ) : ℝ) * ρ₁ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖y (j - 1)‖ / (⨆ i : ℕ, ‖y i‖) ≤
              C₁ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₁ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
      (∃ ρ₂ C₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < 1 ∧ 0 < C₂ ∧ ∀ α : ℂ,
        ∃ w : lp (fun _ : ℕ ↦ ℂ) 2,
          w ≠ 0 ∧ perturbedTridiagToeplitzOp hk a c b α w = μ • w ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖w i‖ ≤ ‖w i₀‖) ∧ 0 < ‖w i₀‖ ∧
            ∀ j : ℕ, ‖w j‖ / ‖w i₀‖ ≤ C₂ * ((j / k + 1 : ℕ) : ℝ) * ρ₂ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖w (j - 1)‖ / (⨆ i : ℕ, ‖w i‖) ≤
              C₂ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₂ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)))) := by
  have hdet_circ := tridiagSymbolCircle_det_ne_zero_of_notMem_essentialSpectrum hk a b c hμ_ess
  have hmain := thm_exponential_decay_capacitance_operators hk a b c hb hc hμ_ess
  refine ⟨fun ⟨θ, hθ_lift, hneg⟩ ↦ ?_, fun ⟨θ, hθ_lift, hpos⟩ ↦ ?_⟩
  · obtain ⟨hdet_scaled, hsum_eq⟩ := unitCircleWinding_scaled_one_eq_sum_eigenvalueBranches
      hk a b c μ branch perm hmono hfac hdet_circ θ hθ_lift
    have hlt : Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
        hdet_scaled < 0 := by
      have hreal : (Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
            ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
          hdet_scaled : ℝ) < 0 := by
        have hpi : 0 < 2 * Real.pi := by positivity
        nlinarith
      exact_mod_cast hreal
    exact hmain.1 ((mem_omegaUpper_iff).mpr ⟨hdet_scaled, hlt⟩)
  · obtain ⟨hdet_scaled, hsum_eq⟩ := unitCircleWinding_scaled_one_eq_sum_eigenvalueBranches
      hk a b c μ branch perm hmono hfac hdet_circ θ hθ_lift
    have hgt : 0 < Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
        hdet_scaled := by
      have hreal : (0 : ℝ) < (Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
            ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
          hdet_scaled : ℝ) := by
        have hpi : 0 < 2 * Real.pi := by positivity
        nlinarith
      exact_mod_cast hreal
    exact hmain.2 ((mem_omegaLower_iff).mpr ⟨hdet_scaled, hgt⟩)

/-! ### 3. Topological Skin-Effect Region `G` `(4.5)`, Remark 4.3, and Same-Sign Union -/

/-- The nonzero-winding topological skin-effect region `G` of `(4.5)`:
`G = {λ ∈ ℂ \ σ_det(f) | ∑_{j=1}^k wind(λ_j(𝕋), λ) ≠ 0}`. -/
def regionG {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) : Set ℂ :=
  sigmaWind hk a b c

/-- Definitional expansion of `regionG`. -/
theorem regionG_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    regionG hk a b c = sigmaWind hk a b c := (rfl)

@[simp] theorem mem_regionG_iff {k : ℕ} {hk : 0 < k} {a b c : Fin k → ℂ} {μ : ℂ} :
    μ ∈ regionG hk a b c ↔
      ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
            ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩ h ≠
          0 := by
  rw [regionG_def, mem_sigmaWind_iff]

/-- `regionG hk a b c` coincides with `sigmaWind hk a b c`. -/
theorem regionG_eq_sigmaWind {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    regionG hk a b c = sigmaWind hk a b c :=
  regionG_def hk a b c

/-- `regionG hk a b c` decomposes into `omegaLower hk a b c 1 ∪ omegaUpper hk a b c 1`. -/
theorem regionG_eq_omegaLower_union_omegaUpper {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    regionG hk a b c = omegaLower hk a b c 1 ∪ omegaUpper hk a b c 1 :=
  sigmaWind_eq_omegaLower_union_omegaUpper hk a b c

/-- Single-valued eigenvalue-loop characterization of `(4.5)`:
`μ ∈ G ↔ (∀ t, det(f(t) - μ I) ≠ 0) ∧ ∑ j, wind(eig j, μ) ≠ 0`. -/
theorem mem_regionG_iff_sum_eigenvalueLoops {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (eig : Fin k → C(UnitAddCircle, ℂ))
    (hfac : ∀ (t : UnitAddCircle) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c t - μ' • 1).det = ∏ j : Fin k, (eig j t - μ')) :
    μ ∈ regionG hk a b c ↔
      ∃ hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0,
        ∑ j : Fin k,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) ≠ 0 := by
  rw [regionG_eq_sigmaWind, mem_sigmaWind_iff]
  constructor
  · rintro ⟨h, hw⟩
    obtain ⟨hlam, hsum⟩ := unitCircleWinding_det_eq_sum_eigenvalueLoops hk a b c μ eig hfac h
    exact ⟨hlam, hsum ▸ hw⟩
  · rintro ⟨hlam, hsum⟩
    have h : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0 := fun t ↦ by
      rw [hfac t μ]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlam j t
    obtain ⟨hlam', heq⟩ := unitCircleWinding_det_eq_sum_eigenvalueLoops hk a b c μ eig hfac h
    have hcongr : ∑ j : Fin k, Toeplitz.unitCircleWinding
          ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) =
        ∑ j : Fin k, Toeplitz.unitCircleWinding
          ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam' j) :=
      Finset.sum_congr rfl fun j _ ↦ Toeplitz.unitCircleWinding_congr _ _ fun _ ↦ rfl
    exact ⟨h, by rwa [heq, ← hcongr]⟩

/-- Monodromy eigenvalue-branch characterization of `(4.5)`:
`μ ∈ G` iff `μ ∉ σ_det(f)` and for continuous real lifts `θ` of `branch j - μ`,
`∑ j, (θ j 1 - θ j 0) ≠ 0`. -/
theorem mem_regionG_iff_sum_eigenvalueBranches {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (branch : Fin k → C(unitInterval, ℂ)) (perm : Equiv.Perm (Fin k))
    (hmono : ∀ j : Fin k, branch j 1 = branch (perm j) 0)
    (hfac : ∀ (t : unitInterval) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c ((t : ℝ) : UnitAddCircle) - μ' • 1).det =
        ∏ j : Fin k, (branch j t - μ')) :
    μ ∈ regionG hk a b c ↔
      μ ∉ sigmaDet hk a b c ∧
        ∃ θ : Fin k → C(unitInterval, ℝ),
          (∀ (j : Fin k) (t : unitInterval),
            branch j t - μ = (‖branch j t - μ‖ : ℂ) * Complex.exp ((θ j t : ℂ) * Complex.I)) ∧
          ∑ j : Fin k, (θ j 1 - θ j 0) ≠ 0 := by
  constructor
  · intro hμ
    have hnot : μ ∉ sigmaDet hk a b c := notMem_sigmaDet_of_mem_sigmaWind hμ
    obtain ⟨h, hw⟩ := (mem_regionG_iff).mp hμ
    obtain ⟨θ, hθ_lift, _, hsum⟩ :=
      unitCircleWinding_det_eq_sum_eigenvalueBranches hk a b c μ branch perm hmono hfac h
    refine ⟨hnot, θ, hθ_lift, ?_⟩
    rw [hsum]
    exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hw)
  · rintro ⟨hnot, θ, hθ_lift, hne⟩
    have hdet_circ : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0 := by
      rw [mem_sigmaDet_iff] at hnot
      push Not at hnot
      exact hnot
    obtain ⟨hdet_scaled, hsum_eq⟩ := unitCircleWinding_scaled_one_eq_sum_eigenvalueBranches
      hk a b c μ branch perm hmono hfac hdet_circ θ hθ_lift
    have hw : Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
          ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩
        hdet_circ ≠ 0 := by
      intro h0
      apply hne
      rw [← hsum_eq]
      have hsc0 : Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
            ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
          hdet_scaled = 0 :=
        (Toeplitz.unitCircleWinding_congr
          (φ := ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
            ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub
              continuous_const).matrix_det⟩)
          (ψ := ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
            ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩)
          hdet_scaled hdet_circ fun t ↦ by simp [tridiagSymbolScaledCircle_one]).trans h0
      rw [hsc0, Int.cast_zero, mul_zero]
    exact (mem_regionG_iff).mpr ⟨hdet_circ, hw⟩

/-- **Topological origin of the skin effect in region `G` `(4.5)`**: for `∏ b_i ≠ 0`, `∏ c_i ≠ 0`,
and any `μ ∈ regionG hk a b c`, `μ ∉ σ_ess(T^α(f))` for all `α : ℂ`, `omegaLower` and
`omegaUpper` are disjoint at radius `1`, and `μ` lies in either `omegaUpper` (uniform-in-`α`
decaying right eigenvectors of `T^α(f)`) or `omegaLower` (non-dense range, decaying adjoint
`star μ`-eigenvectors, and decaying transpose `μ`-eigenvectors). -/
theorem thm_skin_effect_regionG {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ : ℂ}
    (hμ : μ ∈ regionG hk a b c) :
    (∀ α : ℂ,
      μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (perturbedTridiagToeplitzOp hk a b c α)) ∧
    Disjoint (omegaLower hk a b c 1) (omegaUpper hk a b c 1) ∧
    ((μ ∈ omegaUpper hk a b c 1 ∧
      ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ α : ℂ,
        ∃ x : lp (fun _ : ℕ ↦ ℂ) 2,
          x ≠ 0 ∧ perturbedTridiagToeplitzOp hk a b c α x = μ • x ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
            ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
              C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∨
    (μ ∈ omegaLower hk a b c 1 ∧
      (∃ ρ₁ C₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 0 < C₁ ∧ ∀ α : ℂ,
        ¬ DenseRange (perturbedTridiagToeplitzOp hk a b c α -
            μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        ∃ y : lp (fun _ : ℕ ↦ ℂ) 2,
          y ≠ 0 ∧ (ContinuousLinearMap.adjoint (perturbedTridiagToeplitzOp hk a b c α)) y =
            star μ • y ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖y i‖ ≤ ‖y i₀‖) ∧ 0 < ‖y i₀‖ ∧
            ∀ j : ℕ, ‖y j‖ / ‖y i₀‖ ≤ C₁ * ((j / k + 1 : ℕ) : ℝ) * ρ₁ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖y (j - 1)‖ / (⨆ i : ℕ, ‖y i‖) ≤
              C₁ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₁ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
      (∃ ρ₂ C₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < 1 ∧ 0 < C₂ ∧ ∀ α : ℂ,
        ∃ w : lp (fun _ : ℕ ↦ ℂ) 2,
          w ≠ 0 ∧ perturbedTridiagToeplitzOp hk a c b α w = μ • w ∧
          (∃ i₀ : ℕ, (∀ i : ℕ, ‖w i‖ ≤ ‖w i₀‖) ∧ 0 < ‖w i₀‖ ∧
            ∀ j : ℕ, ‖w j‖ / ‖w i₀‖ ≤ C₂ * ((j / k + 1 : ℕ) : ℝ) * ρ₂ ^ (j / k)) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖w (j - 1)‖ / (⨆ i : ℕ, ‖w i‖) ≤
              C₂ * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                ρ₂ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))))) := by
  have hnot_det : μ ∉ sigmaDet hk a b c := notMem_sigmaDet_of_mem_sigmaWind hμ
  have hnot_ess : ∀ α : ℂ,
      μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (perturbedTridiagToeplitzOp hk a b c α) :=
    fun α ↦ by
      rwa [essentialSpectrum_perturbedTridiagToeplitzOp, essentialSpectrum_tridiagToeplitzOp]
  have hdisj : Disjoint (omegaLower hk a b c 1) (omegaUpper hk a b c 1) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    obtain ⟨f1, hf1⟩ := (mem_omegaLower_iff).mp h1
    obtain ⟨f2, hf2⟩ := (mem_omegaUpper_iff).mp h2
    let φ : C(UnitAddCircle, ℂ) :=
      ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - z • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
    have heq := Toeplitz.unitCircleWinding_congr (φ := φ) (ψ := φ) f1 f2 fun _ ↦ rfl
    omega
  have h42 := thm_exponential_decay_capacitance_operators hk a b c hb hc (hnot_ess 0)
  rw [regionG_eq_omegaLower_union_omegaUpper] at hμ
  refine ⟨hnot_ess, hdisj, ?_⟩
  rcases hμ with hlow | hupp
  · exact Or.inr ⟨hlow, h42.2 hlow⟩
  · exact Or.inl ⟨hupp, h42.1 hupp⟩

/-- **Remark 4.3 (`(2.12)` / `(4.5)` Laurent contour & polynomial degree `k` characterization)**:
`regionG hk a b c` equals the contour-winding region around `-(detConstPoly hk a b c).eval μ`
along `θ ↦ (-1)^{k+1} ((∏ c_i) e^{iθ} + (∏ b_i) e^{-iθ})`, has compact closure, and has
exact degree `(detConstPoly hk a b c).natDegree = k`. -/
theorem regionG_eq_laurent_detConstPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    regionG hk a b c =
      {μ : ℂ |
        (∀ θ : ℝ,
          (-1 : ℂ) ^ (k + 1) *
              ((∏ i : Fin k, c i) * Complex.exp ((θ : ℂ) * Complex.I) +
                (∏ i : Fin k, b i) * Complex.exp (-((θ : ℂ) * Complex.I))) ≠
            -(detConstPoly hk a b c).eval μ) ∧
        TauCeti.Contour.windingNumber
            (fun θ : ℝ ↦
              (-1 : ℂ) ^ (k + 1) *
                ((∏ i : Fin k, c i) * Complex.exp ((θ : ℂ) * Complex.I) +
                  (∏ i : Fin k, b i) * Complex.exp (-((θ : ℂ) * Complex.I))))
            0 (2 * Real.pi) (-(detConstPoly hk a b c).eval μ) ≠ 0} ∧
    IsCompact (closure (regionG hk a b c)) ∧
    (detConstPoly hk a b c).natDegree = k := by
  refine ⟨?_, isCompact_closure_sigmaWind hk a b c, natDegree_detConstPoly hk a b c⟩
  ext μ
  exact mem_sigmaWind_iff_contour_windingNumber hk a b c μ

/-- **Same-sign union formula (`Topological_origin.tex` line 187)**: when single-valued loops
`eig : Fin k → C(UnitAddCircle, ℂ)` factor `det(f(t) - μ' I) = ∏ j, (eig j t - μ')` and all
individual winding numbers `wind(eig j, μ)` have the same sign (`≤ 0` for all `j`, or `≥ 0` for
all `j`), `μ ∈ regionG hk a b c` iff at least one eigenvalue loop has nonzero winding number around
`μ`. -/
theorem mem_regionG_iff_exists_winding_ne_zero_of_sameSign {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (μ : ℂ) (eig : Fin k → C(UnitAddCircle, ℂ))
    (hfac : ∀ (t : UnitAddCircle) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c t - μ' • 1).det = ∏ j : Fin k, (eig j t - μ'))
    (hsame :
      ∀ hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0,
        (∀ j : Fin k,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) ≤ 0) ∨
        (∀ j : Fin k,
          0 ≤ Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j))) :
    μ ∈ regionG hk a b c ↔
      ∃ hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0,
        ∃ j : Fin k,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) ≠ 0 := by
  rw [mem_regionG_iff_sum_eigenvalueLoops hk a b c μ eig hfac]
  constructor
  · rintro ⟨hlam, hsum⟩
    refine ⟨hlam, ?_⟩
    by_contra hnone
    push Not at hnone
    exact hsum (Finset.sum_eq_zero fun j _ ↦ hnone j)
  · rintro ⟨hlam, j₀, hj₀⟩
    refine ⟨hlam, fun hsum0 ↦ ?_⟩
    rcases hsame hlam with hnonpos | hnonneg
    · have hnonneg_neg : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ -Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) :=
        fun j _ ↦ neg_nonneg.mpr (hnonpos j)
      have hneg_sum0 : ∑ j : Fin k, -Toeplitz.unitCircleWinding
          ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_neg).mp hneg_sum0
      exact hj₀ (neg_eq_zero.mp (hall j₀ (Finset.mem_univ j₀)))
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hsum0
      exact hj₀ (hall j₀ (Finset.mem_univ j₀))

/-! ### 4. Joint Physical `k = 2, s = ![1, 2]` Dimer Skin-Effect Verification -/

private lemma dimer_exp_bounds :
    (36 / 100 : ℝ) < Real.exp (-1 : ℝ) ∧ Real.exp (-1 : ℝ) < (37 / 100 : ℝ) := by
  have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg]
  refine ⟨?_, ?_⟩
  · exact (lt_inv_comm₀ (by norm_num) hpos).mpr (hlt.trans (by norm_num))
  · exact (inv_lt_comm₀ hpos (by norm_num)).mpr (lt_trans (by norm_num) hgt)

private lemma dimer_winding_lt_zero {R : ℝ} (hR1 : 1 ≤ R) (hR2 : R ≤ 6 / 5) :
    let hk2 : 0 < 2 := by decide
    let sPer : Fin 2 → ℝ := ![1, 2]
    let e : ℝ := Real.exp (-1 : ℝ)
    let u : ℝ := 1 - e
    let μ₀ : ℂ := ((7 / (4 * u) : ℝ) : ℂ)
    μ₀ ∈ omegaUpper hk2 (capDiag hk2 sPer) (capSuper sPer) (capSub sPer) R := by
  intro hk2 sPer e u μ₀
  let a₀ := capDiag hk2 sPer
  let b₀ := capSuper sPer
  let c₀ := capSub sPer
  let E : ℂ := Complex.exp (-1)
  let U : ℂ := 1 - E
  have he_bounds := dimer_exp_bounds
  have he_lo : (36 / 100 : ℝ) < e := he_bounds.1
  have he_hi : e < (37 / 100 : ℝ) := he_bounds.2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hEc : E = (e : ℂ) := by simp [E, e, Complex.ofReal_exp]
  have hUc : U = (u : ℂ) := by simp [U, u, hEc]
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero (-1)
  have hU_ne : U ≠ 0 := by rw [hUc]; exact Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hexp1 : Complex.exp 1 = E⁻¹ := by
    dsimp only [E]; rw [← Complex.exp_neg]; simp
  have h1exp1 : 1 - Complex.exp 1 = -(U * E⁻¹) := by
    dsimp only [U]; rw [hexp1]; field_simp [hE_ne]; ring
  have ha0_eq : a₀ 0 = (1 + E / 2) / U := by
    dsimp only [a₀]
    rw [capDiag_def]
    have hs0 : sPer 0 = 1 := rfl
    have hs1 : sPer ⟨((0 : Fin 2).1 + 2 - 1) % 2, Nat.mod_lt _ hk2⟩ = 2 := rfl
    rw [hs0, hs1, show (1 : ℂ) - Complex.exp (-1) = U from rfl, h1exp1]
    push_cast; field_simp [hU_ne, hE_ne]; ring
  have ha1_eq : a₀ 1 = (1 / 2 + E) / U := by
    dsimp only [a₀]
    rw [capDiag_def]
    have hs1 : sPer 1 = 2 := rfl
    have hs0 : sPer ⟨((1 : Fin 2).1 + 2 - 1) % 2, Nat.mod_lt _ hk2⟩ = 1 := rfl
    rw [hs1, hs0, show (1 : ℂ) - Complex.exp (-1) = U from rfl, h1exp1]
    push_cast; field_simp [hU_ne, hE_ne]; ring
  have hb0_eq : b₀ 0 = -1 / U := by
    dsimp only [b₀]
    rw [capSuper_def]
    have hs0 : sPer 0 = 1 := rfl
    rw [hs0, show (1 : ℂ) - Complex.exp (-1) = U from rfl]
    push_cast; ring
  have hb1_eq : b₀ 1 = -(1 / 2) / U := by
    dsimp only [b₀]
    rw [capSuper_def]
    have hs1 : sPer 1 = 2 := rfl
    rw [hs1, show (1 : ℂ) - Complex.exp (-1) = U from rfl]
    push_cast; ring
  have hc0_eq : c₀ 0 = -E / U := by
    dsimp only [c₀]
    rw [capSub_def]
    have hs0 : sPer 0 = 1 := rfl
    rw [hs0, h1exp1]
    push_cast; field_simp [hU_ne, hE_ne]
  have hc1_eq : c₀ 1 = -(E / 2) / U := by
    dsimp only [c₀]
    rw [capSub_def]
    have hs1 : sPer 1 = 2 := rfl
    rw [hs1, h1exp1]
    push_cast; field_simp [hU_ne, hE_ne]
  have hμ_eq : μ₀ = (7 / 4 : ℂ) / U := by
    dsimp only [μ₀]; rw [hUc]; push_cast; ring
  let A : ℂ := (-1 : ℂ) ^ (2 + 1) * ∏ i : Fin 2, c₀ i
  let B : ℂ := (-1 : ℂ) ^ (2 + 1) * ∏ i : Fin 2, b₀ i
  let G : ℂ := (detConstPoly hk2 a₀ b₀ c₀).eval μ₀
  have hA_eq : A = -((e ^ 2 / (2 * u ^ 2) : ℝ) : ℂ) := by
    dsimp only [A]
    rw [Fin.prod_univ_two, hc0_eq, hc1_eq, hEc, hUc]
    push_cast; ring
  have hB_eq : B = -((1 / (2 * u ^ 2) : ℝ) : ℂ) := by
    dsimp only [B]
    rw [Fin.prod_univ_two, hb0_eq, hb1_eq, hUc]
    push_cast; ring
  have hG_eq : G = (((e ^ 2 / 2 - (21 / 8) * e + 15 / 16) / u ^ 2 : ℝ) : ℂ) := by
    dsimp only [G]
    rw [eval_detConstPoly, innerMinorPoly_two, Polynomial.eval_one]
    have hA0_det : (blockA0 a₀ b₀ c₀ - μ₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        (a₀ 0 - μ₀) * (a₀ 1 - μ₀) - b₀ 0 * c₀ 0 := by
      rw [Matrix.det_fin_two]; simp [blockA0_apply]
    have hlast : (⟨2 - 1, Nat.sub_lt hk2 Nat.one_pos⟩ : Fin 2) = 1 := Fin.ext rfl
    rw [hA0_det, hlast, ha0_eq, ha1_eq, hb0_eq, hb1_eq, hc0_eq, hc1_eq, hμ_eq, hEc, hUc]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu_pos.ne']; ring
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hA_norm : ‖A‖ = e ^ 2 / (2 * u ^ 2) := by
    rw [hA_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hB_norm : ‖B‖ = 1 / (2 * u ^ 2) := by
    rw [hB_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hg_num_pos : 0 < e ^ 2 / 2 - (21 / 8) * e + 15 / 16 := by nlinarith
  have hg_num_lt : e ^ 2 / 2 - (21 / 8) * e + 15 / 16 < 7 / 100 := by nlinarith
  have hG_norm : ‖G‖ = (e ^ 2 / 2 - (21 / 8) * e + 15 / 16) / u ^ 2 := by
    rw [hG_eq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hg_num_pos.le (sq_nonneg u))]
  have he2_lt : e ^ 2 / 2 < 7 / 100 := by nlinarith
  have hdom : ∀ t : UnitAddCircle,
      ‖A * ((R : ℂ) * fourier (T := 1) 1 t) + G‖ < ‖B * (R : ℂ)⁻¹ * fourier (T := 1) (-1) t‖ := by
    intro t
    have hf1 : ‖fourier (T := 1) 1 t‖ = 1 := by
      rw [fourier_apply]; exact Circle.norm_coe _
    have hfm1 : ‖fourier (T := 1) (-1) t‖ = 1 := by
      rw [fourier_apply]; exact Circle.norm_coe _
    have hlhs : ‖A * ((R : ℂ) * fourier (T := 1) 1 t) + G‖ ≤ ‖A‖ * R + ‖G‖ := by
      calc ‖A * ((R : ℂ) * fourier (T := 1) 1 t) + G‖
          ≤ ‖A * ((R : ℂ) * fourier (T := 1) 1 t)‖ + ‖G‖ := norm_add_le _ _
        _ = ‖A‖ * R + ‖G‖ := by
            rw [norm_mul A _, norm_mul (R : ℂ) _, Complex.norm_real,
              Real.norm_of_nonneg hR_pos.le, hf1, mul_one]
    have hrhs : ‖B * (R : ℂ)⁻¹ * fourier (T := 1) (-1) t‖ = ‖B‖ / R := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hfm1,
        mul_one, div_eq_mul_inv]
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    have hnum_lt : (e ^ 2 / 2) * R + (e ^ 2 / 2 - (21 / 8) * e + 15 / 16) < 1 / (2 * R) := by
      have h1 : (e ^ 2 / 2) * R < (7 / 100) * (6 / 5) := by
        calc (e ^ 2 / 2) * R ≤ (e ^ 2 / 2) * (6 / 5) :=
            mul_le_mul_of_nonneg_left hR2 (by positivity)
          _ < (7 / 100) * (6 / 5) := by linarith
      have h2 : 5 / 12 ≤ 1 / (2 * R) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * R)]
        linarith
      linarith
    have hdiv_lt : ‖A‖ * R + ‖G‖ < ‖B‖ / R := by
      rw [hA_norm, hB_norm, hG_norm]
      have hlhs_eq : e ^ 2 / (2 * u ^ 2) * R +
            (e ^ 2 / 2 - (21 / 8) * e + 15 / 16) / u ^ 2 =
          ((e ^ 2 / 2) * R + (e ^ 2 / 2 - (21 / 8) * e + 15 / 16)) / u ^ 2 := by ring
      have hrhs_eq : 1 / (2 * u ^ 2) / R = (1 / (2 * R)) / u ^ 2 := by ring
      rw [hlhs_eq, hrhs_eq]
      exact div_lt_div_of_pos_right hnum_lt hu2_pos
    exact hlhs.trans_lt (hdiv_lt.trans_eq hrhs.symm)
  let H : C(unitInterval × UnitAddCircle, ℂ) :=
    ⟨fun p ↦ B * (R : ℂ)⁻¹ * fourier (T := 1) (-1) p.2 +
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (A * ((R : ℂ) * fourier (T := 1) 1 p.2) + G), by fun_prop⟩
  have hH_ne : ∀ p : unitInterval × UnitAddCircle, H p ≠ 0 := fun ⟨s, t⟩ hs0 ↦ by
    have hnorm := congrArg Norm.norm (eq_neg_of_add_eq_zero_left hs0)
    dsimp only at hnorm
    rw [norm_neg, norm_mul ((1 - (s : ℝ) : ℝ) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr s.2.2)] at hnorm
    have hle : (1 - (s : ℝ)) * ‖A * ((R : ℂ) * fourier (T := 1) 1 t) + G‖ ≤
        1 * ‖A * ((R : ℂ) * fourier (T := 1) 1 t) + G‖ :=
      mul_le_mul_of_nonneg_right (by linarith [s.2.1]) (norm_nonneg _)
    linarith [hdom t]
  have hH0_eq : ∀ t : UnitAddCircle,
      H.curry 0 t = (tridiagSymbolScaledCircle hk2 a₀ b₀ c₀ R t - μ₀ • 1).det := fun t ↦ by
    have hz_ne : (R : ℂ) * fourier (T := 1) 1 t ≠ 0 :=
      mul_ne_zero hRc (TauCeti.fourier_apply_ne_zero (T := 1) 1 t)
    have hinv : ((R : ℂ) * fourier (T := 1) 1 t)⁻¹ = (R : ℂ)⁻¹ * fourier (T := 1) (-1) t := by
      rw [mul_inv, inv_eq_of_mul_eq_one_left (TauCeti.fourier_neg_mul_fourier (T := 1) 1 t)]
    change B * (R : ℂ)⁻¹ * fourier (T := 1) (-1) t +
        ((1 - (0 : ℝ) : ℝ) : ℂ) * (A * ((R : ℂ) * fourier (T := 1) 1 t) + G) = _
    rw [tridiagSymbolScaledCircle_apply, det_tridiagSymbol_sub hk2 a₀ b₀ c₀ μ₀ _ hz_ne, hinv]
    change B * (R : ℂ)⁻¹ * fourier (T := 1) (-1) t +
        ((1 - (0 : ℝ) : ℝ) : ℂ) * (A * ((R : ℂ) * fourier (T := 1) 1 t) + G) =
      A * ((R : ℂ) * fourier (T := 1) 1 t) + B * ((R : ℂ)⁻¹ * fourier (T := 1) (-1) t) + G
    simp only [sub_zero, Complex.ofReal_one, one_mul]
    ring
  have hH1_eq : ∀ t : UnitAddCircle,
      H.curry 1 t = (B * (R : ℂ)⁻¹) * fourier (T := 1) (-1) t := fun t ↦ by
    change B * (R : ℂ)⁻¹ * fourier (T := 1) (-1) t +
        ((1 - (1 : ℝ) : ℝ) : ℂ) * (A * ((R : ℂ) * fourier (T := 1) 1 t) + G) = _
    simp
  have hdet_ne : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk2 a₀ b₀ c₀ R t - μ₀ • 1).det ≠ 0 := fun t ↦ by
    rw [← hH0_eq t]; exact hH_ne (0, t)
  have hH0_ne : ∀ t : UnitAddCircle, H.curry 0 t ≠ 0 := fun t ↦ hH_ne (0, t)
  have hH1_ne : ∀ t : UnitAddCircle, H.curry 1 t ≠ 0 := fun t ↦ hH_ne (1, t)
  have hB_ne : B ≠ 0 := by
    rw [hB_eq, neg_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 hu_pos.ne')))
  have hBR_ne : B * (R : ℂ)⁻¹ ≠ 0 := mul_ne_zero hB_ne (inv_ne_zero hRc)
  have hfm1_ne : ∀ t : UnitAddCircle, fourier (T := 1) (-1) t ≠ 0 :=
    TauCeti.fourier_apply_ne_zero (T := 1) (-1)
  have hwind_eq : Toeplitz.unitCircleWinding
      ⟨fun t ↦ (tridiagSymbolScaledCircle hk2 a₀ b₀ c₀ R t - μ₀ • 1).det,
        ((tridiagSymbolScaledCircle hk2 a₀ b₀ c₀ R).continuous.sub continuous_const).matrix_det⟩
      hdet_ne = -1 := by
    calc Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolScaledCircle hk2 a₀ b₀ c₀ R t - μ₀ • 1).det,
            ((tridiagSymbolScaledCircle hk2 a₀ b₀ c₀ R).continuous.sub
              continuous_const).matrix_det⟩
          hdet_ne
        = Toeplitz.unitCircleWinding (H.curry 0) hH0_ne :=
            Toeplitz.unitCircleWinding_congr hdet_ne hH0_ne fun t ↦ (hH0_eq t).symm
      _ = Toeplitz.unitCircleWinding (H.curry 1) hH1_ne :=
            Toeplitz.unitCircleWinding_eq_of_homotopy H hH_ne
      _ = Toeplitz.unitCircleWinding ((B * (R : ℂ)⁻¹) • fourier (T := 1) (-1))
              (fun t ↦ mul_ne_zero hBR_ne (hfm1_ne t)) :=
            Toeplitz.unitCircleWinding_congr hH1_ne _ hH1_eq
      _ = Toeplitz.unitCircleWinding (fourier (T := 1) (-1)) hfm1_ne :=
            Toeplitz.unitCircleWinding_smul hBR_ne hfm1_ne
      _ = -1 := Toeplitz.unitCircleWinding_fourier (-1) hfm1_ne
  exact (mem_omegaUpper_iff).mpr ⟨hdet_ne, by rw [hwind_eq]; norm_num⟩

/-- **Joint physical dimer skin-effect verification (`k = 2`, `s = ![1, 2]`, `N = 2 * n`)**:
witnesses jointly on the canonical resonator chain `xL i = 5 (i / 2) + 2 (i % 2)`, `xR i = xL i + 1`
(all `1 ≤ n`), and spectral parameter `μ₀ = 7 / (4 * (1 - exp (-1)))`:
1. positive resonator lengths `ℓ_i = 1`, positive `2`-periodic spacings `s_i = ![1, 2] (i % 2)`,
   pairwise disjointness of the resonators `D_i = (x_i^L, x_i^R)`, row-sum-zero conservation
   `C^1 *ᵥ 1 = 0`, and exact perturbed tridiagonal `2`-Toeplitz form `C^1 = A_{2n}^{(a, b)}`
   `(4.4)` with `∏ b_i ≠ 0`, `∏ c_i ≠ 0`;
2. `μ₀ ∈ omegaUpper 2 a b c 1 ⊆ regionG 2 a b c` and `μ₀ ∉ σ_ess(T^α(f))` for every `α : ℂ`;
3. Theorem 4.2 supplies `α`-independent `0 < ρ < 1` and `C > 0` and exponentially decaying
   `μ₀`-eigenvectors for `T^α(f)` for every `α : ℂ`; and
4. `μ₀ ∈ omegaUpper 2 a b c (5 / 6)⁻¹`, so repaired Theorem 3.2 at `r = 5 / 6, ρ' = 11 / 12` places
   `μ₀` in both `closedPseudospectrum A_{2n} ε` and `A_{2n}.pseudospectrum ε` with exponentially
   localized pseudoeigenvectors for every `n ≥ 1`. -/
theorem dimerSkin_nonvacuity {n : ℕ} (hn : 1 ≤ n) :
    let hk2 : 0 < 2 := by decide
    let xL : Fin (2 * n) → ℝ := fun i ↦ ((i.1 / 2 : ℕ) : ℝ) * 5 + ((i.1 % 2 : ℕ) : ℝ) * 2
    let xR : Fin (2 * n) → ℝ := fun i ↦ xL i + 1
    let sPer : Fin 2 → ℝ := ![1, 2]
    let a₀ := capDiag hk2 sPer
    let b₀ := capSuper sPer
    let c₀ := capSub sPer
    let C1 := gaugeCapacitanceMatrix (2 * n) 1 (resonatorLength xL xR) (resonatorSpacing xL xR)
    let μ₀ : ℂ := ((7 / (4 * (1 - Real.exp (-1 : ℝ))) : ℝ) : ℂ)
    (∀ i : Fin (2 * n), xL i < xR i) ∧
    (∀ i : Fin (2 * n - 1), xR ⟨i.1, by omega⟩ < xL ⟨i.1 + 1, by omega⟩) ∧
    (∀ i j : Fin (2 * n), i ≠ j → Disjoint (Set.Ioo (xL i) (xR i)) (Set.Ioo (xL j) (xR j))) ∧
    resonatorLength xL xR = (fun _ ↦ 1) ∧
    periodicSpacing hk2 (resonatorSpacing xL xR) sPer ∧
    (C1 *ᵥ (fun _ ↦ 1) = 0) ∧
    (C1.map Complex.ofReal =
      perturbedTridiagMatrix hk2 a₀ b₀ c₀ (capTopPert hk2 sPer) (capBotPert hk2 sPer) (2 * n)) ∧
    (∏ i : Fin 2, b₀ i ≠ 0) ∧
    (∏ i : Fin 2, c₀ i ≠ 0) ∧
    μ₀ ∈ omegaUpper hk2 a₀ b₀ c₀ 1 ∧
    μ₀ ∈ regionG hk2 a₀ b₀ c₀ ∧
    (∀ α : ℂ, μ₀ ∉ ContinuousLinearMap.essentialSpectrum ℂ
        (perturbedTridiagToeplitzOp hk2 a₀ b₀ c₀ α)) ∧
    (∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ α : ℂ,
      ∃ x : lp (fun _ : ℕ ↦ ℂ) 2,
        x ≠ 0 ∧ perturbedTridiagToeplitzOp hk2 a₀ b₀ c₀ α x = μ₀ • x ∧
        (∀ j : ℕ, 1 ≤ j →
          ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
            C * ((Nat.ceil ((j : ℝ) / (2 : ℝ)) : ℕ) : ℝ) *
              ρ ^ (Nat.ceil ((j : ℝ) / (2 : ℝ)) - 1))) ∧
    μ₀ ∈ omegaUpper hk2 a₀ b₀ c₀ (5 / 6 : ℝ)⁻¹ ∧
    (∃ C₁ C₂ C₃ C₄ C₅ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      let A := tridiagToeplitzMatrix hk2 a₀ b₀ c₀ (2 * n)
      let ε : ℝ := max C₁ ((n : ℝ) * C₂) * (11 / 12 : ℝ) ^ (n - 1)
      μ₀ ∈ closedPseudospectrum A ε ∧
      μ₀ ∈ A.pseudospectrum ε ∧
      ∃ v : EuclideanSpace ℂ (Fin (2 * n)), v ≠ 0 ∧
        ‖(A - μ₀ • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)).toEuclideanLin v‖ / ‖v‖ ≤
          max C₃ ((n : ℝ) * C₄) * (11 / 12 : ℝ) ^ (n - 1) ∧
        ∃ i₀ : Fin (2 * n), (∀ i : Fin (2 * n), ‖v i‖ ≤ ‖v i₀‖) ∧ 0 < ‖v i₀‖ ∧
          ∀ j : ℕ, 1 ≤ j → (hj : j ≤ 2 * n) →
            ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
              C₅ * (n : ℝ) * (11 / 12 : ℝ) ^ (Nat.ceil ((j : ℝ) / (2 : ℝ)) - 1)) := by
  intro hk2 xL xR sPer a₀ b₀ c₀ C1 μ₀
  have hLR : ∀ i : Fin (2 * n), xL i < xR i := fun i ↦ by dsimp only [xR]; linarith
  have hlen : resonatorLength xL xR = fun _ ↦ 1 := by
    ext i; rw [resonatorLength_def]; dsimp only [xR]; ring
  have hper : periodicSpacing hk2 (resonatorSpacing xL xR) sPer := by
    rw [periodicSpacing_def]
    intro i
    rw [resonatorSpacing_def]
    dsimp only [xL, xR]
    rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
    · have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      have hmod : (i.1 + 1) % 2 = 1 := by omega
      have hs0 : sPer ⟨i.1 % 2, Nat.mod_lt i.1 hk2⟩ = 1 := by simp [sPer, h0]
      rw [hs0, hdiv, hmod, h0]
      push_cast
      ring
    · have hdiv : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
      have hmod : (i.1 + 1) % 2 = 0 := by omega
      have hs1 : sPer ⟨i.1 % 2, Nat.mod_lt i.1 hk2⟩ = 2 := by simp [sPer, h1]
      rw [hs1, hdiv, hmod, h1]
      push_cast
      ring
  have hsPer_pos : ∀ i : Fin 2, 0 < sPer i := fun i ↦ by fin_cases i <;> norm_num [sPer]
  have hs_pos : ∀ i : Fin (2 * n - 1), 0 < resonatorSpacing xL xR i := fun i ↦ by
    rw [periodicSpacing_def] at hper
    rw [hper i]
    exact hsPer_pos _
  have hRL : ∀ i : Fin (2 * n - 1), xR ⟨i.1, by omega⟩ < xL ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    have hs := hs_pos i
    rw [resonatorSpacing_def] at hs
    linarith
  have hdisj : ∀ i j : Fin (2 * n), i ≠ j →
      Disjoint (Set.Ioo (xL i) (xR i)) (Set.Ioo (xL j) (xR j)) := fun i j hij ↦
    resonator_disjoint hLR hRL hij
  have hN1 : 1 ≤ 2 * n := by omega
  have hrow0 : C1 *ᵥ (fun _ ↦ 1) = 0 :=
    gaugeCapacitanceMatrix_mulVec_one hN1 one_ne_zero (resonatorLength_pos hLR) hs_pos
  have hmat : C1.map Complex.ofReal =
      perturbedTridiagMatrix hk2 a₀ b₀ c₀ (capTopPert hk2 sPer) (capBotPert hk2 sPer) (2 * n) := by
    change (gaugeCapacitanceMatrix (2 * n) 1 (resonatorLength xL xR)
        (resonatorSpacing xL xR)).map Complex.ofReal = _
    rw [hlen]
    have hgen : ∀ (N : ℕ), N = n * 2 → ∀ (s : Fin (N - 1) → ℝ),
        periodicSpacing hk2 s sPer →
        (gaugeCapacitanceMatrix N 1 (fun _ ↦ 1) s).map Complex.ofReal =
          perturbedTridiagMatrix hk2 a₀ b₀ c₀ (capTopPert hk2 sPer) (capBotPert hk2 sPer) N := by
      rintro N rfl s hper'
      exact map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix hn hk2 (by omega) hper'
    exact hgen (2 * n) (Nat.mul_comm 2 n) (resonatorSpacing xL xR) hper
  have hsPer_ne : ∀ i : Fin 2, sPer i ≠ 0 := fun i ↦ (hsPer_pos i).ne'
  have hb_ne : ∏ i : Fin 2, b₀ i ≠ 0 := prod_capSuper_ne_zero hsPer_ne
  have hc_ne : ∏ i : Fin 2, c₀ i ≠ 0 := prod_capSub_ne_zero hsPer_ne
  have hμ_upp1 : μ₀ ∈ omegaUpper hk2 a₀ b₀ c₀ 1 := dimer_winding_lt_zero le_rfl (by norm_num)
  have hμ_G : μ₀ ∈ regionG hk2 a₀ b₀ c₀ := by
    rw [regionG_eq_omegaLower_union_omegaUpper]
    exact Or.inr hμ_upp1
  have hμ_uppR : μ₀ ∈ omegaUpper hk2 a₀ b₀ c₀ (5 / 6 : ℝ)⁻¹ := by
    rw [show (5 / 6 : ℝ)⁻¹ = (6 / 5 : ℝ) by norm_num]
    exact dimer_winding_lt_zero (by norm_num) le_rfl
  obtain ⟨hess, _, hskin⟩ := thm_skin_effect_regionG hk2 a₀ b₀ c₀ hb_ne hc_ne hμ_G
  obtain ⟨ρ, C, hρ₀, hρ₁, hC, hvec⟩ :=
    (thm_exponential_decay_capacitance_operators hk2 a₀ b₀ c₀ hb_ne hc_ne (hess 0)).1 hμ_upp1
  obtain ⟨C₁, C₂, C₃, C₄, C₅, hC₁, hC₂, hC₃, hC₄, hC₅, hpsd⟩ :=
    thm_exponential_decay_tridiag_k_matrices hk2 a₀ b₀ c₀ hb_ne hc_ne
      (by norm_num : (0 : ℝ) < 5 / 6) (by norm_num : (5 / 6 : ℝ) < 1)
      (by norm_num : (5 / 6 : ℝ) < 11 / 12)
  obtain ⟨hinc_cl, hinc_op, hpeig⟩ := hpsd (2 * n) hN1
  have h2c : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  have hcN : Nat.ceil (((2 * n : ℕ) : ℝ) / (2 : ℝ)) = n := by
    rw [← h2c, nat_ceil_div_eq hk2 hN1]
    omega
  obtain ⟨v, hv_ne, hv_res, i₀, hi₀_max, hi₀_pos, hv_dec⟩ := hpeig μ₀ (Or.inr hμ_uppR)
  refine ⟨hLR, hRL, hdisj, hlen, hper, hrow0, hmat, hb_ne, hc_ne, hμ_upp1, hμ_G, hess,
    ⟨ρ, C, hρ₀, hρ₁, hC, fun α ↦ ?_⟩, hμ_uppR,
    C₁, C₂, C₃, C₄, C₅, hC₁, hC₂, hC₃, hC₄, hC₅, ?_⟩
  · obtain ⟨x, hx_ne, hx_eig, _, hx_dec1⟩ := hvec α
    exact ⟨x, hx_ne, hx_eig, hx_dec1⟩
  · refine ⟨?_, ?_, v, hv_ne, ?_, i₀, hi₀_max, hi₀_pos, fun j hj1 hj2 ↦ ?_⟩
    · simpa only [h2c, hcN] using hinc_cl (Or.inl (Or.inr hμ_uppR))
    · simpa only [h2c, hcN] using hinc_op (Or.inl (Or.inr hμ_uppR))
    · simpa only [h2c, hcN] using hv_res
    · simpa only [h2c, hcN] using (hv_dec j hj1 hj2).1 hμ_uppR

end Papers.arxiv_2401_12626
end
