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

public import Papers.arxiv_2404_10403.Defs
public import Papers.arxiv_2404_10403.ForwardProblem
public import Papers.arxiv_2404_10403.MittagLefflerMonotonicity
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Parameter Inverse Problem for the Time-Fractional Order

Section 5 (first part) of Ravshan Ashurov and Ilyoskhuja Sulaymonov,
*Determining the order of time and spatial fractional derivatives* (`arXiv:2404.10403v1`):
necessary and sufficient solvability and uniqueness for the one-parameter inverse problem of
determining $\rho \in [\rho_0, 1)$ from the single observation $|\langle v_1, u(t_0)\rangle| = d_0$
at a sufficiently large time $t_0 \ge T_0$ (Theorem 2.5).

## Main declarations

- `Papers.arxiv_2404_10403.abs_inner_basis_zero_isForwardSolution`: Fourier mode identity
  $|\langle v_1, u(t)\rangle| = |\varphi_1| E_\rho(-\lambda_1^\sigma t^\rho)$ for any strong
  forward solution $u$.
- `Papers.arxiv_2404_10403.first_inverse_problem_unique_iff`: Theorem 2.5
  (`main.tex:262-267`, `520-530`), characterizing unique solvability of the first inverse problem
  with $\rho \in [\rho_0, 1)$ by
  $e^{-\lambda_1^\sigma t_0} < d_0 / |\varphi_1| \le E_{\rho_0}(-\lambda_1^\sigma t_0^{\rho_0})$.

## Source correspondence

- Eq. (2.4), Definition 2.4 (`main.tex:247-258`, `522-525`):
  `Papers.arxiv_2404_10403.abs_inner_basis_zero_isForwardSolution`.
- Theorem 2.5 (repaired Eq. (2.5), `main.tex:262-267`, `520-530`):
  `Papers.arxiv_2404_10403.first_inverse_problem_unique_iff`.

## Formalization notes

- In Eq. (2.5) (`main.tex:265`), the paper omits the factor $\lambda_1^\sigma$ inside the
  upper bound $E_{\rho_0}(-\lambda_1^\sigma t_0^{\rho_0})$ and writes weak/strict inequalities
  at the wrong endpoints
  ($e^{-\lambda_1^\sigma t_0} \le d_0 / |\varphi_1| < E_{\rho_0}(-t_0^{\rho_0})$);
  since $\rho \in [\rho_0, 1)$ is half-open on the right and
  $\rho \mapsto E_\rho(-\lambda_1^\sigma t_0^\rho)$ is strictly decreasing on $[\rho_0, 1]$ with
  value $e^{-\lambda_1^\sigma t_0}$ at $\rho = 1$, the sharp image condition is
  $e^{-\lambda_1^\sigma t_0} < d_0 / |\varphi_1| \le E_{\rho_0}(-\lambda_1^\sigma t_0^{\rho_0})$.
  See `Papers/arxiv_2404_10403/Errata.lean` (`erratum_t2_missing_lambda_pow_sigma`).
-/

public section

open scoped InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

section FirstInverseProblem

/-- First-mode Fourier projection identity for any strong forward solution:
$|\langle v_1, u(t)\rangle| = |\varphi_1| E_\rho(-\lambda_1^\sigma t^\rho)$ for $t \in [0, T]$. -/
theorem abs_inner_basis_zero_isForwardSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ T : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hT : 0 < T) {u : ℝ → H}
    (hu : IsForwardSolution b eigval φ ρ σ T u)
    (hdiff : DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0)) (Set.Ioo 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |⟪b 0, u t⟫_ℝ| = |b.repr φ 0| * Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t ^ ρ) := by
  rw [forward_problem_unique b heig φ hρ0 hρ1 hT hu hdiff t ht,
    forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 ht.1 0, abs_mul]
  have hξ : 0 ≤ (eigval 0) ^ σ * t ^ ρ :=
    mul_nonneg (Real.rpow_nonneg (heig.pos 0).le σ) (Real.rpow_nonneg ht.1 ρ)
  have hml_pos : 0 < Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t ^ ρ) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos (β := 1) hρ0 hρ1.le hρ1.le hξ
  rw [abs_of_pos hml_pos]

/-- **Theorem 2.5 (repaired Eq. (2.5), `main.tex:262-267`, `520-530`)**:
given $\varphi \in H$ with $\varphi_1 = \langle \varphi, v_1\rangle \neq 0$, $\sigma > 0$, and
$\rho_0 \in (0, 1)$, there exists $T_0 \ge 2$ such that for all $T \ge t_0 \ge T_0$, there
exists a unique strong solution $(u, \rho)$ of the first inverse problem with
$\rho \in [\rho_0, 1)$ if and only if
$$e^{-\lambda_1^\sigma t_0} < \frac{d_0}{|\varphi_1|} \le
E_{\rho_0}(-\lambda_1^\sigma t_0^{\rho_0}).$$ -/
theorem first_inverse_problem_unique_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) (hφ0 : b.repr φ 0 ≠ 0)
    {σ ρ₀ : ℝ} (hσ : 0 < σ) (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ < 1) :
    ∃ T₀ ≥ 2, ∀ {T t₀ d₀ : ℝ}, T₀ ≤ t₀ → t₀ ≤ T →
      ((∃ u ρ, ρ ∈ Set.Icc ρ₀ 1 ∧
          IsFirstInverseSolution b eigval φ σ T t₀ d₀ u ρ ∧
          DifferentiableOn ℝ
            (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
            (Set.Ioo 0 T)) ↔
        (Real.exp (-(eigval 0) ^ σ * t₀) < d₀ / |b.repr φ 0| ∧
          d₀ / |b.repr φ 0| ≤ Real.mittagLefflerOne ρ₀ (-(eigval 0) ^ σ * t₀ ^ ρ₀))) ∧
      ∀ {u₁ ρ₁ u₂ ρ₂},
        ρ₁ ∈ Set.Icc ρ₀ 1 → IsFirstInverseSolution b eigval φ σ T t₀ d₀ u₁ ρ₁ →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₁) 0 (fun s ↦ u₁ s - u₁ 0))
          (Set.Ioo 0 T) →
        ρ₂ ∈ Set.Icc ρ₀ 1 → IsFirstInverseSolution b eigval φ σ T t₀ d₀ u₂ ρ₂ →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₂) 0 (fun s ↦ u₂ s - u₂ 0))
          (Set.Ioo 0 T) →
        ρ₁ = ρ₂ ∧ Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  obtain ⟨T₀, hT₀, hanti_all⟩ :=
    exists_threshold_strictAntiOn_mittagLefflerOne (heig.pos 0) hσ hρ₀0 hρ₀1
  refine ⟨T₀, hT₀, fun {T t₀ d₀} ht₀ ht₀T ↦ ?_⟩
  have ht₀_pos : 0 < t₀ := by linarith
  have hT_pos : 0 < T := by linarith
  have hφ_abs_pos : 0 < |b.repr φ 0| := abs_pos.mpr hφ0
  obtain ⟨_, hanti⟩ := hanti_all le_rfl ht₀
  let g : ℝ → ℝ := fun r ↦ Real.mittagLefflerOne r (-(eigval 0) ^ σ * t₀ ^ r)
  have hg1 : g 1 = Real.exp (-(eigval 0) ^ σ * t₀) := by
    dsimp only [g]
    rw [Real.rpow_one, Real.mittagLefflerOne_one]
  have hg_cont : ContinuousOn g (Set.Icc ρ₀ 1) := fun r hr ↦
    (differentiableAt_mittagLefflerOne_neg_rpow (heig.pos 0) ht₀_pos
      (hρ₀0.trans_le hr.1)).continuousAt.continuousWithinAt
  have hobs_iff : ∀ {u ρ},
      ρ ∈ Set.Icc ρ₀ 1 →
      IsFirstInverseSolution b eigval φ σ T t₀ d₀ u ρ →
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
        (Set.Ioo 0 T) →
      g ρ = d₀ / |b.repr φ 0| := by
    intro u ρ _ hsol hdiff
    have h1 := abs_inner_basis_zero_isForwardSolution b heig φ hsol.1.1 hsol.1.2 hT_pos
      hsol.2.1 hdiff ⟨ht₀_pos.le, ht₀T⟩
    rw [hsol.2.2] at h1
    exact (eq_div_iff hφ_abs_pos.ne').mpr (by linarith)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, ρ, hρ_icc, hsol, hdiff⟩
    have hgr : g ρ = d₀ / |b.repr φ 0| := hobs_iff hρ_icc hsol hdiff
    rw [← hgr, ← hg1]
    exact ⟨hanti hρ_icc ⟨hρ₀1.le, le_rfl⟩ hsol.1.2,
      hanti.antitoneOn ⟨le_rfl, hρ₀1.le⟩ hρ_icc hρ_icc.1⟩
  · rintro ⟨hlow, hhigh⟩
    rw [← hg1] at hlow
    obtain ⟨ρ, hρ_icc, hgr⟩ := intermediate_value_Icc' hρ₀1.le hg_cont ⟨hlow.le, hhigh⟩
    have hρ_lt1 : ρ < 1 := by
      rcases eq_or_lt_of_le hρ_icc.2 with rfl | hlt
      · linarith
      · exact hlt
    have hρ0 : 0 < ρ := hρ₀0.trans_le hρ_icc.1
    let u : ℝ → H := forwardSeries b eigval φ ρ σ
    refine ⟨u, ρ, hρ_icc, ⟨⟨hρ0, hρ_lt1⟩,
      forwardSeries_isForwardSolution b heig φ hρ0 hρ_lt1, ?_⟩,
      forwardSeries_differentiableOn_riemannLiouvilleIntegral b heig φ hρ0 hρ_lt1⟩
    dsimp only [u]
    rw [forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ_lt1 ht₀_pos.le 0, abs_mul]
    have hml_pos : 0 < g ρ := by
      dsimp only [g]
      rw [Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos (β := 1) hρ0 hρ_lt1.le hρ_lt1.le
        (mul_nonneg (Real.rpow_nonneg (heig.pos 0).le σ) (Real.rpow_nonneg ht₀_pos.le ρ))
    change |b.repr φ 0| * |g ρ| = d₀
    rw [abs_of_pos hml_pos, hgr, mul_div_cancel₀ _ hφ_abs_pos.ne']
  · intro u₁ ρ₁ u₂ ρ₂ hρ₁ hsol₁ hdiff₁ hρ₂ hsol₂ hdiff₂
    have h1 : g ρ₁ = d₀ / |b.repr φ 0| := hobs_iff hρ₁ hsol₁ hdiff₁
    have h2 : g ρ₂ = d₀ / |b.repr φ 0| := hobs_iff hρ₂ hsol₂ hdiff₂
    have hρ_eq : ρ₁ = ρ₂ := hanti.injOn hρ₁ hρ₂ (h1.trans h2.symm)
    refine ⟨hρ_eq, fun t ht ↦ ?_⟩
    subst hρ_eq
    rw [forward_problem_unique b heig φ hsol₁.1.1 hsol₁.1.2 hT_pos hsol₁.2.1 hdiff₁ t ht,
      forward_problem_unique b heig φ hsol₂.1.1 hsol₂.1.2 hT_pos hsol₂.2.1 hdiff₂ t ht]

end FirstInverseProblem

end Papers.arxiv_2404_10403
