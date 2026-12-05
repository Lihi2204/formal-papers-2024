module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yassine Nabou and Ion Necoara, "Moving higher-order Taylor approximations method for smooth
constrained minimization problems", arXiv:2402.15022, https://arxiv.org/abs/2402.15022.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_15022.KLConvergence

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetric `q ≤ p` Kurdyka–Łojasiewicz Convergence (Section 4.3)

Formalizes the symmetric `q ≤ p` case of Theorem 4.9 (`\label{th:kl}`, lines 833 and 874) —
both the abstract KL-descent convergence and Łojasiewicz rate trichotomy core and the
unconstrained (`m = 0`) end-to-end specialization using `θ₂ = M / 2`. (For the counterexample
refuting the literal KL-closure remark in Remark 4.10 at `ex_article_rev2.tex:947`, see
`Papers/arxiv_2402_15022/Remark410Counterexample.lean`.)

## Main declarations

- `Papers.arxiv_2402_15022.mtaKLGammaSymm`, `Papers.arxiv_2402_15022.mtaKLGammaSymm_def`,
  `Papers.arxiv_2402_15022.mtaKLGammaSymm_apply`, `Papers.arxiv_2402_15022.mtaKLGammaSymm_pos`,
  `Papers.arxiv_2402_15022.mtaKLGammaSymm_eq_mtaKLGamma`
- `Papers.arxiv_2402_15022.mta_kl_global_convergence_of_q_le_p`,
  `Papers.arxiv_2402_15022.mta_kl_lojasiewicz_rates_of_q_le_p`
- `Papers.arxiv_2402_15022.exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained_of_theta2`,
  `Papers.arxiv_2402_15022.mta_kl_convergence_of_subdiffKL_unconstrained_of_q_le_p`,
  `Papers.arxiv_2402_15022.mta_kl_lojasiewicz_of_subdiffKL_unconstrained_of_q_le_p`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Theorem 4.9 (`\label{th:kl}`, lines 833 and 874, *"the case where q ≤ p is similar"*):
  `mtaKLGammaSymm`, `mta_kl_global_convergence_of_q_le_p`,
  `mta_kl_lojasiewicz_rates_of_q_le_p`, `mta_kl_convergence_of_subdiffKL_unconstrained_of_q_le_p`,
  and `mta_kl_lojasiewicz_of_subdiffKL_unconstrained_of_q_le_p`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 4.9 (`(2 * D) ^ (p - q)` diameter factor and
Case-2 omission of constrained `m ≥ 1`).
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Symmetric `q ≤ p` Theorem 4.9 Constant and Abstract KL-Descent Core -/

section SymmetricKLCore

/-- Symmetric `q ≤ p` Theorem 4.9 constant with diameter factor `(2 * D) ^ (p - q)`:
`(B₂ + η₁ + B₁ * (2 * D) ^ (p - q)) ^ ((q + 1) / q) * (2 * (q + 1)! / R_q)`. -/
noncomputable def mtaKLGammaSymm (p q : ℕ) (R_q B₁ B₂ η₁ D : ℝ) : ℝ :=
  (B₂ + η₁ + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) ^ (((q : ℝ) + 1) / (q : ℝ)) *
    (2 * ((q + 1).factorial : ℝ) / R_q)

theorem mtaKLGammaSymm_def (p q : ℕ) (R_q B₁ B₂ η₁ D : ℝ) :
    mtaKLGammaSymm p q R_q B₁ B₂ η₁ D =
      (B₂ + η₁ + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) ^ (((q : ℝ) + 1) / (q : ℝ)) *
        (2 * ((q + 1).factorial : ℝ) / R_q) := by rfl

@[simp, grind =]
theorem mtaKLGammaSymm_apply (p q : ℕ) (R_q B₁ B₂ η₁ D : ℝ) :
    mtaKLGammaSymm p q R_q B₁ B₂ η₁ D =
      (B₂ + η₁ + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) ^ (((q : ℝ) + 1) / (q : ℝ)) *
        (2 * ((q + 1).factorial : ℝ) / R_q) := by rfl

theorem mtaKLGammaSymm_pos {p q : ℕ} {R_q B₁ B₂ η₁ D : ℝ} (hRq : 0 < R_q)
    (hB_pos : 0 < B₂ + η₁ + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) :
    0 < mtaKLGammaSymm p q R_q B₁ B₂ η₁ D :=
  mul_pos (Real.rpow_pos_of_pos hB_pos _) (div_pos (by positivity) hRq)

theorem mtaKLGammaSymm_eq_mtaKLGamma (p q : ℕ) (R_q B₁ B₂ η₁ D : ℝ) :
    mtaKLGammaSymm p q R_q B₁ B₂ η₁ D = mtaKLGamma q p 0 R_q B₂ B₁ η₁ D := by
  simp

variable {E : Type*} [NormedAddCommGroup E]

/-- **Theorem 4.9(1) symmetric `q ≤ p` case** (`\label{th:kl}`, lines 833 and 874): global Cauchy
summability, full-sequence convergence, and both desingularizing error bounds with exponent
`1 / (q + 1)`. -/
theorem mta_kl_global_convergence_of_q_le_p [CompleteSpace E] {x : ℕ → E} {S G_norm : ℕ → ℝ}
    {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) {R_q B₁ B₂ η₁ D η_kl : ℝ} {κ : ℝ → ℝ} {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hRq : 0 < R_q)
    (hB_pos : 0 < B₂ + η₁ + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) (hB₁_nn : 0 ≤ B₁)
    (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D) (hS_nn : ∀ k ≥ 1, 0 ≤ S k)
    (hdesc : ∀ k ≥ 1,
      (R_q / (2 * ((q + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x k - x (k - 1)‖ ^ (q + 1)) ≤
        S k - S (k + 1))
    (hgrad : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ p + B₂ * ‖x k - x (k - 1)‖ ^ q +
        η₁ * ‖x k - x (k - 1)‖ ^ min p q)
    (hκ : TauCeti.IsDesingularizingOn η_kl κ) (hS_lt : ∀ k ≥ k₁, S k < η_kl)
    (hkl : ∀ k ≥ k₁, 0 < S k → 1 ≤ deriv κ (S k) * G_norm k) :
    ∃ xStar : E,
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∃ ρ₁ > (0 : ℝ), ∀ k ≥ k₁,
        ‖x k - xStar‖ ≤ ρ₁ * max (κ (S k)) (S k ^ ((1 : ℝ) / ((q : ℝ) + 1)))) ∧
      (∃ ρ₂ > (0 : ℝ), ∀ k ≥ k₁ + 1,
        ‖x k - xStar‖ ≤ ρ₂ * max (κ (S k)) (S (k - 1) ^ ((1 : ℝ) / ((q : ℝ) + 1)))) := by
  refine mta_kl_global_convergence hq hqp hk₁ hRq hB_pos hB₁_nn hD hS_nn
    (fun k hk ↦ by simpa only [sub_zero] using hdesc k hk)
    (fun k hk ↦ ?_) hκ hS_lt hkl
  have hg := hgrad k hk
  rw [min_comm p q] at hg
  linarith

/-- **Theorem 4.9(2) symmetric `q ≤ p` case** (`\label{th:kl}`, lines 833, 849–870, and 874):
Łojasiewicz rate trichotomy for `κ(s) = s ^ (1 - ν)` (`ν ∈ [0, 1)`) around threshold
`q / (q + 1)` using `Γ = mtaKLGammaSymm p q R_q B₁ B₂ η₁ D`. -/
theorem mta_kl_lojasiewicz_rates_of_q_le_p [CompleteSpace E] {x : ℕ → E} {S G_norm : ℕ → ℝ}
    {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) {R_q B₁ B₂ η₁ D η_kl ν : ℝ} {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hRq : 0 < R_q)
    (hB_pos : 0 < B₂ + η₁ + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) (hB₁_nn : 0 ≤ B₁)
    (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D)
    (hS_nn : ∀ k ≥ 1, 0 ≤ S k) (hS_lim : Tendsto S atTop (𝓝 0))
    (hdesc : ∀ k ≥ 1,
      (R_q / (2 * ((q + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x k - x (k - 1)‖ ^ (q + 1)) ≤
        S k - S (k + 1))
    (hgrad : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ p + B₂ * ‖x k - x (k - 1)‖ ^ q +
        η₁ * ‖x k - x (k - 1)‖ ^ min p q)
    (hν : ν ∈ Set.Ico (0 : ℝ) 1) (hη_kl : 0 < η_kl) (hS_lt : ∀ k ≥ k₁, S k < η_kl)
    (hkl : ∀ k ≥ k₁, 0 < S k → 1 ≤ deriv (fun s : ℝ ↦ s ^ (1 - ν)) (S k) * G_norm k) :
    let Γ := mtaKLGammaSymm p q R_q B₁ B₂ η₁ D
    ∃ xStar : E, ∃ ρ > (0 : ℝ),
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (ν = 0 → ∃ k₀ ≥ k₁, ∀ k ≥ k₀, x k = xStar) ∧
      (ν ∈ Set.Ioc 0 ((q : ℝ) / ((q : ℝ) + 1)) →
        Optimization.ConvergesRLinearlyTo x xStar ∧
        (S k₁ ≤ 1 → ∀ k > k₁, ‖x k - xStar‖ ≤
          ρ * (Γ ^ ((q : ℝ) / (ν * ((q : ℝ) + 1) ^ 2)) /
            (1 + Γ ^ ((q : ℝ) / (ν * ((q : ℝ) + 1)))) ^ ((1 : ℝ) / ((q : ℝ) + 1))) ^
              (k - (1 + k₁)) * S k₁ ^ ((1 : ℝ) / ((q : ℝ) + 1))) ∧
        ((∀ j, S (j + 1) ≤ S j) → S 0 ≤ 1 → ∀ k > k₁, ‖x k - xStar‖ ≤
          ρ * (Γ ^ ((q : ℝ) / (ν * ((q : ℝ) + 1) ^ 2)) /
            (1 + Γ ^ ((q : ℝ) / (ν * ((q : ℝ) + 1)))) ^ ((1 : ℝ) / ((q : ℝ) + 1))) ^
              (k - (1 + k₁)) * S 0 ^ ((1 : ℝ) / ((q : ℝ) + 1)))) ∧
      (ν ∈ Set.Ioo ((q : ℝ) / ((q : ℝ) + 1)) 1 →
        ∃ α > (0 : ℝ), ∀ k > k₁, ‖x k - xStar‖ ≤
          (ρ * α ^ (1 - ν)) /
            ((k - k₁ : ℕ) : ℝ) ^ (((q : ℝ) * (1 - ν)) / (ν * ((q : ℝ) + 1) - (q : ℝ)))) := by
  dsimp only
  rw [mtaKLGammaSymm_eq_mtaKLGamma]
  refine mta_kl_lojasiewicz_rates hq hqp hk₁ hRq hB_pos hB₁_nn hD hS_nn hS_lim
    (fun k hk ↦ by simpa only [sub_zero] using hdesc k hk)
    (fun k hk ↦ ?_) hν hη_kl hS_lt hkl
  have hg := hgrad k hk
  rw [min_comm p q] at hg
  linarith

end SymmetricKLCore

/-! ### 2. Unconstrained (`m = 0`) Symmetric `q ≤ p` End-to-End Theorem 4.9 -/

section EndToEndTheorem49SymmUnconstrained

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unconstrained (`m = 0`) Lyapunov limiting-subdifferential bound for arbitrary regularization
parameter `θ₂ ∈ [0, M]` (used with `θ₂ = M / 2` in the `q ≤ p` Theorem 4.9 proof). -/
theorem exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained_of_theta2 {F₀ h : E → ℝ}
    {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M θ₂ η₁ η₂ η₃ : ℝ} {L_q M_q : Fin 0 → ℝ}
    {x_curr x_next : E} {u_next : Fin 0 → ℝ} {Λ_next : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hMp : L_p ≤ M_p)
    (hθ₂ : θ₂ ∈ Set.Icc 0 M)
    (hakkt : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u_next Λ_next) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    ∃ G ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F p q θ₁ θ₂)
        (x_next, u_next, x_curr),
      ‖G‖ ≤ mtaConstC1 p L_p M_p * ‖x_next - x_curr‖ ^ p +
          (M / (q.factorial : ℝ)) * ‖x_next - x_curr‖ ^ q +
          η₁ * ‖x_next - x_curr‖ ^ min p q := by
  intro θ₁
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, _, hF₀_cd, hF₀_lip, _⟩
  rcases isMTAApproxKKT_iff.mp hakkt with ⟨_, hΛ_mem, hakkt_grad, _, _⟩
  set d := ‖x_next - x_curr‖
  let regCoeff : ℝ := (θ₁ / (p.factorial : ℝ)) * d ^ (p - 1) +
    (θ₂ / (q.factorial : ℝ)) * d ^ (q - 1)
  let gx : E := ∇ F₀ x_next + Λ_next + regCoeff • (x_next - x_curr)
  let gu : Fin 0 → ℝ := Fin.elim0
  let gz : E := regCoeff • (x_curr - x_next)
  have hsub : IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x_next u_next x_curr gx gu gz := by
    refine isMTALyapunovSubgrad_iff.mpr ⟨⟨Λ_next, hΛ_mem, ?_⟩, fun i ↦ Fin.elim0 i, rfl⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  let v₁ : E := ∇ F₀ x_next - ∇ (fun y ↦ Optimization.highOrderTaylorPoly F₀ p x_curr y) x_next
  let v₂ : E := ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ_next
  have hv₁ : ‖v₁‖ ≤ (L_p / (p.factorial : ℝ)) * d ^ p := by
    have hfd := hF₀_lip.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp hF₀_cd x_curr x_next
    have h1 := (InnerProductSpace.toDual ℝ E).norm_map v₁
    dsimp only [v₁] at h1 ⊢
    rw [map_sub, toDual_gradient, toDual_gradient] at h1
    rwa [← h1]
  have hv₂ : ‖v₂‖ ≤ η₁ * d ^ min p q := by
    simpa [v₂, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hakkt_grad
  have hpow_p : d ^ (p - 1) * d = d ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hpow_q : d ^ (q - 1) * d = d ^ q := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have hgx_eq : gx = v₁ + v₂ -
      ((((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_next - x_curr)) -
      ((((M - θ₂) / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr)) := by
    dsimp only [gx, v₁, v₂, regCoeff]
    rw [gradient_mtaObjModel hp hq hF₀_cd.contDiffAt M_p M x_next]
    simp only [sub_div, sub_mul, add_smul, sub_smul]
    abel
  have hMp_θ₁_nn : 0 ≤ M_p - θ₁ := by dsimp only [θ₁]; rw [mtaLyapunovTheta1_apply]; linarith
  have hθ₁_nn : 0 ≤ θ₁ := by dsimp only [θ₁]; rw [mtaLyapunovTheta1_apply]; linarith
  have hM_θ₂_nn : 0 ≤ M - θ₂ := sub_nonneg.mpr hθ₂.2
  have hθ₂_nn : 0 ≤ θ₂ := hθ₂.1
  have hreg1_norm : ‖(((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_next - x_curr)‖ =
      ((M_p - θ₁) / (p.factorial : ℝ)) * d ^ p := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_p]
  have hreg2_norm : ‖(((M - θ₂) / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr)‖ =
      ((M - θ₂) / (q.factorial : ℝ)) * d ^ q := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_q]
  have hgx_norm : ‖gx‖ ≤ (L_p / (p.factorial : ℝ)) * d ^ p + η₁ * d ^ min p q +
      ((M_p - θ₁) / (p.factorial : ℝ)) * d ^ p + ((M - θ₂) / (q.factorial : ℝ)) * d ^ q := by
    rw [hgx_eq]
    have h1 := norm_sub_le
      (v₁ + v₂ - ((((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_next - x_curr)))
      ((((M - θ₂) / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr))
    have h2 := norm_sub_le (v₁ + v₂)
      ((((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_next - x_curr))
    have h3 := norm_add_le v₁ v₂
    linarith [hreg1_norm, hreg2_norm]
  have hgz_norm : ‖gz‖ ≤ (θ₁ / (p.factorial : ℝ)) * d ^ p + (θ₂ / (q.factorial : ℝ)) * d ^ q := by
    dsimp only [gz, regCoeff]
    rw [add_smul]
    have h1 := norm_add_le (((θ₁ / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_curr - x_next))
      (((θ₂ / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_curr - x_next))
    have h2 : ‖((θ₁ / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_curr - x_next)‖ =
        (θ₁ / (p.factorial : ℝ)) * d ^ p := by
      rw [norm_smul, norm_sub_rev, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_p]
    have h3 : ‖((θ₂ / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_curr - x_next)‖ =
        (θ₂ / (q.factorial : ℝ)) * d ^ q := by
      rw [norm_smul, norm_sub_rev, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_q]
    linarith
  have hG_norm : ‖mtaLyapunovSubgradCLM gx gu gz‖ ≤
      mtaConstC1 p L_p M_p * d ^ p + (M / (q.factorial : ℝ)) * d ^ q + η₁ * d ^ min p q := by
    have htri : ‖mtaLyapunovSubgradCLM gx gu gz‖ ≤ ‖gx‖ + ‖gz‖ := by
      simpa [mtaTripletNorm_def] using norm_mtaLyapunovSubgradCLM_le gx gu gz
    have hcomb1 : (L_p / (p.factorial : ℝ)) * d ^ p + ((M_p - θ₁) / (p.factorial : ℝ)) * d ^ p +
        (θ₁ / (p.factorial : ℝ)) * d ^ p = mtaConstC1 p L_p M_p * d ^ p := by
      rw [mtaConstC1_def]; ring
    have hcomb2 : ((M - θ₂) / (q.factorial : ℝ)) * d ^ q + (θ₂ / (q.factorial : ℝ)) * d ^ q =
        (M / (q.factorial : ℝ)) * d ^ q := by ring
    linarith
  exact ⟨mtaLyapunovSubgradCLM gx gu gz, mtaLyapunovSubgradCLM_mem_limitingSubdiff hsmooth hsub,
    hG_norm⟩

private lemma mtaLyapunov_descent_unconstrained_symm {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ}
    {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin 0 → ℝ}
    {x_prev x_curr x_next : E} {u_curr u_next : Fin 0 → ℝ} {Λ_curr Λ_next : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hMp : L_p ≤ M_p)
    (hdesc : IsMTADescent F₀ h p q M_p M x_curr x_next)
    (hakkt_prev : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_prev x_curr u_curr Λ_curr)
    (hakkt_curr : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u_next Λ_next) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    mtaLyapunov F₀ h F p q θ₁ (M / 2) x_next u_next x_curr -
        mtaLyapunov F₀ h F p q θ₁ (M / 2) x_curr u_curr x_prev ≤
      -(M / (2 * ((q + 1).factorial : ℝ))) *
        (‖x_next - x_curr‖ ^ (q + 1) + ‖x_curr - x_prev‖ ^ (q + 1)) := by
  have hL := mta_primalLagrangian_descent_ascent (C_u := 0) hsmooth (fun i ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i) hdesc hakkt_prev hakkt_curr
  have hMp_nn : 0 ≤ M_p - L_p := sub_nonneg.mpr hMp
  have hp_nn : 0 ≤ ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
      (‖x_next - x_curr‖ ^ (p + 1) + ‖x_curr - x_prev‖ ^ (p + 1)) := by positivity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero,
    zero_mul, sub_zero, zero_div, mtaLyapunov_def, mtaLyapunovTheta1_apply] at hL ⊢
  calc primalLagrangian F₀ h F x_next u_next +
          (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_next - x_curr‖ ^ (p + 1) +
          (M / 2 / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) -
        (primalLagrangian F₀ h F x_curr u_curr +
          (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_curr - x_prev‖ ^ (p + 1) +
          (M / 2 / ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1))
      ≤ (-((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) -
          (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) +
        (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_next - x_curr‖ ^ (p + 1) +
        (M / 2 / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) -
        (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_curr - x_prev‖ ^ (p + 1) -
        (M / 2 / ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1) := by linarith
    _ = -(M / (2 * ((q + 1).factorial : ℝ))) *
          (‖x_next - x_curr‖ ^ (q + 1) + ‖x_curr - x_prev‖ ^ (q + 1)) -
        ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x_next - x_curr‖ ^ (p + 1) + ‖x_curr - x_prev‖ ^ (p + 1)) := by ring
    _ ≤ _ := by linarith

private lemma mtaLyapunov_compact_cluster_setup_unconstrained_symm [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ}
    {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin 0 → ℝ}
    {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hMp : L_p < M_p) (hM : 0 < M) (hη₃ : 0 ≤ η₃)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    let θ₂ := M / 2
    let φ := mtaLyapunovEReal F₀ h F p q θ₁ θ₂
    let w : ℕ → E × (Fin 0 → ℝ) × E := fun t ↦ (x (t + 1), u (t + 1), x t)
    ∃ D > (0 : ℝ), ∃ ξ_star : ℝ, ∃ Ω : Set (E × (Fin 0 → ℝ) × E),
      IsCompact Ω ∧ Ω.Nonempty ∧
      (∀ z ∈ Ω, φ z = (ξ_star : EReal)) ∧
      (∀ z ∈ Ω, (0 : (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z) ∧
      (∀ k, ‖x k‖ ≤ D) ∧
      (Tendsto (fun t ↦ Metric.infDist (w t) Ω) atTop (𝓝 0)) ∧
      (∀ k ≥ 1, 0 ≤ mtaLyapunov F₀ h F p q θ₁ θ₂ (x k) (u k) (x (k - 1)) - ξ_star) ∧
      Tendsto (fun k ↦ mtaLyapunov F₀ h F p q θ₁ θ₂ (x k) (u k) (x (k - 1)) - ξ_star)
        atTop (𝓝 0) ∧
      (∀ k ≥ 1,
        (M / (2 * ((q + 1).factorial : ℝ))) *
            (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x k - x (k - 1)‖ ^ (q + 1)) ≤
          (mtaLyapunov F₀ h F p q θ₁ θ₂ (x k) (u k) (x (k - 1)) - ξ_star) -
            (mtaLyapunov F₀ h F p q θ₁ θ₂ (x (k + 1)) (u (k + 1)) (x k) - ξ_star)) ∧
      (∀ k ≥ 1, ∃ G ∈ VariationalAnalysis.limitingSubdiff φ (w (k - 1)),
        ‖G‖ ≤ mtaConstC1 p L_p M_p * ‖x k - x (k - 1)‖ ^ p +
          (M / (q.factorial : ℝ)) * ‖x k - x (k - 1)‖ ^ q +
          η₁ * ‖x k - x (k - 1)‖ ^ min p q) := by
  intro θ₁ θ₂ φ w
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, _, _, _, _, _, _⟩
  have hx0 : x 0 ∈ feasibleSet F := mem_feasibleSet_iff.mpr fun i ↦ Fin.elim0 i
  obtain ⟨_, _, _, _, _, ⟨D, hD_pos, hD⟩, _⟩ :=
    mta_iterates_feasible_bounded hsmooth hsub hx0 hMp.le hM.le hη₃ (fun i ↦ Fin.elim0 i)
      hdesc hakkt
  have hstep_zero := tendsto_step_norm_zero_of_summable_pow
    (mta_summable_step_pow_of_lt hsmooth hsub hx0 hMp hM.le hη₃ (fun i ↦ Fin.elim0 i) hdesc hakkt)
  let K : Set (E × (Fin 0 → ℝ) × E) :=
    Metric.closedBall (0 : E) D ×ˢ
      (Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 0) ×ˢ Metric.closedBall (0 : E) D)
  have hK_comp : IsCompact K := (isCompact_closedBall 0 D).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_closedBall 0 D))
  have hw_mem : ∀ t : ℕ, w t ∈ K := fun t ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hD (t + 1),
      fun i _ ↦ Fin.elim0 i,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hD t⟩
  let ξ_fn : (E × (Fin 0 → ℝ) × E) → ℝ := fun z ↦ mtaLyapunov F₀ h F p q θ₁ θ₂ z.1 z.2.1 z.2.2
  have hξ_cont : Continuous ξ_fn := continuous_mtaLyapunov hsmooth θ₁ θ₂
  obtain ⟨w_min, _, hw_min⟩ := hK_comp.exists_isMinOn ⟨w 0, hw_mem 0⟩ hξ_cont.continuousOn
  have hanti_seq : ∀ t : ℕ, ξ_fn (w (t + 1)) ≤ ξ_fn (w t) := fun t ↦ by
    have hd := mtaLyapunov_descent_unconstrained_symm hsmooth hMp.le
      (hdesc (t + 1)) (hakkt t) (hakkt (t + 1))
    have hnn1 : 0 ≤ (M / (2 * ((q + 1).factorial : ℝ))) *
        (‖x (t + 2) - x (t + 1)‖ ^ (q + 1) + ‖x (t + 1) - x t‖ ^ (q + 1)) := by positivity
    dsimp [ξ_fn, w, θ₁, θ₂] at hd ⊢; linarith
  obtain ⟨ξ_star, hξ_lim, hξ_ge⟩ := mtaLyapunov_tendsto_of_bounded_below hanti_seq
    fun t ↦ hw_min (hw_mem t)
  let Ω : Set (E × (Fin 0 → ℝ) × E) := ⋂ N : ℕ, closure (w '' Set.Ici N)
  have hΩ_comp : IsCompact Ω := hK_comp.of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_closure)
    ((Set.iInter_subset _ 0).trans (closure_minimal (by rintro _ ⟨t, _, rfl⟩; exact hw_mem t)
      hK_comp.isClosed))
  obtain ⟨z₀, _, φ₀, hφ₀_mono, hφ₀_lim⟩ := hK_comp.tendsto_subseq hw_mem
  have hz₀_mem : z₀ ∈ Ω := Set.mem_iInter.2 fun N ↦ mem_closure_of_tendsto hφ₀_lim
    (eventually_atTop.2 ⟨N, fun n hn ↦ ⟨φ₀ n, (hφ₀_mono.id_le n).trans' hn, rfl⟩⟩)
  have hconst : ∀ z ∈ Ω, ξ_fn z = ξ_star := fun z hz ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (hξ_cont.continuousAt (x := z)) (ε / 2)
      (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hξ_lim (ε / 2) (half_pos hε)
    obtain ⟨y, ⟨t, htN, rfl⟩, hyz⟩ :=
      Metric.mem_closure_iff.1 (Set.mem_iInter.1 hz N) δ hδ_pos
    have h1 := hδ (by simpa [dist_comm] using hyz)
    have h2 := hN t htN
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [abs_sub_comm] at h1
    linarith [abs_sub_le (ξ_fn z) (ξ_fn (w t)) ξ_star]
  have hG_all : ∀ t : ℕ, ∃ G ∈ VariationalAnalysis.limitingSubdiff φ (w t),
      ‖G‖ ≤ mtaConstC1 p L_p M_p * ‖x (t + 1) - x t‖ ^ p +
        (M / (q.factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ q +
        η₁ * ‖x (t + 1) - x t‖ ^ min p q := fun t ↦
    exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained_of_theta2 hsmooth hMp.le
      ⟨div_nonneg hM.le zero_le_two, half_le_self hM.le⟩ (hakkt t)
  have h0_mem : ∀ z ∈ Ω,
      (0 : (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z := fun z hz ↦ by
    have hex : ∀ (n prev : ℕ), ∃ k ≥ prev + 1, dist (w k) z < 1 / ((n : ℝ) + 1) := fun n prev ↦ by
      obtain ⟨y, ⟨k, hk, rfl⟩, hyz⟩ := Metric.mem_closure_iff.1
        (Set.mem_iInter.1 hz (prev + 1)) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨k, hk, by simpa [dist_comm] using hyz⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
      (fun n prev ↦ Classical.choose (hex (n + 1) prev))
    have hψ_lim : Tendsto (fun n ↦ w (ψ n)) atTop (𝓝 z) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
      refine ⟨K₀, fun n hn ↦ ?_⟩
      have hdist : dist (w (ψ n)) z < 1 / ((n : ℝ) + 1) := by
        cases n with
        | zero => exact (Classical.choose_spec (hex 0 0)).2
        | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n))).2
      exact hdist.trans_le (le_trans (by gcongr) hK₀.le)
    let G : ℕ → (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ := fun n ↦ Classical.choose (hG_all (ψ n))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (n + 1) (ψ n))).1
    have hstep_sub : Tendsto (fun n ↦ ‖x (ψ n + 1) - x (ψ n)‖) atTop (𝓝 0) :=
      hstep_zero.comp hψ_mono.tendsto_atTop
    have hpow0 : ∀ r : ℕ, r ≠ 0 →
        Tendsto (fun n ↦ ‖x (ψ n + 1) - x (ψ n)‖ ^ r) atTop (𝓝 0) := fun r hr ↦ by
      simpa [zero_pow hr] using hstep_sub.pow r
    have hG_lim : Tendsto G atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (Classical.choose_spec (hG_all (ψ n))).2) <| by
      simpa using (((hpow0 p (by omega)).const_mul _).add
        ((hpow0 q (by omega)).const_mul _)).add ((hpow0 (min p q) (by omega)).const_mul _)
    have hval_lim : Tendsto (fun n ↦ (φ (w (ψ n))).toReal) atTop (𝓝 (φ z).toReal) := by
      have h1 : Tendsto (fun n ↦ ξ_fn (w (ψ n))) atTop (𝓝 (ξ_fn z)) :=
        (hξ_cont.continuousAt (x := z)).tendsto.comp hψ_lim
      simpa only [φ, mtaLyapunovEReal_apply, EReal.toReal_coe, ξ_fn] using h1
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto
      (by simp [φ, mtaLyapunovEReal_apply]) (by simp [φ, mtaLyapunovEReal_apply])
      (fun n ↦ (Classical.choose_spec (hG_all (ψ n))).1) hψ_lim hval_lim hG_lim
  have hinfDist0 : Tendsto (fun t ↦ Metric.infDist (w t) Ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    by_contra hnot; push Not at hnot
    have hex : ∀ n prev : ℕ, ∃ t ≥ prev + 1, ε ≤ Metric.infDist (w t) Ω := fun n prev ↦ by
      obtain ⟨t, ht, hge⟩ := hnot (prev + 1)
      exact ⟨t, ht, by simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hge⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
      (fun n prev ↦ Classical.choose (hex (n + 1) prev))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (n + 1) (ψ n))).1
    have hψ_ge : ∀ n, ε ≤ Metric.infDist (w (ψ n)) Ω := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hex 0 0)).2
      | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n))).2
    obtain ⟨z, _, χ, hχ_mono, hz_lim⟩ := hK_comp.tendsto_subseq fun n ↦ hw_mem (ψ n)
    have hz_Ω : z ∈ Ω := Set.mem_iInter.2 fun N ↦
      mem_closure_of_tendsto hz_lim (eventually_atTop.2 ⟨N, fun n hn ↦
        ⟨ψ (χ n), le_trans hn ((hψ_mono.comp hχ_mono).id_le n), rfl⟩⟩)
    have hinf_lim : Tendsto (fun n ↦ Metric.infDist (w (ψ (χ n))) Ω) atTop
        (𝓝 (Metric.infDist z Ω)) :=
      (Metric.continuous_infDist_pt Ω).continuousAt.tendsto.comp hz_lim
    rw [Metric.infDist_zero_of_mem hz_Ω] at hinf_lim
    linarith [ge_of_tendsto hinf_lim (Eventually.of_forall fun n ↦ hψ_ge (χ n))]
  have hS_nn' : ∀ k ≥ 1, 0 ≤ mtaLyapunov F₀ h F p q θ₁ θ₂ (x k) (u k) (x (k - 1)) - ξ_star :=
    fun k hk ↦ by
      have h := hξ_ge (k - 1); dsimp [ξ_fn, w] at h; rw [Nat.sub_add_cancel hk] at h; linarith
  have hS_lim' :
      Tendsto (fun k ↦ mtaLyapunov F₀ h F p q θ₁ θ₂ (x k) (u k) (x (k - 1)) - ξ_star)
        atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa [ξ_fn, w] using hξ_lim.sub_const ξ_star
  have hS_desc' : ∀ k ≥ 1,
      (M / (2 * ((q + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x k - x (k - 1)‖ ^ (q + 1)) ≤
        (mtaLyapunov F₀ h F p q θ₁ θ₂ (x k) (u k) (x (k - 1)) - ξ_star) -
          (mtaLyapunov F₀ h F p q θ₁ θ₂ (x (k + 1)) (u (k + 1)) (x k) - ξ_star) := by
    intro k hk
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    have hk_eq : k = t + 1 := by omega
    subst hk_eq
    have hd := mtaLyapunov_descent_unconstrained_symm hsmooth hMp.le
      (hdesc (t + 1)) (hakkt t) (hakkt (t + 1))
    dsimp [θ₁, θ₂] at hd ⊢; linarith
  refine ⟨D, hD_pos, ξ_star, Ω, hΩ_comp, ⟨z₀, hz₀_mem⟩,
    fun z hz ↦ by
      dsimp [φ]; rw [mtaLyapunovEReal_apply]; exact congrArg ((↑) : ℝ → EReal) (hconst z hz),
    h0_mem, hD, hinfDist0, hS_nn', hS_lim', hS_desc', fun k hk ↦ ?_⟩
  simpa [Nat.sub_add_cancel hk] using hG_all (k - 1)

private lemma mtaLyapunov_limit_isKKTPoint_unconstrained_symm [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ D : ℝ}
    {L_q M_q : Fin 0 → ℝ} {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E} {xStar : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hMp : L_p < M_p) (hM : 0 ≤ M) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hD : ∀ k, ‖x k‖ ≤ D)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)))
    (hx_lim : Tendsto x atTop (𝓝 xStar)) :
    IsKKTPoint F₀ h F xStar := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨_, _, hLp_pos, _⟩
  have hMp_nn : 0 ≤ M_p := hLp_pos.le.trans hMp.le
  have hx0 : x 0 ∈ feasibleSet F := mem_feasibleSet_iff.mpr fun i ↦ Fin.elim0 i
  have hfeas : ∀ k, x k ∈ feasibleSet F := fun _ ↦ mem_feasibleSet_iff.mpr fun i ↦ Fin.elim0 i
  have hstep_zero := tendsto_step_norm_zero_of_summable_pow
    (mta_summable_step_pow_of_lt hsmooth hsub hx0 hMp hM hη₃ (fun i ↦ Fin.elim0 i) hdesc hakkt)
  obtain ⟨xBar, φ_sub, hφ_mono, hxBar, hKKT⟩ := exists_subseq_tendsto_isKKTPoint hsmooth
    hMp_nn hM (fun i ↦ Fin.elim0 i) hη₂ (fun _ i ↦ Fin.elim0 i) le_rfl hD hfeas
    hstep_zero hakkt
  rwa [tendsto_nhds_unique (hx_lim.comp hφ_mono.tendsto_atTop) hxBar]

/-- **Theorem 4.9(1) end-to-end on unconstrained (`m = 0`) problem data for `q ≤ p`**:
under `HasSmoothData`, `HasFeasibleBoundedSublevels`, `q ≤ p`, `L_p < M_p`, `0 < M`,
`IsMTADescent`, `IsMTAApproxKKT`, and `VariationalAnalysis.IsSubdiffKLFun` for the Lyapunov
function with `θ₁ = (M_p - L_p) / 2` and `θ₂ = M / 2`, the full sequence converges to a
stationary point `xStar` with finite length and both `1 / (q + 1)` error bounds. -/
theorem mta_kl_convergence_of_subdiffKL_unconstrained_of_q_le_p [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ}
    {L_q M_q : Fin 0 → ℝ} {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F) (hqp : q ≤ p)
    (hMp : L_p < M_p) (hM : 0 < M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)))
    (hkl_fun : VariationalAnalysis.IsSubdiffKLFun
      (mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) (M / 2))) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    let S : ℝ → ℕ → ℝ := fun ξ_star k ↦
      mtaLyapunov F₀ h F p q θ₁ (M / 2) (x k) (u k) (x (k - 1)) - ξ_star
    ∃ xStar : E,
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      IsKKTPoint F₀ h F xStar ∧
      ∃ D > (0 : ℝ), ∃ ξ_star : ℝ, ∃ η_kl > (0 : ℝ), ∃ κ : ℝ → ℝ, ∃ k₁ : ℕ,
        1 ≤ k₁ ∧ (∀ k, ‖x k‖ ≤ D) ∧ (∀ k ≥ 1, 0 ≤ S ξ_star k) ∧
        Tendsto (S ξ_star) atTop (𝓝 0) ∧ TauCeti.IsDesingularizingOn η_kl κ ∧
        (∃ ρ₁ > (0 : ℝ), ∀ k ≥ k₁,
          ‖x k - xStar‖ ≤ ρ₁ * max (κ (S ξ_star k)) (S ξ_star k ^ ((1 : ℝ) / ((q : ℝ) + 1)))) ∧
        (∃ ρ₂ > (0 : ℝ), ∀ k ≥ k₁ + 1,
          ‖x k - xStar‖ ≤
            ρ₂ * max (κ (S ξ_star k)) (S ξ_star (k - 1) ^ ((1 : ℝ) / ((q : ℝ) + 1)))) := by
  intro θ₁ S
  rcases hasSmoothData_iff.mp hsmooth with ⟨_, hq, hLp_pos, _, _, _, _, _, _, _⟩
  obtain ⟨D, hD_pos, ξ_star, Ω, hΩ_comp, hΩ_ne, hconst, h0_mem, hD, hinfDist0,
      hS_nn, hS_lim, hS_desc, hG_all⟩ :=
    mtaLyapunov_compact_cluster_setup_unconstrained_symm hsmooth hsub hMp hM hη₃ hdesc hakkt
  have hkl_Ω : ∀ z ∈ Ω, VariationalAnalysis.HasLocalSubdiffKLAt
      (mtaLyapunovEReal F₀ h F p q θ₁ (M / 2)) z := fun z hz ↦ hkl_fun z ⟨0, h0_mem z hz⟩
  obtain ⟨_, _, δ, hδ_pos, η_kl, hη_pos, κ, hsat⟩ := satisfiesKLOnCompact_iff.mp
    (SatisfiesKLOnCompact.of_hasLocalSubdiffKLAt hΩ_comp hΩ_ne hconst hkl_Ω)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hinfDist0 (Iio_mem_nhds hδ_pos))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1
    ((hS_lim.comp (tendsto_add_atTop_nat 1)) (Iio_mem_nhds hη_pos))
  let k₁ : ℕ := max t₀ t₁ + 1
  have hk₁ : 1 ≤ k₁ := by omega
  let G : ℕ → (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ := fun k ↦
    Classical.choose (hG_all (max k 1) (le_max_right k 1))
  let B₁ : ℝ := mtaConstC1 p L_p M_p
  let B₂ : ℝ := M / (q.factorial : ℝ)
  have hB₁_nn : 0 ≤ B₁ := mtaConstC1_nonneg hLp_pos.le (by linarith)
  have hB₂_pos : 0 < B₂ := div_pos hM (by positivity)
  have hB_pos : 0 < B₂ + η₁ + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) := by
    have : 0 ≤ B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) := mul_nonneg hB₁_nn (by positivity)
    linarith
  have hkl_seq : ∀ k ≥ k₁, 0 < S ξ_star k → 1 ≤ deriv κ (S ξ_star k) * ‖G k‖ := by
    intro k hk hSk_pos
    have hk1 : 1 ≤ k := hk₁.trans hk
    have hdist_le : Metric.infDist (x k, u k, x (k - 1)) Ω ≤ δ := by
      have hmem := ht₀ (k - 1) (by omega)
      dsimp only [Set.mem_Iio] at hmem; rw [Nat.sub_add_cancel hk1] at hmem; exact hmem.le
    have hSk_lt : S ξ_star k < η_kl := by
      have hmem := ht₁ (k - 1) (by omega)
      dsimp only [Function.comp_apply, Set.mem_Iio] at hmem; rwa [Nat.sub_add_cancel hk1] at hmem
    have hG_mem : G k ∈ VariationalAnalysis.limitingSubdiff
        (mtaLyapunovEReal F₀ h F p q θ₁ (M / 2)) (x k, u k, x (k - 1)) := by
      simpa only [G, max_eq_left hk1, Nat.sub_add_cancel hk1] using
        (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).1
    have hφ_val : (mtaLyapunovEReal F₀ h F p q θ₁ (M / 2) (x k, u k, x (k - 1))).toReal ∈
        Set.Ioo ξ_star (ξ_star + η_kl) := by
      simp only [mtaLyapunovEReal_apply, EReal.toReal_coe, Set.mem_Ioo]
      dsimp [S] at hSk_pos hSk_lt; constructor <;> linarith
    have h1 := hsat.2 (x k, u k, x (k - 1)) hdist_le
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_bot _)
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_top _) hφ_val (G k) hG_mem
    simpa only [mtaLyapunovEReal_apply, EReal.toReal_coe] using h1
  obtain ⟨xStar, hsum, hx_lim, hb1, hb2⟩ := mta_kl_global_convergence_of_q_le_p hq hqp hk₁ hM
    hB_pos hB₁_nn
    (fun k _ ↦ (norm_sub_le _ _).trans ((add_le_add (hD k) (hD (k - 1))).trans_eq (by ring)))
    hS_nn hS_desc
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := hk₁.trans hk
      simpa only [G, max_eq_left hk1] using
        (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).2)
    hsat.1
    (fun k hk ↦ by
      have hmem := ht₁ (k - 1) (by omega)
      dsimp only [Function.comp_apply, Set.mem_Iio] at hmem
      rwa [Nat.sub_add_cancel (hk₁.trans hk)] at hmem)
    hkl_seq
  have hKKT := mtaLyapunov_limit_isKKTPoint_unconstrained_symm hsmooth hsub hMp hM.le hη₂ hη₃ hD
    hdesc hakkt hx_lim
  exact ⟨xStar, hsum, hx_lim, hKKT, D, hD_pos, ξ_star, η_kl, hη_pos, κ, k₁, hk₁, hD,
    hS_nn, hS_lim, hsat.1, hb1, hb2⟩

/-- **Theorem 4.9(2) end-to-end on unconstrained (`m = 0`) problem data for `q ≤ p`**:
under the hypotheses of `mta_kl_convergence_of_subdiffKL_unconstrained_of_q_le_p` and a power KL
inequality with `c_kl * s ^ (1 - ν)` (`0 < c_kl`, `ν ∈ [0, 1)`), establishes finite termination
(`ν = 0`), R-linear convergence (`ν ∈ (0, q / (q + 1)]`), and sublinear convergence
(`ν ∈ (q / (q + 1), 1)`). -/
theorem mta_kl_lojasiewicz_of_subdiffKL_unconstrained_of_q_le_p [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ c_kl ν : ℝ}
    {L_q M_q : Fin 0 → ℝ} {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F) (hqp : q ≤ p)
    (hMp : L_p < M_p) (hM : 0 < M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)))
    (hc_kl : 0 < c_kl) (hν : ν ∈ Set.Ico (0 : ℝ) 1)
    (hkl_pow : ∀ z,
      (VariationalAnalysis.limitingSubdiff
        (mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) (M / 2)) z).Nonempty →
      ∃ U ∈ 𝓝 z, ∃ η_kl > (0 : ℝ),
        VariationalAnalysis.SatisfiesSubdiffKLOn
          (mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) (M / 2)) U
          ((mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) (M / 2)) z).toReal η_kl
          (fun s ↦ c_kl * s ^ (1 - ν))) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    ∃ xStar : E, ∃ D ξ_star ρ : ℝ, ∃ k₁ : ℕ,
      0 < D ∧ 0 < ρ ∧ 1 ≤ k₁ ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      IsKKTPoint F₀ h F xStar ∧
      (ν = 0 → ∃ k₀ ≥ k₁, ∀ k ≥ k₀, x k = xStar) ∧
      (ν ∈ Set.Ioc 0 ((q : ℝ) / ((q : ℝ) + 1)) →
        let Γ := mtaKLGammaSymm p q M (c_kl * mtaConstC1 p L_p M_p)
          (c_kl * (M / (q.factorial : ℝ))) (c_kl * η₁) D
        let S_k1 := mtaLyapunov F₀ h F p q θ₁ (M / 2) (x k₁) (u k₁) (x (k₁ - 1)) - ξ_star
        Optimization.ConvergesRLinearlyTo x xStar ∧
        ∀ k > k₁, ‖x k - xStar‖ ≤
          ρ * (Γ ^ ((q : ℝ) / (ν * ((q : ℝ) + 1) ^ 2)) /
            (1 + Γ ^ ((q : ℝ) / (ν * ((q : ℝ) + 1)))) ^ ((1 : ℝ) / ((q : ℝ) + 1))) ^
              (k - (1 + k₁)) * S_k1 ^ ((1 : ℝ) / ((q : ℝ) + 1))) ∧
      (ν ∈ Set.Ioo ((q : ℝ) / ((q : ℝ) + 1)) 1 →
        ∃ α > (0 : ℝ), ∀ k > k₁, ‖x k - xStar‖ ≤
          (ρ * α ^ (1 - ν)) /
            ((k - k₁ : ℕ) : ℝ) ^ (((q : ℝ) * (1 - ν)) / (ν * ((q : ℝ) + 1) - (q : ℝ)))) := by
  intro θ₁
  rcases hasSmoothData_iff.mp hsmooth with ⟨_, hq, hLp_pos, _, _, _, _, _, _, _⟩
  obtain ⟨D, hD_pos, ξ_star, Ω, hΩ_comp, hΩ_ne, hconst, h0_mem, hD, hinfDist0,
      hS_nn, hS_lim, hS_desc, hG_all⟩ :=
    mtaLyapunov_compact_cluster_setup_unconstrained_symm hsmooth hsub hMp hM hη₃ hdesc hakkt
  have hex : ∀ z : Ω, ∃ r η : ℝ, 0 < r ∧ 0 < η ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn (mtaLyapunovEReal F₀ h F p q θ₁ (M / 2))
        (Metric.ball z.1 r) ξ_star η (fun s ↦ c_kl * s ^ (1 - ν)) := fun z ↦ by
    obtain ⟨U, hU, η, hη, hsat⟩ := hkl_pow z.1 ⟨0, h0_mem z.1 z.2⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    rw [hconst z.1 z.2, EReal.toReal_coe] at hsat
    exact ⟨r, η, hr, hη, hsat.mono_set hball⟩
  choose r η hr_pos hη_pos hsat using hex
  have hcover : Ω ⊆ ⋃ z : Ω, Metric.ball z.1 (r z / 2) := fun z hz ↦
    Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun z : Ω ↦ Metric.ball z.1 (r z / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hΩ_ne
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw₀)
    exact ⟨z, hz⟩
  let ε : ℝ := s.inf' hs_ne fun z ↦ r z / 2
  let η₀ : ℝ := s.inf' hs_ne fun z ↦ η z
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ half_pos (hr_pos z)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ hη_pos z
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hinfDist0 (Iio_mem_nhds hε_pos))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1
    ((hS_lim.comp (tendsto_add_atTop_nat 1)) (Iio_mem_nhds (lt_min hη₀_pos zero_lt_one)))
  let k₁ : ℕ := max t₀ t₁ + 1
  have hk₁ : 1 ≤ k₁ := by omega
  let S : ℕ → ℝ := fun k ↦
    mtaLyapunov F₀ h F p q θ₁ (M / 2) (x k) (u k) (x (k - 1)) - ξ_star
  let G : ℕ → (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ := fun k ↦
    Classical.choose (hG_all (max k 1) (le_max_right k 1))
  let B₁ : ℝ := c_kl * mtaConstC1 p L_p M_p
  let B₂ : ℝ := c_kl * (M / (q.factorial : ℝ))
  let η₁' : ℝ := c_kl * η₁
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg hc_kl.le (mtaConstC1_nonneg hLp_pos.le (by linarith))
  have hB₂_pos : 0 < B₂ := mul_pos hc_kl (div_pos hM (by positivity))
  have hB_pos : 0 < B₂ + η₁' + B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) := by
    have : 0 ≤ η₁' := mul_nonneg hc_kl.le hη₁
    have : 0 ≤ B₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) := mul_nonneg hB₁_nn (by positivity)
    linarith
  have hS_lt : ∀ k ≥ k₁, S k < min η₀ 1 := fun k hk ↦ by
    have hmem := ht₁ (k - 1) (by omega)
    dsimp only [Function.comp_apply, Set.mem_Iio] at hmem
    rwa [Nat.sub_add_cancel (hk₁.trans hk)] at hmem
  have hkl_seq : ∀ k ≥ k₁, 0 < S k →
      1 ≤ deriv (fun s : ℝ ↦ s ^ (1 - ν)) (S k) * (c_kl * ‖G k‖) := fun k hk hSk_pos ↦ by
    have hk1 : 1 ≤ k := hk₁.trans hk
    have hinf_lt : Metric.infDist (x k, u k, x (k - 1)) Ω < ε := by
      have hmem := ht₀ (k - 1) (by omega)
      dsimp only [Set.mem_Iio] at hmem; rwa [Nat.sub_add_cancel hk1] at hmem
    obtain ⟨w_near, hw_near_Ω, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hinf_lt
    obtain ⟨z, hzs, hzw⟩ := Set.mem_iUnion₂.1 (hs_cover hw_near_Ω)
    have hball_mem : (x k, u k, x (k - 1)) ∈ Metric.ball z.1 (r z) := by
      rw [Metric.mem_ball] at hzw ⊢
      have htri := dist_triangle (x k, u k, x (k - 1)) w_near z.1
      have hε_le : ε ≤ r z / 2 := Finset.inf'_le (f := fun u ↦ r u / 2) hzs
      linarith
    have hφ_mem : (mtaLyapunovEReal F₀ h F p q θ₁ (M / 2) (x k, u k, x (k - 1))).toReal ∈
        Set.Ioo ξ_star (ξ_star + η z) := by
      have hη_le : η₀ ≤ η z := Finset.inf'_le (f := fun u ↦ η u) hzs
      have hlt : S k < η₀ := (hS_lt k hk).trans_le (min_le_left _ _)
      simp only [mtaLyapunovEReal_apply, EReal.toReal_coe, Set.mem_Ioo]
      dsimp [S] at hSk_pos; constructor <;> linarith
    have hG_mem : G k ∈ VariationalAnalysis.limitingSubdiff
        (mtaLyapunovEReal F₀ h F p q θ₁ (M / 2)) (x k, u k, x (k - 1)) := by
      simpa only [G, max_eq_left hk1, Nat.sub_add_cancel hk1] using
        (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).1
    have h1 := (hsat z).2 (x k, u k, x (k - 1)) hball_mem
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_bot _)
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_top _) hφ_mem (G k) hG_mem
    simp only [mtaLyapunovEReal_apply, EReal.toReal_coe] at h1
    change 1 ≤ deriv (fun s : ℝ ↦ c_kl * s ^ (1 - ν)) (S k) * ‖G k‖ at h1
    have hd1 : HasDerivAt (fun s : ℝ ↦ c_kl * s ^ (1 - ν))
        (c_kl * (1 - ν) * S k ^ (-ν)) (S k) := by
      simpa only [show 1 - ν - 1 = -ν by ring, mul_assoc] using
        (Real.hasDerivAt_rpow_const (x := S k) (p := 1 - ν) (Or.inl hSk_pos.ne')).const_mul c_kl
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ (1 - ν)) ((1 - ν) * S k ^ (-ν)) (S k) := by
      simpa only [show 1 - ν - 1 = -ν by ring] using
        Real.hasDerivAt_rpow_const (x := S k) (p := 1 - ν) (Or.inl hSk_pos.ne')
    rw [hd1.deriv] at h1
    rw [hd2.deriv]
    linarith [show c_kl * (1 - ν) * S k ^ (-ν) * ‖G k‖ =
      (1 - ν) * S k ^ (-ν) * (c_kl * ‖G k‖) by ring]
  obtain ⟨xStar, ρ, hρ_pos, hsum, hx_lim, hfin, hlin, hsub_rate⟩ :=
    mta_kl_lojasiewicz_rates_of_q_le_p hq hqp hk₁ hM hB_pos hB₁_nn
      (fun k _ ↦ (norm_sub_le _ _).trans ((add_le_add (hD k) (hD (k - 1))).trans_eq (by ring)))
      hS_nn hS_lim hS_desc
      (fun k hk ↦ by
        have hk1 : 1 ≤ k := hk₁.trans hk
        have hGn : ‖G k‖ ≤ mtaConstC1 p L_p M_p * ‖x k - x (k - 1)‖ ^ p +
            (M / (q.factorial : ℝ)) * ‖x k - x (k - 1)‖ ^ q +
            η₁ * ‖x k - x (k - 1)‖ ^ min p q := by
          simpa only [G, max_eq_left hk1] using
            (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).2
        have hm := mul_le_mul_of_nonneg_left hGn hc_kl.le
        dsimp [B₁, B₂, η₁']; linarith)
      hν hη₀_pos (fun k hk ↦ (hS_lt k hk).trans_le (min_le_left _ _)) hkl_seq
  have hKKT := mtaLyapunov_limit_isKKTPoint_unconstrained_symm hsmooth hsub hMp hM.le hη₂ hη₃ hD
    hdesc hakkt hx_lim
  refine ⟨xStar, D, ξ_star, ρ, k₁, hD_pos, hρ_pos, hk₁, hsum, hx_lim, hKKT, hfin,
    fun hν_ioc ↦ ⟨(hlin hν_ioc).1, ?_⟩, hsub_rate⟩
  exact (hlin hν_ioc).2.1 ((hS_lt k₁ le_rfl).trans_le (min_le_right _ _)).le

end EndToEndTheorem49SymmUnconstrained

end Papers.arxiv_2402_15022
