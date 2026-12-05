module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05235.Model

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic AMR Reversal Model: Reduction, Invariance, Extinction, Persistence, and Stability

Formalizes the deterministic analysis of the antimicrobial resistance (AMR) plasmid-reversal model
of Builes, Romero-Leiton, and Valencia (`arXiv:2411.05235v1`, Section 2 and Section 3.2):

1. **Coupled `(S, R)` system and constant-population reduction (`\eqref{model-gen}` →
   `\eqref{model-det}`)**: `SolvesCoupledAMR`, exponential decay of `S(t) + R(t) - N`, conservation
   `S(t) + R(t) = N`, and equivalence with `SolvesODE (amrDrift N μ γ β ε)`.
2. **Barrier Lyapunov function and `(0, N)` invariance**: `detBarrierLyapunov`, boundary blowup at
   `0⁺` and `N⁻`, linear bound `L_d V(R) ≤ max(γ + μ, β N) V(R)`, and global existence, `(0, N)`
   invariance, and unconditional `[0, ∞)` uniqueness (`det_invariance`).
3. **Logarithmic Lyapunov identity and subthreshold extinction**: integral identity for `ln R(t)`,
   `limsup_{t → ∞} ln R(t) / t ≤ β N - (γ + μ) < 0`, and `R(t) → 0` (`det_extinction`).
4. **Volterra–logarithmic Lyapunov function and superthreshold persistence**: `detEndemicLyapunov`,
   coercivity at `0⁺` and `N⁻`, `L_d V < 0` away from `ξ_d`, and `R(t) → ξ_d` (`det_persistence`).
5. **Equilibria, linearization, and asymptotic stability**: equilibrium classification
   `amrDrift_eq_zero_iff`, derivatives of `amrDrift` at `0` and `ξ_d`, two-sided local stability of
   `0`, and local and global asymptotic stability of `0` on `[0, N)` and `ξ_d` on `(0, N)`.

## Main declarations

* `Papers.arxiv_2411_05235.SolvesCoupledAMR`,
  `Papers.arxiv_2411_05235.SolvesCoupledAMR.add_eq_const`,
  `Papers.arxiv_2411_05235.solvesCoupledAMR_iff_solvesODE`
* `Papers.arxiv_2411_05235.detBarrierLyapunov`,
  `Papers.arxiv_2411_05235.detLyapunovOp_detBarrierLyapunov_le`,
  `Papers.arxiv_2411_05235.det_invariance`
* `Papers.arxiv_2411_05235.log_eq_add_integral_detLyapunovOp`,
  `Papers.arxiv_2411_05235.limsup_log_div_le`, `Papers.arxiv_2411_05235.det_extinction`
* `Papers.arxiv_2411_05235.detEndemicLyapunov`,
  `Papers.arxiv_2411_05235.detLyapunovOp_detEndemicLyapunov`,
  `Papers.arxiv_2411_05235.detLyapunovOp_detEndemicLyapunov_neg`,
  `Papers.arxiv_2411_05235.det_persistence`
* `Papers.arxiv_2411_05235.amrDrift_eq_zero_iff`, `Papers.arxiv_2411_05235.deriv_amrDrift_zero`,
  `Papers.arxiv_2411_05235.deriv_amrDrift_detEndemicEquilibrium_neg`,
  `Papers.arxiv_2411_05235.det_asymptotic_stability_zero_Ioo`,
  `Papers.arxiv_2411_05235.det_asymptotic_stability_zero`,
  `Papers.arxiv_2411_05235.det_global_asymptotic_stability_zero`,
  `Papers.arxiv_2411_05235.det_asymptotic_stability_endemic`,
  `Papers.arxiv_2411_05235.det_global_asymptotic_stability_endemic`

## Source correspondence

`main.tex` (`arXiv:2411.05235v1`):
* Coupled system `\eqref{model-gen}` and reduction (`main.tex:85-98`): `SolvesCoupledAMR`,
  `SolvesCoupledAMR.add_sub_eq_mul_exp`, `SolvesCoupledAMR.add_eq_const`,
  `SolvesCoupledAMR.solvesODE`, `SolvesODE.solvesCoupledAMR`, `solvesCoupledAMR_iff_solvesODE`.
* Equilibria `\eqref{eq-det}` and invariance (`main.tex:150-179`): `amrDrift_eq_zero_iff`,
  `detBarrierLyapunov`, `detLyapunovOp_detBarrierLyapunov_le`, `det_invariance`.
* Asymptotic stability (`main.tex:187-206`): `hasDerivAt_amrDrift`, `deriv_amrDrift_zero`,
  `deriv_amrDrift_detEndemicEquilibrium_neg`, `det_asymptotic_stability_zero_Ioo`,
  `det_asymptotic_stability_zero`, `det_global_asymptotic_stability_zero`,
  `det_asymptotic_stability_endemic`, `det_global_asymptotic_stability_endemic`.
* Extinction (`main.tex:211-242`): `detLyapunovOp_log`, `log_eq_add_integral_detLyapunovOp`,
  `log_le_of_solvesODE`, `limsup_log_div_le`, `limsup_log_div_lt_zero`, `det_extinction`.
* Persistence (`main.tex:246-264`): `detEndemicLyapunov`, `detLyapunovOp_detEndemicLyapunov`,
  `detLyapunovOp_detEndemicLyapunov_neg`, `det_persistence`.

## Formalization Notes

* In `main.tex:202`, factoring $R$ out of `main.tex:201` omits the positive denominator factor
  $N - R$ (`detLyapunovOp_detEndemicLyapunov_ne_omitted_factor`); `detLyapunovOp_detEndemicLyapunov`
  retains $N - R > 0$, preserving $L_d V(R) < 0$ for $R \neq \xi_d$ (`main.tex:204`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2411_05235

/-! ### 1. Coupled `(S, R)` System and Constant-Population Reduction -/

section CoupledReduction

private lemma eq_on_Ici_of_hasDerivWithinAt_zero {g : ℝ → ℝ}
    (hg : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), g t = g 0 := by
  have hcont : ContinuousOn g (Ici 0) := fun s hs ↦ (hg s hs).continuousWithinAt
  have hright : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici s) s :=
    fun s hs ↦ (hg s hs).mono (Ici_subset_Ici.mpr hs)
  intro t ht
  have hle1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont hright
    (fun _ _ ↦ by simp) ht
  have hle2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := -g) (V' := fun _ ↦ 0)
    (lam := 0) hcont.neg (fun s hs ↦ ((hright s hs).neg).congr_deriv neg_zero)
    (fun _ _ ↦ by simp) ht
  simp only [Pi.neg_apply, neg_zero, zero_mul, Real.exp_zero, mul_one] at hle1 hle2
  linarith

/-- Global forward trajectory `(S, R)` on `[0, ∞)` of the coupled two-compartment sensitive–
resistant AMR system with initial populations `(S₀, R₀)`. -/
def SolvesCoupledAMR (N μ γ β ε S₀ R₀ : ℝ) (S R : ℝ → ℝ) : Prop :=
  S 0 = S₀ ∧ R 0 = R₀ ∧
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt S (amrSensitiveDrift N μ γ β ε (S t) (R t)) (Ici 0) t ∧
      HasDerivWithinAt R (amrResistantDrift μ γ β ε (S t) (R t)) (Ici 0) t

/-- Definitional unfolding of `SolvesCoupledAMR`. -/
lemma solvesCoupledAMR_def (N μ γ β ε S₀ R₀ : ℝ) (S R : ℝ → ℝ) :
    SolvesCoupledAMR N μ γ β ε S₀ R₀ S R =
      (S 0 = S₀ ∧ R 0 = R₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt S (amrSensitiveDrift N μ γ β ε (S t) (R t)) (Ici 0) t ∧
          HasDerivWithinAt R (amrResistantDrift μ γ β ε (S t) (R t)) (Ici 0) t) := by rfl

/-- Characterization of `SolvesCoupledAMR`. -/
@[simp, grind =]
theorem solvesCoupledAMR_iff {N μ γ β ε S₀ R₀ : ℝ} {S R : ℝ → ℝ} :
    SolvesCoupledAMR N μ γ β ε S₀ R₀ S R ↔
      S 0 = S₀ ∧ R 0 = R₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt S (amrSensitiveDrift N μ γ β ε (S t) (R t)) (Ici 0) t ∧
          HasDerivWithinAt R (amrResistantDrift μ γ β ε (S t) (R t)) (Ici 0) t := by rfl

/-- Along any coupled trajectory `(S, R)`, the total-population deviation `S(t) + R(t) - N`
satisfies the linear balance equation $\frac{d}{dt}(S + R - N) = -\mu(S + R - N)$ on `[0, ∞)`. -/
theorem SolvesCoupledAMR.hasDerivWithinAt_add_sub {N μ γ β ε S₀ R₀ : ℝ} {S R : ℝ → ℝ}
    (h : SolvesCoupledAMR N μ γ β ε S₀ R₀ S R) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ S s + R s - N) (-μ * (S t + R t - N)) (Ici 0) t := by
  obtain ⟨hS, hR⟩ := h.2.2 t ht
  refine ((hS.add hR).sub_const N).congr_deriv ?_
  rw [amrSensitiveDrift_add_amrResistantDrift]
  ring

/-- Exact closed-form law for the total bacterial population along any coupled trajectory:
`S(t) + R(t) - N = (S₀ + R₀ - N) * exp (-μ * t)` for all `t ≥ 0`. -/
theorem SolvesCoupledAMR.add_sub_eq_mul_exp {N μ γ β ε S₀ R₀ : ℝ} {S R : ℝ → ℝ}
    (h : SolvesCoupledAMR N μ γ β ε S₀ R₀ S R) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    S t + R t - N = (S₀ + R₀ - N) * Real.exp (-μ * t) := by
  let g : ℝ → ℝ := fun s ↦ (S s + R s - N) * Real.exp (μ * s)
  have hg : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (μ * r)) (μ * Real.exp (μ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul μ).exp
    exact ((h.hasDerivWithinAt_add_sub hs).mul hexp.hasDerivWithinAt).congr_deriv (by ring)
  have hgt := eq_on_Ici_of_hasDerivWithinAt_zero hg t ht
  have hg0 : g 0 = S₀ + R₀ - N := by simp [g, h.1, h.2.1]
  calc S t + R t - N
      = g t * Real.exp (-μ * t) := by
        dsimp [g]
        rw [mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero, mul_one]
    _ = (S₀ + R₀ - N) * Real.exp (-μ * t) := by rw [hgt, hg0]

/-- When `μ > 0`, the total population `S(t) + R(t)` of any coupled trajectory converges
exponentially to `N` as `t → ∞`. -/
theorem SolvesCoupledAMR.tendsto_add_of_pos {N μ γ β ε S₀ R₀ : ℝ} {S R : ℝ → ℝ}
    (h : SolvesCoupledAMR N μ γ β ε S₀ R₀ S R) (hμ : 0 < μ) :
    Tendsto (fun t ↦ S t + R t) atTop (𝓝 N) := by
  have hexp : Tendsto (fun t : ℝ ↦ (S₀ + R₀ - N) * Real.exp (-μ * t) + N) atTop (𝓝 N) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
    simpa using (h0.const_mul (S₀ + R₀ - N)).add_const N
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  linarith [h.add_sub_eq_mul_exp ht]

/-- Forward invariance of the constant-population manifold `S + R = N`: if `S₀ + R₀ = N`, then
`S(t) + R(t) = N` for all `t ≥ 0`. -/
theorem SolvesCoupledAMR.add_eq_const {N μ γ β ε S₀ R₀ : ℝ} {S R : ℝ → ℝ}
    (h : SolvesCoupledAMR N μ γ β ε S₀ R₀ S R) (hSR₀ : S₀ + R₀ = N) :
    ∀ t ∈ Ici (0 : ℝ), S t + R t = N := by
  intro t ht
  have hsub := h.add_sub_eq_mul_exp ht
  rw [hSR₀, sub_self, zero_mul] at hsub
  linarith

/-- Reduction from the coupled 2D AMR system to the scalar resistant equation: if `S₀ + R₀ = N`,
any coupled trajectory `(S, R)` satisfies `SolvesODE (amrDrift N μ γ β ε) R₀ R`. -/
theorem SolvesCoupledAMR.solvesODE {N μ γ β ε S₀ R₀ : ℝ} {S R : ℝ → ℝ}
    (h : SolvesCoupledAMR N μ γ β ε S₀ R₀ S R) (hSR₀ : S₀ + R₀ = N) :
    SolvesODE (amrDrift N μ γ β ε) R₀ R := by
  rw [solvesODE_iff]
  refine ⟨h.2.1, fun t ht ↦ ?_⟩
  have hR := (h.2.2 t ht).2
  rwa [amrResistantDrift_of_add_eq (h.add_eq_const hSR₀ t ht)] at hR

/-- Reconstruction of the coupled 2D AMR trajectory `(N - R(t), R(t))` from any solution `R` of
the reduced scalar equation `SolvesODE (amrDrift N μ γ β ε) R₀ R`. -/
theorem SolvesODE.solvesCoupledAMR {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R) :
    SolvesCoupledAMR N μ γ β ε (N - R₀) R₀ (fun t ↦ N - R t) R := by
  obtain ⟨hR0, hRd⟩ := solvesODE_iff.mp hR
  refine ⟨congrArg (N - ·) hR0, hR0, fun t ht ↦ ?_⟩
  have hSR : (N - R t) + R t = N := sub_add_cancel N (R t)
  have hR' : HasDerivWithinAt R (amrResistantDrift μ γ β ε (N - R t) (R t)) (Ici 0) t := by
    rw [amrResistantDrift_of_add_eq hSR]
    exact hRd t ht
  have hS' : HasDerivWithinAt (fun s ↦ N - R s)
      (amrSensitiveDrift N μ γ β ε (N - R t) (R t)) (Ici 0) t := by
    refine ((hRd t ht).const_sub N).congr_deriv ?_
    have hbal := amrSensitiveDrift_add_amrResistantDrift N μ γ β ε (N - R t) (R t)
    rw [hSR, sub_self, mul_zero, amrResistantDrift_of_add_eq hSR] at hbal
    linarith
  exact ⟨hS', hR'⟩

/-- If `R(t) ∈ (0, N)`, then the reconstructed sensitive population `S(t) = N - R(t)` satisfies
`S(t) + R(t) = N` and `S(t) ∈ (0, N)`. -/
theorem coupled_sensitive_mem_Ioo {N r : ℝ} (hr : r ∈ Ioo 0 N) :
    (N - r) + r = N ∧ N - r ∈ Ioo 0 N :=
  ⟨sub_add_cancel N r, sub_pos.mpr hr.2, sub_lt_self N hr.1⟩

/-- Complete equivalence between coupled 2D trajectories on the constant-population manifold
`S₀ + R₀ = N` and solutions of the reduced scalar ODE with `S(t) = N - R(t)` on `[0, ∞)`. -/
theorem solvesCoupledAMR_iff_solvesODE {N μ γ β ε S₀ R₀ : ℝ} {S R : ℝ → ℝ}
    (hSR₀ : S₀ + R₀ = N) :
    SolvesCoupledAMR N μ γ β ε S₀ R₀ S R ↔
      SolvesODE (amrDrift N μ γ β ε) R₀ R ∧ EqOn S (fun t ↦ N - R t) (Ici 0) := by
  constructor
  · intro h
    exact ⟨h.solvesODE hSR₀, fun t ht ↦ by linarith [h.add_eq_const hSR₀ t ht]⟩
  · rintro ⟨hR, hSeq⟩
    obtain ⟨hR0, _⟩ := solvesODE_iff.mp hR
    have h0 : S 0 = S₀ := by
      have hS0 : S 0 = N - R 0 := hSeq (le_rfl : (0 : ℝ) ∈ Ici 0)
      linarith
    have hc := hR.solvesCoupledAMR (N := N)
    refine ⟨h0, hR0, fun t ht ↦ ?_⟩
    have hSt : S t = N - R t := hSeq ht
    exact ⟨hSt ▸ (hc.2.2 t ht).1.congr (fun s hs ↦ hSeq hs) hSt, hSt ▸ (hc.2.2 t ht).2⟩

end CoupledReduction

/-! ### 2. Barrier Lyapunov Function and Deterministic Invariance -/

section Invariance

/-- Barrier Lyapunov function $V(R) = \frac{1}{R} + \frac{1}{N - R}$ on $(0, N)$ preventing
finite-time approach to the boundary $\{0, N\}$. -/
def detBarrierLyapunov (N R : ℝ) : ℝ :=
  1 / R + 1 / (N - R)

/-- Definitional unfolding of `detBarrierLyapunov`. -/
lemma detBarrierLyapunov_def (N : ℝ) :
    detBarrierLyapunov N = fun R ↦ 1 / R + 1 / (N - R) := by rfl

/-- Evaluation formula for `detBarrierLyapunov`. -/
@[simp, grind =]
lemma detBarrierLyapunov_apply (N R : ℝ) :
    detBarrierLyapunov N R = 1 / R + 1 / (N - R) := by rfl

/-- Strict positivity of `detBarrierLyapunov N R` for `R ∈ (0, N)`. -/
theorem detBarrierLyapunov_pos {N R : ℝ} (hR : R ∈ Ioo 0 N) :
    0 < detBarrierLyapunov N R := by
  rw [detBarrierLyapunov_apply]
  exact add_pos (one_div_pos.mpr hR.1) (one_div_pos.mpr (sub_pos.mpr hR.2))

/-- Pointwise derivative of `detBarrierLyapunov N` on `(0, N)`. -/
theorem hasDerivAt_detBarrierLyapunov {N R : ℝ} (hR : R ∈ Ioo 0 N) :
    HasDerivAt (detBarrierLyapunov N) (-1 / R ^ 2 + 1 / (N - R) ^ 2) R := by
  have hR0 : R ≠ 0 := hR.1.ne'
  have hNR0 : N - R ≠ 0 := (sub_pos.mpr hR.2).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / R ^ 2) R :=
    ((hasDerivAt_const R (1 : ℝ)).div (hasDerivAt_id' R) hR0).congr_deriv (by ring)
  have hsub : HasDerivAt (fun x : ℝ ↦ N - x) (-1) R :=
    ((hasDerivAt_id' R).const_sub N).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 / (N - x)) (1 / (N - R) ^ 2) R :=
    ((hasDerivAt_const R (1 : ℝ)).div hsub hNR0).congr_deriv (by ring)
  rw [detBarrierLyapunov_def]
  exact h1.add h2

/-- Scalar `deriv` formula for `detBarrierLyapunov N` on `(0, N)`. -/
theorem deriv_detBarrierLyapunov {N R : ℝ} (hR : R ∈ Ioo 0 N) :
    deriv (detBarrierLyapunov N) R = -1 / R ^ 2 + 1 / (N - R) ^ 2 :=
  (hasDerivAt_detBarrierLyapunov hR).deriv

/-- Smoothness (`ContDiffOn ℝ n`) of `detBarrierLyapunov N` on `(0, N)`. -/
theorem contDiffOn_detBarrierLyapunov (N : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (detBarrierLyapunov N) (Ioo 0 N) := by
  rw [detBarrierLyapunov_def]
  refine (contDiffOn_const.div contDiffOn_id fun x (hx : x ∈ Ioo 0 N) ↦ hx.1.ne').add ?_
  exact contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
    fun x (hx : x ∈ Ioo 0 N) ↦ (sub_pos.mpr hx.2).ne'

/-- Right-endpoint blowup of `detBarrierLyapunov N` at `0⁺` when `N > 0`. -/
theorem tendsto_detBarrierLyapunov_nhdsGT_zero {N : ℝ} (hN : 0 < N) :
    Tendsto (detBarrierLyapunov N) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT hN] with R hR
  rw [detBarrierLyapunov_apply, one_div]
  linarith [one_div_pos.mpr (sub_pos.mpr hR.2)]

/-- Left-endpoint blowup of `detBarrierLyapunov N` at `N⁻` when `N > 0`. -/
theorem tendsto_detBarrierLyapunov_nhdsLT {N : ℝ} (hN : 0 < N) :
    Tendsto (detBarrierLyapunov N) (𝓝[<] N) atTop := by
  have hsub : Tendsto (fun R : ℝ ↦ N - R) (𝓝[<] N) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
        have hc : ContinuousAt (fun R : ℝ ↦ N - R) N := continuousAt_const.sub continuousAt_id
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with R (hR : R < N); exact sub_pos.mpr hR⟩
  refine tendsto_atTop_mono' (𝓝[<] N) ?_ (tendsto_inv_nhdsGT_zero.comp hsub)
  filter_upwards [Ioo_mem_nhdsLT hN] with R hR
  simp only [Function.comp_apply, detBarrierLyapunov_apply, one_div]
  linarith [inv_pos.mpr hR.1]

/-- Quantitative exhaustion estimate on `D \ (δ, N - δ)`: for `R ∈ (0, N)` outside `(δ, N - δ)`,
`detBarrierLyapunov N R ≥ 1 / δ`. -/
theorem le_detBarrierLyapunov_of_notMem_Ioo {N R δ : ℝ}
    (hR : R ∈ Ioo 0 N) (hout : R ∉ Ioo δ (N - δ)) :
    1 / δ ≤ detBarrierLyapunov N R := by
  rw [detBarrierLyapunov_apply]
  have hNR : 0 < N - R := sub_pos.mpr hR.2
  by_cases hle : R ≤ δ
  · linarith [one_div_le_one_div_of_le hR.1 hle, one_div_pos.mpr hNR]
  · push Not at hle
    have hge : N - δ ≤ R := by by_contra hlt; exact hout ⟨hle, not_le.mp hlt⟩
    linarith [one_div_le_one_div_of_le hNR (show N - R ≤ δ by linarith), one_div_pos.mpr hR.1]

/-- Exact four-term expansion of `detLyapunovOp N μ γ β ε (detBarrierLyapunov N) R` on `(0, N)`. -/
theorem detLyapunovOp_detBarrierLyapunov_eq {N μ γ β ε R : ℝ} (hR : R ∈ Ioo 0 N) :
    detLyapunovOp N μ γ β ε (detBarrierLyapunov N) R =
      -(β * (N - R)) / (R * (1 + ε * R)) + (γ + μ) / R +
        (β * R) / ((N - R) * (1 + ε * R)) - (γ + μ) * R / (N - R) ^ 2 := by
  rw [detLyapunovOp_apply, amrDrift_apply, deriv_detBarrierLyapunov hR]
  have hR0 : R ≠ 0 := hR.1.ne'
  have hNR0 : N - R ≠ 0 := (sub_pos.mpr hR.2).ne'
  field_simp [hR0, hNR0]
  ring

/-- Linear Lyapunov growth bound for `detBarrierLyapunov` on `(0, N)`:
`L_d V(R) ≤ max (γ + μ) (β * N) * V(R)`. -/
theorem detLyapunovOp_detBarrierLyapunov_le {N μ γ β ε R : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hR : R ∈ Ioo 0 N) :
    detLyapunovOp N μ γ β ε (detBarrierLyapunov N) R ≤
      max (γ + μ) (β * N) * detBarrierLyapunov N R := by
  have hR_pos : 0 < R := hR.1
  have hNR_pos : 0 < N - R := sub_pos.mpr hR.2
  have h1ε_pos : 0 < 1 + ε * R := by nlinarith
  rw [detLyapunovOp_detBarrierLyapunov_eq hR, detBarrierLyapunov_apply]
  have ht1 : -(β * (N - R)) / (R * (1 + ε * R)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hβ hNR_pos.le))
      (mul_nonneg hR_pos.le h1ε_pos.le)
  have ht4 : 0 ≤ (γ + μ) * R / (N - R) ^ 2 := by positivity
  have ht2 : (γ + μ) / R ≤ max (γ + μ) (β * N) * (1 / R) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) hR_pos.le
  have ht3 : (β * R) / ((N - R) * (1 + ε * R)) ≤ max (γ + μ) (β * N) * (1 / (N - R)) := by
    have h1 : (β * R) / ((N - R) * (1 + ε * R)) ≤ (β * R) / (N - R) :=
      div_le_div_of_nonneg_left (mul_nonneg hβ hR_pos.le) hNR_pos
        (le_mul_of_one_le_right hNR_pos.le (by nlinarith))
    have h2 : (β * R) / (N - R) ≤ (β * N) / (N - R) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR.2.le hβ) hNR_pos.le
    have h3 : (β * N) / (N - R) ≤ max (γ + μ) (β * N) * (1 / (N - R)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_right _ _) hNR_pos.le
    exact (h1.trans h2).trans h3
  linarith

/-- `amrDrift N μ γ β ε` is continuously differentiable (`C^n` for all `n`) on the open half-line
`{x : ℝ | -1 < ε * x}` avoiding the rational denominator pole. -/
theorem contDiffOn_amrDrift (N μ γ β ε : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (amrDrift N μ γ β ε) {x : ℝ | -1 < ε * x} := by
  rw [amrDrift_def]
  have hden : ∀ x ∈ {x : ℝ | -1 < ε * x}, 1 + ε * x ≠ 0 := fun x hx ↦ by
    rw [mem_ofPred_eq] at hx; linarith
  have hquot : ContDiffOn ℝ n (fun R : ℝ ↦ R / (1 + ε * R)) {x : ℝ | -1 < ε * x} :=
    contDiffOn_id.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) hden
  exact ((contDiffOn_const.mul hquot).mul (contDiffOn_const.sub contDiffOn_id)).sub
    (contDiffOn_const.mul contDiffOn_id)

private theorem SolvesODE.eqOn_Ici_of_mem_open {U : Set ℝ} (hU : IsOpen U) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x₀ : ℝ} {R y : ℝ → ℝ}
    (hR : SolvesODE v x₀ R) (hRU : ∀ t ∈ Ici (0 : ℝ), R t ∈ U)
    (hy : SolvesODE v x₀ y) :
    EqOn y R (Ici 0) := by
  obtain ⟨hR0, hRd⟩ := solvesODE_iff.mp hR
  obtain ⟨hy0, hyd⟩ := solvesODE_iff.mp hy
  intro t₁ ht₁
  by_contra hne
  have hy_cont : ContinuousOn y (Ici 0) := fun s hs ↦ (hyd s hs).continuousWithinAt
  have hR_cont : ContinuousOn R (Ici 0) := fun s hs ↦ (hRd s hs).continuousWithinAt
  let D : Set ℝ := {t ∈ Icc 0 t₁ | y t ≠ R t}
  have hD_ne : D.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hne⟩
  have hD_bdd : BddBelow D := ⟨0, fun _ hs ↦ hs.1.1⟩
  let tstar : ℝ := sInf D
  have htstar_nn : 0 ≤ tstar := le_csInf hD_ne fun _ hs ↦ hs.1.1
  have htstar_le : tstar ≤ t₁ := csInf_le hD_bdd ⟨⟨ht₁, le_rfl⟩, hne⟩
  have heq_before : ∀ s ∈ Ico 0 tstar, y s = R s := fun s hs ↦ by
    by_contra hs_ne
    exact (not_le_of_gt hs.2) (csInf_le hD_bdd ⟨⟨hs.1, hs.2.le.trans htstar_le⟩, hs_ne⟩)
  have heq_at : y tstar = R tstar := by
    rcases eq_or_lt_of_le htstar_nn with h0 | hpos
    · rw [← h0, hy0, hR0]
    · have hy_lim : Tendsto y (𝓝[<] tstar) (𝓝 (y tstar)) :=
        (hy_cont tstar htstar_nn).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hpos) fun _ hr ↦ hr.1.le))
      have hR_lim : Tendsto R (𝓝[<] tstar) (𝓝 (R tstar)) :=
        (hR_cont tstar htstar_nn).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hpos) fun _ hr ↦ hr.1.le))
      have hev : y =ᶠ[𝓝[<] tstar] R :=
        mem_of_superset (Ioo_mem_nhdsLT hpos) fun s hs ↦ heq_before s ⟨hs.1.le, hs.2⟩
      exact tendsto_nhds_unique (hy_lim.congr' hev) hR_lim
  have htstar_lt : tstar < t₁ := lt_of_le_of_ne htstar_le fun h ↦ hne (h ▸ heq_at)
  have hpre : y ⁻¹' U ∈ 𝓝[Ici 0] tstar :=
    (hy_cont tstar htstar_nn).preimage_mem_nhdsWithin (hU.mem_nhds (heq_at ▸ hRU tstar htstar_nn))
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let δ : ℝ := min δ₀ (t₁ - tstar)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (sub_pos.mpr htstar_lt)
  have hmaps : MapsTo (fun r : ℝ ↦ tstar + r) (Ici 0) (Ici 0) :=
    fun r (hr : r ∈ Ici (0 : ℝ)) ↦ mem_Ici.mpr (add_nonneg htstar_nn hr)
  have hy_shift : ∀ h ∈ Ico 0 δ, y (tstar + h) ∈ U ∧
      HasDerivWithinAt (fun r ↦ y (tstar + r)) (v (y (tstar + h))) (Ici 0) h := by
    intro h hh
    have hmem : y (tstar + h) ∈ U := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hh.1]
      exact hh.2.trans_le (min_le_left _ _), mem_Ici.mpr (add_nonneg htstar_nn hh.1)⟩
    have hd := (hyd (tstar + h) (mem_Ici.mpr (add_nonneg htstar_nn hh.1))).scomp h
      (((hasDerivAt_id' h).const_add tstar).hasDerivWithinAt) hmaps
    exact ⟨hmem, by simpa only [Function.comp_def, one_smul] using hd⟩
  have hR_shift : ∀ h ∈ Ico 0 δ, R (tstar + h) ∈ U ∧
      HasDerivWithinAt (fun r ↦ R (tstar + r)) (v (R (tstar + h))) (Ici 0) h := by
    intro h hh
    have hd := (hRd (tstar + h) (mem_Ici.mpr (add_nonneg htstar_nn hh.1))).scomp h
      (((hasDerivAt_id' h).const_add tstar).hasDerivWithinAt) hmaps
    exact ⟨hRU (tstar + h) (mem_Ici.mpr (add_nonneg htstar_nn hh.1)),
      by simpa only [Function.comp_def, one_smul] using hd⟩
  obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
    ODE.exists_maximalSolutionOn_open hU hv (hRU tstar htstar_nn)
  have heq_after : EqOn (fun r ↦ y (tstar + r)) (fun r ↦ R (tstar + r)) (Ico 0 δ) :=
    (huniq_Ico δ (fun r ↦ y (tstar + r)) hδ_pos (by simp [heq_at]) hy_shift).2.trans
      (huniq_Ico δ (fun r ↦ R (tstar + r)) hδ_pos (by simp) hR_shift).2.symm
  have hle_all : ∀ s ∈ D, tstar + δ ≤ s := by
    intro s hs
    by_contra hlt; push Not at hlt
    have hs_ge : tstar ≤ s := csInf_le hD_bdd hs
    have hys : y (tstar + (s - tstar)) = R (tstar + (s - tstar)) :=
      heq_after ⟨sub_nonneg.mpr hs_ge, by linarith⟩
    rw [add_sub_cancel] at hys
    exact hs.2 hys
  linarith [le_csInf hD_ne hle_all]

/-- Global existence, `(0, N)` forward invariance, and unconditional `[0, ∞)` uniqueness for the
deterministic AMR plasmid-reversal ODE starting at any `R₀ ∈ (0, N)`. -/
theorem det_invariance {N μ γ β ε R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hR₀ : R₀ ∈ Ioo 0 N) :
    ∃ R : ℝ → ℝ,
      SolvesODE (amrDrift N μ γ β ε) R₀ R ∧
      (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 N) ∧
      ∀ y : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) R₀ y → EqOn y R (Ici 0) := by
  have hsub_pole : Ioo 0 N ⊆ {x : ℝ | -1 < ε * x} := fun x hx ↦ by
    rw [mem_ofPred_eq]; nlinarith [hx.1]
  have hv_Ioo : ContDiffOn ℝ 1 (amrDrift N μ γ β ε) (Ioo 0 N) :=
    (contDiffOn_amrDrift N μ γ β ε 1).mono hsub_pole
  obtain ⟨J, φ, hJ_open, hJ_ord, h0J, hφ0, hφ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_Ioo hv_Ioo hR₀
  let c : ℝ := max (γ + μ) (β * N)
  have hc_pos : 0 < c := lt_of_lt_of_le (by linarith) (le_max_left (γ + μ) (β * N))
  have hN_nn : 0 ≤ β * N := mul_nonneg hβ hN.le
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hT_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hr_pos) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      let Vφ : ℝ → ℝ := fun t ↦ detBarrierLyapunov N (φ t)
      let B : ℝ := detBarrierLyapunov N R₀ * Real.exp (c * sSup J)
      have hVR₀_pos : 0 < detBarrierLyapunov N R₀ := detBarrierLyapunov_pos hR₀
      have hB1_pos : 0 < B + 1 := by linarith [mul_pos hVR₀_pos (Real.exp_pos (c * sSup J))]
      let δ : ℝ := 1 / (B + 1)
      have hδ_pos : 0 < δ := one_div_pos.mpr hB1_pos
      let K : Set ℝ := Icc δ (N - δ)
      have hKU : K ⊆ Ioo 0 N := fun x hx ↦
        ⟨lt_of_lt_of_le hδ_pos hx.1, lt_of_le_of_lt hx.2 (sub_lt_self N hδ_pos)⟩
      have htrap : ∀ t ∈ Ico 0 (sSup J), φ t ∈ K := by
        intro t ht
        have hsub_t : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hV_cont : ContinuousOn Vφ (Icc 0 t) := fun s hs ↦
          ((hasDerivAt_detBarrierLyapunov (hφ_sol s (hsub_t hs)).1).comp s
            (hφ_sol s (hsub_t hs)).2).continuousAt.continuousWithinAt
        have hV_deriv : ∀ s ∈ Ico 0 t,
            HasDerivWithinAt Vφ
              (detLyapunovOp N μ γ β ε (detBarrierLyapunov N) (φ s)) (Ici s) s := by
          intro s hs
          have hsJ := hsub_t (Ico_subset_Icc_self hs)
          exact (((hasDerivAt_detBarrierLyapunov (hφ_sol s hsJ).1).comp s
            (hφ_sol s hsJ).2).hasDerivWithinAt).congr_deriv
            (by rw [detLyapunovOp_apply, deriv_detBarrierLyapunov (hφ_sol s hsJ).1, mul_comm])
        have hV_le_t := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -c)
          hV_cont hV_deriv
          (fun s hs ↦ by
            simpa only [neg_neg] using
              detLyapunovOp_detBarrierLyapunov_le hμ.le hγ hβ hε
                (hφ_sol s (hsub_t (Ico_subset_Icc_self hs))).1)
          ⟨ht.1, le_rfl⟩
        have hVt_le_B : detBarrierLyapunov N (φ t) ≤ B := by
          simp only [Vφ, hφ0, sub_zero, neg_mul, neg_neg] at hV_le_t
          exact hV_le_t.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le
              (le_trans hN_nn (le_max_right _ _) |>.trans (le_rfl)))) hVR₀_pos.le)
        by_contra hnotK
        have hge := le_detBarrierLyapunov_of_notMem_Ioo (hφ_sol t (hIco_sub ht)).1
          (fun hm ↦ hnotK (Ioo_subset_Icc_self hm))
        dsimp [δ] at hge
        rw [one_div_one_div] at hge
        linarith
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos) (hescape hbdd K isCompact_Icc hKU)).exists
      exact ht_notK (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  have hφ_ode : SolvesODE (amrDrift N μ γ β ε) R₀ φ :=
    solvesODE_iff.mpr ⟨hφ0, fun t ht ↦ (hφ_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩
  have hφ_Ioo : ∀ t ∈ Ici (0 : ℝ), φ t ∈ Ioo 0 N := fun t ht ↦ (hφ_sol t (hIci_sub ht)).1
  have hU_pole : IsOpen {x : ℝ | -1 < ε * x} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  refine ⟨φ, hφ_ode, hφ_Ioo, fun y hy ↦ ?_⟩
  exact SolvesODE.eqOn_Ici_of_mem_open hU_pole (contDiffOn_amrDrift N μ γ β ε 1)
    hφ_ode (fun t ht ↦ hsub_pole (hφ_Ioo t ht)) hy

/-- Every global forward trajectory of `amrDrift` starting in `(0, N)` remains in `(0, N)` for all
`t ≥ 0` (by `det_invariance` and unconditional uniqueness). -/
theorem SolvesODE.mem_Ioo_of_amrDrift {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R) :
    ∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 N := by
  obtain ⟨Rstar, _, hIoo, huniq⟩ := det_invariance hN hμ hγ hβ hε hR₀
  intro t ht
  rw [huniq R hR ht]
  exact hIoo t ht

end Invariance

/-! ### 3. Logarithmic Lyapunov Analysis and Deterministic Extinction -/

section Extinction

/-- Evaluation of `detLyapunovOp` on `Real.log` at any `R > 0`. -/
theorem detLyapunovOp_log {N μ γ β ε R : ℝ} (hR : 0 < R) :
    detLyapunovOp N μ γ β ε Real.log R = β * ((N - R) / (1 + ε * R)) - (γ + μ) := by
  rw [detLyapunovOp_apply, amrDrift_apply, Real.deriv_log R]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hR0]

/-- Upper and lower bounds on `detLyapunovOp N μ γ β ε Real.log R` for `R ∈ (0, N)`. -/
theorem detLyapunovOp_log_bounds {N μ γ β ε R : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hR : R ∈ Ioo 0 N) :
    -(γ + μ) ≤ detLyapunovOp N μ γ β ε Real.log R ∧
      detLyapunovOp N μ γ β ε Real.log R ≤ β * N - (γ + μ) := by
  have h1ε_pos : 0 < 1 + ε * R := by nlinarith [hR.1]
  rw [detLyapunovOp_log hR.1]
  have hNR_pos : 0 < N - R := sub_pos.mpr hR.2
  have hlow : 0 ≤ β * ((N - R) / (1 + ε * R)) :=
    mul_nonneg hβ (div_nonneg hNR_pos.le h1ε_pos.le)
  have hquot_le : (N - R) / (1 + ε * R) ≤ N := by
    have h1 : (N - R) / (1 + ε * R) ≤ N - R := div_le_self hNR_pos.le (by nlinarith [hR.1])
    linarith [hR.1]
  exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left hquot_le hβ]⟩

/-- Upper bound `detLyapunovOp N μ γ β ε Real.log R ≤ β * N - (γ + μ)` on `(0, N)`. -/
theorem detLyapunovOp_log_le {N μ γ β ε R : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hR : R ∈ Ioo 0 N) :
    detLyapunovOp N μ γ β ε Real.log R ≤ β * N - (γ + μ) :=
  (detLyapunovOp_log_bounds hβ hε hR).2

private lemma intervalIntegrable_detLyapunovOp_log {N μ γ β ε R₀ t : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ detLyapunovOp N μ γ β ε Real.log (R s)) volume 0 t := by
  have hIoo := hR.mem_Ioo_of_amrDrift hN hμ hγ hβ hε hR₀
  obtain ⟨_, hRd⟩ := solvesODE_iff.mp hR
  have hR_cont : ContinuousOn R (Icc 0 t) :=
    fun s hs ↦ ((hRd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hint_cont : ContinuousOn (fun s ↦ detLyapunovOp N μ γ β ε Real.log (R s)) (Icc 0 t) := by
    refine ContinuousOn.congr
      ((continuousOn_const.mul ((continuousOn_const.sub hR_cont).div
        (continuousOn_const.add (continuousOn_const.mul hR_cont)) ?_)).sub continuousOn_const)
      fun s hs ↦ detLyapunovOp_log (hIoo s hs.1).1
    intro s hs
    simp only [Pi.add_apply, Pi.mul_apply]
    nlinarith [(hIoo s hs.1).1]
  exact (hint_cont.mono (by rw [uIcc_of_le ht])).intervalIntegrable

/-- Integral chain-rule identity along any `(0, N)` solution:
`Real.log (R t) = Real.log R₀ + ∫ s in 0..t, detLyapunovOp N μ γ β ε Real.log (R s)`. -/
theorem log_eq_add_integral_detLyapunovOp {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Real.log (R t) =
      Real.log R₀ + ∫ s in (0 : ℝ)..t, detLyapunovOp N μ γ β ε Real.log (R s) := by
  have hIoo := hR.mem_Ioo_of_amrDrift hN hμ hγ hβ hε hR₀
  obtain ⟨hR0, hRd⟩ := solvesODE_iff.mp hR
  have hR_cont : ContinuousOn R (Icc 0 t) :=
    fun s hs ↦ ((hRd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hlog_cont : ContinuousOn (fun s ↦ Real.log (R s)) (Icc 0 t) :=
    hR_cont.log fun s hs ↦ (hIoo s hs.1).1.ne'
  have hlog_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ Real.log (R r))
        (detLyapunovOp N μ γ β ε Real.log (R s)) s := by
    intro s hs
    have hRs_pos : 0 < R s := (hIoo s hs.1.le).1
    have hRs_deriv : HasDerivAt R (amrDrift N μ γ β ε (R s)) s :=
      (hRd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    refine (hRs_deriv.log hRs_pos.ne').congr_deriv ?_
    rw [detLyapunovOp_apply, Real.deriv_log (R s), div_eq_mul_inv]
  have hint := intervalIntegrable_detLyapunovOp_log hN hμ hγ hβ hε hR₀ hR ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hlog_cont hlog_deriv hint
  rw [hR0] at hftc
  linarith

/-- Linear logarithmic upper bound `Real.log (R t) ≤ Real.log R₀ + (β * N - (γ + μ)) * t` for all
`t ≥ 0`. -/
theorem log_le_of_solvesODE {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Real.log (R t) ≤ Real.log R₀ + (β * N - (γ + μ)) * t := by
  have hIoo := hR.mem_Ioo_of_amrDrift hN hμ hγ hβ hε hR₀
  have hint := intervalIntegrable_detLyapunovOp_log hN hμ hγ hβ hε hR₀ hR ht
  have hmono : ∫ s in (0 : ℝ)..t, detLyapunovOp N μ γ β ε Real.log (R s) ≤
      ∫ _ in (0 : ℝ)..t, (β * N - (γ + μ)) :=
    intervalIntegral.integral_mono_on ht hint intervalIntegrable_const
      fun s hs ↦ detLyapunovOp_log_le hβ hε (hIoo s hs.1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at hmono
  linarith [log_eq_add_integral_detLyapunovOp hN hμ hγ hβ hε hR₀ hR ht]

/-- Exponential upper bound `R t ≤ R₀ * Real.exp ((β * N - (γ + μ)) * t)` for all `t ≥ 0`. -/
theorem le_mul_exp_of_solvesODE {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    R t ≤ R₀ * Real.exp ((β * N - (γ + μ)) * t) := by
  have hRt_pos : 0 < R t := (hR.mem_Ioo_of_amrDrift hN hμ hγ hβ hε hR₀ t ht).1
  have hexp := Real.exp_le_exp.mpr (log_le_of_solvesODE hN hμ hγ hβ hε hR₀ hR ht)
  rwa [Real.exp_log hRt_pos, Real.exp_add, Real.exp_log hR₀.1] at hexp

/-- Asymptotic exponential growth-rate bound
`limsup_{t → ∞} (Real.log (R t) / t) ≤ β * N - (γ + μ)`. -/
theorem limsup_log_div_le {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R) :
    Filter.limsup (fun t : ℝ ↦ Real.log (R t) / t) atTop ≤ β * N - (γ + μ) := by
  have hIoo := hR.mem_Ioo_of_amrDrift hN hμ hγ hβ hε hR₀
  have hlow_ev : ∀ᶠ t : ℝ in atTop, -|Real.log R₀| - (γ + μ) ≤ Real.log (R t) / t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have ht_pos : 0 < t := by linarith
    have hint := intervalIntegrable_detLyapunovOp_log hN hμ hγ hβ hε hR₀ hR ht0
    have hmono : ∫ _ in (0 : ℝ)..t, -(γ + μ) ≤
        ∫ s in (0 : ℝ)..t, detLyapunovOp N μ γ β ε Real.log (R s) :=
      intervalIntegral.integral_mono_on ht0 intervalIntegrable_const hint
        fun s hs ↦ (detLyapunovOp_log_bounds hβ hε (hIoo s hs.1)).1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hlog_ge : Real.log R₀ - (γ + μ) * t ≤ Real.log (R t) := by
      linarith [log_eq_add_integral_detLyapunovOp hN hμ hγ hβ hε hR₀ hR ht0]
    have hdiv_ge : Real.log R₀ / t - (γ + μ) ≤ Real.log (R t) / t := by
      rw [le_div_iff₀ ht_pos]
      have h1 : (Real.log R₀ / t - (γ + μ)) * t = Real.log R₀ - (γ + μ) * t := by
        field_simp [ht_pos.ne']
      linarith
    have habs : -|Real.log R₀| ≤ Real.log R₀ / t := by
      rw [le_div_iff₀ ht_pos]
      nlinarith [neg_abs_le (Real.log R₀), abs_nonneg (Real.log R₀)]
    linarith
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ Real.log (R t) / t) :=
    isCoboundedUnder_le_of_eventually_le atTop hlow_ev
  refine le_of_forall_pos_le_add fun η hη ↦ Filter.limsup_le_of_le hcobdd ?_
  have hlim0 : Tendsto (fun t : ℝ ↦ Real.log R₀ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim0.eventually (Iio_mem_nhds hη)] with t ht hlt
  have hlog := log_le_of_solvesODE hN hμ hγ hβ hε hR₀ hR ht.le
  have hdiv : Real.log (R t) / t ≤ Real.log R₀ / t + (β * N - (γ + μ)) := by
    rw [div_le_iff₀ ht]
    have h1 : (Real.log R₀ / t + (β * N - (γ + μ))) * t =
        Real.log R₀ + (β * N - (γ + μ)) * t := by
      field_simp [ht.ne']
    linarith
  linarith [mem_Iio.mp hlt]

/-- Strict negativity of `limsup_{t → ∞} (Real.log (R t) / t)` in the subthreshold regime
`detThreshold N μ γ β < 1`. -/
theorem limsup_log_div_lt_zero {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hK : detThreshold N μ γ β < 1)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R) :
    Filter.limsup (fun t : ℝ ↦ Real.log (R t) / t) atTop < 0 := by
  have hgm : 0 < γ + μ := by linarith
  have hneg : β * N - (γ + μ) < 0 := by
    rw [detThreshold_def, div_lt_one hgm] at hK; linarith
  exact (limsup_log_div_le hN hμ hγ hβ hε hR₀ hR).trans_lt hneg

/-- Subthreshold extinction (`detThreshold N μ γ β < 1`): for every initial population
`R₀ ∈ (0, N)`, there exists a unique global `(0, N)`-invariant trajectory and every global
solution converges to `0` as `t → ∞`. -/
theorem det_extinction {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hK : detThreshold N μ γ β < 1) :
    ∀ R₀ ∈ Ioo 0 N,
      (∃ R : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) R₀ R ∧
        (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 N) ∧
        ∀ y : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) R₀ y → EqOn y R (Ici 0)) ∧
      ∀ R : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) R₀ R → Tendsto R atTop (𝓝 0) := by
  have hgm : 0 < γ + μ := by linarith
  have hrate_neg : β * N - (γ + μ) < 0 := by
    rw [detThreshold_def, div_lt_one hgm] at hK; linarith
  intro R₀ hR₀
  refine ⟨det_invariance hN hμ hγ hβ hε hR₀, fun R hR ↦ ?_⟩
  have hIoo := hR.mem_Ioo_of_amrDrift hN hμ hγ hβ hε hR₀
  refine squeeze_zero' (g := fun t ↦ R₀ * Real.exp ((β * N - (γ + μ)) * t)) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hIoo t ht).1.le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact le_mul_exp_of_solvesODE hN hμ hγ hβ hε hR₀ hR ht
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((β * N - (γ + μ)) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hrate_neg)
    simpa using hexp.const_mul R₀

end Extinction

/-! ### 4. Volterra–Logarithmic Rational Lyapunov Function and Persistence -/

section Persistence

private lemma superthreshold_params {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hK : 1 < detThreshold N μ γ β) :
    0 < γ + μ ∧ 0 < β ∧ detEndemicEquilibrium N μ γ β ε ∈ Ioo 0 N := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : γ + μ < β * N := by rwa [detThreshold_def, one_lt_div hgm] at hK
  have hβ : 0 < β := pos_of_mul_pos_left (hgm.trans hβN) hN.le
  exact ⟨hgm, hβ, detEndemicEquilibrium_mem_Ioo hN hμ hγ hβ hε hK⟩

/-- Rational Volterra–logarithmic Lyapunov function centered at `ξ ∈ (0, N)` on `(0, N)`:
$V(R) = \frac{\xi}{N - \xi}\left(\frac{N}{R} - 1\right) - 1 -
  \ln\left(\frac{\xi}{N - \xi}\left(\frac{N}{R} - 1\right)\right)$. -/
def detEndemicLyapunov (N ξ R : ℝ) : ℝ :=
  (ξ / (N - ξ)) * (N / R - 1) - 1 - Real.log ((ξ / (N - ξ)) * (N / R - 1))

/-- Definitional unfolding of `detEndemicLyapunov`. -/
lemma detEndemicLyapunov_def (N ξ : ℝ) :
    detEndemicLyapunov N ξ = fun R ↦
      (ξ / (N - ξ)) * (N / R - 1) - 1 - Real.log ((ξ / (N - ξ)) * (N / R - 1)) := by rfl

/-- Evaluation formula for `detEndemicLyapunov`. -/
@[simp, grind =]
lemma detEndemicLyapunov_apply (N ξ R : ℝ) :
    detEndemicLyapunov N ξ R =
      (ξ / (N - ξ)) * (N / R - 1) - 1 - Real.log ((ξ / (N - ξ)) * (N / R - 1)) := by rfl

private lemma endemicRatio_pos {N ξ R : ℝ} (hξ : ξ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    0 < (ξ / (N - ξ)) * (N / R - 1) :=
  mul_pos (div_pos hξ.1 (sub_pos.mpr hξ.2)) (sub_pos.mpr ((one_lt_div hR.1).mpr hR.2))

private lemma endemicRatio_eq_one_iff {N ξ R : ℝ} (hξ : ξ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    (ξ / (N - ξ)) * (N / R - 1) = 1 ↔ R = ξ := by
  have hNξ : 0 < N - ξ := sub_pos.mpr hξ.2
  have hR_pos : 0 < R := hR.1
  have hN_pos : 0 < N := hR.1.trans hR.2
  have hdiff : (ξ / (N - ξ)) * (N / R - 1) - 1 = (N * (ξ - R)) / ((N - ξ) * R) := by
    field_simp [hNξ.ne', hR_pos.ne']; ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  have hden : (N - ξ) * R ≠ 0 := mul_ne_zero hNξ.ne' hR_pos.ne'
  simp [hden, hN_pos.ne', eq_comm]

private lemma volterra_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h; linarith

private lemma volterra_eq_zero_iff {u : ℝ} (hu : 0 < u) : u - 1 - Real.log u = 0 ↔ u = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by simp [h1]⟩
  by_contra hne
  have hlog_ne : Real.log u ≠ 0 := fun hlog ↦
    hne ((Real.exp_log hu).symm.trans (by rw [hlog, Real.exp_zero]))
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hu] at hlt; linarith

private lemma half_sub_one_le_volterra {u : ℝ} (hu : 0 < u) : u / 2 - 1 ≤ u - 1 - Real.log u := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos zero_lt_two; norm_num at h; exact h
  have hlog_half : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hu)
  have hsplit : Real.log u = Real.log 2 + Real.log (u / 2) := by
    conv_lhs => rw [show u = 2 * (u / 2) by ring]
    exact Real.log_mul two_ne_zero (half_pos hu).ne'
  linarith

/-- Nonnegativity of `detEndemicLyapunov N ξ R` on `(0, N)` for `ξ ∈ (0, N)`. -/
theorem detEndemicLyapunov_nonneg {N ξ R : ℝ} (hξ : ξ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    0 ≤ detEndemicLyapunov N ξ R :=
  volterra_nonneg (endemicRatio_pos hξ hR)

/-- `detEndemicLyapunov N ξ` vanishes at `ξ ∈ (0, N)`. -/
theorem detEndemicLyapunov_self {N ξ : ℝ} (hξ : ξ ∈ Ioo 0 N) :
    detEndemicLyapunov N ξ ξ = 0 := by
  rw [detEndemicLyapunov_apply, (endemicRatio_eq_one_iff hξ hξ).mpr rfl]; simp

/-- Positive definiteness characterization: on `(0, N)`, `detEndemicLyapunov N ξ R = 0 ↔ R = ξ`. -/
theorem detEndemicLyapunov_eq_zero_iff {N ξ R : ℝ} (hξ : ξ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    detEndemicLyapunov N ξ R = 0 ↔ R = ξ := by
  rw [detEndemicLyapunov_apply, volterra_eq_zero_iff (endemicRatio_pos hξ hR),
    endemicRatio_eq_one_iff hξ hR]

/-- Strict positivity of `detEndemicLyapunov N ξ R` for `R ∈ (0, N)` with `R ≠ ξ`. -/
theorem detEndemicLyapunov_pos_of_ne {N ξ R : ℝ}
    (hξ : ξ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) (hne : R ≠ ξ) :
    0 < detEndemicLyapunov N ξ R :=
  lt_of_le_of_ne (detEndemicLyapunov_nonneg hξ hR)
    (Ne.symm ((detEndemicLyapunov_eq_zero_iff hξ hR).not.mpr hne))

/-- Pointwise derivative of `detEndemicLyapunov N ξ` on `(0, N)`. -/
theorem hasDerivAt_detEndemicLyapunov {N ξ R : ℝ} (hξ : ξ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    HasDerivAt (detEndemicLyapunov N ξ)
      (-(N ^ 2 / R ^ 2) * ((ξ - R) / ((N - ξ) * (N - R)))) R := by
  have hR0 : R ≠ 0 := hR.1.ne'
  have hNR0 : N - R ≠ 0 := (sub_pos.mpr hR.2).ne'
  have hNξ0 : N - ξ ≠ 0 := (sub_pos.mpr hξ.2).ne'
  have hξ0 : ξ ≠ 0 := hξ.1.ne'
  have hu_pos : 0 < (ξ / (N - ξ)) * (N / R - 1) := endemicRatio_pos hξ hR
  have hquot : HasDerivAt (fun x : ℝ ↦ N / x - 1) (-(N / R ^ 2)) R := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_inv hR0).const_mul N).sub_const 1).congr_deriv (by ring)
  have hu_d : HasDerivAt (fun x : ℝ ↦ (ξ / (N - ξ)) * (N / x - 1))
      ((ξ / (N - ξ)) * -(N / R ^ 2)) R :=
    hquot.const_mul (ξ / (N - ξ))
  have hlog_d := hu_d.log hu_pos.ne'
  rw [detEndemicLyapunov_def]
  refine ((hu_d.sub_const 1).sub hlog_d).congr_deriv ?_
  field_simp [hR0, hNR0, hNξ0, hξ0]
  ring

/-- Scalar `deriv` formula for `detEndemicLyapunov N ξ` on `(0, N)`. -/
theorem deriv_detEndemicLyapunov {N ξ R : ℝ} (hξ : ξ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    deriv (detEndemicLyapunov N ξ) R =
      -(N ^ 2 / R ^ 2) * ((ξ - R) / ((N - ξ) * (N - R))) :=
  (hasDerivAt_detEndemicLyapunov hξ hR).deriv

/-- Continuous differentiability (`C¹`) of `detEndemicLyapunov N ξ` on `(0, N)`. -/
theorem contDiffOn_detEndemicLyapunov {N ξ : ℝ} (hξ : ξ ∈ Ioo 0 N) :
    ContDiffOn ℝ 1 (detEndemicLyapunov N ξ) (Ioo 0 N) := by
  rw [detEndemicLyapunov_def]
  have hu : ContDiffOn ℝ 1 (fun R : ℝ ↦ (ξ / (N - ξ)) * (N / R - 1)) (Ioo 0 N) :=
    contDiffOn_const.mul
      ((contDiffOn_const.div contDiffOn_id fun x (hx : x ∈ Ioo 0 N) ↦ hx.1.ne').sub
        contDiffOn_const)
  exact (hu.sub contDiffOn_const).sub
    (hu.log fun x (hx : x ∈ Ioo 0 N) ↦ (endemicRatio_pos hξ hx).ne')

/-- Boundary blowup `detEndemicLyapunov N ξ R → +∞` as `R → 0⁺`. -/
theorem tendsto_detEndemicLyapunov_nhdsGT_zero {N ξ : ℝ} (hξ : ξ ∈ Ioo 0 N) :
    Tendsto (detEndemicLyapunov N ξ) (𝓝[>] 0) atTop := by
  have hN : 0 < N := hξ.1.trans hξ.2
  have hc : 0 < ξ / (N - ξ) := div_pos hξ.1 (sub_pos.mpr hξ.2)
  have hu_top : Tendsto (fun R : ℝ ↦ (ξ / (N - ξ)) * (N / R - 1)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv, sub_eq_add_neg] using
      ((tendsto_inv_nhdsGT_zero.const_mul_atTop hN).atTop_add tendsto_const_nhds).const_mul_atTop hc
  have hhalf_top :
      Tendsto (fun R : ℝ ↦ ((ξ / (N - ξ)) * (N / R - 1)) / 2 - 1) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using
      (hu_top.atTop_div_const zero_lt_two).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hhalf_top
  filter_upwards [Ioo_mem_nhdsGT hN] with R hR
  exact half_sub_one_le_volterra (endemicRatio_pos hξ hR)

/-- Boundary blowup `detEndemicLyapunov N ξ R → +∞` as `R → N⁻`. -/
theorem tendsto_detEndemicLyapunov_nhdsLT {N ξ : ℝ} (hξ : ξ ∈ Ioo 0 N) :
    Tendsto (detEndemicLyapunov N ξ) (𝓝[<] N) atTop := by
  have hN : 0 < N := hξ.1.trans hξ.2
  have hu_zero : Tendsto (fun R : ℝ ↦ (ξ / (N - ξ)) * (N / R - 1)) (𝓝[<] N) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun R : ℝ ↦ (ξ / (N - ξ)) * (N / R - 1)) N :=
        continuousAt_const.mul ((continuousAt_const.div continuousAt_id hN.ne').sub
          continuousAt_const)
      simpa [div_self hN.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hN] with R hR
      exact endemicRatio_pos hξ hR
  have hneg_log :
      Tendsto (fun R : ℝ ↦ -1 - Real.log ((ξ / (N - ξ)) * (N / R - 1))) (𝓝[<] N) atTop := by
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hu_zero))
  refine tendsto_atTop_mono' (𝓝[<] N) ?_ hneg_log
  filter_upwards [Ioo_mem_nhdsLT hN] with R hR
  rw [detEndemicLyapunov_apply]
  linarith [endemicRatio_pos hξ hR]

private lemma strictAntiOn_detEndemicLyapunov {N ξ : ℝ} (hξ : ξ ∈ Ioo 0 N) :
    StrictAntiOn (detEndemicLyapunov N ξ) (Ioc 0 ξ) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 ξ)
    (f' := deriv (detEndemicLyapunov N ξ)) ?_ ?_ ?_
  · exact (contDiffOn_detEndemicLyapunov hξ).continuousOn.mono
      fun x hx ↦ ⟨hx.1, hx.2.trans_lt hξ.2⟩
  · intro x hx; rw [interior_Ioc] at hx
    have hx' : x ∈ Ioo 0 N := ⟨hx.1, hx.2.trans hξ.2⟩
    rw [deriv_detEndemicLyapunov hξ hx']
    exact (hasDerivAt_detEndemicLyapunov hξ hx').hasDerivWithinAt
  · intro x hx; rw [interior_Ioc] at hx
    have hx' : x ∈ Ioo 0 N := ⟨hx.1, hx.2.trans hξ.2⟩
    rw [deriv_detEndemicLyapunov hξ hx']
    have := hx.1; have := hξ.1.trans hξ.2; have := sub_pos.mpr hξ.2
    have := sub_pos.mpr hx'.2; have := sub_pos.mpr hx.2
    have hpos : 0 < (N ^ 2 / x ^ 2) * ((ξ - x) / ((N - ξ) * (N - x))) := by positivity
    linarith

private lemma strictMonoOn_detEndemicLyapunov {N ξ : ℝ} (hξ : ξ ∈ Ioo 0 N) :
    StrictMonoOn (detEndemicLyapunov N ξ) (Ico ξ N) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico ξ N)
    (f' := deriv (detEndemicLyapunov N ξ)) ?_ ?_ ?_
  · exact (contDiffOn_detEndemicLyapunov hξ).continuousOn.mono
      fun x hx ↦ ⟨hξ.1.trans_le hx.1, hx.2⟩
  · intro x hx; rw [interior_Ico] at hx
    have hx' : x ∈ Ioo 0 N := ⟨hξ.1.trans hx.1, hx.2⟩
    rw [deriv_detEndemicLyapunov hξ hx']
    exact (hasDerivAt_detEndemicLyapunov hξ hx').hasDerivWithinAt
  · intro x hx; rw [interior_Ico] at hx
    have hx' : x ∈ Ioo 0 N := ⟨hξ.1.trans hx.1, hx.2⟩
    rw [deriv_detEndemicLyapunov hξ hx']
    have := hx'.1; have := hξ.1.trans hξ.2; have := sub_pos.mpr hξ.2
    have := sub_pos.mpr hx.2; have := sub_pos.mpr hx.1
    rw [show -(N ^ 2 / x ^ 2) * ((ξ - x) / ((N - ξ) * (N - x))) =
      (N ^ 2 / x ^ 2) * ((x - ξ) / ((N - ξ) * (N - x))) by ring]
    positivity

private lemma exists_detEndemicLyapunov_threshold {N ξ ε₀ : ℝ}
    (hξ : ξ ∈ Ioo 0 N) (hε₀ : 0 < ε₀) :
    ∃ m > 0, ∀ R ∈ Ioo 0 N, detEndemicLyapunov N ξ R < m → |R - ξ| < ε₀ := by
  let r : ℝ := min ε₀ (min (ξ / 2) ((N - ξ) / 2))
  have hr_pos : 0 < r := lt_min hε₀ (lt_min (half_pos hξ.1) (half_pos (sub_pos.mpr hξ.2)))
  have hr_le_ξ : r ≤ ξ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_Nξ : r ≤ (N - ξ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr1 : ξ - r ∈ Ioo 0 N := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hr2 : ξ + r ∈ Ioo 0 N := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  let m : ℝ := min (detEndemicLyapunov N ξ (ξ - r)) (detEndemicLyapunov N ξ (ξ + r))
  have hm_pos : 0 < m := lt_min (detEndemicLyapunov_pos_of_ne hξ hr1 (by linarith))
    (detEndemicLyapunov_pos_of_ne hξ hr2 (by linarith))
  refine ⟨m, hm_pos, fun R hR hlt ↦ (?_ : |R - ξ| < r).trans_le (min_le_left _ _)⟩
  rw [abs_sub_lt_iff]
  refine ⟨?_, ?_⟩
  · by_contra hge
    have hle : detEndemicLyapunov N ξ (ξ + r) ≤ detEndemicLyapunov N ξ R := by
      rcases eq_or_lt_of_le (show ξ + r ≤ R by linarith) with hEq | hgt_r
      · rw [← hEq]
      · exact (strictMonoOn_detEndemicLyapunov hξ ⟨by linarith, hr2.2⟩ ⟨by linarith, hR.2⟩ hgt_r).le
    linarith [min_le_right (detEndemicLyapunov N ξ (ξ - r)) (detEndemicLyapunov N ξ (ξ + r))]
  · by_contra hge
    have hle : detEndemicLyapunov N ξ (ξ - r) ≤ detEndemicLyapunov N ξ R := by
      rcases eq_or_lt_of_le (show R ≤ ξ - r by linarith) with rfl | hlt_r
      · exact le_rfl
      · exact (strictAntiOn_detEndemicLyapunov hξ ⟨hR.1, by linarith⟩ ⟨hr1.1, by linarith⟩ hlt_r).le
    linarith [min_le_left (detEndemicLyapunov N ξ (ξ - r)) (detEndemicLyapunov N ξ (ξ + r))]

/-- Exact Lyapunov derivative identities for `detEndemicLyapunov` at
`ξ := detEndemicEquilibrium N μ γ β ε` on `(0, N)`: both the factored drift-times-derivative form
and the negative-square dissipation form. -/
theorem detLyapunovOp_detEndemicLyapunov {N μ γ β ε R : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hK : 1 < detThreshold N μ γ β) (hR : R ∈ Ioo 0 N) :
    let ξ := detEndemicEquilibrium N μ γ β ε
    detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) R =
      (β * ((N - R) / (1 + ε * R)) - (γ + μ)) *
        (-(N ^ 2 / R) * ((ξ - R) / ((N - ξ) * (N - R)))) ∧
    detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) R =
      -(N ^ 2 * (β + ε * (γ + μ))) / (R * (1 + ε * R) * (N - ξ) * (N - R)) * (ξ - R) ^ 2 := by
  obtain ⟨hgm, hβ, hξ⟩ := superthreshold_params hN hμ hγ hε hK
  dsimp only
  have hR0 : R ≠ 0 := hR.1.ne'
  have hNR0 : N - R ≠ 0 := (sub_pos.mpr hR.2).ne'
  have hNξ0 : N - detEndemicEquilibrium N μ γ β ε ≠ 0 := (sub_pos.mpr hξ.2).ne'
  have h1ε : 1 + ε * R ≠ 0 := by nlinarith [hR.1]
  have hden : β + ε * (γ + μ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [detLyapunovOp_apply, amrDrift_apply, deriv_detEndemicLyapunov hξ hR]
    field_simp [hR0, hNR0, hNξ0, h1ε]
  · rw [detLyapunovOp_apply, amrDrift_eq_mul_sub_endemic h1ε hden, deriv_detEndemicLyapunov hξ hR]
    field_simp [hR0, hNR0, hNξ0, h1ε]

/-- Genuine-parameter counterexample showing that the intermediate line `main.tex:202` omitting
`(N - R)` in the denominator of `L_d V(R)` differs numerically from `detLyapunovOp` (`-4/3 ≠ -2`
at `N = 2, μ = 1, γ = 0, β = 1, ε = 0, R = 1 / 2`, where `detThreshold = 2 > 1` and `ξ_d = 1`). -/
theorem detLyapunovOp_detEndemicLyapunov_ne_omitted_factor :
    ∃ N μ γ β ε R : ℝ, 0 < N ∧ 0 < μ ∧ 0 ≤ γ ∧ 0 < β ∧ 0 ≤ ε ∧
      1 < detThreshold N μ γ β ∧ R ∈ Ioo 0 N ∧ R ≠ detEndemicEquilibrium N μ γ β ε ∧
      let ξ := detEndemicEquilibrium N μ γ β ε
      detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) R ≠
        (β * ((N - R) / (1 + ε * R)) - (γ + μ)) * (-(N ^ 2 / R) * ((ξ - R) / (N - ξ))) := by
  refine ⟨2, 1, 0, 1, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [detThreshold_def]; norm_num, ⟨by norm_num, by norm_num⟩,
    by rw [detEndemicEquilibrium_def]; norm_num, ?_⟩
  have hK : (1 : ℝ) < detThreshold 2 1 0 1 := by rw [detThreshold_def]; norm_num
  have hR : (1 / 2 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have hid := (detLyapunovOp_detEndemicLyapunov (by norm_num) (by norm_num) (by norm_num)
    (ε := 0) (by norm_num) hK hR).1
  dsimp only at hid ⊢
  rw [hid, detEndemicEquilibrium_def]
  norm_num

/-- Strict negativity of `L_d V(R)` on `(0, N) \ {ξ_d}` when `detThreshold N μ γ β > 1`. -/
theorem detLyapunovOp_detEndemicLyapunov_neg {N μ γ β ε R : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hK : 1 < detThreshold N μ γ β) (hR : R ∈ Ioo 0 N)
    (hne : R ≠ detEndemicEquilibrium N μ γ β ε) :
    detLyapunovOp N μ γ β ε (detEndemicLyapunov N (detEndemicEquilibrium N μ γ β ε)) R < 0 := by
  obtain ⟨hgm, hβ, hξ⟩ := superthreshold_params hN hμ hγ hε hK
  rw [(detLyapunovOp_detEndemicLyapunov hN hμ hγ hε hK hR).2, neg_div, neg_mul]
  have := hR.1; have : 0 < 1 + ε * R := by nlinarith
  have := sub_pos.mpr hξ.2; have := sub_pos.mpr hR.2
  have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  exact neg_lt_zero.mpr (by positivity)

private lemma antitoneOn_detEndemicLyapunov_along_solvesODE {N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hK : 1 < detThreshold N μ γ β) (hR₀ : R₀ ∈ Ioo 0 N)
    (hR : SolvesODE (amrDrift N μ γ β ε) R₀ R) :
    let ξ := detEndemicEquilibrium N μ γ β ε
    let v : ℝ → ℝ := fun t ↦ detEndemicLyapunov N ξ (R t)
    ContinuousOn v (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt v (detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) (R t)) (Ici t) t) ∧
      AntitoneOn v (Ici 0) := by
  obtain ⟨hgm, hβ, hξ⟩ := superthreshold_params hN hμ hγ hε hK
  have hIoo := hR.mem_Ioo_of_amrDrift hN hμ hγ hβ.le hε hR₀
  obtain ⟨_, hRd⟩ := solvesODE_iff.mp hR
  dsimp only; set ξ := detEndemicEquilibrium N μ γ β ε
  let v : ℝ → ℝ := fun t ↦ detEndemicLyapunov N ξ (R t)
  have hv_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) (R t)) (Ici t) t :=
    fun t ht ↦ ((hasDerivAt_detEndemicLyapunov hξ (hIoo t ht)).comp_hasDerivWithinAt t
      ((hRd t ht).mono (Ici_subset_Ici.mpr ht))).congr_deriv
      (by rw [detLyapunovOp_apply, deriv_detEndemicLyapunov hξ (hIoo t ht), mul_comm])
  have hv_cont : ContinuousOn v (Ici 0) :=
    (contDiffOn_detEndemicLyapunov hξ).continuousOn.comp
      (fun t ht ↦ (hRd t ht).continuousWithinAt) hIoo
  have hv_nonpos : ∀ t ∈ Ici (0 : ℝ),
      detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) (R t) ≤ 0 := by
    intro t ht
    have hRt := hIoo t ht
    rw [(detLyapunovOp_detEndemicLyapunov hN hμ hγ hε hK hRt).2, neg_div, neg_mul]
    have := hRt.1; have : 0 < 1 + ε * R t := by nlinarith
    have := sub_pos.mpr hξ.2; have := sub_pos.mpr hRt.2
    exact neg_nonpos.mpr (by positivity)
  have hanti : AntitoneOn v (Ici 0) := fun a ha b _ hab ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hv_cont.mono (fun _ hs ↦ ha.trans hs)) (fun s hs ↦ hv_deriv s (ha.trans hs))
      (fun s hs ↦ by simpa using hv_nonpos s (ha.trans hs)) hab
  exact ⟨hv_cont, hv_deriv, hanti⟩

/-- Superthreshold persistence (`detThreshold N μ γ β > 1`): `ξ_d ∈ (0, N)`, and for every
`R₀ ∈ (0, N)` there exists a unique global `(0, N)`-invariant trajectory and every global solution
converges to `detEndemicEquilibrium N μ γ β ε` as `t → ∞`. -/
theorem det_persistence {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hK : 1 < detThreshold N μ γ β) :
    detEndemicEquilibrium N μ γ β ε ∈ Ioo 0 N ∧
      ∀ R₀ ∈ Ioo 0 N,
        (∃ R : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) R₀ R ∧
          (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 N) ∧
          ∀ y : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) R₀ y → EqOn y R (Ici 0)) ∧
        ∀ R : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) R₀ R →
          Tendsto R atTop (𝓝 (detEndemicEquilibrium N μ γ β ε)) := by
  obtain ⟨hgm, hβ, hξ⟩ := superthreshold_params hN hμ hγ hε hK
  set ξ := detEndemicEquilibrium N μ γ β ε
  refine ⟨hξ, fun R₀ hR₀ ↦ ⟨det_invariance hN hμ hγ hβ.le hε hR₀, fun R hR ↦ ?_⟩⟩
  have hIoo := hR.mem_Ioo_of_amrDrift hN hμ hγ hβ.le hε hR₀
  obtain ⟨hv_cont, hv_deriv, hv_anti⟩ :=
    antitoneOn_detEndemicLyapunov_along_solvesODE hN hμ hγ hε hK hR₀ hR
  let v : ℝ → ℝ := fun t ↦ detEndemicLyapunov N ξ (R t)
  have hv_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t := fun t ht ↦ detEndemicLyapunov_nonneg hξ (hIoo t ht)
  have hv_bdd : BddBelow (v '' Ici 0) := ⟨0, fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ hv_nn t ht⟩
  let L : ℝ := sInf (v '' Ici 0)
  have hL_nn : 0 ≤ L := le_csInf ⟨v 0, 0, le_rfl, rfl⟩ fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ hv_nn t ht
  have hL_eq_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp
      ((contDiffOn_detEndemicLyapunov hξ).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hξ))
      (L / 2) (half_pos hL_pos)
    have hdist_ge : ∀ t ∈ Ici (0 : ℝ), η ≤ |R t - ξ| := by
      intro t ht; by_contra hlt; push Not at hlt
      have hclose := hη_ball (by rwa [Real.dist_eq])
      rw [Real.dist_eq, detEndemicLyapunov_self hξ, sub_zero, abs_of_nonneg (hv_nn t ht)] at hclose
      linarith [csInf_le hv_bdd ⟨t, ht, rfl⟩]
    let c₀ : ℝ := (β + ε * (γ + μ)) / ((1 + ε * N) * (N - ξ))
    have hc₀_pos : 0 < c₀ := by have := sub_pos.mpr hξ.2; positivity
    have hv'_le : ∀ t ∈ Ici (0 : ℝ),
        detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) (R t) ≤ -c₀ * η ^ 2 := by
      intro t ht
      have hRt := hIoo t ht
      have := hRt.1; have h1ε_pos : 0 < 1 + ε * R t := by nlinarith
      have h1εN_pos : 0 < 1 + ε * N := by positivity
      have hNξ_pos : 0 < N - ξ := sub_pos.mpr hξ.2
      have := sub_pos.mpr hRt.2
      rw [(detLyapunovOp_detEndemicLyapunov hN hμ hγ hε hK hRt).2, neg_div, neg_mul]
      have hden_le : R t * (1 + ε * R t) * (N - ξ) * (N - R t) ≤
          N ^ 2 * (1 + ε * N) * (N - ξ) := by
        have h3 : (R t * (N - R t)) * (1 + ε * R t) ≤ N ^ 2 * (1 + ε * N) :=
          mul_le_mul (by nlinarith [hRt.1, hRt.2]) (by nlinarith [hRt.2]) h1ε_pos.le (by positivity)
        calc R t * (1 + ε * R t) * (N - ξ) * (N - R t)
            = (R t * (N - R t)) * (1 + ε * R t) * (N - ξ) := by ring
          _ ≤ N ^ 2 * (1 + ε * N) * (N - ξ) := mul_le_mul_of_nonneg_right h3 hNξ_pos.le
      have hc₀_eq : c₀ = (N ^ 2 * (β + ε * (γ + μ))) / (N ^ 2 * (1 + ε * N) * (N - ξ)) := by
        dsimp [c₀]; field_simp [hN.ne', h1εN_pos.ne', hNξ_pos.ne']
      have hcoeff_ge : c₀ ≤ (N ^ 2 * (β + ε * (γ + μ))) /
          (R t * (1 + ε * R t) * (N - ξ) * (N - R t)) := by
        rw [hc₀_eq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have hsq_ge : η ^ 2 ≤ (ξ - R t) ^ 2 := by
        have habs : η ≤ |ξ - R t| := by rw [abs_sub_comm]; exact hdist_ge t ht
        simpa [sq_abs] using pow_le_pow_left₀ hη_pos.le habs 2
      linarith [mul_le_mul hcoeff_ge hsq_ge (by positivity) (by positivity)]
    let T_bad : ℝ := (v 0 + 1) / (c₀ * η ^ 2)
    have hT_pos : 0 < T_bad := div_pos (by linarith [hv_nn 0 le_rfl]) (by positivity)
    have hlin := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun t ↦ v t + c₀ * η ^ 2 * t)
      (V' := fun t ↦ detLyapunovOp N μ γ β ε (detEndemicLyapunov N ξ) (R t) + c₀ * η ^ 2)
      (lam := 0) (hv_cont.add (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ ((hv_deriv s hs).add
        (((hasDerivAt_id' s).const_mul (c₀ * η ^ 2)).hasDerivWithinAt)).congr_deriv
        (by rw [mul_one]))
      (fun s hs ↦ by simp only [neg_zero, zero_mul]; linarith [hv'_le s hs]) hT_pos.le
    simp only [sub_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at hlin
    have hprod_eq : c₀ * η ^ 2 * T_bad = v 0 + 1 := by
      dsimp [T_bad]; field_simp [hc₀_pos.ne', hη_pos.ne']
    linarith [hv_nn T_bad hT_pos.le]
  have hv_tendsto : Tendsto v atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε₀ hε₀
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt
      (⟨v 0, 0, le_rfl, rfl⟩ : (v '' Ici (0 : ℝ)).Nonempty) (show L < ε₀ by linarith)
    refine ⟨T, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv_nn s (hT0.trans hs))]
    exact (hv_anti hT0 (hT0.trans hs) hs).trans_lt hTL
  rw [Metric.tendsto_atTop]; intro ε₀ hε₀
  obtain ⟨m, hm_pos, hm_spec⟩ := exists_detEndemicLyapunov_threshold hξ hε₀
  obtain ⟨T, hT⟩ := (hv_tendsto.eventually (Iio_mem_nhds hm_pos)).exists_forall_of_atTop
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  rw [Real.dist_eq]
  exact hm_spec (R t) (hIoo t ((le_max_right T 0).trans ht)) (hT t ((le_max_left T 0).trans ht))

end Persistence

/-! ### 5. Linearization and Asymptotic Stability of Equilibria -/

section AsymptoticStability

/-- Equilibrium characterization (`\eqref{eq-det}`): away from `1 + ε * R = 0` and for
`β + ε * (γ + μ) ≠ 0`, `amrDrift N μ γ β ε R = 0 ↔ R = 0 ∨ R = detEndemicEquilibrium N μ γ β ε`. -/
theorem amrDrift_eq_zero_iff {N μ γ β ε R : ℝ}
    (hpole : 1 + ε * R ≠ 0) (hden : β + ε * (γ + μ) ≠ 0) :
    amrDrift N μ γ β ε R = 0 ↔ R = 0 ∨ R = detEndemicEquilibrium N μ γ β ε := by
  rw [amrDrift_eq_mul_sub_endemic hpole hden, mul_eq_zero, mul_eq_zero, div_eq_zero_iff,
    sub_eq_zero]
  simp [hpole, hden, eq_comm]

/-- Pointwise derivative of `amrDrift N μ γ β ε` at any `R` with `1 + ε * R ≠ 0`. -/
theorem hasDerivAt_amrDrift {N μ γ β ε R : ℝ} (hpole : 1 + ε * R ≠ 0) :
    HasDerivAt (amrDrift N μ γ β ε)
      (β * (1 / (1 + ε * R) ^ 2) * (N - R) - β * (R / (1 + ε * R)) - (γ + μ)) R := by
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + ε * x) ε R := by
    simpa using ((hasDerivAt_id' R).const_mul ε).const_add 1
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 + ε * x)) (1 / (1 + ε * R) ^ 2) R :=
    ((hasDerivAt_id' R).div hden hpole).congr_deriv (by ring)
  have hsub : HasDerivAt (fun x : ℝ ↦ N - x) (-1) R :=
    ((hasDerivAt_id' R).const_sub N).congr_deriv (by norm_num)
  have hprod : HasDerivAt (fun x : ℝ ↦ β * (x / (1 + ε * x)) * (N - x))
      (β * (1 / (1 + ε * R) ^ 2) * (N - R) - β * (R / (1 + ε * R))) R :=
    (((hquot.const_mul β).mul hsub)).congr_deriv (by ring)
  rw [amrDrift_def]
  exact hprod.sub (((hasDerivAt_id' R).const_mul (γ + μ)).congr_deriv (by ring))

/-- Scalar `deriv` formula for `amrDrift N μ γ β ε` away from `1 + ε * R = 0`. -/
theorem deriv_amrDrift {N μ γ β ε R : ℝ} (hpole : 1 + ε * R ≠ 0) :
    deriv (amrDrift N μ γ β ε) R =
      β * (1 / (1 + ε * R) ^ 2) * (N - R) - β * (R / (1 + ε * R)) - (γ + μ) :=
  (hasDerivAt_amrDrift hpole).deriv

/-- Linearization slope at the disease-free equilibrium:
`deriv (amrDrift N μ γ β ε) 0 = β * N - (γ + μ)`. -/
@[simp, grind =]
theorem deriv_amrDrift_zero (N μ γ β ε : ℝ) :
    deriv (amrDrift N μ γ β ε) 0 = β * N - (γ + μ) :=
  (hasDerivAt_amrDrift_zero N μ γ β ε).deriv

/-- Strict negativity of `deriv (amrDrift N μ γ β ε) 0` when `detThreshold N μ γ β < 1`. -/
theorem deriv_amrDrift_zero_neg {N μ γ β ε : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hK : detThreshold N μ γ β < 1) :
    deriv (amrDrift N μ γ β ε) 0 < 0 := by
  have hgm : 0 < γ + μ := by linarith
  rw [deriv_amrDrift_zero]; rw [detThreshold_def, div_lt_one hgm] at hK; linarith

/-- Exact linearization slope at the endemic equilibrium `ξ_d := detEndemicEquilibrium N μ γ β ε`
when `detThreshold N μ γ β > 1`. -/
theorem deriv_amrDrift_detEndemicEquilibrium {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hK : 1 < detThreshold N μ γ β) :
    let ξ := detEndemicEquilibrium N μ γ β ε
    deriv (amrDrift N μ γ β ε) ξ = -(ξ * (β + ε * (γ + μ)) / (1 + ε * ξ)) := by
  obtain ⟨hgm, hβ, hξ⟩ := superthreshold_params hN hμ hγ hε hK
  dsimp only; set ξ := detEndemicEquilibrium N μ γ β ε
  have h1ε_ξ : 0 < 1 + ε * ξ := by nlinarith [hξ.1]
  have hden : 0 < β + ε * (γ + μ) := by positivity
  have hU : IsOpen {x : ℝ | -1 < ε * x} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hev : amrDrift N μ γ β ε =ᶠ[𝓝 ξ]
      fun R ↦ R * ((β + ε * (γ + μ)) / (1 + ε * R)) * (ξ - R) := by
    filter_upwards [hU.mem_nhds (by rw [mem_ofPred_eq]; linarith)] with R (hR : -1 < ε * R)
    exact amrDrift_eq_mul_sub_endemic (by linarith) hden.ne'
  have hg_diff : DifferentiableAt ℝ (fun R : ℝ ↦ R * ((β + ε * (γ + μ)) / (1 + ε * R))) ξ :=
    differentiableAt_id.mul ((differentiableAt_const _).div
      ((differentiableAt_id.const_mul ε).const_add 1) h1ε_ξ.ne')
  have hsub_d : HasDerivAt (fun R : ℝ ↦ ξ - R) (-1) ξ :=
    ((hasDerivAt_id' ξ).const_sub ξ).congr_deriv (by norm_num)
  have hprod_d : HasDerivAt (fun R : ℝ ↦ R * ((β + ε * (γ + μ)) / (1 + ε * R)) * (ξ - R))
      (-(ξ * (β + ε * (γ + μ)) / (1 + ε * ξ))) ξ :=
    (hg_diff.hasDerivAt.mul hsub_d).congr_deriv (by rw [sub_self, mul_zero, zero_add]; ring)
  exact (hprod_d.congr_of_eventuallyEq hev).deriv

/-- Strict negativity of `deriv (amrDrift N μ γ β ε) ξ_d` when `detThreshold N μ γ β > 1`. -/
theorem deriv_amrDrift_detEndemicEquilibrium_neg {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hK : 1 < detThreshold N μ γ β) :
    deriv (amrDrift N μ γ β ε) (detEndemicEquilibrium N μ γ β ε) < 0 := by
  obtain ⟨hgm, hβ, hξ⟩ := superthreshold_params hN hμ hγ hε hK
  set ξ := detEndemicEquilibrium N μ γ β ε
  have h1ε_ξ : 0 < 1 + ε * ξ := by nlinarith [hξ.1]
  rw [deriv_amrDrift_detEndemicEquilibrium hN hμ hγ hε hK]
  exact neg_lt_zero.mpr (div_pos (mul_pos hξ.1 (by positivity)) h1ε_ξ)

/-- Global asymptotic stability of an ODE equilibrium implies local asymptotic stability on `I`. -/
theorem IsODEGloballyAsymptoticallyStable.isODEAsymptoticallyStable {b : ℝ → ℝ} {I : Set ℝ}
    {ξ : ℝ} (h : IsODEGloballyAsymptoticallyStable b I ξ) :
    IsODEAsymptoticallyStable b I ξ := by
  obtain ⟨hstab, hglob⟩ := isODEGloballyAsymptoticallyStable_iff.mp h
  exact isODEAsymptoticallyStable_iff.mpr ⟨hstab, 1, zero_lt_one, fun x₀ hx₀ _ ↦ hglob x₀ hx₀⟩

/-- Local asymptotic stability of `R = 0` on any domain `I ⊆ ℝ` containing `0` when
`detThreshold N μ γ β < 1`, proved via Lyapunov linearization at `0`. -/
theorem det_asymptotic_stability_zero_on {N μ γ β ε : ℝ} {I : Set ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hK : detThreshold N μ γ β < 1) (h0I : (0 : ℝ) ∈ I) :
    IsODEAsymptoticallyStable (amrDrift N μ γ β ε) I 0 := by
  have hgm : 0 < γ + μ := by linarith
  have hslope_neg : β * N - (γ + μ) < 0 := by
    rw [detThreshold_def, div_lt_one hgm] at hK; linarith
  let c : ℝ := (γ + μ) - β * N
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let U : Set ℝ := {x : ℝ | -1 < ε * x}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hU 0 (by simp [U])
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp
      (hasDerivAt_iff_isLittleO.mp (hasDerivAt_amrDrift_zero N μ γ β ε)) (half_pos hc_pos))
  let r : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  have hK_sub_U : Icc (-r) r ⊆ U := fun x hx ↦ hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hr2 : r < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hquad : ∀ y ∈ Icc (-r) r, 2 * y * amrDrift N μ γ β ε y ≤ -c * y ^ 2 := by
    intro y hy
    have hr1 : r < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
    have hrem := hball₁ (y := y) (by
      rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    simp only [amrDrift_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, mul_comm y] at hrem
    have hmul : y * (amrDrift N μ γ β ε y - (β * N - (γ + μ)) * y) ≤ (c / 2) * y ^ 2 :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left hrem (abs_nonneg y)).trans_eq
          (by rw [mul_left_comm, ← sq_abs]; ring)))
    dsimp [c] at hmul ⊢; nlinarith
  have hexp_sol : ∀ x₀ : ℝ, |x₀| < r →
      (∃ x : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) x₀ x) ∧
      ∀ x : ℝ → ℝ, SolvesODE (amrDrift N μ γ β ε) x₀ x →
        ∀ t ∈ Ici (0 : ℝ), |x t| ≤ |x₀| * Real.exp (-(c / 2) * t) := by
    intro x₀ hx₀
    have htrap : ∀ (T : ℝ) (φ : ℝ → ℝ), 0 < T → φ 0 = x₀ →
        (∀ t ∈ Ico 0 T, φ t ∈ U ∧ HasDerivWithinAt φ (amrDrift N μ γ β ε (φ t)) (Ici 0) t) →
        ∀ t ∈ Ico 0 T, φ t ∈ Icc (-r) r := by
      intro T φ _ hφ0 hφ t ht; by_contra hnot
      have hgt : r ^ 2 < (φ t) ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀
          (not_le.mp fun hle ↦ hnot (abs_le.mp hle)) hr_pos.le two_ne_zero
      have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      let W : ℝ → ℝ := fun s ↦ (φ s) ^ 2
      have hW_cont : ContinuousOn W (Icc 0 t) := ContinuousOn.pow
        (fun s hs ↦ ((hφ s (hsub hs)).2.continuousWithinAt).mono Icc_subset_Ici_self) 2
      have hW_d : ∀ s ∈ Ico 0 t,
          HasDerivWithinAt W (2 * φ s * amrDrift N μ γ β ε (φ s)) (Ici s) s := fun s hs ↦
        (((hφ s (hsub (Ico_subset_Icc_self hs))).2.mono
          (Ici_subset_Ici.mpr hs.1)).pow 2).congr_deriv (by ring)
      have hW0_lt : W 0 < r ^ 2 := by
        dsimp [W]; rw [hφ0]; simpa [sq_abs] using pow_lt_pow_left₀ hx₀ (abs_nonneg x₀) two_ne_zero
      let S : Set ℝ := {s ∈ Icc 0 t | r ^ 2 ≤ W s}
      have hS_closed : IsClosed S := hW_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hmem : sInf S ∈ S :=
        hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hgt.le⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
      have hlt0 : 0 < sInf S := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
      have hW_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        (hW_cont.mono (Icc_subset_Icc_right hmem.1.2))
        (fun s hs ↦ hW_d s ⟨hs.1, lt_of_lt_of_le hs.2 hmem.1.2⟩)
        (fun s hs ↦ by
          have hs_lt : W s < r ^ 2 := by
            by_contra hge
            exact (not_le_of_gt hs.2)
              (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
          simp only [neg_zero, zero_mul]
          exact (hquad (φ s) (abs_le.mp (by nlinarith [sq_abs (φ s)]))).trans
            (by nlinarith [sq_nonneg (φ s)]))
        ⟨hlt0.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hW_le; linarith [hmem.2]
    obtain ⟨φ, hφ0, hφ, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping hU
      (contDiffOn_amrDrift N μ γ β ε 1) (hK_sub_U (abs_le.mp hx₀.le)) isCompact_Icc hK_sub_U htrap
    have hφ_ode : SolvesODE (amrDrift N μ γ β ε) x₀ φ :=
      solvesODE_iff.mpr ⟨hφ0, fun t ht ↦ (hφ t ht).2.2.hasDerivWithinAt⟩
    refine ⟨⟨φ, hφ_ode⟩, fun x hx t ht ↦ ?_⟩
    rw [SolvesODE.eqOn_Ici_of_mem_open hU (contDiffOn_amrDrift N μ γ β ε 1)
      hφ_ode (fun s hs ↦ (hφ s hs).1) hx ht]
    have hW_cont : ContinuousOn (fun s ↦ (φ s) ^ 2) (Ici 0) :=
      ContinuousOn.pow (fun s hs ↦ (hφ s hs).2.2.continuousAt.continuousWithinAt) 2
    have hW_d : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ (φ u) ^ 2)
          (2 * φ s * amrDrift N μ γ β ε (φ s)) (Ici s) s := fun s hs ↦
      (((hφ s hs).2.2.hasDerivWithinAt).pow 2).congr_deriv (by ring)
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := c) hW_cont hW_d
      (fun s hs ↦ hquad (φ s) (hφ s hs).2.1) ht
    simp only [hφ0, sub_zero] at hbound
    refine le_of_sq_le_sq ?_ (by positivity)
    have hexp_sq : (Real.exp (-(c / 2) * t)) ^ 2 = Real.exp (-c * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [sq_abs, mul_pow, sq_abs, hexp_sq]
  have hstab : IsODEStable (amrDrift N μ γ β ε) I 0 := by
    rw [isODEStable_iff, isODEEquilibrium_iff]
    refine ⟨⟨h0I, amrDrift_zero N μ γ β ε⟩, fun ε₀ hε₀ ↦
      ⟨min r ε₀, lt_min hr_pos hε₀, fun x₀ _ hx₀ ↦ ?_⟩⟩
    rw [sub_zero] at hx₀
    obtain ⟨hex, hbd⟩ := hexp_sol x₀ (hx₀.trans_le (min_le_left _ _))
    refine ⟨hex, fun x hx t ht ↦ ?_⟩
    rw [sub_zero]
    have hexp_le : Real.exp (-(c / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
    calc |x t| ≤ |x₀| * Real.exp (-(c / 2) * t) := hbd x hx t ht
      _ ≤ |x₀| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg x₀)
      _ < ε₀ := by linarith [hx₀.trans_le (min_le_right r ε₀)]
  rw [isODEAsymptoticallyStable_iff]
  refine ⟨hstab, r, hr_pos, fun x₀ _ hx₀ ↦ ?_⟩
  rw [sub_zero] at hx₀
  obtain ⟨hex, hbd⟩ := hexp_sol x₀ hx₀
  refine ⟨hex, fun x hx ↦ ?_⟩
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(c / 2) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h0_tendsto : Tendsto (fun t : ℝ ↦ |x₀| * Real.exp (-(c / 2) * t)) atTop (𝓝 0) := by
    simpa using hexp.const_mul |x₀|
  have habs : Tendsto (fun t ↦ |x t|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbd x hx t ht) h0_tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- Local asymptotic stability of `R = 0` on two-sided open intervals `(-δ, δ)` and `(-δ, N)`
around `0` when `detThreshold N μ γ β < 1`. -/
theorem det_asymptotic_stability_zero_Ioo {N μ γ β ε δ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hK : detThreshold N μ γ β < 1) (hδ : 0 < δ) :
    IsODEAsymptoticallyStable (amrDrift N μ γ β ε) (Ioo (-δ) δ) 0 ∧
      IsODEAsymptoticallyStable (amrDrift N μ γ β ε) (Ioo (-δ) N) 0 :=
  ⟨det_asymptotic_stability_zero_on hμ hγ hK ⟨neg_lt_zero.mpr hδ, hδ⟩,
    det_asymptotic_stability_zero_on hμ hγ hK ⟨neg_lt_zero.mpr hδ, hN⟩⟩

/-- Global asymptotic stability of the disease-free equilibrium `R = 0` on `[0, N)` when
`detThreshold N μ γ β < 1`. -/
theorem det_global_asymptotic_stability_zero {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hK : detThreshold N μ γ β < 1) :
    IsODEGloballyAsymptoticallyStable (amrDrift N μ γ β ε) (Ico 0 N) 0 := by
  have hloc := det_asymptotic_stability_zero_on (ε := ε) hμ hγ hK (left_mem_Ico.mpr hN)
  rw [isODEAsymptoticallyStable_iff] at hloc
  rw [isODEGloballyAsymptoticallyStable_iff]
  refine ⟨hloc.1, fun x₀ hx₀ ↦ ?_⟩
  rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_pos
  · let z : ℝ → ℝ := fun _ ↦ 0
    have hz : SolvesODE (amrDrift N μ γ β ε) 0 z := solvesODE_iff.mpr ⟨rfl, fun t _ ↦
      (amrDrift_zero N μ γ β ε).symm ▸ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt⟩
    have hU : IsOpen {x : ℝ | -1 < ε * x} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    refine ⟨⟨z, hz⟩, fun x hx ↦ tendsto_const_nhds.congr' ?_⟩
    have heq := SolvesODE.eqOn_Ici_of_mem_open hU (contDiffOn_amrDrift N μ γ β ε 1)
      hz (fun _ _ ↦ by simp [z]) hx
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm
  · obtain ⟨⟨R, hR, _, _⟩, hlim⟩ := det_extinction hN hμ hγ hβ hε hK x₀ ⟨hx₀_pos, hx₀.2⟩
    exact ⟨⟨R, hR⟩, hlim⟩

/-- Local asymptotic stability of the disease-free equilibrium `R = 0` on `[0, N)` when
`detThreshold N μ γ β < 1`. -/
theorem det_asymptotic_stability_zero {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hK : detThreshold N μ γ β < 1) :
    IsODEAsymptoticallyStable (amrDrift N μ γ β ε) (Ico 0 N) 0 :=
  (det_global_asymptotic_stability_zero hN hμ hγ hβ hε hK).isODEAsymptoticallyStable

/-- Global asymptotic stability of the endemic equilibrium
`detEndemicEquilibrium N μ γ β ε` on `(0, N)` when `detThreshold N μ γ β > 1`. -/
theorem det_global_asymptotic_stability_endemic {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hK : 1 < detThreshold N μ γ β) :
    IsODEGloballyAsymptoticallyStable (amrDrift N μ γ β ε) (Ioo 0 N)
      (detEndemicEquilibrium N μ γ β ε) := by
  obtain ⟨hξ, hpers⟩ := det_persistence hN hμ hγ hε hK
  obtain ⟨hgm, hβ, _⟩ := superthreshold_params hN hμ hγ hε hK
  set ξ := detEndemicEquilibrium N μ γ β ε
  have h1ε_ξ : 1 + ε * ξ ≠ 0 := by nlinarith [hξ.1]
  have heq_pt : IsODEEquilibrium (amrDrift N μ γ β ε) (Ioo 0 N) ξ :=
    isODEEquilibrium_iff.mpr ⟨hξ, amrDrift_detEndemicEquilibrium h1ε_ξ (by positivity)⟩
  have hstab : IsODEStable (amrDrift N μ γ β ε) (Ioo 0 N) ξ := by
    rw [isODEStable_iff]
    refine ⟨heq_pt, fun ε₀ hε₀ ↦ ?_⟩
    obtain ⟨m, hm_pos, hm_spec⟩ := exists_detEndemicLyapunov_threshold hξ hε₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
      ((contDiffOn_detEndemicLyapunov hξ).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hξ))
      m hm_pos
    refine ⟨δ, hδ_pos, fun x₀ hx₀ hx₀_lt ↦ ?_⟩
    obtain ⟨⟨Rstar, hRstar, _, _⟩, _⟩ := hpers x₀ hx₀
    refine ⟨⟨Rstar, hRstar⟩, fun x hx t ht ↦ ?_⟩
    obtain ⟨hx0_eq, _⟩ := solvesODE_iff.mp hx
    have hx_Ioo := hx.mem_Ioo_of_amrDrift hN hμ hγ hβ.le hε hx₀
    obtain ⟨_, _, hanti⟩ := antitoneOn_detEndemicLyapunov_along_solvesODE hN hμ hγ hε hK hx₀ hx
    have hc := hδ_ball (by rwa [Real.dist_eq])
    rw [Real.dist_eq, detEndemicLyapunov_self hξ, sub_zero,
      abs_of_nonneg (detEndemicLyapunov_nonneg hξ hx₀)] at hc
    have hVxt_le : detEndemicLyapunov N ξ (x t) ≤ detEndemicLyapunov N ξ x₀ := by
      simpa only [hx0_eq] using hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    exact hm_spec (x t) (hx_Ioo t ht) (hVxt_le.trans_lt hc)
  rw [isODEGloballyAsymptoticallyStable_iff]
  refine ⟨hstab, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨⟨R, hR, _, _⟩, hlim⟩ := hpers x₀ hx₀
  exact ⟨⟨R, hR⟩, hlim⟩

/-- Local asymptotic stability of the endemic equilibrium
`detEndemicEquilibrium N μ γ β ε` on `(0, N)` when `detThreshold N μ γ β > 1`. -/
theorem det_asymptotic_stability_endemic {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hK : 1 < detThreshold N μ γ β) :
    IsODEAsymptoticallyStable (amrDrift N μ γ β ε) (Ioo 0 N)
      (detEndemicEquilibrium N μ γ β ε) :=
  (det_global_asymptotic_stability_endemic hN hμ hγ hε hK).isODEAsymptoticallyStable

end AsymptoticStability

end Papers.arxiv_2411_05235

end
end
