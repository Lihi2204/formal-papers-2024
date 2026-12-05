module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Patwardhan, Martin Frank, Jonas
   Kusch, "Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal
   radiative transfer equations", arXiv:2402.16746v1, https://arxiv.org/abs/2402.16746v1, DOI:
   https://doi.org/10.1137/24M1646303. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16746.ContinuousModels
public import Papers.arxiv_2402_16746.FixedRankBUG
public import Papers.arxiv_2402_16746.AugmentedBUG

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Intended-Domain Joint Witnesses and Section 4.2 Errata Counterexamples

Constructs concrete, non-degenerate intended-domain witnesses jointly satisfying the hypothesis
bundles of the continuous and discrete theorems in `arXiv:2402.16746`, together with formal
counterexamples for the Section 4.2 statement and proof discrepancies.

## Main declarations

- `continuous_trt_macMic_modal_witness`, `continuous_rosseland_orderZero_witness`,
  `continuous_dlra_kochLubich_witness`, `continuous_modalBugLStep_omission_counterexample`:
  non-degenerate continuous TRT, macro-micro equivalence, `P_N` ansatz, `O(ε⁰)` Rosseland limit,
  Koch–Lubich DLRA, augmented tangent invariance, and Section 4.1 L-step absorption check.
- `betaN_le_two_mul_succ`, `satisfiesCFL_of_le`, `satisfiesCFL_of_uniform_bound`: explicit
  quadrature-independent and uniform-in-`N` (`4 π`) sufficient CFL bounds and `SatisfiesCFL`
  witnesses.
- `nonlinearModalMacMic_family_witness`, `linearModalMacMic_joint_witness`: `N = 2, N_x = 3`
  non-uniform `σ`, `Ψ = 4 T³` diffusion-limit and `ε = 1` CFL energy/mass-stability witnesses.
- `fixedRankBug_r2_kinetic_energy_mass_witness`, `fixedRankBug_r2_singular_LStep_witness`,
  `fixedRankBug_r2_tendsto_witness`: rank `r = 2`, `N = 2, N_x = 3` witnesses at `ε = 1`, `ε = 0`,
  and as `ε → 0`.
- `augmentedBug_kinetic_energy_witness`, `augmentedBug_aux1_invertible_witness`,
  `augmentedBug_tendsto_witness`: rank-reduced `N = 4, N_x = 4, r = 1, r* = 1` (`1 + 2 r < N_x`)
  witnesses for the modified augmented BUG scheme at `ε = 1` and as `ε → 0` (with `ε`-varying
  Step-1 `K₁, L₁, Xhat, Vhat`), plus invertible `R₂, S_ap, Ŝ^{rem}` truncation check.
- `augmentedBug_singular_Shat_rem_at_zero`, `augmentedBug_vhat_ap_eq_b_not_orthonormal`,
  `augmentedBug_khat_ap_overwrite_erratum`, `augmentedBug_svd_threshold_square_omission`: formal
  Section 4.2 counterexamples showing singular `Ŝ^{rem}` at `ε = 0`, unnormalized `V̂^{ap} = [b]`,
  overwriting `K̂^{ap} = [u_ap]`, and the omitted square in the SVD truncation criterion.

## Source correspondence

- `main.tex`, Section 2 (`eq:RTE`, `eq:MacMicSys`,
  `eq:ModalMacMicSys`, `subsection:DLRA`), Section 3 (`theorem:APLin`, `theorem:LinMacMicEnStab`),
  Section 4.1 (`main.tex:474`, `theorem:APBUG`, `theorem:DLRALinMacMicEnStab`, `eq:ConsPhi`),
  Section 4.2 (`main.tex:747-899`, `lemma:APraBUGAux1`, `theorem:APraBUG`,
  `theorem:raBUGMacMicEnStab`).
-/

public section

namespace Papers.arxiv_2402_16746

open scoped Matrix
open Filter

/-! ### 1. Continuous TRT, Macro-Micro, Modal P_N, and DLRA Witnesses -/

private lemma integral_id_neg_one_one : ∫ μ in (-1 : ℝ)..1, μ = 0 := by rw [integral_id]; norm_num

private lemma legendreNorm_one_mul_sqrt : legendreNorm 1 * Real.sqrt (3 / 2) = 1 := by
  rw [legendreNorm_def, legendreNormSq_one, ← Real.sqrt_mul (by norm_num)]; norm_num

private lemma momentCouplingVec_dot_self_w (N : ℕ) [NeZero N] :
    momentCouplingVec N ⬝ᵥ momentCouplingVec N = 2 / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [dotProduct, Fin.sum_univ_succ]
  simp [momentCouplingVec_apply, ← sq, legendreNorm_sq, legendreNormSq_one]

/-- Non-degenerate continuous polynomial solution `(f, T)` at `(t, x) = (0, 0)` with `ε = 1`,
`a = c = c_ν = σ^a = 1`, and `B(T) = T⁴` satisfying `IsTRTSolutionAt`, `IsMacMicSolutionAt` (via
`macMicSys_iff_rte`), and `IsModalMacMicSolutionAt` (`N = 2`). -/
theorem continuous_trt_macMic_modal_witness :
    let σa : ℝ → ℝ := fun _ ↦ 1
    let B := stefanBoltzmann 1 1
    let B' := stefanBoltzmannDeriv 1 1
    let T : ℝ → ℝ → ℝ := fun τ y ↦ 1 + τ + y
    let f : ℝ → ℝ → ℝ → ℝ := fun τ y μ ↦
      (1 + τ + y) ^ 4 + (1 / 2 : ℝ) - 5 * μ - (9 / 2 : ℝ) * τ + τ * μ
    let gv : ℝ → ℝ → Fin 2 → ℝ := fun τ _ k ↦ if k.1 = 0 then (-5 + τ) * legendreNorm 1 else 0
    IsTRTSolutionAt 1 1 1 σa B f T 0 0 ∧
      IsMacMicSolutionAt 1 1 1 σa B' (microDecomp 1 f) (mesoDecomp 1 B f T) T 0 0 ∧
      IsModalMacMicSolutionAt 2 1 1 1 σa B' gv (mesoDecomp 1 B f T) T 0 0 := by
  intro σa B B' T f gv
  let ft : ℝ → ℝ → ℝ → ℝ := fun τ y μ ↦ 4 * (1 + τ + y) ^ 3 - 9 / 2 + μ
  let fx : ℝ → ℝ → ℝ → ℝ := fun τ y μ ↦ 4 * (1 + τ + y) ^ 3
  have hft : ∀ τ y μ : ℝ, HasDerivAt (fun s ↦ f s y μ) (ft τ y μ) τ := fun τ y μ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s + y) ^ 4) (4 * (1 + τ + y) ^ 3) τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s + y) (0 + 1 + 0) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).fun_add (hasDerivAt_id τ)).fun_add (hasDerivAt_const τ y)
      refine ((hasDerivAt_pow 4 (1 + τ + y)).comp τ hlin).congr_deriv ?_; norm_num
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) - 5 * μ - (9 / 2 : ℝ) * s + s * μ)
        (-(9 / 2 : ℝ) + μ) τ := by
      refine (((hasDerivAt_const τ ((1 / 2 : ℝ) - 5 * μ)).fun_sub
        (hasDerivAt_const_mul (9 / 2 : ℝ))).fun_add (hasDerivAt_mul_const μ)).congr_deriv ?_
      ring
    rw [show (fun s ↦ f s y μ) =
        fun s ↦ (1 + s + y) ^ 4 + ((1 / 2 : ℝ) - 5 * μ - (9 / 2 : ℝ) * s + s * μ) from
      funext fun s ↦ by dsimp only [f]; ring]
    exact (h1.fun_add h2).congr_deriv (by dsimp only [ft]; ring)
  have hfx : ∀ τ y μ : ℝ, HasDerivAt (fun s ↦ f τ s μ) (fx τ y μ) y := fun τ y μ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + τ + s) ^ 4) (4 * (1 + τ + y) ^ 3) y := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + τ + s) (0 + 1) y :=
        (hasDerivAt_const y (1 + τ)).fun_add (hasDerivAt_id y)
      refine ((hasDerivAt_pow 4 (1 + τ + y)).comp y hlin).congr_deriv ?_; norm_num
    rw [show (fun s ↦ f τ s μ) =
        fun s ↦ (1 + τ + s) ^ 4 + ((1 / 2 : ℝ) - 5 * μ - (9 / 2 : ℝ) * τ + τ * μ) from
      funext fun s ↦ by dsimp only [f]; ring]
    exact (h1.fun_add
      (hasDerivAt_const y ((1 / 2 : ℝ) - 5 * μ - (9 / 2 : ℝ) * τ + τ * μ))).congr_deriv
      (by dsimp only [fx]; ring)
  have hTt : HasDerivAt (fun s ↦ T s 0) 1 0 := by
    refine (((hasDerivAt_const 0 (1 : ℝ)).fun_add (hasDerivAt_id 0)).fun_add
      (hasDerivAt_const 0 (0 : ℝ))).congr_deriv ?_
    norm_num
  have hTx : HasDerivAt (fun s ↦ T 0 s) 1 0 := by
    rw [show (fun s ↦ T 0 s) = fun s : ℝ ↦ (1 : ℝ) + s from
      funext fun s ↦ by dsimp only [T]; ring]
    exact ((hasDerivAt_const 0 (1 : ℝ)).fun_add (hasDerivAt_id 0)).congr_deriv (by norm_num)
  have htrt : IsTRTSolutionAt 1 1 1 σa B f T 0 0 := by
    rw [isTRTSolutionAt_def]
    refine ⟨ft 0 0, fx 0 0, 1, fun μ _ ↦ ⟨hft 0 0 μ, hfx 0 0 μ, ?_⟩, hTt, ?_⟩
    · dsimp only [ft, fx, σa, B, T, f]; simp only [stefanBoltzmann_apply]; ring
    · have heqOn : Set.EqOn (fun μ ↦ σa 0 * (f 0 0 μ - B (T 0 0)))
          (fun μ ↦ (1 / 2 : ℝ) - 5 * μ) (Set.uIcc (-1) 1) := fun μ _ ↦ by
        dsimp only [σa, f, B, T]; simp only [stefanBoltzmann_apply]; ring
      rw [intervalIntegral.integral_congr heqOn,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun μ : ℝ ↦ 5 * μ).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id_neg_one_one]
      norm_num
  have hmm : IsMacMicSolutionAt 1 1 1 σa B' (microDecomp 1 f) (mesoDecomp 1 B f T) T 0 0 := by
    refine (macMicSys_iff_rte (c := 1) (ε := 1) (c_ν := 1) one_ne_zero one_ne_zero one_ne_zero
      σa B B' f ft fx T (δ := 1) (Tx := 1) one_pos ?_ ?_ (fun μ _ τ _ ↦ hft τ 0 μ) ?_ ?_
      (fun μ _ y _ ↦ hfx 0 y μ) hTx ?_).mpr htrt
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ f p.2 0 p.1).continuousOn
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ft p.2 0 p.1).continuousOn
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ f 0 p.2 p.1).continuousOn
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ fx 0 p.2 p.1).continuousOn
    · simpa [B, B', T] using hasDerivAt_stefanBoltzmann 1 1 (T 0 0)
  have hflux : ∀ τ y : ℝ, scalarFlux (f τ y) = (1 + τ + y) ^ 4 + 1 / 2 - (9 / 2 : ℝ) * τ := by
    intro τ y
    have heqOn : Set.EqOn (f τ y) (fun μ ↦ ((1 + τ + y) ^ 4 + 1 / 2 - (9 / 2 : ℝ) * τ) +
        (τ - 5) * μ) (Set.uIcc (-1) 1) := fun μ _ ↦ by dsimp only [f]; ring
    rw [scalarFlux_apply, intervalIntegral.integral_congr heqOn,
      intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun μ : ℝ ↦ (τ - 5) * μ).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id_neg_one_one]
    ring
  have hmicro_eq : microDecomp 1 f =
      fun τ y μ ↦ ∑ j : Fin 2, gv τ y j * (orthonormalLegendre (j.1 + 1)).eval μ := by
    ext τ y μ
    rw [microDecomp_apply, hflux, Fin.sum_univ_two]
    simp only [gv, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, zero_mul, add_zero,
      Nat.zero_add, orthonormalLegendre_one_eval]
    calc ((1 + τ + y) ^ 4 + 1 / 2 - 5 * μ - 9 / 2 * τ + τ * μ -
            ((1 + τ + y) ^ 4 + 1 / 2 - 9 / 2 * τ)) / 1
        = (-5 + τ) * (1 * μ) := by ring
      _ = (-5 + τ) * ((legendreNorm 1 * Real.sqrt (3 / 2)) * μ) := by
          rw [legendreNorm_one_mul_sqrt]
      _ = (-5 + τ) * legendreNorm 1 * (Real.sqrt (3 / 2) * μ) := by ring
  have hmeso_eq : ∀ τ y : ℝ, mesoDecomp 1 B f T τ y = 1 / 2 - (9 / 2 : ℝ) * τ := fun τ y ↦ by
    rw [mesoDecomp_apply, hflux]
    simp only [B, T, stefanBoltzmann_apply]; ring
  have hht : HasDerivAt (fun τ ↦ mesoDecomp 1 B f T τ 0) (-(9 / 2 : ℝ)) 0 := by
    simp_rw [hmeso_eq]
    refine ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_sub
      (hasDerivAt_const_mul (9 / 2 : ℝ))).congr_deriv ?_
    norm_num
  have hhx : HasDerivAt (fun y ↦ mesoDecomp 1 B f T 0 y) 0 0 := by
    rw [show (fun y ↦ mesoDecomp 1 B f T 0 y) = fun _ ↦ (1 / 2 : ℝ) from
      funext fun y ↦ by rw [hmeso_eq]; ring]
    exact hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
  have hgv : ∀ k : Fin 2, HasDerivAt (fun τ ↦ gv τ 0 k)
      (if k.1 = 0 then legendreNorm 1 else 0) 0 ∧ HasDerivAt (fun y ↦ gv 0 y k) 0 0 := fun k ↦ by
    fin_cases k
    · constructor
      · simp only [gv, ↓reduceIte]
        refine (((hasDerivAt_const 0 (-5 : ℝ)).fun_add (hasDerivAt_id 0)).fun_mul
          (hasDerivAt_const 0 (legendreNorm 1))).congr_deriv ?_
        norm_num
      · simp only [gv, ↓reduceIte]
        exact hasDerivAt_const (0 : ℝ) ((-5 + 0) * legendreNorm 1)
    · constructor <;> simpa [gv] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hmm_pn := hmm
  rw [hmicro_eq] at hmm_pn
  exact ⟨htrt, hmm, modalMacMic_of_isMacMicSolutionAt 2 hht hhx hTt hTx hgv hmm_pn⟩

/-- Non-degenerate `ε = 0` macro-micro witness with `B'(T) = 4 T³` satisfying `IsMacMicSolutionAt`
and all hypotheses of `rosseland_of_macMic_orderZero` at `(t, x) = (0, 0)`. -/
theorem continuous_rosseland_orderZero_witness :
    let σa : ℝ → ℝ := fun _ ↦ 1
    let B' := stefanBoltzmannDeriv 1 1
    let T : ℝ → ℝ → ℝ := fun τ y ↦ 1 + (8 / 9 : ℝ) * τ + y
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 4 / 9
    let g : ℝ → ℝ → ℝ → ℝ := fun τ y μ ↦ -4 * (1 + (8 / 9 : ℝ) * τ + y) ^ 3 * μ
    let q : ℝ → ℝ := fun y ↦ (1 / σa y) * B' (T 0 y) * 1
    IsMacMicSolutionAt 1 0 1 σa B' g h T 0 0 ∧
      HasDerivAt q 12 0 ∧
      1 * (8 / 9 : ℝ) = (2 / 3 : ℝ) * 12 - (2 / 1 : ℝ) * B' (T 0 0) * (8 / 9 : ℝ) := by
  intro σa B' T h g q
  have hTt : HasDerivAt (fun τ ↦ T τ 0) (8 / 9 : ℝ) 0 := by
    refine (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      (hasDerivAt_const_mul (8 / 9 : ℝ))).fun_add (hasDerivAt_const 0 (0 : ℝ))).congr_deriv ?_
    norm_num
  have hTx : HasDerivAt (fun y ↦ T 0 y) 1 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 + (8 / 9 : ℝ) * 0)).fun_add (hasDerivAt_id 0)).congr_deriv
      ?_
    norm_num
  let gt : ℝ → ℝ := fun μ ↦ -(32 / 3 : ℝ) * μ
  let gx : ℝ → ℝ := fun μ ↦ -12 * μ
  have hg : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun τ ↦ g τ 0 μ) (gt μ) 0 ∧ HasDerivAt (fun y ↦ g 0 y μ) (gx μ) 0 :=
    fun μ _ ↦ by
    have hpow_t : HasDerivAt (fun τ : ℝ ↦ (1 + (8 / 9 : ℝ) * τ + 0) ^ 3)
        (3 * (1 : ℝ) ^ 2 * (8 / 9 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + (8 / 9 : ℝ) * τ + 0) (0 + (8 / 9 : ℝ) + 0) 0 :=
        ((hasDerivAt_const 0 (1 : ℝ)).fun_add (hasDerivAt_const_mul (8 / 9 : ℝ))).fun_add
          (hasDerivAt_const 0 (0 : ℝ))
      exact ((hasDerivAt_pow 3 (1 : ℝ)).comp_of_eq (0 : ℝ) hlin (by norm_num)).congr_deriv
        (by norm_num)
    have hpow_x : HasDerivAt (fun y : ℝ ↦ (1 + (8 / 9 : ℝ) * 0 + y) ^ 3) (3 * (1 : ℝ) ^ 2) 0 := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + (8 / 9 : ℝ) * 0 + y) (0 + 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 + (8 / 9 : ℝ) * 0)).fun_add (hasDerivAt_id 0)
      exact ((hasDerivAt_pow 3 (1 : ℝ)).comp_of_eq (0 : ℝ) hlin (by norm_num)).congr_deriv
        (by norm_num)
    refine ⟨?_, ?_⟩
    · refine ((hasDerivAt_const 0 (-4 : ℝ)).fun_mul hpow_t |>.fun_mul
        (hasDerivAt_const 0 μ)).congr_deriv ?_
      dsimp only [gt]; norm_num
    · refine ((hasDerivAt_const 0 (-4 : ℝ)).fun_mul hpow_x |>.fun_mul
        (hasDerivAt_const 0 μ)).congr_deriv ?_
      dsimp only [gx]; norm_num
  have hI_eq : ∀ y : ℝ, ∫ μ in (-1 : ℝ)..1, μ * g 0 y μ = -(8 / 3 : ℝ) * (1 + y) ^ 3 := fun y ↦ by
    have heqOn : Set.EqOn (fun μ ↦ μ * g 0 y μ) (fun μ ↦ (-4 * (1 + y) ^ 3) * μ ^ 2)
        (Set.uIcc (-1) 1) := fun μ _ ↦ by dsimp only [g]; ring
    rw [intervalIntegral.integral_congr heqOn, intervalIntegral.integral_const_mul, integral_sq_Icc]
    ring
  have hIμx : HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * g 0 y μ) (-8) 0 := by
    simp_rw [hI_eq]
    have hp := (hasDerivAt_pow 3 (1 + (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0))
    refine ((hasDerivAt_const 0 (-(8 / 3 : ℝ))).fun_mul hp).congr_deriv ?_; norm_num
  have hg_zero : ∫ μ in (-1 : ℝ)..1, g 0 0 μ = 0 := by
    have heqOn : Set.EqOn (g 0 0) (fun μ ↦ (-4 : ℝ) * μ) (Set.uIcc (-1) 1) := fun μ _ ↦ by
      dsimp only [g]; ring
    rw [intervalIntegral.integral_congr heqOn, intervalIntegral.integral_const_mul,
      integral_id_neg_one_one, mul_zero]
  have hgx_int : ∫ ν in (-1 : ℝ)..1, ν * gx ν = -8 := by
    have heqOn : Set.EqOn (fun ν ↦ ν * gx ν) (fun ν ↦ (-12 : ℝ) * ν ^ 2) (Set.uIcc (-1) 1) :=
      fun ν _ ↦ by dsimp only [gx]; ring
    rw [intervalIntegral.integral_congr heqOn, intervalIntegral.integral_const_mul, integral_sq_Icc]
    norm_num
  have hmm : IsMacMicSolutionAt 1 0 1 σa B' g h T 0 0 := by
    rw [isMacMicSolutionAt_def]
    refine ⟨0, 0, 8 / 9, 1, -8, gt, gx, hasDerivAt_const 0 (4 / 9 : ℝ),
      hasDerivAt_const 0 (4 / 9 : ℝ), hTt, hTx, hg, hIμx, ?_, fun μ _ ↦ ?_, ?_, hg_zero⟩
    · dsimp only [σa, B', T, h]; simp [kappaConst_apply, stefanBoltzmannDeriv_apply]; norm_num
    · dsimp only [σa, B', T, g, gx]; rw [hgx_int]; simp [stefanBoltzmannDeriv_apply]
    · dsimp only [σa, h]; simp [kappaConst_apply]; norm_num
  have hq : HasDerivAt q 12 0 := by
    have hq_fn : q = fun y : ℝ ↦ 4 * (1 + y) ^ 3 := by
      ext y; dsimp only [q, σa, B', T]; simp [stefanBoltzmannDeriv_apply]
    rw [hq_fn]
    have hp := (hasDerivAt_pow 3 (1 + (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0))
    refine ((hasDerivAt_const 0 (4 : ℝ)).fun_mul hp).congr_deriv ?_; norm_num
  have hros := rosseland_of_macMic_orderZero (c := 1) (c_ν := 1) one_ne_zero one_ne_zero
    (σa := σa) (B' := B') (g := g) (h := h) (T := T) (Tx := fun _ ↦ 1) (q := q) (t := 0) (x := 0)
    (δ := 1) (Tt := 8 / 9) (qx := 12) one_pos (fun _ _ ↦ one_ne_zero) hmm hTt
    (fun _ _ ↦ rfl) hq (fun y _ μ _ ↦ by dsimp only [σa, B', T, g]; simp)
  exact ⟨hmm, hq, hros⟩

/-- Non-degenerate factorized DLRA tangent projection, Koch–Lubich equations, and augmented BUG
Galerkin tangent-space invariance check (`m = 3, n = 2, r = 1, r̂ = 3`). -/
theorem continuous_dlra_kochLubich_witness :
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j.1 = 0 then 1 else 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.1 : ℝ) + 2 * (j.1 : ℝ) + 1
    let dS := Xᵀ * F * V
    let dX := (1 - X * Xᵀ) * F * V
    let dV := (1 - V * Vᵀ) * Fᵀ * X
    let Xhat : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Vhat : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    X.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ IsUnit S ∧
      Xᵀ * dX = (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧ Vᵀ * dV = (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      dX * S * Vᵀ + X * dS * Vᵀ + X * S * dVᵀ = Matrix.lowRankTangentProj (X * S * Vᵀ) F ∧
      Xhat * Xhatᵀ * (Matrix.lowRankTangentProj (X * S * Vᵀ) F) * (Vhat * Vhatᵀ) =
        Matrix.lowRankTangentProj (X * S * Vᵀ) F := by
  intro X V S F dS dX dV Xhat Vhat
  have hX : X.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext p q; fin_cases p; fin_cases q
    simp [X, Matrix.mul_apply]
  have hV : V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext p q; fin_cases p; fin_cases q
    simp [V, Matrix.mul_apply]
  have hS : IsUnit S := isUnit_one
  have hgX : Xᵀ * dX = 0 := by
    dsimp only [dX]
    rw [← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc Xᵀ, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc Xᵀ X, Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mul, sub_self,
      Matrix.zero_mul, Matrix.zero_mul]
  have hgV : Vᵀ * dV = 0 := by
    dsimp only [dV]
    rw [← Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc Vᵀ, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc Vᵀ V, Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul, sub_self,
      Matrix.zero_mul, Matrix.zero_mul]
  have hproj : dX * S * Vᵀ + X * dS * Vᵀ + X * S * dVᵀ =
      Matrix.lowRankTangentProj (X * S * Vᵀ) F := by
    rw [lowRankTangentProj_factorized hX hV hS]
    dsimp only [dX, dS, dV, S]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hXhat_id : Xhat * Xhatᵀ = 1 := by simp [Xhat]
  have hVhat_id : Vhat * Vhatᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vhat, Matrix.mul_apply, Fin.sum_univ_three]
  have hinv := augmentedBug_galerkin_fixes_tangentProj F hX hV hS
    (by rw [hXhat_id, Matrix.one_mul]) (by rw [hVhat_id, Matrix.one_mul])
    (by rw [hXhat_id, Matrix.one_mul]) (by rw [hVhat_id, Matrix.one_mul])
  exact ⟨hX, hV, hS, hgX, hgV, hproj, hinv⟩

/-- **Section 4.1 counterexample (`main.tex:474` vs `519`)**: omitting the absorption term
`-L * ⟨σ^a X₀, X₀ᵀ⟩` in the continuous L-step ODE disagrees with `(fixedRankBugLStepRhs F X₀ L)ᵀ`
and `modalBugLStepRhs` for nonzero `σ^a` and `L`. -/
theorem continuous_modalBugLStep_omission_counterexample :
    let σa : Fin 3 → ℝ := ![1, 2, 1]
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
    let F : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun G ↦
      (-1 : ℝ) • ((0 : Matrix (Fin 3) (Fin 3) ℝ) * G * fluxMatrix 2) -
        Matrix.of (fun i j ↦ (0 : Fin 3 → ℝ) i * momentCouplingVec 2 j) - Matrix.diagonal σa * G
    let rhs_with_abs := modalBugLStepRhs 2 1 1 Lᵀ 0 (X₀ᵀ * Matrix.diagonal σa * X₀) 0
    let rhs_no_abs := (-1 : ℝ) • ((fluxMatrix 2)ᵀ * Lᵀ * (0 : Matrix (Fin 1) (Fin 1) ℝ)) -
      Matrix.of (fun i j ↦ momentCouplingVec 2 i * (0 : Fin 1 → ℝ) j)
    (fixedRankBugLStepRhs F X₀ L)ᵀ = rhs_with_abs ∧ rhs_with_abs ≠ rhs_no_abs := by
  intro σa X₀ L F rhs_with_abs rhs_no_abs
  let V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j.1 = 0 then 1 else 0
  have hV₀ : V₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext p q; fin_cases p; fin_cases q
    simp [V₀, Matrix.mul_apply]
  have hcorr := (fixedRankBug_modal_correspondence 1 0 0 σa X₀ X₀ hV₀ hV₀
    (0 : Matrix (Fin 3) (Fin 1) ℝ) L 0).2.1
  have hGx : (X₀ᵀ * (0 : Matrix (Fin 3) (Fin 3) ℝ) * X₀)ᵀ = 0 := by simp
  have hsrc : X₀ᵀ *ᵥ (0 : Fin 3 → ℝ) = 0 := by simp
  rw [hGx, hsrc] at hcorr
  refine ⟨hcorr, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  have hlhs : rhs_with_abs 0 0 = -1 := by
    simp [rhs_with_abs, modalBugLStepRhs_apply, Matrix.mul_apply, L, X₀, σa]
  have hrhs : rhs_no_abs 0 0 = 0 := by simp [rhs_no_abs]
  rw [hlhs, hrhs] at h00
  norm_num at h00

/-! ### 2. CFL Bound and Modal Macro-Micro Witnesses (`N = 2, N_x = 3`) -/

/-- Quadrature-independent upper bound `β_N ≤ 2 (N + 1)` from `∑ w_k = 2` and `0 < w_k`. -/
theorem betaN_le_two_mul_succ (N : ℕ) : betaN N ≤ 2 * ((N : ℝ) + 1) := by
  rw [betaN_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hw : glWeight N k ≤ 2 := by
    rw [← sum_glWeight N]
    exact Finset.single_le_sum (fun j _ ↦ (glWeight_pos N j).le) (Finset.mem_univ k)
  exact mul_le_mul_of_nonneg_right hw (by positivity)

/-- Explicit quadrature-independent sufficient condition for `SatisfiesCFL`. -/
theorem satisfiesCFL_of_le {N : ℕ} {c ε σ0 dx dt : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hσ0 : 0 ≤ σ0) (hdx : 0 < dx)
    (hdt : dt ≤ (1 / (10 * c * ((N : ℝ) + 1))) * (2 * ε * dx + σ0 * dx ^ 2)) :
    SatisfiesCFL N c ε σ0 dx dt := by
  rw [satisfiesCFL_def]
  intro k hμ
  have hβ_pos : 0 < betaN N := betaN_pos N
  have hβ_le : betaN N ≤ 2 * ((N : ℝ) + 1) := betaN_le_two_mul_succ N
  have hμ_lt : |glNode N k| < 1 := abs_glNode_lt_one N k
  have hμ_pos : 0 < |glNode N k| := abs_pos.mpr hμ
  have hμ2_lt : glNode N k ^ 2 < 1 := by
    rw [← sq_abs (glNode N k)]; nlinarith [abs_nonneg (glNode N k)]
  have hμ2_pos : 0 < glNode N k ^ 2 := sq_pos_of_ne_zero hμ
  have hpref : 1 / (10 * c * ((N : ℝ) + 1)) ≤ 1 / (5 * c * betaN N) := by
    have h5 : 5 * c * betaN N ≤ 10 * c * ((N : ℝ) + 1) := by
      have : 5 * c * betaN N ≤ 5 * c * (2 * ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hβ_le (by positivity)
      linarith
    exact one_div_le_one_div_of_le (by positivity) h5
  have h1 : 2 * ε * dx ≤ 2 * ε * dx / |glNode N k| :=
    (le_div_iff₀ hμ_pos).mpr (mul_le_of_le_one_right (by positivity) hμ_lt.le)
  have h2 : σ0 * dx ^ 2 ≤ σ0 * dx ^ 2 / glNode N k ^ 2 :=
    (le_div_iff₀ hμ2_pos).mpr (mul_le_of_le_one_right (by positivity) hμ2_lt.le)
  exact hdt.trans (mul_le_mul hpref (add_le_add h1 h2) (by positivity) (by positivity))

/-- Uniform-in-`N` sufficient condition for `SatisfiesCFL` from `betaN_le_four_pi`. -/
theorem satisfiesCFL_of_uniform_bound {N : ℕ} {c ε σ0 dx dt : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hσ0 : 0 ≤ σ0) (hdx : 0 < dx)
    (hdt : dt ≤ (1 / (20 * Real.pi * c)) * (2 * ε * dx + σ0 * dx ^ 2)) :
    SatisfiesCFL N c ε σ0 dx dt := by
  rw [satisfiesCFL_def]
  intro k hμ
  have hβ_pos : 0 < betaN N := betaN_pos N
  have hβ_le : betaN N ≤ 4 * Real.pi := betaN_le_four_pi N
  have hμ_lt : |glNode N k| < 1 := abs_glNode_lt_one N k
  have hμ_pos : 0 < |glNode N k| := abs_pos.mpr hμ
  have hμ2_lt : glNode N k ^ 2 < 1 := by
    rw [← sq_abs (glNode N k)]; nlinarith [abs_nonneg (glNode N k)]
  have hμ2_pos : 0 < glNode N k ^ 2 := sq_pos_of_ne_zero hμ
  have hpref : 1 / (20 * Real.pi * c) ≤ 1 / (5 * c * betaN N) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left hβ_le (by positivity : 0 ≤ 5 * c)]
  have h1 : 2 * ε * dx ≤ 2 * ε * dx / |glNode N k| :=
    (le_div_iff₀ hμ_pos).mpr (mul_le_of_le_one_right (by positivity) hμ_lt.le)
  have h2 : σ0 * dx ^ 2 ≤ σ0 * dx ^ 2 / glNode N k ^ 2 :=
    (le_div_iff₀ hμ2_pos).mpr (mul_le_of_le_one_right (by positivity) hμ2_lt.le)
  exact hdt.trans (mul_le_mul hpref (add_le_add h1 h2) (by positivity) (by positivity))

/-- Non-degenerate `N = 2, N_x = 3` family solving `IsNonlinearModalMacMicStep` for all `ε : ℝ`
with non-uniform absorption `σ = ![1, 2, 1]`, `Ψ = 4 T₀³`, `Δx = 1/3`, `Δt = 1/100`, jointly
satisfying `nonlinearModalMacMic_eq_diffusion_at_zero` and
`tendsto_nonlinearModalMacMic_diffusion_limit`. -/
theorem nonlinearModalMacMic_family_witness :
    let σ : Fin 3 → ℝ := ![1, 2, 1]
    let T₀ : Fin 3 → ℝ := ![1, 2, 0]
    let h₀ : Fin 3 → ℝ := ![1, 0, -1]
    let Ψ : Fin 3 → ℝ := fun i ↦ psiCubic (T₀ i)
    let g₀ : Fin 3 → Fin 2 → ℝ := fun i k ↦ if k.1 = 0 then (i.1 : ℝ) + 1 else 0
    ∃ (T₁ h₁ : ℝ → Fin 3 → ℝ) (g₁ : ℝ → Fin 3 → Fin 2 → ℝ),
      (∀ ε : ℝ, IsNonlinearModalMacMicStep 2 3 1 1 1 ε (1 / 3) (1 / 100) σ σ T₀ h₀
        (T₁ ε) (h₁ ε) Ψ g₀ (g₁ ε)) ∧
      (∀ i : Fin 3, Tendsto (fun ε ↦ (1 + 2 * 1 * Ψ i / 1) * ((T₁ ε i - T₀ i) / (1 / 100)))
        (nhds 0) (nhds ((2 * 1 * 1 / (3 * 1)) *
          (((faceAvg Ψ i / σ i) * (T₀ (i + 1) - T₀ i) -
            (faceAvg Ψ (i - 1) / σ (i - 1)) * (T₀ i - T₀ (i - 1))) / (1 / 3 : ℝ) ^ 2)))) := by
  intro σ T₀ h₀ Ψ g₀
  let dt : ℝ := 1 / 100
  let dx : ℝ := 1 / 3
  let g₁ : ℝ → Fin 3 → Fin 2 → ℝ := fun ε i ↦
    (ε ^ 2 / dt + σ i)⁻¹ •
      ((ε ^ 2 / dt) • g₀ i - ε • advecOp 2 dx g₀ i -
        (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) • momentCouplingVec 2)
  let h₁ : ℝ → Fin 3 → ℝ := fun ε i ↦
    (ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ *
      ((ε ^ 2 / dt) * h₀ i - (1 / 2 : ℝ) * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i))
  let T₁ : ℝ → Fin 3 → ℝ := fun ε i ↦ T₀ i + dt * (2 * σ i * h₁ ε i)
  have hσ_pos : ∀ i : Fin 3, 0 < σ i := fun i ↦ by fin_cases i <;> simp [σ]
  have hΨ_nn : ∀ i : Fin 3, 0 ≤ Ψ i := fun i ↦ by fin_cases i <;> simp [Ψ, T₀]
  have hden_pos : ∀ i : Fin 3, 0 < 1 + 2 * 1 * Ψ i / 1 := fun i ↦ by linarith [hΨ_nn i]
  have hstep : ∀ ε : ℝ, IsNonlinearModalMacMicStep 2 3 1 1 1 ε dx dt σ σ T₀ h₀
      (T₁ ε) (h₁ ε) Ψ g₀ (g₁ ε) := fun ε ↦ by
    rw [isNonlinearModalMacMicStep_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hden : ε ^ 2 / dt + σ i * (1 + 2 * Ψ i) ≠ 0 := by
        have : 0 < σ i * (1 + 2 * Ψ i) := mul_pos (hσ_pos i) (by linarith [hΨ_nn i])
        have : 0 ≤ ε ^ 2 / dt := div_nonneg (sq_nonneg _) (by norm_num [dt])
        linarith
      dsimp only [h₁]
      have hid : (ε ^ 2 / 1) * (((ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ *
          (ε ^ 2 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i)) -
          h₀ i) / dt) + 1 * (2 / 1) * σ i * Ψ i *
          ((ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ *
          (ε ^ 2 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i))) +
          1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i) +
          σ i * ((ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ *
          (ε ^ 2 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i))) = 0 := by
        rw [show (ε ^ 2 / 1) * (((ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ *
            (ε ^ 2 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i)) -
            h₀ i) / dt) + 1 * (2 / 1) * σ i * Ψ i *
            ((ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ *
            (ε ^ 2 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i))) +
            1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i) +
            σ i * ((ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ *
            (ε ^ 2 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i))) =
            ((ε ^ 2 / dt + σ i * (1 + 2 * Ψ i)) * (ε ^ 2 / dt + σ i * (1 + 2 * Ψ i))⁻¹ - 1) *
              (ε ^ 2 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx (g₁ ε) i)) by ring,
          mul_inv_cancel₀ hden, sub_self, zero_mul]
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left hid
    · have hden : ε ^ 2 / dt + σ i ≠ 0 := by
        have : 0 ≤ ε ^ 2 / dt := div_nonneg (sq_nonneg _) (by norm_num [dt])
        linarith [hσ_pos i]
      ext k
      simp only [g₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, div_one]
      have hid : (ε ^ 2 / 1) * (dt⁻¹ * ((ε ^ 2 / dt + σ i)⁻¹ * (ε ^ 2 / dt * g₀ i k -
          ε * advecOp 2 dx g₀ i k - (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) *
          momentCouplingVec 2 k) - g₀ i k)) + ε * advecOp 2 dx g₀ i k +
          (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) *
          momentCouplingVec 2 k + σ i * ((ε ^ 2 / dt + σ i)⁻¹ * (ε ^ 2 / dt * g₀ i k -
          ε * advecOp 2 dx g₀ i k - (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) *
          momentCouplingVec 2 k)) = 0 := by
        rw [show (ε ^ 2 / 1) * (dt⁻¹ * ((ε ^ 2 / dt + σ i)⁻¹ * (ε ^ 2 / dt * g₀ i k -
            ε * advecOp 2 dx g₀ i k -
            (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) *
            momentCouplingVec 2 k) - g₀ i k)) + ε * advecOp 2 dx g₀ i k +
            (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) *
            momentCouplingVec 2 k + σ i * ((ε ^ 2 / dt + σ i)⁻¹ * (ε ^ 2 / dt * g₀ i k -
            ε * advecOp 2 dx g₀ i k -
            (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) *
            momentCouplingVec 2 k)) = ((ε ^ 2 / dt + σ i) * (ε ^ 2 / dt + σ i)⁻¹ - 1) *
              (ε ^ 2 / dt * g₀ i k - ε * advecOp 2 dx g₀ i k -
                (faceAvg Ψ i * deltaZero dx T₀ i + ε ^ 2 * deltaZero dx h₀ i) *
                momentCouplingVec 2 k) by ring,
          mul_inv_cancel₀ hden, sub_self, zero_mul]
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left (by simpa using hid)
    · dsimp only [T₁]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num [dt]), div_one]
  exact ⟨T₁, h₁, g₁, hstep, tendsto_nonlinearModalMacMic_diffusion_limit one_pos one_pos
    (by norm_num [dx]) (by norm_num [dt]) hσ_pos hσ_pos hden_pos (Eventually.of_forall hstep)⟩

/-- Non-degenerate `ε = 1, N = 2, N_x = 3` joint witness for `IsLinearModalMacMicStep` and
`SatisfiesCFL` (`Δx = 1/3, Δt = 1/100, σ₀ = 1, σ = ![1, 2, 1]`), verifying
`linearModalMacMic_energy_stable` and `linearModalMacMic_global_mass_conservation`. -/
theorem linearModalMacMic_joint_witness :
    let σ : Fin 3 → ℝ := ![1, 2, 1]
    let T₀ : Fin 3 → ℝ := ![1, 2, 0]
    let h₀ : Fin 3 → ℝ := ![1, 0, -1]
    let g₀ : Fin 3 → Fin 2 → ℝ := fun i k ↦ if k.1 = 0 then (i.1 : ℝ) + 1 else 0
    ∃ (T₁ h₁ : Fin 3 → ℝ) (g₁ : Fin 3 → Fin 2 → ℝ),
      SatisfiesCFL 2 1 1 1 (1 / 3) (1 / 100) ∧
      IsLinearModalMacMicStep 2 3 1 1 1 1 (1 / 3) (1 / 100) σ σ T₀ h₀ T₁ h₁ g₀ g₁ ∧
      modalEnergy 2 3 1 1 1 1 (1 / 3) T₁ h₁ g₁ ≤ modalEnergy 2 3 1 1 1 1 (1 / 3) T₀ h₀ g₀ ∧
      totalDiscreteMass 1 1 (1 / 3) (scalarFluxGrid 1 1 1 T₁ h₁) T₁ =
        totalDiscreteMass 1 1 (1 / 3) (scalarFluxGrid 1 1 1 T₀ h₀) T₀ := by
  intro σ T₀ h₀ g₀
  have hcfl : SatisfiesCFL 2 1 1 1 (1 / 3) (1 / 100) :=
    satisfiesCFL_of_le one_pos zero_le_one zero_le_one (by norm_num) (by norm_num)
  let dt : ℝ := 1 / 100; let dx : ℝ := 1 / 3
  let g₁ : Fin 3 → Fin 2 → ℝ := fun i ↦
    (1 / dt + σ i)⁻¹ • ((1 / dt) • g₀ i - advecOp 2 dx g₀ i -
      deltaZero dx (fun j ↦ T₀ j + h₀ j) i • momentCouplingVec 2)
  let h₁ : Fin 3 → ℝ := fun i ↦
    (1 / dt + 3 * σ i)⁻¹ *
      ((1 / dt) * h₀ i - (1 / 2 : ℝ) * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i))
  let T₁ : Fin 3 → ℝ := fun i ↦ T₀ i + dt * (2 * σ i * h₁ i)
  have hσ1 : ∀ i : Fin 3, (1 : ℝ) ≤ σ i := fun i ↦ by fin_cases i <;> simp [σ]
  have hstep : IsLinearModalMacMicStep 2 3 1 1 1 1 dx dt σ σ T₀ h₀ T₁ h₁ g₀ g₁ := by
    rw [isLinearModalMacMicStep_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hden : 1 / dt + 3 * σ i ≠ 0 := by
        linarith [hσ1 i, show (0 : ℝ) < 1 / dt by norm_num [dt]]
      dsimp only [h₁]
      have hid : (1 ^ 2 / 1) * (((1 / dt + 3 * σ i)⁻¹ *
          (1 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i)) - h₀ i) / dt) +
          1 * (2 / 1) * σ i * ((1 / dt + 3 * σ i)⁻¹ *
          (1 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i))) +
          1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i) +
          σ i * ((1 / dt + 3 * σ i)⁻¹ *
          (1 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i))) = 0 := by
        rw [show (1 ^ 2 / 1) * (((1 / dt + 3 * σ i)⁻¹ *
            (1 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i)) - h₀ i) / dt) +
            1 * (2 / 1) * σ i * ((1 / dt + 3 * σ i)⁻¹ *
            (1 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i))) +
            1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i) +
            σ i * ((1 / dt + 3 * σ i)⁻¹ *
            (1 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i))) =
            ((1 / dt + 3 * σ i) * (1 / dt + 3 * σ i)⁻¹ - 1) *
              (1 / dt * h₀ i - 1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero dx g₁ i)) by ring,
          mul_inv_cancel₀ hden, sub_self, zero_mul]
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left hid
    · have hden : 1 / dt + σ i ≠ 0 := by linarith [hσ1 i, show (0 : ℝ) < 1 / dt by norm_num [dt]]
      ext k
      simp only [g₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, div_one,
        one_pow, one_smul]
      have hid : 1 * (dt⁻¹ * ((1 / dt + σ i)⁻¹ * (1 / dt * g₀ i k - advecOp 2 dx g₀ i k -
          deltaZero dx (fun j ↦ T₀ j + h₀ j) i * momentCouplingVec 2 k) - g₀ i k)) +
          advecOp 2 dx g₀ i k + deltaZero dx (fun j ↦ T₀ j + h₀ j) i *
          momentCouplingVec 2 k + σ i * ((1 / dt + σ i)⁻¹ * (1 / dt * g₀ i k -
          advecOp 2 dx g₀ i k - deltaZero dx (fun j ↦ T₀ j + h₀ j) i *
          momentCouplingVec 2 k)) = 0 := by
        rw [show 1 * (dt⁻¹ * ((1 / dt + σ i)⁻¹ * (1 / dt * g₀ i k - advecOp 2 dx g₀ i k -
            deltaZero dx (fun j ↦ T₀ j + h₀ j) i * momentCouplingVec 2 k) - g₀ i k)) +
            advecOp 2 dx g₀ i k + deltaZero dx (fun j ↦ T₀ j + h₀ j) i *
            momentCouplingVec 2 k + σ i * ((1 / dt + σ i)⁻¹ * (1 / dt * g₀ i k -
            advecOp 2 dx g₀ i k - deltaZero dx (fun j ↦ T₀ j + h₀ j) i *
            momentCouplingVec 2 k)) = ((1 / dt + σ i) * (1 / dt + σ i)⁻¹ - 1) *
              (1 / dt * g₀ i k - advecOp 2 dx g₀ i k -
                deltaZero dx (fun j ↦ T₀ j + h₀ j) i * momentCouplingVec 2 k) by ring,
          mul_inv_cancel₀ hden, sub_self, zero_mul]
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left (by simpa using hid)
    · dsimp only [T₁]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num [dt]), div_one]
  exact ⟨T₁, h₁, g₁, hcfl, hstep,
    linearModalMacMic_energy_stable zero_le_one one_pos one_pos zero_le_one (by norm_num [dx])
      (by norm_num [dt]) zero_le_one hcfl hσ1 hσ1 hstep,
    linearModalMacMic_global_mass_conservation one_ne_zero one_ne_zero (by norm_num [dt]) hstep⟩

/-! ### 3. Fixed-Rank BUG Witnesses (`N = 2, N_x = 3, r = 2`) -/

private noncomputable def frWitnessX0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private lemma frWitnessX0_isOrthonormalCols : frWitnessX0.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext p q; fin_cases p <;> fin_cases q <;>
    simp [frWitnessX0, Matrix.mul_apply, Fin.sum_univ_three]

private lemma exists_fixedRankBug_r2_step (ε : ℝ) (Ψ : Fin 3 → ℝ)
    (hΨ : ∀ i : Fin 3, 0 < 1 + 2 * Ψ i) :
    let σac : Fin 3 → ℝ := ![1, 2, 1]
    let σaf : Fin 3 → ℝ := fun _ ↦ 1
    let T₀ : Fin 3 → ℝ := ![1, 2, 0]
    let h₀ : Fin 3 → ℝ := ![1, 0, -1]
    let X₀ := frWitnessX0
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (T₁ h₁ : Fin 3 → ℝ) (X₁ : Matrix (Fin 3) (Fin 2) ℝ) (V₁ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (K₁ : Matrix (Fin 3) (Fin 2) ℝ) (L₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (S_K S_L : Matrix (Fin 2) (Fin 2) ℝ),
      K₁ = X₁ * S_K ∧ L₁ = V₁ * S_Lᵀ ∧
      IsFixedRankBUGStep 2 3 2 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀ T₁ h₁ Ψ
        X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁ := by
  intro σac σaf T₀ h₀ X₀ V₀ S₀
  let dx : ℝ := 1 / 3; let dt : ℝ := 1 / 100
  let α : ℝ := ε ^ 2 / dt
  have hα1 : α + 1 ≠ 0 := by positivity
  let K₀ := X₀ * S₀; let L₀ := V₀ * S₀ᵀ
  let f : Fin 3 → ℝ := fun i ↦
    faceAvg Ψ i * deltaZero dx (fun j ↦ 1 * 1 * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i
  let K₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i ↦ (α + 1)⁻¹ •
    (α • K₀ i - ε • fixedRankBugAdvecK 2 3 2 dx V₀ K₀ i - f i • (V₀ᵀ *ᵥ momentCouplingVec 2))
  let L₁ : Matrix (Fin 2) (Fin 2) ℝ := (α + 1)⁻¹ • (α • L₀ -
    ε • fixedRankBugAdvecL 2 3 2 dx X₀ L₀ - Matrix.vecMulVec (momentCouplingVec 2) (X₀ᵀ *ᵥ f))
  obtain ⟨X₁, S_K, hX₁_u, -, -, hQR_K, -⟩ :=
    Matrix.exists_thin_qr_factorization (by omega : 2 ≤ 3) K₁
  obtain ⟨V₁, R_L, hV₁_u, -, -, hQR_L, -⟩ :=
    Matrix.exists_thin_qr_factorization (by omega : 2 ≤ 2) L₁
  let S_L : Matrix (Fin 2) (Fin 2) ℝ := R_Lᵀ
  have hX₁ : X₁.IsOrthonormalCols := (isUnitaryCols_iff_isOrthonormalCols X₁).mp hX₁_u
  have hV₁ : V₁.IsOrthonormalCols := (isUnitaryCols_iff_isOrthonormalCols V₁).mp hV₁_u
  have hL₁ : L₁ = V₁ * S_Lᵀ := by simpa [S_L] using hQR_L
  let SInit := fixedRankBugSInit X₀ X₁ S₀ V₀ V₁
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (α + 1)⁻¹ • (α • SInit -
    ε • fixedRankBugAdvecS 2 3 2 dx X₁ V₁ SInit -
    Matrix.vecMulVec (X₁ᵀ *ᵥ f) (V₁ᵀ *ᵥ momentCouplingVec 2))
  let h₁ : Fin 3 → ℝ := fun i ↦ (α + σac i * (1 + 2 * Ψ i))⁻¹ *
    (α * h₀ i - (1 / 2 : ℝ) * (momentCouplingVec 2 ⬝ᵥ diffZero dx (lowRankGridMicro X₁ S₁ V₁) i))
  let T₁ : Fin 3 → ℝ := fun i ↦ T₀ i + dt * (2 * σac i * h₁ i)
  have hG0 : X₀ᵀ * Matrix.diagonal σaf * X₀ = 1 := by
    rw [show Matrix.diagonal σaf = (1 : Matrix (Fin 3) (Fin 3) ℝ) from by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, σaf], Matrix.mul_one,
      Matrix.isOrthonormalCols_iff.mp frWitnessX0_isOrthonormalCols]
  have hG1 : X₁ᵀ * Matrix.diagonal σaf * X₁ = 1 := by
    rw [show Matrix.diagonal σaf = (1 : Matrix (Fin 3) (Fin 3) ℝ) from by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, σaf], Matrix.mul_one,
      Matrix.isOrthonormalCols_iff.mp hX₁]
  refine ⟨T₁, h₁, X₁, V₁, S₁, K₁, L₁, S_K, S_L, hQR_K, hL₁,
    (isFixedRankBUGStep_def 2 3 2 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀ T₁ h₁ Ψ
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁).mpr
      ⟨frWitnessX0_isOrthonormalCols, (Matrix.isOrthonormalCols_iff.mpr (by simp [V₀])),
        hX₁, hV₁, ⟨S_K, hQR_K⟩, ⟨S_L, hL₁⟩, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · ext q
    have hid : (ε ^ 2 / 1) • ((1 / 100 : ℝ)⁻¹ • (K₁ i q - K₀ i q)) +
        ε • fixedRankBugAdvecK 2 3 2 (1 / 3) V₀ K₀ i q +
        (faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ T₀ j) i +
          ε ^ 2 * deltaZero (1 / 3) h₀ i) • (V₀ᵀ *ᵥ momentCouplingVec 2) q +
        σaf i • K₁ i q = 0 := by
      simp only [K₁, dx, f, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        div_one, σaf, one_mul]
      rw [show (ε ^ 2 * ((1 / 100 : ℝ)⁻¹ * ((α + 1)⁻¹ * (α * K₀ i q -
          ε * fixedRankBugAdvecK 2 3 2 (1 / 3) V₀ K₀ i q -
          (faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ T₀ j) i +
            ε ^ 2 * deltaZero (1 / 3) h₀ i) * (V₀ᵀ *ᵥ momentCouplingVec 2) q) - K₀ i q)) +
          ε * fixedRankBugAdvecK 2 3 2 (1 / 3) V₀ K₀ i q +
          (faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ T₀ j) i +
            ε ^ 2 * deltaZero (1 / 3) h₀ i) * (V₀ᵀ *ᵥ momentCouplingVec 2) q +
          (α + 1)⁻¹ * (α * K₀ i q - ε * fixedRankBugAdvecK 2 3 2 (1 / 3) V₀ K₀ i q -
            (faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ T₀ j) i +
              ε ^ 2 * deltaZero (1 / 3) h₀ i) * (V₀ᵀ *ᵥ momentCouplingVec 2) q)) =
          ((α + 1) * (α + 1)⁻¹ - 1) *
          (α * K₀ i q - ε * fixedRankBugAdvecK 2 3 2 (1 / 3) V₀ K₀ i q -
            (faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ T₀ j) i +
              ε ^ 2 * deltaZero (1 / 3) h₀ i) * (V₀ᵀ *ᵥ momentCouplingVec 2) q)
          by dsimp only [α, dt]; ring,
        mul_inv_cancel₀ hα1, sub_self, zero_mul]
    have hT0 : (fun j ↦ (1 : ℝ) * 1 * T₀ j) = fun j ↦ T₀ j := funext fun j ↦ by ring
    rw [hT0]
    simp only [Pi.smul_apply, neg_smul]
    exact eq_neg_of_add_eq_zero_left hid
  · rw [hG0, Matrix.mul_one]
    ext k q
    simp only [L₁, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      div_one]
    change (ε ^ 2 * (dt⁻¹ * ((α + 1)⁻¹ * (α * L₀ k q - ε * fixedRankBugAdvecL 2 3 2 dx X₀ L₀ k q -
      momentCouplingVec 2 k * (X₀ᵀ *ᵥ f) q) - L₀ k q))) = _
    dsimp only [α, dx, dt, f]
    have hdt0 : (1 / 100 : ℝ) ≠ 0 := by norm_num
    field_simp [show (ε ^ 2 / (1 / 100) + 1) ≠ 0 by positivity, hdt0]
    ring
  · rw [hG1, Matrix.one_mul]
    ext p q
    simp only [S₁, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      div_one]
    change (ε ^ 2 * (dt⁻¹ * ((α + 1)⁻¹ * (α * SInit p q -
      ε * fixedRankBugAdvecS 2 3 2 dx X₁ V₁ SInit p q -
      (X₁ᵀ *ᵥ f) p * (V₁ᵀ *ᵥ momentCouplingVec 2) q) - SInit p q))) = _
    dsimp only [SInit, α, dx, dt, f]
    have hdt0 : (1 / 100 : ℝ) ≠ 0 := by norm_num
    field_simp [show (ε ^ 2 / (1 / 100) + 1) ≠ 0 by positivity, hdt0]
    ring
  · have hσ_pos : 0 < σac i := by fin_cases i <;> simp [σac]
    have hden : α + σac i * (1 + 2 * Ψ i) ≠ 0 := by
      have : 0 ≤ α := div_nonneg (sq_nonneg _) (by norm_num [dt])
      have : 0 < σac i * (1 + 2 * Ψ i) := mul_pos hσ_pos (hΨ i)
      linarith
    have hid : (ε ^ 2 / 1) * ((h₁ i - h₀ i) / (1 / 100)) + 1 * (2 / 1) * σac i * Ψ i * h₁ i +
        1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero (1 / 3) (lowRankGridMicro X₁ S₁ V₁) i) +
        σac i * h₁ i = 0 := by
      dsimp only [h₁, dx, dt]
      rw [show (ε ^ 2 / 1) * (((α + σac i * (1 + 2 * Ψ i))⁻¹ * (α * h₀ i - 1 / 2 *
          (momentCouplingVec 2 ⬝ᵥ diffZero (1 / 3) (lowRankGridMicro X₁ S₁ V₁) i)) - h₀ i) /
          (1 / 100)) +
          1 * (2 / 1) * σac i * Ψ i * ((α + σac i * (1 + 2 * Ψ i))⁻¹ * (α * h₀ i - 1 / 2 *
          (momentCouplingVec 2 ⬝ᵥ diffZero (1 / 3) (lowRankGridMicro X₁ S₁ V₁) i))) +
          1 / 2 * (momentCouplingVec 2 ⬝ᵥ diffZero (1 / 3) (lowRankGridMicro X₁ S₁ V₁) i) +
          σac i * ((α + σac i * (1 + 2 * Ψ i))⁻¹ * (α * h₀ i - 1 / 2 *
          (momentCouplingVec 2 ⬝ᵥ diffZero (1 / 3) (lowRankGridMicro X₁ S₁ V₁) i))) =
          ((α + σac i * (1 + 2 * Ψ i)) * (α + σac i * (1 + 2 * Ψ i))⁻¹ - 1) *
            (α * h₀ i - 1 / 2 *
              (momentCouplingVec 2 ⬝ᵥ diffZero (1 / 3) (lowRankGridMicro X₁ S₁ V₁) i))
          by dsimp only [α, dt]; ring, mul_inv_cancel₀ hden, sub_self, zero_mul]
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hid
  · dsimp only [T₁, dt]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num), div_one]

/-- Non-degenerate rank `r = 2`, `ε = 1`, `N = 2, N_x = 3` witness for `IsFixedRankBUGStep`
jointly satisfying `SatisfiesCFL`, `fixedRankBug_linear_energy_stable`,
`fixedRankBug_local_mass_conservation`, and `fixedRankBug_global_mass_conservation`. -/
theorem fixedRankBug_r2_kinetic_energy_mass_witness :
    let σac : Fin 3 → ℝ := ![1, 2, 1]
    let σaf : Fin 3 → ℝ := fun _ ↦ 1
    let T₀ : Fin 3 → ℝ := ![1, 2, 0]
    let h₀ : Fin 3 → ℝ := ![1, 0, -1]
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (T₁ h₁ : Fin 3 → ℝ) (X₁ : Matrix (Fin 3) (Fin 2) ℝ) (V₁ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (K₁ : Matrix (Fin 3) (Fin 2) ℝ) (L₁ : Matrix (Fin 2) (Fin 2) ℝ),
      SatisfiesCFL 2 1 1 1 (1 / 3) (1 / 100) ∧
      IsFixedRankBUGStep 2 3 2 1 1 1 1 (1 / 3) (1 / 100) σac σaf T₀ h₀ T₁ h₁ (fun _ ↦ 1)
        X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁ ∧
      modalEnergy 2 3 1 1 1 1 (1 / 3) T₁ h₁ (lowRankGridMicro X₁ S₁ V₁) ≤
        modalEnergy 2 3 1 1 1 1 (1 / 3) T₀ h₀ (lowRankGridMicro X₀ S₀ V₀) ∧
      totalDiscreteMass 1 1 (1 / 3) (scalarFluxGrid 1 1 1 T₁ h₁) T₁ =
        totalDiscreteMass 1 1 (1 / 3) (scalarFluxGrid 1 1 1 T₀ h₀) T₀ := by
  obtain ⟨T₁, h₁, X₁, V₁, S₁, K₁, L₁, _, _, -, -, hstep⟩ :=
    exists_fixedRankBug_r2_step 1 (fun _ ↦ 1) fun _ ↦ by norm_num
  have hcfl : SatisfiesCFL 2 1 1 1 (1 / 3) (1 / 100) :=
    satisfiesCFL_of_le one_pos zero_le_one zero_le_one (by norm_num) (by norm_num)
  have hσac : ∀ i : Fin 3, (1 : ℝ) ≤ (![1, 2, 1] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp
  exact ⟨T₁, h₁, X₁, V₁, S₁, K₁, L₁, hcfl, hstep,
    fixedRankBug_linear_energy_stable zero_le_one one_pos one_pos zero_le_one (by norm_num)
      (by norm_num) zero_le_one hcfl hσac (fun _ ↦ le_rfl) hstep,
    fixedRankBug_global_mass_conservation one_ne_zero one_ne_zero (by norm_num) hstep⟩

/-- Non-degenerate rank `r = 2`, `ε = 0` fixed-rank BUG witness jointly satisfying
`IsFixedRankBUGStep` and `fixedRankBug_SL_invertible_impossible_of_two_le_rank`. -/
theorem fixedRankBug_r2_singular_LStep_witness :
    let σac : Fin 3 → ℝ := ![1, 2, 1]
    let σaf : Fin 3 → ℝ := fun _ ↦ 1
    let T₀ : Fin 3 → ℝ := ![1, 2, 0]
    let h₀ : Fin 3 → ℝ := ![1, 0, -1]
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (T₁ h₁ : Fin 3 → ℝ) (X₁ : Matrix (Fin 3) (Fin 2) ℝ) (V₁ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (K₁ : Matrix (Fin 3) (Fin 2) ℝ) (L₁ S_L : Matrix (Fin 2) (Fin 2) ℝ),
      L₁ = V₁ * S_Lᵀ ∧
      IsFixedRankBUGStep 2 3 2 1 1 1 0 (1 / 3) (1 / 100) σac σaf T₀ h₀ T₁ h₁ (fun _ ↦ 1)
        X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁ ∧
      (L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)).rank ≤ 1 ∧
      ¬ IsUnit (S_Lᵀ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) := by
  obtain ⟨T₁, h₁, X₁, V₁, S₁, K₁, L₁, _, S_L, -, hL₁, hstep⟩ :=
    exists_fixedRankBug_r2_step 0 (fun _ ↦ 1) fun _ ↦ by norm_num
  have ⟨hr, hnu⟩ :=
    fixedRankBug_SL_invertible_impossible_of_two_le_rank (by omega : 2 ≤ 2) hL₁ hstep
  exact ⟨T₁, h₁, X₁, V₁, S₁, K₁, L₁, S_L, hL₁, hstep, hr, hnu⟩

/-- Non-degenerate rank `r = 2`, `N = 2, N_x = 3` family for `IsFixedRankBUGStep` with `Ψ = 4 T₀³`,
jointly inhabiting every hypothesis of `tendsto_fixedRankBug_diffusion_limit` (`theorem:APBUG`)
for any `r ≥ 1` without requiring invertibility of `S_Lᵀ (X₀ᵀ diag(σaf) X₀)`. -/
theorem fixedRankBug_r2_tendsto_witness :
    let σac : Fin 3 → ℝ := ![1, 2, 1]
    let σaf : Fin 3 → ℝ := fun _ ↦ 1
    let T₀ : Fin 3 → ℝ := ![1, 2, 0]
    let h₀ : Fin 3 → ℝ := ![1, 0, -1]
    let Ψ : Fin 3 → ℝ := fun i ↦ psiCubic (T₀ i)
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (T₁ h₁ : ℝ → Fin 3 → ℝ) (X₁ : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
      (V₁ S₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (K₁ : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
      (L₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ε : ℝ, IsFixedRankBUGStep 2 3 2 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀
        (T₁ ε) (h₁ ε) Ψ X₀ (X₁ ε) V₀ (V₁ ε) S₀ (S₁ ε) (K₁ ε) (L₁ ε)) ∧
      V₀ᵀ *ᵥ momentCouplingVec 2 ≠ 0 ∧
      X₀ᵀ *ᵥ (fun i ↦ faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ 1 * 1 * T₀ j) i) ≠ 0 ∧
      (∀ i : Fin 3, Tendsto (fun ε ↦ (1 + 2 * 1 * Ψ i / 1) * ((T₁ ε i - T₀ i) / (1 / 100)))
        (nhds 0) (nhds ((2 * 1 * 1 / (3 * 1)) *
          (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
            (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / (1 / 3 : ℝ) ^ 2)))) := by
  classical
  intro σac σaf T₀ h₀ Ψ X₀ V₀ S₀
  have hΨ_pos : ∀ i : Fin 3, 0 < 1 + 2 * Ψ i := fun i ↦ by fin_cases i <;> simp [Ψ, T₀] <;> norm_num
  have hex : ∀ ε : ℝ, ∃ p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 2) ℝ ×
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ ×
      Matrix (Fin 2) (Fin 2) ℝ,
      IsFixedRankBUGStep 2 3 2 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀
        p.1 p.2.1 Ψ X₀ p.2.2.1 V₀ p.2.2.2.1 S₀ p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 :=
    fun ε ↦ by
    obtain ⟨T₁, h₁, X₁, V₁, S₁, K₁, L₁, _, _, -, -, hs⟩ := exists_fixedRankBug_r2_step ε Ψ hΨ_pos
    exact ⟨⟨T₁, h₁, X₁, V₁, S₁, K₁, L₁⟩, hs⟩
  let f : ℝ → _ := fun ε ↦ Classical.choose (hex ε)
  have hstep : ∀ ε : ℝ, IsFixedRankBUGStep 2 3 2 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀
      (f ε).1 (f ε).2.1 Ψ X₀ (f ε).2.2.1 V₀ (f ε).2.2.2.1 S₀ (f ε).2.2.2.2.1
      (f ε).2.2.2.2.2.1 (f ε).2.2.2.2.2.2 := fun ε ↦ Classical.choose_spec (hex ε)
  have hV₀b : V₀ᵀ *ᵥ momentCouplingVec 2 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [V₀, Matrix.transpose_one, Matrix.one_mulVec, momentCouplingVec_apply,
      Fin.val_zero, ↓reduceIte, Pi.zero_apply] at h0
    exact legendreNorm_ne_zero 1 h0
  have hX₀f : X₀ᵀ *ᵥ (fun i ↦ faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ 1 * 1 * T₀ j) i) ≠ 0 :=
    fun h ↦ by
    have h0 := congrFun h 0
    simp only [X₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_three, faceAvg_apply, deltaZero_apply, smul_eq_mul,
      Ψ, T₀, Pi.zero_apply] at h0
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    simp only [h01, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, psiCubic_apply] at h0
    norm_num at h0
  have hσac : ∀ i : Fin 3, (1 : ℝ) ≤ σac i := fun i ↦ by fin_cases i <;> simp [σac]
  have hden : ∀ i : Fin 3, 0 < 1 + 2 * 1 * Ψ i / 1 := fun i ↦ by simpa using hΨ_pos i
  exact ⟨fun ε ↦ (f ε).1, fun ε ↦ (f ε).2.1, fun ε ↦ (f ε).2.2.1, fun ε ↦ (f ε).2.2.2.1,
    fun ε ↦ (f ε).2.2.2.2.1, fun ε ↦ (f ε).2.2.2.2.2.1, fun ε ↦ (f ε).2.2.2.2.2.2,
    hstep, hV₀b, hX₀f, tendsto_fixedRankBug_diffusion_limit one_pos one_pos (by norm_num)
      (by norm_num) one_pos hσac (fun _ ↦ le_rfl) hden hV₀b hX₀f (Eventually.of_forall hstep)⟩

/-! ### 4. Modified Augmented BUG Witnesses and Section 4.2 Errata Counterexamples -/

private lemma exists_augmentedBug_r1_step (ε : ℝ) (Ψ : Fin 4 → ℝ)
    (hΨ : ∀ i : Fin 4, 0 < 1 + 2 * Ψ i) :
    let σac : Fin 4 → ℝ := ![1, 2, 1, 3]
    let σaf : Fin 4 → ℝ := ![1, 2, 1, 3]
    let T₀ : Fin 4 → ℝ := ![1, 2, 0, 1]
    let h₀ : Fin 4 → ℝ := ![1, 0, -1, 2]
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 1 then 1 else 0
    let V₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 2 then 1 else 0
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ (T₁ h₁ : Fin 4 → ℝ) (K₁ : Matrix (Fin 4) (Fin 1) ℝ) (L₁ : Matrix (Fin 4) (Fin 1) ℝ)
      (Xhat : Matrix (Fin 4) (Fin 3) ℝ) (Vhat : Matrix (Fin 4) (Fin 3) ℝ)
      (Shat₁ : Matrix (Fin 3) (Fin 3) ℝ) (T_trunc : AugmentedBUGTruncation 4 4 1 1),
      IsAugmentedBUGStep 4 4 1 1 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀ T₁ h₁ Ψ
        X₀ S₀ V₀ K₁ L₁ Xhat Vhat Shat₁ T_trunc := by
  intro σac σaf T₀ h₀ X₀ V₀ S₀
  let dx : ℝ := 1 / 3; let dt : ℝ := 1 / 100; let α : ℝ := ε ^ 2 / dt
  let K₀ := X₀ * S₀; let L₀ := V₀ * S₀ᵀ; let b := momentCouplingVec 4
  let f : Fin 4 → ℝ := fun i ↦
    faceAvg Ψ i * deltaZero dx (fun j ↦ 1 * 1 * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i
  let u_ap : Fin 4 → ℝ := fun i ↦
    (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ 1 * 1 * T₀ j) i
  have hσaf_pos : ∀ i : Fin 4, 0 < σaf i := fun i ↦ by fin_cases i <;> simp [σaf]
  have hσaf_ge : ∀ i : Fin 4, (1 : ℝ) ≤ σaf i := fun i ↦ by fin_cases i <;> simp [σaf]
  let K₁ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i q ↦ (α + σaf i)⁻¹ *
    (α * K₀ i q - ε * fixedRankBugAdvecK 4 4 1 dx V₀ K₀ i q - f i * (V₀ᵀ *ᵥ b) q)
  let L₁ : Matrix (Fin 4) (Fin 1) ℝ := (α + 2)⁻¹ • (α • L₀ -
    ε • fixedRankBugAdvecL 4 4 1 dx X₀ L₀ - Matrix.vecMulVec b (X₀ᵀ *ᵥ f))
  obtain ⟨Xhat, hXhat, hu_ap, hXK, hXX⟩ :=
    exists_spatial_augmented_basis_qr (by omega : 1 + 2 * 1 ≤ 4) u_ap K₁ X₀
  have hb_ne : b ≠ 0 := fun h ↦
    legendreNorm_ne_zero 1 (by simpa [b, momentCouplingVec_apply] using congrFun h 0)
  obtain ⟨Vhat, hVhat, hVb, hVL, hVV, -, horth⟩ :=
    exists_angular_augmented_basis_qr (by omega : 1 + 2 * 1 ≤ 4) hb_ne L₁ V₀
  let SInit := augmentedBugSInit X₀ V₀ S₀ Xhat Vhat
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + Xhatᵀ * Matrix.diagonal σaf * Xhat
  have hG_unit : IsUnit G :=
    isUnit_gram_add_smul_one hXhat one_pos hσaf_ge (div_nonneg (sq_nonneg _) (by norm_num [dt]))
  let rhsS : Matrix (Fin 3) (Fin 3) ℝ := α • SInit -
    ε • augmentedBugAdvecS dx Xhat Vhat SInit - Matrix.vecMulVec (Xhatᵀ *ᵥ f) (Vhatᵀ *ᵥ b)
  let Shat₁ : Matrix (Fin 3) (Fin 3) ℝ := G⁻¹ * rhsS
  have hGS : G * Shat₁ = rhsS := by
    dsimp only [Shat₁]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG_unit),
      Matrix.one_mul]
  obtain ⟨T_trunc, hTX, hTV, hTS⟩ := exists_augmentedBUG_truncation hXhat hVhat Shat₁
    (by omega : 2 * 1 ≤ 4) (by omega : 1 ≤ 1) (by omega : 1 ≤ 2 * 1) (by omega : 1 + 1 ≤ 4)
  let h₁ : Fin 4 → ℝ := fun i ↦ (α + σac i * (1 + 2 * Ψ i))⁻¹ * (α * h₀ i - (1 / 2 : ℝ) *
    (b ⬝ᵥ diffZero dx (augmentedBugGridMicro T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i))
  let T₁ : Fin 4 → ℝ := fun i ↦ T₀ i + dt * (2 * σac i * h₁ i)
  have hX₀ : X₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext p q; fin_cases p; fin_cases q
    simp [X₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hV₀ : V₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext p q; fin_cases p; fin_cases q
    simp [V₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hdt0 : (1 / 100 : ℝ) ≠ 0 := by norm_num
  refine ⟨T₁, h₁, K₁, L₁, Xhat, Vhat, Shat₁, T_trunc, (isAugmentedBUGStep_def ..).mpr ⟨⟨hX₀, hV₀,
      hXhat, hVhat, fun i ↦ ?_, ?_, hXX, hXK, hu_ap, hVV, hVL, hVb, horth⟩,
    ?_, ⟨hTX, hTV, hTS⟩, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hdenK : ε ^ 2 * 100 + σaf i ≠ 0 := by have := hσaf_pos i; positivity
    ext q
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, K₁, Matrix.of_apply]
    dsimp only [K₀, α, dx, dt, f, b]
    simp only [one_mul]
    field_simp [hdenK, hdt0]; ring
  · have hXσX : X₀ᵀ * Matrix.diagonal σaf * X₀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext p q; fin_cases p; fin_cases q; simp [X₀, σaf, Matrix.mul_apply, Fin.sum_univ_four]
    have hdenL : α + 2 ≠ 0 := by dsimp only [α, dt]; positivity
    rw [hXσX, Matrix.mul_smul, Matrix.mul_one]
    ext k q
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, L₁]
    dsimp only [L₀, α, dt, f, b] at hdenL ⊢
    field_simp [hdenL, hdt0]; ring
  · have hGS' := hGS
    rw [show G = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + Xhatᵀ * Matrix.diagonal σaf * Xhat from rfl,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hGS'
    have hαeq : ε ^ 2 / (1 * dt) = α := by dsimp only [α, dt]; ring
    rw [hαeq, smul_sub]
    ext p q
    have hpq := congrFun (congrFun hGS' p) q
    simp only [rhsS, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul] at hpq ⊢
    dsimp only [SInit, f, b, dx] at hpq ⊢; linarith
  · have hσ_pos : 0 < σac i := by fin_cases i <;> simp [σac]
    have hden : α + σac i * (1 + 2 * Ψ i) ≠ 0 := by
      have : 0 ≤ α := div_nonneg (sq_nonneg _) (by norm_num [dt])
      have : 0 < σac i * (1 + 2 * Ψ i) := mul_pos hσ_pos (hΨ i)
      linarith
    have hid : (ε ^ 2 / 1) * ((h₁ i - h₀ i) / (1 / 100)) + 1 * (2 / 1) * σac i * Ψ i * h₁ i +
        1 / 2 * (b ⬝ᵥ diffZero (1 / 3) (augmentedBugGridMicro
          T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i) + σac i * h₁ i = 0 := by
      dsimp only [h₁, dx, dt]
      rw [show (ε ^ 2 / 1) * (((α + σac i * (1 + 2 * Ψ i))⁻¹ * (α * h₀ i - 1 / 2 *
          (b ⬝ᵥ diffZero (1 / 3) (augmentedBugGridMicro
            T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i)) - h₀ i) / (1 / 100)) +
          1 * (2 / 1) * σac i * Ψ i * ((α + σac i * (1 + 2 * Ψ i))⁻¹ * (α * h₀ i - 1 / 2 *
          (b ⬝ᵥ diffZero (1 / 3) (augmentedBugGridMicro
            T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i))) +
          1 / 2 * (b ⬝ᵥ diffZero (1 / 3) (augmentedBugGridMicro
            T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i) +
          σac i * ((α + σac i * (1 + 2 * Ψ i))⁻¹ * (α * h₀ i - 1 / 2 *
          (b ⬝ᵥ diffZero (1 / 3) (augmentedBugGridMicro
            T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i))) =
          ((α + σac i * (1 + 2 * Ψ i)) * (α + σac i * (1 + 2 * Ψ i))⁻¹ - 1) *
            (α * h₀ i - 1 / 2 * (b ⬝ᵥ diffZero (1 / 3) (augmentedBugGridMicro
              T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i)) by dsimp only [α, dt]; ring,
        mul_inv_cancel₀ hden, sub_self, zero_mul]
    rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hid
  · dsimp only [T₁, dt]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hdt0, div_one]

/-- Non-degenerate rank-reduced `ε = 1, N = 4, N_x = 4, r = 1, r* = 1` (`1 + 2 r < N_x`) witness
for `IsAugmentedBUGStep` jointly satisfying `SatisfiesCFL 4 1 1 1 (1/3) (1/100)` and
`augmentedBug_linear_energy_stable`. -/
theorem augmentedBug_kinetic_energy_witness :
    let σac : Fin 4 → ℝ := ![1, 2, 1, 3]
    let σaf : Fin 4 → ℝ := ![1, 2, 1, 3]
    let T₀ : Fin 4 → ℝ := ![1, 2, 0, 1]
    let h₀ : Fin 4 → ℝ := ![1, 0, -1, 2]
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 1 then 1 else 0
    let V₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 2 then 1 else 0
    ∃ (T₁ h₁ : Fin 4 → ℝ) (K₁ : Matrix (Fin 4) (Fin 1) ℝ) (L₁ : Matrix (Fin 4) (Fin 1) ℝ)
      (Xhat : Matrix (Fin 4) (Fin 3) ℝ) (Vhat : Matrix (Fin 4) (Fin 3) ℝ)
      (Shat₁ : Matrix (Fin 3) (Fin 3) ℝ) (T_trunc : AugmentedBUGTruncation 4 4 1 1),
      SatisfiesCFL 4 1 1 1 (1 / 3) (1 / 100) ∧
      IsAugmentedBUGStep 4 4 1 1 1 1 1 1 (1 / 3) (1 / 100) σac σaf T₀ h₀ T₁ h₁ (fun _ ↦ 1)
        X₀ 1 V₀ K₁ L₁ Xhat Vhat Shat₁ T_trunc ∧
      modalEnergy 4 4 1 1 1 1 (1 / 3) T₁ h₁
          (augmentedBugGridMicro T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) ≤
        modalEnergy 4 4 1 1 1 1 (1 / 3) T₀ h₀ (augmentedBugGridMicro X₀ 1 V₀) := by
  obtain ⟨T₁, h₁, K₁, L₁, Xhat, Vhat, Shat₁, T_trunc, hstep⟩ :=
    exists_augmentedBug_r1_step 1 (fun _ ↦ 1) fun _ ↦ by norm_num
  have hcfl : SatisfiesCFL 4 1 1 1 (1 / 3) (1 / 100) :=
    satisfiesCFL_of_le one_pos zero_le_one zero_le_one (by norm_num) (by norm_num)
  have hσ : ∀ i : Fin 4, (1 : ℝ) ≤ (![1, 2, 1, 3] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp
  exact ⟨T₁, h₁, K₁, L₁, Xhat, Vhat, Shat₁, T_trunc, hcfl, hstep,
    augmentedBug_linear_energy_stable zero_le_one one_pos one_pos zero_le_one (by norm_num)
      (by norm_num) zero_le_one hcfl hσ hσ hstep⟩

/-- Non-vacuous invertible witness for `AugmentedBUGTruncation.aux1` (`lemma:APraBUGAux1`) with
invertible `R₂ = 1`, `S_ap = !![1]`, and ordered `Ŝ^{rem} = diag(3, 2)`. -/
theorem augmentedBug_aux1_invertible_witness :
    ∃ T : AugmentedBUGTruncation 3 3 1 1,
      IsUnit T.R₂ ∧ IsUnit T.S_ap ∧ IsUnit T.Shat_rem ∧
      T.R₂⁻¹ᵀ * blockDiagFin T.S_ap⁻¹ᵀ (T.Uhatᵀ * T.Shat_rem⁻¹ᵀ) *
        T.Shat₁ᵀ * T.Shat₁ * blockDiagFin (1 : Matrix (Fin 1) (Fin 1) ℝ) T.What = T.S₁ := by
  let Shat₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 3, 2]
  let Khat_ap : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  let Xhat_rem : Matrix (Fin 3) (Fin 2) ℝ := colRight (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Shat_rem : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
  let Khat_rem : Matrix (Fin 3) (Fin 2) ℝ := Xhat_rem * Shat_rem
  let svd : Matrix.CompactSVD 2 2 2 := ⟨1, ![3, 2], 1⟩
  let X₁ : Matrix (Fin 3) (Fin 2) ℝ := colLeft (b := 1) (1 : Matrix (Fin 3) (Fin (2 + 1)) ℝ)
  have hSplit : (1 : Matrix (Fin 3) (Fin 3) ℝ) * Shat₁ = colJoin Khat_ap Khat_rem := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Shat₁, Khat_ap, Khat_rem, Xhat_rem, Shat_rem, Matrix.mul_apply, Matrix.one_apply,
        colJoin_apply, colRight_apply, Fin.sum_univ_two]
  have hXrem : Xhat_rem.IsOrthonormalCols :=
    isOrthonormalCols_colRight (Matrix.isOrthonormalCols_iff.mpr (by simp))
  have hSvd : svd.IsCompactSVD Shat_rem := (svd.isCompactSVD_iff Shat_rem).mpr
    ⟨by simp [svd], by simp [svd],
    fun i ↦ by fin_cases i <;> simp [svd],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [svd, Shat_rem, Matrix.CompactSVD.eval_apply]⟩
  have hOrd : Antitone svd.s := Fin.antitone_iff_succ_le.mpr fun i ↦ by
    fin_cases i; simp [svd]; norm_num
  have hTail : Real.sqrt (∑ i : Fin 2, if 1 ≤ i.1 then svd.s i ^ 2 else 0) ≤ 2 := by
    simp [Fin.sum_univ_two, svd, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hXap : Khat_ap.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext p q; fin_cases p; fin_cases q
    simp [Khat_ap, Matrix.mul_apply]
  have hX₁ : X₁.IsOrthonormalCols :=
    isOrthonormalCols_colLeft (Matrix.isOrthonormalCols_iff.mpr (by simp))
  have hQR₂ : X₁ * (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      colJoin Khat_ap (Xhat_rem * (svd.U.submatrix id (Fin.castLE (by omega : 1 ≤ 2)))) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X₁, Khat_ap, Xhat_rem, svd, Matrix.mul_apply, Matrix.one_apply, colLeft_apply,
        colJoin_apply, colRight_apply]
  let T : AugmentedBUGTruncation 3 3 1 1 :=
    ⟨by omega, by omega, 1, Matrix.isOrthonormalCols_iff.mpr (by simp),
      1, Matrix.isOrthonormalCols_iff.mpr (by simp),
      Shat₁, Khat_ap, Khat_rem, hSplit, Xhat_rem, hXrem, Shat_rem, rfl, svd, hSvd, hOrd, 2,
      hTail, Khat_ap, hXap, 1, (Matrix.mul_one _).symm, X₁, hX₁, 1, hQR₂⟩
  have hR₂ : IsUnit T.R₂ := isUnit_one
  have hSap : IsUnit T.S_ap := isUnit_one
  have hSrem : IsUnit T.Shat_rem := ⟨⟨Shat_rem, Matrix.diagonal ![(3 : ℝ)⁻¹, 2⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Shat_rem],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Shat_rem]⟩, rfl⟩
  exact ⟨T, hR₂, hSap, hSrem, T.aux1 hR₂ hSap hSrem⟩

/-- Non-degenerate rank-reduced `N = 4, N_x = 4, r = 1, r* = 1` (`1 + 2 r < N_x`) family for
`IsAugmentedBUGStep` with `Ψ = 4 T₀³`, non-uniform `σ`, and `ε`-varying `K₁, L₁, Xhat, Vhat`,
jointly inhabiting `augmentedBug_eq_diffusion_at_zero` and `tendsto_augmentedBug_diffusion_limit`
(`theorem:APraBUG`). -/
theorem augmentedBug_tendsto_witness :
    let σac : Fin 4 → ℝ := ![1, 2, 1, 3]
    let σaf : Fin 4 → ℝ := ![1, 2, 1, 3]
    let T₀ : Fin 4 → ℝ := ![1, 2, 0, 1]
    let h₀ : Fin 4 → ℝ := ![1, 0, -1, 2]
    let Ψ : Fin 4 → ℝ := fun i ↦ psiCubic (T₀ i)
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 1 then 1 else 0
    let V₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 2 then 1 else 0
    ∃ (T₁ h₁ : ℝ → Fin 4 → ℝ) (K₁ : ℝ → Matrix (Fin 4) (Fin 1) ℝ)
      (L₁ : ℝ → Matrix (Fin 4) (Fin 1) ℝ) (Xhat : ℝ → Matrix (Fin 4) (Fin 3) ℝ)
      (Vhat : ℝ → Matrix (Fin 4) (Fin 3) ℝ) (Shat₁ : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (T_trunc : ℝ → AugmentedBUGTruncation 4 4 1 1),
      (∀ ε : ℝ, IsAugmentedBUGStep 4 4 1 1 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀
        (T₁ ε) (h₁ ε) Ψ X₀ 1 V₀ (K₁ ε) (L₁ ε) (Xhat ε) (Vhat ε) (Shat₁ ε) (T_trunc ε)) ∧
      (∀ i : Fin 4, Tendsto (fun ε ↦ (1 + 2 * 1 * Ψ i / 1) * ((T₁ ε i - T₀ i) / (1 / 100)))
        (nhds 0) (nhds ((2 * 1 * 1 / (3 * 1)) *
          (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
            (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / (1 / 3 : ℝ) ^ 2)))) := by
  classical
  intro σac σaf T₀ h₀ Ψ X₀ V₀
  have hΨ_pos : ∀ i : Fin 4, 0 < 1 + 2 * Ψ i := fun i ↦ by fin_cases i <;> simp [Ψ, T₀] <;> norm_num
  have hex : ∀ ε : ℝ, ∃ p : (Fin 4 → ℝ) × (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 1) ℝ ×
      Matrix (Fin 4) (Fin 1) ℝ × Matrix (Fin 4) (Fin 3) ℝ × Matrix (Fin 4) (Fin 3) ℝ ×
      Matrix (Fin 3) (Fin 3) ℝ × AugmentedBUGTruncation 4 4 1 1,
      IsAugmentedBUGStep 4 4 1 1 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀
        p.1 p.2.1 Ψ X₀ 1 V₀ p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := fun ε ↦ by
    obtain ⟨T₁, h₁, K₁, L₁, Xhat, Vhat, Shat₁, T_trunc, hs⟩ :=
      exists_augmentedBug_r1_step ε Ψ hΨ_pos
    exact ⟨⟨T₁, h₁, K₁, L₁, Xhat, Vhat, Shat₁, T_trunc⟩, hs⟩
  let f : ℝ → _ := fun ε ↦ Classical.choose (hex ε)
  have hstep : ∀ ε : ℝ, IsAugmentedBUGStep 4 4 1 1 1 1 1 ε (1 / 3) (1 / 100) σac σaf T₀ h₀
      (f ε).1 (f ε).2.1 Ψ X₀ 1 V₀ (f ε).2.2.1 (f ε).2.2.2.1 (f ε).2.2.2.2.1
      (f ε).2.2.2.2.2.1 (f ε).2.2.2.2.2.2.1 (f ε).2.2.2.2.2.2.2 :=
    fun ε ↦ Classical.choose_spec (hex ε)
  have hσ : ∀ i : Fin 4, (1 : ℝ) ≤ σac i := fun i ↦ by fin_cases i <;> simp [σac]
  have hden : ∀ i : Fin 4, 0 < 1 + 2 * 1 * Ψ i / 1 := fun i ↦ by simpa using hΨ_pos i
  exact ⟨fun ε ↦ (f ε).1, fun ε ↦ (f ε).2.1, fun ε ↦ (f ε).2.2.1, fun ε ↦ (f ε).2.2.2.1,
    fun ε ↦ (f ε).2.2.2.2.1, fun ε ↦ (f ε).2.2.2.2.2.1, fun ε ↦ (f ε).2.2.2.2.2.2.1,
    fun ε ↦ (f ε).2.2.2.2.2.2.2,
    hstep, tendsto_augmentedBug_diffusion_limit one_pos one_pos (by norm_num) (by norm_num)
      one_pos hσ hσ hden (Eventually.of_forall hstep)⟩

/-- **Section 4.2 counterexample (`lemma:APraBUGAux1`, `main.tex:819, 1332`)**: at `ε = 0`,
a valid rank-reduced (`N = 4, N_x = 4, r = 1, r* = 1`) `IsAugmentedBUGStep` satisfies
`T_trunc.Shat_rem = 0` and `T_trunc.S_rem = 0`, so neither `Ŝ^{rem}` nor `S^{rem}` is
invertible at `ε = 0`. -/
theorem augmentedBug_singular_Shat_rem_at_zero :
    let σac : Fin 4 → ℝ := ![1, 2, 1, 3]
    let σaf : Fin 4 → ℝ := ![1, 2, 1, 3]
    let T₀ : Fin 4 → ℝ := ![1, 2, 0, 1]
    let h₀ : Fin 4 → ℝ := ![1, 0, -1, 2]
    let Ψ : Fin 4 → ℝ := fun _ ↦ 1
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 1 then 1 else 0
    let V₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 2 then 1 else 0
    ∃ (T₁ h₁ : Fin 4 → ℝ) (K₁ : Matrix (Fin 4) (Fin 1) ℝ) (L₁ : Matrix (Fin 4) (Fin 1) ℝ)
      (Xhat : Matrix (Fin 4) (Fin 3) ℝ) (Vhat : Matrix (Fin 4) (Fin 3) ℝ)
      (Shat₁ : Matrix (Fin 3) (Fin 3) ℝ) (T_trunc : AugmentedBUGTruncation 4 4 1 1),
      IsAugmentedBUGStep 4 4 1 1 1 1 1 0 (1 / 3) (1 / 100) σac σaf T₀ h₀ T₁ h₁ Ψ
        X₀ 1 V₀ K₁ L₁ Xhat Vhat Shat₁ T_trunc ∧
      T_trunc.Shat_rem = 0 ∧ ¬ IsUnit T_trunc.Shat_rem ∧
      T_trunc.S_rem = 0 ∧ ¬ IsUnit T_trunc.S_rem := by
  intro σac σaf T₀ h₀ Ψ X₀ V₀
  obtain ⟨T₁, h₁, K₁, L₁, Xhat, Vhat, Shat₁, T_trunc, hstep⟩ :=
    exists_augmentedBug_r1_step 0 (fun _ ↦ 1) fun _ ↦ by norm_num
  rcases (isAugmentedBUGStep_def ..).mp hstep with
    ⟨⟨_, _, hXhat, _, _, _, _, _, hu_ap, _, _, _, horth⟩, hSstep, ⟨hTX, _, hTS⟩, -⟩
  let u_ap : Fin 4 → ℝ := fun i ↦
    (faceAvg Ψ i / σaf i) * deltaZero (1 / 3) (fun j ↦ 1 * 1 * T₀ j) i
  let f₀ : Fin 4 → ℝ := fun i ↦
    faceAvg Ψ i * deltaZero (1 / 3) (fun j ↦ 1 * 1 * T₀ j) i
  let b := momentCouplingVec 4
  have hσaf : ∀ i : Fin 4, (1 : ℝ) ≤ σaf i := fun i ↦ by fin_cases i <;> simp [σaf]
  have hG_unit : IsUnit (Xhatᵀ * Matrix.diagonal σaf * Xhat) := by
    simpa only [zero_smul, zero_add] using isUnit_gram_add_smul_one hXhat one_pos hσaf le_rfl
  have hu_proj : (Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ (Xhatᵀ *ᵥ u_ap) = Xhatᵀ *ᵥ f₀ := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ Xhat Xhatᵀ, hu_ap]
    congr 1; ext i
    rw [Matrix.mulVec_diagonal, ← mul_assoc,
      mul_div_cancel₀ _ (lt_of_lt_of_le one_pos (hσaf i)).ne']
  have hprod0 : (Xhatᵀ * Matrix.diagonal σaf * Xhat) *
      (Shat₁ + Matrix.vecMulVec (Xhatᵀ *ᵥ u_ap) (Vhatᵀ *ᵥ b)) = 0 := by
    simp only [zero_pow two_ne_zero, zero_div, zero_smul, zero_mul, add_zero, neg_zero,
      zero_sub] at hSstep
    rw [Matrix.mul_add, show (Xhatᵀ * Matrix.diagonal σaf * Xhat) *
        Matrix.vecMulVec (Xhatᵀ *ᵥ u_ap) (Vhatᵀ *ᵥ b) =
        Matrix.vecMulVec ((Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ (Xhatᵀ *ᵥ u_ap))
          (Vhatᵀ *ᵥ b) by
      ext p q; rw [Matrix.mul_apply]; simp_rw [Matrix.vecMulVec_apply, ← mul_assoc]
      rw [← Finset.sum_mul]; rfl, hu_proj, ← sub_eq_zero.mp hSstep.symm, neg_add_cancel]
  have hShat₁ : Shat₁ = -Matrix.vecMulVec (Xhatᵀ *ᵥ u_ap) (Vhatᵀ *ᵥ b) := by
    have hinv := congrArg ((Xhatᵀ * Matrix.diagonal σaf * Xhat)⁻¹ * ·) hprod0
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG_unit),
      Matrix.one_mul, Matrix.mul_zero] at hinv
    exact eq_neg_of_add_eq_zero_left hinv
  have hKhat_eq : Xhat * Shat₁ = -Matrix.vecMulVec u_ap (Vhatᵀ *ᵥ b) := by
    rw [hShat₁, Matrix.mul_neg]
    congr 1; ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.vecMulVec_apply, ← mul_assoc]
    rw [← Finset.sum_mul,
      show (∑ x, Xhat i x * (Xhatᵀ *ᵥ u_ap) x) = ((Xhat * Xhatᵀ) *ᵥ u_ap) i by
        rw [← Matrix.mulVec_mulVec]; rfl,
      show ((Xhat * Xhatᵀ) *ᵥ u_ap) i = u_ap i from congrFun hu_ap i]
  have hKrem0 : T_trunc.Khat_rem = 0 := by
    ext i j
    have hsp := congrFun (congrFun T_trunc.hSplit i) ⟨1 + j.1, by omega⟩
    simp only [colJoin_apply, show ¬ 1 + j.1 < 1 by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
      Fin.eta, hTX, hTS] at hsp
    rw [← hsp, hKhat_eq, Matrix.neg_apply, Matrix.vecMulVec_apply,
      show (Vhatᵀ *ᵥ b) ⟨1 + j.1, by omega⟩ = ((colRight Vhat)ᵀ *ᵥ b) j by
        simp [Matrix.mulVec, dotProduct],
      horth]; simp
  have hSrem0 : T_trunc.Shat_rem = 0 := by
    calc T_trunc.Shat_rem = T_trunc.Xhat_remᵀ * (T_trunc.Xhat_rem * T_trunc.Shat_rem) := by
          rw [← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp T_trunc.hXhat_rem, Matrix.one_mul]
      _ = T_trunc.Xhat_remᵀ * T_trunc.Khat_rem := by rw [← T_trunc.hQR_rem]
      _ = 0 := by rw [hKrem0, Matrix.mul_zero]
  have hs_zero : T_trunc.S_rem = 0 := by
    have hsum : ∑ i : Fin 2, T_trunc.svd.s i ^ 2 = 0 := by
      have hsq := T_trunc.hSvd.sum_sq_eq_sum_sq_entries
      rw [hSrem0] at hsq; simpa using hsq
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum
    rw [AugmentedBUGTruncation.S_rem_def]
    ext a b
    simp [Matrix.diagonal_apply, sq_eq_zero_iff.mp (h0 _ (Finset.mem_univ _))]
  have hnot_u : ∀ {k : ℕ} [NeZero k], ¬ IsUnit (0 : Matrix (Fin k) (Fin k) ℝ) := fun ⟨u, hu⟩ ↦ by
    have h0 := congrFun (congrFun u.mul_inv 0) 0
    simp [hu] at h0
  exact ⟨T₁, h₁, K₁, L₁, Xhat, Vhat, Shat₁, T_trunc, hstep, hSrem0, hSrem0 ▸ hnot_u,
    hs_zero, hs_zero ▸ hnot_u⟩

/-- **Section 4.2 counterexample (`main.tex:758`)**: taking literally `V̂^{ap} = [b]` fails
column orthonormality since `‖b‖² = 2 / 3 ≠ 1`. -/
theorem augmentedBug_vhat_ap_eq_b_not_orthonormal (N : ℕ) [NeZero N] :
    ¬ (Matrix.of fun i (_ : Fin 1) ↦ momentCouplingVec N i).IsOrthonormalCols := by
  intro h
  have h00 := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp h) 0) 0
  have hdot : ((Matrix.of fun i (_ : Fin 1) ↦ momentCouplingVec N i)ᵀ *
      (Matrix.of fun i (_ : Fin 1) ↦ momentCouplingVec N i)) 0 0 =
      momentCouplingVec N ⬝ᵥ momentCouplingVec N := by
    simp [Matrix.mul_apply, dotProduct]
  rw [hdot, momentCouplingVec_dot_self_eq_w N] at h00
  have : (2 / 3 : ℝ) = 1 := h00.trans (Matrix.one_apply_eq 0)
  norm_num at this
where
  momentCouplingVec_dot_self_eq_w (M : ℕ) [NeZero M] :
      momentCouplingVec M ⬝ᵥ momentCouplingVec M = 2 / 3 :=
    momentCouplingVec_dot_self_w M

/-- **Section 4.2 counterexample (`main.tex:753-755` vs `920`)**: overwriting `K̂^{ap}` by `[u_ap]`
breaks `X̂ Ŝ₁ = [K̂^{ap}, K̂^{rem}]` and can increase `‖X₁ S₁ V₁ᵀ‖_F²` strictly above
`‖X̂ Ŝ₁ V̂ᵀ‖_F²`. -/
theorem augmentedBug_khat_ap_overwrite_erratum :
    let Xhat : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Vhat : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Shat₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let u_ap : Fin 3 → ℝ := ![2, 0, 0]
    let Khat_ap_lit : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ u_ap i
    let Khat_rem : Matrix (Fin 3) (Fin 2) ℝ := colRight (Xhat * Shat₁)
    let X₁ : Matrix (Fin 3) (Fin 2) ℝ := colLeft (b := 1) (Xhat : Matrix (Fin 3) (Fin (2 + 1)) ℝ)
    let V₁ : Matrix (Fin 3) (Fin 2) ℝ := colLeft (b := 1) (Vhat : Matrix (Fin 3) (Fin (2 + 1)) ℝ)
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    Xhat * Shat₁ ≠ colJoin Khat_ap_lit Khat_rem ∧
      matGridNormSq 1 (Xhat * Shat₁ * Vhatᵀ) < matGridNormSq 1 (X₁ * S₁ * V₁ᵀ) := by
  intro Xhat Vhat Shat₁ u_ap Khat_ap_lit Khat_rem X₁ V₁ S₁
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp [Xhat, Shat₁, Khat_ap_lit, u_ap] at h00
  · rw [matGridNormSq_def, matGridNormSq_def]
    have hlhs : ∑ i : Fin 3, ∑ j : Fin 3, (Xhat * Shat₁ * Vhatᵀ) i j ^ 2 = 3 := by
      simp [Xhat, Shat₁, Vhat, Matrix.one_apply]
    have hrhs : ∑ i : Fin 3, ∑ j : Fin 3, (X₁ * S₁ * V₁ᵀ) i j ^ 2 = 5 := by
      simp only [Fin.sum_univ_three]
      have h00 : (X₁ * S₁ * V₁ᵀ) 0 0 = 2 := by
        simp [X₁, S₁, V₁, Xhat, Vhat, Matrix.mul_apply, colLeft_apply, Matrix.one_apply]
      have h11 : (X₁ * S₁ * V₁ᵀ) 1 1 = 1 := by
        simp [X₁, S₁, V₁, Xhat, Vhat, Matrix.mul_apply, colLeft_apply, Matrix.one_apply,
          Fin.sum_univ_two]
      have hz : ∀ i j : Fin 3, (i, j) ≠ (0, 0) → (i, j) ≠ (1, 1) → (X₁ * S₁ * V₁ᵀ) i j = 0 := by
        intro i j h1 h2; fin_cases i <;> fin_cases j <;>
          simp_all [X₁, S₁, V₁, Xhat, Vhat, Matrix.mul_apply, colLeft_apply, Matrix.one_apply,
            Fin.sum_univ_two]
      simp [h00, h11, hz]
      norm_num
    rw [hlhs, hrhs]; norm_num

/-- **Section 4.2 counterexample (`main.tex:771` vs `311`)**: omitting the square on singular
values in `√(∑_{i > r*} σ̂_i) ≤ ϑ` rejects valid truncations satisfying `√(∑_{i > r*} σ̂_i²) ≤ ϑ`
(for `r = 1, r* = 1, σ̂ = ![1, 1/4], ϑ = 1/4`). -/
theorem augmentedBug_svd_threshold_square_omission :
    let σhat : Fin 2 → ℝ := ![1, 1 / 4]
    let ϑ : ℝ := 1 / 4
    Real.sqrt (∑ i : Fin 1, σhat ⟨1 + i.1, by omega⟩ ^ 2) ≤ ϑ ∧
      ϑ < Real.sqrt (∑ i : Fin 1, σhat ⟨1 + i.1, by omega⟩) := by
  intro σhat ϑ
  have h1 : σhat ⟨1 + (0 : Fin 1).1, by omega⟩ = 1 / 4 := rfl
  simp only [Fin.sum_univ_one, h1, ϑ]
  rw [Real.sqrt_sq (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end Papers.arxiv_2402_16746
