module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03435.MinNonConservativeWork
public import Papers.arxiv_2407_03435.BolzaTransversality

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Minimisation of Total Work, Modified Transversality, and First-Order Phase Transition

Formalization of Section 4.2 (`\label{sec:min-total-work}`, lines 571–633, 653–655, Figs. 5 & 6)
of `arXiv:2407.03435v2` (`RPGyP24-Chaos-v2.tex`), proved under standard Lean axioms.

## Main declarations

- `modifiedTransversality_inner_eq`, `modifiedTransversality_MT1_MT2_MT3`,
  `modifiedTransversality_MT1_MT2_MT3_of_inner`: modified transversality orthogonality
  `\eqref{eq:extended-transvers}`–`\eqref{eq:WtotalTransVer2}` separating `MT1` (`x₂f = 0` at
  `±x_LC^{max}`), `MT2` (`h(x₁f) ≠ 0`, closed equation on `γ`), and `MT3` (`h(x₁f) = 0`,
  `x₁f = ±b`).
- `lcPeakTime`, `lcTroughTime`, `lcNextPeakTime`, `lcLowerTime`, `lcUpperTime`, `lcLowerVel`,
  `lcUpperVel`, `lcLowerEnergy`, `lcUpperEnergy`, `lcLowerEnergy_lt_lcUpperEnergy`: canonical
  half-cycle times, branch velocities, and dissipative branch energy ordering
  `E_lower < V(xmax) < E_upper` on `[b, xmax)`.
- `lowerTotalWork`, `minTotalWork`, `minTotalWork_le_of_dissipative`, `minTotalWork_achievable`,
  `sInf_totalExternalWork_eq_minTotalWork`: lower-branch reduction and variational infimum of
  total external work over admissible driven trajectories in `{|x₁| ≥ b}`.
- `lowerTotalWork_not_min_at_root`, `lowerTotalWork_not_min_at_x0`,
  `exists_isMinOn_inside_Ioo_and_MT2`, `inside_min_tendsto_x0_as_sf_zero`,
  `inside_min_tendsto_b_as_sf_atTop`, `lowerTotalWork_eq_b_min_at_root`: inside regime
  (`b < x₁₀ ≤ xmax` and boundary `x₁₀ = b`).
- `criticalTransitionSf`, `criticalTransitionSf_pos`, `criticalTransitionSf_attained`,
  `outside_lt_critical_unique_MT1`, `outside_at_critical_coexistence`,
  `outside_gt_critical_jump_MT2`, `continuousOn_minTotalWork`,
  `outside_min_tendsto_b_as_sf_atTop`, `totalWork_neg_branch_symm`,
  `witness_minTotalWork_nonvacuous`: outside regime (`xmax < x₁₀`), first-order phase transition
  at `s_f^* > 0`, negative-branch reflection duality, and non-vacuity on `witnessOrbit`.

## Source correspondence

- Section 4.2 (`\eqref{eq:extended-transvers}`–`\eqref{eq:WtotalTransVer2}`, lines 571–633,
  653–655, Figs. 5 & 6).

## Formalization Notes

- Notice `\eqref{eq:possibility2-total-work}` (line 595) writes `(g(x₁f) - g(x₁₀))² / t_f`
  without the spurious factor `4` present in `\eqref{eq:Wnc-min}`; see
  `README.md#formalization-notes` Erratum 1.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_03435

/-! ### 1. Modified Transversality and `MT1`–`MT3` Trichotomy (§4.2) -/

/-- Modified transversality inner product (`\eqref{eq:extended-transvers}`–
`\eqref{eq:extended-transvers-2}`):
`⟪∇E(x_f) + p_f, classicalLienardField μ h V x_f⟫ = μ h(x₁f) x₂f (2 x₂⁻ - x₂f)`. -/
theorem modifiedTransversality_inner_eq (μ : ℝ) (h V : ℝ → ℝ) (x₁f x₂f x₂m : ℝ) :
    ⟪ODE.vec2 (deriv V x₁f) x₂f + ODE.vec2 (2 * μ * h x₁f * x₂m) 0,
      ODE.classicalLienardField μ h V (ODE.vec2 x₁f x₂f)⟫_ℝ =
      μ * h x₁f * x₂f * (2 * x₂m - x₂f) := by
  rw [ODE.vec2_add, ODE.inner_vec2, ODE.vec2_zero, ODE.vec2_one,
    ODE.lienardField_zero_coord, ODE.lienardField_one_coord, ODE.vec2_zero, ODE.vec2_one]; ring

/-- **Modified transversality trichotomy (`MT1`–`MT3`, `\eqref{eq:possibility2-total-work}`,
`\eqref{eq:WtotalTransVer2}`)**: along any `ODE.IsLienard` limit cycle `γ` in `{|x₁| ≥ b}`,
vanishing of `μ h(x₁f) x₂f (2 x₂⁻ - x₂f)` with `x₂⁻ √(h(x₁f)) = C₁` splits into:
* (**MT1**) `x₂f = 0` at `x_LC^{max}` or `x_LC^{min}`;
* (**MT2**) `h(x₁f) ≠ 0` and `x₂f = 2(g(x₁f) - g(x₁₀)) / (t_f √(h(x₁f)))` (and `s_f = t_f / μ`);
* (**MT3**) `h(x₁f) = 0` and `x₁f = ±b` (distinct from `MT2` since `h(x₁f) = 0` and `x₁f` need
  not equal `x₁₀`). -/
theorem modifiedTransversality_MT1_MT2_MT3 {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf sf t_lc x₁₀ x₁f x₂f x₂m : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsLienardLimitCycle μ h V γ T) (htf : 0 < tf) (hsf : sf = tf / μ)
    (hx1f : x₁f = γ t_lc 0) (hx2f : x₂f = γ t_lc 1)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b))
    (hfi : x₂m * Real.sqrt (h x₁f) = elConstC1 h b x₁₀ x₁f tf)
    (htrans : μ * h x₁f * x₂f * (2 * x₂m - x₂f) = 0) :
    (x₂f = 0 ∧ (x₁f = limitCycleMaxAmp γ ∨ x₁f = limitCycleMinAmp γ)) ∨
      (h x₁f ≠ 0 ∧
        x₂f = 2 * (lienardG h b x₁f - lienardG h b x₁₀) / (tf * Real.sqrt (h x₁f)) ∧
        μ * x₂f = 2 * (lienardG h b x₁f - lienardG h b x₁₀) / (sf * Real.sqrt (h x₁f))) ∨
      (h x₁f = 0 ∧ (x₁f = b ∨ x₁f = -b)) := by
  by_cases hh0 : h x₁f = 0
  · exact Or.inr (Or.inr ⟨hh0, (abs_eq hb.pos.le).mp ((hb.eq_zero_iff hL.even_h).mp hh0)⟩)
  rcases mul_eq_zero.mp htrans with h1 | hdiff0
  · exact (mul_eq_zero.mp h1).elim
      (fun h2 ↦ absurd ((mul_eq_zero.mp h2).resolve_left hL.mu_pos.ne') hh0)
      fun v ↦ Or.inl ⟨v, hx1f ▸ (vel_eq_zero_iff_extremal hL hγ t_lc).mp (hx2f ▸ v)⟩
  have hsq := (Real.sqrt_pos.mpr (lt_of_le_of_ne ((hb.nonneg_iff hL.even_h).mpr <|
    hbranch.elim (·.2.trans (le_abs_self _)) fun p ↦ (le_neg.mp p.2).trans (neg_le_abs _))
    (Ne.symm hh0))).ne'
  have htf' : x₂f = 2 * (lienardG h b x₁f - lienardG h b x₁₀) / (tf * √(h x₁f)) := by
    rw [show x₂f = 2 * x₂m by linarith, eq_div_of_mul_eq hsq hfi, elConstC1_apply]
    field_simp [htf.ne', hsq]
  exact Or.inr <| Or.inl ⟨hh0, htf', by rw [htf', hsf]; field_simp [hL.mu_pos.ne', htf.ne', hsq]⟩

/-- Inner-product corollary of `modifiedTransversality_MT1_MT2_MT3` matching
`\eqref{eq:extended-transvers}` directly. -/
theorem modifiedTransversality_MT1_MT2_MT3_of_inner {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf sf t_lc x₁₀ x₂m : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsLienardLimitCycle μ h V γ T) (htf : 0 < tf) (hsf : sf = tf / μ)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ γ t_lc 0) ∨ (x₁₀ ≤ -b ∧ γ t_lc 0 ≤ -b))
    (hfi : x₂m * Real.sqrt (h (γ t_lc 0)) = elConstC1 h b x₁₀ (γ t_lc 0) tf)
    (hinner :
      ⟪ODE.vec2 (deriv V (γ t_lc 0)) (γ t_lc 1) + ODE.vec2 (2 * μ * h (γ t_lc 0) * x₂m) 0,
        ODE.classicalLienardField μ h V (γ t_lc)⟫_ℝ = 0) :
    (γ t_lc 1 = 0 ∧
      (γ t_lc 0 = limitCycleMaxAmp γ ∨ γ t_lc 0 = limitCycleMinAmp γ)) ∨
      (h (γ t_lc 0) ≠ 0 ∧
        γ t_lc 1 = 2 * (lienardG h b (γ t_lc 0) - lienardG h b x₁₀) /
          (tf * Real.sqrt (h (γ t_lc 0))) ∧
        μ * γ t_lc 1 = 2 * (lienardG h b (γ t_lc 0) - lienardG h b x₁₀) /
          (sf * Real.sqrt (h (γ t_lc 0)))) ∨
      (h (γ t_lc 0) = 0 ∧ (γ t_lc 0 = b ∨ γ t_lc 0 = -b)) := by
  exact modifiedTransversality_MT1_MT2_MT3 hL hb hγ htf hsf rfl rfl hbranch hfi <| by
    rw [← modifiedTransversality_inner_eq, ODE.vec2_eta]; exact hinner

/-! ### 2. Dissipative Energy Monotonicity & Lower-Branch Reduction -/

private lemma periodic_exists_mem_Icc {α : Type*} {f : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic f T) (a t : ℝ) : ∃ s ∈ Icc a (a + T), f t = f s :=
  ⟨t - ⌊(t - a) / T⌋ • T,
    ⟨by rw [zsmul_eq_mul]; linarith [(le_div_iff₀ hT).mp (Int.floor_le ((t - a) / T))],
     by rw [zsmul_eq_mul]; linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((t - a) / T))]⟩,
    (hper.sub_zsmul_eq _).symm⟩

private lemma coord_hasDerivAt {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) :
    HasDerivAt (fun s ↦ γ s 0) (γ t 1) t ∧
      HasDerivAt (fun s ↦ γ s 1) (-μ * h (γ t 0) * γ t 1 - deriv V (γ t 0)) t :=
  ODE.hasDerivAt_iff_coord.mp <| by convert hγ.hasDerivAt t using 1; rw [ODE.vec2_ext_iff]; simp

private lemma hasDerivAt_shift_add_lc {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T) (c r : ℝ) :
    HasDerivAt (fun x ↦ γ (x + c)) (ODE.classicalLienardField μ h V (γ (r + c))) r := by
  rw [← ODE.vec2_eta (ODE.classicalLienardField μ h V (γ (r + c))), ODE.hasDerivAt_iff_coord]
  have hd := coord_hasDerivAt hγ (r + c)
  have hadd : HasDerivAt (fun x : ℝ ↦ x + c) 1 r := (hasDerivAt_id' r).add_const c
  exact ⟨by simpa only [Function.comp_def, ODE.lienardField_zero_coord, mul_one] using
      hd.1.comp r hadd,
    by simpa only [Function.comp_def, ODE.lienardField_one_coord, mul_one] using hd.2.comp r hadd⟩

/-- Energy dissipation rate along an autonomous `ODE.IsLienard` limit cycle:
`d/dt E(γ(t)) = -μ h(γ₁(t)) γ₂(t)²`. -/
theorem hasDerivAt_lienardTotalEnergy_limitCycle {μ : ℝ} {h V : ℝ → ℝ}
    (hL : ODE.IsLienard μ h V) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) :
    HasDerivAt (fun s ↦ lienardTotalEnergy V (γ s)) (-μ * h (γ t 0) * γ t 1 ^ 2) t := by
  have hd := coord_hasDerivAt hγ t
  rw [show (fun s ↦ lienardTotalEnergy V (γ s)) = fun s ↦ V (γ s 0) + γ s 1 ^ 2 / 2 from
    funext fun s ↦ lienardTotalEnergy_apply V _]
  exact (((hL.contDiff_V.differentiable (by norm_num) (γ t 0)).hasDerivAt.comp t hd.1).add
    ((hd.2.pow 2).div_const 2)).congr_deriv (by ring)

/-- First time in `[0, T]` at which `γ` attains its rightmost position `limitCycleMaxAmp γ`. -/
noncomputable def lcPeakTime (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  sInf {t ∈ Icc 0 T | γ t 0 = limitCycleMaxAmp γ}

theorem lcPeakTime_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    lcPeakTime γ T = sInf {t ∈ Icc 0 T | γ t 0 = limitCycleMaxAmp γ} := by
  unfold lcPeakTime; rfl

/-- First time in `[lcPeakTime γ T, lcPeakTime γ T + T]` at which `γ` attains its leftmost
position `limitCycleMinAmp γ`. -/
noncomputable def lcTroughTime (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  sInf {t ∈ Icc (lcPeakTime γ T) (lcPeakTime γ T + T) | γ t 0 = limitCycleMinAmp γ}

theorem lcTroughTime_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    lcTroughTime γ T =
      sInf {t ∈ Icc (lcPeakTime γ T) (lcPeakTime γ T + T) | γ t 0 = limitCycleMinAmp γ} := by
  unfold lcTroughTime; rfl

/-- First time in `[lcTroughTime γ T, lcPeakTime γ T + T]` at which `γ` returns to
`limitCycleMaxAmp γ`, completing one minimal period `[lcPeakTime γ T, lcNextPeakTime γ T]`. -/
noncomputable def lcNextPeakTime (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  sInf {t ∈ Icc (lcTroughTime γ T) (lcPeakTime γ T + T) | γ t 0 = limitCycleMaxAmp γ}

theorem lcNextPeakTime_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    lcNextPeakTime γ T =
      sInf {t ∈ Icc (lcTroughTime γ T) (lcPeakTime γ T + T) | γ t 0 = limitCycleMaxAmp γ} := by
  unfold lcNextPeakTime; rfl

/-- Lower-branch inverse time map `x₁ ↦ t_lo(x₁) ∈ [lcPeakTime γ T, lcTroughTime γ T]`
(`x₂ ≤ 0`) for `γ`. -/
noncomputable def lcLowerTime (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) : ℝ :=
  sSup (insert (lcPeakTime γ T) {t ∈ Icc (lcPeakTime γ T) (lcTroughTime γ T) | x ≤ γ t 0})

theorem lcLowerTime_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcLowerTime γ T x =
      sSup (insert (lcPeakTime γ T)
        {t ∈ Icc (lcPeakTime γ T) (lcTroughTime γ T) | x ≤ γ t 0}) := by
  unfold lcLowerTime; rfl

/-- Upper-branch inverse time map `x₁ ↦ t_hi(x₁) ∈ [lcTroughTime γ T, lcNextPeakTime γ T]`
(`x₂ ≥ 0`) for `γ`. -/
noncomputable def lcUpperTime (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) : ℝ :=
  sSup (insert (lcTroughTime γ T)
    {t ∈ Icc (lcTroughTime γ T) (lcNextPeakTime γ T) | γ t 0 ≤ x})

theorem lcUpperTime_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcUpperTime γ T x =
      sSup (insert (lcTroughTime γ T)
        {t ∈ Icc (lcTroughTime γ T) (lcNextPeakTime γ T) | γ t 0 ≤ x}) := by
  unfold lcUpperTime; rfl

/-- Lower-branch velocity `x₁ ↦ γ(t_lo(x₁))₂ ≤ 0` on `[xmin, xmax]`. -/
noncomputable def lcLowerVel (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) : ℝ :=
  γ (lcLowerTime γ T x) 1

theorem lcLowerVel_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcLowerVel γ T x = γ (lcLowerTime γ T x) 1 := by unfold lcLowerVel; rfl

@[simp, grind =]
theorem lcLowerVel_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcLowerVel γ T x = γ (lcLowerTime γ T x) 1 := by unfold lcLowerVel; rfl

/-- Upper-branch velocity `x₁ ↦ γ(t_hi(x₁))₂ ≥ 0` on `[xmin, xmax]`. -/
noncomputable def lcUpperVel (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) : ℝ :=
  γ (lcUpperTime γ T x) 1

theorem lcUpperVel_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcUpperVel γ T x = γ (lcUpperTime γ T x) 1 := by unfold lcUpperVel; rfl

@[simp, grind =]
theorem lcUpperVel_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcUpperVel γ T x = γ (lcUpperTime γ T x) 1 := by unfold lcUpperVel; rfl

/-- Lower-branch total energy `E_lo(x₁) = E(γ(t_lo(x₁)))`. -/
noncomputable def lcLowerEnergy (V : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) : ℝ :=
  lienardTotalEnergy V (γ (lcLowerTime γ T x))

theorem lcLowerEnergy_def (V : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcLowerEnergy V γ T x = lienardTotalEnergy V (γ (lcLowerTime γ T x)) := by
  unfold lcLowerEnergy; rfl

/-- Upper-branch total energy `E_hi(x₁) = E(γ(t_hi(x₁)))`. -/
noncomputable def lcUpperEnergy (V : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) : ℝ :=
  lienardTotalEnergy V (γ (lcUpperTime γ T x))

theorem lcUpperEnergy_def (V : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T x : ℝ) :
    lcUpperEnergy V γ T x = lienardTotalEnergy V (γ (lcUpperTime γ T x)) := by
  unfold lcUpperEnergy; rfl

section BranchHelpers
variable {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
  {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
include hL hγ
private lemma eq_shift_of_eq_zero {t₁ s₁ : ℝ} (heq : γ t₁ = γ s₁) (r : ℝ) :
    γ (r + t₁) = γ (r + s₁) := by
  let _ := hL
  have h0 : γ (0 + t₁) = γ (0 + s₁) := by simpa using heq
  rcases le_total 0 r with hle | hle
  · exact ODE.eqOn_of_hasDerivWithinAt_lienardField_left μ h V hle
      (fun s _ ↦ (hasDerivAt_shift_add_lc hγ t₁ s).hasDerivWithinAt)
      (fun s _ ↦ (hasDerivAt_shift_add_lc hγ s₁ s).hasDerivWithinAt) h0 ⟨hle, le_rfl⟩
  · exact ODE.eqOn_of_hasDerivWithinAt_lienardField_right μ h V hle
      (fun s _ ↦ (hasDerivAt_shift_add_lc hγ t₁ s).hasDerivWithinAt)
      (fun s _ ↦ (hasDerivAt_shift_add_lc hγ s₁ s).hasDerivWithinAt) h0 ⟨le_rfl, hle⟩
private lemma hcd_spec : lcPeakTime γ T < lcTroughTime γ T ∧
    lcTroughTime γ T < lcNextPeakTime γ T ∧
    γ (lcPeakTime γ T) 0 = limitCycleMaxAmp γ ∧
    γ (lcTroughTime γ T) 0 = limitCycleMinAmp γ ∧
    γ (lcNextPeakTime γ T) 0 = limitCycleMaxAmp γ ∧
    γ (lcPeakTime γ T) 1 = 0 ∧ γ (lcTroughTime γ T) 1 = 0 ∧ γ (lcNextPeakTime γ T) 1 = 0 ∧
    (∀ t ∈ Ioo (lcPeakTime γ T) (lcTroughTime γ T), γ t 1 < 0) ∧
    (∀ t ∈ Ioo (lcTroughTime γ T) (lcNextPeakTime γ T), 0 < γ t 1) ∧
    Function.Periodic γ (lcNextPeakTime γ T - lcPeakTime γ T) := by
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have hcont0 : Continuous fun s ↦ γ s 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  obtain ⟨u₀, hu₀⟩ := exists_eq_limitCycleMaxAmp hγ
  obtain ⟨u, hu_mem, hu_eq⟩ := periodic_exists_mem_Icc hT hper 0 u₀
  rw [zero_add] at hu_mem
  have ht₁_mem : lcPeakTime γ T ∈ {t ∈ Icc 0 T | γ t 0 = limitCycleMaxAmp γ} := by
    rw [lcPeakTime_def]
    exact (isClosed_Icc.inter (isClosed_eq hcont0 continuous_const)).csInf_mem
      ⟨u, hu_mem, (congrArg (· 0) hu_eq).symm.trans hu₀⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  set t₁ := lcPeakTime γ T
  have ht₁_max : γ t₁ 0 = limitCycleMaxAmp γ := ht₁_mem.2
  have hv₁_t : γ t₁ 1 = 0 := (vel_eq_zero_iff_extremal hL hγ t₁).mpr (Or.inl ht₁_max)
  obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hs₁_max, hs₂_min, hs₃_max, hv₁, hv₂, hv₃, hneg, hpos, hper₀⟩ :=
    exists_half_cycle_decomposition hL hγ
  have hshift : ∀ r, γ (r + t₁) = γ (r + s₁) := eq_shift_of_eq_zero hL hγ
    (ODE.vec2_ext_iff.mpr ⟨ht₁_max.trans hs₁_max.symm, hv₁_t.trans hv₁.symm⟩)
  have hts : ∀ t, γ t = γ (t - t₁ + s₁) := fun t ↦ by simpa [sub_add_cancel] using hshift (t - t₁)
  set u₂ := s₂ - s₁ + t₁; set u₃ := s₃ - s₁ + t₁
  have hu₁₂ : t₁ < u₂ := by dsimp [u₂]; linarith
  have hu₂₃ : u₂ < u₃ := by dsimp [u₂, u₃]; linarith
  have hu₂_eq : γ u₂ = γ s₂ := by simpa [u₂] using hshift (s₂ - s₁)
  have hu₃_eq : γ u₃ = γ s₃ := by simpa [u₃] using hshift (s₃ - s₁)
  have hu₂_min : γ u₂ 0 = limitCycleMinAmp γ := by rw [hu₂_eq, hs₂_min]
  have hu₃_max : γ u₃ 0 = limitCycleMaxAmp γ := by rw [hu₃_eq, hs₃_max]
  have hu₂_v : γ u₂ 1 = 0 := by rw [hu₂_eq, hv₂]
  have hu₃_v : γ u₃ 1 = 0 := by rw [hu₃_eq, hv₃]
  have huneg : ∀ t ∈ Ioo t₁ u₂, γ t 1 < 0 := fun t ht ↦ by
    rw [hts t]; exact hneg _ ⟨by linarith [ht.1], by dsimp [u₂] at ht; linarith [ht.2]⟩
  have hupos : ∀ t ∈ Ioo u₂ u₃, 0 < γ t 1 := fun t ht ↦ by
    rw [hts t]; exact hpos _ ⟨by dsimp [u₂] at ht; linarith [ht.1],
      by dsimp [u₃] at ht; linarith [ht.2]⟩
  have hu₃_le : u₃ ≤ t₁ + T := le_of_not_gt fun hgt ↦ by
    have hT0 : γ (t₁ + T) 0 = limitCycleMaxAmp γ := by rw [hper t₁, ht₁_max]
    have hT1 : γ (t₁ + T) 1 = 0 := by rw [hper t₁, hv₁_t]
    rcases lt_trichotomy (t₁ + T) u₂ with hlt | heq | hgt2
    · exact (huneg (t₁ + T) ⟨by linarith, hlt⟩).ne hT1
    · rw [heq] at hT0
      linarith [hT0, hu₂_min, limitCycleMinAmp_neg hL hγ, limitCycleMaxAmp_pos hL hγ]
    · exact (hupos (t₁ + T) ⟨hgt2, hgt⟩).ne' hT1
  have hanti : StrictAntiOn (fun s ↦ γ s 0) (Icc t₁ u₂) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₁ u₂) hcont0.continuousOn
      (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
      fun s hs ↦ huneg s (interior_Icc (α := ℝ) ▸ hs)
  have hmono : StrictMonoOn (fun s ↦ γ s 0) (Icc u₂ u₃) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc u₂ u₃) hcont0.continuousOn
      (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
      fun s hs ↦ hupos s (interior_Icc (α := ℝ) ▸ hs)
  have htr_eq : lcTroughTime γ T = u₂ := by
    rw [lcTroughTime_def]
    exact IsLeast.csInf_eq ⟨⟨⟨hu₁₂.le, hu₂₃.le.trans hu₃_le⟩, hu₂_min⟩,
      fun t ht ↦ le_of_not_gt fun hlt ↦
        (hanti ⟨ht.1.1, hlt.le⟩ ⟨hu₁₂.le, le_rfl⟩ hlt).ne (hu₂_min.trans ht.2.symm)⟩
  have hnp_eq : lcNextPeakTime γ T = u₃ := by
    rw [lcNextPeakTime_def, htr_eq]
    exact IsLeast.csInf_eq ⟨⟨⟨hu₂₃.le, hu₃_le⟩, hu₃_max⟩, fun t ht ↦ le_of_not_gt fun hlt ↦
      (hmono ⟨ht.1.1, hlt.le⟩ ⟨hu₂₃.le, le_rfl⟩ hlt).ne (ht.2.trans hu₃_max.symm)⟩
  rw [htr_eq, hnp_eq]
  exact ⟨hu₁₂, hu₂₃, ht₁_max, hu₂_min, hu₃_max, hv₁_t, hu₂_v, hu₃_v, huneg, hupos,
    by simpa [u₃, add_sub_cancel_right] using hper₀⟩
private lemma continuous_energy_gamma : Continuous (fun t ↦ lienardTotalEnergy V (γ t)) := by
  have hc := ODE.continuous_iff_coord.mp hγ.continuous; simp only [lienardTotalEnergy_apply]
  exact (hL.contDiff_V.continuous.comp hc.1).add ((hc.2.pow 2).div_const 2)
private lemma mem_amp_Icc_of_root {b : ℝ} (hb : HasUniquePositiveRoot h b) {x : ℝ} (hx : b ≤ x)
    (hx' : x ≤ limitCycleMaxAmp γ) : x ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ) :=
  ⟨((limitCycleMinAmp_neg hL hγ).trans hb.pos).le.trans hx, hx'⟩
private lemma mem_amp_Ioo_of_root {b : ℝ} (hb : HasUniquePositiveRoot h b) {x : ℝ} (hx : b < x)
    (hx' : x < limitCycleMaxAmp γ) : x ∈ Ioo (limitCycleMinAmp γ) (limitCycleMaxAmp γ) :=
  ⟨(limitCycleMinAmp_neg hL hγ).trans (hb.pos.trans hx), hx'⟩
private lemma maxAmp_mem_Icc :
    limitCycleMaxAmp γ ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ) :=
  ⟨(limitCycleMinAmp_neg hL hγ).le.trans (limitCycleMaxAmp_pos hL hγ).le, le_rfl⟩
private lemma decomp_coord0_strictAnti :
    StrictAntiOn (fun t ↦ γ t 0) (Icc (lcPeakTime γ T) (lcTroughTime γ T)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (ODE.continuous_iff_coord.mp hγ.continuous).1.continuousOn
    (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt) fun s hs ↦
    (hcd_spec hL hγ).2.2.2.2.2.2.2.2.1 s (interior_Icc (α := ℝ) ▸ hs)
private lemma decomp_coord0_strictMono :
    StrictMonoOn (fun t ↦ γ t 0) (Icc (lcTroughTime γ T) (lcNextPeakTime γ T)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (ODE.continuous_iff_coord.mp hγ.continuous).1.continuousOn
    (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt) fun s hs ↦
    (hcd_spec hL hγ).2.2.2.2.2.2.2.2.2.1 s (interior_Icc (α := ℝ) ▸ hs)
private lemma lcLowerTime_spec {x : ℝ} (hx : x ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    lcLowerTime γ T x ∈ Icc (lcPeakTime γ T) (lcTroughTime γ T) ∧ γ (lcLowerTime γ T x) 0 = x := by
  have hs := hcd_spec hL hγ
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hs.1.le
    (ODE.continuous_iff_coord.mp hγ.continuous).1.continuousOn (hs.2.2.1 ▸ hs.2.2.2.1 ▸ hx)
  exact (lcLowerTime_def γ T x ▸ IsGreatest.csSup_eq ⟨Or.inr ⟨ht, ht0.ge⟩, fun _ hs' ↦
    hs'.elim (· ▸ ht.1) fun hs' ↦ not_lt.mp fun hlt ↦ (decomp_coord0_strictAnti hL hγ ht hs'.1
      hlt).not_ge (ht0 ▸ hs'.2)⟩ : lcLowerTime γ T x = t) ▸ ⟨ht, ht0⟩
private lemma lcUpperTime_spec {x : ℝ} (hx : x ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    lcUpperTime γ T x ∈ Icc (lcTroughTime γ T) (lcNextPeakTime γ T) ∧
      γ (lcUpperTime γ T x) 0 = x := by
  have hs := hcd_spec hL hγ
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs.2.1.le
    (ODE.continuous_iff_coord.mp hγ.continuous).1.continuousOn (hs.2.2.2.1 ▸ hs.2.2.2.2.1 ▸ hx)
  exact (lcUpperTime_def γ T x ▸ IsGreatest.csSup_eq ⟨Or.inr ⟨ht, ht0.le⟩, fun _ hs' ↦
    hs'.elim (· ▸ ht.1) fun hs' ↦ not_lt.mp fun hlt ↦ (decomp_coord0_strictMono hL hγ ht hs'.1
      hlt).not_ge (ht0 ▸ hs'.2)⟩ : lcUpperTime γ T x = t) ▸ ⟨ht, ht0⟩
private lemma lcLowerTime_eq_of_mem {t x : ℝ}
    (hx : x ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ))
    (ht : t ∈ Icc (lcPeakTime γ T) (lcTroughTime γ T)) (ht0 : γ t 0 = x) :
    lcLowerTime γ T x = t :=
  (decomp_coord0_strictAnti hL hγ).injOn (lcLowerTime_spec hL hγ hx).1 ht
    ((lcLowerTime_spec hL hγ hx).2.trans ht0.symm)
private lemma lcUpperTime_eq_of_mem {t x : ℝ}
    (hx : x ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ))
    (ht : t ∈ Icc (lcTroughTime γ T) (lcNextPeakTime γ T)) (ht0 : γ t 0 = x) :
    lcUpperTime γ T x = t :=
  (decomp_coord0_strictMono hL hγ).injOn (lcUpperTime_spec hL hγ hx).1 ht
    ((lcUpperTime_spec hL hγ hx).2.trans ht0.symm)
private lemma lcLower_maxAmp : lcLowerTime γ T (limitCycleMaxAmp γ) = lcPeakTime γ T ∧
    lcLowerVel γ T (limitCycleMaxAmp γ) = 0 ∧
    lcLowerEnergy V γ T (limitCycleMaxAmp γ) = V (limitCycleMaxAmp γ) :=
  let hs := hcd_spec hL hγ
  let ht := lcLowerTime_eq_of_mem hL hγ (maxAmp_mem_Icc hL hγ) ⟨le_rfl, hs.1.le⟩ hs.2.2.1
  ⟨ht, by simp [ht, hs.2.2.2.2.2.1],
    by simp [lcLowerEnergy_def, lienardTotalEnergy_apply, ht, hs.2.2.1, hs.2.2.2.2.2.1]⟩
private lemma lcUpperEnergy_maxAmp :
    lcUpperEnergy V γ T (limitCycleMaxAmp γ) = V (limitCycleMaxAmp γ) := by
  have hs := hcd_spec hL hγ
  simp [lcUpperEnergy_def, lienardTotalEnergy_apply, lcUpperTime_eq_of_mem hL hγ
    (maxAmp_mem_Icc hL hγ) ⟨hs.2.1.le, le_rfl⟩ hs.2.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1]
private lemma strictAntiOn_lcLowerTime :
    StrictAntiOn (lcLowerTime γ T) (Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :=
  fun _ hx _ hy hxy ↦ not_le.mp fun hle ↦ hxy.not_ge <| (lcLowerTime_spec hL hγ hx).2 ▸
    (lcLowerTime_spec hL hγ hy).2 ▸ (decomp_coord0_strictAnti hL hγ).antitoneOn
      (lcLowerTime_spec hL hγ hx).1 (lcLowerTime_spec hL hγ hy).1 hle
private lemma continuousOn_lcLowerTime :
    ContinuousOn (lcLowerTime γ T) (Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :=
  let hc : ContinuousOn (fun y ↦ lcLowerTime γ T (-y))
      (Neg.neg '' Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :=
    ODE.strictMono_inv_continuousOn
      (fun _ hx _ hy hxy ↦ neg_lt_neg (decomp_coord0_strictAnti hL hγ hx hy hxy))
      (fun _ ⟨x, hx, he⟩ ↦ by rw [← he, neg_neg]; exact (lcLowerTime_spec hL hγ hx).1)
      (fun _ ⟨x, hx, he⟩ ↦ by simp [← he, (lcLowerTime_spec hL hγ hx).2]) (convex_Icc _ _)
  (hc.comp continuous_neg.continuousOn fun x hx ↦ ⟨x, hx, rfl⟩).congr
    fun _ _ ↦ congrArg (lcLowerTime γ T) (neg_neg _).symm
private lemma continuousOn_lcLowerEnergy :
    ContinuousOn (lcLowerEnergy V γ T) (Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :=
  ((continuous_energy_gamma hL hγ).comp_continuousOn (continuousOn_lcLowerTime hL hγ)).congr
    fun x _ ↦ lcLowerEnergy_def V γ T x
private lemma lcLowerVel_neg_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Ioo (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) : lcLowerVel γ T x < 0 :=
  have hm := lcLowerTime_spec hL hγ (Ioo_subset_Icc_self hx); have hs := hcd_spec hL hγ
  lcLowerVel_apply γ T x ▸ hs.2.2.2.2.2.2.2.2.1 _
    ⟨lt_of_le_of_ne hm.1.1 fun he ↦ hx.2.ne.symm (hs.2.2.1 ▸ he ▸ hm.2),
     lt_of_le_of_ne hm.1.2 fun he ↦ hx.1.ne (hs.2.2.2.1 ▸ he ▸ hm.2)⟩
private lemma lcLowerVel_nonpos {x : ℝ}
    (hx : x ∈ Ioc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) : lcLowerVel γ T x ≤ 0 :=
  (eq_or_lt_of_le hx.2).elim (fun he ↦ he ▸ (lcLower_maxAmp hL hγ).2.1.le) fun hlt ↦
    (lcLowerVel_neg_of_mem_Ioo hL hγ ⟨hx.1, hlt⟩).le
private lemma energy_lt_of_pos {ta tb : ℝ} (hlt : ta < tb)
    (hpos : ∀ t ∈ Ioo ta tb, 0 < h (γ t 0) ∧ γ t 1 ≠ 0) :
    lienardTotalEnergy V (γ tb) < lienardTotalEnergy V (γ ta) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (continuous_energy_gamma hL hγ).continuousOn
    (fun t _ ↦ (hasDerivAt_lienardTotalEnergy_limitCycle hL hγ t).hasDerivWithinAt)
    (fun t ht ↦ let ⟨hh, hv⟩ := hpos t (interior_Icc (α := ℝ) ▸ ht)
      by nlinarith [mul_pos hL.mu_pos hh, sq_pos_of_ne_zero hv]) ⟨le_rfl, hlt.le⟩
    ⟨hlt.le, le_rfl⟩ hlt
private lemma continuous_sqrt_mul_neg_vel : Continuous (fun t ↦ √(h (γ t 0)) * (-γ t 1)) :=
  let hc := ODE.continuous_iff_coord.mp hγ.continuous
  ((Real.continuous_sqrt.comp hL.contDiff_h.continuous).comp hc.1).mul hc.2.neg
private lemma continuous_h_vel_sq : Continuous (fun t ↦ h (γ t 0) * γ t 1 ^ 2) :=
  let hc := ODE.continuous_iff_coord.mp hγ.continuous
  (hL.contDiff_h.continuous.comp hc.1).mul (hc.2.pow 2)
end BranchHelpers

/-- Strict monotonicity of lower-branch limit-cycle energy `lcLowerEnergy` on
`[b, x_LC^{max}]`. -/
theorem strictMonoOn_lcLowerEnergy {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T) :
    StrictMonoOn (lcLowerEnergy V γ T) (Icc b (limitCycleMaxAmp γ)) := fun x hx y hy hxy ↦ by
  have hmx := mem_amp_Icc_of_root hL hγ hb hx.1 hx.2
  have hmy := mem_amp_Icc_of_root hL hγ hb hy.1 hy.2
  have hsx := lcLowerTime_spec hL hγ hmx; have hsy := lcLowerTime_spec hL hγ hmy
  simpa only [lcLowerEnergy_def] using energy_lt_of_pos hL hγ
    (strictAntiOn_lcLowerTime hL hγ hmx hmy hxy) fun t ht ↦
    ⟨(hasUniquePositiveRoot_iff.mp hb).2.2.2 _ (hx.1.trans_lt (hsx.2 ▸ decomp_coord0_strictAnti hL
      hγ ⟨hsy.1.1.trans ht.1.le, ht.2.le.trans hsx.1.2⟩ hsx.1 ht.2)),
     ((hcd_spec hL hγ).2.2.2.2.2.2.2.2.1 t ⟨hsy.1.1.trans_lt ht.1, ht.2.trans_le hsx.1.2⟩).ne⟩

/-- Strict antitone decrease of upper-branch limit-cycle energy `lcUpperEnergy` on
`[b, x_LC^{max}]`. -/
theorem strictAntiOn_lcUpperEnergy {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T) :
    StrictAntiOn (lcUpperEnergy V γ T) (Icc b (limitCycleMaxAmp γ)) := fun x hx y hy hxy ↦ by
  have hsx := lcUpperTime_spec hL hγ (mem_amp_Icc_of_root hL hγ hb hx.1 hx.2)
  have hsy := lcUpperTime_spec hL hγ (mem_amp_Icc_of_root hL hγ hb hy.1 hy.2)
  have hlt : lcUpperTime γ T x < lcUpperTime γ T y := not_le.mp fun hle ↦ hxy.not_ge <|
    hsx.2 ▸ hsy.2 ▸ (decomp_coord0_strictMono hL hγ).monotoneOn hsy.1 hsx.1 hle
  simpa only [lcUpperEnergy_def] using energy_lt_of_pos hL hγ hlt fun t ht ↦
    ⟨(hasUniquePositiveRoot_iff.mp hb).2.2.2 _ (hx.1.trans_lt (hsx.2 ▸ decomp_coord0_strictMono hL
      hγ hsx.1 ⟨hsx.1.1.trans ht.1.le, ht.2.le.trans hsy.1.2⟩ ht.1)),
     ((hcd_spec hL hγ).2.2.2.2.2.2.2.2.2.1 t ⟨hsx.1.1.trans_lt ht.1, ht.2.trans_le hsy.1.2⟩).ne'⟩

/-- Strict branch energy ordering `lcLowerEnergy V γ T x < V(x_LC^{max}) < lcUpperEnergy V γ T x`
on `[b, x_LC^{max})` (with equality `V(x_LC^{max})` at `x = x_LC^{max}`). -/
theorem lcLowerEnergy_lt_lcUpperEnergy {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    {x : ℝ} (hx : x ∈ Ico b (limitCycleMaxAmp γ)) :
    lcLowerEnergy V γ T x < V (limitCycleMaxAmp γ) ∧
      V (limitCycleMaxAmp γ) < lcUpperEnergy V γ T x :=
  ⟨(lcLower_maxAmp hL hγ).2.2 ▸ strictMonoOn_lcLowerEnergy hL hb hγ (Ico_subset_Icc_self hx)
      ⟨hx.1.trans hx.2.le, le_rfl⟩ hx.2,
   lcUpperEnergy_maxAmp hL hγ ▸ strictAntiOn_lcUpperEnergy hL hb hγ (Ico_subset_Icc_self hx)
      ⟨hx.1.trans hx.2.le, le_rfl⟩ hx.2⟩

/-- Derivative of `lcLowerEnergy` on `(xmin, xmax)`: `d/dx₁ E_lo(x₁) = -μ h(x₁) v_lo(x₁)`. -/
theorem hasDerivAt_lcLowerEnergy {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    {x : ℝ} (hx : x ∈ Ioo (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    HasDerivAt (lcLowerEnergy V γ T) (-μ * h x * lcLowerVel γ T x) x := by
  have hv_ne := (lcLowerVel_neg_of_mem_Ioo hL hγ hx).ne
  have hE_d := hasDerivAt_lienardTotalEnergy_limitCycle hL hγ (lcLowerTime γ T x)
  rw [(lcLowerTime_spec hL hγ (Ioo_subset_Icc_self hx)).2, ← lcLowerVel_apply] at hE_d
  exact (funext (lcLowerEnergy_def V γ T)).symm ▸ (hE_d.comp x (HasDerivAt.of_local_left_inverse
    ((continuousOn_lcLowerTime hL hγ).continuousAt (Icc_mem_nhds hx.1 hx.2))
    (lcLowerVel_apply γ T x ▸ (coord_hasDerivAt hγ _).1) hv_ne (eventually_of_mem
      (Ioo_mem_nhds hx.1 hx.2) fun _ hz ↦ (lcLowerTime_spec hL hγ
        (Ioo_subset_Icc_self hz)).2))).congr_deriv (by field_simp [hv_ne])

/-- Lower-branch total external work functional `W_lo(x₁f) = E_lo(x₁f) - E(x₀) +
(g(x₁f) - g(x₁₀))² / s_f` on `[b, x_LC^{max}]`. -/
noncomputable def lowerTotalWork (h V : ℝ → ℝ) (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (sf x : ℝ) : ℝ :=
  lcLowerEnergy V γ T x - lienardTotalEnergy V x₀ +
    (lienardG h b x - lienardG h b (x₀ 0)) ^ 2 / sf

theorem lowerTotalWork_def (h V : ℝ → ℝ) (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (sf x : ℝ) :
    lowerTotalWork h V b γ T x₀ sf x =
      lcLowerEnergy V γ T x - lienardTotalEnergy V x₀ +
        (lienardG h b x - lienardG h b (x₀ 0)) ^ 2 / sf := by unfold lowerTotalWork; rfl

/-- Minimum total external work `W_min(s_f) = inf_{x ∈ [b, x_LC^{max}]} W_lo(x)`. -/
noncomputable def minTotalWork (h V : ℝ → ℝ) (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (sf : ℝ) : ℝ :=
  sInf (lowerTotalWork h V b γ T x₀ sf '' Icc b (limitCycleMaxAmp γ))

theorem minTotalWork_def (h V : ℝ → ℝ) (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (sf : ℝ) :
    minTotalWork h V b γ T x₀ sf =
      sInf (lowerTotalWork h V b γ T x₀ sf '' Icc b (limitCycleMaxAmp γ)) := by
  unfold minTotalWork; rfl

private lemma exists_lt_of_hasDerivAt_pos_left {f : ℝ → ℝ} {a x d : ℝ}
    (ha : a < x) (hd : HasDerivAt f d x) (hd_pos : 0 < d) : ∃ z ∈ Ioo a x, f z < f x := by
  obtain ⟨z, hz, hm⟩ := (((hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ ↦
    ne_of_lt)).eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsLT ha)).exists
  rw [slope_def_field, div_pos_iff] at hz
  exact hz.elim (fun _ ↦ by linarith [hm.2]) fun h ↦ ⟨z, hm, sub_neg.mp h.1⟩

section MinWorkHelpers
variable {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
  {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
  {b : ℝ} (hb : HasUniquePositiveRoot h b)
include hL hγ hb
private lemma continuousOn_lowerTotalWork (x₀ : EuclideanSpace ℝ (Fin 2)) (sf : ℝ) :
    ContinuousOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) :=
  (((continuousOn_lcLowerEnergy hL hγ).mono (Icc_subset_Icc_left ((limitCycleMinAmp_neg hL
    hγ).trans hb.pos).le)).sub continuousOn_const |>.add ((((continuous_lienardG
    hL.contDiff_h.continuous hb).sub continuous_const).pow 2).div_const sf).continuousOn).congr
    fun x _ ↦ lowerTotalWork_def h V b γ T x₀ sf x
private lemma minTotalWork_le_of_mem (x₀ : EuclideanSpace ℝ (Fin 2)) (sf : ℝ) {x : ℝ}
    (hx : x ∈ Icc b (limitCycleMaxAmp γ)) :
    minTotalWork h V b γ T x₀ sf ≤ lowerTotalWork h V b γ T x₀ sf x :=
  minTotalWork_def h V b γ T x₀ sf ▸ csInf_le (isCompact_Icc.image_of_continuousOn
    (continuousOn_lowerTotalWork hL hγ hb x₀ sf)).bddBelow ⟨x, hx, rfl⟩
private lemma isMinOn_lowerTotalWork_eq_min (x₀ : EuclideanSpace ℝ (Fin 2)) (sf : ℝ) {x : ℝ}
    (hx : x ∈ Icc b (limitCycleMaxAmp γ))
    (hmin : IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x) :
    lowerTotalWork h V b γ T x₀ sf x = minTotalWork h V b γ T x₀ sf :=
  le_antisymm (minTotalWork_def h V b γ T x₀ sf ▸ le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ fun _ ⟨_, _, he⟩ ↦
    he ▸ (hmin ‹_› : _ ≤ _)) (minTotalWork_le_of_mem hL hγ hb x₀ sf hx)
private lemma exists_isMinOn_lowerTotalWork (hbm : b ≤ limitCycleMaxAmp γ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (sf : ℝ) :
    ∃ x_opt ∈ Icc b (limitCycleMaxAmp γ), IsMinOn (lowerTotalWork h V b γ T x₀ sf)
      (Icc b (limitCycleMaxAmp γ)) x_opt ∧
      lowerTotalWork h V b γ T x₀ sf x_opt = minTotalWork h V b γ T x₀ sf :=
  let ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn ⟨b, ⟨le_rfl, hbm⟩⟩
    (continuousOn_lowerTotalWork hL hγ hb x₀ sf)
  ⟨x, hx, hm, isMinOn_lowerTotalWork_eq_min hL hγ hb x₀ sf hx hm⟩
private lemma hasDerivAt_lowerTotalWork (x₀ : EuclideanSpace ℝ (Fin 2)) (sf : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    HasDerivAt (lowerTotalWork h V b γ T x₀ sf) (-μ * h x * lcLowerVel γ T x +
      2 * (lienardG h b x - lienardG h b (x₀ 0)) * Real.sqrt (h x) / sf) x :=
  (funext (lowerTotalWork_def h V b γ T x₀ sf)).symm ▸
    ((hasDerivAt_lcLowerEnergy hL hγ hx).sub_const _).add
      ((((hasDerivAt_lienardG hL.contDiff_h.continuous hL.even_h hb x).sub_const _).pow
        2).div_const sf |>.congr_deriv (by simp))
private lemma mt2_of_isMinOn_Ioo (x₀ : EuclideanSpace ℝ (Fin 2)) {sf : ℝ} (hsf : 0 < sf)
    {x_opt : ℝ} (hx_ioo : x_opt ∈ Ioo b (limitCycleMaxAmp γ))
    (hmin : IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt) :
    μ * lcLowerVel γ T x_opt =
      2 * (lienardG h b x_opt - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_opt)) := by
  have hh_p := (hasUniquePositiveRoot_iff.mp hb).2.2.2 x_opt hx_ioo.1
  have hsq := Real.sqrt_pos.mpr hh_p
  have h0 := (hmin.isLocalMin (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).hasDerivAt_eq_zero
    (hasDerivAt_lowerTotalWork hL hγ hb x₀ sf (mem_amp_Ioo_of_root hL hγ hb hx_ioo.1 hx_ioo.2))
  nth_rw 1 [← Real.mul_self_sqrt hh_p.le] at h0; field_simp [hsf.ne'] at h0; rw [mul_zero] at h0
  rw [eq_div_iff (mul_ne_zero hsf.ne' hsq.ne')]
  linarith [(mul_eq_zero.mp (by rw [← h0]; ring : √(h x_opt) * (2 * (lienardG h b x_opt -
    lienardG h b (x₀ 0)) - μ * lcLowerVel γ T x_opt * (sf * √(h x_opt))) = 0)).resolve_left
    hsq.ne']
private lemma lcPeakTime_lt_lcLowerTime_root (hbm : b < limitCycleMaxAmp γ) :
    lcPeakTime γ T < lcLowerTime γ T b :=
  (lcLower_maxAmp hL hγ).1 ▸ strictAntiOn_lcLowerTime hL hγ
    (mem_amp_Icc_of_root hL hγ hb le_rfl hbm.le) (maxAmp_mem_Icc hL hγ) hbm
private lemma lcLowerTime_cut_spec (hbm : b < limitCycleMaxAmp γ) {t : ℝ}
    (ht1 : lcPeakTime γ T < t) (htb : t < lcLowerTime γ T b) :
    γ t 0 ∈ Ioo b (limitCycleMaxAmp γ) ∧ lcLowerTime γ T (γ t 0) = t :=
  let hbi := mem_amp_Icc_of_root hL hγ hb le_rfl hbm.le; let hts := (lcLowerTime_spec hL hγ hbi).1
  let htm : t ∈ Icc (lcPeakTime γ T) (lcTroughTime γ T) := ⟨ht1.le, htb.le.trans hts.2⟩
  let hgt := (lcLowerTime_spec hL hγ hbi).2 ▸ decomp_coord0_strictAnti hL hγ htm hts htb
  let hlt := (hcd_spec hL hγ).2.2.1 ▸
    decomp_coord0_strictAnti hL hγ ⟨le_rfl, (hcd_spec hL hγ).1.le⟩ htm ht1
  ⟨⟨hgt, hlt⟩, lcLowerTime_eq_of_mem hL hγ (mem_amp_Icc_of_root hL hγ hb hgt.le hlt.le) htm rfl⟩
private lemma lc_branch_ftc_from_t1 {x : ℝ} (hx : x ∈ Icc b (limitCycleMaxAmp γ)) :
    (∫ t in lcPeakTime γ T..(lcLowerTime γ T x), Real.sqrt (h (γ t 0)) * (-γ t 1) =
      lienardG h b (limitCycleMaxAmp γ) - lienardG h b x) ∧
    (∫ t in lcPeakTime γ T..(lcLowerTime γ T x), h (γ t 0) * γ t 1 ^ 2 =
      (V (limitCycleMaxAmp γ) - lcLowerEnergy V γ T x) / μ) := by
  have hs := hcd_spec hL hγ
  have hr1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := lcPeakTime γ T)
    (b := lcLowerTime γ T x) (fun t _ ↦ ((hasDerivAt_lienardG hL.contDiff_h.continuous
      hL.even_h hb (γ t 0)).comp t (coord_hasDerivAt hγ t).1).neg.congr_deriv (by ring))
    ((continuous_sqrt_mul_neg_vel hL hγ).intervalIntegrable _ _)
  have hr2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := lcPeakTime γ T)
    (b := lcLowerTime γ T x) (fun t _ ↦ ((hasDerivAt_lienardTotalEnergy_limitCycle
      hL hγ t).const_mul (-μ⁻¹)).congr_deriv (by field_simp [hL.mu_pos.ne']))
    ((continuous_h_vel_sq hL hγ).intervalIntegrable _ _)
  simp only [Function.comp_def, Pi.neg_apply,
    (lcLowerTime_spec hL hγ (mem_amp_Icc_of_root hL hγ hb hx.1 hx.2)).2, hs.2.2.1] at hr1
  rw [← lcLowerEnergy_def, lienardTotalEnergy_apply, hs.2.2.1, hs.2.2.2.2.2.1] at hr2
  exact ⟨by linarith, by field_simp [hL.mu_pos.ne'] at hr2 ⊢; linarith⟩
private lemma branch_sq_and_nonneg {x : ℝ} (hx : x ∈ Icc b (limitCycleMaxAmp γ)) {t : ℝ}
    (ht : t ∈ Icc (lcPeakTime γ T) (lcLowerTime γ T x)) :
    0 ≤ Real.sqrt (h (γ t 0)) * (-γ t 1) ∧
      (Real.sqrt (h (γ t 0)) * (-γ t 1)) ^ 2 = h (γ t 0) * γ t 1 ^ 2 :=
  let hs := hcd_spec hL hγ; let hm := mem_amp_Icc_of_root hL hγ hb hx.1 hx.2
  let htx := (lcLowerTime_spec hL hγ hm).1
  have hxt : x ≤ γ t 0 := (lcLowerTime_spec hL hγ hm).2 ▸
    (decomp_coord0_strictAnti hL hγ).antitoneOn ⟨ht.1, ht.2.trans htx.2⟩ htx ht.2
  have hvn : 0 ≤ -γ t 1 := neg_nonneg.mpr <| (eq_or_lt_of_le ht.1).elim
    (fun h1 ↦ (h1 ▸ hs.2.2.2.2.2.1).le) fun h1 ↦ (eq_or_lt_of_le (ht.2.trans htx.2)).elim
      (fun h2 ↦ (h2 ▸ hs.2.2.2.2.2.2.1).le) fun h2 ↦ (hs.2.2.2.2.2.2.2.2.1 t ⟨h1, h2⟩).le
  ⟨mul_nonneg (Real.sqrt_nonneg _) hvn, by rw [mul_pow, Real.sq_sqrt
    ((hb.nonneg_iff hL.even_h).mpr ((hx.1.trans hxt).trans (le_abs_self _))), neg_sq]⟩
end MinWorkHelpers

/-- **Global lower bound on total external work**: any piecewise-`C¹` driven Liénard
trajectory from `x₀` (`b ≤ x₀₁`) to `γ(t_lc)` remaining in `{b ≤ |x₁|}` satisfies
`minTotalWork ≤ W[F, x]`. -/
theorem minTotalWork_le_of_dissipative {μ : ℝ} {h V F : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf t_lc : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (htraj : IsDrivenLienardTraj μ h V F tf x) (hx0 : b ≤ x 0 0) (hxf : x tf = γ t_lc)
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    minTotalWork h V b γ T (x 0) (tf / μ) ≤ totalExternalWork F tf x := by
  have hxf_b : b ≤ γ t_lc 0 := hxf ▸ (endpoints_same_branch_of_abs_ge htf.le hb.pos
    (ODE.continuousOn_iff_coord.mp (isDrivenLienardTraj_iff.mp htraj).2.1).1 hdom).elim
    (·.2) fun ⟨_, _⟩ ↦ by linarith [hb.pos]
  refine (minTotalWork_le_of_mem hL hγ hb (x 0) (tf / μ)
    ⟨hxf_b, le_limitCycleMaxAmp hγ t_lc⟩).trans ?_
  have hs := hcd_spec hL hγ
  have hxm := mem_amp_Icc_of_root hL hγ hb hxf_b (le_limitCycleMaxAmp hγ t_lc)
  obtain ⟨s, hm, hts⟩ := periodic_exists_mem_Icc (sub_pos.mpr (hs.1.trans hs.2.1))
    hs.2.2.2.2.2.2.2.2.2.2 (lcPeakTime γ T) t_lc
  have hle : lcLowerEnergy V γ T (γ t_lc 0) ≤ lienardTotalEnergy V (γ t_lc) := by
    rw [congrArg (lienardTotalEnergy V) hts]
    rcases le_or_gt s (lcTroughTime γ T) with hle | hgt
    · rw [lcLowerEnergy_def, lcLowerTime_eq_of_mem hL hγ hxm ⟨hm.1, hle⟩ (hts ▸ rfl)]
    · rw [← lcUpperTime_eq_of_mem hL hγ hxm ⟨hgt.le, by linarith [hm.2]⟩ (hts ▸ rfl),
        ← lcUpperEnergy_def]
      exact (eq_or_lt_of_le (le_limitCycleMaxAmp hγ t_lc)).elim
        (fun hm ↦ by rw [hm, (lcLower_maxAmp hL hγ).2.2, lcUpperEnergy_maxAmp hL hγ]) fun hl ↦
        have hlu := lcLowerEnergy_lt_lcUpperEnergy hL hb hγ ⟨hxf_b, hl⟩; (hlu.1.trans hlu.2).le
  rw [lowerTotalWork_def, htraj.totalExternalWork_eq (hL.contDiff_V.differentiable (by norm_num)),
    ← hxf, div_div_eq_mul_div, mul_comm _ μ]
  linarith [hxf ▸ hle, min_nonConservativeWork_le_of_isDrivenLienardTraj hL.mu_pos.le htf
    hL.contDiff_h.continuous hL.even_h hb htraj hdom]

/-- **Non-optimality of `MT3` (`x = b`)** whenever `b < x₁₀` and `b < x_LC^{max}`:
`W_lo'(x) < 0` near `b⁺`, so `∃ x ∈ (b, min x₁₀ x_LC^{max})` with `W_lo(x) < W_lo(b)`. -/
theorem lowerTotalWork_not_min_at_root {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    (hbm : b < limitCycleMaxAmp γ) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : b < x₀ 0)
    {sf : ℝ} (hsf : 0 < sf) :
    ∃ x ∈ Ioo b (min (x₀ 0) (limitCycleMaxAmp γ)),
      lowerTotalWork h V b γ T x₀ sf x < lowerTotalWork h V b γ T x₀ sf b := by
  set u := min (x₀ 0) (limitCycleMaxAmp γ); have hh_p := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  let q : ℝ → ℝ := fun x ↦ -μ * Real.sqrt (h x) * lcLowerVel γ T x +
    2 * (lienardG h b x - lienardG h b (x₀ 0)) / sf
  have hqb : q b < 0 := by
    have := (pos_lienardG_iff_of_le hb.pos hL.contDiff_h.continuous hh_p hx₀.le).mpr hx₀
    simpa [q, hb.root, lienardG_at_root hb.pos] using
      div_neg_of_neg_of_pos (by linarith : 2 * (0 - lienardG h b (x₀ 0)) < 0) hsf
  have hqc : ContinuousAt q b := ((continuousAt_const.mul (Real.continuous_sqrt.comp
    hL.contDiff_h.continuous).continuousAt).mul ((((ODE.continuous_iff_coord.mp
      hγ.continuous).2.comp_continuousOn (continuousOn_lcLowerTime hL hγ)).congr fun _ _ ↦
      lcLowerVel_apply γ T _).continuousAt (Icc_mem_nhds ((limitCycleMinAmp_neg hL hγ).trans
      hb.pos) hbm))).add ((((continuous_lienardG hL.contDiff_h.continuous hb).continuousAt.sub
      continuousAt_const).const_mul 2).div_const sf)
  obtain ⟨δ, hδ, hq_neg⟩ := Metric.mem_nhds_iff.mp (hqc.eventually (Iio_mem_nhds hqb))
  set x := b + min (δ / 2) ((u - b) / 2)
  have hx_lo : b < x :=
    lt_add_of_pos_right _ (lt_min (half_pos hδ) (half_pos (sub_pos.mpr (lt_min hx₀ hbm))))
  have hx_hi : x < u := by linarith [min_le_right (δ / 2) ((u - b) / 2)]
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope _ _ hx_lo ((continuousOn_lowerTotalWork hL hγ
    hb x₀ sf).mono (Icc_subset_Icc_right (hx_hi.le.trans (min_le_right _ _)))) fun z hz ↦
    hasDerivAt_lowerTotalWork hL hγ hb x₀ sf
      (mem_amp_Ioo_of_root hL hγ hb hz.1 (hz.2.trans (hx_hi.trans_le (min_le_right _ _))))
  have hdn := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (hh_p c hc.1)) (hq_neg <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    linarith [hc.2, min_le_left (δ / 2) ((u - b) / 2)])
  have hq_eq : Real.sqrt (h c) * q c = -μ * h c * lcLowerVel γ T c +
      2 * (lienardG h b c - lienardG h b (x₀ 0)) * Real.sqrt (h c) / sf := by
    dsimp [q]; linear_combination -μ * lcLowerVel γ T c * Real.mul_self_sqrt (hh_p c hc.1).le
  rw [hq_eq, hce, div_lt_iff₀ (sub_pos.mpr hx_lo), zero_mul] at hdn
  exact ⟨x, ⟨hx_lo, hx_hi⟩, sub_neg.mp hdn⟩

private lemma root_lt_of_isMinOn_lowerTotalWork {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (hbm : b < limitCycleMaxAmp γ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : b < x₀ 0) {sf x_opt : ℝ} (hsf : 0 < sf)
    (hx : x_opt ∈ Icc b (limitCycleMaxAmp γ))
    (hmin : IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt) :
    b < x_opt :=
  let ⟨_, hm, hlt⟩ := lowerTotalWork_not_min_at_root hL hb hγ hbm hx₀ hsf
  lt_of_le_of_ne hx.1 fun he ↦
    (hmin ⟨hm.1.le, hm.2.le.trans (min_le_right _ _)⟩).not_gt (he ▸ hlt)

/-- **Achievability of `minTotalWork`** on a symmetric `ODE.IsLienard` limit cycle for
`b < x₀₁`. -/
theorem minTotalWork_achievable {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf) (hx₀ : b < x₀ 0) :
    ∃ t_lc : ℝ, b < γ t_lc 0 ∧ γ t_lc 0 ≤ limitCycleMaxAmp γ ∧ γ t_lc 1 ≤ 0 ∧
      (∀ᶠ ε in 𝓝[>] 0,
        IsDrivenLienardTraj μ h V
          (smoothedELForce μ h V b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf ε) tf
          (smoothedELTraj h b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf ε) ∧
        smoothedELTraj h b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf ε 0 = x₀ ∧
        smoothedELTraj h b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf ε tf = γ t_lc ∧
        (∀ t ∈ Icc 0 tf,
          b < |smoothedELTraj h b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf ε t 0|)) ∧
      Tendsto (fun ε ↦ totalExternalWork
        (smoothedELForce μ h V b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf ε) tf
        (smoothedELTraj h b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf ε))
        (𝓝[>] 0) (𝓝 (minTotalWork h V b γ T x₀ (tf / μ))) := by
  have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  have hbm := (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1
  obtain ⟨x_opt, hx_mem, hx_min, hx_val⟩ :=
    exists_isMinOn_lowerTotalWork hL hγ_lc hb hbm.le x₀ (tf / μ)
  have hx_gt := root_lt_of_isMinOn_lowerTotalWork hL hb hγ_lc hbm hx₀
    (div_pos htf hL.mu_pos) hx_mem hx_min
  set t_lc := lcLowerTime γ T x_opt; have hh_p := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  have ht0 := (lcLowerTime_spec hL hγ_lc (mem_amp_Icc_of_root hL hγ_lc hb hx_mem.1 hx_mem.2)).2
  let F := smoothedELForce μ h V b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf
  let tr := smoothedELTraj h b (x₀ 0) (x₀ 1) (γ t_lc 0) (γ t_lc 1) tf
  have hev : ∀ᶠ ε in 𝓝[>] 0, IsDrivenLienardTraj μ h V (F ε) tf (tr ε) ∧
      tr ε 0 = x₀ ∧ tr ε tf = γ t_lc ∧ ∀ t ∈ Icc 0 tf, b < |tr ε t 0| :=
    ((smoothedELPos_strict_abs_gt (x₂₀ := x₀ 1) (x₂f := γ t_lc 1) hb.pos
      hL.contDiff_h.continuous hL.even_h hh_p (Or.inl ⟨hx₀, ht0 ▸ hx_gt⟩) htf).and
      (Ioo_mem_nhdsGT (half_pos htf))).mono fun ε ⟨hdom, hε⟩ ↦
      ⟨isDrivenLienardTraj_smoothedELTraj hb.pos hL.contDiff_h hL.even_h hh_p
        (hL.contDiff_V.of_le one_le_two) (Or.inl (Or.inl ⟨hx₀, ht0 ▸ hx_gt⟩)) htf hε.1 hε.2,
       (smoothedELTraj_zero hε.1).trans (ODE.vec2_eta x₀),
       (smoothedELTraj_tf hε.1 hε.2).trans (ODE.vec2_eta (γ t_lc)),
       fun t ht ↦ by dsimp only [tr]; rw [smoothedELTraj_apply, ODE.vec2_zero]; exact hdom t ht⟩
  have hmw : lcLowerEnergy V γ T x_opt - lienardTotalEnergy V x₀ +
      μ * elConstC1 h b (x₀ 0) (γ t_lc 0) tf ^ 2 * tf = minTotalWork h V b γ T x₀ (tf / μ) := by
    rw [← hx_val, lowerTotalWork_def, ht0, elConstC1_apply]; field_simp [hL.mu_pos.ne', htf.ne']
  refine ⟨t_lc, ht0 ▸ hx_gt, ht0 ▸ hx_mem.2, lcLowerVel_apply γ T x_opt ▸ lcLowerVel_nonpos
    hL hγ_lc ⟨(limitCycleMinAmp_neg hL hγ_lc).trans (hb.pos.trans hx_gt), hx_mem.2⟩, hev, hmw ▸
    ((tendsto_const_nhds.add (tendsto_nonConservativeWork_smoothedELTraj (μ := μ) (x₂₀ := x₀ 1)
      (x₂f := γ t_lc 1) hb.pos hL.contDiff_h.continuous hL.even_h hh_p
      (Or.inl (Or.inl ⟨hx₀, ht0 ▸ hx_gt⟩)) htf)).congr' (hev.mono fun ε hε ↦ by
        dsimp only [F, tr]; rw [hε.1.totalExternalWork_eq
          (hL.contDiff_V.differentiable (by norm_num)), hε.2.1, hε.2.2.1, lcLowerEnergy_def]))⟩

/-- Variational infimal total work over all admissible driven trajectories from `x₀` (`b < x₀₁`)
to `range γ` staying in `{b ≤ |x₁|}` equals `minTotalWork`. -/
theorem sInf_totalExternalWork_eq_minTotalWork {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf) (hx₀ : b < x₀ 0) :
    sInf {W : ℝ | ∃ F x t_lc, IsDrivenLienardTraj μ h V F tf x ∧ x 0 = x₀ ∧ x tf = γ t_lc ∧
      (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = totalExternalWork F tf x} =
      minTotalWork h V b γ T x₀ (tf / μ) := by
  have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  obtain ⟨t_lc, -, -, -, hev, hlim⟩ := minTotalWork_achievable hL hb hγ htf hx₀
  have hS_lb : ∀ W ∈ {W : ℝ | ∃ F x t_lc, IsDrivenLienardTraj μ h V F tf x ∧ x 0 = x₀ ∧
      x tf = γ t_lc ∧ (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = totalExternalWork F tf x},
      minTotalWork h V b γ T x₀ (tf / μ) ≤ W := by
    rintro W ⟨F, x, tl, ht, hx0, hxf, hdom, rfl⟩
    simpa [hx0] using minTotalWork_le_of_dissipative hL hb hγ_lc htf ht (hx0 ▸ hx₀.le) hxf hdom
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_) (le_csInf (hev.exists.elim
    fun _ h ↦ ⟨_, _, _, t_lc, h.1, h.2.1, h.2.2.1, fun t ht ↦ (h.2.2.2 t ht).le, rfl⟩) hS_lb)
  obtain ⟨ε, hε_d, hε_lt⟩ := (hev.and (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _
    hδ)))).exists
  exact (csInf_le ⟨_, hS_lb⟩ ⟨_, _, t_lc, hε_d.1, hε_d.2.1, hε_d.2.2.1,
    fun t ht ↦ (hε_d.2.2.2 t ht).le, rfl⟩).trans_lt hε_lt

/-! ### 3. Inside Regime (`b < x₁₀ ≤ x_LC^{max}` and `x₁₀ = b`) -/

/-- **Non-optimality of `x₁₀`** in the inside regime `b < x₁₀ ≤ x_LC^{max}`:
for `x₁₀ < x_LC^{max}` via `W_lo'(x₁₀) > 0`, and for `x₁₀ = x_LC^{max}` via Cauchy–Schwarz along
`γ` on `[lcPeakTime γ T, lcPeakTime γ T + ε]`. -/
theorem lowerTotalWork_not_min_at_x0 {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_lo : b < x₀ 0) (hx_hi : x₀ 0 ≤ limitCycleMaxAmp γ)
    {sf : ℝ} (hsf : 0 < sf) :
    ∃ x ∈ Ioo b (x₀ 0),
      lowerTotalWork h V b γ T x₀ sf x < lowerTotalWork h V b γ T x₀ sf (x₀ 0) := by
  have hh_p := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  rcases lt_or_eq_of_le hx_hi with hx_lt | hx_eq
  · have hx_ioo := mem_amp_Ioo_of_root hL hγ hb hx_lo hx_lt
    have hd := hasDerivAt_lowerTotalWork hL hγ hb x₀ sf hx_ioo
    rw [sub_self, mul_zero, zero_mul, zero_div, add_zero] at hd
    exact exists_lt_of_hasDerivAt_pos_left hx_lo hd (by
      nlinarith [mul_pos hL.mu_pos (hh_p (x₀ 0) hx_lo), lcLowerVel_neg_of_mem_Ioo hL hγ hx_ioo])
  · have hbm : b < limitCycleMaxAmp γ := hx_eq ▸ hx_lo
    set ε := min ((lcLowerTime γ T b - lcPeakTime γ T) / 2) (μ * sf / 2)
    have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr (lcPeakTime_lt_lcLowerTime_root hL hγ hb hbm)))
      (half_pos (mul_pos hL.mu_pos hsf))
    obtain ⟨⟨hx_gt, hx_lt⟩, htx⟩ := lcLowerTime_cut_spec hL hγ hb hbm (lt_add_of_pos_right _ hε)
      (by linarith [min_le_left ((lcLowerTime γ T b - lcPeakTime γ T) / 2) (μ * sf / 2)])
    set x := γ (lcPeakTime γ T + ε) 0
    obtain ⟨hfg, hfE⟩ := lc_branch_ftc_from_t1 hL hγ hb ⟨hx_gt.le, hx_lt.le⟩; rw [htx] at hfg hfE
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (a := lcPeakTime γ T)
      (b := lcPeakTime γ T + ε) (g := fun t ↦ Real.sqrt (h (γ t 0)) * (-γ t 1))
      (le_add_of_nonneg_right hε.le) (((continuous_sqrt_mul_neg_vel hL hγ).pow
        2).intervalIntegrable _ _)
    rw [add_sub_cancel_left, intervalIntegral.integral_congr fun t ht ↦ (branch_sq_and_nonneg hL
      hγ hb ⟨hx_gt.le, hx_lt.le⟩ (htx ▸ (uIcc_of_le (le_add_of_nonneg_right hε.le) ▸ ht))).2,
      hfg, hfE] at hcs
    have hΔE := sub_pos.mpr (lcLowerEnergy_lt_lcUpperEnergy hL hb hγ ⟨hx_gt.le, hx_lt⟩).1
    have h1 := ((pow_le_pow_left₀ (sub_nonneg.mpr ((strictMonoOn_lienardG_Ici hb.pos
      hL.contDiff_h.continuous hh_p).monotoneOn hx_gt.le hbm.le hx_lt.le)) hcs 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt (div_pos hΔE hL.mu_pos).le])).trans_lt
      (mul_lt_mul_of_pos_right ((min_le_right _ _).trans_lt (half_lt_self
        (mul_pos hL.mu_pos hsf))) (div_pos hΔE hL.mu_pos))
    rw [mul_comm μ sf, mul_assoc, mul_div_cancel₀ _ hL.mu_pos.ne',
      ← neg_sub (lienardG h b x), neg_sq] at h1
    refine ⟨x, ⟨hx_gt, hx_eq.symm ▸ hx_lt⟩, ?_⟩
    simp only [lowerTotalWork_def, hx_eq, sub_self, zero_pow two_ne_zero, zero_div, add_zero,
      (lcLower_maxAmp hL hγ).2.2]; linarith [(div_lt_iff₀' hsf).mpr h1]

/-- **Inside-regime optimality (`b < x₁₀ ≤ x_LC^{max}`)**: `lowerTotalWork` attains its global
minimum on `[b, x_LC^{max}]`, and every minimizer `x_opt` lies strictly inside `(b, x₁₀)` and
satisfies `MT2` (`\eqref{eq:WtotalTransVer2}`). -/
theorem exists_isMinOn_inside_Ioo_and_MT2 {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_lo : b < x₀ 0) (hx_hi : x₀ 0 ≤ limitCycleMaxAmp γ)
    {sf : ℝ} (hsf : 0 < sf) :
    (∃ x_opt ∈ Ioo b (x₀ 0),
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt ∧
      lowerTotalWork h V b γ T x₀ sf x_opt = minTotalWork h V b γ T x₀ sf ∧
      μ * lcLowerVel γ T x_opt =
        2 * (lienardG h b x_opt - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_opt))) ∧
    (∀ {x_opt : ℝ}, x_opt ∈ Icc b (limitCycleMaxAmp γ) →
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt →
      x_opt ∈ Ioo b (x₀ 0) ∧
        μ * lcLowerVel γ T x_opt =
          2 * (lienardG h b x_opt - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_opt))) := by
  have hbm := hx_lo.trans_le hx_hi
  suffices hall : ∀ {x_opt : ℝ}, x_opt ∈ Icc b (limitCycleMaxAmp γ) →
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt →
      x_opt ∈ Ioo b (x₀ 0) ∧ μ * lcLowerVel γ T x_opt =
        2 * (lienardG h b x_opt - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_opt)) from
    let ⟨x_opt, hx_mem, hmin, hval⟩ := exists_isMinOn_lowerTotalWork hL hγ hb hbm.le x₀ sf
    ⟨⟨x_opt, (hall hx_mem hmin).1, hmin, hval, (hall hx_mem hmin).2⟩, hall⟩
  intro x_opt hx hmin
  have hx_gt := root_lt_of_isMinOn_lowerTotalWork hL hb hγ hbm hx_lo hsf hx hmin
  have hx_lt : x_opt < x₀ 0 := lt_of_le_of_ne (le_of_not_gt fun hgt ↦ by
    have hle : _ ≤ _ := hmin ⟨hx_lo.le, hx_hi⟩
    simp only [lowerTotalWork_def, sub_self, zero_pow two_ne_zero, zero_div, add_zero] at hle
    linarith [strictMonoOn_lcLowerEnergy hL hb hγ ⟨hx_lo.le, hx_hi⟩ hx hgt,
      div_nonneg (sq_nonneg (lienardG h b x_opt - lienardG h b (x₀ 0))) hsf.le]) fun he ↦
    let ⟨_, hy, hy_lt⟩ := lowerTotalWork_not_min_at_x0 hL hb hγ hx_lo hx_hi hsf
    (hmin ⟨hy.1.le, hy.2.le.trans hx_hi⟩).not_gt (he ▸ hy_lt)
  exact ⟨⟨hx_gt, hx_lt⟩, mt2_of_isMinOn_Ioo hL hγ hb x₀ hsf ⟨hx_gt, hx_lt.trans_le hx_hi⟩ hmin⟩

/-- Short-time inside limit (`s_f → 0⁺`): `x_opt(s_f) → x₁₀` (Fig. 5). -/
theorem inside_min_tendsto_x0_as_sf_zero {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_lo : b < x₀ 0) (hx_hi : x₀ 0 ≤ limitCycleMaxAmp γ)
    {x_opt : ℝ → ℝ}
    (hmin : ∀ᶠ sf in 𝓝[>] 0, x_opt sf ∈ Icc b (limitCycleMaxAmp γ) ∧
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) (x_opt sf)) :
    Tendsto x_opt (𝓝[>] 0) (𝓝 (x₀ 0)) := by
  have hh_c := hL.contDiff_h.continuous; have hh_p := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  have hbm := hx_lo.trans_le hx_hi; set C := lcLowerEnergy V γ T (x₀ 0) - lcLowerEnergy V γ T b
  have hg_sq : ∀ᶠ sf in 𝓝[>] 0, (lienardG h b (x_opt sf) - lienardG h b (x₀ 0)) ^ 2 ≤ sf * C := by
    filter_upwards [hmin, self_mem_nhdsWithin] with sf ⟨hx_mem, hs_min⟩ (hsf : 0 < sf)
    have hle : _ ≤ _ := hs_min ⟨hx_lo.le, hx_hi⟩
    simp only [lowerTotalWork_def, sub_self, zero_pow two_ne_zero, zero_div, add_zero] at hle
    have hm := (strictMonoOn_lcLowerEnergy hL hb hγ).monotoneOn ⟨le_rfl, hbm.le⟩ hx_mem hx_mem.1
    exact ((div_le_iff₀ hsf).mp (by linarith)).trans_eq (mul_comm C sf)
  have hg_lim : Tendsto (fun sf ↦ lienardG h b (x_opt sf)) (𝓝[>] 0) (𝓝 (lienardG h b (x₀ 0))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [zero_mul]
          using ((continuous_mul_const C).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_sq).sqrt
  have hsm := (strictMonoOn_lienardG_Ici hb.pos hh_c hh_p).monotoneOn
  have hinv := ((continuousOn_lienardGInv hb.pos hh_c hh_p (Or.inl ⟨le_rfl,
    hbm.le⟩)).continuousWithinAt ⟨hsm le_rfl hx_lo.le hx_lo.le, hsm hx_lo.le hbm.le
    hx_hi⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg_lim, hmin.mono fun _ ⟨hx_mem, _⟩ ↦
      ⟨hsm le_rfl hx_mem.1 hx_mem.1, hsm hx_mem.1 hbm.le hx_mem.2⟩⟩)
  rw [lienardGInv_lienardG hb.pos hh_c hh_p (Or.inl ⟨le_rfl, hbm.le⟩) ⟨hx_lo.le, hx_hi⟩] at hinv
  exact hinv.congr' (hmin.mono fun _ ⟨hx_mem, _⟩ ↦
    lienardGInv_lienardG hb.pos hh_c hh_p (Or.inl ⟨le_rfl, hbm.le⟩) hx_mem)

private lemma min_tendsto_b_as_sf_atTop {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    (hbm : b < limitCycleMaxAmp γ) {x₀ : EuclideanSpace ℝ (Fin 2)} {x_opt : ℝ → ℝ}
    (hmin : ∀ᶠ sf in atTop, x_opt sf ∈ Icc b (limitCycleMaxAmp γ) ∧
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) (x_opt sf)) :
    Tendsto x_opt atTop (𝓝 b) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ hmin.mono fun _ ⟨hx, _⟩ ↦ ha.trans_le hx.1, fun a ha ↦ ?_⟩
  let y := min a (limitCycleMaxAmp γ); have hby : b < y := lt_min ha hbm
  have hE := sub_pos.mpr
    (strictMonoOn_lcLowerEnergy hL hb hγ ⟨le_rfl, hbm.le⟩ ⟨hby.le, min_le_right _ _⟩ hby)
  filter_upwards [hmin, eventually_gt_atTop (max 0 (lienardG h b (x₀ 0) ^ 2 /
    (lcLowerEnergy V γ T y - lcLowerEnergy V γ T b)))] with sf ⟨hx_mem, hs_min⟩ hsf
  have hsf0 : 0 < sf := (le_max_left _ _).trans_lt hsf
  have hle : _ ≤ _ := hs_min ⟨le_rfl, hbm.le⟩
  rw [lowerTotalWork_def, lowerTotalWork_def, lienardG_at_root hb.pos, zero_sub, neg_sq] at hle
  refine (lt_of_not_ge fun (hge : y ≤ x_opt sf) ↦ ?_).trans_le (min_le_left a _)
  linarith [(div_lt_iff₀' hsf0).mpr ((div_lt_iff₀ hE).mp ((le_max_right _ _).trans_lt hsf)),
    div_nonneg (sq_nonneg (lienardG h b (x_opt sf) - lienardG h b (x₀ 0))) hsf0.le,
    (strictMonoOn_lcLowerEnergy hL hb hγ).monotoneOn ⟨hby.le, min_le_right _ _⟩ hx_mem hge]

/-- Long-time inside limit (`s_f → ∞`): `x_opt(s_f) → b` (Fig. 5). -/
theorem inside_min_tendsto_b_as_sf_atTop {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_lo : b < x₀ 0) (hx_hi : x₀ 0 ≤ limitCycleMaxAmp γ)
    {x_opt : ℝ → ℝ}
    (hmin : ∀ᶠ sf in atTop, x_opt sf ∈ Icc b (limitCycleMaxAmp γ) ∧
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) (x_opt sf)) :
    Tendsto x_opt atTop (𝓝 b) :=
  min_tendsto_b_as_sf_atTop hL hb hγ (hx_lo.trans_le hx_hi) hmin

/-- Boundary case `x₁₀ = b`: `x = b` (`MT3`, `h(b) = 0`) is the strict unique minimizer of
`lowerTotalWork` on `[b, x_LC^{max}]` for all `s_f > 0`. -/
theorem lowerTotalWork_eq_b_min_at_root {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ 0 = b) {sf : ℝ} (hsf : 0 < sf) :
    (∀ x ∈ Ioc b (limitCycleMaxAmp γ),
      lowerTotalWork h V b γ T x₀ sf b < lowerTotalWork h V b γ T x₀ sf x) ∧
    (b ≤ limitCycleMaxAmp γ →
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) b ∧
      minTotalWork h V b γ T x₀ sf = lcLowerEnergy V γ T b - lienardTotalEnergy V x₀) := by
  have hstrict : ∀ x ∈ Ioc b (limitCycleMaxAmp γ),
      lowerTotalWork h V b γ T x₀ sf b < lowerTotalWork h V b γ T x₀ sf x := fun x hx ↦ by
    simp only [lowerTotalWork_def, hx₀, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
    linarith [strictMonoOn_lcLowerEnergy hL hb hγ ⟨le_rfl, hx.1.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩
      hx.1, div_nonneg (sq_nonneg (lienardG h b x - lienardG h b b)) hsf.le]
  refine ⟨hstrict, fun hbm ↦ ?_⟩
  have hm : IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) b := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun he ↦ he ▸ le_rfl) fun hgt ↦ (hstrict x ⟨hgt, hx.2⟩).le
  exact ⟨hm, (isMinOn_lowerTotalWork_eq_min hL hγ hb x₀ sf ⟨le_rfl, hbm⟩ hm).symm.trans
    (by simp [lowerTotalWork_def, hx₀])⟩

/-! ### 4. Outside Regime (`x_LC^{max} < x₁₀`), Phase Transition `s_f^*`, Reflection Duality -/

/-- Critical transition scaled time `s_f^*` separating boundary optimality (`MT1`, `x₁f =
x_LC^{max}` for `s_f < s_f^*`) from interior lower-branch optimality (`MT2`, `x₁f < x_LC^{max}`
for `s_f > s_f^*`): `s_f^* = inf_{x ∈ [b, x_LC^{max})} ΔG(x) / ΔE(x)`. -/
noncomputable def criticalTransitionSf (h V : ℝ → ℝ) (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (T x₁₀ : ℝ) : ℝ :=
  sInf ((fun x ↦ ((lienardG h b x - lienardG h b x₁₀) ^ 2 -
      (lienardG h b (limitCycleMaxAmp γ) - lienardG h b x₁₀) ^ 2) /
      (V (limitCycleMaxAmp γ) - lcLowerEnergy V γ T x)) '' Ico b (limitCycleMaxAmp γ))

theorem criticalTransitionSf_def (h V : ℝ → ℝ) (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (T x₁₀ : ℝ) :
    criticalTransitionSf h V b γ T x₁₀ =
      sInf ((fun x ↦ ((lienardG h b x - lienardG h b x₁₀) ^ 2 -
          (lienardG h b (limitCycleMaxAmp γ) - lienardG h b x₁₀) ^ 2) /
          (V (limitCycleMaxAmp γ) - lcLowerEnergy V γ T x)) '' Ico b (limitCycleMaxAmp γ)) := by
  unfold criticalTransitionSf; rfl

private noncomputable def critQuot (h V : ℝ → ℝ) (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (T x₁₀ x : ℝ) : ℝ :=
  ((lienardG h b x - lienardG h b x₁₀) ^ 2 -
    (lienardG h b (limitCycleMaxAmp γ) - lienardG h b x₁₀) ^ 2) /
    (V (limitCycleMaxAmp γ) - lcLowerEnergy V γ T x)

section CritQuotHelpers
variable {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
  {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
include hL hγ
private lemma lowerTotalWork_sub_maxAmp {b : ℝ} (hb : HasUniquePositiveRoot h b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {sf : ℝ} (hsf : sf ≠ 0) {x : ℝ}
    (hx : x ∈ Ico b (limitCycleMaxAmp γ)) :
    lowerTotalWork h V b γ T x₀ sf x - lowerTotalWork h V b γ T x₀ sf (limitCycleMaxAmp γ) =
      ((V (limitCycleMaxAmp γ) - lcLowerEnergy V γ T x) / sf) *
        (critQuot h V b γ T (x₀ 0) x - sf) := by
  rw [lowerTotalWork_def, lowerTotalWork_def, (lcLower_maxAmp hL hγ).2.2, critQuot]
  field_simp [hsf, (sub_pos.mpr (lcLowerEnergy_lt_lcUpperEnergy hL hb hγ hx).1).ne']; ring
private lemma critQuot_lower_bound_on_Ico {b : ℝ} (hb : HasUniquePositiveRoot h b)
    (hbm : b < limitCycleMaxAmp γ) {x₁₀ : ℝ} (hx_out : limitCycleMaxAmp γ < x₁₀)
    {t_cut K : ℝ} (ht_lo : lcPeakTime γ T < t_cut) (ht_hi : t_cut ≤ lcLowerTime γ T b)
    (hK : 0 < K) (hbd : ∀ t ∈ Icc (lcPeakTime γ T) t_cut, Real.sqrt (h (γ t 0)) * (-γ t 1) ≤ K) :
    ∀ x ∈ Ico (γ t_cut 0) (limitCycleMaxAmp γ),
      2 * (lienardG h b x₁₀ - lienardG h b (limitCycleMaxAmp γ)) / (μ * K) ≤
        critQuot h V b γ T x₁₀ x := fun x hx ↦ by
  set xm := limitCycleMaxAmp γ
  have hts := lcLowerTime_spec hL hγ (mem_amp_Icc_of_root hL hγ hb le_rfl hbm.le)
  have hcm : t_cut ∈ Icc (lcPeakTime γ T) (lcTroughTime γ T) := ⟨ht_lo.le, ht_hi.trans hts.1.2⟩
  have hx_b : b ≤ x :=
    (hts.2 ▸ (decomp_coord0_strictAnti hL hγ).antitoneOn hcm hts.1 ht_hi).trans hx.1
  have hxm := mem_amp_Icc_of_root hL hγ hb hx_b hx.2.le
  have htx_c : lcLowerTime γ T x ≤ t_cut := le_of_not_gt fun hlt ↦ by
    linarith [decomp_coord0_strictAnti hL hγ hcm (lcLowerTime_spec hL hγ hxm).1 hlt,
      (lcLowerTime_spec hL hγ hxm).2, hx.1]
  obtain ⟨hfg, hfE⟩ := lc_branch_ftc_from_t1 hL hγ hb ⟨hx_b, hx.2.le⟩
  have hi_le := intervalIntegral.integral_mono_on ((lcLower_maxAmp hL hγ).1 ▸
      strictAntiOn_lcLowerTime hL hγ hxm (maxAmp_mem_Icc hL hγ) hx.2).le
    ((continuous_h_vel_sq hL hγ).intervalIntegrable (μ := volume) _ _)
    (((continuous_sqrt_mul_neg_vel hL hγ).const_mul K).intervalIntegrable _ _) fun t ht ↦ by
      have hb' := branch_sq_and_nonneg hL hγ hb ⟨hx_b, hx.2.le⟩ ht
      rw [← hb'.2, sq]; exact mul_le_mul_of_nonneg_right (hbd t ⟨ht.1, ht.2.trans htx_c⟩) hb'.1
  rw [intervalIntegral.integral_const_mul, hfE, hfg] at hi_le
  have hg2 := strictMonoOn_lienardG_Ici hb.pos hL.contDiff_h.continuous
    (hasUniquePositiveRoot_iff.mp hb).2.2.2 hbm.le (hbm.le.trans hx_out.le) hx_out
  rw [critQuot, le_div_iff₀ (sub_pos.mpr (lcLowerEnergy_lt_lcUpperEnergy hL hb hγ
      ⟨hx_b, hx.2⟩).1), div_mul_eq_mul_div, div_le_iff₀ (mul_pos hL.mu_pos hK)]
  nlinarith [(div_le_iff₀ hL.mu_pos).mp hi_le, hg2, mul_pos hL.mu_pos hK,
    sq_nonneg (lienardG h b x - lienardG h b xm)]
end CritQuotHelpers

/-- Positivity of `0 < criticalTransitionSf` for `x_LC^{max} < x₁₀`. -/
theorem criticalTransitionSf_pos {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsSymmLienardLimitCycle μ h V γ T)
    {x₁₀ : ℝ} (hx_out : limitCycleMaxAmp γ < x₁₀) :
    0 < criticalTransitionSf h V b γ T x₁₀ := by
  have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  have hbm := (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1
  have ht1_tb := lcPeakTime_lt_lcLowerTime_root hL hγ_lc hb hbm
  obtain ⟨t_M, _, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨lcPeakTime γ T, left_mem_Icc.mpr ht1_tb.le⟩
    (continuous_sqrt_mul_neg_vel hL hγ_lc).continuousOn
  have hK : 0 < Real.sqrt (h (γ t_M 0)) * (-γ t_M 1) + 1 := by
    have := hM ⟨le_rfl, ht1_tb.le⟩; simp [(hcd_spec hL hγ_lc).2.2.2.2.2.1] at this; linarith
  have hq := critQuot_lower_bound_on_Ico hL hγ_lc hb hbm hx_out ht1_tb le_rfl hK
    fun t ht ↦ (hM ht).trans (lt_add_one _).le
  rw [(lcLowerTime_spec hL hγ_lc (mem_amp_Icc_of_root hL hγ_lc hb le_rfl hbm.le)).2] at hq
  refine criticalTransitionSf_def h V b γ T x₁₀ ▸ (div_pos (mul_pos two_pos (sub_pos.mpr
    (strictMonoOn_lienardG_Ici hb.pos hL.contDiff_h.continuous
      (hasUniquePositiveRoot_iff.mp hb).2.2.2 hbm.le (hbm.le.trans hx_out.le) hx_out)))
    (mul_pos hL.mu_pos hK)).trans_le
    (le_csInf ⟨_, ⟨b, ⟨le_rfl, hbm⟩, rfl⟩⟩ fun _ ⟨x, hx, he⟩ ↦ he ▸ hq x hx)

private lemma criticalTransitionSf_le_of_mem {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsSymmLienardLimitCycle μ h V γ T) {x₁₀ : ℝ} (hx_out : limitCycleMaxAmp γ < x₁₀)
    {x : ℝ} (hx : x ∈ Ico b (limitCycleMaxAmp γ)) :
    criticalTransitionSf h V b γ T x₁₀ ≤ critQuot h V b γ T x₁₀ x :=
  criticalTransitionSf_def h V b γ T x₁₀ ▸ csInf_le (by_contra fun hn ↦
    ((criticalTransitionSf_def h V b γ T x₁₀ ▸ criticalTransitionSf_pos hL hb hγ hx_out).trans_eq
      (Real.sInf_of_not_bddBelow hn)).false) ⟨x, hx, rfl⟩

private lemma isMinOn_maxAmp_of_le_critSf {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsSymmLienardLimitCycle μ h V γ T) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx_out : limitCycleMaxAmp γ < x₀ 0) {sf : ℝ} (hsf_pos : 0 < sf)
    (hsf_le : sf ≤ criticalTransitionSf h V b γ T (x₀ 0)) :
    IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) (limitCycleMaxAmp γ) :=
  fun _ hx ↦ (eq_or_lt_of_le hx.2).elim (fun he ↦ he ▸ le_rfl) fun hlt ↦ sub_nonneg.mp <|
    (lowerTotalWork_sub_maxAmp hL (isSymmLienardLimitCycle_iff.mp hγ).1 hb x₀ hsf_pos.ne'
      ⟨hx.1, hlt⟩).symm ▸ mul_nonneg (div_pos (sub_pos.mpr (lcLowerEnergy_lt_lcUpperEnergy hL hb
        (isSymmLienardLimitCycle_iff.mp hγ).1 ⟨hx.1, hlt⟩).1) hsf_pos).le
      (sub_nonneg.mpr (hsf_le.trans (criticalTransitionSf_le_of_mem hL hb hγ hx_out ⟨hx.1, hlt⟩)))

/-- **Attainment of `s_f^*`**: `∃ x_cut ∈ (b, x_LC^{max})` and `∃ x* ∈ (b, x_cut)` attaining
`s_f^* = ΔG(x*) / ΔE(x*)` with `Q(x) > s_f^*` on `[x_cut, x_LC^{max})`. -/
theorem criticalTransitionSf_attained {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsSymmLienardLimitCycle μ h V γ T)
    {x₁₀ : ℝ} (hx_out : limitCycleMaxAmp γ < x₁₀) :
    ∃ x_cut ∈ Ioo b (limitCycleMaxAmp γ),
      (∀ x ∈ Ico x_cut (limitCycleMaxAmp γ),
        criticalTransitionSf h V b γ T x₁₀ <
          ((lienardG h b x - lienardG h b x₁₀) ^ 2 -
            (lienardG h b (limitCycleMaxAmp γ) - lienardG h b x₁₀) ^ 2) /
            (V (limitCycleMaxAmp γ) - lcLowerEnergy V γ T x)) ∧
      ∃ x_star ∈ Ioo b x_cut,
        criticalTransitionSf h V b γ T x₁₀ =
          ((lienardG h b x_star - lienardG h b x₁₀) ^ 2 -
            (lienardG h b (limitCycleMaxAmp γ) - lienardG h b x₁₀) ^ 2) /
            (V (limitCycleMaxAmp γ) - lcLowerEnergy V γ T x_star) := by
  have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1; set xm := limitCycleMaxAmp γ
  have hbm := (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1; let Q := critQuot h V b γ T x₁₀
  have hQb : 0 < Q b := (criticalTransitionSf_pos hL hb hγ hx_out).trans_le
    (criticalTransitionSf_le_of_mem hL hb hγ hx_out ⟨le_rfl, hbm⟩)
  have hh_c := hL.contDiff_h.continuous; have hh_p := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  have hg_mo := strictMonoOn_lienardG_Ici hb.pos hh_c hh_p hbm.le (hbm.le.trans hx_out.le) hx_out
  set ε₀ := (lienardG h b x₁₀ - lienardG h b xm) / (μ * Q b)
  have hε₀ : 0 < ε₀ := div_pos (sub_pos.mpr hg_mo) (mul_pos hL.mu_pos hQb)
  set t₁ := lcPeakTime γ T; set t_b := lcLowerTime γ T b
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhds_iff.mp (((continuous_sqrt_mul_neg_vel hL
    hγ_lc).continuousAt (x := t₁)).eventually (Iio_mem_nhds (a := ε₀) <| by
      simpa [t₁, (hcd_spec hL hγ_lc).2.2.2.2.2.1] using hε₀))
  set t_cut := t₁ + min (δ / 2) ((t_b - t₁) / 2)
  have ht1_cut : t₁ < t_cut := lt_add_of_pos_right _ (lt_min (half_pos hδ)
    (half_pos (sub_pos.mpr (lcPeakTime_lt_lcLowerTime_root hL hγ_lc hb hbm))))
  have hcut_tb : t_cut < t_b := by linarith [min_le_right (δ / 2) ((t_b - t₁) / 2)]
  obtain ⟨⟨hx_cut_gt, hx_cut_lt⟩, -⟩ := lcLowerTime_cut_spec hL hγ_lc hb hbm ht1_cut hcut_tb
  have hQb_cut : ∀ x ∈ Ico (γ t_cut 0) xm, Q b < Q x := fun x hx ↦ by
    have hraw := critQuot_lower_bound_on_Ico hL hγ_lc hb hbm hx_out ht1_cut hcut_tb.le hε₀
      fun t ht ↦ (hδ_lt <| by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg
        (sub_nonneg.mpr ht.1)]; linarith [ht.2, min_le_left (δ / 2) ((t_b - t₁) / 2)]).le
    rw [show 2 * (lienardG h b x₁₀ - lienardG h b xm) / (μ * ε₀) = 2 * Q b by
      dsimp only [ε₀, xm]; field_simp [hL.mu_pos.ne', hQb.ne', (sub_pos.mpr hg_mo).ne']] at hraw
    exact (by linarith : Q b < 2 * Q b).trans_le (hraw x hx)
  obtain ⟨y, hy_mem, hy_lt⟩ := lowerTotalWork_not_min_at_root hL hb hγ_lc hbm
    (x₀ := ODE.vec2 x₁₀ 0) (by simpa [ODE.vec2_zero] using hbm.trans hx_out) hQb
  have hy_ioo : y ∈ Ico b xm := ⟨hy_mem.1.le, hy_mem.2.trans_le (min_le_right _ _)⟩
  have hy_eq : Q y < Q b := by
    have hdb := lowerTotalWork_sub_maxAmp hL hγ_lc hb (ODE.vec2 x₁₀ 0) hQb.ne' ⟨le_rfl, hbm⟩
    have hdy := lowerTotalWork_sub_maxAmp hL hγ_lc hb (ODE.vec2 x₁₀ 0) hQb.ne' hy_ioo
    simp only [ODE.vec2_zero] at hdb hdy; rw [sub_self, mul_zero] at hdb
    nlinarith [div_pos (sub_pos.mpr (lcLowerEnergy_lt_lcUpperEnergy hL hb hγ_lc hy_ioo).1) hQb]
  have hQc : ContinuousOn Q (Icc b (γ t_cut 0)) :=
    ((((continuous_lienardG hh_c hb).sub continuous_const).pow 2).sub continuous_const
      |>.continuousOn.div (continuousOn_const.sub ((continuousOn_lcLowerEnergy hL hγ_lc).mono
        (Icc_subset_Icc ((limitCycleMinAmp_neg hL hγ_lc).trans hb.pos).le hx_cut_lt.le)))
      fun x hx ↦ (sub_pos.mpr (lcLowerEnergy_lt_lcUpperEnergy hL hb hγ_lc
        ⟨hx.1, hx.2.trans_lt hx_cut_lt⟩).1).ne')
  obtain ⟨x_star, hx_sm, hx_smin⟩ := isCompact_Icc.exists_isMinOn ⟨b, ⟨le_rfl, hx_cut_gt.le⟩⟩ hQc
  have hx_sy : Q x_star ≤ Q y :=
    hx_smin ⟨hy_ioo.1, (lt_of_not_ge fun hge ↦ by linarith [hQb_cut y ⟨hge, hy_ioo.2⟩]).le⟩
  have hx_sioo : x_star ∈ Ioo b (γ t_cut 0) :=
    ⟨lt_of_le_of_ne hx_sm.1 fun he ↦ by linarith [he ▸ hx_sy, hy_eq],
     lt_of_le_of_ne hx_sm.2 fun he ↦
       by linarith [he ▸ hx_sy, hy_eq, hQb_cut _ ⟨le_rfl, hx_cut_lt⟩]⟩
  have hsf_eq : criticalTransitionSf h V b γ T x₁₀ = Q x_star := le_antisymm
    (criticalTransitionSf_le_of_mem hL hb hγ hx_out ⟨hx_sioo.1.le, hx_sioo.2.trans hx_cut_lt⟩)
    (criticalTransitionSf_def h V b γ T x₁₀ ▸ le_csInf ⟨_, ⟨b, ⟨le_rfl, hbm⟩, rfl⟩⟩
      fun _ ⟨x, hx, he⟩ ↦ he ▸ (le_or_gt x (γ t_cut 0)).elim (fun hle ↦ hx_smin ⟨hx.1, hle⟩)
        fun hgt ↦ (hx_sy.trans_lt (hy_eq.trans (hQb_cut x ⟨hgt.le, hx.2⟩))).le)
  exact ⟨γ t_cut 0, ⟨hx_cut_gt, hx_cut_lt⟩, fun x hx ↦ hsf_eq.symm ▸
    hx_sy.trans_lt (hy_eq.trans (hQb_cut x hx)), x_star, hx_sioo, hsf_eq⟩

/-- **Pre-transition outside regime (`0 < s_f < s_f^*`)**: `x_LC^{max}` (`MT1`, `x₂f = 0`) is the
strict unique minimizer of `lowerTotalWork` on `[b, x_LC^{max}]`. -/
theorem outside_lt_critical_unique_MT1 {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsSymmLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_out : limitCycleMaxAmp γ < x₀ 0)
    {sf : ℝ} (hsf_pos : 0 < sf) (hsf_lt : sf < criticalTransitionSf h V b γ T (x₀ 0)) :
    (∀ x ∈ Ico b (limitCycleMaxAmp γ),
      lowerTotalWork h V b γ T x₀ sf (limitCycleMaxAmp γ) < lowerTotalWork h V b γ T x₀ sf x) ∧
    IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) (limitCycleMaxAmp γ) ∧
    lcLowerVel γ T (limitCycleMaxAmp γ) = 0 ∧
    minTotalWork h V b γ T x₀ sf =
      V (limitCycleMaxAmp γ) - lienardTotalEnergy V x₀ +
        (lienardG h b (limitCycleMaxAmp γ) - lienardG h b (x₀ 0)) ^ 2 / sf := by
  let hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  have hmin := isMinOn_maxAmp_of_le_critSf hL hb hγ hx_out hsf_pos hsf_lt.le
  have hval := isMinOn_lowerTotalWork_eq_min hL hγ_lc hb x₀ sf
    ⟨(root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1.le, le_rfl⟩ hmin
  rw [lowerTotalWork_def, (lcLower_maxAmp hL hγ_lc).2.2] at hval
  refine ⟨fun x hx ↦ sub_pos.mp <| (lowerTotalWork_sub_maxAmp hL hγ_lc hb x₀ hsf_pos.ne'
    hx).symm ▸ mul_pos (div_pos (sub_pos.mpr (lcLowerEnergy_lt_lcUpperEnergy hL hb hγ_lc hx).1)
    hsf_pos) (sub_pos.mpr (hsf_lt.trans_le (criticalTransitionSf_le_of_mem hL hb hγ hx_out hx))),
    hmin, (lcLower_maxAmp hL hγ_lc).2.1, hval.symm⟩

/-- **Coexistence at the critical scaled time (`s_f = s_f^*`)**: both `x_LC^{max}` (`MT1`) and an
interior point `x* ∈ (b, x_LC^{max})` (`MT2`) achieve `minTotalWork`. -/
theorem outside_at_critical_coexistence {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsSymmLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_out : limitCycleMaxAmp γ < x₀ 0) :
    let sf := criticalTransitionSf h V b γ T (x₀ 0)
    ∃ x_star ∈ Ioo b (limitCycleMaxAmp γ),
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) (limitCycleMaxAmp γ) ∧
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_star ∧
      lowerTotalWork h V b γ T x₀ sf (limitCycleMaxAmp γ) = minTotalWork h V b γ T x₀ sf ∧
      lowerTotalWork h V b γ T x₀ sf x_star = minTotalWork h V b γ T x₀ sf ∧
      lcLowerVel γ T (limitCycleMaxAmp γ) = 0 ∧
      μ * lcLowerVel γ T x_star =
        2 * (lienardG h b x_star - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_star)) := by
  intro sf; have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  have hsf_pos := criticalTransitionSf_pos hL hb hγ hx_out
  obtain ⟨x_cut, hx_cut, _, x_star, hx_star, hsf_eq⟩ :=
    criticalTransitionSf_attained hL hb hγ hx_out
  have hx_sioo : x_star ∈ Ioo b (limitCycleMaxAmp γ) := ⟨hx_star.1, hx_star.2.trans hx_cut.2⟩
  have hmin_max := isMinOn_maxAmp_of_le_critSf hL hb hγ hx_out hsf_pos le_rfl
  have heq : lowerTotalWork h V b γ T x₀ sf x_star =
      lowerTotalWork h V b γ T x₀ sf (limitCycleMaxAmp γ) := by
    have hd := lowerTotalWork_sub_maxAmp hL hγ_lc hb x₀ hsf_pos.ne' (Ioo_subset_Ico_self hx_sioo)
    dsimp only [sf] at hd; rw [critQuot, ← hsf_eq, sub_self, mul_zero] at hd; linarith
  have hmin_star : IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ))
      x_star := fun _ hx ↦ heq.symm ▸ hmin_max hx
  exact ⟨x_star, hx_sioo, hmin_max, hmin_star, isMinOn_lowerTotalWork_eq_min hL hγ_lc hb x₀ sf
      ⟨(root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1.le, le_rfl⟩ hmin_max,
    isMinOn_lowerTotalWork_eq_min hL hγ_lc hb x₀ sf (Ioo_subset_Icc_self hx_sioo) hmin_star,
    (lcLower_maxAmp hL hγ_lc).2.1, mt2_of_isMinOn_Ioo hL hγ_lc hb x₀ hsf_pos hx_sioo hmin_star⟩

/-- **Post-transition jump into `MT2` (`s_f > s_f^*`)**: there exists a fixed threshold
`x_ub ∈ (b, x_LC^{max})` such that for every `s_f > s_f^*`, every global minimizer `x_opt` jumps
strictly below `x_ub` (`x_opt ∈ (b, x_ub)`) and satisfies `MT2`. -/
theorem outside_gt_critical_jump_MT2 {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsSymmLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_out : limitCycleMaxAmp γ < x₀ 0) :
    ∃ x_ub ∈ Ioo b (limitCycleMaxAmp γ),
      ∀ {sf : ℝ}, criticalTransitionSf h V b γ T (x₀ 0) < sf →
        (∃ x_opt ∈ Ioo b x_ub,
          IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt ∧
          lowerTotalWork h V b γ T x₀ sf x_opt = minTotalWork h V b γ T x₀ sf ∧
          μ * lcLowerVel γ T x_opt =
            2 * (lienardG h b x_opt - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_opt))) ∧
        (∀ {x_opt : ℝ}, x_opt ∈ Icc b (limitCycleMaxAmp γ) →
          IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt →
          x_opt ∈ Ioo b x_ub ∧
            μ * lcLowerVel γ T x_opt =
              2 * (lienardG h b x_opt - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_opt))) := by
  have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  have hbm := (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1
  have hh_p := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  obtain ⟨x_star, hx_sioo, _, hmin_star, _, _, _, hmt2_star⟩ :=
    outside_at_critical_coexistence hL hb hγ (x₀ := x₀) hx_out
  set sf_c := criticalTransitionSf h V b γ T (x₀ 0)
  have hsf_c := criticalTransitionSf_pos hL hb hγ hx_out
  refine ⟨x_star, hx_sioo, fun {sf} hsf_gt ↦ ?_⟩
  have hsf_pos := hsf_c.trans hsf_gt; have hsq := Real.sqrt_pos.mpr (hh_p x_star hx_sioo.1)
  have hinv_neg : sf⁻¹ - sf_c⁻¹ < 0 := sub_neg.mpr (inv_strictAnti₀ hsf_c hsf_gt)
  have hsm := strictMonoOn_lienardG_Ici hb.pos hL.contDiff_h.continuous hh_p
  have hpos : 0 < -μ * h x_star * lcLowerVel γ T x_star +
      2 * (lienardG h b x_star - lienardG h b (x₀ 0)) * Real.sqrt (h x_star) / sf := by
    rw [show -μ * h x_star * lcLowerVel γ T x_star =
      -(h x_star * (μ * lcLowerVel γ T x_star)) by ring, hmt2_star]
    nth_rw 1 [← Real.sq_sqrt (hh_p x_star hx_sioo.1).le]
    convert mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos two_pos hsq) (sub_neg.mpr
      (hsm hx_sioo.1.le (hbm.le.trans hx_out.le) (hx_sioo.2.trans hx_out)))) hinv_neg using 1
    field_simp [hsf_c.ne', hsq.ne', hsf_pos.ne']; ring
  obtain ⟨z, hz_mem, hz_lt⟩ := exists_lt_of_hasDerivAt_pos_left hx_sioo.1
    (hasDerivAt_lowerTotalWork hL hγ_lc hb x₀ sf
      (mem_amp_Ioo_of_root hL hγ_lc hb hx_sioo.1 hx_sioo.2)) hpos
  suffices hall : ∀ {x_opt : ℝ}, x_opt ∈ Icc b (limitCycleMaxAmp γ) →
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) x_opt →
      x_opt ∈ Ioo b x_star ∧ μ * lcLowerVel γ T x_opt =
        2 * (lienardG h b x_opt - lienardG h b (x₀ 0)) / (sf * Real.sqrt (h x_opt)) from
    let ⟨x_opt, hx_mem, hmin, hval⟩ := exists_isMinOn_lowerTotalWork hL hγ_lc hb hbm.le x₀ sf
    ⟨⟨x_opt, (hall hx_mem hmin).1, hmin, hval, (hall hx_mem hmin).2⟩, hall⟩
  intro x_opt hx_mem hmin
  have hx_gt := root_lt_of_isMinOn_lowerTotalWork hL hb hγ_lc hbm
    (hx_out.trans_le' hbm.le) hsf_pos hx_mem hmin
  have hx_lt_s : x_opt < x_star := lt_of_le_of_ne (le_of_not_gt fun hgt ↦ by
    have hmc : _ ≤ _ := hmin_star ⟨hx_sioo.1.le.trans hgt.le, hx_mem.2⟩
    have hms : _ ≤ _ := hmin (Ioo_subset_Icc_self hx_sioo)
    simp only [lowerTotalWork_def, div_eq_mul_inv] at hmc hms
    nlinarith [mul_lt_mul_of_neg_left (show (lienardG h b x_opt - lienardG h b (x₀ 0)) ^ 2 <
        (lienardG h b x_star - lienardG h b (x₀ 0)) ^ 2 from by
      { nlinarith [hsm hx_sioo.1.le hx_mem.1 hgt,
          hsm hx_mem.1 (hbm.le.trans hx_out.le) (hx_mem.2.trans_lt hx_out)] }) hinv_neg])
    fun heq ↦ (hmin ⟨hz_mem.1.le, hz_mem.2.le.trans hx_sioo.2.le⟩).not_gt (heq ▸ hz_lt)
  exact ⟨⟨hx_gt, hx_lt_s⟩, mt2_of_isMinOn_Ioo hL hγ_lc hb x₀ hsf_pos
    ⟨hx_gt, hx_lt_s.trans hx_sioo.2⟩ hmin⟩

/-- **Continuity of `minTotalWork` in `s_f` on `(0, ∞)`** (continuous across `s_f^*`, confirming a
first-order phase transition in the order parameter `x₁f^{opt}`). -/
theorem continuousOn_minTotalWork {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T)
    (hbm : b ≤ limitCycleMaxAmp γ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun sf ↦ minTotalWork h V b γ T x₀ sf) (Ioi 0) := by
  set M := max ((lienardG h b b - lienardG h b (x₀ 0)) ^ 2)
    ((lienardG h b (limitCycleMaxAmp γ) - lienardG h b (x₀ 0)) ^ 2)
  have hsm := (strictMonoOn_lienardG_Ici hb.pos hL.contDiff_h.continuous
    (hasUniquePositiveRoot_iff.mp hb).2.2.2).monotoneOn
  have hbound : ∀ s₁ s₂ : ℝ, minTotalWork h V b γ T x₀ s₁ - minTotalWork h V b γ T x₀ s₂ ≤
      M * |s₁⁻¹ - s₂⁻¹| := fun s₁ s₂ ↦ by
    obtain ⟨x₂, hx₂, _, hx₂_val⟩ := exists_isMinOn_lowerTotalWork hL hγ hb hbm x₀ s₂
    refine (sub_le_sub_right (minTotalWork_le_of_mem hL hγ hb x₀ s₁ hx₂) _).trans ?_
    rw [← hx₂_val, lowerTotalWork_def, lowerTotalWork_def, add_sub_add_left_eq_sub,
      div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((le_total (lienardG h b x₂ - lienardG h b (x₀ 0)) 0).elim
        (fun _ ↦ le_trans (by nlinarith [hsm le_rfl hx₂.1 hx₂.1]) (le_max_left _ _))
        fun _ ↦ le_trans (by nlinarith [hsm hx₂.1 hbm hx₂.2]) (le_max_right _ _)) (abs_nonneg _))
  intro s₀ hs₀
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun s ↦ Real.norm_eq_abs _ ▸ abs_sub_le_iff.mpr
      ⟨hbound s s₀, abs_sub_comm s₀⁻¹ s⁻¹ ▸ hbound s₀ s⟩) ?_)
  simpa using ((continuousAt_inv₀ hs₀.ne').continuousWithinAt.sub_const s₀⁻¹).abs.const_mul M

/-- Long-time outside limit (`s_f → ∞`): `x_opt(s_f) → b` (Fig. 6). -/
theorem outside_min_tendsto_b_as_sf_atTop {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsSymmLienardLimitCycle μ h V γ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx_out : limitCycleMaxAmp γ < x₀ 0)
    {x_opt : ℝ → ℝ}
    (hmin : ∀ᶠ sf in atTop, x_opt sf ∈ Icc b (limitCycleMaxAmp γ) ∧
      IsMinOn (lowerTotalWork h V b γ T x₀ sf) (Icc b (limitCycleMaxAmp γ)) (x_opt sf)) :
    Tendsto x_opt atTop (𝓝 b) := by
  obtain ⟨_, hx_ub, hjump⟩ := outside_gt_critical_jump_MT2 hL hb hγ hx_out
  exact min_tendsto_b_as_sf_atTop hL hb (isSymmLienardLimitCycle_iff.mp hγ).1
    (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1
    ((hmin.and (eventually_gt_atTop (criticalTransitionSf h V b γ T (x₀ 0)))).mono
      fun _ ⟨⟨hx, hm⟩, hsf⟩ ↦
        ⟨⟨((hjump hsf).2 hx hm).1.1.le, ((hjump hsf).2 hx hm).1.2.le.trans hx_ub.2.le⟩, hm⟩)

/-- **Reflection duality for the negative initial branch (`x₀₁ ≤ -b`)**:
upper/lower branch symmetry on `[-x_LC^{max}, x_LC^{max}]`, infimal work equality with `-x₀`,
and reflection of optimal endpoints to the upper branch `(-x_opt, v_hi(-x_opt))`. -/
theorem totalWork_neg_branch_symm {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsSymmLienardLimitCycle μ h V γ T) :
    (∀ x ∈ Icc (-limitCycleMaxAmp γ) (limitCycleMaxAmp γ),
      γ (lcUpperTime γ T (-x)) = -γ (lcLowerTime γ T x) ∧
      lcUpperVel γ T (-x) = -lcLowerVel γ T x ∧
      lcUpperEnergy V γ T (-x) = lcLowerEnergy V γ T x) ∧
    (∀ {tf : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}, 0 < tf → x₀ 0 < -b →
      sInf {W : ℝ | ∃ F x t_lc, IsDrivenLienardTraj μ h V F tf x ∧ x 0 = x₀ ∧ x tf = γ t_lc ∧
        (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = totalExternalWork F tf x} =
        minTotalWork h V b γ T (-x₀) (tf / μ)) ∧
    (∀ {sf : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {x_opt : ℝ},
      x_opt ∈ Icc b (limitCycleMaxAmp γ) →
      lowerTotalWork h V b γ T (-x₀) sf x_opt =
        lcUpperEnergy V γ T (-x_opt) - lienardTotalEnergy V x₀ +
          (lienardG h b (-x_opt) - lienardG h b (x₀ 0)) ^ 2 / sf ∧
      0 ≤ lcUpperVel γ T (-x_opt) ∧
      (x_opt ∈ Ioo b (limitCycleMaxAmp γ) →
        0 < lcUpperVel γ T (-x_opt) ∧
        (μ * lcLowerVel γ T x_opt =
          2 * (lienardG h b x_opt - lienardG h b ((-x₀) 0)) / (sf * Real.sqrt (h x_opt)) →
          μ * lcUpperVel γ T (-x_opt) =
            2 * (lienardG h b (-x_opt) - lienardG h b (x₀ 0)) /
              (sf * Real.sqrt (h (-x_opt)))))) := by
  rcases isSymmLienardLimitCycle_iff.mp hγ with ⟨hγ_lc, hsymm⟩
  have hbm := (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1
  have hma := limitCycleMinAmp_eq_neg_maxAmp hγ; have hs := hcd_spec hL hγ_lc
  have hpt : ∀ x ∈ Icc (-limitCycleMaxAmp γ) (limitCycleMaxAmp γ),
      γ (lcUpperTime γ T (-x)) = -γ (lcLowerTime γ T x) := fun x hx ↦ by
    have hx_i : x ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ) := hma ▸ hx
    have hnx_i : -x ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ) :=
      hma ▸ ⟨neg_le_neg hx.2, (neg_le_neg hx.1).trans_eq (neg_neg _)⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_min
    · rw [lcLowerTime_eq_of_mem hL hγ_lc hx_i ⟨hs.1.le, le_rfl⟩ (hs.2.2.2.1.trans hma),
        lcUpperTime_eq_of_mem hL hγ_lc hnx_i ⟨hs.2.1.le, le_rfl⟩
          (by rw [hs.2.2.2.2.1, neg_neg]), ODE.vec2_ext_iff]
      simp [hs.2.2.2.2.1, hs.2.2.2.1, hma, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1]
    rcases eq_or_lt_of_le hx.2 with rfl | hx_max
    · rw [(lcLower_maxAmp hL hγ_lc).1, lcUpperTime_eq_of_mem hL hγ_lc hnx_i
          ⟨le_rfl, hs.2.1.le⟩ (hs.2.2.2.1.trans hma), ODE.vec2_ext_iff]
      simp [hs.2.2.2.1, hma, hs.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.1]
    obtain ⟨s, hs_eq⟩ := hsymm (γ (lcLowerTime γ T x)) ⟨_, rfl⟩
    obtain ⟨s', hs'_m, hss'⟩ := periodic_exists_mem_Icc (sub_pos.mpr (hs.1.trans hs.2.1))
      hs.2.2.2.2.2.2.2.2.2.2 (lcPeakTime γ T) s
    have hs'_eq : γ s' = -γ (lcLowerTime γ T x) := hss' ▸ hs_eq
    have hs'_gt2 : lcTroughTime γ T < s' := lt_of_not_ge fun hle ↦
      ((eq_or_lt_of_le hs'_m.1).elim (· ▸ hs.2.2.2.2.2.1.le) fun h1 ↦
        (eq_or_lt_of_le hle).elim (· ▸ hs.2.2.2.2.2.2.1.le) fun h2 ↦
          (hs.2.2.2.2.2.2.2.2.1 s' ⟨h1, h2⟩).le).not_gt <|
        by simpa [hs'_eq, ← lcLowerVel_apply] using
          lcLowerVel_neg_of_mem_Ioo hL hγ_lc (hma ▸ ⟨hx_min, hx_max⟩)
    rw [lcUpperTime_eq_of_mem hL hγ_lc hnx_i ⟨hs'_gt2.le, by linarith [hs'_m.2]⟩
      (by rw [hs'_eq, PiLp.neg_apply, (lcLowerTime_spec hL hγ_lc hx_i).2]), hs'_eq]
  have hvE : ∀ {x : ℝ}, x ∈ Icc (-limitCycleMaxAmp γ) (limitCycleMaxAmp γ) →
      lcUpperVel γ T (-x) = -lcLowerVel γ T x ∧
      lcUpperEnergy V γ T (-x) = lcLowerEnergy V γ T x := fun hx ↦
    ⟨by simp [lcUpperVel_apply, lcLowerVel_apply, hpt _ hx], by rw [lcUpperEnergy_def,
      lcLowerEnergy_def, hpt _ hx, lienardTotalEnergy_apply, lienardTotalEnergy_apply,
      PiLp.neg_apply, PiLp.neg_apply, hL.even_V, neg_sq]⟩
  refine ⟨fun x hx ↦ ⟨hpt x hx, hvE hx⟩, fun {tf x₀} htf hx₀ ↦ ?_, fun {sf x₀ x_opt} hx_m ↦ ?_⟩
  · let S : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun y₀ ↦ {W : ℝ | ∃ F x t_lc,
      IsDrivenLienardTraj μ h V F tf x ∧ x 0 = y₀ ∧ x tf = γ t_lc ∧
      (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = totalExternalWork F tf x}
    have href : ∀ {y₀}, S y₀ ⊆ S (-y₀) := by
      rintro y₀ _ ⟨F, x, tl, htraj, hx0, hxf, hdom, rfl⟩
      obtain ⟨tl', ht'⟩ := hsymm (γ tl) ⟨tl, rfl⟩
      rcases isDrivenLienardTraj_iff.mp htraj with ⟨htf0, hx_c, hFi, hnci, B, hode⟩
      exact ⟨-F, -x, tl', isDrivenLienardTraj_iff.mpr ⟨htf0, hx_c.neg, by simpa using hFi,
        by simpa [hL.even_h _] using hnci, B,
        fun t ht ↦ by simpa [ODE.drivenLienardField_neg] using (hode t ht).neg⟩,
        by simp [hx0], by simp [hxf, ht'], fun t ht ↦ by simpa using hdom t ht,
        by simp [totalExternalWork_apply]⟩
    exact (congrArg sInf (Subset.antisymm href (by simpa using @href (-x₀)))).trans
      (sInf_totalExternalWork_eq_minTotalWork hL hb hγ htf (by rw [PiLp.neg_apply]; linarith))
  · obtain ⟨hv_eq, hE_eq⟩ := hvE ⟨by linarith [hb.pos, hbm, hx_m.1], hx_m.2⟩
    refine ⟨by rw [lowerTotalWork_def, hE_eq, lienardTotalEnergy_apply, lienardTotalEnergy_apply,
        PiLp.neg_apply, PiLp.neg_apply, hL.even_V, neg_sq, lienardG_neg h b x_opt,
        lienardG_neg h b (x₀ 0)]; ring_nf, hv_eq ▸ neg_nonneg.mpr (lcLowerVel_nonpos hL hγ_lc
        ⟨(limitCycleMinAmp_neg hL hγ_lc).trans (hb.pos.trans_le hx_m.1), hx_m.2⟩),
      fun hx_ioo ↦ ⟨hv_eq ▸ neg_pos.mpr (lcLowerVel_neg_of_mem_Ioo hL hγ_lc
        (mem_amp_Ioo_of_root hL hγ_lc hb hx_ioo.1 hx_ioo.2)), fun hmt2 ↦ by rw [hv_eq, mul_neg,
        hmt2, PiLp.neg_apply, lienardG_neg h b (x₀ 0), lienardG_neg h b x_opt, hL.even_h]; ring⟩⟩

/-! ### 5. Explicit Polynomial Witness Non-Vacuity Verification -/

/-- Non-vacuity check on `witnessOrbit` (`μ = 1`, `h(x) = x² - 1`, `V = witnessPotential`,
`b = 1`, `x_LC^{max} = 2`): both inside (`x₁₀ = 1.5`) and outside (`x₁₀ = 5`) regimes hold on a
genuine nonlinear `IsSymmLienardLimitCycle` under standard Lean axioms. -/
theorem witness_minTotalWork_nonvacuous :
    (∃ x_opt ∈ Ioo (1 : ℝ) (1.5 : ℝ),
      IsMinOn (lowerTotalWork ODE.vanDerPolDamping witnessPotential 1 witnessOrbit
          (2 * witnessHalfPeriod) (ODE.vec2 1.5 0) 1)
        (Icc 1 (limitCycleMaxAmp witnessOrbit)) x_opt ∧
      lcLowerVel witnessOrbit (2 * witnessHalfPeriod) x_opt =
        2 * (lienardG ODE.vanDerPolDamping 1 x_opt -
          lienardG ODE.vanDerPolDamping 1 1.5) /
          Real.sqrt (ODE.vanDerPolDamping x_opt)) ∧
    0 < criticalTransitionSf ODE.vanDerPolDamping witnessPotential 1 witnessOrbit
      (2 * witnessHalfPeriod) 5 := by
  obtain ⟨x_opt, hx_ioo, hmin, -, hmt2⟩ := (exists_isMinOn_inside_Ioo_and_MT2 isLienard_witness
    hasUniquePositiveRoot_vanDerPol
    (isSymmLienardLimitCycle_iff.mp isSymmLienardLimitCycle_witness).1 (x₀ := ODE.vec2 1.5 0)
    (by rw [ODE.vec2_zero]; norm_num) (by rw [ODE.vec2_zero, limitCycleMaxAmp_witness]; norm_num)
    one_pos).1
  rw [ODE.vec2_zero] at hx_ioo hmt2; rw [one_mul, one_mul] at hmt2
  exact ⟨⟨x_opt, hx_ioo, hmin, hmt2⟩, criticalTransitionSf_pos isLienard_witness
    hasUniquePositiveRoot_vanDerPol isSymmLienardLimitCycle_witness
    (by rw [limitCycleMaxAmp_witness]; norm_num)⟩

end Papers.arxiv_2407_03435
