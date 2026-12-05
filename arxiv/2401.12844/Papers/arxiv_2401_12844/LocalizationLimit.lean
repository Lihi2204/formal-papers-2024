module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LagrangeFormula
public import Papers.arxiv_2401_12844.LocalizationMinor

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2401_12844.GelationCorollaries
import Papers.arxiv_2401_12844.GeneratingPDE
import Papers.arxiv_2401_12844.ProgenyClosedForm

/-!
# Asymptotic Localization Limit Along Positive Rays

Proof of the exponential asymptotic localization limit
$\frac{1}{N_k} \log\bigl(\frac{p_i}{n_{k,i}} \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}_k)\bigr)
\to -\Gamma(\boldsymbol{\rho})$ and the Smoluchowski asymptotic localization limit
$\frac{1}{N_k} \log w_{\mathbf{n}_k}(t) \to -\Gamma(\boldsymbol{\rho})$ along positive rays
$\mathbf{n}_k = N_k \boldsymbol{\rho}$ and rational positive stochastic directions
(`arXiv:2401.12844v1`, Section 2 and Section 3.4).

## Main declarations

* `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_progenyWeight`: ray asymptotic localization
  limit via Stirling's formula and the principal-minor Poisson product expansion.
* `Papers.«arxiv-2401.12844».exists_ray_step_of_rat_posProbSimplex`: integer ray generator for
  rational positive probability vectors.
* `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_progenyWeight_rat`,
  `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_progenyWeight_of_rat`: rational-ray
  specializations of the branching progeny localization limit along $\mathbf{n}_k = k \mathbf{v}$.
* `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_reducedSmoluchowskiSol`,
  `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_reducedSmoluchowskiSol_rat`,
  `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_isSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_isSmoluchowskiSolution_rat`,
  `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_isGlobalSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».tendsto_one_div_mul_log_isGlobalSmoluchowskiSolution_rat`:
  Corollary 2.6 (`\label{cor:localization}`) stated directly for cluster-size distributions
  $w_{\mathbf{n}}(t)$ solving the reduced or full multicomponent Smoluchowski equations.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (`\label{cor:localization}`) and Section 3.4
(eqs. (3.28)–(3.41), lines 476–546).
-/

public section

noncomputable section

open Filter Real
open scoped BigOperators Matrix Nat Topology

namespace Papers.arxiv_2401_12844

section AsymptoticLocalization

private lemma stirling_log_factorial_bounds {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log ((n ! : ℝ)) ∧
      Real.log ((n ! : ℝ)) ≤
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
          (1 / 2 : ℝ) * Real.log (n : ℝ) +
          ((1 / 2 : ℝ) * Real.log 2 + Real.log (Stirling.stirlingSeq 1)) := by
  have hn_ne : n ≠ 0 := hn.ne'
  have hlow := Stirling.le_log_factorial_stirling hn_ne
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  have hlogn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  refine ⟨by linarith, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hant : Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  have hform := Stirling.log_stirlingSeq_formula (k + 1)
  have hdiv : ((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / Real.exp 1) =
      ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have h2k : Real.log (2 * ((k + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  linarith

private lemma tendsto_const_add_log_div_atTop {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ (a + b * Real.log (N k : ℝ)) / (N k : ℝ)) atTop (𝓝 0) := by
  have hN_real : Tendsto (fun k : ℕ ↦ (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have h1 : Tendsto (fun k : ℕ ↦ a / (N k : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat a |>.comp hN)
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun k : ℕ ↦ b * (Real.log (N k : ℝ) / (N k : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (hlog_div.comp hN_real).const_mul b
  have hsum : Tendsto (fun k : ℕ ↦ a / (N k : ℝ) + b * (Real.log (N k : ℝ) / (N k : ℝ)))
      atTop (𝓝 (0 + 0)) := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  ring

/-- **Asymptotic localization limit**: for $t > 0$, irreducible $A$, $p > 0$,
rational positive stochastic vector $\boldsymbol{\rho} \in \mathbb{Q}^m \cap \Delta_m^\circ$,
and any ray sequence $\mathbf{n}_k = N_k \boldsymbol{\rho}$ with $N_k \to \infty$,
$$\frac{1}{N_k} \log\left(\frac{p_i}{n_{k,i}} \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}_k)\right)
\longrightarrow -\Gamma(\boldsymbol{\rho}).$$ -/
theorem tendsto_one_div_mul_log_progenyWeight {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p ρ : Fin m → ℝ} {t : ℝ} (ht : 0 < t) (hA : A.IsIrreducible)
    (hp : ∀ j : Fin m, 0 < p j) (hρ : ρ ∈ posProbSimplex m)
    (hρ_rat : ∃ q : Fin m → ℚ, ∀ l : Fin m, ρ l = (q l : ℝ)) (i : Fin m)
    {N : ℕ → ℕ} {n : ℕ → Fin m → ℕ} (hN : Tendsto N atTop atTop)
    (hn : ∀ k l, (n k l : ℝ) = (N k : ℝ) * ρ l) :
    Tendsto (fun k : ℕ ↦ (1 / (N k : ℝ)) *
      Real.log (p i / (n k i : ℝ) * coagProgenyProb A p t i (n k)))
      atTop (𝓝 (-localizationRate A p t ρ)) := by
  let _ := hρ_rat
  rw [mem_posProbSimplex_iff] at hρ
  let σ : Fin m → ℝ := fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l
  have hσ_pos : ∀ l : Fin m, 0 < σ l := fun l ↦ colRate_pos_of_pos hA hp hρ.1 l
  let Cminor : ℝ :=
    ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
      Matrix.submatrixClass (coagStepMatrix A p ρ) {j : Fin m | j ≠ i}).det
  have hCminor_pos : 0 < Cminor := det_one_sub_coagStepMatrix_submatrix_pos hA hp hρ.1 i
  have hN_real : Tendsto (fun k : ℕ ↦ (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hev_N : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ (N k : ℝ) :=
    hN_real.eventually_ge_atTop 1
  have hev_n : ∀ᶠ k : ℕ in atTop, ∀ l : Fin m, 0 < n k l := by
    have hev_l : ∀ l : Fin m, ∀ᶠ k : ℕ in atTop, 0 < n k l := fun l ↦ by
      filter_upwards [hN_real.eventually_ge_atTop (1 / ρ l)] with k hk
      have hge1 : (1 : ℝ) ≤ (n k l : ℝ) := by
        rw [hn k l]
        calc
          (1 : ℝ) = (1 / ρ l) * ρ l := by field_simp [(hρ.1 l).ne']
          _ ≤ (N k : ℝ) * ρ l := mul_le_mul_of_nonneg_right hk (hρ.1 l).le
      exact_mod_cast (by linarith : (0 : ℝ) < (n k l : ℝ))
    exact eventually_all.mpr hev_l
  let c0 : ℝ := p i * Cminor / (ρ i * t * σ i)
  have hc0_pos : 0 < c0 := by
    have hpi := hp i
    have hρi := hρ.1 i
    have hσi := hσ_pos i
    positivity
  let term : Fin m → ℕ → ℝ := fun l k ↦
    -(t * σ l) + (1 / (N k : ℝ)) *
      ((n k l : ℝ) * Real.log (t * (N k : ℝ) * σ l) - Real.log ((n k l)! : ℝ))
  have hterm_lim : ∀ l : Fin m,
      Tendsto (term l) atTop
        (𝓝 (-(ρ l * Real.log (ρ l / (t * σ l)) + t * σ l - ρ l))) := by
    intro l
    let target : ℝ := -(ρ l * Real.log (ρ l / (t * σ l)) + t * σ l - ρ l)
    let Cst : ℝ := (1 / 2 : ℝ) * Real.log 2 + Real.log (Stirling.stirlingSeq 1)
    let up : ℕ → ℝ := fun _ ↦ target + (0 : ℝ)
    let lo : ℕ → ℝ := fun k ↦
      target - ((1 / 2 : ℝ) * Real.log (ρ l) + Cst + (1 / 2 : ℝ) * Real.log (N k : ℝ)) /
        (N k : ℝ)
    have hlo_lim : Tendsto lo atTop (𝓝 target) := by
      have hsub := tendsto_const_add_log_div_atTop hN ((1 / 2 : ℝ) * Real.log (ρ l) + Cst) (1 / 2)
      simpa [lo, sub_zero] using tendsto_const_nhds.sub hsub
    have hup_lim : Tendsto up atTop (𝓝 target) := by
      simp [up]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
    · filter_upwards [hev_N, hev_n] with k hkN hkn
      have hN_pos : (0 : ℝ) < (N k : ℝ) := by linarith
      have hst := (stirling_log_factorial_bounds (hkn l)).2
      have hnl_pos : (0 : ℝ) < (n k l : ℝ) := Nat.cast_pos.mpr (hkn l)
      have hlog_n : Real.log (n k l : ℝ) = Real.log (N k : ℝ) + Real.log (ρ l) := by
        rw [hn k l, Real.log_mul hN_pos.ne' (hρ.1 l).ne']
      have hmain : -(t * σ l) + (1 / (N k : ℝ)) *
          ((n k l : ℝ) * Real.log (t * (N k : ℝ) * σ l) -
            ((n k l : ℝ) * Real.log (n k l : ℝ) - (n k l : ℝ))) = target := by
        rw [hn k l]
        have hσl_pos := hσ_pos l
        have hρl_pos := hρ.1 l
        have hlog_diff : Real.log (t * (N k : ℝ) * σ l) - Real.log ((N k : ℝ) * ρ l) =
            -Real.log (ρ l / (t * σ l)) := by
          rw [← Real.log_div (by positivity) (by positivity),
            show (t * (N k : ℝ) * σ l) / ((N k : ℝ) * ρ l) = (t * σ l) / ρ l by
              field_simp [hN_pos.ne'],
            ← Real.log_inv, inv_div]
        dsimp only [target]
        calc
          -(t * σ l) + (1 / (N k : ℝ)) *
              ((N k : ℝ) * ρ l * Real.log (t * (N k : ℝ) * σ l) -
                ((N k : ℝ) * ρ l * Real.log ((N k : ℝ) * ρ l) - (N k : ℝ) * ρ l))
            = -(t * σ l) + ρ l * (Real.log (t * (N k : ℝ) * σ l) -
                Real.log ((N k : ℝ) * ρ l)) + ρ l := by
                field_simp [hN_pos.ne']
                ring
          _ = -(t * σ l) + ρ l * (-Real.log (ρ l / (t * σ l))) + ρ l := by rw [hlog_diff]
          _ = -(ρ l * Real.log (ρ l / (t * σ l)) + t * σ l - ρ l) := by ring
      have herr : Real.log ((n k l)! : ℝ) -
          ((n k l : ℝ) * Real.log (n k l : ℝ) - (n k l : ℝ)) ≤
          ((1 / 2 : ℝ) * Real.log (ρ l) + Cst + (1 / 2 : ℝ) * Real.log (N k : ℝ)) := by
        rw [hlog_n] at hst ⊢
        dsimp only [Cst]
        linarith
      have hdiv_le := div_le_div_of_nonneg_right herr hN_pos.le
      calc
        lo k = target - ((1 / 2 : ℝ) * Real.log (ρ l) + Cst +
            (1 / 2 : ℝ) * Real.log (N k : ℝ)) / (N k : ℝ) := rfl
        _ ≤ target - (Real.log ((n k l)! : ℝ) -
            ((n k l : ℝ) * Real.log (n k l : ℝ) - (n k l : ℝ))) / (N k : ℝ) :=
            sub_le_sub_left hdiv_le _
        _ = term l k := by
            rw [← hmain]
            dsimp only [term]
            field_simp [hN_pos.ne']
            ring
    · filter_upwards [hev_N, hev_n] with k hkN hkn
      have hN_pos : (0 : ℝ) < (N k : ℝ) := by linarith
      have hst := (stirling_log_factorial_bounds (hkn l)).1
      have hmain : -(t * σ l) + (1 / (N k : ℝ)) *
          ((n k l : ℝ) * Real.log (t * (N k : ℝ) * σ l) -
            ((n k l : ℝ) * Real.log (n k l : ℝ) - (n k l : ℝ))) = target := by
        rw [hn k l]
        have hσl_pos := hσ_pos l
        have hρl_pos := hρ.1 l
        have hlog_diff : Real.log (t * (N k : ℝ) * σ l) - Real.log ((N k : ℝ) * ρ l) =
            -Real.log (ρ l / (t * σ l)) := by
          rw [← Real.log_div (by positivity) (by positivity),
            show (t * (N k : ℝ) * σ l) / ((N k : ℝ) * ρ l) = (t * σ l) / ρ l by
              field_simp [hN_pos.ne'],
            ← Real.log_inv, inv_div]
        dsimp only [target]
        calc
          -(t * σ l) + (1 / (N k : ℝ)) *
              ((N k : ℝ) * ρ l * Real.log (t * (N k : ℝ) * σ l) -
                ((N k : ℝ) * ρ l * Real.log ((N k : ℝ) * ρ l) - (N k : ℝ) * ρ l))
            = -(t * σ l) + ρ l * (Real.log (t * (N k : ℝ) * σ l) -
                Real.log ((N k : ℝ) * ρ l)) + ρ l := by
                field_simp [hN_pos.ne']
                ring
          _ = -(t * σ l) + ρ l * (-Real.log (ρ l / (t * σ l))) + ρ l := by rw [hlog_diff]
          _ = -(ρ l * Real.log (ρ l / (t * σ l)) + t * σ l - ρ l) := by ring
      have hle0 : (n k l : ℝ) * Real.log (n k l : ℝ) - (n k l : ℝ) - Real.log ((n k l)! : ℝ) ≤
          0 := by linarith
      have hdiv0 := div_nonpos_of_nonpos_of_nonneg hle0 hN_pos.le
      calc
        term l k = target + ((n k l : ℝ) * Real.log (n k l : ℝ) - (n k l : ℝ) -
            Real.log ((n k l)! : ℝ)) / (N k : ℝ) := by
            rw [← hmain]
            dsimp only [term]
            field_simp [hN_pos.ne']
            ring
        _ ≤ target + 0 := add_le_add_right hdiv0 _
        _ = up k := rfl
  have hpre_lim : Tendsto (fun k : ℕ ↦
      (1 / (N k : ℝ)) * Real.log (c0 / (N k : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine (tendsto_const_add_log_div_atTop hN (Real.log c0) (-2)).congr' ?_
    filter_upwards [hev_N] with k hkN
    have hN_pos : (0 : ℝ) < (N k : ℝ) := by linarith
    rw [Real.log_div hc0_pos.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hsum_lim : Tendsto (fun k : ℕ ↦
      (1 / (N k : ℝ)) * Real.log (c0 / (N k : ℝ) ^ 2) + ∑ l : Fin m, term l k)
      atTop (𝓝 (0 + ∑ l : Fin m, -(ρ l * Real.log (ρ l / (t * σ l)) + t * σ l - ρ l))) :=
    hpre_lim.add (tendsto_finsetSum Finset.univ fun l _ ↦ hterm_lim l)
  have htarget_eq : (0 + ∑ l : Fin m, -(ρ l * Real.log (ρ l / (t * σ l)) + t * σ l - ρ l)) =
      -localizationRate A p t ρ := by
    rw [zero_add, Finset.sum_neg_distrib, localizationRate_def]
    have hsum_sub : (∑ l : Fin m, (ρ l * Real.log (ρ l / (t * σ l)) + t * σ l - ρ l)) =
        (∑ l : Fin m, (ρ l * Real.log (ρ l / (t * σ l)) + t * σ l)) - ∑ l : Fin m, ρ l :=
      Finset.sum_sub_distrib _ _
    rw [hsum_sub, hρ.2]
  rw [htarget_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [hev_N, hev_n] with k hkN hkn
  have hN_pos : (0 : ℝ) < (N k : ℝ) := by linarith
  have hcol_eq : ∀ l : Fin m, coagColRate A p (n k) l = (N k : ℝ) * σ l := fun l ↦ by
    rw [coagColRate_def]
    dsimp only [σ]
    rw [colRate_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hn k r]
    ring
  have hstep_eq : coagStepMatrix A p (fun l ↦ (n k l : ℝ)) = coagStepMatrix A p ρ := by
    have hfun : (fun l ↦ (n k l : ℝ)) = (N k : ℝ) • ρ := funext (hn k)
    rw [hfun]
    exact coagStepMatrix_smul_pos A p ρ hN_pos.ne'
  rw [coagProgenyProb_eq_minor_mul_poisson ht hA hp i hkn, hstep_eq]
  simp_rw [hcol_eq]
  have hminor_fac :
      p i / (n k i : ℝ) *
        ((t * ((N k : ℝ) * σ i))⁻¹ * Cminor *
          ∏ l : Fin m,
            Real.exp (-(t * ((N k : ℝ) * σ l))) *
              (t * ((N k : ℝ) * σ l)) ^ (n k l) / ((n k l)! : ℝ)) =
      (c0 / (N k : ℝ) ^ 2) *
        ∏ l : Fin m,
          Real.exp (-(t * (N k : ℝ) * σ l)) *
            (t * (N k : ℝ) * σ l) ^ (n k l) / ((n k l)! : ℝ) := by
    rw [hn k i]
    dsimp only [c0]
    have hρi_ne : ρ i ≠ 0 := (hρ.1 i).ne'
    have hσi_ne : σ i ≠ 0 := (hσ_pos i).ne'
    have ht_ne : t ≠ 0 := ht.ne'
    have hprod_eq :
        (∏ l : Fin m,
          Real.exp (-(t * ((N k : ℝ) * σ l))) *
            (t * ((N k : ℝ) * σ l)) ^ (n k l) / ((n k l)! : ℝ)) =
        ∏ l : Fin m,
          Real.exp (-(t * (N k : ℝ) * σ l)) *
            (t * (N k : ℝ) * σ l) ^ (n k l) / ((n k l)! : ℝ) := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      ring_nf
    rw [hprod_eq]
    field_simp [hN_pos.ne', hρi_ne, hσi_ne, ht_ne]
  rw [hminor_fac]
  have hfac_pos : ∀ l : Fin m,
      Real.exp (-(t * (N k : ℝ) * σ l)) *
        (t * (N k : ℝ) * σ l) ^ (n k l) / ((n k l)! : ℝ) ≠ 0 := fun l ↦ by
    have hσl_pos := hσ_pos l
    positivity
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hfac_pos l),
    Real.log_prod fun l _ ↦ hfac_pos l, mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hσl_pos := hσ_pos l
  dsimp only [term]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
  field_simp [hN_pos.ne']
  ring

/-- For any rational positive probability vector `q : Fin m → ℚ`, there exist a positive integer
step `d > 0` and an integer direction `v : Fin m → ℕ` with `∀ l, 0 < v l`, `∑ l, v l = d`, and
`(v l : ℝ) = (d : ℝ) * (q l : ℝ)`. -/
theorem exists_ray_step_of_rat_posProbSimplex {m : ℕ} {q : Fin m → ℚ}
    (hq_pos : ∀ l : Fin m, 0 < q l) (hq_sum : ∑ l : Fin m, q l = 1) :
    ∃ (d : ℕ) (v : Fin m → ℕ), 0 < d ∧ (∀ l : Fin m, 0 < v l) ∧
      ∑ l : Fin m, v l = d ∧ ∀ l : Fin m, (v l : ℝ) = (d : ℝ) * (q l : ℝ) := by
  let d : ℕ := ∏ l : Fin m, (q l).den
  have hd_pos : 0 < d := Finset.prod_pos fun l _ ↦ (q l).pos
  let v : Fin m → ℕ := fun l ↦ (q l).num.natAbs * ∏ j ∈ Finset.univ.erase l, (q j).den
  have hv_pos : ∀ l : Fin m, 0 < v l := fun l ↦ by
    have hnum_pos : 0 < (q l).num := Rat.num_pos.mpr (hq_pos l)
    have hnat_pos : 0 < (q l).num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
    exact mul_pos hnat_pos (Finset.prod_pos fun j _ ↦ (q j).pos)
  have hv_rat : ∀ l : Fin m, (v l : ℚ) = (d : ℚ) * q l := fun l ↦ by
    have hnum_pos : 0 ≤ (q l).num := (Rat.num_pos.mpr (hq_pos l)).le
    have hnat : ((q l).num.natAbs : ℚ) = ((q l).num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos]
    have hd_split : (d : ℚ) = ((q l).den : ℚ) * ∏ j ∈ Finset.univ.erase l, ((q j).den : ℚ) := by
      dsimp only [d]
      rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((q j).den : ℚ))
        (Finset.mem_univ l)]
    dsimp only [v]
    rw [Nat.cast_mul, Nat.cast_prod, hnat, hd_split, ← Rat.mul_den_eq_num (q l)]
    ring
  have hv_sum : ∑ l : Fin m, v l = d := by
    have hrat_sum : ((∑ l : Fin m, v l : ℕ) : ℚ) = (d : ℚ) := by
      rw [Nat.cast_sum]
      simp_rw [hv_rat]
      rw [← Finset.mul_sum, hq_sum, mul_one]
    exact_mod_cast hrat_sum
  refine ⟨d, v, hd_pos, hv_pos, hv_sum, fun l ↦ ?_⟩
  exact_mod_cast hv_rat l

private lemma rat_ray_setup {m : ℕ} {q : Fin m → ℚ} (hq_pos : ∀ l : Fin m, 0 < q l)
    (hq_sum : ∑ l : Fin m, q l = 1) {d : ℕ} (hd : 0 < d) {v : Fin m → ℕ}
    (hv : ∀ l : Fin m, (v l : ℝ) = (d : ℝ) * (q l : ℝ)) :
    (fun l : Fin m ↦ (q l : ℝ)) ∈ posProbSimplex m ∧
      Tendsto (fun k : ℕ ↦ k * d) atTop atTop ∧
      ∀ k : ℕ, ∀ l : Fin m, ((k * v l : ℕ) : ℝ) = ((k * d : ℕ) : ℝ) * (q l : ℝ) := by
  refine ⟨?_, ?_, fun k l ↦ ?_⟩
  · rw [mem_posProbSimplex_iff]
    exact ⟨fun l ↦ by exact_mod_cast hq_pos l, by exact_mod_cast hq_sum⟩
  · exact Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun k hk ↦ hk.trans (Nat.le_mul_of_pos_right k hd)⟩
  · push_cast
    rw [hv l]
    ring

/-- Rational-ray specialization of the asymptotic localization limit along multiples
$\mathbf{n}_k = k \mathbf{v}$ with $N_k = k d$ for a rational positive stochastic direction `q`. -/
theorem tendsto_one_div_mul_log_progenyWeight_rat {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 < t) (hA : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    {q : Fin m → ℚ} (hq_pos : ∀ l : Fin m, 0 < q l) (hq_sum : ∑ l : Fin m, q l = 1) (i : Fin m) :
    ∃ (d : ℕ) (v : Fin m → ℕ), 0 < d ∧ (∀ l : Fin m, 0 < v l) ∧ ∑ l : Fin m, v l = d ∧
      (∀ l : Fin m, (v l : ℝ) = (d : ℝ) * (q l : ℝ)) ∧
      Tendsto (fun k : ℕ ↦ (1 / ((k * d : ℕ) : ℝ)) *
        Real.log (p i / ((k * v i : ℕ) : ℝ) * coagProgenyProb A p t i (fun l ↦ k * v l)))
        atTop (𝓝 (-localizationRate A p t (fun l ↦ (q l : ℝ)))) := by
  obtain ⟨d, v, hd, hv, hsum, hvq⟩ := exists_ray_step_of_rat_posProbSimplex hq_pos hq_sum
  obtain ⟨hρ, hN, hn⟩ := rat_ray_setup hq_pos hq_sum hd hvq
  exact ⟨d, v, hd, hv, hsum, hvq,
    tendsto_one_div_mul_log_progenyWeight (N := fun k ↦ k * d) (n := fun k l ↦ k * v l)
      ht hA hp hρ ⟨q, fun _ ↦ rfl⟩ i hN hn⟩

/-- Universal rational-ray specialization of the asymptotic localization limit for any positive
denominator `d > 0` and integer direction `v : Fin m → ℕ` with `(v l : ℝ) = (d : ℝ) * (q l : ℝ)`.
-/
theorem tendsto_one_div_mul_log_progenyWeight_of_rat {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {t : ℝ} (ht : 0 < t)
    (hA : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    {q : Fin m → ℚ} (hq_pos : ∀ l : Fin m, 0 < q l) (hq_sum : ∑ l : Fin m, q l = 1)
    (i : Fin m) {d : ℕ} (hd : 0 < d) {v : Fin m → ℕ}
    (hv : ∀ l : Fin m, (v l : ℝ) = (d : ℝ) * (q l : ℝ)) :
    Tendsto (fun k : ℕ ↦ (1 / ((k * d : ℕ) : ℝ)) *
      Real.log (p i / ((k * v i : ℕ) : ℝ) * coagProgenyProb A p t i (fun l ↦ k * v l)))
      atTop (𝓝 (-localizationRate A p t (fun l ↦ (q l : ℝ)))) := by
  obtain ⟨hρ, hN, hn⟩ := rat_ray_setup hq_pos hq_sum hd hv
  exact tendsto_one_div_mul_log_progenyWeight (N := fun k ↦ k * d) (n := fun k l ↦ k * v l)
    ht hA hp hρ ⟨q, fun _ ↦ rfl⟩ i hN hn

private lemma nonempty_fin_of_sum_eq_one {α : Type*} {m : ℕ} [Semiring α] [Nontrivial α]
    {f : Fin m → α} (hf : ∑ l : Fin m, f l = 1) : Nonempty (Fin m) := by
  by_contra hempty
  have hempty' : IsEmpty (Fin m) := not_nonempty_iff.mp hempty
  simp at hf

/-- **Corollary 2.6 (`reducedSmoluchowskiSol`)**: for symmetric irreducible $A$, strictly positive
monodisperse weights $\mathbf{p}$, $t \in (0, T_c)$, rational positive stochastic vector
$\boldsymbol{\rho} \in \mathbb{Q}^m \cap \Delta_m^\circ$, and any ray
$\mathbf{n}_k = N_k \boldsymbol{\rho}$ with $N_k \to \infty$,
$$\frac{1}{N_k} \log w_{\mathbf{n}_k}(t) \longrightarrow -\Gamma(\boldsymbol{\rho}).$$ -/
theorem tendsto_one_div_mul_log_reducedSmoluchowskiSol {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p ρ : Fin m → ℝ} {t : ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p))
    (hρ : ρ ∈ posProbSimplex m)
    (hρ_rat : ∃ q : Fin m → ℚ, ∀ l : Fin m, ρ l = (q l : ℝ))
    {N : ℕ → ℕ} {n : ℕ → Fin m → ℕ}
    (hN : Tendsto N atTop atTop) (hn : ∀ k l, (n k l : ℝ) = (N k : ℝ) * ρ l) :
    Tendsto (fun k : ℕ ↦ (1 / (N k : ℝ)) *
      Real.log (reducedSmoluchowskiSol A (monodisperseInit p) t (n k)))
      atTop (𝓝 (-localizationRate A p t ρ)) := by
  have hρ' := mem_posProbSimplex_iff.mp hρ
  have : Nonempty (Fin m) := nonempty_fin_of_sum_eq_one hρ'.2
  let i : Fin m := Classical.arbitrary (Fin m)
  have ht_lim := tendsto_one_div_mul_log_progenyWeight ht.1 hA_irr hp hρ hρ_rat i hN hn
  refine ht_lim.congr' ?_
  have hN_real : Tendsto (fun k : ℕ ↦ (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hN_real.eventually_ge_atTop (1 / ρ i)] with k hk
  have hρi : 0 < ρ i := hρ'.1 i
  have hge1 : (1 : ℝ) ≤ (n k i : ℝ) := by
    rw [hn k i]
    calc
      (1 : ℝ) = (1 / ρ i) * ρ i := by field_simp [hρi.ne']
      _ ≤ (N k : ℝ) * ρ i := mul_le_mul_of_nonneg_right hk hρi.le
  have hni : 0 < n k i := by exact_mod_cast (by linarith : (0 : ℝ) < (n k i : ℝ))
  rw [reducedSmoluchowskiSol_eq_coagProgenyProb_of_isIrreducible hA_symm hA_irr
    (fun j ↦ (hp j).le) (Set.Ioo_subset_Ico_self ht) hni]

/-- Rational-ray **Corollary 2.6 (`reducedSmoluchowskiSol`)** along $\mathbf{n}_k = k \mathbf{v}$
with $N_k = k d$ for any positive common scaling $(d, \mathbf{v})$ of a rational positive
stochastic direction $\mathbf{q} \in \mathbb{Q}^m \cap \Delta_m^\circ$. -/
theorem tendsto_one_div_mul_log_reducedSmoluchowskiSol_rat {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p))
    {q : Fin m → ℚ} (hq_pos : ∀ l : Fin m, 0 < q l) (hq_sum : ∑ l : Fin m, q l = 1)
    {d : ℕ} (hd : 0 < d) {v : Fin m → ℕ}
    (hv : ∀ l : Fin m, (v l : ℝ) = (d : ℝ) * (q l : ℝ)) :
    Tendsto (fun k : ℕ ↦ (1 / ((k * d : ℕ) : ℝ)) *
      Real.log (reducedSmoluchowskiSol A (monodisperseInit p) t (fun l ↦ k * v l)))
      atTop (𝓝 (-localizationRate A p t (fun l ↦ (q l : ℝ)))) := by
  obtain ⟨hρ, hN, hn⟩ := rat_ray_setup hq_pos hq_sum hd hv
  exact tendsto_one_div_mul_log_reducedSmoluchowskiSol hA_symm hA_irr hp ht hρ
    ⟨q, fun _ ↦ rfl⟩ hN hn

/-- **Corollary 2.6** for any mass-conserving solution $w$ of the full multicomponent Smoluchowski
equation on $[0, T_c)$ with summable first moments and monodisperse initial data. -/
theorem tendsto_one_div_mul_log_isSmoluchowskiSolution {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p ρ : Fin m → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ} {t : ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (hw : IsSmoluchowskiSolution A (monodisperseInit p) w (criticalGelationTime A p))
    (hw_mom : ∀ s ∈ Set.Ico 0 (criticalGelationTime A p), ∀ j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * w s k))
    (hw_mass : ∀ s ∈ Set.Ico 0 (criticalGelationTime A p), ∀ j : Fin m,
      totalMassVec (w s) j = totalMassVec (monodisperseInit p) j)
    (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p))
    (hρ : ρ ∈ posProbSimplex m)
    (hρ_rat : ∃ q : Fin m → ℚ, ∀ l : Fin m, ρ l = (q l : ℝ))
    {N : ℕ → ℕ} {n : ℕ → Fin m → ℕ}
    (hN : Tendsto N atTop atTop) (hn : ∀ k l, (n k l : ℝ) = (N k : ℝ) * ρ l) :
    Tendsto (fun k : ℕ ↦ (1 / (N k : ℝ)) * Real.log (w t (n k)))
      atTop (𝓝 (-localizationRate A p t ρ)) := by
  refine (tendsto_one_div_mul_log_reducedSmoluchowskiSol hA_symm hA_irr hp ht hρ hρ_rat hN hn).congr
    fun k ↦ ?_
  rw [eq_reducedSmoluchowskiSol_of_isSmoluchowskiSolution hw hw_mom hw_mass
    (Set.Ioo_subset_Ico_self ht) (n k)]

/-- Rational-ray **Corollary 2.6** for any mass-conserving solution $w$ of the full multicomponent
Smoluchowski equation on $[0, T_c)$ with summable first moments and monodisperse initial data. -/
theorem tendsto_one_div_mul_log_isSmoluchowskiSolution_rat {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ} {t : ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (hw : IsSmoluchowskiSolution A (monodisperseInit p) w (criticalGelationTime A p))
    (hw_mom : ∀ s ∈ Set.Ico 0 (criticalGelationTime A p), ∀ j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * w s k))
    (hw_mass : ∀ s ∈ Set.Ico 0 (criticalGelationTime A p), ∀ j : Fin m,
      totalMassVec (w s) j = totalMassVec (monodisperseInit p) j)
    (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p))
    {q : Fin m → ℚ} (hq_pos : ∀ l : Fin m, 0 < q l) (hq_sum : ∑ l : Fin m, q l = 1)
    {d : ℕ} (hd : 0 < d) {v : Fin m → ℕ}
    (hv : ∀ l : Fin m, (v l : ℝ) = (d : ℝ) * (q l : ℝ)) :
    Tendsto (fun k : ℕ ↦ (1 / ((k * d : ℕ) : ℝ)) * Real.log (w t (fun l ↦ k * v l)))
      atTop (𝓝 (-localizationRate A p t (fun l ↦ (q l : ℝ)))) := by
  obtain ⟨hρ, hN, hn⟩ := rat_ray_setup hq_pos hq_sum hd hv
  exact tendsto_one_div_mul_log_isSmoluchowskiSolution hA_symm hA_irr hp hw hw_mom hw_mass
    ht hρ ⟨q, fun _ ↦ rfl⟩ hN hn

/-- **Corollary 2.6** for any nonnegative global solution $w$ of the full multicomponent
Smoluchowski equation with summable first moments and monodisperse initial data. -/
theorem tendsto_one_div_mul_log_isGlobalSmoluchowskiSolution {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p ρ : Fin m → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ} {t : ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (hw : IsGlobalSmoluchowskiSolution A (monodisperseInit p) w)
    (hw_nn : ∀ s ≥ 0, ∀ k, 0 ≤ w s k)
    (hw_mom : ∀ s ≥ 0, ∀ j : Fin m, Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * w s k))
    (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p))
    (hρ : ρ ∈ posProbSimplex m)
    (hρ_rat : ∃ q : Fin m → ℚ, ∀ l : Fin m, ρ l = (q l : ℝ))
    {N : ℕ → ℕ} {n : ℕ → Fin m → ℕ}
    (hN : Tendsto N atTop atTop) (hn : ∀ k l, (n k l : ℝ) = (N k : ℝ) * ρ l) :
    Tendsto (fun k : ℕ ↦ (1 / (N k : ℝ)) * Real.log (w t (n k)))
      atTop (𝓝 (-localizationRate A p t ρ)) := by
  have : Nonempty (Fin m) := nonempty_fin_of_sum_eq_one (mem_posProbSimplex_iff.mp hρ).2
  have hgel := isGelationTime_of_isGlobalSmoluchowskiSolution_monodisperse
    hA_symm hA_irr hp hw hw_nn hw_mom
  have hw0 : w 0 = monodisperseInit p :=
    funext ((isGlobalSmoluchowskiSolution_def _ _ _).mp hw).1
  refine tendsto_one_div_mul_log_isSmoluchowskiSolution hA_symm hA_irr hp
    (hw.to_isSmoluchowskiSolution (criticalGelationTime A p))
    (fun s hs j ↦ hw_mom s hs.1 j) (fun s hs j ↦ ?_) ht hρ hρ_rat hN hn
  rw [← hw0]
  exact ((isGelationTime_iff _ _).mp hgel).2.1 s hs j

/-- Rational-ray **Corollary 2.6** for any nonnegative global solution $w$ of the full
multicomponent Smoluchowski equation with summable first moments and monodisperse initial data. -/
theorem tendsto_one_div_mul_log_isGlobalSmoluchowskiSolution_rat {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ} {t : ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (hw : IsGlobalSmoluchowskiSolution A (monodisperseInit p) w)
    (hw_nn : ∀ s ≥ 0, ∀ k, 0 ≤ w s k)
    (hw_mom : ∀ s ≥ 0, ∀ j : Fin m, Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * w s k))
    (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p))
    {q : Fin m → ℚ} (hq_pos : ∀ l : Fin m, 0 < q l) (hq_sum : ∑ l : Fin m, q l = 1)
    {d : ℕ} (hd : 0 < d) {v : Fin m → ℕ}
    (hv : ∀ l : Fin m, (v l : ℝ) = (d : ℝ) * (q l : ℝ)) :
    Tendsto (fun k : ℕ ↦ (1 / ((k * d : ℕ) : ℝ)) * Real.log (w t (fun l ↦ k * v l)))
      atTop (𝓝 (-localizationRate A p t (fun l ↦ (q l : ℝ)))) := by
  obtain ⟨hρ, hN, hn⟩ := rat_ray_setup hq_pos hq_sum hd hv
  exact tendsto_one_div_mul_log_isGlobalSmoluchowskiSolution hA_symm hA_irr hp
    hw hw_nn hw_mom ht hρ ⟨q, fun _ ↦ rfl⟩ hN hn

end AsymptoticLocalization

end Papers.arxiv_2401_12844
