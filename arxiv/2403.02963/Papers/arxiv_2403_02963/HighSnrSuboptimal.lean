module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_02963.GaussianIntegrals
public import Papers.arxiv_2403_02963.RelayDistributions
public import Papers.arxiv_2403_02963.SignalModel
public import Papers.arxiv_2403_02963.SuboptimalScheduling
public import Papers.arxiv_2403_02963.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Section V-B Multi-User High-SNR Decomposition and Integral Evaluation

This module formalizes the intermediate high-SNR `SS` derivation in Section V-B (Eqs. (37)–(45),
`\eqref{eq_SS_P1}`–`\eqref{eq_SS_asymp}`) and Appendix D (Eq. (55),
`\eqref{eq_SS_I_new_asym_lemma8}`) of `arXiv:2403.02963v1` (*"Opportunistic User Scheduling for
Secure RIS-aided Wireless Communications"*):

- **Appendix D High-SNR Integral (Eqs. (42)–(43))**: `highSnrIPlusTerm`,
  `highSnrIPlusTerm_eq_integral`, `highSnrIPlusTerm_pos`, and the Eq. (42) $\frac{1}{2}$-factor
  discrepancy theorem `paperUnrepairedHighSnrIPlusIntegral_ne_highSnrIPlusTerm`.
- **Section V-B Breakup & Binomial-Inversion Collapse (Eqs. (37)–(41))**: `highSnrSuboptJPlus`,
  `highSnrSuboptIPlus`, `highSnrSuboptP1Term`–`highSnrSuboptP3Term`, `highSnrSuboptP1`–
  `highSnrSuboptP3`, `highSnrSuboptP2_eq`, and `highSnrSubopt_breakup_eq`.
- **Monotonicity & Sign Analysis (`RIS.tex:1004–1018`)**: `highSnrSuboptJPlus_bounds`,
  `highSnrSuboptIPlus_bounds`, `highSnrSuboptJPlus_strictAnti_m`,
  `highSnrSuboptIPlus_strictAnti_m`, `highSnrSuboptP3Term_neg`, and
  `abs_highSnrSuboptP3Term_strictMono_M`, justifying the dominant-term reduction to Eqs. (44)–(45)
  (`highSnrSuboptAsymp`, `highSnrSuboptAsymp_eq_dominant_term`, `highSnrSuboptAsympApprox`).

## Source correspondence

- Eqs. (37)–(45) `\eqref{eq_SS_P1}`–`\eqref{eq_SS_asymp}` & Appendix D Eq. (55):
  `Papers.«arxiv-2403.02963».highSnrSubopt_breakup_eq`,
  `Papers.«arxiv-2403.02963».highSnrIPlusTerm_eq_integral`,
  `Papers.«arxiv-2403.02963».highSnrSuboptAsymp_eq_dominant_term`.

## Formalization notes

- In Eq. (42) `\eqref{eq_Iplus_high_SNR}` (`RIS.tex:970`), the integrand omits the $\frac{1}{2}$
  factor present in Eq. (43) `\eqref{eq_Iplus_high_SNR_closed}` (`RIS.tex:975`); verified by
  `paperUnrepairedHighSnrIPlusIntegral_ne_highSnrIPlusTerm`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2403_02963

/-! ### 1. Binomial-Inversion Identity and Appendix D Integral (Eqs. (40), (42)–(43)) -/

private lemma sum_Icc_neg_one_pow_mul_choose {m M : ℕ} (hmM : m ≤ M) :
    (∑ j ∈ Finset.Icc m M, (-1 : ℝ) ^ (m + j) * (M.choose j : ℝ) * (j.choose m : ℝ)) =
      if m = M then 1 else 0 := by
  have hbij :
      (∑ j ∈ Finset.Icc m M, (-1 : ℝ) ^ (m + j) * (M.choose j : ℝ) * (j.choose m : ℝ)) =
        (M.choose m : ℝ) *
          ∑ t ∈ Finset.range (M - m + 1),
            (-1 : ℝ) ^ t * (1 : ℝ) ^ (M - m - t) * ((M - m).choose t : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun j _ ↦ j - m) (fun t _ ↦ m + t) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro t _
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hmul : M.choose j * j.choose m = M.choose m * (M - m).choose (j - m) :=
        Nat.choose_mul hj.1
      have hmulR : (M.choose j : ℝ) * (j.choose m : ℝ) =
          (M.choose m : ℝ) * ((M - m).choose (j - m) : ℝ) := by
        exact_mod_cast hmul
      have hsign : (-1 : ℝ) ^ (m + j) = (-1 : ℝ) ^ (j - m) := by
        have hexp : m + j = (j - m) + 2 * m := by omega
        rw [hexp, pow_add, pow_mul]
        norm_num
      rw [one_pow, mul_one, hsign]
      linear_combination (-1 : ℝ) ^ (j - m) * hmulR
  rw [hbij, ← add_pow (-1 : ℝ) (1 : ℝ) (M - m), neg_add_cancel]
  by_cases heq : m = M
  · subst heq
    simp
  · have hpos : 0 < M - m := by omega
    simp [heq, zero_pow hpos.ne']

private lemma suboptHighSnrP2_collapse {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 m,
      (-1 : ℝ) ^ (m + j) * (M.choose m : ℝ) * (m.choose j : ℝ) * f j) = f M := by
  let S1 := (Finset.Icc 1 M).sigma (fun m ↦ Finset.Icc 1 m)
  let S2 := (Finset.Icc 1 M).sigma (fun j ↦ Finset.Icc j M)
  have hswap :
      (∑ m ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ (m + j) * (M.choose m : ℝ) * (m.choose j : ℝ) * f j) =
      ∑ j ∈ Finset.Icc 1 M,
        (∑ m ∈ Finset.Icc j M, (-1 : ℝ) ^ (j + m) * (M.choose m : ℝ) * (m.choose j : ℝ)) * f j := by
    rw [Finset.sum_sigma']
    have hbij :
        (∑ p ∈ S1, (-1 : ℝ) ^ (p.1 + p.2) * (M.choose p.1 : ℝ) * (p.1.choose p.2 : ℝ) * f p.2) =
        ∑ q ∈ S2, (-1 : ℝ) ^ (q.1 + q.2) * (M.choose q.2 : ℝ) * (q.2.choose q.1 : ℝ) * f q.1 := by
      refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1⟩) (fun q _ ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S1, S2, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · intro q hq
        simp only [S1, S2, Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
        omega
      · rintro ⟨a, b⟩ _; rfl
      · rintro ⟨a, b⟩ _; rfl
      · intro p _
        dsimp only
        rw [add_comm p.1 p.2]
    have hsigma2 :
        (∑ q ∈ S2, (-1 : ℝ) ^ (q.1 + q.2) * (M.choose q.2 : ℝ) * (q.2.choose q.1 : ℝ) * f q.1) =
        ∑ j ∈ Finset.Icc 1 M,
          ∑ m ∈ Finset.Icc j M,
            (-1 : ℝ) ^ (j + m) * (M.choose m : ℝ) * (m.choose j : ℝ) * f j :=
      (Finset.sum_sigma' (s := Finset.Icc 1 M) (t := fun j ↦ Finset.Icc j M)
        (f := fun j m ↦ (-1 : ℝ) ^ (j + m) * (M.choose m : ℝ) * (m.choose j : ℝ) * f j)).symm
    rw [hbij, hsigma2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have hinner :
      (∑ j ∈ Finset.Icc 1 M,
        (∑ m ∈ Finset.Icc j M, (-1 : ℝ) ^ (j + m) * (M.choose m : ℝ) * (m.choose j : ℝ)) * f j) =
      ∑ j ∈ Finset.Icc 1 M, if j = M then f M else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [sum_Icc_neg_one_pow_mul_choose hj.2]
    split_ifs with heq
    · subst heq; rw [one_mul]
    · rw [zero_mul]
  rw [hinner, Finset.sum_ite_eq' (Finset.Icc 1 M) M (fun _ ↦ f M),
    ite_eq_left (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩)]

/-- Closed-form high-SNR integral term
$\mathcal{I}_+^{(\boldsymbol{k},l)}((\sigma_{\text{U}}^{(\boldsymbol{k})})^2)$
in Eq. (43) (`\eqref{eq_Iplus_high_SNR_closed}`). -/
def highSnrIPlusTerm (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  let v := suboptSigmaK eta N k ^ 2
  let ups := suboptUpsilon eta snrBarU snrBarE ρ N l k
  let lam := risLambdaEL eta N l snrBarE
  let mu := risMuU eta N
  (snrBarU / (2 * ρ * lam * ups)) *
    (Real.exp (-mu ^ 2 * snrBarU / (ρ * lam)) +
      (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
        Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
        gaussianQ (Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups)))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrIPlusTerm`. -/
theorem highSnrIPlusTerm_def (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) :
    highSnrIPlusTerm eta snrBarU snrBarE ρ N l k =
      let v := suboptSigmaK eta N k ^ 2
      let ups := suboptUpsilon eta snrBarU snrBarE ρ N l k
      let lam := risLambdaEL eta N l snrBarE
      let mu := risMuU eta N
      (snrBarU / (2 * ρ * lam * ups)) *
        (Real.exp (-mu ^ 2 * snrBarU / (ρ * lam)) +
          (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
            Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
            gaussianQ (Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups))) := rfl

/-- Exact improper integral evaluation Eq. (42) = Eq. (43) (`\eqref{eq_Iplus_high_SNR}` with the
repaired $1/2$ integrand factor, Appendix D, = `\eqref{eq_Iplus_high_SNR_closed}`) via
`integral_Ioi_risTailIntegrand` at $c = 0$, $x_0 = \mu_{\text{U}}^2 \bar{\Gamma}_{\text{U}}/\rho$.
-/
theorem highSnrIPlusTerm_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    let x₀ := risMuU eta N ^ 2 * snrBarU / ρ
    (∫ x in Set.Ioi x₀,
      (1 / 2) *
        Real.exp (-((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) ^ 2) /
          (2 * suboptSigmaK eta N k ^ 2)) *
        ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      highSnrIPlusTerm eta snrBarU snrBarE ρ N l k := by
  dsimp only
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hv : 0 < suboptSigmaK eta N k ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hmu : 0 < risMuU eta N := risMuU_pos heta hN
  have halpha : 0 < ρ / snrBarU := div_pos hρ hU
  have hx₀ : 0 ≤ 0 + (ρ / snrBarU) * x₀ := by positivity
  have hcongr :
      (∫ x in Set.Ioi x₀,
        (1 / 2) *
          Real.exp (-((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) ^ 2) /
            (2 * suboptSigmaK eta N k ^ 2)) *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      ∫ x in Set.Ioi x₀,
        risTailIntegrand (ρ / snrBarU) (suboptSigmaK eta N k ^ 2)
          (risLambdaEL eta N l snrBarE) 0 (risMuU eta N) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [risTailIntegrand_def, zero_add, mul_div_right_comm]
  rw [hcongr, integral_Ioi_risTailIntegrand halpha hv hlam hx₀]
  have hpf := risTailIntegral_eq_paper_form (c := 0) (μ := risMuU eta N) (x₀ := x₀)
    hU hρ hv hlam
  dsimp only at hpf
  rw [hpf, highSnrIPlusTerm_def, suboptUpsilon_def]
  set v := suboptSigmaK eta N k ^ 2
  set lam := risLambdaEL eta N l snrBarE
  set mu := risMuU eta N
  set ups := 1 / (2 * v) + snrBarU / (ρ * lam)
  have hups : 0 < ups := by positivity
  have hs0 : Real.sqrt (0 + (ρ / snrBarU) * x₀) = mu := by
    have hrad : 0 + (ρ / snrBarU) * x₀ = mu ^ 2 := by
      dsimp only [x₀, mu]
      field_simp
      ring
    rw [hrad, Real.sqrt_sq hmu.le]
  have hexp1 : -((mu - mu) ^ 2) / (2 * v) - x₀ / lam = -mu ^ 2 * snrBarU / (ρ * lam) := by
    dsimp only [x₀, mu]
    field_simp
    ring
  have hexp2 : 0 * snrBarU / (ρ * lam) - mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups) =
      -mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups) := by
    ring
  have hqarg : Real.sqrt (2 * ups) * (mu - mu / (2 * v * ups)) =
      Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups) := by
    have h2ups : Real.sqrt (2 * ups) = Real.sqrt 2 * Real.sqrt ups :=
      Real.sqrt_mul zero_le_two ups
    have hsups : Real.sqrt ups ≠ 0 := (Real.sqrt_pos.mpr hups).ne'
    have hdiff : mu - mu / (2 * v * ups) = mu * snrBarU / (ρ * lam * ups) := by
      have hups_sub : ups - 1 / (2 * v) = snrBarU / (ρ * lam) := by
        dsimp only [ups]
        ring
      calc mu - mu / (2 * v * ups)
          = mu * (ups - 1 / (2 * v)) / ups := by field_simp
        _ = mu * (snrBarU / (ρ * lam)) / ups := by rw [hups_sub]
        _ = mu * snrBarU / (ρ * lam * ups) := by field_simp
    rw [h2ups, hdiff]
    field_simp
    rw [Real.sq_sqrt hups.le]
  rw [hs0, hexp1, hexp2, hqarg]
  congr 1
  congr 1
  congr 1
  have hsups : Real.sqrt ups ≠ 0 := (Real.sqrt_pos.mpr hups).ne'
  field_simp

/-- Strict positivity of `highSnrIPlusTerm` for all valid positive parameters. -/
theorem highSnrIPlusTerm_pos {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    0 < highSnrIPlusTerm eta snrBarU snrBarE ρ N l k := by
  rw [highSnrIPlusTerm_def]
  have hv : 0 < suboptSigmaK eta N k ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hmu : 0 < risMuU eta N := risMuU_pos heta hN
  have hups : 0 < suboptUpsilon eta snrBarU snrBarE ρ N l k := by
    rw [suboptUpsilon_def]
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 < gaussianQ (Real.sqrt 2 * risMuU eta N * snrBarU /
      (ρ * risLambdaEL eta N l snrBarE *
        Real.sqrt (suboptUpsilon eta snrBarU snrBarE ρ N l k))) := gaussianQ_pos _
  positivity

/-- **Erratum counterexample (Eq. (42) `\eqref{eq_Iplus_high_SNR}`, `RIS.tex:970–973`)**: the
integrand printed in Eq. (42) omits the factor $\frac{1}{2}$ needed to obtain Eq. (43)
(`\eqref{eq_Iplus_high_SNR_closed}`), causing the literal integral to equal `2 * highSnrIPlusTerm`
and strictly exceed `highSnrIPlusTerm`. -/
theorem paperUnrepairedHighSnrIPlusIntegral_ne_highSnrIPlusTerm
    {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    let x₀ := risMuU eta N ^ 2 * snrBarU / ρ
    highSnrIPlusTerm eta snrBarU snrBarE ρ N l k <
      ∫ x in Set.Ioi x₀,
        Real.exp (-((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) ^ 2) /
          (2 * suboptSigmaK eta N k ^ 2)) *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := by
  dsimp only
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hcongr :
      (∫ x in Set.Ioi x₀,
        Real.exp (-((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) ^ 2) /
          (2 * suboptSigmaK eta N k ^ 2)) *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      ∫ x in Set.Ioi x₀,
        (2 : ℝ) * ((1 / 2) *
          Real.exp (-((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) ^ 2) /
            (2 * suboptSigmaK eta N k ^ 2)) *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  rw [hcongr, integral_const_mul,
    highSnrIPlusTerm_eq_integral heta hU hE hρ hN hm hl hk]
  linarith [highSnrIPlusTerm_pos heta hU hE hρ hN hm hl hk]

/-! ### 2. Section V-B Breakup Identity (Eqs. (37)–(41)) and Monotonicity/Sign Analysis -/

/-- Zero-noise-floor high-SNR sum $J_+^{(m,l)}$ in Section V-B (`RIS.tex:962–966`, Eq. (11)
evaluated at $(\rho - 1)/\bar{\Gamma}_{\text{U}} = 0$). -/
def highSnrSuboptJPlus (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
    simplexCoeff k *
      risTailIntegral (ρ / snrBarU) (suboptSigmaK eta N k ^ 2)
        (risLambdaEL eta N l snrBarE) 0 (risMuU eta N) 0

/-- Definitional expansion of `highSnrSuboptJPlus`. -/
theorem highSnrSuboptJPlus_def (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) :
    highSnrSuboptJPlus eta snrBarU snrBarE ρ N m l =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k *
          risTailIntegral (ρ / snrBarU) (suboptSigmaK eta N k ^ 2)
            (risLambdaEL eta N l snrBarE) 0 (risMuU eta N) 0 := rfl

/-- Zero-noise-floor high-SNR sum $I_+^{(m,l)}$ in Section V-B (`RIS.tex:962–980`, Eq. (12)
evaluated via Eq. (43) `highSnrIPlusTerm`). -/
def highSnrSuboptIPlus (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
    simplexCoeff k * highSnrIPlusTerm eta snrBarU snrBarE ρ N l k

/-- Definitional expansion of `highSnrSuboptIPlus`. -/
theorem highSnrSuboptIPlus_def (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) :
    highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k * highSnrIPlusTerm eta snrBarU snrBarE ρ N l k := rfl

/-- Section V-B per-$l$ component $\mathcal{P}_1^{(l)} = \exp(-\mu_{\text{U}}^2
\bar{\Gamma}_{\text{U}} / (\rho \lambda_{\text{E}}^{(l)}))$ in Eq. (41)
(`\eqref{eq_SS_asym_breakups_T}`). -/
def highSnrSuboptP1Term (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) : ℝ :=
  Real.exp (-risMuU eta N ^ 2 * snrBarU / (ρ * risLambdaEL eta N l snrBarE))

/-- Definitional expansion of `highSnrSuboptP1Term`. -/
theorem highSnrSuboptP1Term_def (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) :
    highSnrSuboptP1Term eta snrBarU snrBarE ρ N l =
      Real.exp (-risMuU eta N ^ 2 * snrBarU / (ρ * risLambdaEL eta N l snrBarE)) := rfl

/-- Section V-B per-$l$ component $\mathcal{P}_2^{(l)} = J_+^{(M,l)} - I_+^{(M,l)}$ in Eq. (41)
(`\eqref{eq_SS_asym_breakups_T}`). -/
def highSnrSuboptP2Term (eta snrBarU snrBarE ρ : ℝ) (M N l : ℕ) : ℝ :=
  highSnrSuboptJPlus eta snrBarU snrBarE ρ N M l -
    highSnrSuboptIPlus eta snrBarU snrBarE ρ N M l

/-- Definitional expansion of `highSnrSuboptP2Term`. -/
theorem highSnrSuboptP2Term_def (eta snrBarU snrBarE ρ : ℝ) (M N l : ℕ) :
    highSnrSuboptP2Term eta snrBarU snrBarE ρ M N l =
      highSnrSuboptJPlus eta snrBarU snrBarE ρ N M l -
        highSnrSuboptIPlus eta snrBarU snrBarE ρ N M l := rfl

/-- Section V-B per-$l$ component $\mathcal{P}_3^{(l)} = \sum_{m=1}^M (-1)^m \binom{M}{m}
I_+^{(m,l)}$ in Eq. (41) (`\eqref{eq_SS_asym_breakups_T}`). -/
def highSnrSuboptP3Term (eta snrBarU snrBarE ρ : ℝ) (M N l : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
    highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l

/-- Definitional expansion of `highSnrSuboptP3Term`. -/
theorem highSnrSuboptP3Term_def (eta snrBarU snrBarE ρ : ℝ) (M N l : ℕ) :
    highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l =
      ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l := rfl

/-- Section V-B Eq. (37) (`\eqref{eq_SS_P1}`):
$\mathcal{P}_1 = 1 + \sum_{l=1}^L (-1)^l \binom{L}{l} \exp(-\mu_{\text{U}}^2 \bar{\Gamma}_{\text{U}}
/ (\rho \lambda_{\text{E}}^{(l)}))$. -/
def highSnrSuboptP1 (eta snrBarU snrBarE ρ : ℝ) (N L : ℕ) : ℝ :=
  1 + ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
    highSnrSuboptP1Term eta snrBarU snrBarE ρ N l

/-- Definitional expansion of `highSnrSuboptP1`. -/
theorem highSnrSuboptP1_def (eta snrBarU snrBarE ρ : ℝ) (N L : ℕ) :
    highSnrSuboptP1 eta snrBarU snrBarE ρ N L =
      1 + ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
        highSnrSuboptP1Term eta snrBarU snrBarE ρ N l := rfl

/-- Section V-B Eq. (38) (`\eqref{eq_SS_P2_first}`):
$\mathcal{P}_2 = \sum_{m=1}^M \sum_{j=1}^m (-1)^{m+j} \binom{M}{m} \binom{m}{j}
\sum_{l=1}^L (-1)^l \binom{L}{l} (J_+^{(j,l)} - I_+^{(j,l)})$. -/
def highSnrSuboptP2 (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 m,
    (-1 : ℝ) ^ (m + j) * (M.choose m : ℝ) * (m.choose j : ℝ) *
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
        (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
          highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l)

/-- Definitional expansion of `highSnrSuboptP2`. -/
theorem highSnrSuboptP2_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptP2 eta snrBarU snrBarE ρ M N L =
      ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ (m + j) * (M.choose m : ℝ) * (m.choose j : ℝ) *
          ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
            (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
              highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l) := rfl

/-- Section V-B Eq. (39) (`\eqref{eq_SS_P3}`):
$\mathcal{P}_3 = \sum_{l=1}^L (-1)^l \binom{L}{l} \sum_{m=1}^M (-1)^m \binom{M}{m} I_+^{(m,l)}$. -/
def highSnrSuboptP3 (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
    highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l

/-- Definitional expansion of `highSnrSuboptP3`. -/
theorem highSnrSuboptP3_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptP3 eta snrBarU snrBarE ρ M N L =
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
        highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l := rfl

/-- **Eq. (40) (`\eqref{eq_SS_P2}`) Binomial-Inversion Collapse of $\mathcal{P}_2$**: for $M \ge 1$,
$\mathcal{P}_2 = \sum_{l=1}^L (-1)^l \binom{L}{l} (J_+^{(M,l)} - I_+^{(M,l)})$. -/
theorem highSnrSuboptP2_eq {M : ℕ} (hM : 1 ≤ M) (eta snrBarU snrBarE ρ : ℝ) (N L : ℕ) :
    highSnrSuboptP2 eta snrBarU snrBarE ρ M N L =
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
        highSnrSuboptP2Term eta snrBarU snrBarE ρ M N l := by
  rw [highSnrSuboptP2_def,
    suboptHighSnrP2_collapse hM (fun j ↦ ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
      (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
        highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l))]
  rfl

/-- **Eqs. (37)–(41) (`\eqref{eq_SS_P1}`–`\eqref{eq_SS_asym_breakups_T}`) High-SNR Breakup
Identity**: for $M \ge 1$ and $L \ge 1$, substituting Theorem 1 Case 2 at $\xi = 1$ and zero noise
floor decomposes $\mathcal{P}_{\text{out}} = 1 - \mathcal{P}_1 - \mathcal{P}_2 - \mathcal{P}_3$ into
$\sum_{l=1}^L (-1)^{l+1} \binom{L}{l} (\mathcal{P}_1^{(l)} + \mathcal{P}_2^{(l)} +
\mathcal{P}_3^{(l)})$. -/
theorem highSnrSubopt_breakup_eq {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (eta snrBarU snrBarE ρ : ℝ) (N : ℕ) :
    let IMinusHigh := fun m l ↦
      1 - highSnrSuboptP1Term eta snrBarU snrBarE ρ N l +
        ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
          (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
            highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l)
    1 - (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            (IMinusHigh m l + highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l)) =
      1 - highSnrSuboptP1 eta snrBarU snrBarE ρ N L -
        highSnrSuboptP2 eta snrBarU snrBarE ρ M N L -
        highSnrSuboptP3 eta snrBarU snrBarE ρ M N L ∧
    1 - highSnrSuboptP1 eta snrBarU snrBarE ρ N L -
        highSnrSuboptP2 eta snrBarU snrBarE ρ M N L -
        highSnrSuboptP3 eta snrBarU snrBarE ρ M N L =
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
        (highSnrSuboptP1Term eta snrBarU snrBarE ρ N l +
          highSnrSuboptP2Term eta snrBarU snrBarE ρ M N l +
          highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l) := by
  dsimp only
  have haltM : (∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ)) = -1 := by
    have hico : Finset.Ico 1 M.succ = Finset.Icc 1 M := by ext k; simp
    have hbin := add_pow (-1 : ℝ) (1 : ℝ) M
    rw [neg_add_cancel, zero_pow (by omega : M ≠ 0),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M), hico] at hbin
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
    linarith
  have haltL : (∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ)) = -1 := by
    have hico : Finset.Ico 1 L.succ = Finset.Icc 1 L := by ext k; simp
    have hbin := add_pow (-1 : ℝ) (1 : ℝ) L
    rw [neg_add_cancel, zero_pow (by omega : L ≠ 0),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos L), hico] at hbin
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
    linarith
  constructor
  · have hp1 :
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            (1 - highSnrSuboptP1Term eta snrBarU snrBarE ρ N l)) =
          highSnrSuboptP1 eta snrBarU snrBarE ρ N L := by
      have hprod :
          (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
            (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
               (1 - highSnrSuboptP1Term eta snrBarU snrBarE ρ N l)) =
          (∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ)) *
            ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
              (1 - highSnrSuboptP1Term eta snrBarU snrBarE ρ N l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [pow_add]
        ring
      rw [hprod, haltM, highSnrSuboptP1_def]
      have hsub :
          (∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
            (1 - highSnrSuboptP1Term eta snrBarU snrBarE ρ N l)) =
          (∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ)) -
            ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
              highSnrSuboptP1Term eta snrBarU snrBarE ρ N l := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsub, haltL]
      ring
    have hp2 :
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            (∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
              (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
                highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l))) =
          highSnrSuboptP2 eta snrBarU snrBarE ρ M N L := by
      rw [highSnrSuboptP2_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcomm :
          (∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
              (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
                highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l)) =
          ∑ l ∈ Finset.Icc 1 L, ∑ j ∈ Finset.Icc 1 m,
            (-1 : ℝ) ^ (m + j) * (M.choose m : ℝ) * (m.choose j : ℝ) *
              ((-1 : ℝ) ^ l * (L.choose l : ℝ) *
                (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
                  highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add, pow_add]
        ring
      rw [hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
    have hp3 :
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l) =
          highSnrSuboptP3 eta snrBarU snrBarE ρ M N L := by
      rw [Finset.sum_comm, highSnrSuboptP3_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [highSnrSuboptP3Term_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_add]
      ring
    have hsplit :
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            (1 - highSnrSuboptP1Term eta snrBarU snrBarE ρ N l +
              (∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
                (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
                  highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l)) +
              highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l)) =
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            (1 - highSnrSuboptP1Term eta snrBarU snrBarE ρ N l)) +
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            (∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
              (highSnrSuboptJPlus eta snrBarU snrBarE ρ N j l -
                highSnrSuboptIPlus eta snrBarU snrBarE ρ N j l))) +
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) *
            highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsplit, hp1, hp2, hp3]
    ring
  · rw [highSnrSuboptP1_def, highSnrSuboptP2_eq hM, highSnrSuboptP3_def]
    have hsum :
        (∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
          (highSnrSuboptP1Term eta snrBarU snrBarE ρ N l +
            highSnrSuboptP2Term eta snrBarU snrBarE ρ M N l +
            highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l)) =
        -(∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
            highSnrSuboptP1Term eta snrBarU snrBarE ρ N l) -
          (∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
            highSnrSuboptP2Term eta snrBarU snrBarE ρ M N l) -
          (∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l * (L.choose l : ℝ) *
            highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [pow_succ]
      ring
    linarith

private lemma highSnr_qApproxSum_pow_eq_simplex {eta snrBarU snrBarE ρ : ℝ}
    {N m l : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
        expDensity (risLambdaEL eta N l snrBarE) x =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k *
          risTailIntegrand (ρ / snrBarU) (suboptSigmaK eta N k ^ 2)
            (risLambdaEL eta N l snrBarE) 0 (risMuU eta N) x := by
  rw [pow_qApproxSum_eq hm, expDensity_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [risTailIntegrand_def]
  have hk_pos : 0 < simplexWeightedRate k := simplexWeightedRate_pos hm hk
  have hexp_eq :
      -simplexWeightedRate k *
          ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ 2 / 2 =
        -(Real.sqrt (0 + (ρ / snrBarU) * x) - risMuU eta N) ^ 2 /
          (2 * suboptSigmaK eta N k ^ 2) := by
    rw [suboptSigmaK_def, div_pow, div_pow, Real.sq_sqrt hk_pos.le, zero_add,
      show ρ * x / snrBarU = (ρ / snrBarU) * x by ring]
    field_simp
  rw [hexp_eq]
  ring

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma highSnr_qApproxSum_pow_fun_eq_simplex {eta snrBarU snrBarE ρ : ℝ}
    {N m l : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦
        qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          expDensity (risLambdaEL eta N l snrBarE) x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k *
          risTailIntegrand (ρ / snrBarU) (suboptSigmaK eta N k ^ 2)
            (risLambdaEL eta N l snrBarE) 0 (risMuU eta N) x :=
  funext (highSnr_qApproxSum_pow_eq_simplex hm)

private lemma integrableOn_highSnr_simplex_term {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    IntegrableOn (fun x ↦ simplexCoeff k *
      risTailIntegrand (ρ / snrBarU) (suboptSigmaK eta N k ^ 2)
        (risLambdaEL eta N l snrBarE) 0 (risMuU eta N) x) (Set.Ioi x₀) volume :=
  (integrableOn_risTailIntegrand (div_pos hρ hU)
    (sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk))
    (risLambdaEL_pos heta hE hN hl) (by positivity)).const_mul _

private lemma integrableOn_highSnr_qApproxSum_pow {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    IntegrableOn
      (fun x ↦ qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
        expDensity (risLambdaEL eta N l snrBarE) x)
      (Set.Ioi x₀) volume := by
  rw [highSnr_qApproxSum_pow_fun_eq_simplex hm]
  exact integrableOn_finset_sum_aux _ fun k hk ↦
    integrableOn_highSnr_simplex_term heta hU hE hρ hN hm hl hx₀ hk

private lemma highSnrSuboptJPlus_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    highSnrSuboptJPlus eta snrBarU snrBarE ρ N m l =
      ∫ x in Set.Ioi (0 : ℝ),
        qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          expDensity (risLambdaEL eta N l snrBarE) x := by
  rw [highSnr_qApproxSum_pow_fun_eq_simplex hm,
    integral_finsetSum _ (fun k hk ↦
      integrableOn_highSnr_simplex_term heta hU hE hρ hN hm hl le_rfl hk),
    highSnrSuboptJPlus_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul,
    integral_Ioi_risTailIntegrand (div_pos hρ hU)
      (sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk))
      (risLambdaEL_pos heta hE hN hl) (by positivity)]

private lemma highSnrSuboptIPlus_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    let x₀ := risMuU eta N ^ 2 * snrBarU / ρ
    highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l =
      ∫ x in Set.Ioi x₀,
        qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          expDensity (risLambdaEL eta N l snrBarE) x := by
  dsimp only
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hx₀ : 0 ≤ x₀ := by positivity
  rw [highSnr_qApproxSum_pow_fun_eq_simplex hm,
    integral_finsetSum _ (fun k hk ↦
      integrableOn_highSnr_simplex_term heta hU hE hρ hN hm hl hx₀ hk),
    highSnrSuboptIPlus_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hterm := highSnrIPlusTerm_eq_integral heta hU hE hρ hN hm hl hk
  dsimp only at hterm
  rw [← hterm]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [risTailIntegrand_def, zero_add, mul_div_right_comm]

private lemma integral_Ioi_pos_of_continuousOn_sub {x₀ : ℝ} {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi x₀) volume)
    (hg_int : IntegrableOn g (Set.Ioi x₀) volume)
    (h_le : ∀ x ∈ Set.Ioi x₀, f x ≤ g x)
    (h_lt : ∀ x ∈ Set.Icc (x₀ + 1) (x₀ + 2), f x < g x)
    (hcont : ContinuousOn (fun x ↦ g x - f x) (Set.Icc (x₀ + 1) (x₀ + 2))) :
    (∫ x in Set.Ioi x₀, f x) < ∫ x in Set.Ioi x₀, g x := by
  have hsub : Set.Icc (x₀ + 1) (x₀ + 2) ⊆ Set.Ioi x₀ := fun x hx ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hx).1])
  have hdiff_int : IntegrableOn (fun x ↦ g x - f x) (Set.Ioi x₀) volume := hg_int.sub hf_int
  have hmono_set :
      (∫ x in Set.Icc (x₀ + 1) (x₀ + 2), g x - f x) ≤ ∫ x in Set.Ioi x₀, g x - f x :=
    setIntegral_mono_set hdiff_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ sub_nonneg.mpr (h_le x hx))
      hsub.eventuallySubset
  have hmin_mem : ∃ u₀ ∈ Set.Icc (x₀ + 1) (x₀ + 2),
      ∀ x ∈ Set.Icc (x₀ + 1) (x₀ + 2), g u₀ - f u₀ ≤ g x - f x :=
    isCompact_Icc.exists_isMinOn ⟨x₀ + 3 / 2, by constructor <;> linarith⟩ hcont
  obtain ⟨u₀, hu₀_icc, hu₀_min⟩ := hmin_mem
  have hu₀_pos : 0 < g u₀ - f u₀ := sub_pos.mpr (h_lt u₀ hu₀_icc)
  have hconst_le :
      (∫ _ in Set.Icc (x₀ + 1) (x₀ + 2), g u₀ - f u₀) ≤
        ∫ x in Set.Icc (x₀ + 1) (x₀ + 2), g x - f x :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hdiff_int.mono_set hsub)
      measurableSet_Icc fun x hx ↦ hu₀_min x hx
  have hconst_val : (∫ _ in Set.Icc (x₀ + 1) (x₀ + 2), g u₀ - f u₀) = g u₀ - f u₀ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [integral_sub hg_int hf_int] at hmono_set
  linarith

private lemma continuous_highSnr_qApproxSum (eta snrBarU : ℝ) (N : ℕ) (ρ : ℝ) :
    Continuous (fun x : ℝ ↦
      qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)) := by
  rw [show qApproxSum = fun z ↦ ∑ i : Fin 3, (qApproxWeight i / 2) *
      Real.exp (-qApproxRate i * z ^ 2 / 2) from funext qApproxSum_def]
  fun_prop

private lemma continuous_expDensity_risLambdaEL (eta : ℝ) (N l : ℕ) (snrBarE : ℝ) :
    Continuous (expDensity (risLambdaEL eta N l snrBarE)) := by
  rw [show expDensity (risLambdaEL eta N l snrBarE) =
      fun x ↦ (1 / risLambdaEL eta N l snrBarE) *
        Real.exp (-x / risLambdaEL eta N l snrBarE) from funext (expDensity_def _)]
  fun_prop

private lemma integrableOn_highSnrSuboptP3Integrand {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hE : 0 < snrBarE) {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (K : ℕ) :
    IntegrableOn (fun x : ℝ ↦
      ((1 - qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) /
        risSigmaU eta N)) ^ K - 1) * expDensity (risLambdaEL eta N l snrBarE) x)
      (Set.Ioi x₀) volume := by
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hcont_q := continuous_highSnr_qApproxSum eta snrBarU N ρ
  have hcont_d := continuous_expDensity_risLambdaEL eta N l snrBarE
  refine ((integrableOn_Ioi_expDensity hlam).mono_set (Set.Ioi_subset_Ioi hx₀)).mono'
    (((continuous_const.sub hcont_q).pow K |>.sub continuous_const).mul
      hcont_d).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
  have hq0 : 0 < q := qApproxSum_pos _
  have h5 := qApproxSum_le_five_twelfths
    ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
  have hq1 : q ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - q) ^ K := pow_nonneg (sub_nonneg.mpr hq1) K
  have hpow1 : (1 - q) ^ K ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
  have hd_nn : 0 ≤ expDensity (risLambdaEL eta N l snrBarE) x := by
    rw [expDensity_def]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith), abs_of_nonneg hd_nn]
  nlinarith

/-- **Section V-B Bounds on $J_+^{(m,l)}$ (`RIS.tex:1005–1007`)**: for $m \ge 1$,
$0 < J_+^{(m,l)} < 1$. -/
theorem highSnrSuboptJPlus_bounds {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    0 < highSnrSuboptJPlus eta snrBarU snrBarE ρ N m l ∧
      highSnrSuboptJPlus eta snrBarU snrBarE ρ N m l < 1 := by
  rw [highSnrSuboptJPlus_eq_integral heta hU hE hρ hN hm hl]
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hint := integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN hm hl le_rfl
  have hcont_q := continuous_highSnr_qApproxSum eta snrBarU N ρ
  have hcont_d := continuous_expDensity_risLambdaEL eta N l snrBarE
  constructor
  · have hpos := integral_Ioi_pos_of_continuousOn_sub (x₀ := 0) integrableOn_zero hint
      (fun x _ ↦ mul_nonneg (pow_nonneg (qApproxSum_pos _).le m)
        (by rw [expDensity_def]; positivity))
      (fun x _ ↦ mul_pos (pow_pos (qApproxSum_pos _) m) (by rw [expDensity_def]; positivity))
      (((hcont_q.pow m).mul hcont_d).sub continuous_const).continuousOn
    simpa using hpos
  · have hlt := integral_Ioi_pos_of_continuousOn_sub (x₀ := 0) hint
      (integrableOn_Ioi_expDensity hlam)
      (fun x _ ↦ by
        have h5 := qApproxSum_le_five_twelfths
          ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
        exact mul_le_of_le_one_left (by rw [expDensity_def]; positivity)
          (pow_le_one₀ (qApproxSum_pos _).le (by linarith)))
      (fun x _ ↦ by
        have h5 := qApproxSum_le_five_twelfths
          ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
        exact mul_lt_of_lt_one_left (by rw [expDensity_def]; positivity)
          (pow_lt_one₀ (qApproxSum_pos _).le (by linarith) (by omega)))
      (hcont_d.sub ((hcont_q.pow m).mul hcont_d)).continuousOn
    have h1 : ∫ x in Set.Ioi (0 : ℝ), expDensity (risLambdaEL eta N l snrBarE) x = 1 := by
      have htotal := integral_Ioi_expMaxPdf hlam (K := 1) le_rfl
      rw [show expMaxPdf (risLambdaEL eta N l snrBarE) 1 =
          expDensity (risLambdaEL eta N l snrBarE) by
        ext x
        rw [expMaxPdf_def, expDensity_def, Finset.Icc_self, Finset.sum_singleton,
          Nat.choose_self, Nat.cast_one, relayScaledLambda_def, Nat.cast_one, div_one]
        norm_num] at htotal
      exact htotal
    linarith

private lemma expDensity_risLambdaEL_pos {eta snrBarE : ℝ} (heta : 0 < eta) (hE : 0 < snrBarE)
    {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l) (x : ℝ) :
    0 < expDensity (risLambdaEL eta N l snrBarE) x := by
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  rw [expDensity_def]
  positivity

/-- **Section V-B Bounds on $I_+^{(m,l)}$ (`RIS.tex:1005–1007`)**: for $m \ge 1$,
$0 < I_+^{(m,l)} < 1$. -/
theorem highSnrSuboptIPlus_bounds {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    0 < highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l ∧
      highSnrSuboptIPlus eta snrBarU snrBarE ρ N m l < 1 := by
  have hi := highSnrSuboptIPlus_eq_integral heta hU hE hρ hN hm hl
  dsimp only at hi
  rw [hi]
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hx₀ : 0 ≤ x₀ := by positivity
  have hint := integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN hm hl hx₀
  have hcont_q := continuous_highSnr_qApproxSum eta snrBarU N ρ
  have hcont_d := continuous_expDensity_risLambdaEL eta N l snrBarE
  constructor
  · have hpos := integral_Ioi_pos_of_continuousOn_sub (x₀ := x₀) integrableOn_zero hint
      (fun x _ ↦ mul_nonneg (pow_nonneg (qApproxSum_pos _).le m)
        (expDensity_risLambdaEL_pos heta hE hN hl x).le)
      (fun x _ ↦ mul_pos (pow_pos (qApproxSum_pos _) m)
        (expDensity_risLambdaEL_pos heta hE hN hl x))
      (((hcont_q.pow m).mul hcont_d).sub continuous_const).continuousOn
    simpa using hpos
  · have hint0 := integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN hm hl le_rfl
    have hle_j :
        (∫ x in Set.Ioi x₀,
          qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
            expDensity (risLambdaEL eta N l snrBarE) x) ≤
        ∫ x in Set.Ioi (0 : ℝ),
          qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
            expDensity (risLambdaEL eta N l snrBarE) x :=
      setIntegral_mono_set hint0
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
          mul_nonneg (pow_nonneg (qApproxSum_pos _).le m)
            (expDensity_risLambdaEL_pos heta hE hN hl x).le)
        (Set.Ioi_subset_Ioi hx₀).eventuallySubset
    rw [← highSnrSuboptJPlus_eq_integral heta hU hE hρ hN hm hl] at hle_j
    linarith [(highSnrSuboptJPlus_bounds heta hU hE hρ hN hm hl).2]

/-- **Section V-B Strict Decrease of $J_+^{(m,l)}$ in $m$ (`RIS.tex:1004–1007`)**: for
$1 \le m_1 < m_2$, $J_+^{(m_2, l)} < J_+^{(m_1, l)}$. -/
theorem highSnrSuboptJPlus_strictAnti_m {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m₁ m₂ l : ℕ} (hN : 1 ≤ N) (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) (hl : 1 ≤ l) :
    highSnrSuboptJPlus eta snrBarU snrBarE ρ N m₂ l <
      highSnrSuboptJPlus eta snrBarU snrBarE ρ N m₁ l := by
  have hm₂ : 1 ≤ m₂ := by omega
  rw [highSnrSuboptJPlus_eq_integral heta hU hE hρ hN hm₂ hl,
    highSnrSuboptJPlus_eq_integral heta hU hE hρ hN hm₁ hl]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hcont_q := continuous_highSnr_qApproxSum eta snrBarU N ρ
  have hcont_d := continuous_expDensity_risLambdaEL eta N l snrBarE
  refine integral_Ioi_pos_of_continuousOn_sub (x₀ := 0)
    (integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN hm₂ hl le_rfl)
    (integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN hm₁ hl le_rfl)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    (((hcont_q.pow m₁).mul hcont_d).sub
      ((hcont_q.pow (m₁.succ + d)).mul hcont_d)).continuousOn
  · set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have h5 := qApproxSum_le_five_twelfths
      ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq_le : q ≤ 1 := by linarith
    have hpow : q ^ (m₁.succ + d) ≤ q ^ m₁ := by
      rw [show m₁.succ + d = m₁ + (d + 1) by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (qApproxSum_pos _).le m₁)
        (pow_le_one₀ (qApproxSum_pos _).le hq_le)
    exact mul_le_mul_of_nonneg_right hpow (expDensity_risLambdaEL_pos heta hE hN hl x).le
  · set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have h5 := qApproxSum_le_five_twelfths
      ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq_lt : q < 1 := by linarith
    have hpow : q ^ (m₁.succ + d) < q ^ m₁ := by
      rw [show m₁.succ + d = m₁ + (d + 1) by omega, pow_add]
      exact mul_lt_of_lt_one_right (pow_pos (qApproxSum_pos _) m₁)
        (pow_lt_one₀ (qApproxSum_pos _).le hq_lt (Nat.succ_ne_zero d))
    exact mul_lt_mul_of_pos_right hpow (expDensity_risLambdaEL_pos heta hE hN hl x)

/-- **Section V-B Strict Decrease of $I_+^{(m,l)}$ in $m$ (`RIS.tex:1004–1007`)**: for
$1 \le m_1 < m_2$, $I_+^{(m_2, l)} < I_+^{(m_1, l)}$. -/
theorem highSnrSuboptIPlus_strictAnti_m {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m₁ m₂ l : ℕ} (hN : 1 ≤ N) (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) (hl : 1 ≤ l) :
    highSnrSuboptIPlus eta snrBarU snrBarE ρ N m₂ l <
      highSnrSuboptIPlus eta snrBarU snrBarE ρ N m₁ l := by
  have hm₂ : 1 ≤ m₂ := by omega
  have hi2 := highSnrSuboptIPlus_eq_integral heta hU hE hρ hN hm₂ hl
  have hi1 := highSnrSuboptIPlus_eq_integral heta hU hE hρ hN hm₁ hl
  dsimp only at hi1 hi2
  rw [hi2, hi1]
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hx₀ : 0 ≤ x₀ := by positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hcont_q := continuous_highSnr_qApproxSum eta snrBarU N ρ
  have hcont_d := continuous_expDensity_risLambdaEL eta N l snrBarE
  refine integral_Ioi_pos_of_continuousOn_sub (x₀ := x₀)
    (integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN hm₂ hl hx₀)
    (integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN hm₁ hl hx₀)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    (((hcont_q.pow m₁).mul hcont_d).sub
      ((hcont_q.pow (m₁.succ + d)).mul hcont_d)).continuousOn
  · set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have h5 := qApproxSum_le_five_twelfths
      ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq_le : q ≤ 1 := by linarith
    have hpow : q ^ (m₁.succ + d) ≤ q ^ m₁ := by
      rw [show m₁.succ + d = m₁ + (d + 1) by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (qApproxSum_pos _).le m₁)
        (pow_le_one₀ (qApproxSum_pos _).le hq_le)
    exact mul_le_mul_of_nonneg_right hpow (expDensity_risLambdaEL_pos heta hE hN hl x).le
  · set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have h5 := qApproxSum_le_five_twelfths
      ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq_lt : q < 1 := by linarith
    have hpow : q ^ (m₁.succ + d) < q ^ m₁ := by
      rw [show m₁.succ + d = m₁ + (d + 1) by omega, pow_add]
      exact mul_lt_of_lt_one_right (pow_pos (qApproxSum_pos _) m₁)
        (pow_lt_one₀ (qApproxSum_pos _).le hq_lt (Nat.succ_ne_zero d))
    exact mul_lt_mul_of_pos_right hpow (expDensity_risLambdaEL_pos heta hE hN hl x)

private lemma highSnrSuboptP3Term_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {M N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l) :
    let x₀ := risMuU eta N ^ 2 * snrBarU / ρ
    highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l =
      ∫ x in Set.Ioi x₀,
        ((1 - qApproxSum
            ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)) ^ M - 1) *
          expDensity (risLambdaEL eta N l snrBarE) x := by
  dsimp only
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hx₀ : 0 ≤ x₀ := by positivity
  rw [highSnrSuboptP3Term_def]
  have hint_m : ∀ m ∈ Finset.Icc 1 M,
      IntegrableOn (fun x ↦ (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        (qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          expDensity (risLambdaEL eta N l snrBarE) x)) (Set.Ioi x₀) volume := fun m hm ↦
    (integrableOn_highSnr_qApproxSum_pow heta hU hE hρ hN
      (Finset.mem_Icc.mp hm).1 hl hx₀).const_mul _
  have hfun :
      (fun x : ℝ ↦
        ((1 - qApproxSum
            ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)) ^ M - 1) *
          expDensity (risLambdaEL eta N l snrBarE) x) =
      fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        (qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          expDensity (risLambdaEL eta N l snrBarE) x) := by
    funext x
    set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hico : Finset.Ico 1 M.succ = Finset.Icc 1 M := by ext k; simp
    rw [sub_eq_add_neg 1 q, add_comm (1 : ℝ) (-q), add_pow (-q) 1 M,
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M), hico]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_eq_neg_one_mul q, mul_pow]
    ring
  rw [hfun, integral_finsetSum _ hint_m]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact highSnrSuboptIPlus_eq_integral heta hU hE hρ hN (Finset.mem_Icc.mp hm).1 hl

/-- **Section V-B Negativity of $\mathcal{P}_3^{(l)}$ (`RIS.tex:1007–1012`)**: for $M \ge 1$,
$\mathcal{P}_3^{(l)} < 0$. -/
theorem highSnrSuboptP3Term_neg {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {M N l : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hl : 1 ≤ l) :
    highSnrSuboptP3Term eta snrBarU snrBarE ρ M N l < 0 := by
  have hp3 := highSnrSuboptP3Term_eq_integral heta hU hE hρ (M := M) hN hl
  dsimp only at hp3
  rw [hp3]
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hx₀ : 0 ≤ x₀ := by positivity
  have hcont_q := continuous_highSnr_qApproxSum eta snrBarU N ρ
  have hcont_d := continuous_expDensity_risLambdaEL eta N l snrBarE
  let f : ℝ → ℝ := fun x ↦
    ((1 - qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)) ^ M - 1) *
      expDensity (risLambdaEL eta N l snrBarE) x
  have hf_int : IntegrableOn f (Set.Ioi x₀) volume :=
    integrableOn_highSnrSuboptP3Integrand heta hE hN hl hx₀ M
  have hlt := integral_Ioi_pos_of_continuousOn_sub (x₀ := x₀) hf_int integrableOn_zero
    (fun x _ ↦ by
      dsimp only [f]
      set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
      have hq0 : 0 < q := qApproxSum_pos _
      have h5 := qApproxSum_le_five_twelfths
        ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
      have hq1 : q ≤ 1 := by linarith
      have hpow1 : (1 - q) ^ M ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (expDensity_risLambdaEL_pos heta hE hN hl x).le)
    (fun x _ ↦ by
      dsimp only [f]
      set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
      have hq0 : 0 < q := qApproxSum_pos _
      have h5 := qApproxSum_le_five_twelfths
        ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
      have hq1 : q ≤ 1 := by linarith
      have hpow1 : (1 - q) ^ M < 1 := pow_lt_one₀ (sub_nonneg.mpr hq1) (by linarith) (by omega)
      exact mul_neg_of_neg_of_pos (by linarith) (expDensity_risLambdaEL_pos heta hE hN hl x))
    (continuous_const.sub (((continuous_const.sub hcont_q).pow M |>.sub continuous_const).mul
      hcont_d)).continuousOn
  simpa [f] using hlt

/-- **Section V-B Strict Increase of $|\mathcal{P}_3^{(l)}|$ in $M$ (`RIS.tex:1007–1012`)**: for
$1 \le M_1 < M_2$, $|\mathcal{P}_3^{(l)}(M_1)| < |\mathcal{P}_3^{(l)}(M_2)|$. -/
theorem abs_highSnrSuboptP3Term_strictMono_M {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {M₁ M₂ N l : ℕ} (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂) (hN : 1 ≤ N) (hl : 1 ≤ l) :
    |highSnrSuboptP3Term eta snrBarU snrBarE ρ M₁ N l| <
      |highSnrSuboptP3Term eta snrBarU snrBarE ρ M₂ N l| := by
  have hM₂ : 1 ≤ M₂ := by omega
  rw [abs_of_neg (highSnrSuboptP3Term_neg heta hU hE hρ hM₁ hN hl),
    abs_of_neg (highSnrSuboptP3Term_neg heta hU hE hρ hM₂ hN hl), neg_lt_neg_iff]
  have hp1 := highSnrSuboptP3Term_eq_integral heta hU hE hρ (M := M₁) hN hl
  have hp2 := highSnrSuboptP3Term_eq_integral heta hU hE hρ (M := M₂) hN hl
  dsimp only at hp1 hp2
  rw [hp2, hp1]
  set x₀ := risMuU eta N ^ 2 * snrBarU / ρ
  have hx₀ : 0 ≤ x₀ := by positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hcont_q := continuous_highSnr_qApproxSum eta snrBarU N ρ
  have hcont_d := continuous_expDensity_risLambdaEL eta N l snrBarE
  refine integral_Ioi_pos_of_continuousOn_sub (x₀ := x₀)
    (integrableOn_highSnrSuboptP3Integrand heta hE hN hl hx₀ (M₁.succ + d))
    (integrableOn_highSnrSuboptP3Integrand heta hE hN hl hx₀ M₁)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    ((((continuous_const.sub hcont_q).pow M₁ |>.sub continuous_const).mul hcont_d).sub
      (((continuous_const.sub hcont_q).pow (M₁.succ + d) |>.sub continuous_const).mul
        hcont_d)).continuousOn
  · set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq0 : 0 < q := qApproxSum_pos _
    have h5 := qApproxSum_le_five_twelfths
      ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq1 : q < 1 := by linarith
    have hpow : (1 - q) ^ (M₁.succ + d) ≤ (1 - q) ^ M₁ := by
      rw [show M₁.succ + d = M₁ + (d + 1) by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (by linarith) M₁)
        (pow_le_one₀ (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_right (by linarith) (expDensity_risLambdaEL_pos heta hE hN hl x).le
  · set q := qApproxSum ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq0 : 0 < q := qApproxSum_pos _
    have h5 := qApproxSum_le_five_twelfths
      ((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hq1 : q < 1 := by linarith
    have hpow : (1 - q) ^ (M₁.succ + d) < (1 - q) ^ M₁ := by
      rw [show M₁.succ + d = M₁ + (d + 1) by omega, pow_add]
      exact mul_lt_of_lt_one_right (pow_pos (by linarith) M₁)
        (pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero d))
    exact mul_lt_mul_of_pos_right (by linarith) (expDensity_risLambdaEL_pos heta hE hN hl x)

/-! ### 3. Dominant-Term High-SNR SS Sum (Eqs. (44)–(45)) -/

/-- High-SNR SS SOP sum in Eq. (45) (`\eqref{eq_SS_asymp}`), retaining the dominant $l = 1$
term of Eq. (44) (`\eqref{eq_SS_approx_hsnr}`) with $I_+^{(m, 1)}$ evaluated via
`highSnrIPlusTerm`. -/
def highSnrSuboptAsymp (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  (L : ℝ) *
    (Real.exp (-risMuU eta N ^ 2 * snrBarU / (ρ * risLambdaEL eta N 1 snrBarE)) +
      ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
          simplexCoeff k * highSnrIPlusTerm eta snrBarU snrBarE ρ N 1 k)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSuboptAsymp`. -/
theorem highSnrSuboptAsymp_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptAsymp eta snrBarU snrBarE ρ M N L =
      (L : ℝ) *
        (Real.exp (-risMuU eta N ^ 2 * snrBarU / (ρ * risLambdaEL eta N 1 snrBarE)) +
          ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
              simplexCoeff k * highSnrIPlusTerm eta snrBarU snrBarE ρ N 1 k) := rfl

/-- Exact bridge from Eq. (44) (`\eqref{eq_SS_approx_hsnr}`) to Eq. (45) (`\eqref{eq_SS_asymp}`):
`highSnrSuboptAsymp` equals $L (\mathcal{P}_1^{(1)} + \mathcal{P}_3^{(1)})$, the dominant $l = 1$
term of Eq. (44) multiplied by $\binom{L}{1} = L$. -/
theorem highSnrSuboptAsymp_eq_dominant_term (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptAsymp eta snrBarU snrBarE ρ M N L =
      (L : ℝ) * (highSnrSuboptP1Term eta snrBarU snrBarE ρ N 1 +
        highSnrSuboptP3Term eta snrBarU snrBarE ρ M N 1) := rfl

/-- `qApproxSum`-substituted version of Eq. (45) (`\eqref{eq_SS_asymp}`, `RIS.tex:1023–1025`),
obtained by replacing `gaussianQ` in `highSnrSuboptAsymp` with the 3-exponential sum
`qApproxSum`. -/
def highSnrSuboptAsympApprox (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  (L : ℝ) *
    (Real.exp (-risMuU eta N ^ 2 * snrBarU / (ρ * risLambdaEL eta N 1 snrBarE)) +
      ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
          let v := suboptSigmaK eta N k ^ 2
          let ups := suboptUpsilon eta snrBarU snrBarE ρ N 1 k
          let lam := risLambdaEL eta N 1 snrBarE
          let mu := risMuU eta N
          simplexCoeff k * ((snrBarU / (2 * ρ * lam * ups)) *
            (Real.exp (-mu ^ 2 * snrBarU / (ρ * lam)) +
              (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
                Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
                qApproxSum (Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups)))))

/-- Definitional expansion of `highSnrSuboptAsympApprox`. -/
theorem highSnrSuboptAsympApprox_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptAsympApprox eta snrBarU snrBarE ρ M N L =
      (L : ℝ) *
        (Real.exp (-risMuU eta N ^ 2 * snrBarU / (ρ * risLambdaEL eta N 1 snrBarE)) +
          ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
              let v := suboptSigmaK eta N k ^ 2
              let ups := suboptUpsilon eta snrBarU snrBarE ρ N 1 k
              let lam := risLambdaEL eta N 1 snrBarE
              let mu := risMuU eta N
              simplexCoeff k * ((snrBarU / (2 * ρ * lam * ups)) *
                (Real.exp (-mu ^ 2 * snrBarU / (ρ * lam)) +
                  (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
                    Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
                    qApproxSum (Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups))))) := rfl

end Papers.arxiv_2403_02963
