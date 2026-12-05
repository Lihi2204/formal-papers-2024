module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2412_05399.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Continuous Energy Estimates and Factor-of-Two Witnesses

Formalization of the continuous $L^2$ energy rate identity, Grönwall well-posedness bounds,
joint non-vacuity witness, and counterexamples ruling out naive factor-of-two variants of the
energy rate identity and differential inequality from Section 3 (`\label{sec:main}`) of
Brittany A. Erickson, `arXiv:2412.05399v3`.

## Main declarations

- `Papers.«arxiv-2412.05399».hasDerivWithinAt_charEnergy_eq`: continuous energy rate identity
  with a single `(W, Λₓ W)` term (Eq. `(5)` / `\eqref{eqn: energydot}`).
- `Papers.«arxiv-2412.05399».hasDerivWithinAt_charEnergy_le`: differential inequality
  `E'(t) ≤ (γ + 2α) E(t) ≤ 2(γ + α) E(t)` (Eq. `(7)` / `\eqref{eqn: energydot2}`).
- `Papers.«arxiv-2412.05399».charEnergy_le_exp_sharp`,
  `Papers.«arxiv-2412.05399».charEnergy_le_exp`,
  `Papers.«arxiv-2412.05399».charEnergy_le_exp_of_ic`: Grönwall exponential stability bounds.
- `Papers.«arxiv-2412.05399».nonvacuity_physical_char_energy_witness`: joint intended-domain
  witness with non-constant `V(x)`, non-constant `cBar(x)`, nonzero `Btilde`, and `E(0) > 0`.
- `Papers.«arxiv-2412.05399».disproof_energydot_factor_two`,
  `Papers.«arxiv-2412.05399».disproof_energydot2_factor_two`: compiling genuine-carrier
  counterexamples ruling out a doubled `(W, Λₓ W)` term or missing factor `2` on `α`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:main}`):
  - Energy rate identity `\eqref{eqn: energydot}`: `hasDerivWithinAt_charEnergy_eq` (and
    `disproof_energydot_factor_two`).
  - Energy rate bound `\eqref{eqn: energydot2}`: `hasDerivWithinAt_charEnergy_le` (and
    `disproof_energydot2_factor_two`).
  - Integrated Grönwall bound: `charEnergy_le_exp_sharp`, `charEnergy_le_exp`,
    `charEnergy_le_exp_of_ic`.
-/

public section

namespace Papers.arxiv_2412_05399

open MeasureTheory Set Filter
open scoped Topology Matrix

/-! ### Continuous Energy Rate Identity and Grönwall Well-Posedness Bounds -/

section EnergyEstimates

private lemma hasDerivWithinAt_intervalIntegral_of_continuousOn {a b c d t : ℝ}
    (hab : a ≤ b) (ht : t ∈ Icc c d) {G G' : ℝ → ℝ → ℝ}
    (hG_cont : ∀ τ ∈ Icc c d, ContinuousOn (G τ) (Icc a b))
    (hG'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hdiff : ∀ τ ∈ Icc c d, ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ G s x) (G' τ x) (Icc c d) τ) :
    HasDerivWithinAt (fun τ ↦ ∫ x in a..b, G τ x) (∫ x in a..b, G' t x) (Icc c d) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε' := ε / (b - a + 1)
  have hba1 : 0 < b - a + 1 := by linarith
  have hε' : 0 < ε' := div_pos hε hba1
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Icc c d ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG'_cont
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'
  filter_upwards [inter_mem_nhdsWithin (Icc c d) (Metric.ball_mem_nhds t hδ)] with τ hτ
  rcases hτ with ⟨hτ_mem, hτ_ball⟩
  have hdist_τ : |τ - t| < δ := by simpa [Real.dist_eq] using hτ_ball
  have hpoint : ∀ x ∈ Icc a b, |G τ x - G t x - (τ - t) * G' t x| ≤ ε' * |τ - t| := by
    intro x hx
    let h : ℝ → ℝ := fun s ↦ G s x - s * G' t x
    have hsub_uIcc : uIcc t τ ⊆ Icc c d := uIcc_subset_Icc ht hτ_mem
    have hh_deriv : ∀ s ∈ uIcc t τ, HasDerivWithinAt h (G' s x - G' t x) (uIcc t τ) s := by
      intro s hs
      have hG_s := (hdiff s (hsub_uIcc hs) x hx).mono hsub_uIcc
      simpa [h] using hG_s.fun_sub ((hasDerivWithinAt_id s (uIcc t τ)).mul_const (G' t x))
    have hh_bound : ∀ s ∈ uIcc t τ, ‖G' s x - G' t x‖ ≤ ε' := by
      intro s hs
      have hdist_st : dist (s, x) (t, x) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have habs_le : |s - t| ≤ |τ - t| := by
          rcases le_total t τ with htτ | hτt
          · rw [uIcc_of_le htτ] at hs
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr htτ)]
            linarith [hs.2]
          · rw [uIcc_comm, uIcc_of_le hτt] at hs
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hτt)]
            linarith [hs.1]
        exact habs_le.trans_lt hdist_τ
      have hlt := huc (s, x) ⟨hsub_uIcc hs, hx⟩ (t, x) ⟨ht, hx⟩ hdist_st
      rw [Real.dist_eq] at hlt
      simpa [Real.norm_eq_abs] using hlt.le
    have hmvt := (convex_uIcc t τ).norm_image_sub_le_of_norm_hasDerivWithin_le hh_deriv hh_bound
      left_mem_uIcc right_mem_uIcc
    have hdiff_eq : h τ - h t = G τ x - G t x - (τ - t) * G' t x := by simp only [h]; ring
    simpa [hdiff_eq, Real.norm_eq_abs] using hmvt
  have hGτ_int : IntervalIntegrable (G τ) volume a b :=
    (hG_cont τ hτ_mem).intervalIntegrable_of_Icc hab
  have hGt_int : IntervalIntegrable (G t) volume a b :=
    (hG_cont t ht).intervalIntegrable_of_Icc hab
  have hG't_int : IntervalIntegrable (fun x ↦ G' t x) volume a b :=
    (hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc hab
  have hint_eq :
      (∫ x in a..b, G τ x) - (∫ x in a..b, G t x) - (τ - t) • (∫ x in a..b, G' t x) =
        ∫ x in a..b, (G τ x - G t x - (τ - t) * G' t x) := by
    rw [← intervalIntegral.integral_sub hGτ_int hGt_int, smul_eq_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hGτ_int.sub hGt_int) (hG't_int.const_mul (τ - t))]
  rw [Real.norm_eq_abs, hint_eq]
  have hint_const : ∫ _ in a..b, (ε' * |τ - t|) = (b - a) * (ε' * |τ - t|) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  calc |∫ x in a..b, (G τ x - G t x - (τ - t) * G' t x)|
      ≤ ∫ x in a..b, |G τ x - G t x - (τ - t) * G' t x| :=
          intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, (ε' * |τ - t|) :=
          intervalIntegral.integral_mono_on hab
            ((hGτ_int.sub hGt_int).sub (hG't_int.const_mul (τ - t))).abs
            intervalIntegrable_const hpoint
    _ = ((b - a) * ε') * ‖τ - t‖ := by rw [hint_const, Real.norm_eq_abs]; ring
    _ ≤ ε * ‖τ - t‖ := by
          gcongr
          dsimp only [ε']
          rw [mul_div_assoc', div_le_iff₀ hba1]
          nlinarith [hε.le]

/-- Repaired energy rate identity \eqref{eqn: energydot}: for a classical solution $W$ of the
homogeneous characteristic system ($\tilde{F} = 0$) satisfying homogeneous characteristic boundary
conditions ($h_0 = h_L = 0$), the energy $E(t) = \|W(\cdot, t)\|^2$ is differentiable within
$[0, \infty)$ at every $t \ge 0$ with derivative
$$\dot{E}(t) = \bar{c}(L)(R_L^2 - 1) w_2(L, t)^2 + \bar{c}(0)(R_0^2 - 1) w_1(0, t)^2
  + (W, \Lambda_x W) + (W, \tilde{B} W) + (\tilde{B} W, W).$$
In contrast to the source paper, only a single $(W, \Lambda_x W)$ term appears because
$(W^T \Lambda W)_x = W_x^T \Lambda W + W^T \Lambda_x W + W^T \Lambda W_x$. -/
theorem hasDerivWithinAt_charEnergy_eq {cBar : ℝ → ℝ}
    {Btilde Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R₀ R_L L : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hL : 0 ≤ L)
    (hsol : IsCharHyperbolicSol cBar Btilde 0 L W)
    (hbc : CharBCHolds R₀ R_L 0 0 L W)
    (hΛ : ∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x)
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2)
      (Icc 0 L ×ˢ Ici 0))
    (hΛx_cont : ContinuousOn Λx (Icc 0 L))
    (hB_cont : ContinuousOn Btilde (Icc 0 L))
    {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (charEnergy L W)
      (cBar L * (R_L ^ 2 - 1) * (W L t 1) ^ 2 + cBar 0 * (R₀ ^ 2 - 1) * (W 0 t 0) ^ 2 +
        l2Inner L (fun x ↦ W x t) (fun x ↦ Λx x *ᵥ W x t) +
        l2Inner L (fun x ↦ W x t) (fun x ↦ Btilde x *ᵥ W x t) +
        l2Inner L (fun x ↦ Btilde x *ᵥ W x t) (fun x ↦ W x t))
      (Ici 0) t := by
  let c := max (0 : ℝ) (t - 1)
  let d := t + 1
  have ht_mem : t ∈ Icc c d := ⟨max_le ht (by linarith), by linarith⟩
  have hIcc_sub : Icc c d ⊆ Ici 0 := fun τ hτ ↦ le_trans (le_max_left 0 (t - 1)) hτ.1
  have hIcc_nhds : Icc c d ∈ 𝓝[Ici 0] t := by
    have hinter : Ici (0 : ℝ) ∩ Icc (t - 1) (t + 1) = Icc c d := by
      ext τ; simp only [mem_inter_iff, mem_Ici, mem_Icc, c, d, max_le_iff]; tauto
    rw [← hinter]
    exact inter_mem_nhdsWithin (Ici 0) (Icc_mem_nhds (by linarith) (by linarith))
  let Wt : ℝ → ℝ → Fin 2 → ℝ := fun x τ ↦ deriv (fun s ↦ W x s) τ
  let G : ℝ → ℝ → ℝ := fun τ x ↦ W x τ ⬝ᵥ W x τ
  let G' : ℝ → ℝ → ℝ := fun τ x ↦ 2 * (W x τ ⬝ᵥ Wt x τ)
  have hG_cont : ∀ τ ∈ Icc c d, ContinuousOn (G τ) (Icc 0 L) := fun τ hτ ↦
    let hWτ := hW_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, hIcc_sub hτ⟩
    continuousOn_dotProduct hWτ hWτ
  have hG'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Icc c d ×ˢ Icc 0 L) := by
    have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1)) (Icc c d ×ˢ Icc 0 L) :=
      (continuous_snd.prodMk continuous_fst).continuousOn
    have hsub : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) (Icc c d ×ˢ Icc 0 L) (Icc 0 L ×ˢ Ici 0) :=
      fun p hp ↦ ⟨hp.2, hIcc_sub hp.1⟩
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ W p.2 p.1) (Icc c d ×ˢ Icc 0 L) :=
      hW_cont.comp hswap hsub
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ Wt p.2 p.1) (Icc c d ×ˢ Icc 0 L) :=
      hWt_cont.comp hswap hsub
    exact (continuousOn_dotProduct h1 h2).const_mul 2
  rw [isCharHyperbolicSol_iff] at hsol
  rw [charBCHolds_iff] at hbc
  have hdiff_G : ∀ τ ∈ Icc c d, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun s ↦ G s x) (G' τ x) (Icc c d) τ := by
    intro τ hτ x hx
    obtain ⟨Wt₀, _, hWt₀, _, _⟩ := hsol x hx τ (hIcc_sub hτ)
    rw [hWt₀.deriv.symm] at hWt₀
    have hdot : HasDerivAt (fun s ↦ W x s ⬝ᵥ W x s) (2 * (W x τ ⬝ᵥ Wt x τ)) τ := by
      convert ((hasDerivAt_pi.mp hWt₀ 0).mul (hasDerivAt_pi.mp hWt₀ 0)).add
        ((hasDerivAt_pi.mp hWt₀ 1).mul (hasDerivAt_pi.mp hWt₀ 1)) using 1
      · ext s; simp [dotProduct, Fin.sum_univ_two]
      · simp [dotProduct, Fin.sum_univ_two]; ring
    exact hdot.hasDerivWithinAt
  have hderiv_Ici : HasDerivWithinAt (charEnergy L W) (∫ x in (0 : ℝ)..L, G' t x) (Ici 0) t := by
    have hderiv_Icc :
        HasDerivWithinAt (charEnergy L W) (∫ x in (0 : ℝ)..L, G' t x) (Icc c d) t := by
      have hfun : charEnergy L W = fun τ ↦ ∫ x in (0 : ℝ)..L, G τ x := by
        funext τ; rw [charEnergy_def, l2Inner_def]
      rw [hfun]
      exact hasDerivWithinAt_intervalIntegral_of_continuousOn hL ht_mem hG_cont hG'_cont hdiff_G
    exact hderiv_Icc.mono_of_mem_nhdsWithin hIcc_nhds
  let g : ℝ → ℝ := fun x ↦ W x t ⬝ᵥ (diagSpeedMat cBar x *ᵥ W x t)
  let g' : ℝ → ℝ := fun x ↦
    2 * (W x t ⬝ᵥ (Btilde x *ᵥ W x t - Wt x t)) + W x t ⬝ᵥ (Λx x *ᵥ W x t)
  have hg_deriv : ∀ x ∈ Icc 0 L, HasDerivAt g (g' x) x := by
    intro x hx
    obtain ⟨Wt₀, Wx₀, hWt₀, hWx₀, hpde⟩ := hsol x hx t ht
    rw [hWt₀.deriv.symm] at hpde
    simp only [Pi.zero_apply, add_zero] at hpde
    have hΛW := hasDerivAt_matrix_mulVec (hΛ x hx) hWx₀
    have hg_raw : HasDerivAt g
        (Wx₀ ⬝ᵥ (diagSpeedMat cBar x *ᵥ W x t) +
          W x t ⬝ᵥ (Λx x *ᵥ W x t + diagSpeedMat cBar x *ᵥ Wx₀)) x := by
      convert ((hasDerivAt_pi.mp hWx₀ 0).mul (hasDerivAt_pi.mp hΛW 0)).add
        ((hasDerivAt_pi.mp hWx₀ 1).mul (hasDerivAt_pi.mp hΛW 1)) using 1
      · ext ξ; simp [g, dotProduct, Fin.sum_univ_two]
      · simp [dotProduct, Fin.sum_univ_two]; ring
    have hg'_eq :
        Wx₀ ⬝ᵥ (diagSpeedMat cBar x *ᵥ W x t) +
            W x t ⬝ᵥ (Λx x *ᵥ W x t + diagSpeedMat cBar x *ᵥ Wx₀) = g' x := by
      rw [dotProduct_diagSpeedMat_mulVec, dotProduct_add, eq_sub_of_add_eq' hpde,
        dotProduct_comm _ (W x t)]
      dsimp only [g', Wt]
      ring
    rwa [hg'_eq] at hg_raw
  have hWt_slice : ContinuousOn (fun x ↦ Wt x t) (Icc 0 L) :=
    hWt_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hW_slice : ContinuousOn (fun x ↦ W x t) (Icc 0 L) :=
    hW_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hg'_cont : ContinuousOn g' (Icc 0 L) :=
    ((continuousOn_dotProduct hW_slice
      ((continuousOn_mulVec hB_cont hW_slice).sub hWt_slice)).const_mul 2).add
      (continuousOn_dotProduct hW_slice (continuousOn_mulVec hΛx_cont hW_slice))
  have hftc : ∫ x in (0 : ℝ)..L, g' x = g L - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hg_deriv x (uIcc_of_le hL ▸ hx))
      (hg'_cont.intervalIntegrable_of_Icc hL)
  have hbc0 := hbc t ht
  simp only [Pi.zero_apply, add_zero] at hbc0
  have hbdry : -(g L - g 0) =
      cBar L * (R_L ^ 2 - 1) * (W L t 1) ^ 2 + cBar 0 * (R₀ ^ 2 - 1) * (W 0 t 0) ^ 2 := by
    simp only [g, dotProduct, Fin.sum_univ_two, Fin.isValue, diagSpeedMat_mulVec_zero,
      diagSpeedMat_mulVec_one, hbc0.1, hbc0.2]
    ring
  have h_ΛW_int := intervalIntegrable_dotProduct hL hW_slice (continuousOn_mulVec hΛx_cont hW_slice)
  have h_BW_int := intervalIntegrable_dotProduct hL hW_slice (continuousOn_mulVec hB_cont hW_slice)
  have h_BW2_int := intervalIntegrable_dotProduct hL (continuousOn_mulVec hB_cont hW_slice) hW_slice
  have h_G't_int : IntervalIntegrable (fun x ↦ G' t x) volume 0 L :=
    ((continuousOn_dotProduct hW_slice hWt_slice).const_mul 2).intervalIntegrable_of_Icc hL
  have h_sum_eq :
      (fun x ↦ g' x + G' t x) =
        fun x ↦ W x t ⬝ᵥ (Λx x *ᵥ W x t) +
          (W x t ⬝ᵥ (Btilde x *ᵥ W x t) + (Btilde x *ᵥ W x t) ⬝ᵥ W x t) := by
    ext x
    simp only [g', G', dotProduct_sub]
    rw [dotProduct_comm (Btilde x *ᵥ W x t) (W x t)]
    ring
  have hint_sum :
      (∫ x in (0 : ℝ)..L, g' x) + (∫ x in (0 : ℝ)..L, G' t x) =
        l2Inner L (fun x ↦ W x t) (fun x ↦ Λx x *ᵥ W x t) +
        l2Inner L (fun x ↦ W x t) (fun x ↦ Btilde x *ᵥ W x t) +
        l2Inner L (fun x ↦ Btilde x *ᵥ W x t) (fun x ↦ W x t) := by
    rw [← intervalIntegral.integral_add (hg'_cont.intervalIntegrable_of_Icc hL) h_G't_int,
      h_sum_eq, intervalIntegral.integral_add h_ΛW_int (h_BW_int.add h_BW2_int),
      intervalIntegral.integral_add h_BW_int h_BW2_int]
    simp only [l2Inner_def]; ring
  have hval :
      ∫ x in (0 : ℝ)..L, G' t x =
        cBar L * (R_L ^ 2 - 1) * (W L t 1) ^ 2 + cBar 0 * (R₀ ^ 2 - 1) * (W 0 t 0) ^ 2 +
          l2Inner L (fun x ↦ W x t) (fun x ↦ Λx x *ᵥ W x t) +
          l2Inner L (fun x ↦ W x t) (fun x ↦ Btilde x *ᵥ W x t) +
          l2Inner L (fun x ↦ Btilde x *ᵥ W x t) (fun x ↦ W x t) := by
    linarith [hftc, hbdry, hint_sum]
  rwa [← hval]

/-- Repaired energy rate bound \eqref{eqn: energydot2}: when $L > 0$,
$\bar{c}(0), \bar{c}(L) \ge 0$, and $R_0, R_L \in [-1, 1]$, the boundary terms are non-positive and
Cauchy–Schwarz gives $\dot{E}(t) \le (\gamma + 2\alpha) E(t) \le 2(\gamma + \alpha) E(t)$, where
$\gamma = \|\Lambda_x\|$ and $\alpha = \|\tilde{B}\|$. -/
theorem hasDerivWithinAt_charEnergy_le {cBar : ℝ → ℝ}
    {Btilde Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R₀ R_L L : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hL : 0 < L) (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar L)
    (hR0 : R₀ ∈ Icc (-1) 1) (hRL : R_L ∈ Icc (-1) 1)
    (hsol : IsCharHyperbolicSol cBar Btilde 0 L W)
    (hbc : CharBCHolds R₀ R_L 0 0 L W)
    (hΛ : ∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x)
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2)
      (Icc 0 L ×ˢ Ici 0))
    (hΛx_cont : ContinuousOn Λx (Icc 0 L))
    (hB_cont : ContinuousOn Btilde (Icc 0 L))
    {t : ℝ} (ht : t ∈ Ici 0) :
    ∃ dE, HasDerivWithinAt (charEnergy L W) dE (Ici 0) t ∧
      dE ≤ (l2OpNorm L Λx + 2 * l2OpNorm L Btilde) * charEnergy L W t ∧
      (l2OpNorm L Λx + 2 * l2OpNorm L Btilde) * charEnergy L W t ≤
        2 * (l2OpNorm L Λx + l2OpNorm L Btilde) * charEnergy L W t := by
  refine ⟨_, hasDerivWithinAt_charEnergy_eq hL.le hsol hbc hΛ hW_cont hWt_cont hΛx_cont hB_cont ht,
    ?_, ?_⟩
  · have hbdryL : cBar L * (R_L ^ 2 - 1) * (W L t 1) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hcL (by nlinarith [hRL.1, hRL.2])) (sq_nonneg _)
    have hbdry0 : cBar 0 * (R₀ ^ 2 - 1) * (W 0 t 0) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hc0 (by nlinarith [hR0.1, hR0.2])) (sq_nonneg _)
    have hW_slice : ContinuousOn (fun x ↦ W x t) (Icc 0 L) :=
      hW_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
    have hE_eq : l2Norm L (fun x ↦ W x t) * l2Norm L (fun x ↦ W x t) = charEnergy L W t := by
      rw [← sq, l2Norm_sq hL.le, charEnergy_def]
    have hΛ_bound :
        l2Inner L (fun x ↦ W x t) (fun x ↦ Λx x *ᵥ W x t) ≤ l2OpNorm L Λx * charEnergy L W t := by
      have h := abs_l2Inner_mulVec_le hL hΛx_cont hW_slice hW_slice
      rw [mul_assoc, hE_eq] at h
      exact (le_abs_self _).trans h
    have hB_bound1 :
        l2Inner L (fun x ↦ W x t) (fun x ↦ Btilde x *ᵥ W x t) ≤
          l2OpNorm L Btilde * charEnergy L W t := by
      have h := abs_l2Inner_mulVec_le hL hB_cont hW_slice hW_slice
      rw [mul_assoc, hE_eq] at h
      exact (le_abs_self _).trans h
    have hB_bound2 :
        l2Inner L (fun x ↦ Btilde x *ᵥ W x t) (fun x ↦ W x t) ≤
          l2OpNorm L Btilde * charEnergy L W t := by
      rw [l2Inner_comm]; exact hB_bound1
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith [l2OpNorm_nonneg hL hΛx_cont])
      (charEnergy_nonneg hL.le W t)

private lemma gronwall_of_hasDerivWithinAt {E E' : ℝ → ℝ} {K : ℝ}
    (hE : ∀ t ∈ Ici 0, HasDerivWithinAt E (E' t) (Ici 0) t)
    (hle : ∀ t ∈ Ici 0, E' t ≤ K * E t) {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ Real.exp (K * t) * E 0 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hbound : ∀ ε ∈ Ioo 0 t, E t ≤ Real.exp (K * (t - ε)) * E ε := fun ε hε ↦ by
      have hderiv_at : ∀ s ∈ Ici ε, HasDerivAt E (E' s) s := fun s hs ↦
        (hE s (lt_of_lt_of_le hε.1 hs).le).hasDerivAt
          (Ici_mem_nhds (lt_of_lt_of_le hε.1 hs))
      have hle_at : ∀ s ∈ Ici ε, E' s ≤ -(-K) * E s := fun s hs ↦ by
        simpa [neg_neg] using hle s (lt_of_lt_of_le hε.1 hs).le
      simpa [neg_neg, mul_comm] using
        TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hderiv_at hle_at hε.2.le
    have htend_E : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) :=
      (hE 0 le_rfl).continuousWithinAt.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htend_exp : Tendsto (fun ε : ℝ ↦ Real.exp (K * (t - ε))) (𝓝[>] 0)
        (𝓝 (Real.exp (K * t))) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.exp (K * (t - ε))) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto (htend_exp.mul htend_E)
      (by filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε; exact hbound ε hε)

/-- Sharp Grönwall energy bound: under the hypotheses of `hasDerivWithinAt_charEnergy_le`,
$E(t) \le \exp((\gamma + 2\alpha) t) E(0)$ for all $t \ge 0$. -/
theorem charEnergy_le_exp_sharp {cBar : ℝ → ℝ}
    {Btilde Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R₀ R_L L : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hL : 0 < L) (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar L)
    (hR0 : R₀ ∈ Icc (-1) 1) (hRL : R_L ∈ Icc (-1) 1)
    (hsol : IsCharHyperbolicSol cBar Btilde 0 L W)
    (hbc : CharBCHolds R₀ R_L 0 0 L W)
    (hΛ : ∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x)
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2)
      (Icc 0 L ×ˢ Ici 0))
    (hΛx_cont : ContinuousOn Λx (Icc 0 L))
    (hB_cont : ContinuousOn Btilde (Icc 0 L))
    {t : ℝ} (ht : 0 ≤ t) :
    charEnergy L W t ≤
      Real.exp ((l2OpNorm L Λx + 2 * l2OpNorm L Btilde) * t) * charEnergy L W 0 := by
  let E' : ℝ → ℝ := fun s ↦
    cBar L * (R_L ^ 2 - 1) * (W L s 1) ^ 2 + cBar 0 * (R₀ ^ 2 - 1) * (W 0 s 0) ^ 2 +
      l2Inner L (fun x ↦ W x s) (fun x ↦ Λx x *ᵥ W x s) +
      l2Inner L (fun x ↦ W x s) (fun x ↦ Btilde x *ᵥ W x s) +
      l2Inner L (fun x ↦ Btilde x *ᵥ W x s) (fun x ↦ W x s)
  have hE : ∀ s ∈ Ici 0, HasDerivWithinAt (charEnergy L W) (E' s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_charEnergy_eq hL.le hsol hbc hΛ hW_cont hWt_cont hΛx_cont hB_cont hs
  have hle : ∀ s ∈ Ici 0, E' s ≤ (l2OpNorm L Λx + 2 * l2OpNorm L Btilde) * charEnergy L W s := by
    intro s hs
    obtain ⟨dE, hdE, hbound, _⟩ := hasDerivWithinAt_charEnergy_le hL hc0 hcL hR0 hRL hsol hbc hΛ
      hW_cont hWt_cont hΛx_cont hB_cont hs
    rwa [← (uniqueDiffOn_Ici 0 s hs).eq_deriv _ hdE (hE s hs)]
  exact gronwall_of_hasDerivWithinAt hE hle ht

/-- Grönwall well-posedness bound (lines 192–194):
$E(t) \le \exp(2(\gamma + \alpha) t) E(0)$ for all $t \ge 0$. -/
theorem charEnergy_le_exp {cBar : ℝ → ℝ}
    {Btilde Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R₀ R_L L : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hL : 0 < L) (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar L)
    (hR0 : R₀ ∈ Icc (-1) 1) (hRL : R_L ∈ Icc (-1) 1)
    (hsol : IsCharHyperbolicSol cBar Btilde 0 L W)
    (hbc : CharBCHolds R₀ R_L 0 0 L W)
    (hΛ : ∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x)
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2)
      (Icc 0 L ×ˢ Ici 0))
    (hΛx_cont : ContinuousOn Λx (Icc 0 L))
    (hB_cont : ContinuousOn Btilde (Icc 0 L))
    {t : ℝ} (ht : 0 ≤ t) :
    charEnergy L W t ≤
      Real.exp (2 * (l2OpNorm L Λx + l2OpNorm L Btilde) * t) * charEnergy L W 0 := by
  have hsharp := charEnergy_le_exp_sharp hL hc0 hcL hR0 hRL hsol hbc hΛ hW_cont hWt_cont
    hΛx_cont hB_cont ht
  have hγ : 0 ≤ l2OpNorm L Λx := l2OpNorm_nonneg hL hΛx_cont
  have hexp :
      Real.exp ((l2OpNorm L Λx + 2 * l2OpNorm L Btilde) * t) ≤
        Real.exp (2 * (l2OpNorm L Λx + l2OpNorm L Btilde) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact hsharp.trans (mul_le_mul_of_nonneg_right hexp (charEnergy_nonneg hL.le W 0))

/-- Well-posedness bound (lines 192–194) written in terms of the initial datum `f` when
`CharICHolds f L W`: $E(t) \le \exp(2(\gamma + \alpha) t) \|f\|^2$. -/
theorem charEnergy_le_exp_of_ic {cBar : ℝ → ℝ}
    {Btilde Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R₀ R_L L : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {f : ℝ → Fin 2 → ℝ}
    (hL : 0 < L) (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar L)
    (hR0 : R₀ ∈ Icc (-1) 1) (hRL : R_L ∈ Icc (-1) 1)
    (hsol : IsCharHyperbolicSol cBar Btilde 0 L W)
    (hbc : CharBCHolds R₀ R_L 0 0 L W)
    (hic : CharICHolds f L W)
    (hΛ : ∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x)
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 L ×ˢ Ici 0))
    (hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2)
      (Icc 0 L ×ˢ Ici 0))
    (hΛx_cont : ContinuousOn Λx (Icc 0 L))
    (hB_cont : ContinuousOn Btilde (Icc 0 L))
    {t : ℝ} (ht : 0 ≤ t) :
    charEnergy L W t ≤
      Real.exp (2 * (l2OpNorm L Λx + l2OpNorm L Btilde) * t) * l2Norm L f ^ 2 := by
  have hmain := charEnergy_le_exp hL hc0 hcL hR0 hRL hsol hbc hΛ hW_cont hWt_cont hΛx_cont
    hB_cont ht
  rw [charICHolds_iff] at hic
  have hE0 : charEnergy L W 0 = l2Norm L f ^ 2 := by
    rw [l2Norm_sq hL.le f, charEnergy_def, l2Inner_def, l2Inner_def]
    exact intervalIntegral.integral_congr fun x hx ↦ by rw [hic x (uIcc_of_le hL.le ▸ hx)]
  rwa [← hE0]

end EnergyEstimates

/-! ### Intended-Domain Non-Vacuity and Counterexamples to Source Factor-of-2 Errata -/

section NonVacuityAndCounterexamples

private lemma steady_witness_props :
    let cBar : ℝ → ℝ := fun x ↦ x + 1
    let Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagSpeedMat (fun _ ↦ 1) 0
    let Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![0, 1]]
    let W : ℝ → ℝ → Fin 2 → ℝ := fun x _ ↦ ![1, 1 + x]
    IsCharHyperbolicSol cBar Btilde 0 1 W ∧
      CharBCHolds 1 (1 / 2) 0 0 1 W ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 1 ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2) (Icc 0 1 ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ W ξ p.2) p.1) (Icc 0 1 ×ˢ Ici 0) := by
  intro cBar Λx Btilde W
  have hWx : ∀ x t : ℝ, HasDerivAt (fun ξ ↦ W ξ t) ![0, 1] x := fun x t ↦ by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [W] using hasDerivAt_const x (1 : ℝ)
    · simpa [W] using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
  have hsol : IsCharHyperbolicSol cBar Btilde 0 1 W := by
    rw [isCharHyperbolicSol_iff]
    intro x _ t _
    refine ⟨0, ![0, 1], hasDerivAt_const t (W x t), hWx x t, ?_⟩
    ext i
    fin_cases i
    · simp [W, Btilde, cBar]
    · simp [W, Btilde, cBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]
  have hbc : CharBCHolds 1 (1 / 2) 0 0 1 W := by
    rw [charBCHolds_iff]
    intro t _
    norm_num [W]
  have hΛ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x := fun x _ ↦ by
    have hc : HasDerivAt cBar 1 x := by
      dsimp only [cBar]
      simpa using (hasDerivAt_id x).fun_add (hasDerivAt_const x (1 : ℝ))
    simpa [Λx, diagSpeedMat_def] using hasDerivAt_diagSpeedMat hc
  have hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 1 ×ˢ Ici 0) :=
    continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact continuousOn_const
      · exact continuousOn_const.add continuous_fst.continuousOn
  have hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2)
      (Icc 0 1 ×ˢ Ici 0) := by
    have h0 : ∀ p : ℝ × ℝ, deriv (fun τ ↦ W p.1 τ) p.2 = 0 := fun p ↦ by simp [W]
    simpa [h0] using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : Fin 2 → ℝ)) _)
  have hWx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ W ξ p.2) p.1)
      (Icc 0 1 ×ˢ Ici 0) := by
    have hderivx : ∀ p : ℝ × ℝ, deriv (fun ξ ↦ W ξ p.2) p.1 = ![0, 1] :=
      fun p ↦ (hWx p.1 p.2).deriv
    simpa [hderivx] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (![0, 1] : Fin 2 → ℝ)) _)
  exact ⟨hsol, hbc, hΛ, hW_cont, hWt_cont, hWx_cont⟩

/-- Concrete non-vacuity witness on $[0, 1]$ showing that all hypotheses of
`isCharHyperbolicSol_of_physical`, `hasDerivWithinAt_charEnergy_eq`,
`hasDerivWithinAt_charEnergy_le`, `charEnergy_le_exp_sharp`, and `charEnergy_le_exp` are jointly
inhabited by a genuine spatially varying $2 \times 2$ hyperbolic system with non-constant
diagonalizing matrix $V(x)$, non-constant wave speed $\bar{c}(x) = x + 1$, non-zero coupling
matrix $\tilde{B}$, non-zero boundary reflection coefficients $R_0 = 1$, $R_L = 1/2$, and
strictly positive energy $E(0) > 0$. -/
theorem nonvacuity_physical_char_energy_witness :
    ∃ (A B V Vinv V' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cBar : ℝ → ℝ)
      (Λx Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (R₀ R_L L : ℝ)
      (U : ℝ → ℝ → Fin 2 → ℝ) (f : ℝ → Fin 2 → ℝ),
      0 < L ∧ (∀ x ∈ Icc 0 L, 0 < cBar x) ∧ R₀ ∈ Icc (-1) 1 ∧ R_L ∈ Icc (-1) 1 ∧
      (∃ x ∈ Icc 0 L, Λx x ≠ 0) ∧ (∃ x ∈ Icc 0 L, Btilde x ≠ 0) ∧
      (∃ x ∈ Icc 0 L, B x ≠ 0) ∧
      IsPhysicalHyperbolicSol A B 0 L U ∧
      (∀ x ∈ Icc 0 L, ∀ᶠ ξ in 𝓝 x, V ξ * Vinv ξ = 1 ∧ Vinv ξ * V ξ = 1) ∧
      (∀ x ∈ Icc 0 L, A x = V x * diagSpeedMat cBar x * Vinv x) ∧
      (∀ x ∈ Icc 0 L, HasDerivAt V (V' x) x) ∧
      (∀ x ∈ Icc 0 L, Btilde x = -(diagSpeedMat cBar x * Vinv x * V' x) + Vinv x * B x * V x) ∧
      IsCharHyperbolicSol cBar Btilde 0 L (fun x t ↦ Vinv x *ᵥ U x t) ∧
      CharBCHolds R₀ R_L 0 0 L (fun x t ↦ Vinv x *ᵥ U x t) ∧
      CharICHolds f L (fun x t ↦ Vinv x *ᵥ U x t) ∧
      (∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Vinv p.1 *ᵥ U p.1 p.2) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Vinv p.1 *ᵥ U p.1 τ) p.2)
        (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ Vinv ξ *ᵥ U ξ p.2) p.1)
        (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn cBar (Icc 0 L) ∧
      ContinuousOn Λx (Icc 0 L) ∧
      ContinuousOn Btilde (Icc 0 L) ∧
      0 < charEnergy L (fun x t ↦ Vinv x *ᵥ U x t) 0 := by
  let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of ![![1, x], ![0, 1]]
  let Vinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of ![![1, -x], ![0, 1]]
  let V' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 1], ![0, 0]]
  let cBar : ℝ → ℝ := fun x ↦ x + 1
  let Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagSpeedMat (fun _ ↦ 1) 0
  let Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![0, 1]]
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ V x * diagSpeedMat cBar x * Vinv x
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ V x * (Btilde x + diagSpeedMat cBar x * Vinv x * V' x) * Vinv x
  let W : ℝ → ℝ → Fin 2 → ℝ := fun x _ ↦ ![1, 1 + x]
  let U : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦ V x *ᵥ W x t
  let f : ℝ → Fin 2 → ℝ := fun x ↦ W x 0
  have hV_inv : ∀ ξ : ℝ, V ξ * Vinv ξ = 1 ∧ Vinv ξ * V ξ = 1 := fun ξ ↦ by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [V, Vinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_eq : (fun x t ↦ Vinv x *ᵥ U x t) = W := by
    ext x t i; simp [U, Matrix.mulVec_mulVec, (hV_inv x).2]
  have hW_pt : ∀ x τ : ℝ, Vinv x *ᵥ U x τ = W x τ := fun x τ ↦
    congrArg (fun fn : ℝ → ℝ → Fin 2 → ℝ ↦ fn x τ) hW_eq
  have hV_deriv : ∀ x : ℝ, HasDerivAt V (V' x) x := fun x ↦ by
    rw [hasDerivAt_matrix_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [V, V', Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact hasDerivAt_const x 1
    · exact hasDerivAt_id x
    · exact hasDerivAt_const x 0
    · exact hasDerivAt_const x 1
  have hU_sol : IsPhysicalHyperbolicSol A B 0 1 U := by
    rw [isPhysicalHyperbolicSol_iff]
    intro x _ t _
    have hW_x : HasDerivAt (fun ξ ↦ W ξ t) ![0, 1] x := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [W] using hasDerivAt_const x (1 : ℝ)
      · simpa [W] using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    refine ⟨0, V' x *ᵥ W x t + V x *ᵥ ![0, 1], hasDerivAt_const t (U x t),
      hasDerivAt_matrix_mulVec (hV_deriv x) hW_x, ?_⟩
    simp only [Pi.zero_apply, add_zero, zero_add]
    have h1 : (V x * diagSpeedMat cBar x * Vinv x) *ᵥ (V x *ᵥ ![0, 1]) =
        (V x * Btilde x) *ᵥ W x t := by
      rw [Matrix.mulVec_mulVec]
      have hmid : (V x * diagSpeedMat cBar x * Vinv x) * V x = V x * diagSpeedMat cBar x := by
        simp only [Matrix.mul_assoc, (hV_inv x).2, mul_one]
      rw [hmid, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext i; fin_cases i
      · simp [Btilde, cBar, W]
      · simp [Btilde, cBar, W]; ring
    have h2 : B x *ᵥ U x t =
        (V x * (diagSpeedMat cBar x * Vinv x * V' x)) *ᵥ W x t + (V x * Btilde x) *ᵥ W x t := by
      simp only [B, U, Matrix.mulVec_mulVec]
      have hmid : V x * (Btilde x + diagSpeedMat cBar x * Vinv x * V' x) * Vinv x * V x =
          V x * (Btilde x + diagSpeedMat cBar x * Vinv x * V' x) := by
        simp only [Matrix.mul_assoc, (hV_inv x).2, mul_one]
      rw [hmid, Matrix.mul_add, Matrix.add_mulVec, add_comm]
    dsimp only [A]; rw [Matrix.mulVec_add, h1, h2]; congr 1
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hBtilde_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      Btilde x = -(diagSpeedMat cBar x * Vinv x * V' x) + Vinv x * B x * V x := fun x _ ↦ by
    have hmid : Vinv x * B x * V x = Btilde x + diagSpeedMat cBar x * Vinv x * V' x := by
      calc Vinv x * B x * V x
          = (Vinv x * V x) * (Btilde x + diagSpeedMat cBar x * Vinv x * V' x) *
              (Vinv x * V x) := by simp only [B, Matrix.mul_assoc]
        _ = Btilde x + diagSpeedMat cBar x * Vinv x * V' x := by
              rw [(hV_inv x).2, one_mul, mul_one]
    rw [hmid]; abel
  have hΛ_ne : ∃ x ∈ Icc (0 : ℝ) 1, Λx x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      simp [Λx] at h00⟩
  have hBt_ne : ∃ x ∈ Icc (0 : ℝ) 1, Btilde x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, fun h ↦ by
      have h11 := congrFun (congrFun h 1) 1
      simp [Btilde] at h11⟩
  have hB_ne : ∃ x ∈ Icc (0 : ℝ) 1, B x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, fun h ↦ by
      have hV0 : V 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [V]
      have hVi0 : Vinv 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Vinv]
      have h11 : B 0 1 1 = 1 := by
        simp [B, hV0, hVi0, V', Btilde, diagSpeedMat_def, cBar, Matrix.diagonal_mul]
      have h11' := congrFun (congrFun h 1) 1
      rw [h11] at h11'
      norm_num at h11'⟩
  obtain ⟨hchar_sol, hbc, hΛ, hW_cont, hWt_cont, hWx_cont⟩ := steady_witness_props
  refine ⟨A, B, V, Vinv, V', cBar, Λx, Btilde, 1, (1 / 2), 1, U, f,
    one_pos, fun x hx ↦ by dsimp only [cBar]; linarith [hx.1],
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hΛ_ne, hBt_ne, hB_ne,
    hU_sol, fun x _ ↦ Filter.Eventually.of_forall hV_inv,
    fun _ _ ↦ rfl, fun x _ ↦ hV_deriv x, hBtilde_eq, ?_, ?_, ?_, hΛ, ?_, ?_, ?_,
    (continuous_id.add continuous_const).continuousOn, continuousOn_const, continuousOn_const, ?_⟩
  · rwa [hW_eq]
  · rwa [hW_eq]
  · rw [hW_eq, charICHolds_iff]; exact fun _ _ ↦ rfl
  · simpa only [hW_pt] using hW_cont
  · simpa only [hW_pt] using hWt_cont
  · simpa only [hW_pt] using hWx_cont
  · rw [hW_eq, charEnergy_def, l2Inner_def]
    have hpos : ∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ W x 0 ⬝ᵥ W x 0 := fun x hx ↦ by
      simp only [W, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [hx.1, hx.2]
    have hW0_cont : ContinuousOn (fun x ↦ W x 0) (Icc 0 1) :=
      continuousOn_pi.mpr fun i ↦ by
        fin_cases i
        · exact continuousOn_const
        · exact continuousOn_const.add continuousOn_id
    have hint : IntervalIntegrable (fun x ↦ W x 0 ⬝ᵥ W x 0) volume 0 1 :=
      (continuousOn_dotProduct hW0_cont hW0_cont).intervalIntegrable_of_Icc zero_le_one
    have hm := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint hpos
    have h1 : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
    linarith

/-- Explicit counterexample to the unadjusted `\eqref{eqn: energydot}` formula containing both
$(W, \Lambda_x W)$ and $(\Lambda_x W, W)$: on the genuine steady solution
$W(x, t) = [1, 1 + x]^T$ on $[0, 1]$ with $\bar{c}(x) = x + 1$, $\tilde{B} = \mathrm{diag}(0, 1)$,
$R_0 = 1$, $R_L = 1/2$, we have $(W, \Lambda_x W) = 4/3 > 0$, so the actual energy rate is $0$
whereas the doubled-$\Lambda_x$ expression equals $4/3 \ne 0$. -/
theorem disproof_energydot_factor_two :
    ∃ (cBar : ℝ → ℝ) (Λx Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (R₀ R_L L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ),
      0 < L ∧ (∀ x ∈ Icc 0 L, 0 < cBar x) ∧ R₀ ∈ Icc (-1) 1 ∧ R_L ∈ Icc (-1) 1 ∧
      (∃ x ∈ Icc 0 L, Λx x ≠ 0) ∧
      IsCharHyperbolicSol cBar Btilde 0 L W ∧
      CharBCHolds R₀ R_L 0 0 L W ∧
      (∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ W ξ p.2) p.1) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn cBar (Icc 0 L) ∧
      ContinuousOn Λx (Icc 0 L) ∧
      ContinuousOn Btilde (Icc 0 L) ∧
      ∀ t ∈ Ici 0, ¬ HasDerivWithinAt (charEnergy L W)
        (cBar L * (R_L ^ 2 - 1) * (W L t 1) ^ 2 + cBar 0 * (R₀ ^ 2 - 1) * (W 0 t 0) ^ 2 +
          l2Inner L (fun x ↦ W x t) (fun x ↦ Λx x *ᵥ W x t) +
          l2Inner L (fun x ↦ Λx x *ᵥ W x t) (fun x ↦ W x t) +
          l2Inner L (fun x ↦ W x t) (fun x ↦ Btilde x *ᵥ W x t) +
          l2Inner L (fun x ↦ Btilde x *ᵥ W x t) (fun x ↦ W x t))
        (Ici 0) t := by
  let cBar : ℝ → ℝ := fun x ↦ x + 1
  let Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagSpeedMat (fun _ ↦ 1) 0
  let Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![0, 1]]
  let W : ℝ → ℝ → Fin 2 → ℝ := fun x _ ↦ ![1, 1 + x]
  have hΛ_ne : ∃ x ∈ Icc (0 : ℝ) 1, Λx x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      simp [Λx] at h00⟩
  obtain ⟨hsol, hbc, hΛ, hW_cont, hWt_cont, hWx_cont⟩ := steady_witness_props
  refine ⟨cBar, Λx, Btilde, 1, (1 / 2), 1, W, one_pos,
    fun x hx ↦ by dsimp only [cBar]; linarith [hx.1],
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hΛ_ne, hsol, hbc, hΛ, hW_cont,
    hWt_cont, hWx_cont, (continuous_id.add continuous_const).continuousOn, continuousOn_const,
    continuousOn_const, ?_⟩
  intro t ht hbad
  have hgood := hasDerivWithinAt_charEnergy_eq zero_le_one hsol hbc hΛ hW_cont hWt_cont
    continuousOn_const continuousOn_const ht
  have heq := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hbad hgood
  have hpos_inner : 0 < l2Inner 1 (fun x ↦ W x t) (fun x ↦ Λx x *ᵥ W x t) := by
    rw [l2Inner_def]
    have h_integrand : ∀ x : ℝ, W x t ⬝ᵥ (Λx x *ᵥ W x t) = x ^ 2 + 2 * x := fun x ↦ by
      simp only [W, Λx, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, diagSpeedMat_mulVec_zero, diagSpeedMat_mulVec_one]
      ring
    simp_rw [h_integrand]
    have h_int : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 + 2 * x) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + 2 * x).intervalIntegrable 0 1
    have hsub1 : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc (0 : ℝ) 1 :=
      uIcc_subset_Icc (by norm_num) (by norm_num)
    have hsub2 : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 :=
      uIcc_subset_Icc (by norm_num) (by norm_num)
    have hsplit : (∫ x in (0 : ℝ)..(1 / 2), (x ^ 2 + 2 * x)) +
        ∫ x in (1 / 2 : ℝ)..1, (x ^ 2 + 2 * x) = ∫ x in (0 : ℝ)..1, (x ^ 2 + 2 * x) :=
      intervalIntegral.integral_add_adjacent_intervals (h_int.mono_set hsub1)
        (h_int.mono_set hsub2)
    have h0 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), (x ^ 2 + 2 * x) :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ by nlinarith [hx.1, hx.2]
    have h1 : (1 / 2 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..1, (x ^ 2 + 2 * x) := by
      have hm := intervalIntegral.integral_mono_on (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) (h_int.mono_set hsub2)
        fun x hx ↦ by nlinarith [hx.1, hx.2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    linarith
  have hcomm : l2Inner 1 (fun x ↦ Λx x *ᵥ W x t) (fun x ↦ W x t) =
      l2Inner 1 (fun x ↦ W x t) (fun x ↦ Λx x *ᵥ W x t) := l2Inner_comm 1 _ _
  dsimp only [cBar, Λx, Btilde, W] at heq hpos_inner hcomm
  linarith

/-- Explicit counterexample to the unadjusted `\eqref{eqn: energydot2}` bound
$\dot{E} \le (\gamma + \alpha) E$: on the genuine solution $W(x, t) = [e^t, e^t]^T$ on $[0, 1]$
with $\bar{c} \equiv 1$, $\Lambda_x \equiv 0$, $\tilde{B} \equiv I_2$, and $R_0 = R_L = 1$, we have
$\gamma = 0$, $\alpha = 1$, $E(t) = 2 e^{2t}$, and $\dot{E}(t) = 4 e^{2t} > 2 e^{2t} =
(\gamma + \alpha) E(t)$ for every $t \ge 0$. -/
theorem disproof_energydot2_factor_two :
    ∃ (cBar : ℝ → ℝ) (Λx Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (R₀ R_L L : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ),
      0 < L ∧ (∀ x ∈ Icc 0 L, 0 < cBar x) ∧ R₀ ∈ Icc (-1) 1 ∧ R_L ∈ Icc (-1) 1 ∧
      IsCharHyperbolicSol cBar Btilde 0 L W ∧
      CharBCHolds R₀ R_L 0 0 L W ∧
      (∀ x ∈ Icc 0 L, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ W ξ p.2) p.1) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn cBar (Icc 0 L) ∧
      ContinuousOn Λx (Icc 0 L) ∧
      ContinuousOn Btilde (Icc 0 L) ∧
      ∀ t ∈ Ici 0, ∃ dE, HasDerivWithinAt (charEnergy L W) dE (Ici 0) t ∧
        (l2OpNorm L Λx + l2OpNorm L Btilde) * charEnergy L W t < dE := by
  let cBar : ℝ → ℝ := fun _ ↦ 1
  let Λx : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let Btilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let W : ℝ → ℝ → Fin 2 → ℝ := fun _ t ↦ ![Real.exp t, Real.exp t]
  have hWt_at : ∀ x t : ℝ, HasDerivAt (fun τ ↦ W x τ) (W x t) t := fun x t ↦ by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp [W, Real.hasDerivAt_exp]
  have hsol : IsCharHyperbolicSol cBar Btilde 0 1 W := by
    rw [isCharHyperbolicSol_iff]
    intro x _ t _
    exact ⟨W x t, 0, hWt_at x t, hasDerivAt_const x (W x t),
      by simp [W, Btilde, Matrix.mulVec_zero]⟩
  have hbc : CharBCHolds 1 1 0 0 1 W := by
    rw [charBCHolds_iff]
    intro t _
    simp [W]
  have hΛ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun ξ ↦ diagSpeedMat cBar ξ) (Λx x) x := fun x _ ↦ by
    have h0 : diagSpeedMat (fun _ ↦ 0) x = Λx x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Λx]
    simpa [h0] using hasDerivAt_diagSpeedMat (hasDerivAt_const x (1 : ℝ))
  have hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 1 ×ˢ Ici 0) :=
    continuousOn_pi.mpr fun i ↦ by
      fin_cases i <;> exact (Real.continuous_exp.comp continuous_snd).continuousOn
  have hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ W p.1 τ) p.2)
      (Icc 0 1 ×ˢ Ici 0) := by
    have hderiv_t : ∀ p : ℝ × ℝ, deriv (fun τ ↦ W p.1 τ) p.2 = W p.1 p.2 :=
      fun p ↦ (hWt_at p.1 p.2).deriv
    simpa [hderiv_t] using hW_cont
  have hWx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ W ξ p.2) p.1)
      (Icc 0 1 ×ˢ Ici 0) := by
    have hderiv_x : ∀ p : ℝ × ℝ, deriv (fun ξ ↦ W ξ p.2) p.1 = 0 := fun p ↦ by simp [W]
    simpa [hderiv_x] using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : Fin 2 → ℝ)) _)
  refine ⟨cBar, Λx, Btilde, 1, 1, 1, W, one_pos, fun _ _ ↦ one_pos,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hsol, hbc, hΛ, hW_cont, hWt_cont,
    hWx_cont, continuousOn_const, continuousOn_const, continuousOn_const, ?_⟩
  have hγ0 : l2OpNorm 1 Λx = 0 := by
    rw [l2OpNorm_def]
    have hset : {r : ℝ | ∃ U : ℝ → Fin 2 → ℝ, ContinuousOn U (Icc 0 1) ∧ l2Norm 1 U = 1 ∧
        r = l2Norm 1 (fun x ↦ Λx x *ᵥ U x)} = {0} := by
      ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨U, _, _, rfl⟩; simp [Λx, l2Norm_def, l2Inner_def]
      · rintro rfl
        refine ⟨fun _ ↦ ![1, 0], continuousOn_const, ?_, ?_⟩
        · simp [l2Norm_def, l2Inner_def, dotProduct, Fin.sum_univ_two]
        · simp [Λx, l2Norm_def, l2Inner_def]
    rw [hset, csSup_singleton]
  have hα1 : l2OpNorm 1 Btilde = 1 := by
    rw [l2OpNorm_def]
    have hset : {r : ℝ | ∃ U : ℝ → Fin 2 → ℝ, ContinuousOn U (Icc 0 1) ∧ l2Norm 1 U = 1 ∧
        r = l2Norm 1 (fun x ↦ Btilde x *ᵥ U x)} = {1} := by
      ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨U, _, hU1, rfl⟩; simpa [Btilde, Matrix.one_mulVec] using hU1
      · rintro rfl
        refine ⟨fun _ ↦ ![1, 0], continuousOn_const, ?_, ?_⟩
        · simp [l2Norm_def, l2Inner_def, dotProduct, Fin.sum_univ_two]
        · simp [Btilde, Matrix.one_mulVec, l2Norm_def, l2Inner_def, dotProduct, Fin.sum_univ_two]
    rw [hset, csSup_singleton]
  intro t _
  have hE_eq : ∀ s : ℝ, charEnergy 1 W s = 2 * Real.exp (2 * s) := fun s ↦ by
    rw [charEnergy_def, l2Inner_def]
    have hdot : ∀ x : ℝ, W x s ⬝ᵥ W x s = 2 * Real.exp (2 * s) := fun x ↦ by
      simp only [W, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← Real.exp_add, ← two_mul]
    simp [hdot]
  have hderiv_W : HasDerivAt (charEnergy 1 W) (4 * Real.exp (2 * t)) t := by
    rw [show charEnergy 1 W = fun s ↦ 2 * Real.exp (2 * s) from funext hE_eq]
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
    convert hexp.const_mul 2 using 1
    ring
  refine ⟨4 * Real.exp (2 * t), hderiv_W.hasDerivWithinAt, ?_⟩
  rw [hγ0, hα1, hE_eq t, zero_add, one_mul]
  linarith [Real.exp_pos (2 * t)]

end NonVacuityAndCounterexamples

end Papers.arxiv_2412_05399
