module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2407_03478.AuxiliaryOperators
public import Papers.arxiv_2407_03478.Parameters
public import Papers.arxiv_2407_03478.Spaces
public import Papers.arxiv_2407_03478.KernelBasis
public import Papers.arxiv_2407_03478.Nonlinearity
public import Papers.arxiv_2407_03478.Existence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_03478.KernelAnalysis
import Papers.arxiv_2407_03478.RangeAnalysis

/-!
# Main Theorems: Roll-Wave Asymptotics, Nonexistence, and Norm Equivalence

This module completes the formalization of the main results of `arXiv:2407.03478`
(`2_draft.tex`), verified under standard Lean axioms:

1. **Sobolev norm equivalence (`\eqref{455}`)**: proves the exact `tsum` Parseval identity in
   terms of `latticeFreq L k` and establishes two-sided equivalence between the paper's bracket
   norm $\sum_\xi \langle\xi\rangle^{2s} |\mathscr{F}[f](\xi)|^2$ and `RealPeriodicBoxSobolev L s`.
2. **Theorem 3 (`\label{3rd main theorem}` and `\ref{subsection on main results and discussion}`)**:
   local uniqueness of the trivial equilibrium / nonexistence of small roll waves for every
   $(\gamma_\star, \kappa_\star) \notin \mathfrak{E} \cup (-\mathfrak{E})$ on arbitrary tori
   $L \in (\mathbb{R}^+)^2$ without second-variable parity restrictions, together with the
   small-tilt ($|\kappa_\star| \le 1$) and uphill-traveling ($(\gamma_\star + \kappa_\star)
   \kappa_\star < 0$) corollaries.
3. **Theorem 2**: exact top-order free-surface profiles (`border case` and
   `interior case`), exact Riesz-transform and $(1 - \gamma_\star\partial_1 - \mu\Delta)^{-1}$
   velocity recovery formulae, and $O(\alpha^2)$ uniform $L^\infty$ asymptotics for the nontrivial
   roll-wave branches produced by Theorem 1.
4. **Joint non-vacuity witnesses** at the physical parameter values $\mu = 3/20, \sigma = 2$ used
   in Figures 1 and 2 of `2_draft.tex`.

## Main declarations

- `Papers.arxiv_2407_03478.paperBracket`,
  `Papers.arxiv_2407_03478.paperSobolevNormSq`,
  `Papers.arxiv_2407_03478.norm_sq_eq_tsum_latticeFreq`,
  `Papers.arxiv_2407_03478.paperSobolevNormSq_equiv`.
- `Papers.arxiv_2407_03478.nonexistence_of_small_roll_waves`,
  `Papers.arxiv_2407_03478.nonexistence_of_small_roll_waves_of_abs_kappa_le_one`,
  `Papers.arxiv_2407_03478.nonexistence_of_small_roll_waves_of_uphill`.
- `Papers.arxiv_2407_03478.shape_and_asymptotics_of_roll_waves_of_curve`,
  `Papers.arxiv_2407_03478.shape_and_asymptotics_of_roll_waves`.
- `Papers.arxiv_2407_03478.rollWave_witness_interior_mu_sigma`,
  `Papers.arxiv_2407_03478.rollWave_witness_border_mu_sigma`,
  `Papers.arxiv_2407_03478.rollWave_witness_neg_mu_sigma`,
  `Papers.arxiv_2407_03478.nonexistence_witness_small_tilt`,
  `Papers.arxiv_2407_03478.nonexistence_witness_uphill`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\eqref{455}`: `paperBracket`, `paperSobolevNormSq`, `paperSobolevNormSq_equiv`.
- Theorem 2: `shape_and_asymptotics_of_roll_waves_of_curve`,
  `shape_and_asymptotics_of_roll_waves`. Note that `\eqref{component 1}`,
  `\eqref{component 2}`, and `\eqref{the upupsilon in terms of the upeta}` in `2_draft.tex` write
  $(1 - \gamma\partial_1 - \mu\Delta)^{-1}$ as shorthand for $(1 - \gamma_\star\partial_1 -
  \mu\Delta)^{-1}$.
- Theorem 3 and the small-tilt / uphill remarks:
  `nonexistence_of_small_roll_waves`,
  `nonexistence_of_small_roll_waves_of_abs_kappa_le_one`,
  `nonexistence_of_small_roll_waves_of_uphill`.

## Formalization Notes

None for the statements proved in this file; for the omitted `IsClosed (Z : Set X)` hypothesis
in the paper's abstract multiparameter bifurcation theorem, see
`Papers.arxiv_2407_03478.BifurcationCounterexample` and
`Papers/arxiv_2407_03478/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open Filter Topology PeriodicBox
open scoped ContDiff

/-! ### 1. Bracket Sobolev Norm Equivalence (`\eqref{455}`) -/

/-- The Japanese bracket $\langle \xi \rangle = \sqrt{1 + \xi_1^2 + \xi_2^2}$ on $\mathbb{R}^2$. -/
def paperBracket (ξ : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 + ξ.1 ^ 2 + ξ.2 ^ 2)

/-- Definitional unfolding of `paperBracket`. -/
theorem paperBracket_def (ξ : ℝ × ℝ) :
    paperBracket ξ = Real.sqrt (1 + ξ.1 ^ 2 + ξ.2 ^ 2) := by
  rfl

/-- Squared bracket $\langle \xi \rangle^2 = 1 + \xi_1^2 + \xi_2^2$. -/
theorem paperBracket_sq (ξ : ℝ × ℝ) :
    paperBracket ξ ^ 2 = 1 + (ξ.1 ^ 2 + ξ.2 ^ 2) := by
  rw [paperBracket_def, Real.sq_sqrt (by positivity), add_assoc]

/-- Exact power identity $\langle \xi \rangle^{2s} = (1 + \xi_1^2 + \xi_2^2)^s$. -/
theorem paperBracket_rpow_two_mul (ξ : ℝ × ℝ) (s : ℝ) :
    paperBracket ξ ^ (2 * s) = (1 + (ξ.1 ^ 2 + ξ.2 ^ 2)) ^ s := by
  have h0 : 0 ≤ 1 + ξ.1 ^ 2 + ξ.2 ^ 2 := by positivity
  rw [paperBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
  congr 1
  · ring
  · ring

/-- The squared periodic Sobolev norm defined in equation `\eqref{455}` of `2_draft.tex`:
$\sum_{\xi \in \mathbb{Z}/L_1 \times \mathbb{Z}/L_2} \langle\xi\rangle^{2s}
|\mathscr{F}[f](\xi)|^2$. -/
def paperSobolevNormSq (L : Fin 2 → ℝ) (s : ℝ) (u : RealPeriodicBoxSobolev L s) : ℝ :=
  boxVol L * ∑' k : Fin 2 → ℤ, paperBracket (latticeFreq L k) ^ (2 * s) * ‖u.coeff k‖ ^ 2

/-- Simplification of `paperSobolevNormSq` to `(1 + |latticeFreq L k|^2)^s`. -/
theorem paperSobolevNormSq_eq_tsum_rpow (L : Fin 2 → ℝ) (s : ℝ)
    (u : RealPeriodicBoxSobolev L s) :
    paperSobolevNormSq L s u =
      boxVol L * ∑' k : Fin 2 → ℤ,
        (1 + ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ s * ‖u.coeff k‖ ^ 2 := by
  rw [paperSobolevNormSq]
  congr 1
  exact tsum_congr fun k ↦ by rw [paperBracket_rpow_two_mul]

/-- Parseval squared norm on `RealPeriodicBoxSobolev L s` expressed directly in terms of
`latticeFreq L k` for positive box periods $L \in (\mathbb{R}^+)^2$. -/
theorem norm_sq_eq_tsum_latticeFreq {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) (s : ℝ)
    (u : RealPeriodicBoxSobolev L s) :
    ‖u‖ ^ 2 =
      boxVol L *
        ∑' k : Fin 2 → ℤ,
          (1 + 4 * Real.pi ^ 2 * ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ s *
            ‖u.coeff k‖ ^ 2 := by
  rw [RealPeriodicBoxSobolev.norm_sq_eq_tsum]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [freqSq_eq_four_pi_sq_mul_latticeFreq hL k]

private lemma one_le_four_pi_sq : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

private lemma paperWeight_bounds {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) (s : ℝ)
    (k : Fin 2 → ℤ) :
    min 1 ((4 * Real.pi ^ 2) ^ s) *
        (1 + ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ s ≤
      (1 + freqSq L k) ^ s ∧
    (1 + freqSq L k) ^ s ≤
      max 1 ((4 * Real.pi ^ 2) ^ s) *
        (1 + ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ s := by
  set x : ℝ := (latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2
  have hx : 0 ≤ x := by positivity
  have h1x : 0 < 1 + x := by linarith
  have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  have hfreq : 1 + freqSq L k = 1 + 4 * Real.pi ^ 2 * x := by
    rw [freqSq_eq_four_pi_sq_mul_latticeFreq hL k]
  have hlo : 1 + x ≤ 1 + 4 * Real.pi ^ 2 * x := by
    nlinarith [one_le_four_pi_sq]
  have hhi : 1 + 4 * Real.pi ^ 2 * x ≤ 4 * Real.pi ^ 2 * (1 + x) := by
    nlinarith [one_le_four_pi_sq]
  rw [hfreq]
  rcases le_or_gt 0 s with hs | hs
  · have hA : (1 + x) ^ s ≤ (1 + 4 * Real.pi ^ 2 * x) ^ s :=
      Real.rpow_le_rpow h1x.le hlo hs
    have hB : (1 + 4 * Real.pi ^ 2 * x) ^ s ≤ (4 * Real.pi ^ 2) ^ s * (1 + x) ^ s := by
      rw [← Real.mul_rpow h4pi.le h1x.le]
      exact Real.rpow_le_rpow (by positivity) hhi hs
    have hpow_ge : 1 ≤ (4 * Real.pi ^ 2) ^ s := Real.one_le_rpow one_le_four_pi_sq hs
    rw [min_eq_left hpow_ge, max_eq_right hpow_ge, one_mul]
    exact ⟨hA, hB⟩
  · have hA : (4 * Real.pi ^ 2) ^ s * (1 + x) ^ s ≤ (1 + 4 * Real.pi ^ 2 * x) ^ s := by
      rw [← Real.mul_rpow h4pi.le h1x.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hhi hs.le
    have hB : (1 + 4 * Real.pi ^ 2 * x) ^ s ≤ (1 + x) ^ s :=
      Real.rpow_le_rpow_of_nonpos h1x hlo hs.le
    have hpow_le : (4 * Real.pi ^ 2) ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      one_le_four_pi_sq hs.le
    rw [min_eq_right hpow_le, max_eq_left hpow_le, one_mul]
    exact ⟨hA, hB⟩

/-- Two-sided norm equivalence between `RealPeriodicBoxSobolev L s` and equation `\eqref{455}`
(`paperSobolevNormSq L s u`) for every regularity $s \in \mathbb{R}$ and $L \in (\mathbb{R}^+)^2$.
-/
theorem paperSobolevNormSq_equiv {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) (s : ℝ)
    (u : RealPeriodicBoxSobolev L s) :
    min 1 ((4 * Real.pi ^ 2) ^ s) * paperSobolevNormSq L s u ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ max 1 ((4 * Real.pi ^ 2) ^ s) * paperSobolevNormSq L s u := by
  have hV : 0 < boxVol L := boxVol_pos L
  have hsum_norm : Summable (fun k : Fin 2 → ℤ ↦ (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2) := by
    have h := u.hasSum_norm_sq.summable.mul_left (boxVol L)⁻¹
    refine h.congr fun k ↦ ?_
    rw [show (boxVol L)⁻¹ * (boxVol L * (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2) =
        ((boxVol L)⁻¹ * boxVol L) * ((1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2) by ring,
      inv_mul_cancel₀ hV.ne', one_mul]
  let f : (Fin 2 → ℤ) → ℝ := fun k ↦
    (1 + ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ s * ‖u.coeff k‖ ^ 2
  let g : (Fin 2 → ℤ) → ℝ := fun k ↦ (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2
  set c₁ : ℝ := min 1 ((4 * Real.pi ^ 2) ^ s)
  set c₂ : ℝ := max 1 ((4 * Real.pi ^ 2) ^ s)
  have hc₁ : 0 < c₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) s)
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (hsum_norm.mul_left c₁⁻¹)
    have hlo := (paperWeight_bounds hL s k).1
    have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖u.coeff k‖)
    have hle : f k ≤ c₁⁻¹ * g k := by
      dsimp only [f, g]
      rw [le_inv_mul_iff₀ hc₁, ← _root_.mul_assoc]
      exact hmul
    exact hle
  have hle1 : ∑' k, c₁ * f k ≤ ∑' k, g k :=
    (hf_sum.mul_left c₁).tsum_le_tsum (fun k ↦ by
      have hlo := (paperWeight_bounds hL s k).1
      calc
        c₁ * f k = (c₁ * (1 + ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ s) *
            ‖u.coeff k‖ ^ 2 := by dsimp only [f]; ring
        _ ≤ g k := mul_le_mul_of_nonneg_right hlo (sq_nonneg _)) hsum_norm
  have hle2 : ∑' k, g k ≤ ∑' k, c₂ * f k :=
    hsum_norm.tsum_le_tsum (fun k ↦ by
      have hhi := (paperWeight_bounds hL s k).2
      calc
        g k ≤ (c₂ * (1 + ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ s) *
            ‖u.coeff k‖ ^ 2 := mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
        _ = c₂ * f k := by dsimp only [f]; ring) (hf_sum.mul_left c₂)
  rw [tsum_mul_left] at hle1 hle2
  rw [RealPeriodicBoxSobolev.norm_sq_eq_tsum, paperSobolevNormSq_eq_tsum_rpow]
  change c₁ * (boxVol L * ∑' k, f k) ≤ boxVol L * ∑' k, g k ∧
    boxVol L * ∑' k, g k ≤ c₂ * (boxVol L * ∑' k, f k)
  exact ⟨by rw [mul_left_comm c₁]; exact mul_le_mul_of_nonneg_left hle1 hV.le,
    by rw [mul_left_comm c₂]; exact mul_le_mul_of_nonneg_left hle2 hV.le⟩

/-! ### 2. Theorem 3: Nonexistence of Small Roll Waves Outside $\mathfrak{E} \cup (-\mathfrak{E})$
-/

private lemma hasFDerivAt_linP_joint_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γStar κStar : ℝ) :
    HasFDerivAt (fun q : (ℝ × ℝ) × XBarSpace L ↦ linP μ σ L q.1.1 q.1.2 q.2)
      ((linP μ σ L γStar κStar).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XBarSpace L)))
      ((γStar, κStar), (0 : XBarSpace L)) := by
  let Q := (ℝ × ℝ) × XBarSpace L
  let q₀ : Q := ((γStar, κStar), 0)
  let fstP : Q →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (XBarSpace L)
  let sndX : Q →L[ℝ] XBarSpace L := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XBarSpace L)
  let p1 : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp fstP
  let p2 : Q →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp fstP
  have h0 : HasFDerivAt (fun q : Q ↦ linP μ σ L 0 0 q.2) ((linP μ σ L 0 0).comp sndX) q₀ :=
    ((linP μ σ L 0 0).comp sndX).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Q ↦ q.1.1 • opPsBar L q.2)
      (γStar • ((opPsBar L).comp sndX) + ContinuousLinearMap.smulRight p1 (opPsBar L 0)) q₀ :=
    (p1.hasFDerivAt (x := q₀)).smul (((opPsBar L).comp sndX).hasFDerivAt (x := q₀))
  have h2 : HasFDerivAt (fun q : Q ↦ q.1.2 • opPtBar L q.2)
      (κStar • ((opPtBar L).comp sndX) + ContinuousLinearMap.smulRight p2 (opPtBar L 0)) q₀ :=
    (p2.hasFDerivAt (x := q₀)).smul (((opPtBar L).comp sndX).hasFDerivAt (x := q₀))
  refine (((h0.add h1).add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
  · rw [linP_eq_add_smul μ σ L q.1.1 q.1.2]; rfl
  · refine ContinuousLinearMap.ext fun ⟨⟨_, _⟩, dx⟩ ↦ ?_
    simp only [map_zero, ContinuousLinearMap.smulRight_zero, add_zero, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply, sndX]
    rw [linP_eq_add_smul μ σ L γStar κStar]
    rfl

/-- **Theorem 3 (Nonexistence of small roll waves)**: if $(\gamma_\star, \kappa_\star) \notin
\mathfrak{E} \cup (-\mathfrak{E})$ and $L \in (\mathbb{R}^+)^2$, then there exists
$\varepsilon > 0$ such that every solution $(\gamma, \kappa, u, \eta) \in \mathbb{R}^2 \times
H^2(\mathbb{T}^2_L; \mathbb{R}^2) \times H^3_\bullet(\mathbb{T}^2_L)$ (without parity
assumptions) satisfying $|\gamma - \gamma_\star| + |\kappa - \kappa_\star| + \|u\|_{H^2} +
\|\eta\|_{H^3} \le \varepsilon$ is trivial ($u = 0$ and $\eta = 0$). -/
theorem nonexistence_of_small_roll_waves {μ σ γStar κStar : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hnot : (γStar, κStar) ∉ symmAdmissibleRegion μ σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) :
    ∃ ε > (0 : ℝ), ∀ (γ κ : ℝ) (u : XBarVelo L) (η : XBarSurf L),
      |γ - γStar| + |κ - κStar| + veloH2Norm L u + ‖η‖ ≤ ε →
        SolvesTravelingShallowWater μ σ L γ κ u η → u = 0 ∧ η = 0 := by
  let F : (ℝ × ℝ) × XBarSpace L → YBarSpace L := fun q ↦
    linP μ σ L q.1.1 q.1.2 q.2 + nonlinN μ σ L q.1.1 q.1.2 q.2
  let q₀ : (ℝ × ℝ) × XBarSpace L := ((γStar, κStar), 0)
  have hF_cd : ContDiffAt ℝ ∞ F q₀ :=
    ((contDiff_linP μ σ L).add (contDiff_nonlinN μ σ L)).contDiffAt
  have hF_deriv : HasFDerivAt F
      ((linP μ σ L γStar κStar).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XBarSpace L))) q₀ := by
    have hadd := (hasFDerivAt_linP_joint_zero μ σ L γStar κStar).add
      (hasFDerivAt_nonlinN_zero μ σ L γStar κStar)
    rwa [add_zero] at hadd
  have hD2 : fderiv ℝ F q₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (XBarSpace L) =
      linP μ σ L γStar κStar := by
    rw [hF_deriv.fderiv, ContinuousLinearMap.comp_assoc]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hinv : (fderiv ℝ F q₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (XBarSpace L)).IsInvertible := by
    rw [hD2]
    exact isInvertible_linP_of_not_mem_symmAdmissibleRegion hμ hσ hL hnot
  let φ := hF_cd.implicitFunction (by simp) hinv
  have hev := hF_cd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ / 2, half_pos hδ_pos, fun γ κ u η hsmall hsol ↦ ?_⟩
  have hp_dist : dist (γ, κ) (γStar, κStar) ≤ |γ - γStar| + |κ - κStar| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have h0_mem : ((γ, κ), (0 : XBarSpace L)) ∈ Metric.ball q₀ δ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    have hlt : max (dist (γ, κ) (γStar, κStar)) 0 < δ := by
      refine max_lt ?_ hδ_pos
      calc
        dist (γ, κ) (γStar, κStar) ≤ |γ - γStar| + |κ - κStar| := hp_dist
        _ ≤ |γ - γStar| + |κ - κStar| + veloH2Norm L u + ‖η‖ := by
          linarith [veloH2Norm_nonneg L u, norm_nonneg η]
        _ ≤ δ / 2 := hsmall
        _ < δ := by linarith
    exact hlt
  have hx_mem : ((γ, κ), (u, η)) ∈ Metric.ball q₀ δ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Prod.norm_def]
    have hnorm_u : ‖u‖ ≤ veloH2Norm L u := norm_le_veloH2Norm L u
    refine max_lt ?_ ?_
    · calc
        dist (γ, κ) (γStar, κStar) ≤ |γ - γStar| + |κ - κStar| := hp_dist
        _ ≤ |γ - γStar| + |κ - κStar| + veloH2Norm L u + ‖η‖ := by
          linarith [veloH2Norm_nonneg L u, norm_nonneg η]
        _ ≤ δ / 2 := hsmall
        _ < δ := by linarith
    · calc
        max ‖u‖ ‖η‖ ≤ veloH2Norm L u + ‖η‖ :=
          max_le (hnorm_u.trans (le_add_of_nonneg_right (norm_nonneg η)))
            (le_add_of_nonneg_left (veloH2Norm_nonneg L u))
        _ ≤ |γ - γStar| + |κ - κStar| + veloH2Norm L u + ‖η‖ := by
          linarith [abs_nonneg (γ - γStar), abs_nonneg (κ - κStar)]
        _ ≤ δ / 2 := hsmall
        _ < δ := by linarith
  have hFq₀ : F q₀ = 0 := by simp [F, q₀]
  have hF0 : F ((γ, κ), (0 : XBarSpace L)) = 0 := by simp [F]
  have hFx : F ((γ, κ), (u, η)) = 0 :=
    (solvesTravelingShallowWater_iff_linP_add_nonlinN_eq_zero μ σ L γ κ (u, η)).1 hsol
  have hφ0 : φ (γ, κ) = 0 := ((hball h0_mem).mp (hF0.trans hFq₀.symm))
  have hφx : φ (γ, κ) = (u, η) := ((hball hx_mem).mp (hFx.trans hFq₀.symm))
  have h0x : (u, η) = (0 : XBarSpace L) := hφx.symm.trans hφ0
  exact Prod.ext_iff.mp h0x

/-- Corollary of Theorem 3 (`\ref{subsection on main results and discussion}`): there exist no
arbitrarily small periodic roll waves when the tilt strength satisfies $|\kappa_\star| \le 1$. -/
theorem nonexistence_of_small_roll_waves_of_abs_kappa_le_one {μ σ γStar κStar : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hκ : |κStar| ≤ 1) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) :
    ∃ ε > (0 : ℝ), ∀ (γ κ : ℝ) (u : XBarVelo L) (η : XBarSurf L),
      |γ - γStar| + |κ - κStar| + veloH2Norm L u + ‖η‖ ≤ ε →
        SolvesTravelingShallowWater μ σ L γ κ u η → u = 0 ∧ η = 0 :=
  nonexistence_of_small_roll_waves hμ hσ (not_mem_symmAdmissibleRegion_of_abs_kappa_le_one hκ) hL

/-- Corollary of Theorem 3 (`\ref{subsection on main results and discussion}`): there exist no
arbitrarily small periodic roll waves traveling uphill, i.e., when
$(\gamma_\star + \kappa_\star)\kappa_\star < 0$. -/
theorem nonexistence_of_small_roll_waves_of_uphill {μ σ γStar κStar : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hup : (γStar + κStar) * κStar < 0)
    {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) :
    ∃ ε > (0 : ℝ), ∀ (γ κ : ℝ) (u : XBarVelo L) (η : XBarSurf L),
      |γ - γStar| + |κ - κStar| + veloH2Norm L u + ‖η‖ ≤ ε →
        SolvesTravelingShallowWater μ σ L γ κ u η → u = 0 ∧ η = 0 :=
  nonexistence_of_small_roll_waves hμ hσ (not_mem_symmAdmissibleRegion_of_uphill hup) hL

/-! ### 3. Theorem 2: Spatial Shapes, Velocity Recovery, and $O(\alpha^2)$ Asymptotics -/

private lemma exists_span_phi_of_mem_ker_linPParity {μ σ γStar κStar : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γStar, κStar) ∈ symmAdmissibleRegion μ σ)
    {v : XSpace (periodVec μ σ |γStar| |κStar|)}
    (hvE : v ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ |γStar| |κStar|) γStar κStar :
      XSpace (periodVec μ σ |γStar| |κStar|) →ₗ[ℝ]
        YSpace (periodVec μ σ |γStar| |κStar|)))
    (hv1 : ‖v‖ = 1) :
    let L := periodVec μ σ |γStar| |κStar|
    ∃ cPlus cMinus : ℝ, (cPlus ≠ 0 ∨ cMinus ≠ 0) ∧
      v.2 = cPlus • phiPlus μ σ L |γStar| |κStar| +
        cMinus • phiMinus μ σ L |γStar| |κStar| := by
  intro L
  have habs := abs_mem_admissibleRegion_of_mem_symmAdmissibleRegion h
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ habs
  have hv_ker := (mem_ker_linPParity_iff hμ hL).1 hvE
  have hv2_ne : v.2 ≠ 0 := fun hv2 ↦ by
    have hv0 : v = 0 := by rw [hv_ker.2, hv2, map_zero]
    rw [hv0, norm_zero] at hv1
    norm_num at hv1
  obtain ⟨cPlus, cMinus, hc⟩ : ∃ cPlus cMinus : ℝ,
      v.2 = cPlus • phiPlus μ σ L |γStar| |κStar| +
        cMinus • phiMinus μ σ L |γStar| |κStar| := by
    rcases mem_symmAdmissibleRegion.1 h with hpos | hneg
    · have hγ_pos : 0 < γStar := by linarith [hpos.1]
      have hκ_pos : 0 < κStar := by linarith [hpos.2.1]
      have hL_eq : L = periodVec μ σ γStar κStar := by
        dsimp only [L]; rw [abs_of_pos hγ_pos, abs_of_pos hκ_pos]
      have hker := ker_opQParity_eq_span hμ hσ hpos
      rw [← hL_eq] at hker
      have hvQ : v.2 ∈ Submodule.span ℝ
          {phiPlus μ σ L γStar κStar, phiMinus μ σ L γStar κStar} := by
        rw [← hker]
        exact hv_ker.1
      rw [Submodule.mem_span_pair] at hvQ
      rcases hvQ with ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      rw [phiPlus_abs L h, phiMinus_abs L h]
      exact hab.symm
    · have hneg' : (-γStar, -κStar) ∈ admissibleRegion μ σ := hneg
      have hγ_neg : γStar < 0 := by linarith [hneg'.1]
      have hκ_neg : κStar < 0 := by linarith [hneg'.2.1]
      have hL_eq : L = periodVec μ σ (-γStar) (-κStar) := by
        dsimp only [L]; rw [abs_of_neg hγ_neg, abs_of_neg hκ_neg]
      have hv_ref : reflectX L v ∈
          LinearMap.ker (linPParity μ σ L (-γStar) (-κStar) : XSpace L →ₗ[ℝ] YSpace L) := by
        have hvE0 : linPParity μ σ L γStar κStar v = 0 := LinearMap.mem_ker.mp hvE
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, linPParity_reflectX, hvE0, map_zero]
      have hvQ_ref : (reflectX L v).2 ∈
          LinearMap.ker (opQParity μ σ L (-γStar) (-κStar) : XSurf L →ₗ[ℝ] XSurf L) :=
        ((mem_ker_linPParity_iff hμ hL).1 hv_ref).1
      have hvQ_span : (reflectX L v).2 ∈ Submodule.span ℝ
          {phiPlus μ σ L (-γStar) (-κStar), phiMinus μ σ L (-γStar) (-κStar)} := by
        have hker := ker_opQParity_eq_span hμ hσ hneg'
        rw [← hL_eq] at hker
        rwa [hker] at hvQ_ref
      rcases Submodule.mem_span_pair.mp hvQ_span with ⟨a, b, hab⟩
      refine ⟨a, -b, Subtype.ext ?_⟩
      have href2 : ((reflectX L v).2 : RealPeriodicBoxSobolev L 3) =
          reflectCoord 0 (v.2 : RealPeriodicBoxSobolev L 3) := by
        have ht := congrArg (fun x : XBarSpace L ↦ (x.2 : RealPeriodicBoxSobolev L 3))
          (toXBar_reflectX L v)
        rw [reflectXBar_apply] at ht
        dsimp only at ht
        rw [toXBar_apply, toXBar_apply, toXBarSurf_apply, toXBarSurf_apply] at ht
        exact ht
      have hc_box := congrArg (fun η : XSurf L ↦ reflectCoord 0 (η : RealPeriodicBoxSobolev L 3))
        hab.symm
      simp only [Submodule.coe_add, SetLike.val_smul, map_add, map_smul,
        reflectCoord_zero_phiPlus, reflectCoord_zero_phiMinus] at hc_box
      rw [href2, reflectCoord_reflectCoord] at hc_box
      rw [hc_box]
      simp only [Submodule.coe_add, NegMemClass.coe_neg, SetLike.val_smul,
        phiPlus_abs L h, phiMinus_abs L h, phiPlus_neg, phiMinus_neg, smul_neg, neg_smul]
  refine ⟨cPlus, cMinus, ?_, hc⟩
  by_contra h0
  push Not at h0
  apply hv2_ne
  rw [hc, h0.1, h0.2, zero_smul, zero_smul, add_zero]

/-- **Theorem 2 (On the shape of roll waves — curve form)**: for any $(\gamma_\star, \kappa_\star)
\in \mathfrak{E} \cup (-\mathfrak{E})$ on the adapted torus $L = \mathfrak{l}(|\gamma_\star|,
|\kappa_\star|)$, any unit kernel direction $v = (\upsilon, \upeta) \in \ker P(\gamma_\star,
\kappa_\star) \cap \partial B_{\mathbf{X}_L}(0, 1)$, and any remainder map $\tilde{X}$ satisfying
$\|\tilde{X}(\alpha, v)\| < \bar{r}$ on $[-\varepsilon, \varepsilon]$, there exist constants
$A, B \in \mathbb{R}$ (not both zero) and $c > 0$ such that:
1. $\upeta$ satisfies the explicit border-case cosine/sine formula when
   $0 < |\kappa_\star| - |\gamma_\star| = \frac{4\mu}{\sigma}|\gamma_\star|(|\gamma_\star|^2 - 1)$
   and the interior-case $\cos\cos/\sin\cos$ formula when
   $0 < |\kappa_\star| - |\gamma_\star| < \frac{4\mu}{\sigma}|\gamma_\star|(|\gamma_\star|^2 - 1)$;
2. $\upsilon = (\upsilon_1, \upsilon_2)$ satisfies the Riesz-transform and
   $(1 - \gamma_\star\partial_1 - \mu\Delta)^{-1}$ formulae from `\eqref{component 1}` and
   `\eqref{component 2}`;
3. for every $\alpha \in [-\varepsilon, \varepsilon]$, $(u_\alpha, \eta_\alpha) =
   \alpha(\upsilon, \upeta) + \alpha^2 \tilde{X}(\alpha, v)$ satisfies the $O(\alpha^2)$
   $L^\infty$ bound $\|\eta_\alpha - \alpha \upeta\|_{L^\infty} +
   \|u_\alpha - \alpha \upsilon\|_{L^\infty} \le c \alpha^2$. -/
theorem shape_and_asymptotics_of_roll_waves_of_curve
    {μ σ γStar κStar : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γStar, κStar) ∈ symmAdmissibleRegion μ σ)
    {ε barR : ℝ} (hbarR : 0 < barR)
    {tildeX : ℝ × XSpace (periodVec μ σ |γStar| |κStar|) →
      XSpace (periodVec μ σ |γStar| |κStar|)}
    {v : XSpace (periodVec μ σ |γStar| |κStar|)}
    (hvE : v ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ |γStar| |κStar|) γStar κStar :
      XSpace (periodVec μ σ |γStar| |κStar|) →ₗ[ℝ]
        YSpace (periodVec μ σ |γStar| |κStar|)))
    (hv1 : ‖v‖ = 1)
    (htX_ball : ∀ α ∈ Set.Icc (-ε) ε, ‖tildeX (α, v)‖ < barR) :
    let L := periodVec μ σ |γStar| |κStar|
    ∃ (A B c : ℝ), (A ≠ 0 ∨ B ≠ 0) ∧ 0 < c ∧
      (0 < |κStar| - |γStar| ∧
          |κStar| - |γStar| = 4 * μ / σ * |γStar| * (|γStar| ^ 2 - 1) →
        ∀ x : Fin 2 → ℝ,
          evalReal 0 L (toZeroBox L 3 (v.2 : RealPeriodicBoxSobolev L 3)) x =
            A * Real.cos (2 * Real.pi * x 0 / L 0) + B * Real.sin (2 * Real.pi * x 0 / L 0)) ∧
      (0 < |κStar| - |γStar| ∧
          |κStar| - |γStar| < 4 * μ / σ * |γStar| * (|γStar| ^ 2 - 1) →
        ∀ x : Fin 2 → ℝ,
          evalReal 0 L (toZeroBox L 3 (v.2 : RealPeriodicBoxSobolev L 3)) x =
            A * Real.cos (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1) +
              B * Real.sin (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1)) ∧
      toXBarVelo L v.1 =
        ((-κStar) • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
            ((solenoidalEquiv μ hμ L 0 γStar).symm
              (rieszTransform L 0 1 (rieszTransform L 0 1
                (realInclusion (by norm_num : (0 : ℝ) ≤ 3) v.2.1)))) -
            γStar • rieszTransform L 2 0 (rieszTransform L 2 0
              (realInclusion (by norm_num : (2 : ℝ) ≤ 3) v.2.1)),
          κStar • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
            ((solenoidalEquiv μ hμ L 0 γStar).symm
              (rieszTransform L 0 0 (rieszTransform L 0 1
                (realInclusion (by norm_num : (0 : ℝ) ≤ 3) v.2.1)))) -
            γStar • rieszTransform L 2 0 (rieszTransform L 2 1
              (realInclusion (by norm_num : (2 : ℝ) ≤ 3) v.2.1))) ∧
      ∀ α ∈ Set.Icc (-ε) ε,
        let uα := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
        let ηα := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
        surfSupNorm L ((ηα : RealPeriodicBoxSobolev L 3) -
            α • (v.2 : RealPeriodicBoxSobolev L 3)) +
          veloSupNorm L (toXBarVelo L uα - α • toXBarVelo L v.1) ≤ c * α ^ 2 := by
  classical
  intro L
  have habs := abs_mem_admissibleRegion_of_mem_symmAdmissibleRegion h
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ habs
  have hv_ker := (mem_ker_linPParity_iff hμ hL).1 hvE
  obtain ⟨cPlus, cMinus, hc_ne, hv2_eq⟩ :=
    exists_span_phi_of_mem_ker_linPParity hμ hσ h hvE hv1
  let scale : ℝ :=
    if |κStar| - |γStar| = 4 * μ / σ * |γStar| * (|γStar| ^ 2 - 1) then
      Real.sqrt (2 / (L 0 * L 1))
    else Real.sqrt (4 / (L 0 * L 1))
  have hscale_pos : 0 < scale := by
    have hLprod : 0 < L 0 * L 1 := mul_pos (hL 0) (hL 1)
    dsimp only [scale]
    split_ifs <;> positivity
  let A : ℝ := cPlus * scale
  let B : ℝ := cMinus * scale
  let c : ℝ := (embeddingConst L 3 + 2 * embeddingConst L 2 + 1) * barR
  have hc_pos : 0 < c := by
    have h1 : 0 ≤ embeddingConst L 3 := embeddingConst_nonneg L 3
    have h2 : 0 ≤ embeddingConst L 2 := embeddingConst_nonneg L 2
    dsimp only [c]
    nlinarith
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    rcases hc_ne with hcp | hcm
    · exact Or.inl (mul_ne_zero hcp hscale_pos.ne')
    · exact Or.inr (mul_ne_zero hcm hscale_pos.ne')
  have heval_formula : ∀ x : Fin 2 → ℝ,
      evalReal 0 L (toZeroBox L 3 (v.2 : RealPeriodicBoxSobolev L 3)) x =
        cPlus * evalReal 0 L
            (toZeroBox L 3 (phiPlus μ σ L |γStar| |κStar| : RealPeriodicBoxSobolev L 3)) x +
          cMinus * evalReal 0 L
            (toZeroBox L 3 (phiMinus μ σ L |γStar| |κStar| : RealPeriodicBoxSobolev L 3)) x := by
    intro x
    have hcoe : (v.2 : RealPeriodicBoxSobolev L 3) =
        cPlus • (phiPlus μ σ L |γStar| |κStar| : RealPeriodicBoxSobolev L 3) +
          cMinus • (phiMinus μ σ L |γStar| |κStar| : RealPeriodicBoxSobolev L 3) := by
      rw [hv2_eq]
      simp only [Submodule.coe_add, SetLike.val_smul]
      dsimp only [L]
    rw [hcoe, map_add, map_smul, map_smul, evalReal_add 0 L (by norm_num), evalReal_smul,
      evalReal_smul]
  refine ⟨A, B, c, hAB, hc_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hbd⟩ x
    have hsc : scale = Real.sqrt (2 / (L 0 * L 1)) := ite_eq_left hbd
    rw [heval_formula x, realEval_phiPlus hL x, realEval_phiMinus hL x,
      ite_eq_left hbd, ite_eq_left hbd]
    dsimp only [A, B]; rw [hsc]; ring
  · rintro ⟨_, hlt⟩ x
    have hne : |κStar| - |γStar| ≠ 4 * μ / σ * |γStar| * (|γStar| ^ 2 - 1) := ne_of_lt hlt
    have hsc : scale = Real.sqrt (4 / (L 0 * L 1)) := ite_eq_right hne
    rw [heval_formula x, realEval_phiPlus hL x, realEval_phiMinus hL x,
      ite_eq_right hne, ite_eq_right hne]
    dsimp only [A, B]; rw [hsc]; ring
  · have hv1_eq : v.1 = (opRParity μ hμ L γStar κStar v.2).1 := congrArg Prod.fst hv_ker.2
    rw [hv1_eq, opRParity_fst_eq]
  · intro α hα uα ηα
    have hη_sub : (ηα : RealPeriodicBoxSobolev L 3) - α • (v.2 : RealPeriodicBoxSobolev L 3) =
        (α ^ 2) • ((tildeX (α, v)).2 : RealPeriodicBoxSobolev L 3) := by
      dsimp only [ηα]
      simp only [Submodule.coe_add, SetLike.val_smul]
      abel
    have hu_sub : toXBarVelo L uα - α • toXBarVelo L v.1 =
        (α ^ 2) • toXBarVelo L (tildeX (α, v)).1 := by
      dsimp only [uα]
      rw [map_add, map_smul, map_smul]
      abel
    have hnorm_tX : ‖tildeX (α, v)‖ ≤ barR := (htX_ball α hα).le
    have hnorm_tη : ‖((tildeX (α, v)).2 : RealPeriodicBoxSobolev L 3)‖ ≤ barR := by
      have h1 : ‖(tildeX (α, v)).2‖ ≤ ‖tildeX (α, v)‖ := le_max_right _ _
      exact h1.trans hnorm_tX
    have hnorm_tu : ‖toXBarVelo L (tildeX (α, v)).1‖ ≤ barR := by
      rw [norm_toXBarVelo]
      exact (le_max_left _ _).trans hnorm_tX
    have hb_η : surfSupNorm L ((ηα : RealPeriodicBoxSobolev L 3) -
        α • (v.2 : RealPeriodicBoxSobolev L 3)) ≤ embeddingConst L 3 * barR * α ^ 2 := by
      rw [hη_sub]
      calc
        surfSupNorm L ((α ^ 2) • ((tildeX (α, v)).2 : RealPeriodicBoxSobolev L 3))
          ≤ embeddingConst L 3 * ‖(α ^ 2) • ((tildeX (α, v)).2 : RealPeriodicBoxSobolev L 3)‖ :=
            surfSupNorm_le L (by norm_num) _
        _ = embeddingConst L 3 *
              (α ^ 2 * ‖((tildeX (α, v)).2 : RealPeriodicBoxSobolev L 3)‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_sq]
        _ ≤ embeddingConst L 3 * (α ^ 2 * barR) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm_tη (sq_nonneg α)) (embeddingConst_nonneg L 3)
        _ = embeddingConst L 3 * barR * α ^ 2 := by ring
    have hb_u : veloSupNorm L (toXBarVelo L uα - α • toXBarVelo L v.1) ≤
        2 * embeddingConst L 2 * barR * α ^ 2 := by
      rw [hu_sub]
      calc
        veloSupNorm L ((α ^ 2) • toXBarVelo L (tildeX (α, v)).1)
          ≤ 2 * embeddingConst L 2 * ‖(α ^ 2) • toXBarVelo L (tildeX (α, v)).1‖ :=
            veloSupNorm_le L (by norm_num) _
        _ = 2 * embeddingConst L 2 * (α ^ 2 * ‖toXBarVelo L (tildeX (α, v)).1‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_sq]
        _ ≤ 2 * embeddingConst L 2 * (α ^ 2 * barR) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm_tu (sq_nonneg α))
              (mul_nonneg two_pos.le (embeddingConst_nonneg L 2))
        _ = 2 * embeddingConst L 2 * barR * α ^ 2 := by ring
    calc
      surfSupNorm L ((ηα : RealPeriodicBoxSobolev L 3) -
          α • (v.2 : RealPeriodicBoxSobolev L 3)) +
        veloSupNorm L (toXBarVelo L uα - α • toXBarVelo L v.1)
        ≤ embeddingConst L 3 * barR * α ^ 2 + 2 * embeddingConst L 2 * barR * α ^ 2 :=
          add_le_add hb_η hb_u
      _ ≤ (embeddingConst L 3 + 2 * embeddingConst L 2 + 1) * barR * α ^ 2 := by
          nlinarith [hbarR, sq_nonneg α]

/-- **Theorem 2 (Combined existence and shape of roll waves)**: directly packages the roll-wave
branches constructed in Theorem 1 (`existence_and_multiplicity_of_roll_waves`) together with
nonemptiness of $K = E \cap \partial B_{\mathbf{X}_L}(0, 1)$ and all shape, velocity-recovery, and
$O(\alpha^2)$ asymptotic conclusions of Theorem 2 for every
$(\gamma_\star, \kappa_\star) \in \mathfrak{E} \cup (-\mathfrak{E})$. -/
theorem shape_and_asymptotics_of_roll_waves {μ σ γStar κStar : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γStar, κStar) ∈ symmAdmissibleRegion μ σ) :
    let L := periodVec μ σ |γStar| |κStar|
    ∃ (E Z : Submodule ℝ (XSpace L)) (ε barR : ℝ)
      (mathcalO : Set ((ℝ × ℝ) × XSpace L)) (Ω : Set (ℝ × XSpace L))
      (tildeParam : ℝ × XSpace L → ℝ × ℝ) (tildeX : ℝ × XSpace L → XSpace L),
      E = LinearMap.ker (linPParity μ σ L γStar κStar : XSpace L →ₗ[ℝ] YSpace L) ∧
      IsCompl E Z ∧ IsClosed (Z : Set (XSpace L)) ∧ Module.finrank ℝ E = 2 ∧
      0 < ε ∧ 0 < barR ∧
      IsOpen mathcalO ∧ ((γStar, κStar), (0 : XSpace L)) ∈ mathcalO ∧
      let K : Set (XSpace L) := {v ∈ (E : Set (XSpace L)) | ‖v‖ = 1}
      K.Nonempty ∧ IsOpen Ω ∧ Set.Icc (-ε) ε ×ˢ K ⊆ Ω ∧
      ContDiffOn ℝ ∞ tildeParam Ω ∧ ContDiffOn ℝ ∞ tildeX Ω ∧
      (∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
        tildeParam (α, v) ∈ Metric.ball (0 : ℝ × ℝ) barR ∧
        tildeX (α, v) ∈ (Z : Set (XSpace L)) ∩ Metric.ball (0 : XSpace L) barR ∧
        let u := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
        let η := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
        let γ := γStar + α * (tildeParam (α, v)).1
        let κ := κStar + α * (tildeParam (α, v)).2
        SolvesTravelingShallowWater μ σ L γ κ (toXBarVelo L u) (toXBarSurf L η) ∧
        (α ≠ 0 → η ≠ 0)) ∧
      {p ∈ mathcalO |
        SolvesTravelingShallowWater μ σ L p.1.1 p.1.2 (toXBarVelo L p.2.1) (toXBarSurf L p.2.2)} =
        ({p : (ℝ × ℝ) × XSpace L | p.2 = 0} ∪
          {p : (ℝ × ℝ) × XSpace L | ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K,
            p = ((γStar + α * (tildeParam (α, v)).1, κStar + α * (tildeParam (α, v)).2),
              α • v + (α ^ 2) • tildeX (α, v))}) ∩ mathcalO ∧
      ∀ v ∈ K, ∃ (A B c : ℝ), (A ≠ 0 ∨ B ≠ 0) ∧ 0 < c ∧
        (0 < |κStar| - |γStar| ∧
            |κStar| - |γStar| = 4 * μ / σ * |γStar| * (|γStar| ^ 2 - 1) →
          ∀ x : Fin 2 → ℝ,
            evalReal 0 L (toZeroBox L 3 (v.2 : RealPeriodicBoxSobolev L 3)) x =
              A * Real.cos (2 * Real.pi * x 0 / L 0) + B * Real.sin (2 * Real.pi * x 0 / L 0)) ∧
        (0 < |κStar| - |γStar| ∧
            |κStar| - |γStar| < 4 * μ / σ * |γStar| * (|γStar| ^ 2 - 1) →
          ∀ x : Fin 2 → ℝ,
            evalReal 0 L (toZeroBox L 3 (v.2 : RealPeriodicBoxSobolev L 3)) x =
              A * Real.cos (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1) +
                B * Real.sin (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1)) ∧
        toXBarVelo L v.1 =
          ((-κStar) • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
              ((solenoidalEquiv μ hμ L 0 γStar).symm
                (rieszTransform L 0 1 (rieszTransform L 0 1
                  (realInclusion (by norm_num : (0 : ℝ) ≤ 3) v.2.1)))) -
              γStar • rieszTransform L 2 0 (rieszTransform L 2 0
                (realInclusion (by norm_num : (2 : ℝ) ≤ 3) v.2.1)),
            κStar • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
              ((solenoidalEquiv μ hμ L 0 γStar).symm
                (rieszTransform L 0 0 (rieszTransform L 0 1
                  (realInclusion (by norm_num : (0 : ℝ) ≤ 3) v.2.1)))) -
              γStar • rieszTransform L 2 0 (rieszTransform L 2 1
                (realInclusion (by norm_num : (2 : ℝ) ≤ 3) v.2.1))) ∧
        ∀ α ∈ Set.Icc (-ε) ε,
          let uα := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
          let ηα := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
          surfSupNorm L ((ηα : RealPeriodicBoxSobolev L 3) -
              α • (v.2 : RealPeriodicBoxSobolev L 3)) +
            veloSupNorm L (toXBarVelo L uα - α • toXBarVelo L v.1) ≤ c * α ^ 2 := by
  intro L
  obtain ⟨E, Z, ε, barR, mathcalO, Ω, tildeParam, tildeX,
    hE, hcompl, hZ_cl, hE_dim, hε, hbarR, hO_open, hO_mem, hΩ_open, hΩ_sub,
    htP_cd, htX_cd, hpart1, hclass⟩ :=
    existence_and_multiplicity_of_roll_waves hμ hσ h
  have hK_ne : ({v ∈ (E : Set (XSpace L)) | ‖v‖ = 1}).Nonempty := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE_dim]; omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    refine ⟨(‖w‖⁻¹ • w : E), (‖w‖⁻¹ • w).2, ?_⟩
    change ‖‖(w : XSpace L)‖⁻¹ • (w : XSpace L)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr (fun h0 ↦ hw (Subtype.ext h0))
  refine ⟨E, Z, ε, barR, mathcalO, Ω, tildeParam, tildeX,
    hE, hcompl, hZ_cl, hE_dim, hε, hbarR, hO_open, hO_mem, hK_ne,
    hΩ_open, hΩ_sub, htP_cd, htX_cd, hpart1, hclass, fun v ⟨hvE, hv1⟩ ↦ ?_⟩
  rw [hE] at hvE
  exact shape_and_asymptotics_of_roll_waves_of_curve hμ hσ h hbarR hvE hv1
    fun α hα ↦ mem_ball_zero_iff.mp (hpart1 α hα v ⟨hE ▸ hvE, hv1⟩).2.1.2

/-! ### 4. Joint Non-Vacuity Witnesses at $\mu = 3/20, \sigma = 2$ -/

/-- Interior joint witness for $\mu = 3/20, \sigma = 2, (\gamma_\star, \kappa_\star) = (5, 10)$:
both Theorem 1 and Theorem 2 yield nontrivial properly two-dimensional roll waves. -/
theorem rollWave_witness_interior_mu_sigma :
    let L := periodVec (3 / 20) 2 |(5 : ℝ)| |(10 : ℝ)|
    ∃ (ε barR : ℝ) (tildeParam : ℝ × XSpace L → ℝ × ℝ) (tildeX : ℝ × XSpace L → XSpace L)
      (v : XSpace L),
      v ∈ LinearMap.ker (linPParity (3 / 20) 2 L 5 10 : XSpace L →ₗ[ℝ] YSpace L) ∧
      ‖v‖ = 1 ∧ 0 < ε ∧ 0 < barR ∧
      (∀ α ∈ Set.Icc (-ε) ε,
        SolvesTravelingShallowWater (3 / 20) 2 L
          (5 + α * (tildeParam (α, v)).1) (10 + α * (tildeParam (α, v)).2)
          (toXBarVelo L (α • v.1 + (α ^ 2) • (tildeX (α, v)).1))
          (toXBarSurf L (α • v.2 + (α ^ 2) • (tildeX (α, v)).2)) ∧
        (α ≠ 0 → α • v.2 + (α ^ 2) • (tildeX (α, v)).2 ≠ 0)) ∧
      ∃ (A B c : ℝ), (A ≠ 0 ∨ B ≠ 0) ∧ 0 < c ∧
        (∀ x : Fin 2 → ℝ,
          evalReal 0 L (toZeroBox L 3 (v.2 : RealPeriodicBoxSobolev L 3)) x =
            A * Real.cos (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1) +
              B * Real.sin (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1)) ∧
        (∀ α ∈ Set.Icc (-ε) ε,
          surfSupNorm L (((α • v.2 + (α ^ 2) • (tildeX (α, v)).2 : XSurf L) :
              RealPeriodicBoxSobolev L 3) - α • (v.2 : RealPeriodicBoxSobolev L 3)) +
            veloSupNorm L (toXBarVelo L (α • v.1 + (α ^ 2) • (tildeX (α, v)).1) -
              α • toXBarVelo L v.1) ≤ c * α ^ 2) := by
  have hmem : ((5 : ℝ), (10 : ℝ)) ∈ symmAdmissibleRegion (3 / 20) 2 :=
    Or.inl interior_witness_mem_admissibleRegion.1
  obtain ⟨E, _, ε, barR, _, _, tildeParam, tildeX, hE, _, _, _, hε, hbarR, _, _,
    ⟨v, hv⟩, _, _, _, _, hpart1, _, hshape⟩ :=
    shape_and_asymptotics_of_roll_waves (by norm_num) (by norm_num) hmem
  obtain ⟨A, B, c, hAB, hc, _, hint, _, hasym⟩ := hshape v hv
  have hlt : 0 < |(10 : ℝ)| - |(5 : ℝ)| ∧
      |(10 : ℝ)| - |(5 : ℝ)| < 4 * (3 / 20) / 2 * |(5 : ℝ)| * (|(5 : ℝ)| ^ 2 - 1) := by
    norm_num
  exact ⟨ε, barR, tildeParam, tildeX, v, hE ▸ hv.1, hv.2, hε, hbarR,
    fun α hα ↦ (hpart1 α hα v hv).2.2, ⟨A, B, c, hAB, hc, hint hlt, hasym⟩⟩

/-- Border joint witness for $\mu = 3/20, \sigma = 2, (\gamma_\star, \kappa_\star) = (2, 19/5)$:
both Theorem 1 and Theorem 2 yield nontrivial roll waves whose leading-order surface profile
depends only on $x_1$. -/
theorem rollWave_witness_border_mu_sigma :
    let L := periodVec (3 / 20) 2 |(2 : ℝ)| |(19 / 5 : ℝ)|
    ∃ (ε barR : ℝ) (tildeParam : ℝ × XSpace L → ℝ × ℝ) (tildeX : ℝ × XSpace L → XSpace L)
      (v : XSpace L),
      v ∈ LinearMap.ker (linPParity (3 / 20) 2 L 2 (19 / 5) : XSpace L →ₗ[ℝ] YSpace L) ∧
      ‖v‖ = 1 ∧ 0 < ε ∧ 0 < barR ∧
      (∀ α ∈ Set.Icc (-ε) ε,
        SolvesTravelingShallowWater (3 / 20) 2 L
          (2 + α * (tildeParam (α, v)).1) (19 / 5 + α * (tildeParam (α, v)).2)
          (toXBarVelo L (α • v.1 + (α ^ 2) • (tildeX (α, v)).1))
          (toXBarSurf L (α • v.2 + (α ^ 2) • (tildeX (α, v)).2)) ∧
        (α ≠ 0 → α • v.2 + (α ^ 2) • (tildeX (α, v)).2 ≠ 0)) ∧
      ∃ (A B c : ℝ), (A ≠ 0 ∨ B ≠ 0) ∧ 0 < c ∧
        (∀ x : Fin 2 → ℝ,
          evalReal 0 L (toZeroBox L 3 (v.2 : RealPeriodicBoxSobolev L 3)) x =
            A * Real.cos (2 * Real.pi * x 0 / L 0) + B * Real.sin (2 * Real.pi * x 0 / L 0)) ∧
        (∀ α ∈ Set.Icc (-ε) ε,
          surfSupNorm L (((α • v.2 + (α ^ 2) • (tildeX (α, v)).2 : XSurf L) :
              RealPeriodicBoxSobolev L 3) - α • (v.2 : RealPeriodicBoxSobolev L 3)) +
            veloSupNorm L (toXBarVelo L (α • v.1 + (α ^ 2) • (tildeX (α, v)).1) -
              α • toXBarVelo L v.1) ≤ c * α ^ 2) := by
  have hmem : ((2 : ℝ), (19 / 5 : ℝ)) ∈ symmAdmissibleRegion (3 / 20) 2 :=
    Or.inl border_witness_mem_admissibleRegion.1
  obtain ⟨E, _, ε, barR, _, _, tildeParam, tildeX, hE, _, _, _, hε, hbarR, _, _,
    ⟨v, hv⟩, _, _, _, _, hpart1, _, hshape⟩ :=
    shape_and_asymptotics_of_roll_waves (by norm_num) (by norm_num) hmem
  obtain ⟨A, B, c, hAB, hc, hbd, _, _, hasym⟩ := hshape v hv
  have hbd_eq : 0 < |(19 / 5 : ℝ)| - |(2 : ℝ)| ∧
      |(19 / 5 : ℝ)| - |(2 : ℝ)| = 4 * (3 / 20) / 2 * |(2 : ℝ)| * (|(2 : ℝ)| ^ 2 - 1) := by
    norm_num
  exact ⟨ε, barR, tildeParam, tildeX, v, hE ▸ hv.1, hv.2, hε, hbarR,
    fun α hα ↦ (hpart1 α hα v hv).2.2, ⟨A, B, c, hAB, hc, hbd hbd_eq, hasym⟩⟩

/-- Negative-region joint witness for $\mu = 3/20, \sigma = 2, (\gamma_\star, \kappa_\star) =
(-5, -10) \in -\mathfrak{E}$: leftward-traveling roll waves exist and reflect to $(5, 10)$. -/
theorem rollWave_witness_neg_mu_sigma :
    let L := periodVec (3 / 20) 2 |(-5 : ℝ)| |(-10 : ℝ)|
    ∃ (ε barR : ℝ) (tildeParam : ℝ × XSpace L → ℝ × ℝ) (tildeX : ℝ × XSpace L → XSpace L)
      (v : XSpace L),
      v ∈ LinearMap.ker (linPParity (3 / 20) 2 L (-5) (-10) : XSpace L →ₗ[ℝ] YSpace L) ∧
      reflectX L v ∈ LinearMap.ker (linPParity (3 / 20) 2 L 5 10 : XSpace L →ₗ[ℝ] YSpace L) ∧
      ‖v‖ = 1 ∧ 0 < ε ∧ 0 < barR ∧
      ∀ α ∈ Set.Icc (-ε) ε,
        let u := α • v.1 + (α ^ 2) • (tildeX (α, v)).1
        let η := α • v.2 + (α ^ 2) • (tildeX (α, v)).2
        let γ := -5 + α * (tildeParam (α, v)).1
        let κ := -10 + α * (tildeParam (α, v)).2
        SolvesTravelingShallowWater (3 / 20) 2 L γ κ (toXBarVelo L u) (toXBarSurf L η) ∧
        SolvesTravelingShallowWater (3 / 20) 2 L (-γ) (-κ)
          (toXBarVelo L (reflectX L (α • v + (α ^ 2) • tildeX (α, v))).1)
          (toXBarSurf L (reflectX L (α • v + (α ^ 2) • tildeX (α, v))).2) ∧
        (α ≠ 0 → η ≠ 0) := by
  let L := periodVec (3 / 20) 2 |(-5 : ℝ)| |(-10 : ℝ)|
  obtain ⟨E, _, ε, barR, _, _, tildeParam, tildeX, hE, _, _, _, hε, hbarR, _, _,
    ⟨v, hv⟩, _, _, _, _, hpart1, _, _⟩ :=
    shape_and_asymptotics_of_roll_waves (by norm_num) (by norm_num)
      neg_witness_mem_symmAdmissibleRegion
  have hvE : v ∈ LinearMap.ker (linPParity (3 / 20) 2 L (-5) (-10) : XSpace L →ₗ[ℝ] YSpace L) := by
    rw [← hE]; exact hv.1
  have hv_ref : reflectX L v ∈
      LinearMap.ker (linPParity (3 / 20) 2 L 5 10 : XSpace L →ₗ[ℝ] YSpace L) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have h := linPParity_reflectX (3 / 20) 2 L (-5) (-10) v
    norm_num at h
    have hv0 : linPParity (3 / 20) 2 L (-5) (-10) v = 0 := LinearMap.mem_ker.mp hvE
    rw [h, hv0, map_zero]
  refine ⟨ε, barR, tildeParam, tildeX, v, hvE, hv_ref, hv.2, hε, hbarR, fun α hα ↦ ?_⟩
  have hp := (hpart1 α hα v hv).2.2
  have href : SolvesTravelingShallowWater (3 / 20) 2 L
      (-(-5 + α * (tildeParam (α, v)).1)) (-(-10 + α * (tildeParam (α, v)).2))
      (toXBarVelo L (reflectX L (α • v + (α ^ 2) • tildeX (α, v))).1)
      (toXBarSurf L (reflectX L (α • v + (α ^ 2) • tildeX (α, v))).2) := by
    rw [solvesTravelingShallowWater_toXBar_iff,
      ← linPParity_add_nonlinNParity_reflect_eq_zero_iff, ← solvesTravelingShallowWater_toXBar_iff]
    exact hp.1
  exact ⟨hp.1, href, hp.2⟩

/-- Small-tilt nonexistence witness for $\mu = 3/20, \sigma = 2, (\gamma_\star, \kappa_\star) =
(2, 1/2)$ on $L = (1, 1)$. -/
theorem nonexistence_witness_small_tilt :
    ∃ ε > (0 : ℝ), ∀ (γ κ : ℝ) (u : XBarVelo ![1, 1]) (η : XBarSurf ![1, 1]),
      |γ - 2| + |κ - 1 / 2| + veloH2Norm ![1, 1] u + ‖η‖ ≤ ε →
        SolvesTravelingShallowWater (3 / 20) 2 ![1, 1] γ κ u η → u = 0 ∧ η = 0 :=
  nonexistence_of_small_roll_waves_of_abs_kappa_le_one (by norm_num) (by norm_num)
    (by norm_num) (fun j ↦ by fin_cases j <;> norm_num)

/-- Uphill nonexistence witness for $\mu = 3/20, \sigma = 2, (\gamma_\star, \kappa_\star) =
(-2, 1)$ on $L = (1, 1)$. -/
theorem nonexistence_witness_uphill :
    ∃ ε > (0 : ℝ), ∀ (γ κ : ℝ) (u : XBarVelo ![1, 1]) (η : XBarSurf ![1, 1]),
      |γ - (-2)| + |κ - 1| + veloH2Norm ![1, 1] u + ‖η‖ ≤ ε →
        SolvesTravelingShallowWater (3 / 20) 2 ![1, 1] γ κ u η → u = 0 ∧ η = 0 :=
  nonexistence_of_small_roll_waves_of_uphill (by norm_num) (by norm_num)
    (by norm_num) (fun j ↦ by fin_cases j <;> norm_num)

end

end Papers.arxiv_2407_03478

end
