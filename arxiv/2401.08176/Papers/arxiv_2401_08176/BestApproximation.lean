module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya, Walaa
   M. Moursi, "Infeasible and Critically Feasible Optimal Control", arXiv:2401.08176 (v1),
   https://arxiv.org/abs/2401.08176. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.LosslessConvexification
public import Papers.arxiv_2401_08176.DuhamelAndSets
public import Papers.arxiv_2401_08176.Examples

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Best Approximation Problem (Pf), Maximum Principle, and Bang-Bang Control

Formalizes Section 3 (`sec:best_approx`, lines 272–513) of Burachik, Kaya, and Moursi,
*Infeasible and Critically Feasible Optimal Control* (`arXiv:2401.08176v1`): $\mathcal{A} -
\mathcal{B}$ geometry, gap-vector existence/uniqueness, an infeasible double-integrator witness,
the Maximum Principle for Problem~(Pf), and bang-bang laws under analyticity and LTI systems.

## Main declarations
- `convex_setA_sub_setB`, `isClosed_setA_sub_setB`, `isBestApproxPair_iff_inner_nonneg`,
  `isBestApproxPair_iff_norm_sub_eq_iInf`, `exists_isBestApproxPair`, `nonempty_solSetPf`,
  `gap_unique_of_isBestApproxPair`, `solSetPf_fst_unique`,
  `gapVector_eq_zero_iff_isFeasible_of_isBestApproxPair`, `exists_bestApproxPair_witness`.
- `isBestApproxPair_maximumPrinciple`, `infeasible_bestApprox_maximumPrinciple`,
  `bestApprox_no_singular_arc_of_isComponentControllableOn`, `bestApprox_bangBang_ae_of_analytic`,
  `bestApprox_bangBang_ae_lti`, `bestApprox_uA_formula`, `bestApprox_uA_formula_lti`.

## Source correspondence & errata
Section 3 (`infeas_OC.tex`, lines 272–513): `\eqref{gap_vbest}`,
`\eqref{adjoint}`, `\eqref{opt_v_gen}`–`\eqref{opt_uB}`, `\label{thm:gap&bbang}` (`\eqref{uB}`),
Remark 1 (`\eqref{uA}`), and Remark 2 (`\eqref{Kalman}`). Note $\lambda(t) \neq 0$ (line 359)
requires `¬ IsFeasible`; smoothness + subinterval controllability exclude open singular arcs, and
a.e. bang-bang laws on $(0, 1)$ hold under real-analyticity and for LTI systems.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace Matrix Matrix.Norms.Operator Pointwise

namespace Papers.arxiv_2401_08176

private lemma isFiniteMeasure_unitIoo :
    IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-- Convexity of the difference set $\mathcal{A} - \mathcal{B}$ in $L^2((0, 1); \mathbb{R}^m)$. -/
theorem convex_setA_sub_setB {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) : Convex ℝ (setA A B φ - setB aLo aHi) :=
  (convex_setA A B φ).sub (convex_setB aLo aHi)

/-- Norm closedness of $\mathcal{A} - \mathcal{B}$ for continuous $A, B, \underline{a},
\overline{a}$ on $[0, 1]$. -/
theorem isClosed_setA_sub_setB {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1)) (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1))
    (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1)) : IsClosed (setA A B φ - setB aLo aHi) := by
  refine IsSeqClosed.isClosed fun z z₀ hz hz_lim ↦ ?_
  choose uA huA uB huB hsub using fun k ↦ Set.mem_sub.mp (hz k)
  have hB_wk_compact : IsCompact (toWeakSpace ℝ (ControlSpace m) '' setB aLo aHi) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ControlSpace m))
      (isClosed_setB aLo aHi) (convex_setB aLo aHi) (isBounded_setB haLo haHi)
  obtain ⟨_, ⟨uB₀, huB₀, rfl⟩, σ, hσ, huB_wk⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hB_wk_compact
      (fun k ↦ Set.mem_image_of_mem (toWeakSpace ℝ (ControlSpace m)) (huB k))
  have hz_wk : Tendsto (fun k ↦ toWeakSpace ℝ (ControlSpace m) (z (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (ControlSpace m) z₀)) :=
    (((toWeakSpaceCLM ℝ (ControlSpace m)).continuous.tendsto z₀).comp hz_lim).comp
      hσ.tendsto_atTop
  have huA_eq (k : ℕ) : uA (σ k) = z (σ k) + uB (σ k) := by rw [← hsub (σ k), sub_add_cancel]
  have huA_wk : Tendsto (fun k ↦ toWeakSpace ℝ (ControlSpace m) (uA (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (ControlSpace m) (z₀ + uB₀))) := by
    simpa only [huA_eq, map_add, Function.comp_apply] using hz_wk.add huB_wk
  exact Set.mem_sub.mpr ⟨z₀ + uB₀,
    (TauCeti.isWeakSeqClosed_iff.mp (isWeakSeqClosed_setA hA hB φ)) (fun k ↦ huA (σ k)) huA_wk,
    uB₀, huB₀, add_sub_cancel_right z₀ uB₀⟩

private lemma bestApproxObj_le_iff_norm_le {m : ℕ} (uA uB wA wB : ControlSpace m) :
    bestApproxObj uA uB ≤ bestApproxObj wA wB ↔ ‖uA - uB‖ ≤ ‖wA - wB‖ := by
  rw [bestApproxObj_apply, bestApproxObj_apply]
  refine ⟨fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith), fun h ↦ ?_⟩
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- Variational inequality characterization of best approximation pairs. -/
theorem isBestApproxPair_iff_inner_nonneg {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (uA uB : ControlSpace m) :
    IsBestApproxPair A B φ aLo aHi uA uB ↔ uA ∈ setA A B φ ∧ uB ∈ setB aLo aHi ∧
      ∀ wA ∈ setA A B φ, ∀ wB ∈ setB aLo aHi, 0 ≤ inner ℝ (uA - uB) ((wA - wB) - (uA - uB)) := by
  rw [isBestApproxPair_iff]
  refine and_congr_right fun huA ↦ and_congr_right fun huB ↦ ?_
  let K : Set (ControlSpace m) := setA A B φ - setB aLo aHi
  have hvK : uA - uB ∈ K := Set.sub_mem_sub huA huB
  have hnorm_iff : (∀ wA ∈ setA A B φ, ∀ wB ∈ setB aLo aHi,
        bestApproxObj uA uB ≤ bestApproxObj wA wB) ↔
      ‖(0 : ControlSpace m) - (uA - uB)‖ = ⨅ w : K, ‖(0 : ControlSpace m) - w‖ := by
    have : Nonempty K := ⟨⟨uA - uB, hvK⟩⟩
    have hbdd : BddBelow (Set.range fun w : K ↦ ‖(0 : ControlSpace m) - w‖) :=
      ⟨0, fun _ ⟨_, hw⟩ ↦ hw ▸ norm_nonneg _⟩
    refine ⟨fun hmin ↦ le_antisymm (le_ciInf fun ⟨w, hw⟩ ↦ ?_) (ciInf_le hbdd ⟨uA - uB, hvK⟩),
      fun heq wA hwA wB hwB ↦ ?_⟩
    · obtain ⟨wA, hwA, wB, hwB, rfl⟩ := Set.mem_sub.mp hw
      simpa only [zero_sub, norm_neg] using
        (bestApproxObj_le_iff_norm_le uA uB wA wB).mp (hmin wA hwA wB hwB)
    · rw [bestApproxObj_le_iff_norm_le]
      simpa only [zero_sub, norm_neg] using
        (heq ▸ ciInf_le hbdd ⟨wA - wB, Set.sub_mem_sub hwA hwB⟩ :
          ‖(0 : ControlSpace m) - (uA - uB)‖ ≤ ‖(0 : ControlSpace m) - (wA - wB)‖)
  rw [hnorm_iff, norm_eq_iInf_iff_real_inner_le_zero (convex_setA_sub_setB A B φ aLo aHi) hvK]
  refine ⟨fun h wA hwA wB hwB ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw := h (wA - wB) (Set.sub_mem_sub hwA hwB)
    rw [zero_sub, inner_neg_left] at hw; linarith
  · obtain ⟨wA, hwA, wB, hwB, rfl⟩ := Set.mem_sub.mp hw
    have hw' := h wA hwA wB hwB; rw [zero_sub, inner_neg_left]; linarith

/-- Distance-infimum characterization of best approximation pairs over $\mathcal{A} \times
\mathcal{B}$. -/
theorem isBestApproxPair_iff_norm_sub_eq_iInf {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (uA uB : ControlSpace m) :
    IsBestApproxPair A B φ aLo aHi uA uB ↔ uA ∈ setA A B φ ∧ uB ∈ setB aLo aHi ∧
      ‖uA - uB‖ = sInf ((fun p : ControlSpace m × ControlSpace m ↦ ‖p.1 - p.2‖) ''
        (setA A B φ ×ˢ setB aLo aHi)) := by
  rw [isBestApproxPair_iff]
  refine and_congr_right fun huA ↦ and_congr_right fun huB ↦ ?_
  have hmem : ‖uA - uB‖ ∈ (fun p : ControlSpace m × ControlSpace m ↦ ‖p.1 - p.2‖) ''
      (setA A B φ ×ˢ setB aLo aHi) := ⟨(uA, uB), ⟨huA, huB⟩, rfl⟩
  have hbdd : BddBelow ((fun p : ControlSpace m × ControlSpace m ↦ ‖p.1 - p.2‖) ''
      (setA A B φ ×ˢ setB aLo aHi)) := ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩
  refine ⟨fun hmin ↦ le_antisymm ?_ (csInf_le hbdd hmem), fun heq wA hwA wB hwB ↦ ?_⟩
  · refine le_csInf ⟨‖uA - uB‖, hmem⟩ fun _ ⟨⟨wA, wB⟩, ⟨hwA, hwB⟩, hnorm⟩ ↦ ?_
    rw [← hnorm]; exact (bestApproxObj_le_iff_norm_le uA uB wA wB).mp (hmin wA hwA wB hwB)
  · rw [bestApproxObj_le_iff_norm_le, heq]; exact csInf_le hbdd ⟨(wA, wB), ⟨hwA, hwB⟩, rfl⟩

/-- Existence of a best approximation pair for continuous $A, B, \underline{a}, \overline{a}$ on
$[0, 1]$ with $\underline{a} \le \overline{a}$ and nonempty $\mathcal{A}$. -/
theorem exists_isBestApproxPair {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1)) (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1))
    (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, aLo t ≤ aHi t) (hA_ne : (setA A B φ).Nonempty) :
    ∃ uA uB, IsBestApproxPair A B φ aLo aHi uA uB := by
  obtain ⟨v, hvK, hv_eq⟩ := exists_norm_eq_iInf_of_complete_convex
    (hA_ne.sub (nonempty_setB haLo haHi hle))
    (isClosed_setA_sub_setB hA hB haLo haHi).isComplete
    (convex_setA_sub_setB A B φ aLo aHi) (0 : ControlSpace m)
  obtain ⟨uA, huA, uB, huB, rfl⟩ := Set.mem_sub.mp hvK
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero
    (convex_setA_sub_setB A B φ aLo aHi) hvK).mp hv_eq
  refine ⟨uA, uB, (isBestApproxPair_iff_inner_nonneg A B φ aLo aHi uA uB).mpr
    ⟨huA, huB, fun wA hwA wB hwB ↦ ?_⟩⟩
  have hw := hinner (wA - wB) (Set.sub_mem_sub hwA hwB); rw [zero_sub, inner_neg_left] at hw
  linarith

/-- Nonemptiness of the solution set $S_f$ for continuous $A, B, \underline{a}, \overline{a}$ on
$[0, 1]$ with $\underline{a} \le \overline{a}$ and nonempty $\mathcal{A}$. -/
theorem nonempty_solSetPf {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1)) (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1))
    (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, aLo t ≤ aHi t) (hA_ne : (setA A B φ).Nonempty) :
    (solSetPf A B φ aLo aHi).Nonempty := by
  obtain ⟨uA, uB, hBest⟩ := exists_isBestApproxPair hA hB haLo haHi hle hA_ne
  exact ⟨(uA - uB, uB), (isBestApproxPair_iff_mem_solSetPf A B φ aLo aHi uA uB).mp hBest⟩

/-- Uniqueness of the optimal gap vector $v = u_{\mathcal{A}} - u_{\mathcal{B}}$. -/
theorem gap_unique_of_isBestApproxPair {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA₁ uB₁ uA₂ uB₂ : ControlSpace m}
    (h₁ : IsBestApproxPair A B φ aLo aHi uA₁ uB₁) (h₂ : IsBestApproxPair A B φ aLo aHi uA₂ uB₂) :
    gapVector uA₁ uB₁ = gapVector uA₂ uB₂ := by
  obtain ⟨huA₁, huB₁, hvi₁⟩ := (isBestApproxPair_iff_inner_nonneg A B φ aLo aHi uA₁ uB₁).mp h₁
  obtain ⟨huA₂, huB₂, hvi₂⟩ := (isBestApproxPair_iff_inner_nonneg A B φ aLo aHi uA₂ uB₂).mp h₂
  have hd_inner : inner ℝ ((uA₁ - uB₁) - (uA₂ - uB₂)) ((uA₁ - uB₁) - (uA₂ - uB₂)) ≤ 0 := by
    have hcalc : inner ℝ ((uA₁ - uB₁) - (uA₂ - uB₂)) ((uA₁ - uB₁) - (uA₂ - uB₂)) =
        -inner ℝ (uA₁ - uB₁) ((uA₂ - uB₂) - (uA₁ - uB₁)) -
          inner ℝ (uA₂ - uB₂) ((uA₁ - uB₁) - (uA₂ - uB₂)) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    linarith [hvi₁ uA₂ huA₂ uB₂ huB₂, hvi₂ uA₁ huA₁ uB₁ huB₁]
  rw [gapVector_apply, gapVector_apply]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm hd_inner real_inner_self_nonneg))

/-- Uniqueness of the gap coordinate $v$ across all solutions $(v, u_{\mathcal{B}}) \in S_f$. -/
theorem solSetPf_fst_unique {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) :
    ∀ p ∈ solSetPf A B φ aLo aHi, ∀ q ∈ solSetPf A B φ aLo aHi, p.1 = q.1 := fun p hp q hq ↦ by
  have hp' := (isBestApproxPair_iff_mem_solSetPf A B φ aLo aHi (p.1 + p.2) p.2).mpr
    (by simpa [add_sub_cancel_right] using hp)
  have hq' := (isBestApproxPair_iff_mem_solSetPf A B φ aLo aHi (q.1 + q.2) q.2).mpr
    (by simpa [add_sub_cancel_right] using hq)
  simpa only [gapVector_apply, add_sub_cancel_right] using gap_unique_of_isBestApproxPair hp' hq'

/-- For any best approximation pair, the gap vector vanishes iff the problem is feasible. -/
theorem gapVector_eq_zero_iff_isFeasible_of_isBestApproxPair {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)} {aLo aHi : ℝ → Fin m → ℝ}
    {uA uB : ControlSpace m} (hBest : IsBestApproxPair A B φ aLo aHi uA uB) :
    gapVector uA uB = 0 ↔ IsFeasible A B φ aLo aHi := by
  rw [gapVector_apply, isFeasible_iff]
  obtain ⟨huA, huB, hmin⟩ := (isBestApproxPair_iff A B φ aLo aHi uA uB).mp hBest
  refine ⟨fun h0 ↦ ⟨uA, huA, sub_eq_zero.mp h0 ▸ huB⟩, fun ⟨w, hwA, hwB⟩ ↦ ?_⟩
  have hle := (bestApproxObj_le_iff_norm_le uA uB w w).mp (hmin w hwA w hwB)
  rw [sub_self, norm_zero] at hle; exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Concrete non-vacuity witness on the controllable double integrator with boundary states
$x(0) = (0, 1)$, $x(1) = (0, 0)$ and symmetric box $\mathcal{B}_{1/2}$. -/
theorem exists_bestApproxPair_witness :
    ∃ φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ),
      (∀ x₀ x₁ : Fin 2 → ℝ,
        φ (x₀, x₁) = 0 ↔ x₀ = doubleIntegratorX0 ∧ x₁ = doubleIntegratorXf) ∧
      Matrix.IsContinuousControllableOn (fun _ ↦ doubleIntegratorA)
        (fun _ ↦ doubleIntegratorB) 0 1 ∧
      (setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ).Nonempty ∧
      ¬ IsFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ
        (fun _ _ ↦ -(1 / 2)) (fun _ _ ↦ 1 / 2) ∧
      ∃ uA uB, uB ∈ symmBox (1 / 2) ∧
        IsBestApproxPair (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ
          (fun _ _ ↦ -(1 / 2)) (fun _ _ ↦ 1 / 2) uA uB ∧ gapVector uA uB ≠ 0 := by
  let L : (Fin 2 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p k ↦
        if k = 0 then p.1 0 else if k = 1 then p.1 1 else if k = 2 then p.2 0 else p.2 1
      map_add' := fun p q ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c p ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl }
  let φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p ↦ L p - L (doubleIntegratorX0, doubleIntegratorXf), linear := L,
      map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel }
  have hφ_iff : ∀ x₀ x₁ : Fin 2 → ℝ,
      φ (x₀, x₁) = 0 ↔ x₀ = doubleIntegratorX0 ∧ x₁ = doubleIntegratorXf := fun x₀ x₁ ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨hx₀, hx₁⟩ ↦ by subst hx₀ hx₁; exact sub_self _⟩
    have heq := sub_eq_zero.mp h
    exact ⟨funext fun i ↦ by fin_cases i; exacts [congrFun heq 0, congrFun heq 1],
      funext fun i ↦ by fin_cases i; exacts [congrFun heq 2, congrFun heq 3]⟩
  have hctrl := isContinuousControllableOn_doubleIntegrator_unit
  have hA_ne := nonempty_setA_of_isContinuousControllableOn continuous_const continuous_const φ
    hctrl ⟨(doubleIntegratorX0, doubleIntegratorXf), (hφ_iff _ _).mpr ⟨rfl, rfl⟩⟩
  have hInfeas : ¬ IsFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ
      (fun _ _ ↦ -(1 / 2)) (fun _ _ ↦ 1 / 2) := by
    rw [isFeasible_iff]; rintro ⟨u, huA, huB⟩
    obtain ⟨x, hx_ode, hx_bc⟩ := (mem_setA_iff _ _ φ u).mp huA
    obtain ⟨hx0, hx1⟩ := (hφ_iff (stateEndpointPair x).1 (stateEndpointPair x).2).mp hx_bc
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one (x 1)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    have hend0 : TauCeti.W1p.intervalRepresentativeL zero_lt_one (x 1)
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1 := by
      simpa [stateEndpointPair_fst, TauCeti.W1p.intervalTraceL_apply] using congrFun hx0 1
    have hend1 : TauCeti.W1p.intervalRepresentativeL zero_lt_one (x 1)
        ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by
      simpa [stateEndpointPair_snd, TauCeti.W1p.intervalTraceL_apply] using congrFun hx1 1
    rw [hend1, hend0, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hftc
    have hgrad_ge : ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        -(1 / 2 : ℝ) ≤ TauCeti.W1p.gradient (x 1) r := by
      filter_upwards [(solvesStateODE_iff _ _ x u).mp hx_ode,
        (mem_setB_iff _ _ u).mp huB] with r hode hbox
      rw [hode 1, show ((doubleIntegratorA *ᵥ fun j ↦ TauCeti.W1p.value (x j) r) +
          doubleIntegratorB *ᵥ ⇑(u r)) 1 = u r 0 from by simp [Matrix.mulVec, dotProduct]]
      exact (hbox 0).1
    have _ := isFiniteMeasure_unitIoo
    have hint_ge : ∫ _ in Set.Ioo (0 : ℝ) 1, (-(1 / 2 : ℝ)) ≤
        ∫ r in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient (x 1) r :=
      integral_mono_ae (integrable_const _)
        ((Lp.memLp (TauCeti.W1p.gradient (x 1))).integrable one_le_two) hgrad_ge
    rw [show (∫ _ in Set.Ioo (0 : ℝ) 1, (-(1 / 2 : ℝ))) = -(1 / 2 : ℝ) from by simp,
      hftc] at hint_ge; linarith
  obtain ⟨uA, uB, hBest⟩ := exists_isBestApproxPair continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const
    (fun _ _ _ ↦ by norm_num : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun _ (_ : Fin 1) ↦ -(1 / 2 : ℝ)) t ≤ (fun _ (_ : Fin 1) ↦ (1 / 2 : ℝ)) t) hA_ne
  exact ⟨φ, hφ_iff, hctrl, hA_ne, hInfeas, uA, uB,
    symmBox_def (m := 1) (1 / 2) ▸ ((isBestApproxPair_iff _ _ _ _ _ uA uB).mp hBest).2.1, hBest,
    fun h0 ↦ hInfeas ((gapVector_eq_zero_iff_isFeasible_of_isBestApproxPair hBest).mp h0)⟩

private abbrev toEuc (k : ℕ) : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
private lemma projIcc_val {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
private lemma projIcc_comp_continuous {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Continuous fun t : ℝ ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one t) :=
  hf.comp_continuous continuous_projIcc.subtype_val
    fun t ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
private lemma memLp_two_of_continuous {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2
private lemma continuous_matrix_entry {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hM : Continuous M) (i : Fin a) (j : Fin b) : Continuous (fun t ↦ M t i j) :=
  ((continuous_apply j).comp (continuous_apply i :
    Continuous fun N : Matrix (Fin a) (Fin b) ℝ ↦ N i)).comp hM
private lemma continuous_transpose_of_continuous {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hM : Continuous M) : Continuous fun t ↦ (M t)ᵀ :=
  continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_matrix_entry hM i j
private lemma continuous_mulVec_of_continuous {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {v : ℝ → Fin b → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous fun s ↦ M s *ᵥ v s :=
  continuous_pi fun i ↦ by
    change Continuous fun s ↦ ∑ j : Fin b, M s i j * v s j
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_matrix_entry hM i j).mul ((continuous_apply j).comp hv)
private lemma setA_projIcc_eq {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    setA A B φ = setA (fun t ↦ A (Set.projIcc (0 : ℝ) 1 zero_le_one t))
      (fun t ↦ B (Set.projIcc (0 : ℝ) 1 zero_le_one t)) φ := by
  ext u; simp only [mem_setA_iff, solvesStateODE_iff]
  refine exists_congr fun x ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htIoo i
    simpa [projIcc_val (Ioo_subset_Icc_self htIoo)] using ht i
private lemma continuous_stateTransitionMatrix_left_mul {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) (t : ℝ) :
    Continuous fun s ↦ Matrix.stateTransitionMatrix A t s * B s := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hΦ : Continuous fun s ↦ Matrix.stateTransitionMatrix A t s :=
    (Matrix.continuous_stateTransitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  rw [show (fun s ↦ (Matrix.stateTransitionMatrix A t s * B s) i j) =
      fun s ↦ ∑ k : Fin n, Matrix.stateTransitionMatrix A t s i k * B s k j from by
    ext s; simp [Matrix.mul_apply]]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_matrix_entry hΦ i k).mul (continuous_matrix_entry hB k j)
private lemma intervalIntegrable_continuous_mulVec_control {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} (hM : Continuous M) (u : ControlSpace m) :
    IntervalIntegrable (fun s ↦ M s *ᵥ ⇑(u s)) volume 0 1 := by
  have _ := isFiniteMeasure_unitIoo
  have hu : IntervalIntegrable (fun s ↦ u s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((Lp.memLp u).integrable one_le_two)
  rw [show (fun s ↦ M s *ᵥ ⇑(u s)) = ∑ i : Fin n, ∑ j : Fin m,
      fun s ↦ M s i j • Pi.single (M := fun _ : Fin n ↦ ℝ) i (u s j) from by
    ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin n → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap.comp
      (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j)
  have hfij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) i (u s j))
      volume 0 1 := ⟨L.integrable_comp hu.1, L.integrable_comp hu.2⟩
  exact hfij.continuousOn_smul (continuous_matrix_entry hM i j).continuousOn
private lemma hasDerivAt_adjoint_stateTransitionMatrix {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (η : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (Matrix.stateTransitionMatrix A 1 s)ᵀ *ᵥ η)
      (-(A t)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ η)) t := by
  have hΦ := Matrix.hasDerivAt_stateTransitionMatrix_right hA 1 t
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [show (fun s ↦ ((Matrix.stateTransitionMatrix A 1 s)ᵀ *ᵥ η) i) =
      fun s ↦ ∑ j : Fin n, Matrix.stateTransitionMatrix A 1 s j i * η j from by
    ext s; simp [Matrix.mulVec, dotProduct]]
  refine (HasDerivAt.fun_sum fun j _ ↦
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hΦ j) i).mul_const (η j))).congr_deriv ?_
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
private lemma adjoint_duhamel_eq {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : Continuous A) (hB : Continuous B)
    (η : EuclideanSpace ℝ (Fin n)) :
    let D : ControlSpace m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (toEuc n).toContinuousLinearMap.comp (duhamelControlOp hA hB)
    let lmd : ℝ → Fin n → ℝ := fun t ↦ (Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ η.ofLp
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      ((D†) η) t i = ((B t)ᵀ *ᵥ lmd t) i := by
  intro D lmd; have _ := isFiniteMeasure_unitIoo
  have hlmd_cont : Continuous lmd := continuous_mulVec_of_continuous
    (continuous_transpose_of_continuous ((Matrix.continuous_stateTransitionMatrix hA).comp
      (continuous_const.prodMk continuous_id))) continuous_const
  let gFun : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ toEuc m ((B s)ᵀ *ᵥ lmd s)
  have hg_mem : MemLp gFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := memLp_two_of_continuous
    ((toEuc m).continuous.comp (continuous_mulVec_of_continuous
      (continuous_transpose_of_continuous hB) hlmd_cont))
  have h_adj_eq : (D†) η = hg_mem.toLp gFun := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
    let dη : (Fin n → ℝ) →L[ℝ] ℝ := (innerSL ℝ η).comp (toEuc n).toContinuousLinearMap
    have hDu : inner ℝ (D u) η = dη (duhamelTerminalState A B u) := by
      rw [real_inner_comm]
      simp only [dη, D, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        duhamelControlOp_apply, innerSL_apply_apply]
    have hint : IntervalIntegrable
        (fun s ↦ Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(u s))) volume 0 1 := by
      simpa [Matrix.mulVec_mulVec] using intervalIntegrable_continuous_mulVec_control
        (continuous_stateTransitionMatrix_left_mul hA hB 1) u
    rw [hDu, duhamelTerminalState_def, ← dη.intervalIntegral_comp_comm hint,
      intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with s hs; rw [hs]
    simp only [dη, gFun, lmd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ (u s).ofLp)) ⬝ᵥ η.ofLp =
      ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 1 s)ᵀ *ᵥ η.ofLp)) ⬝ᵥ (u s).ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h_adj_eq]
  filter_upwards [hg_mem.coeFn_toLp] with t ht i
  exact congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) ht

/-- **Maximum Principle for Problem~(Pf)**: for continuous $A, B, \underline{a}, \overline{a}$ on
$[0, 1]$ with $\underline{a} \le \overline{a}$ on $[0, 1]$ and any best approximation pair
$(u_{\mathcal{A}}, u_{\mathcal{B}})$, there exists an adjoint solution $\lambda$ on $[0, 1]$ with
$\lambda(t) \neq 0$ when infeasible, $u_{\mathcal{A}} - u_{\mathcal{B}} = -B^\top \lambda$ a.e.,
and a.e. pointwise Hamiltonian minimization over $[\underline{a}_i(t), \overline{a}_i(t)]$. -/
theorem isBestApproxPair_maximumPrinciple {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA uB : ControlSpace m}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, aLo t ≤ aHi t)
    (hBest : IsBestApproxPair A B φ aLo aHi uA uB) :
    ∃ lmd : ℝ → Fin n → ℝ, IsAdjointSolution A lmd ∧
      (¬ IsFeasible A B φ aLo aHi → ∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        uA t i - uB t i = -((B t)ᵀ *ᵥ lmd t) i) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        ∀ w ∈ Set.Icc (aLo t i) (aHi t i),
          ((B t)ᵀ *ᵥ lmd t) i * uB t i ≤ ((B t)ᵀ *ᵥ lmd t) i * w) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        (0 < uA t i - uB t i → uB t i = aHi t i) ∧
          (uA t i - uB t i < 0 → uB t i = aLo t i)) := by
  have _ := isFiniteMeasure_unitIoo
  let A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ A (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  let B' : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ B (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hA' : Continuous A' := projIcc_comp_continuous hA
  have hB' : Continuous B' := projIcc_comp_continuous hB
  have hsetA_eq : setA A B φ = setA A' B' φ := setA_projIcc_eq A B φ
  obtain ⟨huA, huB, hvi⟩ := (isBestApproxPair_iff_inner_nonneg A B φ aLo aHi uA uB).mp hBest
  let D : ControlSpace m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toEuc n).toContinuousLinearMap.comp (duhamelControlOp hA' hB')
  let M₀ : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (toEuc r).toLinearMap.comp
    (φ.linear.comp (LinearMap.id.prod (Matrix.mulVecLin (Matrix.stateTransitionMatrix A' 1 0))))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := LinearMap.range M₀
  let _ : CompleteSpace W := W.isClosed_of_finiteDimensional.completeSpace_coe
  let Q : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)) - W.starProjection
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((toEuc r).toLinearMap.comp (φ.linear.comp ((LinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
      (toEuc n).symm.toLinearMap))).toContinuousLinearMap
  let T : ControlSpace m →L[ℝ] EuclideanSpace ℝ (Fin r) := (Q.comp L₁).comp D
  have hφ_decomp : ∀ (x₀ : Fin n → ℝ) (u : ControlSpace m),
      toEuc r (φ (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀ + duhamelTerminalState A' B' u)) =
        M₀ x₀ + L₁ (D u) + toEuc r (φ 0) := fun x₀ u ↦ by
    have hv := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ))
      (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀ + duhamelTerminalState A' B' u)
    simp only [vadd_eq_add, add_zero] at hv
    have hsp : (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀ + duhamelTerminalState A' B' u) =
        (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀) + (0, duhamelTerminalState A' B' u) := by
      ext <;> simp
    rw [hv, hsp, map_add, map_add, map_add]
    simp only [M₀, L₁, D, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearMap.prod_apply, LinearMap.id_coe, LinearMap.inr_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, duhamelControlOp_apply]; rfl
  obtain ⟨x₀A, hx₀A⟩ := (mem_setA_iff_exists_duhamel hA' hB' φ uA).mp (hsetA_eq ▸ huA)
  have hx₀A_eq : M₀ x₀A + L₁ (D uA) + toEuc r (φ 0) = 0 := by
    rw [← hφ_decomp x₀A uA, hx₀A, map_zero]
  have hker_mem_setA : ∀ z ∈ LinearMap.ker (T : ControlSpace m →ₗ[ℝ] EuclideanSpace ℝ (Fin r)),
      uA + z ∈ setA A B φ := fun z hz ↦ by
    rw [hsetA_eq, mem_setA_iff_exists_duhamel hA' hB' φ (uA + z)]
    obtain ⟨y₀, hy₀⟩ : L₁ (D z) ∈ W :=
      W.starProjection_eq_self_iff.mp (sub_eq_zero.mp (hz : Q (L₁ (D z)) = 0)).symm
    refine ⟨x₀A - y₀, (toEuc r).injective ?_⟩
    rw [map_zero, hφ_decomp, map_sub, map_add, map_add, hy₀,
      show M₀ x₀A - L₁ (D z) + (L₁ (D uA) + L₁ (D z)) + toEuc r (φ 0) =
        M₀ x₀A + L₁ (D uA) + toEuc r (φ 0) from by abel, hx₀A_eq]
  have hv_orth : uA - uB ∈
      (LinearMap.ker (T : ControlSpace m →ₗ[ℝ] EuclideanSpace ℝ (Fin r)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    have h1 := hvi (uA + z) (hker_mem_setA z hz) uB huB
    have h2 := hvi (uA + (-z)) (hker_mem_setA (-z) (Submodule.neg_mem _ hz)) uB huB
    rw [show (uA + z - uB) - (uA - uB) = z from by abel] at h1
    rw [show (uA + (-z) - uB) - (uA - uB) = -z from by abel, inner_neg_right] at h2
    rw [real_inner_comm]; linarith
  obtain ⟨ζ, hζ⟩ : uA - uB ∈
      LinearMap.range (T† : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ControlSpace m) :=
    (ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range T
      (Submodule.isClosed_of_finiteDimensional _)).symm ▸ hv_orth
  let η : EuclideanSpace ℝ (Fin n) := -(((Q.comp L₁)†) ζ)
  have hv_eq_neg_adj : uA - uB = -((D†) η) := by
    have hζ' : (T†) ζ = uA - uB := hζ
    rw [← hζ', show (T†) ζ = (D†) (((Q.comp L₁)†) ζ) from by
      dsimp only [T]; rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]]
    simp only [η, map_neg, neg_neg]
  let lmd : ℝ → Fin n → ℝ := fun t ↦ (Matrix.stateTransitionMatrix A' 1 t)ᵀ *ᵥ η.ofLp
  have hlmd_deriv_all := hasDerivAt_adjoint_stateTransitionMatrix hA' η.ofLp
  have hlmd_cont : Continuous lmd :=
    continuous_iff_continuousAt.mpr fun t ↦ (hlmd_deriv_all t).continuousAt
  have hlmd_sol : IsAdjointSolution A lmd := (isAdjointSolution_iff A lmd).mpr
    ⟨hlmd_cont.continuousOn, fun t ht ↦ by
      simpa only [show A' t = A t from by simp [A', projIcc_val ht]] using
        (hlmd_deriv_all t).hasDerivWithinAt⟩
  have hlmd_ne : ¬ IsFeasible A B φ aLo aHi → ∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0 := by
    intro hInfeas t _ hlmdt
    have hinv : (Matrix.stateTransitionMatrix A' t 1)ᵀ *
        (Matrix.stateTransitionMatrix A' 1 t)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.stateTransitionMatrix_mul_swap hA' 1 t,
        Matrix.transpose_one]
    have hη_zero : η.ofLp = 0 := by
      simpa only [lmd, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] using
        congrArg (fun v ↦ (Matrix.stateTransitionMatrix A' t 1)ᵀ *ᵥ v) hlmdt
    have hη0 : η = 0 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).injective hη_zero
    exact hInfeas ((gapVector_eq_zero_iff_isFeasible_of_isBestApproxPair hBest).mp
      (by rw [gapVector_apply, hv_eq_neg_adj, hη0, map_zero, neg_zero]))
  have hv_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      uA t i - uB t i = -((B t)ᵀ *ᵥ lmd t) i := by
    filter_upwards [Lp.coeFn_sub uA uB, Lp.coeFn_neg ((D†) η),
      adjoint_duhamel_eq hA' hB' η, ae_restrict_mem measurableSet_Ioo]
      with t hsub hneg hadj htIoo i
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hsub
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hneg
    rw [Pi.sub_apply, PiLp.sub_apply] at h1; rw [Pi.neg_apply, PiLp.neg_apply] at h2
    rw [← h1, hv_eq_neg_adj, h2, hadj i,
      show B' t = B t from by simp [B', projIcc_val (Ioo_subset_Icc_self htIoo)]]
  let cFun : ℝ → Fin m → ℝ := fun t ↦ (B' t)ᵀ *ᵥ lmd t
  have hc_cont :=
    continuous_mulVec_of_continuous (continuous_transpose_of_continuous hB') hlmd_cont
  let aLo' : ℝ → Fin m → ℝ := fun t ↦ aLo (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  let aHi' : ℝ → Fin m → ℝ := fun t ↦ aHi (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have haLo' : Continuous aLo' := projIcc_comp_continuous haLo
  have haHi' : Continuous aHi' := projIcc_comp_continuous haHi
  let wStarVec : ℝ → Fin m → ℝ := fun t i ↦ if 0 ≤ cFun t i then aLo' t i else aHi' t i
  let wStarFun : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ toEuc m (wStarVec t)
  have hwStar_meas : Measurable wStarFun :=
    (toEuc m).continuous.measurable.comp <| measurable_pi_iff.mpr fun i ↦ Measurable.ite
      (isClosed_Ici.measurableSet.preimage ((continuous_apply i).comp hc_cont).measurable)
      ((continuous_apply i).comp haLo').measurable ((continuous_apply i).comp haHi').measurable
  have hwStar_mem : MemLp wStarFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ((memLp_two_of_continuous ((toEuc m).continuous.comp haLo')).norm.add
      (memLp_two_of_continuous ((toEuc m).continuous.comp haHi')).norm).mono'
      hwStar_meas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hsum : ‖wStarFun t‖ ^ 2 ≤ ‖toEuc m (aLo' t)‖ ^ 2 + ‖toEuc m (aHi' t)‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖wStarVec t i‖ ^ 2 ≤ ‖aLo' t i‖ ^ 2 + ‖aHi' t i‖ ^ 2
      dsimp only [wStarVec]; split_ifs <;> nlinarith [sq_nonneg ‖aLo' t i‖, sq_nonneg ‖aHi' t i‖]
    simpa [Pi.add_apply] using (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      (by nlinarith [norm_nonneg (toEuc m (aLo' t)), norm_nonneg (toEuc m (aHi' t))] :
        ‖wStarFun t‖ ^ 2 ≤ (‖toEuc m (aLo' t)‖ + ‖toEuc m (aHi' t)‖) ^ 2)
  let wStar : ControlSpace m := hwStar_mem.toLp wStarFun
  have hwStar_in_B : wStar ∈ setB aLo aHi := by
    rw [mem_setB_iff]
    filter_upwards [hwStar_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htIoo i
    have hti := hle t (Ioo_subset_Icc_self htIoo) i
    rw [congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) ht]
    change aLo t i ≤ wStarVec t i ∧ wStarVec t i ≤ aHi t i
    dsimp only [wStarVec, aLo', aHi']; rw [projIcc_val (Ioo_subset_Icc_self htIoo)]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hwStar_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m, ∀ w ∈ Set.Icc (aLo t i) (aHi t i),
      cFun t i * wStarVec t i ≤ cFun t i * w := fun t ht i w hw ↦ by
    dsimp only [wStarVec, aLo', aHi']; rw [projIcc_val ht]; split_ifs with hc
    · exact mul_le_mul_of_nonneg_left hw.1 hc
    · push Not at hc; exact mul_le_mul_of_nonpos_left hw.2 hc.le
  have hvi_B := hvi uA huA wStar hwStar_in_B
  rw [show (uA - wStar) - (uA - uB) = uB - wStar from by abel, hv_eq_neg_adj, inner_neg_left,
    MeasureTheory.L2.inner_def] at hvi_B
  have hae_integrand : (fun t ↦ inner ℝ (((D†) η) t) ((uB - wStar) t)) =ᵐ[volume.restrict
      (Set.Ioo (0 : ℝ) 1)] fun t ↦ ∑ i : Fin m, cFun t i * (uB t i - wStarVec t i) := by
    filter_upwards [adjoint_duhamel_eq hA' hB' η, Lp.coeFn_sub uB wStar,
      hwStar_mem.coeFn_toLp] with t hadj hsub hw
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub_i := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hsub
    rw [Pi.sub_apply, PiLp.sub_apply] at hsub_i
    rw [hsub_i, congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hw, mul_comm, hadj i]; rfl
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ inner ℝ (((D†) η) t) ((uB - wStar) t) := by
    filter_upwards [hae_integrand, (mem_setB_iff aLo aHi uB).mp huB,
      ae_restrict_mem measurableSet_Ioo] with t heq huBt htIoo
    rw [heq]; exact Finset.sum_nonneg fun i _ ↦ by
      linarith [hwStar_min t (Ioo_subset_Icc_self htIoo) i (uB t i) (huBt i)]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg
    (MeasureTheory.L2.integrable_inner ((D†) η) (uB - wStar))).mp
    (le_antisymm (by linarith) (integral_nonneg_of_ae hae_nonneg))
  have huB_min_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      ∀ w ∈ Set.Icc (aLo t i) (aHi t i),
        ((B t)ᵀ *ᵥ lmd t) i * uB t i ≤ ((B t)ᵀ *ᵥ lmd t) i * w := by
    filter_upwards [hae_zero, hae_integrand, (mem_setB_iff aLo aHi uB).mp huB,
      ae_restrict_mem measurableSet_Ioo] with t hzero heq huBt htIoo i w hw
    have htIcc := Ioo_subset_Icc_self htIoo
    have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ cFun t j * (uB t j - wStarVec t j) := fun j _ ↦ by
      linarith [hwStar_min t htIcc j (uB t j) (huBt j)]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp
      (heq.symm.trans hzero) i (Finset.mem_univ i)
    rw [show ((B t)ᵀ *ᵥ lmd t) i = cFun t i from by simp [cFun, B', projIcc_val htIcc],
      show cFun t i * uB t i = cFun t i * wStarVec t i from by linarith]
    exact hwStar_min t htIcc i w hw
  refine ⟨lmd, hlmd_sol, hlmd_ne, hv_ae, huB_min_ae, ?_⟩
  filter_upwards [hv_ae, huB_min_ae, (mem_setB_iff aLo aHi uB).mp huB,
    ae_restrict_mem measurableSet_Ioo] with t hv hmin huBt htIoo i
  have hti := hle t (Ioo_subset_Icc_self htIoo) i
  refine ⟨fun hpos ↦ le_antisymm (huBt i).2 ?_, fun hneg ↦ le_antisymm ?_ (huBt i).1⟩
  · have hc_neg : ((B t)ᵀ *ᵥ lmd t) i < 0 := by linarith [hv i]
    nlinarith [hmin i (aHi t i) ⟨hti, le_rfl⟩]
  · have hc_pos : 0 < ((B t)ᵀ *ᵥ lmd t) i := by linarith [hv i]
    nlinarith [hmin i (aLo t i) ⟨le_rfl, hti⟩]

/-- Specialized Maximum Principle for infeasible problems, yielding $\lambda(t) \neq 0$ on
$[0, 1]$. -/
theorem infeasible_bestApprox_maximumPrinciple {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA uB : ControlSpace m}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, aLo t ≤ aHi t) (hInfeas : ¬ IsFeasible A B φ aLo aHi)
    (hBest : IsBestApproxPair A B φ aLo aHi uA uB) :
    ∃ lmd : ℝ → Fin n → ℝ, IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        uA t i - uB t i = -((B t)ᵀ *ᵥ lmd t) i) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        ∀ w ∈ Set.Icc (aLo t i) (aHi t i),
          ((B t)ᵀ *ᵥ lmd t) i * uB t i ≤ ((B t)ᵀ *ᵥ lmd t) i * w) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        (0 < uA t i - uB t i → uB t i = aHi t i) ∧
          (uA t i - uB t i < 0 → uB t i = aLo t i)) := by
  obtain ⟨lmd, h1, h2, h3, h4, h5⟩ := isBestApproxPair_maximumPrinciple hA hB haLo haHi hle hBest
  exact ⟨lmd, h1, h2 hInfeas, h3, h4, h5⟩

private lemma le_of_mem_setB {m : ℕ} {aLo aHi : ℝ → Fin m → ℝ} {uB : ControlSpace m}
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (huB : uB ∈ setB aLo aHi) : ∀ t ∈ Set.Icc (0 : ℝ) 1, aLo t ≤ aHi t := by
  intro t ht i
  let g : ℝ → ℝ := fun s ↦
    aHi (Set.projIcc (0 : ℝ) 1 zero_le_one s) i - aLo (Set.projIcc (0 : ℝ) 1 zero_le_one s) i
  have hg_cont : Continuous g :=
    (projIcc_comp_continuous (f := fun s ↦ aHi s i)
      ((continuous_apply i).comp_continuousOn haHi)).sub
      (projIcc_comp_continuous (f := fun s ↦ aLo s i)
        ((continuous_apply i).comp_continuousOn haLo))
  have hg_Ioo : Set.Ioo (0 : ℝ) 1 ⊆ {s : ℝ | 0 ≤ g s} := fun s hs ↦ by
    change 0 ≤ g s; by_contra hneg; push Not at hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hg_cont.continuousAt.eventually (Iio_mem_nhds hneg)).and (Ioo_mem_nhds hs.1 hs.2))
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp ((mem_setB_iff aLo aHi uB).mp huB)
    have hzero_set : volume (Set.Ioo (s - δ) (s + δ)) = 0 := by
      refine measure_mono_null (fun r hr ↦ ?_) (ae_iff.mp hae)
      obtain ⟨hgr, hrIoo⟩ := @hball r
        (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      have hgr' : aHi r i - aLo r i < 0 := by
        simpa [g, projIcc_val (Ioo_subset_Icc_self hrIoo)] using hgr
      simp only [Set.mem_ofPred_eq, not_imp, not_forall]
      exact ⟨hrIoo, i, fun h ↦ by linarith [h.1, h.2]⟩
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < s + δ - (s - δ))).ne'
      (Real.volume_Ioo ▸ hzero_set)
  have hgt : 0 ≤ g t :=
    (closure_Ioo (zero_ne_one' ℝ) ▸ closure_minimal hg_Ioo (isClosed_Ici.preimage hg_cont)) ht
  linarith [show 0 ≤ aHi t i - aLo t i from by simpa [g, projIcc_val ht] using hgt]
private lemma isAdjointSolution_eq_stateTransitionMatrix_transpose {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {lmd : ℝ → Fin n → ℝ}
    (hA : Continuous A) (hlmd : IsAdjointSolution A lmd) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t = (Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ lmd 1 := by
  obtain ⟨_, hlmd_deriv⟩ := (isAdjointSolution_iff A lmd).mp hlmd
  let f : ℝ → Fin n → ℝ := fun s ↦ (Matrix.stateTransitionMatrix A s 1)ᵀ *ᵥ lmd s
  have hf_deriv0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Icc (0 : ℝ) 1) s :=
    fun s hs ↦ by
      have hΦ_s := (Matrix.hasDerivAt_stateTransitionMatrix_left hA s 1).hasDerivWithinAt
        (s := Set.Icc (0 : ℝ) 1)
      refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
      rw [show (fun τ ↦ f τ j) =
          fun τ ↦ ∑ k : Fin n, Matrix.stateTransitionMatrix A τ 1 k j * lmd τ k from by
        ext τ; simp [f, Matrix.mulVec, dotProduct]]
      refine (HasDerivWithinAt.fun_sum fun k _ ↦
        ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hΦ_s k) j).mul
          (hasDerivWithinAt_pi.mp (hlmd_deriv s hs) k))).congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_mul, Finset.mul_sum, Pi.zero_apply]
      have hswap : (∑ x : Fin n, ∑ y : Fin n,
            A s x y * Matrix.stateTransitionMatrix A s 1 y j * lmd s x) =
          ∑ x : Fin n, ∑ y : Fin n,
            Matrix.stateTransitionMatrix A s 1 x j * (A s y x * lmd s y) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          by ring
      rw [hswap, add_neg_cancel]
  intro t ht
  have hft : f t = f 1 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf_deriv0 s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hf_deriv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      ext; simp) ht (Set.right_mem_Icc.mpr zero_le_one)
  rw [show f 1 = lmd 1 from by simp [f, Matrix.stateTransitionMatrix_self hA 1]] at hft
  have hinv : (Matrix.stateTransitionMatrix A 1 t)ᵀ * (Matrix.stateTransitionMatrix A t 1)ᵀ = 1 :=
    by rw [← Matrix.transpose_mul, Matrix.stateTransitionMatrix_mul_swap hA t 1,
      Matrix.transpose_one]
  simpa only [f, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using
    congrArg (fun v ↦ (Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ v) hft
private lemma isComponentControllableOn_projIcc {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {i : Fin m}
    {t' t'' : ℝ} (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1)) (ht0 : 0 ≤ t') (ht : t' < t'') (ht1 : t'' ≤ 1)
    (hctrl : IsComponentControllableOn A B i t' t'') :
    IsComponentControllableOn (fun t ↦ A (Set.projIcc (0 : ℝ) 1 zero_le_one t))
      (fun t ↦ B (Set.projIcc (0 : ℝ) 1 zero_le_one t)) i t' t'' := by
  let A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ A (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  let B' : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ B (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  let B₁' : ℝ → Matrix (Fin n) (Fin 1) ℝ := fun t ↦ Matrix.replicateCol (Fin 1) (inputCol B' i t)
  have hA' : Continuous A' := projIcc_comp_continuous hA
  have hB' : Continuous B' := projIcc_comp_continuous hB
  have hB₁' : Continuous B₁' := continuous_pi fun k ↦ continuous_pi fun _ ↦ by
    simpa only [B₁', Matrix.replicateCol_apply, inputCol_apply] using
      continuous_matrix_entry hB' k i
  rw [isComponentControllableOn_iff] at hctrl ⊢
  intro x₀; obtain ⟨u, x, hu_cont, hxt', hxt'', hx_deriv⟩ := hctrl x₀
  have hf'_cont := continuous_mulVec_of_continuous hB₁' hu_cont
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
  have hx_deriv_on : ∀ s ∈ Set.Icc t' t'', HasDerivAt x (A' s *ᵥ x s + B₁' s *ᵥ u s) s :=
    fun s hs ↦ by
      have hp := projIcc_val ⟨ht0.trans hs.1, hs.2.trans ht1⟩
      simpa only [show A' s = A s from by simp [A', hp],
        show B₁' s = Matrix.replicateCol (Fin 1) (inputCol B i s) from by
          ext k l; simp [B₁', B', inputCol_apply, hp]] using hx_deriv s
  have hx_ac := hx_cont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    Set.countable_empty (fun s hs ↦ hx_deriv_on s (Ioo_subset_Icc_self
      (by simpa only [Set.sdiff_empty, uIoo, min_eq_left ht.le, max_eq_right ht.le] using hs)))
    (((continuous_mulVec_of_continuous hA' hx_cont).add hf'_cont).intervalIntegrable t' t'')
  have hduhamel := Matrix.eq_stateTransitionMatrix_of_ae_hasDerivAt hA' ht.le
    (hf'_cont.intervalIntegrable t' t'') hx_ac
    (Eventually.of_forall fun s hs ↦ hx_deriv_on s (Ioo_subset_Icc_self hs))
    t'' (Set.right_mem_Icc.mpr ht.le)
  refine ⟨u, fun τ ↦ Matrix.stateTransitionMatrix A' τ t' *ᵥ x₀ +
      ∫ s in t'..τ, Matrix.stateTransitionMatrix A' τ s *ᵥ (B₁' s *ᵥ u s), hu_cont,
    by simp [Matrix.stateTransitionMatrix_self hA' t'], ?_,
    fun τ ↦ Matrix.hasDerivAt_stateTransitionMatrix_mulVec_add_integral hA' hf'_cont t' x₀ τ⟩
  dsimp only; rw [← hxt', ← hduhamel, hxt'']

/-- **Singular-arc exclusion**: under continuous $A, B$, continuous bounds $\underline{a},
\overline{a}$ on $[0, 1]$, infeasibility, and subinterval component-wise controllability with
respect to $u_i$, no nontrivial open subinterval $(t', t'') \subseteq [0, 1]$ has
$-(B(t)^\top \lambda(t))_i \equiv 0$, and $u_{\mathcal{B},i}$ takes its upper or lower bound a.e.
where $-(B(t)^\top \lambda(t))_i \neq 0$. -/
theorem bestApprox_no_singular_arc_of_isComponentControllableOn {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA uB : ControlSpace m} {i : Fin m}
    (hA : Continuous A) (hB : Continuous B)
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hInfeas : ¬ IsFeasible A B φ aLo aHi) (hBest : IsBestApproxPair A B φ aLo aHi uA uB)
    (hCtrl : ∀ t' t'', 0 ≤ t' → t' < t'' → t'' ≤ 1 → IsComponentControllableOn A B i t' t'') :
    ∃ lmd : ℝ → Fin n → ℝ, IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ j : Fin m,
        gapVector uA uB t j = -((B t)ᵀ *ᵥ lmd t) j) ∧
      (∀ t' t'', 0 ≤ t' → t' < t'' → t'' ≤ 1 →
        ¬ ∀ t ∈ Set.Ioo t' t'', -((B t)ᵀ *ᵥ lmd t) i = 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        -((B t)ᵀ *ᵥ lmd t) i ≠ 0 →
          uB t i = if 0 ≤ gapVector uA uB t i then aHi t i else aLo t i) := by
  have hle := le_of_mem_setB haLo haHi ((isBestApproxPair_iff A B φ aLo aHi uA uB).mp hBest).2.1
  obtain ⟨lmd, hlmd_sol, hlmd_ne, hv_ae, _, huB_cases⟩ :=
    infeasible_bestApprox_maximumPrinciple hA.continuousOn hB.continuousOn haLo haHi hle
      hInfeas hBest
  have hlmd_eq := isAdjointSolution_eq_stateTransitionMatrix_transpose hA hlmd_sol
  have hgap_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ j : Fin m,
      gapVector uA uB t j = -((B t)ᵀ *ᵥ lmd t) j := by
    filter_upwards [Lp.coeFn_sub uA uB, hv_ae] with t hsub hvt j
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) hsub
    rw [Pi.sub_apply, PiLp.sub_apply] at hj; rw [gapVector_apply, hj, hvt j]
  have hno_sing : ∀ t' t'', 0 ≤ t' → t' < t'' → t'' ≤ 1 →
      ¬ ∀ t ∈ Set.Ioo t' t'', -((B t)ᵀ *ᵥ lmd t) i = 0 := fun t' t'' ht0 ht ht1 hzero ↦ by
    have hb_cont : Continuous (inputCol B i) := continuous_pi fun k ↦ by
      simpa only [inputCol_apply] using continuous_matrix_entry hB k i
    have hall0 := Matrix.eq_zero_of_dotProduct_adjoint_eq_zero_on hA hb_cont
      (hasDerivAt_adjoint_stateTransitionMatrix hA (lmd 1)) ht
      ((isComponentControllableOn_iff A B i t' t'').mp (hCtrl t' t'' ht0 ht ht1))
      (fun t htIoo ↦ by
        rw [← hlmd_eq t ⟨ht0.trans htIoo.1.le, htIoo.2.le.trans ht1⟩, dotProduct_inputCol]
        linarith [hzero t htIoo])
    exact hlmd_ne 1 (Set.right_mem_Icc.mpr zero_le_one)
      ((hlmd_eq 1 (Set.right_mem_Icc.mpr zero_le_one)).symm ▸ hall0 1)
  have hbang_off : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      -((B t)ᵀ *ᵥ lmd t) i ≠ 0 →
        uB t i = if 0 ≤ gapVector uA uB t i then aHi t i else aLo t i := by
    filter_upwards [hgap_ae, hv_ae, huB_cases] with t hg hv hc hne
    have hdiff_ne : uA t i - uB t i ≠ 0 := by rw [hv i]; exact hne
    rw [show gapVector uA uB t i = uA t i - uB t i from by rw [hg i, hv i]]
    split_ifs with hnonneg
    · exact (hc i).1 (lt_of_le_of_ne hnonneg hdiff_ne.symm)
    · push Not at hnonneg; exact (hc i).2 hnonneg
  exact ⟨lmd, hlmd_sol, hlmd_ne, hgap_ae, hno_sing, hbang_off⟩

private lemma analyticAt_matrix_entry {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ} {t₀ : ℝ}
    (hM : AnalyticAt ℝ M t₀) (j : Fin a) (k : Fin b) : AnalyticAt ℝ (fun t ↦ M t j k) t₀ :=
  (({ toFun := fun N : Matrix (Fin a) (Fin b) ℝ ↦ N j k, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } : Matrix (Fin a) (Fin b) ℝ →ₗ[ℝ] ℝ)
    |>.toContinuousLinearMap.analyticAt (M t₀)).comp hM
private lemma finite_zeros_switching_of_analytic {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {lmd : ℝ → Fin n → ℝ} {i : Fin m}
    (hA : AnalyticOnNhd ℝ A (Set.Icc (0 : ℝ) 1)) (hB : AnalyticOnNhd ℝ B (Set.Icc (0 : ℝ) 1))
    (hlmd : IsAdjointSolution A lmd)
    (hnot_all0 : ¬ ∀ t ∈ Set.Ioo (0 : ℝ) 1, -((B t)ᵀ *ᵥ lmd t) i = 0) :
    ({t ∈ Set.Icc (0 : ℝ) 1 | -((B t)ᵀ *ᵥ lmd t) i = 0}).Finite := by
  obtain ⟨hlmd_cont, hlmd_deriv⟩ := (isAdjointSolution_iff A lmd).mp hlmd
  let P : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p ↦ (1, -(A p.1)ᵀ *ᵥ p.2)
  let Z : ℝ → ℝ × (Fin n → ℝ) := fun t ↦ (t, lmd t)
  have hP_an : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ P (Z t) := fun t ht ↦ by
    let inrCLM := ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)
    let fstCLM := ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)
    let sndCLM := ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)
    have hvec_an : AnalyticAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ -(A p.1)ᵀ *ᵥ p.2) (Z t) := by
      rw [show (fun p : ℝ × (Fin n → ℝ) ↦ -(A p.1)ᵀ *ᵥ p.2) =
          ∑ j : Fin n, ∑ k : Fin n, fun p : ℝ × (Fin n → ℝ) ↦
            Pi.single (M := fun _ : Fin n ↦ ℝ) j (-(A p.1 k j) * p.2 k) from by
        ext p j; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]]
      refine (Finset.univ : Finset (Fin n)).analyticAt_sum fun j _ ↦
        (Finset.univ : Finset (Fin n)).analyticAt_sum fun k _ ↦ ?_
      let sj := (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) j).toContinuousLinearMap
      let pk := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
      have hAkj : AnalyticAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ A p.1 k j) (Z t) := by
        change AnalyticAt ℝ ((fun τ ↦ A τ k j) ∘ fstCLM) (Z t)
        exact (analyticAt_matrix_entry (hA t ht) k j).comp (fstCLM.analyticAt (Z t))
      exact (sj.analyticAt _).comp (hAkj.neg.mul ((pk.comp sndCLM).analyticAt (Z t)))
    rw [show P = fun p ↦ ((1 : ℝ), (0 : Fin n → ℝ)) + inrCLM (-(A p.1)ᵀ *ᵥ p.2) from by
      ext p l <;> simp [P, inrCLM]]
    exact analyticAt_const.add ((inrCLM.analyticAt _).comp hvec_an)
  obtain ⟨ε, _, Z_ext, hZ_ext_an, hZ_ext_eq, _⟩ :=
    ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc zero_lt_one
      (continuousOn_id.prodMk hlmd_cont)
      (fun t ht ↦ (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).prodMk (hlmd_deriv t ht)) hP_an
  let sndCLM := ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)
  have hlmdExt_an : AnalyticOnNhd ℝ (fun t ↦ (Z_ext t).2) (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (sndCLM.analyticAt _).comp (hZ_ext_an t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hlmdExt_eq : EqOn (fun t ↦ (Z_ext t).2) lmd (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    congrArg Prod.snd (hZ_ext_eq ht)
  let sw : ℝ → ℝ := fun t ↦ -((B t)ᵀ *ᵥ (Z_ext t).2) i
  have hsw_an : AnalyticOnNhd ℝ sw (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
    rw [show sw = fun s ↦ -(∑ k : Fin n, B s k i * (Z_ext s).2 k) from by
      ext s; simp [sw, Matrix.mulVec, dotProduct]]
    refine AnalyticAt.neg ?_
    rw [show (fun s ↦ ∑ k : Fin n, B s k i * (Z_ext s).2 k) =
        ∑ k : Fin n, fun s ↦ B s k i * (Z_ext s).2 k from by ext s; simp]
    refine (Finset.univ : Finset (Fin n)).analyticAt_sum fun k _ ↦ ?_
    let pk := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
    exact (analyticAt_matrix_entry (hB t ht) k i).mul ((pk.analyticAt _).comp (hlmdExt_an t ht))
  rcases hsw_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with
      hzero | hcod
  · exact False.elim (hnot_all0 fun t htIoo ↦ by
      dsimp only [sw] at hzero
      rw [← hlmdExt_eq (Ioo_subset_Icc_self htIoo)]; exact hzero (Ioo_subset_Icc_self htIoo))
  · refine (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hcod).subset
      fun t ⟨htIcc, ht0⟩ ↦ ⟨htIcc, ?_⟩
    simp only [Set.mem_ofPred_eq, not_not, sw, hlmdExt_eq htIcc]; exact ht0
private lemma ae_Ioo_ne_of_finite_Icc {f : ℝ → ℝ}
    (hfin : ({t ∈ Set.Icc (0 : ℝ) 1 | f t = 0}).Finite) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), f t ≠ 0 := by
  have hnot_vol : ∀ᵐ t ∂volume, t ∉ {s ∈ Set.Icc (0 : ℝ) 1 | f s = 0} := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hfin.measure_zero volume
  filter_upwards [ae_restrict_of_ae hnot_vol, ae_restrict_mem measurableSet_Ioo]
    with t ht_not htIoo h0
  exact ht_not ⟨Ioo_subset_Icc_self htIoo, h0⟩

/-- **Bang-bang characterization of $u_{\mathcal{B},i}$ under real-analyticity**: when $A$ and $B$
are real-analytic on a neighborhood of $[0, 1]$, the switching function has finitely many zeros in
$[0, 1]$ and $u_{\mathcal{B},i}$ equals $\overline{a}_i$ or $\underline{a}_i$ a.e. according to the
sign of the gap vector. -/
theorem bestApprox_bangBang_ae_of_analytic {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA uB : ControlSpace m} {i : Fin m}
    (hA : AnalyticOnNhd ℝ A (Set.Icc (0 : ℝ) 1)) (hB : AnalyticOnNhd ℝ B (Set.Icc (0 : ℝ) 1))
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hInfeas : ¬ IsFeasible A B φ aLo aHi) (hBest : IsBestApproxPair A B φ aLo aHi uA uB)
    (hCtrl : ∀ t' t'', 0 ≤ t' → t' < t'' → t'' ≤ 1 → IsComponentControllableOn A B i t' t'') :
    ∃ lmd : ℝ → Fin n → ℝ, IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ j : Fin m,
        gapVector uA uB t j = -((B t)ᵀ *ᵥ lmd t) j) ∧
      ({t ∈ Set.Icc (0 : ℝ) 1 | -((B t)ᵀ *ᵥ lmd t) i = 0}).Finite ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        uB t i = if 0 ≤ gapVector uA uB t i then aHi t i else aLo t i) := by
  have hsetA_eq := setA_projIcc_eq A B φ
  obtain ⟨lmd, hlmd_sol', hlmd_ne, hgap_ae', hno_sing', hbang_off'⟩ :=
    bestApprox_no_singular_arc_of_isComponentControllableOn
      (projIcc_comp_continuous hA.continuousOn) (projIcc_comp_continuous hB.continuousOn)
      haLo haHi (by rwa [isFeasible_iff, ← hsetA_eq, ← isFeasible_iff])
      (by rwa [isBestApproxPair_iff, ← hsetA_eq, ← isBestApproxPair_iff])
      (fun t' t'' ht0 ht ht1 ↦ isComponentControllableOn_projIcc hA.continuousOn hB.continuousOn
        ht0 ht ht1 (hCtrl t' t'' ht0 ht ht1))
  have hlmd_sol : IsAdjointSolution A lmd := by
    rw [isAdjointSolution_iff] at hlmd_sol' ⊢
    exact ⟨hlmd_sol'.1, fun t ht ↦ by simpa only [projIcc_val ht] using hlmd_sol'.2 t ht⟩
  have hZ_fin := finite_zeros_switching_of_analytic (i := i) hA hB hlmd_sol fun h0 ↦
    hno_sing' 0 1 le_rfl zero_lt_one le_rfl fun t htIoo ↦ by
      simpa only [projIcc_val (Ioo_subset_Icc_self htIoo)] using h0 t htIoo
  refine ⟨lmd, hlmd_sol, hlmd_ne, ?_, hZ_fin, ?_⟩
  · filter_upwards [hgap_ae', ae_restrict_mem measurableSet_Ioo] with t hg htIoo j
    simpa only [projIcc_val (Ioo_subset_Icc_self htIoo)] using hg j
  · filter_upwards [hbang_off', ae_Ioo_ne_of_finite_Icc hZ_fin, ae_restrict_mem measurableSet_Ioo]
      with t hb hne htIoo
    exact hb (by simpa only [projIcc_val (Ioo_subset_Icc_self htIoo)] using hne)

/-- **Time-invariant bang-bang law** for $u_{\mathcal{B},i}$ under single-column Kalman
controllability. -/
theorem bestApprox_bangBang_ae_lti {n m r : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA uB : ControlSpace m} {i : Fin m}
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hInfeas : ¬ IsFeasible (fun _ ↦ A₀) (fun _ ↦ B₀) φ aLo aHi)
    (hBest : IsBestApproxPair (fun _ ↦ A₀) (fun _ ↦ B₀) φ aLo aHi uA uB)
    (hCtrl : Matrix.IsControllable A₀ (Matrix.replicateCol (Fin 1) (fun k ↦ B₀ k i))) :
    ∃ lmd : ℝ → Fin n → ℝ,
      IsAdjointSolution (fun _ ↦ A₀) lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ j : Fin m,
        gapVector uA uB t j = -(B₀ᵀ *ᵥ lmd t) j) ∧
      ({t ∈ Set.Icc (0 : ℝ) 1 | -(B₀ᵀ *ᵥ lmd t) i = 0}).Finite ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        uB t i = if 0 ≤ gapVector uA uB t i then aHi t i else aLo t i) := by
  obtain ⟨lmd, hlmd_sol, hlmd_ne, hgap_ae, _, hbang_off⟩ :=
    bestApprox_no_singular_arc_of_isComponentControllableOn continuous_const continuous_const
      haLo haHi hInfeas hBest fun _ _ _ ht _ ↦ by
        rw [isComponentControllableOn_iff, show
          (fun t : ℝ ↦ Matrix.replicateCol (Fin 1) (inputCol (fun _ ↦ B₀) i t)) =
            fun _ ↦ Matrix.replicateCol (Fin 1) (fun k ↦ B₀ k i) from by
            ext t k l; simp [inputCol_apply]]
        exact (Matrix.isContinuousControllableOn_const_iff ht).mpr hCtrl
  have hlmd_eq := isAdjointSolution_eq_stateTransitionMatrix_transpose continuous_const hlmd_sol
  have hfin_exp := Dynamics.finite_zeros_adjoint_switching_of_isControllable hCtrl
    (hlmd_ne 1 (Set.right_mem_Icc.mpr zero_le_one)) 0 1
  have hZ_fin : ({t ∈ Set.Icc (0 : ℝ) 1 | -(B₀ᵀ *ᵥ lmd t) i = 0}).Finite :=
    hfin_exp.subset fun t ⟨htIcc, ht0⟩ ↦ ⟨htIcc, by
      have hlmdt : lmd t = NormedSpace.exp ((1 - t) • A₀ᵀ) *ᵥ lmd 1 := by
        rw [hlmd_eq t htIcc, Matrix.stateTransitionMatrix_const, ← Matrix.exp_transpose,
          Matrix.transpose_smul]
      ext j; rw [Pi.zero_apply, Subsingleton.elim j 0]
      have hval : ((Matrix.replicateCol (Fin 1) (fun k ↦ B₀ k i))ᵀ *ᵥ
          (NormedSpace.exp ((1 - t) • A₀ᵀ) *ᵥ lmd 1)) 0 = (B₀ᵀ *ᵥ lmd t) i := by
        rw [← hlmdt]; simp [Matrix.mulVec, dotProduct]
      linarith [hval, ht0]⟩
  refine ⟨lmd, hlmd_sol, hlmd_ne, hgap_ae, hZ_fin, ?_⟩
  filter_upwards [hbang_off, ae_Ioo_ne_of_finite_Icc hZ_fin] with t hb hne; exact hb hne

/-- **Best approximation control formula in $\mathcal{A}$**: expresses $u_{\mathcal{A},i} =
u_{\mathcal{B},i} + v_i$ in terms of the box bounds and gap vector off the switching zero locus
(and a.e. on $(0, 1)$ under real-analyticity). -/
theorem bestApprox_uA_formula {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA uB : ControlSpace m} {i : Fin m}
    (hA : Continuous A) (hB : Continuous B)
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hInfeas : ¬ IsFeasible A B φ aLo aHi) (hBest : IsBestApproxPair A B φ aLo aHi uA uB)
    (hCtrl : ∀ t' t'', 0 ≤ t' → t' < t'' → t'' ≤ 1 → IsComponentControllableOn A B i t' t'') :
    ∃ lmd : ℝ → Fin n → ℝ, IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ j : Fin m,
        uA t j = uB t j + gapVector uA uB t j ∧
          gapVector uA uB t j = -((B t)ᵀ *ᵥ lmd t) j) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        -((B t)ᵀ *ᵥ lmd t) i ≠ 0 → uA t i = if 0 ≤ gapVector uA uB t i then
          aHi t i + gapVector uA uB t i else aLo t i + gapVector uA uB t i) ∧
      (AnalyticOnNhd ℝ A (Set.Icc (0 : ℝ) 1) → AnalyticOnNhd ℝ B (Set.Icc (0 : ℝ) 1) →
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          uA t i = if 0 ≤ gapVector uA uB t i then
            aHi t i + gapVector uA uB t i else aLo t i + gapVector uA uB t i) := by
  obtain ⟨lmd, hlmd_sol, hlmd_ne, hgap_ae, hno_sing, hbang_off⟩ :=
    bestApprox_no_singular_arc_of_isComponentControllableOn hA hB haLo haHi hInfeas hBest hCtrl
  have huA_add : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ j : Fin m,
      uA t j = uB t j + gapVector uA uB t j := by
    filter_upwards [Lp.coeFn_sub uA uB] with t hsub j
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) hsub
    rw [Pi.sub_apply, PiLp.sub_apply] at hj; rw [gapVector_apply, hj, add_sub_cancel]
  have huA_off : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      -((B t)ᵀ *ᵥ lmd t) i ≠ 0 → uA t i = if 0 ≤ gapVector uA uB t i then
        aHi t i + gapVector uA uB t i else aLo t i + gapVector uA uB t i := by
    filter_upwards [huA_add, hbang_off] with t hadd hb hne; rw [hadd i, hb hne]; split_ifs <;> rfl
  refine ⟨lmd, hlmd_sol, hlmd_ne, ?_, huA_off, fun hA_an hB_an ↦ ?_⟩
  · filter_upwards [huA_add, hgap_ae] with t hadd hg j; exact ⟨hadd j, hg j⟩
  · filter_upwards [huA_off, ae_Ioo_ne_of_finite_Icc (finite_zeros_switching_of_analytic
      hA_an hB_an hlmd_sol (hno_sing 0 1 le_rfl zero_lt_one le_rfl))] with t hoff hne
    exact hoff hne

/-- Time-invariant specialization of `bestApprox_uA_formula` under Kalman controllability. -/
theorem bestApprox_uA_formula_lti {n m r : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    {aLo aHi : ℝ → Fin m → ℝ} {uA uB : ControlSpace m} {i : Fin m}
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hInfeas : ¬ IsFeasible (fun _ ↦ A₀) (fun _ ↦ B₀) φ aLo aHi)
    (hBest : IsBestApproxPair (fun _ ↦ A₀) (fun _ ↦ B₀) φ aLo aHi uA uB)
    (hCtrl : Matrix.IsControllable A₀ (Matrix.replicateCol (Fin 1) (fun k ↦ B₀ k i))) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      uA t i = if 0 ≤ gapVector uA uB t i then
        aHi t i + gapVector uA uB t i else aLo t i + gapVector uA uB t i := by
  obtain ⟨_, _, _, _, _, hbang_ae⟩ := bestApprox_bangBang_ae_lti haLo haHi hInfeas hBest hCtrl
  filter_upwards [Lp.coeFn_sub uA uB, hbang_ae] with t hsub hb
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hsub
  rw [Pi.sub_apply, PiLp.sub_apply] at hi
  rw [show uA t i = uB t i + gapVector uA uB t i from by
    rw [gapVector_apply, hi, add_sub_cancel], hb]; split_ifs <;> rfl

end Papers.arxiv_2401_08176
