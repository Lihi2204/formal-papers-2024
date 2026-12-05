module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.CenteredWave
public import Papers.arxiv_2411_09086.PiecewiseBV

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generalized Riemann Problem, Chord Independence, and Wave-Speed Non-Overlap

The generalized Riemann problem (gRP), global unique solvability, pieced-together initial spatial
waves, a $3 \times 3$ quadratic conservation-law counterexample showing that per-chain chord
independence alone fails to force uniqueness, geometric unique solvability under a Lipschitz
frame-deflection bound on wave branches (with a concrete $3 \times 3$ nonlinear witness), and
wave-speed non-overlap from Section 3.1 of Manas Bhatnagar and Robin Young, *Weak\* solutions III:
A convergent front tracking scheme* (`arXiv:2411.09086`), under standard Lean axioms.

## Main declarations
* `IsAdmissibleGRPWidths`, `grpBranch`, `grpBranchDomain`, `grpBranchMem`, `grpChain`,
  `IsGRPSolution`, `IsGloballyUniquelySolvableGRP`,
  `isGloballyUniquelySolvableGRP_linearWaveCurveFamily`, `grpCumWidth`, `grpInitial`,
  `grpInitial_of_neg`, `grpInitial_of_gt_sum`, `grpInitial_on_wave_interval`.
* `chordCounterexampleLaw`, `chordCounterexampleWaveFamily`,
  `linearIndependent_chordCounterexample_chords`, `grp_chord_independence_not_unique`.
* `grpCompositeRange`, `mem_grpCompositeRange_iff`, `eq_of_isGRPSolution_of_frame_deflection`,
  `existsUnique_grpSolution_of_frame_deflection`,
  `existsUnique_grpSolution_of_frame_deflection_on_range`, `chordCounterexampleLocalWaveFamily`,
  `grpSolution_frame_deflection_witness`, `grpWaveLeftSpeed`, `grpWaveRightSpeed`,
  `grpWaveRightSpeed_lt_grpWaveLeftSpeed`, `grpChain_waveSpeed_lt_of_zero_intermediate`.

## Source correspondence
* Generalized Riemann problem (`\label{def:gRP}`, `\eqref{gRsol}`): `grpBranch`,
  `grpChain`, `IsGRPSolution`, `IsGloballyUniquelySolvableGRP`, `grpInitial`,
  `isGloballyUniquelySolvableGRP_linearWaveCurveFamily`, `grpInitial_on_wave_interval`.
* Composite range, chord independence, geometric frame-deflection uniqueness, and wave-speed
  ordering (`\label{lem:gRPsol}`, `\eqref{range}`): `grpCompositeRange`,
  `mem_grpCompositeRange_iff`, `eq_of_isGRPSolution_of_frame_deflection`,
  `existsUnique_grpSolution_of_frame_deflection`,
  `existsUnique_grpSolution_of_frame_deflection_on_range`, `grpSolution_frame_deflection_witness`,
  `grpWaveRightSpeed_lt_grpWaveLeftSpeed`, `grpChain_waveSpeed_lt_of_zero_intermediate`,
  `grp_chord_independence_not_unique`.

## Formalization Notes
In `\label{lem:gRPsol}`, linear independence of non-zero normalized chords along each single chain
does not imply uniqueness when chord directions depend on intermediate levels: on
`chordCounterexampleLaw` (`grp_chord_independence_not_unique`), every chain has linearly independent
non-zero chords and `HasExtendedLax` holds, while $(0, e_1, 0)$ lies in `\eqref{range}` and admits
$\zeta^{(t)} = (t, 1, -t)$ ($t \in \mathbb{R}$). Uniqueness holds under a quantitative geometric
Lipschitz frame-deflection bound on the wave branches relative to an invertible reference frame $B$
(`eq_of_isGRPSolution_of_frame_deflection`, `existsUnique_grpSolution_of_frame_deflection`),
instantiated locally on `chordCounterexampleLaw` itself (`grpSolution_frame_deflection_witness`).
-/

public section

namespace Papers.arxiv_2411_09086

open Set

/-! ### Generalized Riemann Problem and Global Unique Solvability -/

section GeneralizedRiemannProblem

variable {N : ℕ} {L : ConservationLaw N}

/-- Admissible initial widths $w_k \ge 0$ with $w_k = 0$ on every linearly degenerate family. -/
@[expose] def IsAdmissibleGRPWidths (L : ConservationLaw N) (w : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, 0 ≤ w k) ∧ ∀ k : Fin N, L.IsLinearlyDegenerate k → w k = 0

@[simp] theorem isAdmissibleGRPWidths_zero (L : ConservationLaw N) :
    IsAdmissibleGRPWidths L (0 : Fin N → ℝ) := ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- Single-step gRP wave curve branch: $E_k$ when $w_k = 0$, $W_k$ when $w_k \ne 0$. -/
@[expose] noncomputable def grpBranch (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if w k = 0 then W.elemCurve k u ζ else W.simpleCurve k u ζ

/-- Parameter domain of `grpBranch`. -/
@[expose] noncomputable def grpBranchDomain (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) : Set ℝ :=
  if w k = 0 then W.elemDomain k u else W.simpleDomain k u

/-- Parameter-domain membership for `grpBranch`. -/
@[expose] def grpBranchMem (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : Prop := ζ ∈ grpBranchDomain W w k u

theorem grpBranch_def (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    grpBranch W w k u ζ = if w k = 0 then W.elemCurve k u ζ else W.simpleCurve k u ζ := rfl

theorem grpBranchDomain_def (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) :
    grpBranchDomain W w k u = if w k = 0 then W.elemDomain k u else W.simpleDomain k u := rfl

theorem grpBranchMem_def (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    grpBranchMem W w k u ζ ↔ ζ ∈ grpBranchDomain W w k u := Iff.rfl

@[simp] theorem grpBranch_zero (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) : grpBranch W w k u 0 = u := by
  by_cases hw : w k = 0 <;> simp [grpBranch, hw, W.elemCurve_zero, W.simpleCurve_zero, hu]

theorem grpBranchMem_zero (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) : grpBranchMem W w k u 0 := by
  by_cases hw : w k = 0 <;>
    simp [grpBranchMem, grpBranchDomain, hw, W.zero_mem_elemDomain, W.zero_mem_simpleDomain, hu]

theorem grpBranch_mem_domain (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ζ : ℝ} (hζ : grpBranchMem W w k u ζ) :
    grpBranch W w k u ζ ∈ L.domain := by
  by_cases hw : w k = 0 <;>
    simp only [grpBranch, grpBranchMem, grpBranchDomain, hw, ↓reduceIte] at * <;>
    [exact W.elemCurve_mem_domain k u hu ζ hζ; exact W.simpleCurve_mem_domain k u hu ζ hζ]

private noncomputable def grpChainAux (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) : ∀ n : ℕ, n ≤ N → EuclideanSpace ℝ (Fin N)
  | 0, _ => uL
  | n + 1, hn => grpBranch W w ⟨n, hn⟩ (grpChainAux W w uL ζ n (Nat.le_of_succ_le hn)) (ζ ⟨n, hn⟩)

/-- Inductive sequence $u_0, u_1, \dots, u_N$ of intermediate gRP levels starting at $u_0 = u_L$. -/
noncomputable def grpChain (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) (i : Fin (N + 1)) : EuclideanSpace ℝ (Fin N) :=
  grpChainAux W w uL ζ i.val (Nat.le_of_lt_succ i.isLt)

@[simp] theorem grpChain_zero (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) : grpChain W w uL ζ 0 = uL := by
  rw [grpChain]; rfl

@[simp] theorem grpChain_succ (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) (k : Fin N) :
    grpChain W w uL ζ k.succ = grpBranch W w k (grpChain W w uL ζ k.castSucc) (ζ k) := by
  rw [grpChain, grpChain]; rfl

theorem grpChain_mem_domain (W : WaveCurveFamily L) (w : Fin N → ℝ)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ k : Fin N, grpBranchMem W w k (grpChain W w uL ζ k.castSucc) (ζ k))
    (i : Fin (N + 1)) : grpChain W w uL ζ i ∈ L.domain := by
  suffices ∀ n (hn : n ≤ N), grpChain W w uL ζ ⟨n, Nat.lt_succ_of_le hn⟩ ∈ L.domain from
    this i.val (Nat.le_of_lt_succ i.isLt)
  intro n; induction n with
  | zero => intro _; rw [show (⟨0, _⟩ : Fin (N + 1)) = 0 from rfl, grpChain_zero]; exact huL
  | succ n ih =>
    intro hn; change grpChain W w uL ζ (⟨n, hn⟩ : Fin N).succ ∈ L.domain
    rw [grpChain_succ W w uL ζ ⟨n, hn⟩]
    exact grpBranch_mem_domain W w ⟨n, hn⟩ (ih (Nat.le_of_succ_le hn)) (hζ ⟨n, hn⟩)

theorem grpChain_last_eq_add_sum (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) :
    grpChain W w uL ζ (Fin.last N) =
      uL + ∑ k : Fin N, (grpChain W w uL ζ k.succ - grpChain W w uL ζ k.castSucc) := by
  suffices ∀ (m : ℕ) (f : Fin (m + 1) → EuclideanSpace ℝ (Fin N)),
      f (Fin.last m) = f 0 + ∑ k : Fin m, (f k.succ - f k.castSucc) by
    simpa using this N (grpChain W w uL ζ)
  intro m; induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f; have h := ih (fun i ↦ f i.castSucc)
    simp_rw [show ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ from fun _ ↦ rfl,
      show (0 : Fin (m + 1)).castSucc = 0 from rfl] at h
    rw [Fin.sum_univ_castSucc, ← add_assoc, ← h]; simp [Fin.last]

/-- Solution predicate for the generalized Riemann problem. -/
@[expose] def IsGRPSolution (W : WaveCurveFamily L) (uL uR : EuclideanSpace ℝ (Fin N))
    (w ζ : Fin N → ℝ) : Prop :=
  uL ∈ L.domain ∧ (∀ k : Fin N, grpBranchMem W w k (grpChain W w uL ζ k.castSucc) (ζ k)) ∧
    grpChain W w uL ζ (Fin.last N) = uR

/-- Global unique solvability of the generalized Riemann problem across $\mathcal{U}$. -/
@[expose] def IsGloballyUniquelySolvableGRP (W : WaveCurveFamily L) : Prop :=
  ∀ uL ∈ L.domain, ∀ uR ∈ L.domain, ∀ w : Fin N → ℝ,
    IsAdmissibleGRPWidths L w → ∃! ζ : Fin N → ℝ, IsGRPSolution W uL uR w ζ

/-- Every `linearWaveCurveFamily` satisfies `IsGloballyUniquelySolvableGRP`. -/
theorem isGloballyUniquelySolvableGRP_linearWaveCurveFamily (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) :
    IsGloballyUniquelySolvableGRP (linearWaveCurveFamily M μ r hμ hr_ne heig) := by
  let L₀ := linearConservationLaw M μ r hμ hr_ne heig
  let W₀ := linearWaveCurveFamily M μ r hμ hr_ne heig
  intro uL huL uR _ w _; let b := L₀.eigenvecBasis huL
  have hb_apply : ∀ k : Fin N, b k = r k := fun k ↦ L₀.eigenvecBasis_apply huL k
  have hbranch : ∀ k u z, grpBranch W₀ w k u z = u + z • r k := fun k u z ↦ by
    by_cases hw : w k = 0 <;> simp [grpBranch, W₀, hw]
  have hmem : ∀ k u z, grpBranchMem W₀ w k u z := fun k u z ↦ by
    by_cases hw : w k = 0 <;> simp [grpBranchMem, grpBranchDomain, W₀, hw]
  have hlast : ∀ ζ : Fin N → ℝ, grpChain W₀ w uL ζ (Fin.last N) = uL + ∑ k : Fin N, ζ k • r k :=
    fun ζ ↦ by
      rw [grpChain_last_eq_add_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [grpChain_succ, hbranch, add_sub_cancel_left]
  refine ⟨b.equivFun (uR - uL), ⟨huL, fun k ↦ hmem k _ _, ?_⟩, fun ζ hsol ↦ ?_⟩
  · rw [hlast, show (∑ k : Fin N, b.equivFun (uR - uL) k • r k) = uR - uL by
      simp_rw [← hb_apply]; exact b.sum_equivFun (uR - uL), add_sub_cancel]
  · apply b.equivFun.symm.injective
    rw [b.equivFun_symm_apply, b.equivFun.symm_apply_apply]; simp_rw [hb_apply]
    exact eq_sub_iff_add_eq'.mpr (hlast ζ ▸ hsol.2.2)

/-- Cumulative initial width $X_k := \sum_{j < k} w_j$ preceding the $k$-th wave at $t = 0$. -/
@[expose] def grpCumWidth (w : Fin N → ℝ) (k : Fin N) : ℝ := ∑ j : Fin N, if j < k then w j else 0

theorem grpCumWidth_def (w : Fin N → ℝ) (k : Fin N) :
    grpCumWidth w k = ∑ j : Fin N, if j < k then w j else 0 := by rfl

private lemma grpCumWidth_add_eq (w : Fin N → ℝ) (k : Fin N) :
    grpCumWidth w k + w k = ∑ j : Fin N, if j ≤ k then w j else 0 := by
  have hwk : w k = ∑ j : Fin N, if j = k then w j else 0 := by simp
  rw [grpCumWidth, hwk, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · simp [hlt, hlt.le, hlt.ne]
  · simp
  · simp [not_lt.mpr hgt.le, not_le.mpr hgt, hgt.ne']

/-- Pieced-together gRP initial function $u^o(x)$ at $t = 0$. -/
@[expose] noncomputable def grpInitial (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  let uChain := grpChain W w uL ζ
  uL + ∑ k : Fin N,
    if w k = 0 then heavisideMidpoint (x - grpCumWidth w k) • (uChain k.succ - uChain k.castSucc)
    else centeredWaveInitial W k (uChain k.castSucc) (ζ k) (w k) (x - grpCumWidth w k) -
      uChain k.castSucc

theorem grpInitial_def (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) (x : ℝ) :
    grpInitial W w uL ζ x =
      let uChain := grpChain W w uL ζ
      uL + ∑ k : Fin N,
        if w k = 0 then
          heavisideMidpoint (x - grpCumWidth w k) • (uChain k.succ - uChain k.castSucc)
        else
          centeredWaveInitial W k (uChain k.castSucc) (ζ k) (w k) (x - grpCumWidth w k) -
            uChain k.castSucc := by rfl

/-- For $x < 0$ and non-negative widths, `grpInitial` equals $u_L$. -/
theorem grpInitial_of_neg (W : WaveCurveFamily L) {w : Fin N → ℝ} (hw : ∀ k, 0 ≤ w k)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) {x : ℝ} (hx : x < 0) :
    grpInitial W w uL ζ x = uL := by
  rw [grpInitial, Finset.sum_eq_zero, add_zero]; intro k _
  have h0 : 0 ≤ grpCumWidth w k :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hw j; exact le_rfl]
  have hxk : x - grpCumWidth w k < 0 := by linarith
  split_ifs
  · rw [heavisideMidpoint_of_neg hxk, zero_smul]
  · rw [centeredWaveInitial_of_lt_zero _ _ _ _ _ hxk, sub_self]

/-- For $x > \sum_k w_k$ on a gRP solution with non-negative widths, `grpInitial` equals $u_R$. -/
theorem grpInitial_of_gt_sum (W : WaveCurveFamily L) {w : Fin N → ℝ} (hw : ∀ k, 0 ≤ w k)
    {uL uR : EuclideanSpace ℝ (Fin N)} {ζ : Fin N → ℝ} (hsol : IsGRPSolution W uL uR w ζ)
    {x : ℝ} (hx : (∑ k : Fin N, w k) < x) : grpInitial W w uL ζ x = uR := by
  rw [grpInitial, ← hsol.2.2, grpChain_last_eq_add_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : grpCumWidth w k + w k ≤ ∑ j : Fin N, w j := by
    rw [grpCumWidth_add_eq]
    exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hw j]
  split_ifs with hwk
  · rw [heavisideMidpoint_of_pos (by linarith), one_smul]
  · rw [centeredWaveInitial_of_gt_width W k (grpChain_mem_domain W w hsol.1 hsol.2.1 k.castSucc)
      (ζ k) (lt_of_le_of_ne (hw k) (Ne.symm hwk)) (by linarith), grpChain_succ, grpBranch,
      ite_eq_right_iff.mpr fun h ↦ absurd h hwk]

/-- On $(X_k, X_k + w_k)$ for $w_k > 0$, `grpInitial` equals the shifted `centeredWaveInitial`. -/
theorem grpInitial_on_wave_interval (W : WaveCurveFamily L) {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j)) (k : Fin N)
    (hwk : 0 < w k) {x : ℝ} (hxL : grpCumWidth w k < x) (hxR : x < grpCumWidth w k + w k) :
    grpInitial W w uL ζ x =
      centeredWaveInitial W k (grpChain W w uL ζ k.castSucc) (ζ k) (w k) (x - grpCumWidth w k) := by
  let uChain := grpChain W w uL ζ
  have hmono_cum : ∀ {a b : Fin N}, a < b → grpCumWidth w a + w a ≤ grpCumWidth w b :=
    fun {a b} hab ↦ by
      rw [grpCumWidth_add_eq, grpCumWidth]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hia : i ≤ a <;> [simp [hia, hia.trans_lt hab];
        (simp only [hia, ↓reduceIte]; split_ifs <;> [exact hw i; exact le_rfl])]
  rw [grpInitial]
  let termK : EuclideanSpace ℝ (Fin N) :=
    centeredWaveInitial W k (uChain k.castSucc) (ζ k) (w k) (x - grpCumWidth w k) -
      uChain k.castSucc
  have hsingle : termK = ∑ j : Fin N, if j = k then termK else 0 := by simp
  have hcongr : ∑ j : Fin N,
      (if w j = 0 then heavisideMidpoint (x - grpCumWidth w j) • (uChain j.succ - uChain j.castSucc)
       else centeredWaveInitial W j (uChain j.castSucc) (ζ j) (w j) (x - grpCumWidth w j) -
         uChain j.castSucc) =
      (∑ j : Fin N, (if j.val < k.val then (1 : ℝ) else 0) • (uChain j.succ - uChain j.castSucc)) +
      termK := by
    rw [hsingle, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have hle := hmono_cum hlt
      simp only [Fin.val_fin_lt.mpr hlt, ↓reduceIte, one_smul, hlt.ne, add_zero]
      split_ifs with hwj
      · rw [heavisideMidpoint_of_pos (by linarith), one_smul]
      · dsimp only [uChain]
        rw [centeredWaveInitial_of_gt_width W j (grpChain_mem_domain W w huL hζ j.castSucc) (ζ j)
          (lt_of_le_of_ne (hw j) (Ne.symm hwj)) (by linarith), grpChain_succ, grpBranch,
          ite_eq_right_iff.mpr fun h ↦ absurd h hwj]
    · simp [hwk.ne', termK]
    · have hneg : x - grpCumWidth w j < 0 := by linarith [hmono_cum hgt, hw k]
      simp only [not_lt.mpr (Fin.val_fin_le.mpr hgt.le), ↓reduceIte, zero_smul, hgt.ne', add_zero]
      split_ifs
      · rw [heavisideMidpoint_of_neg hneg, zero_smul]
      · rw [centeredWaveInitial_of_lt_zero _ _ _ _ _ hneg, sub_self]
  have htel : uL + ∑ j : Fin N,
      (if j.val < k.val then (1 : ℝ) else 0) • (uChain j.succ - uChain j.castSucc) =
      uChain k.castSucc := by
    have hp := piecewiseFromLevels_of_btwn uChain (ξ := fun i : Fin N ↦ (i.val : ℝ))
      (k := k.castSucc) (x := (k.val : ℝ) - 2⁻¹)
      (fun i hi ↦ by linarith [show (i.val : ℝ) + 1 ≤ k.val by exact_mod_cast hi])
      (fun i hi ↦ by linarith [show (k.val : ℝ) ≤ i.val by exact_mod_cast hi])
    rw [piecewiseFromLevels_def] at hp; refine Eq.trans ?_ hp
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i.val < k.val
    · simp only [hik, ↓reduceIte, one_smul]
      rw [heavisideMidpoint_of_pos
        (by linarith [show (i.val : ℝ) + 1 ≤ k.val by exact_mod_cast hik]), one_smul]
    · simp only [hik, ↓reduceIte, zero_smul]
      rw [heavisideMidpoint_of_neg
        (by linarith [show (k.val : ℝ) ≤ i.val by exact_mod_cast not_lt.mp hik]), zero_smul]
  rw [hcongr, ← add_assoc, htel]; exact add_sub_cancel _ _

end GeneralizedRiemannProblem

/-! ### Per-Chain vs. Cross-Chain Chord Independence and Wave-Speed Non-Overlap -/

section ChordCounterexampleAndUniqueness

private noncomputable def mkVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

@[simp] private lemma mkVec3_zero (a b c : ℝ) : mkVec3 a b c 0 = a := by simp [mkVec3]
@[simp] private lemma mkVec3_one (a b c : ℝ) : mkVec3 a b c 1 = b := by simp [mkVec3]
@[simp] private lemma mkVec3_two (a b c : ℝ) : mkVec3 a b c 2 = c := by simp [mkVec3]

private lemma ext_vec3 {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma contDiff_mkVec3 {n : WithTop ℕ∞} {f0 f1 f2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2) :
    ContDiff ℝ n (fun x ↦ mkVec3 (f0 x) (f1 x) (f2 x)) :=
  ((h0.smul (contDiff_const (c := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).add
    (h1.smul (contDiff_const (c := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))))).add
    (h2.smul (contDiff_const (c := EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))

private noncomputable def linFormVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  a • EuclideanSpace.proj (𝕜 := ℝ) 0 + b • EuclideanSpace.proj (𝕜 := ℝ) 1 +
    c • EuclideanSpace.proj (𝕜 := ℝ) 2

private lemma hasFDerivAt_div_two {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hf : HasFDerivAt f f' u) : HasFDerivAt (fun x ↦ f x / 2) ((2 : ℝ)⁻¹ • f') u := by
  simpa [div_eq_inv_mul] using hf.const_mul (2 : ℝ)⁻¹

private lemma hasFDerivAt_mkVec3 {f0 f1 f2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ}
    (h0 : HasFDerivAt f0 (linFormVec3 a00 a01 a02) u)
    (h1 : HasFDerivAt f1 (linFormVec3 a10 a11 a12) u)
    (h2 : HasFDerivAt f2 (linFormVec3 a20 a21 a22) u) :
    HasFDerivAt (fun x ↦ mkVec3 (f0 x) (f1 x) (f2 x))
      ((Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).toEuclideanLin
        |>.toContinuousLinearMap) u := by
  refine (((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ext_vec3 ?_ ?_ ?_ <;>
    simp [linFormVec3, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- Conserved quantity map $q(x, y, z) = (z - x/2,\ (z - 2yz + xy)/2,\ 2y)$ for the $3 \times 3$
quadratic chord-independence counterexample. -/
noncomputable def chordCounterexampleConserved (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (u 2 - u 0 / 2) ((u 2 - 2 * u 1 * u 2 + u 0 * u 1) / 2) (2 * u 1)

/-- Flux map $f(x, y, z) = (x/2,\ (z - xy)/2,\ 0)$. -/
noncomputable def chordCounterexampleFlux (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := mkVec3 (u 0 / 2) ((u 2 - u 0 * u 1) / 2) 0

/-- Constant characteristic speeds $\lambda_0 = -1 < \lambda_1 = 0 < \lambda_2 = 1$. -/
def chordCounterexampleEigenval : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun _ ↦ -1 | 1 => fun _ ↦ 0 | 2 => fun _ ↦ 1

/-- Right generalized eigenvector fields $r_0 = (1, 0, 0)$, $r_1(x, y, z) = (0, 1, x)$,
$r_2 = (1, 0, 1)$. -/
noncomputable def chordCounterexampleEigenvec (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  match k with | 0 => mkVec3 1 0 0 | 1 => mkVec3 0 1 (u 0) | 2 => mkVec3 1 0 1

private noncomputable def chordJacobianConserved (u : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2⁻¹, 0, 1], ![u 1 / 2, (u 0 - 2 * u 2) / 2, (1 - 2 * u 1) / 2], ![0, 2, 0]]

private noncomputable def chordJacobianFlux (u : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2⁻¹, 0, 0], ![-u 1 / 2, -u 0 / 2, 2⁻¹], ![0, 0, 0]]

private lemma hasFDerivAt_chordConserved (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt chordCounterexampleConserved
      (chordJacobianConserved u).toEuclideanLin.toContinuousLinearMap u := by
  let p (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := u)
  exact hasFDerivAt_mkVec3
    (((p 2).sub (hasFDerivAt_div_two (p 0))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [linFormVec3]; ring))
    ((hasFDerivAt_div_two (((p 2).sub (((p 1).const_mul 2).mul (p 2))).add
      ((p 0).mul (p 1)))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [linFormVec3]; ring))
    (((p 1).const_mul 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [linFormVec3]))

private lemma hasFDerivAt_chordFlux (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt chordCounterexampleFlux
      (chordJacobianFlux u).toEuclideanLin.toContinuousLinearMap u := by
  let p (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := u)
  exact hasFDerivAt_mkVec3
    ((hasFDerivAt_div_two (p 0)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [linFormVec3]))
    ((hasFDerivAt_div_two ((p 2).sub ((p 0).mul (p 1)))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [linFormVec3]; ring))
    ((hasFDerivAt_const (0 : ℝ) u).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [linFormVec3]))

/-- Strictly hyperbolic $3 \times 3$ quadratic polynomial conservation law on $\mathbb{R}^3$ with
$\det Dq(u) = 1/2$ and state-dependent eigenvector $r_1(x, y, z) = (0, 1, x)$. -/
noncomputable def chordCounterexampleLaw : ConservationLaw 3 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  conserved := chordCounterexampleConserved
  flux := chordCounterexampleFlux
  contDiffOn_conserved := by
    let p (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := 2)
    exact (contDiff_mkVec3 ((p 2).sub ((p 0).div_const 2))
      ((((p 2).sub (((contDiff_const (c := (2 : ℝ))).mul (p 1)).mul (p 2))).add
        ((p 0).mul (p 1))).div_const 2) ((contDiff_const (c := (2 : ℝ))).mul (p 1))).contDiffOn
  contDiffOn_flux := by
    let p (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := 2)
    exact (contDiff_mkVec3 ((p 0).div_const 2) (((p 2).sub ((p 0).mul (p 1))).div_const 2)
      (contDiff_const (c := (0 : ℝ)))).contDiffOn
  det_fderiv_conserved_ne_zero := fun u _ ↦ by
    rw [(hasFDerivAt_chordConserved u).fderiv]
    change LinearMap.det (Matrix.toEuclideanLin (chordJacobianConserved u)) ≠ 0
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
      chordJacobianConserved, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num; ring_nf; norm_num
  eigenval := chordCounterexampleEigenval
  eigenvec := chordCounterexampleEigenvec
  contDiffOn_eigenval := fun k ↦ by fin_cases k <;> exact contDiff_const.contDiffOn
  contDiffOn_eigenvec := fun k ↦ by
    have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := 1)
    fin_cases k <;> [exact contDiff_const.contDiffOn;
      exact (contDiff_mkVec3 (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (1 : ℝ)))
        p0).contDiffOn; exact contDiff_const.contDiffOn]
  eigenvec_ne_zero := fun k u _ h ↦ by
    fin_cases k <;> [simpa [chordCounterexampleEigenvec] using congrArg (· 0) h;
      simpa [chordCounterexampleEigenvec] using congrArg (· 1) h;
      simpa [chordCounterexampleEigenvec] using congrArg (· 0) h]
  generalized_eigenvalue := fun k u _ ↦ by
    rw [(hasFDerivAt_chordFlux u).fderiv, (hasFDerivAt_chordConserved u).fderiv]
    fin_cases k <;> (refine ext_vec3 ?_ ?_ ?_ <;>
      simp [chordJacobianFlux, chordJacobianConserved, chordCounterexampleEigenvec,
        chordCounterexampleEigenval, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three] <;> ring)
  strictly_hyperbolic := fun _ _ i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [chordCounterexampleEigenval] at hij ⊢

@[simp] private lemma chordLaw_domain : chordCounterexampleLaw.domain = Set.univ := by
  rw [chordCounterexampleLaw]
@[simp] private lemma chordLaw_eigenval (k : Fin 3) :
    chordCounterexampleLaw.eigenval k = chordCounterexampleEigenval k := by
  rw [chordCounterexampleLaw]
@[simp] private lemma chordLaw_eigenvec (k : Fin 3) :
    chordCounterexampleLaw.eigenvec k = chordCounterexampleEigenvec k := by
  rw [chordCounterexampleLaw]

theorem isLinearlyDegenerate_chordCounterexampleLaw (k : Fin 3) :
    chordCounterexampleLaw.IsLinearlyDegenerate k := fun _ _ ↦ by
  rw [ConservationLaw.charNonlinearity_def, chordLaw_eigenval]
  fin_cases k <;> simp [chordCounterexampleEigenval]

theorem hasPureFieldTypes_chordCounterexampleLaw : chordCounterexampleLaw.HasPureFieldTypes :=
  fun k ↦ Or.inr (isLinearlyDegenerate_chordCounterexampleLaw k)

theorem hasExtendedLax_chordCounterexampleLaw : chordCounterexampleLaw.HasExtendedLax := by
  intro u_m _ k _ _ u_l _ σ₁ _ hshock₁ _
  have heq : chordCounterexampleLaw.eigenval k u_m = chordCounterexampleLaw.eigenval k u_l := by
    rw [chordLaw_eigenval]; fin_cases k <;> rfl
  exact absurd (heq ▸ hshock₁.2.1) (not_lt.mpr hshock₁.2.2.1.le)

/-- Integral curves $W_k(u, s) = u + s r_k(u)$ of `chordCounterexampleLaw`. -/
noncomputable def chordCounterexampleCurve (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) := u + s • chordCounterexampleEigenvec k u

private lemma chordEigenvec_curve (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    chordCounterexampleEigenvec k (chordCounterexampleCurve k u s) =
      chordCounterexampleEigenvec k u := by
  fin_cases k <;> (refine ext_vec3 ?_ ?_ ?_ <;>
    simp [chordCounterexampleEigenvec, chordCounterexampleCurve])

/-- Global wave curve family $W_k = E_k$ on $\mathbb{R}^3$ for `chordCounterexampleLaw`. -/
noncomputable def chordCounterexampleWaveFamily : WaveCurveFamily chordCounterexampleLaw where
  simpleDomain := fun _ _ ↦ Set.univ
  isOpen_simpleDomain := fun _ _ _ ↦ isOpen_univ
  ordConnected_simpleDomain := fun _ _ _ ↦ ordConnected_univ
  zero_mem_simpleDomain := fun _ _ _ ↦ mem_univ 0
  simpleCurve := chordCounterexampleCurve
  simpleCurve_mem_domain := fun _ _ _ _ _ ↦ by simp
  simpleCurve_zero := fun _ u _ ↦ by simp [chordCounterexampleCurve]
  hasDerivAt_simpleCurve := fun k u _ s _ ↦ by
    have hd := ((hasDerivAt_id s).smul_const (chordCounterexampleEigenvec k u)).const_add u
    rw [one_smul] at hd; rwa [chordLaw_eigenvec, chordEigenvec_curve]
  simpleCurve_add := fun k u _ z₁ _ z₂ _ _ ↦ by
    change chordCounterexampleCurve k u (z₁ + z₂) = chordCounterexampleCurve k u z₁ +
      z₂ • chordCounterexampleEigenvec k (chordCounterexampleCurve k u z₁)
    rw [chordEigenvec_curve]; simp only [chordCounterexampleCurve, add_smul, add_assoc]
  elemDomain := fun _ _ ↦ Set.univ
  isOpen_elemDomain := fun _ _ _ ↦ isOpen_univ
  ordConnected_elemDomain := fun _ _ _ ↦ ordConnected_univ
  zero_mem_elemDomain := fun _ _ _ ↦ mem_univ 0
  nonneg_simpleDomain_subset_elemDomain := fun _ _ _ _ _ ↦ mem_univ _
  elemCurve := chordCounterexampleCurve
  shockSpeed := fun k u _ ↦ chordCounterexampleEigenval k u
  elemCurve_mem_domain := fun _ _ _ _ _ ↦ by simp
  elemCurve_zero := fun _ u _ ↦ by simp [chordCounterexampleCurve]
  contDiffOn_elemCurve := fun _ _ _ ↦
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  hasDerivAt_elemCurve_zero := fun k u _ ↦ by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (chordCounterexampleEigenvec k u)).const_add u
    rw [one_smul] at hd; rwa [chordLaw_eigenvec]
  elemCurve_eq_simpleCurve_of_nonneg := fun _ _ _ _ _ _ _ ↦ rfl
  elemCurve_eq_simpleCurve_of_linearlyDegenerate := fun _ _ _ _ ↦
    ⟨rfl, fun _ _ ↦ ⟨rfl, by rw [chordLaw_eigenval]⟩⟩
  isLaxShock_elemCurve_of_neg := fun k hgnl ↦
    False.elim <| chordCounterexampleLaw.not_isGenuinelyNonlinear_and_isLinearlyDegenerate
      ⟨0, by simp⟩ k ⟨hgnl, isLinearlyDegenerate_chordCounterexampleLaw k⟩

@[simp] private lemma chordWave_simpleCurve (k : Fin 3) :
    chordCounterexampleWaveFamily.simpleCurve k = chordCounterexampleCurve k := by
  rw [chordCounterexampleWaveFamily]
@[simp] private lemma chordWave_elemCurve (k : Fin 3) :
    chordCounterexampleWaveFamily.elemCurve k = chordCounterexampleCurve k := by
  rw [chordCounterexampleWaveFamily]
@[simp] private lemma chordWave_elemDomain (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) :
    chordCounterexampleWaveFamily.elemDomain k u = Set.univ := by rw [chordCounterexampleWaveFamily]

/-- Along **every** chain $u_0, u_1, u_2, u_3$ of `chordCounterexampleWaveFamily`, the non-zero
normalized chords $\bar{r}_k = (u_{k+1} - u_k) / \lVert u_{k+1} - u_k \rVert$ are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_chordCounterexample_chords (u : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hchain : ∀ k : Fin 3,
      u k.succ ∈ range (chordCounterexampleWaveFamily.simpleCurve k (u k.castSucc)) ∪
        range (chordCounterexampleWaveFamily.elemCurve k (u k.castSucc))) :
    LinearIndependent ℝ (fun j : {k : Fin 3 // u k.succ ≠ u k.castSucc} ↦
      (‖u j.1.succ - u j.1.castSucc‖)⁻¹ • (u j.1.succ - u j.1.castSucc)) := by
  have hstep : ∀ k : Fin 3, ∃ s : ℝ,
      u k.succ - u k.castSucc = s • chordCounterexampleEigenvec k (u k.castSucc) := fun k ↦ by
    rcases hchain k with ⟨s, hs⟩ | ⟨s, hs⟩ <;>
      exact ⟨s, by rw [← hs]; simp [chordCounterexampleCurve]⟩
  choose s hs using hstep
  have hli : LinearIndependent ℝ
      (fun k : Fin 3 ↦ chordCounterexampleEigenvec k (u k.castSucc)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0' : c 0 + c 2 = 0 := by
      simpa [Fin.sum_univ_three, chordCounterexampleEigenvec] using congrArg (· 0) hc
    have hc1 : c 1 = 0 := by
      simpa [Fin.sum_univ_three, chordCounterexampleEigenvec] using congrArg (· 1) hc
    have h2' : c 1 * u 1 0 + c 2 = 0 := by
      simpa [Fin.sum_univ_three, chordCounterexampleEigenvec] using congrArg (· 2) hc
    have hc2 : c 2 = 0 := by rw [hc1, zero_mul, zero_add] at h2'; exact h2'
    have hc0 : c 0 = 0 := by linarith
    intro i; fin_cases i <;> dsimp <;> [exact hc0; exact hc1; exact hc2]
  have hsub := hli.comp (Subtype.val : {k : Fin 3 // u k.succ ≠ u k.castSucc} → Fin 3)
    Subtype.val_injective
  have hunit : ∀ j : {k : Fin 3 // u k.succ ≠ u k.castSucc},
      ‖u j.1.succ - u j.1.castSucc‖⁻¹ * s j.1 ≠ 0 := fun j ↦
    mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr j.2))) fun hs0 ↦
      j.2 (sub_eq_zero.mp (by rw [hs j.1, hs0, zero_smul]))
  have hfun : (fun j : {k : Fin 3 // u k.succ ≠ u k.castSucc} ↦
      (‖u j.1.succ - u j.1.castSucc‖)⁻¹ • (u j.1.succ - u j.1.castSucc)) =
      (fun j ↦ Units.mk0 _ (hunit j)) •
        ((fun k ↦ chordCounterexampleEigenvec k (u k.castSucc)) ∘ Subtype.val) := funext fun j ↦ by
    change _ = (‖u j.1.succ - u j.1.castSucc‖⁻¹ * s j.1) •
      chordCounterexampleEigenvec j.1 (u j.1.castSucc)
    rw [mul_smul, ← hs j.1]
  rw [hfun]; exact hsub.units_smul _

/-- **Per-chain chord independence does not imply gRP uniqueness**: `chordCounterexampleLaw`
satisfies `HasPureFieldTypes`, `HasExtendedLax`, and per-chain chord independence, yet $(0, e_1, 0)$
admits the infinite family $\zeta^{(t)} = (t, 1, -t)$. -/
theorem grp_chord_independence_not_unique :
    chordCounterexampleLaw.HasPureFieldTypes ∧ chordCounterexampleLaw.HasExtendedLax ∧
    IsAdmissibleGRPWidths chordCounterexampleLaw 0 ∧
    (∀ u : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (∀ k : Fin 3,
        u k.succ ∈ range (chordCounterexampleWaveFamily.simpleCurve k (u k.castSucc)) ∪
          range (chordCounterexampleWaveFamily.elemCurve k (u k.castSucc))) →
      LinearIndependent ℝ (fun j : {k : Fin 3 // u k.succ ≠ u k.castSucc} ↦
        (‖u j.1.succ - u j.1.castSucc‖)⁻¹ • (u j.1.succ - u j.1.castSucc))) ∧
    (∀ t : ℝ, IsGRPSolution chordCounterexampleWaveFamily 0 (EuclideanSpace.single 1 1) 0
      ![t, 1, -t]) ∧ (![1, 1, -1] : Fin 3 → ℝ) ≠ ![2, 1, -2] := by
  refine ⟨hasPureFieldTypes_chordCounterexampleLaw, hasExtendedLax_chordCounterexampleLaw,
    isAdmissibleGRPWidths_zero chordCounterexampleLaw, linearIndependent_chordCounterexample_chords,
    fun t ↦ ⟨by simp, fun k ↦ by simp [grpBranchMem, grpBranchDomain], ?_⟩,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩
  have h1 : grpChain chordCounterexampleWaveFamily 0 0 ![t, 1, -t] 1 = mkVec3 t 0 0 := by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, grpChain_succ,
      show (0 : Fin 3).castSucc = 0 from rfl, grpChain_zero]
    refine ext_vec3 ?_ ?_ ?_ <;>
      simp [grpBranch, chordCounterexampleCurve, chordCounterexampleEigenvec]
  have h2 : grpChain chordCounterexampleWaveFamily 0 0 ![t, 1, -t] 2 = mkVec3 t 1 t := by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, grpChain_succ]
    change grpBranch chordCounterexampleWaveFamily 0 1 (grpChain _ 0 0 ![t, 1, -t] 1) 1 = _
    rw [h1]; refine ext_vec3 ?_ ?_ ?_ <;>
      simp [grpBranch, chordCounterexampleCurve, chordCounterexampleEigenvec]
  rw [show Fin.last 3 = (2 : Fin 3).succ from rfl, grpChain_succ]
  change grpBranch chordCounterexampleWaveFamily 0 2 (grpChain _ 0 0 ![t, 1, -t] 2) (-t) = _
  rw [h2]; refine ext_vec3 ?_ ?_ ?_ <;>
    simp [grpBranch, chordCounterexampleCurve, chordCounterexampleEigenvec]

private noncomputable def grpCompositeRangeAux {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) :
    ∀ n : ℕ, n ≤ N → Set (EuclideanSpace ℝ (Fin N))
  | 0, _ => {uL}
  | n + 1, hn => ⋃ u ∈ grpCompositeRangeAux W w uL n (Nat.le_of_succ_le hn),
      grpBranch W w ⟨n, hn⟩ u '' grpBranchDomain W w ⟨n, hn⟩ u

/-- Composite wave-curve range $(\mathcal{B}_N \circ \dots \circ \mathcal{B}_1)(u_L)$. -/
noncomputable def grpCompositeRange {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  grpCompositeRangeAux W w uL N le_rfl

/-- Membership in `grpCompositeRange W w uL` is equivalent to existence of a gRP solution. -/
theorem mem_grpCompositeRange_iff {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (w : Fin N → ℝ) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    (uR : EuclideanSpace ℝ (Fin N)) :
    uR ∈ grpCompositeRange W w uL ↔ ∃ ζ : Fin N → ℝ, IsGRPSolution W uL uR w ζ := by
  have haux : ∀ n (hn : n ≤ N) (v : EuclideanSpace ℝ (Fin N)),
      v ∈ grpCompositeRangeAux W w uL n hn ↔ ∃ ζ : Fin N → ℝ,
        (∀ k : Fin N, k.val < n → grpBranchMem W w k (grpChain W w uL ζ k.castSucc) (ζ k)) ∧
        grpChain W w uL ζ ⟨n, Nat.lt_succ_of_le hn⟩ = v := by
    intro n; induction n with
    | zero =>
      intro hn v; have hz := grpChain_zero W w uL
      exact ⟨fun hv ↦ ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
        (hz 0).trans (mem_singleton_iff.mp hv).symm⟩,
        fun ⟨ζ, _, hv⟩ ↦ mem_singleton_iff.mpr ((hz ζ).symm.trans hv).symm⟩
    | succ n ih =>
      intro hn v; let k₀ : Fin N := ⟨n, hn⟩; constructor
      · intro hv; simp only [grpCompositeRangeAux, mem_iUnion, exists_prop] at hv
        obtain ⟨u, hu, z, hz, rfl⟩ := hv
        obtain ⟨ζ, hζ_mem, hζ_eq⟩ := (ih (Nat.le_of_succ_le hn) u).mp hu
        let ζ' : Fin N → ℝ := Function.update ζ k₀ z
        have hagree : ∀ m (hm : m ≤ n),
            grpChain W w uL ζ' ⟨m, Nat.lt_succ_of_le (hm.trans (Nat.le_of_succ_le hn))⟩ =
              grpChain W w uL ζ ⟨m, Nat.lt_succ_of_le (hm.trans (Nat.le_of_succ_le hn))⟩ := by
          intro m; induction m with
          | zero => intro _; rw [grpChain, grpChain]; rfl
          | succ m ihm =>
            intro hm; let j : Fin N := ⟨m, by omega⟩
            have hjc : grpChain W w uL ζ' j.castSucc = grpChain W w uL ζ j.castSucc :=
              ihm (Nat.le_of_succ_le hm)
            have hjne : j ≠ k₀ := fun h ↦ (Nat.lt_of_succ_le hm).ne (congrArg Fin.val h)
            change grpChain W w uL ζ' j.succ = grpChain W w uL ζ j.succ
            rw [grpChain_succ, grpChain_succ, hjc]; simp [ζ', Function.update_of_ne hjne]
        refine ⟨ζ', fun k hk ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · have hjne : k ≠ k₀ := fun h ↦ hlt.ne (congrArg Fin.val h)
            rw [show grpChain W w uL ζ' k.castSucc = grpChain W w uL ζ k.castSucc from
              hagree k.val (Nat.le_of_lt hlt)]
            simpa [ζ', Function.update_of_ne hjne] using hζ_mem k hlt
          · subst k₀; have hkeq : k = ⟨n, hn⟩ := Fin.ext heq; subst hkeq
            rw [show grpChain W w uL ζ' (⟨n, hn⟩ : Fin N).castSucc = u from
              (hagree n le_rfl).trans hζ_eq]; simpa [ζ', grpBranchMem] using hz
        · change grpChain W w uL ζ' k₀.succ = grpBranch W w k₀ u z
          rw [grpChain_succ, show grpChain W w uL ζ' k₀.castSucc = u from
            (hagree n le_rfl).trans hζ_eq]; simp [ζ']
      · rintro ⟨ζ, hζ_mem, rfl⟩; simp only [grpCompositeRangeAux, mem_iUnion, exists_prop]
        exact ⟨grpChain W w uL ζ k₀.castSucc,
          (ih (Nat.le_of_succ_le hn) _).mpr ⟨ζ, fun k hk ↦ hζ_mem k (Nat.lt_succ_of_lt hk), rfl⟩,
          ζ k₀, hζ_mem k₀ (Nat.lt_succ_self n), (grpChain_succ W w uL ζ k₀).symm⟩
  rw [grpCompositeRange, haux N le_rfl uR]
  exact ⟨fun ⟨ζ, h1, h2⟩ ↦ ⟨ζ, huL, fun k ↦ h1 k k.isLt, h2⟩,
    fun ⟨ζ, _, h1, h2⟩ ↦ ⟨ζ, fun k _ ↦ h1 k, h2⟩⟩

/-- **Local gRP uniqueness under Lipschitz frame deflection**: if on a state region $S$, each
wave-curve branch $\mathcal{B}_k(u, z)$ deviates from the affine reference frame
$u + z \cdot B e_k$ (for an invertible continuous linear equivalence $B$) by a $\delta$-Lipschitz
deflection $\psi_k(u, z) = \mathcal{B}_k(u, z) - u - z \cdot B e_k$ with $\delta$ small relative
to $\lVert B \rVert$, $\lVert B^{-1} \rVert$, and $N$, then any two gRP solutions with identical
endpoints $(u_L, u_R)$ whose intermediate states remain in $S$ must coincide. -/
theorem eq_of_isGRPSolution_of_frame_deflection {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (B : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (S : Set (EuclideanSpace ℝ (Fin N))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdeflect : ∀ k : Fin N, ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      ∀ z₁ ∈ grpBranchDomain W w k u₁, ∀ z₂ ∈ grpBranchDomain W w k u₂,
      ‖(grpBranch W w k u₁ z₁ - u₁ - z₁ • B (EuclideanSpace.single k 1)) -
        (grpBranch W w k u₂ z₂ - u₂ - z₂ • B (EuclideanSpace.single k 1))‖ ≤
        δ * (‖u₁ - u₂‖ + |z₁ - z₂|))
    (hsmall : δ * (‖(B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ *
      (N : ℝ) * (1 + (1 + δ) ^ N *
        (‖(B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ + δ) * (N : ℝ))) < 1)
    {uL uR : EuclideanSpace ℝ (Fin N)} {ζ₁ ζ₂ : Fin N → ℝ}
    (hζ₁ : IsGRPSolution W uL uR w ζ₁) (hζ₂ : IsGRPSolution W uL uR w ζ₂)
    (hS₁ : ∀ k : Fin N, grpChain W w uL ζ₁ k.castSucc ∈ S)
    (hS₂ : ∀ k : Fin N, grpChain W w uL ζ₂ k.castSucc ∈ S) :
    ζ₁ = ζ₂ := by
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let M_B : ℝ := ‖(B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖
  let C_B : ℝ := ‖(B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖
  let u₁ : Fin (N + 1) → EuclideanSpace ℝ (Fin N) := grpChain W w uL ζ₁
  let u₂ : Fin (N + 1) → EuclideanSpace ℝ (Fin N) := grpChain W w uL ζ₂
  let ψ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun k u z ↦ grpBranch W w k u z - u - z • B (e k)
  let Δ : Fin N → ℝ := fun k ↦ |ζ₁ k - ζ₂ k|
  let SΔ : ℝ := ∑ k : Fin N, Δ k
  have hM_B : 0 ≤ M_B := norm_nonneg _
  have hC_B : 0 ≤ C_B := norm_nonneg _
  have hBe : ∀ k : Fin N, ‖B (e k)‖ ≤ M_B := fun k ↦ by
    have hle := (B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).le_opNorm (e k)
    have hek : ‖e k‖ = 1 := by simp [e]
    simpa [M_B, hek] using hle
  have hψ_le : ∀ k : Fin N,
      ‖ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k)‖ ≤
        δ * (‖u₁ k.castSucc - u₂ k.castSucc‖ + Δ k) :=
    fun k ↦ hdeflect k (u₁ k.castSucc) (hS₁ k) (u₂ k.castSucc) (hS₂ k)
      (ζ₁ k) (hζ₁.2.1 k) (ζ₂ k) (hζ₂.2.1 k)
  have hstep_diff : ∀ k : Fin N,
      (u₁ k.succ - u₁ k.castSucc) - (u₂ k.succ - u₂ k.castSucc) =
        (ζ₁ k - ζ₂ k) • B (e k) + (ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k)) := by
    intro k
    have h1 : u₁ k.succ - u₁ k.castSucc = ζ₁ k • B (e k) + ψ k (u₁ k.castSucc) (ζ₁ k) := by
      dsimp only [u₁, ψ]; rw [grpChain_succ]; abel
    have h2 : u₂ k.succ - u₂ k.castSucc = ζ₂ k • B (e k) + ψ k (u₂ k.castSucc) (ζ₂ k) := by
      dsimp only [u₂, ψ]; rw [grpChain_succ]; abel
    rw [h1, h2, sub_smul]; abel
  have hstep_norm : ∀ k : Fin N,
      ‖u₁ k.succ - u₂ k.succ‖ ≤
        (1 + δ) * ‖u₁ k.castSucc - u₂ k.castSucc‖ + (M_B + δ) * Δ k := by
    intro k
    have heq : u₁ k.succ - u₂ k.succ =
        (u₁ k.castSucc - u₂ k.castSucc) + (ζ₁ k - ζ₂ k) • B (e k) +
          (ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k)) := by
      have hs := hstep_diff k
      calc u₁ k.succ - u₂ k.succ
        _ = (u₁ k.castSucc - u₂ k.castSucc) +
            ((u₁ k.succ - u₁ k.castSucc) - (u₂ k.succ - u₂ k.castSucc)) := by abel
        _ = _ := by rw [hs]; abel
    calc ‖u₁ k.succ - u₂ k.succ‖
      _ ≤ ‖(u₁ k.castSucc - u₂ k.castSucc) + (ζ₁ k - ζ₂ k) • B (e k)‖ +
          ‖ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k)‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ ‖u₁ k.castSucc - u₂ k.castSucc‖ + ‖(ζ₁ k - ζ₂ k) • B (e k)‖ +
          δ * (‖u₁ k.castSucc - u₂ k.castSucc‖ + Δ k) :=
          add_le_add (norm_add_le _ _) (hψ_le k)
      _ = ‖u₁ k.castSucc - u₂ k.castSucc‖ + Δ k * ‖B (e k)‖ +
          δ * (‖u₁ k.castSucc - u₂ k.castSucc‖ + Δ k) := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖u₁ k.castSucc - u₂ k.castSucc‖ + Δ k * M_B +
          δ * (‖u₁ k.castSucc - u₂ k.castSucc‖ + Δ k) := by
          have hΔ : 0 ≤ Δ k := abs_nonneg _
          nlinarith [hBe k]
      _ = (1 + δ) * ‖u₁ k.castSucc - u₂ k.castSucc‖ + (M_B + δ) * Δ k := by ring
  let partSum : ℕ → ℝ := fun m ↦ ∑ j : Fin N, if j.val < m then Δ j else 0
  have hind : ∀ m (hm : m ≤ N),
      ‖u₁ ⟨m, Nat.lt_succ_of_le hm⟩ - u₂ ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
        (1 + δ) ^ m * (M_B + δ) * partSum m := by
    intro m; induction m with
    | zero =>
      intro _
      have hz : u₁ ⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ =
          u₂ ⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ :=
        (grpChain_zero W w uL ζ₁).trans (grpChain_zero W w uL ζ₂).symm
      rw [hz, sub_self, norm_zero]
      simp [partSum]
    | succ m ih =>
      intro hm
      let k : Fin N := ⟨m, hm⟩
      have hps : partSum (m + 1) = partSum m + Δ k := by
        have hsing : Δ k = ∑ j : Fin N, if j = k then Δ j else 0 := by simp
        dsimp only [partSum]
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjm : j.val < m
        · have hjk : j ≠ k := fun h ↦ hjm.ne (congrArg Fin.val h)
          simp [hjm, Nat.lt_succ_of_lt hjm, hjk]
        · by_cases hjk : j = k
          · subst hjk; simp [k]
          · have hnot : ¬ j.val < m + 1 := by
              have hne : j.val ≠ m := fun h ↦ hjk (Fin.ext h)
              omega
            simp [hjm, hjk, hnot]
      have hnonneg : 0 ≤ (M_B + δ) * Δ k := mul_nonneg (by linarith) (abs_nonneg _)
      have hpow : (1 : ℝ) ≤ (1 + δ) ^ (m + 1) := one_le_pow₀ (by linarith)
      change ‖u₁ k.succ - u₂ k.succ‖ ≤ (1 + δ) ^ (m + 1) * (M_B + δ) * partSum (m + 1)
      calc ‖u₁ k.succ - u₂ k.succ‖
        _ ≤ (1 + δ) * ‖u₁ k.castSucc - u₂ k.castSucc‖ + (M_B + δ) * Δ k := hstep_norm k
        _ ≤ (1 + δ) * ((1 + δ) ^ m * (M_B + δ) * partSum m) + (M_B + δ) * Δ k := by
            gcongr; exact ih (Nat.le_of_succ_le hm)
        _ = (1 + δ) ^ (m + 1) * (M_B + δ) * partSum m + 1 * ((M_B + δ) * Δ k) := by
            rw [pow_succ']; ring
        _ ≤ (1 + δ) ^ (m + 1) * (M_B + δ) * partSum m +
            (1 + δ) ^ (m + 1) * ((M_B + δ) * Δ k) := by gcongr
        _ = (1 + δ) ^ (m + 1) * (M_B + δ) * (partSum m + Δ k) := by ring
        _ = (1 + δ) ^ (m + 1) * (M_B + δ) * partSum (m + 1) := by rw [hps]
  have hd_le : ∀ k : Fin N, ‖u₁ k.castSucc - u₂ k.castSucc‖ ≤ (1 + δ) ^ N * (M_B + δ) * SΔ := by
    intro k
    have hps_le : partSum k.val ≤ SΔ :=
      Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
    have hps_nn : 0 ≤ partSum k.val :=
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl]
    have hpow_le : (1 + δ) ^ k.val ≤ (1 + δ) ^ N := pow_le_pow_right₀ (by linarith) k.isLt.le
    calc ‖u₁ k.castSucc - u₂ k.castSucc‖
      _ ≤ (1 + δ) ^ k.val * (M_B + δ) * partSum k.val := hind k.val k.isLt.le
      _ ≤ (1 + δ) ^ N * (M_B + δ) * SΔ := by gcongr
  have hsum_d : ∑ k : Fin N, ‖u₁ k.castSucc - u₂ k.castSucc‖ ≤
      (N : ℝ) * ((1 + δ) ^ N * (M_B + δ) * SΔ) := by
    calc ∑ k : Fin N, ‖u₁ k.castSucc - u₂ k.castSucc‖
      _ ≤ ∑ _k : Fin N, ((1 + δ) ^ N * (M_B + δ) * SΔ) := Finset.sum_le_sum fun k _ ↦ hd_le k
      _ = (N : ℝ) * ((1 + δ) ^ N * (M_B + δ) * SΔ) := by simp
  have htel_zero : ∑ k : Fin N, ((u₁ k.succ - u₁ k.castSucc) - (u₂ k.succ - u₂ k.castSucc)) =
    0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 := grpChain_last_eq_add_sum W w uL ζ₁
    have h2 := grpChain_last_eq_add_sum W w uL ζ₂
    rw [hζ₁.2.2] at h1; rw [hζ₂.2.2] at h2
    exact add_left_cancel (h1.symm.trans h2)
  let v : EuclideanSpace ℝ (Fin N) := ∑ k : Fin N, (ζ₁ k - ζ₂ k) • e k
  have hBv : B v = - ∑ k : Fin N, (ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k)) := by
    have hlin : B v = ∑ k : Fin N, (ζ₁ k - ζ₂ k) • B (e k) := by
      simp only [v, map_sum, map_smul]
    rw [hlin]
    have hsum_split : (∑ k : Fin N, (ζ₁ k - ζ₂ k) • B (e k)) +
        (∑ k : Fin N, (ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k))) = 0 := by
      rw [← Finset.sum_add_distrib]
      simpa only [← hstep_diff] using htel_zero
    exact eq_neg_of_add_eq_zero_left hsum_split
  have hv_norm : ‖v‖ ≤ C_B * (δ * (1 + (1 + δ) ^ N * (M_B + δ) * (N : ℝ)) * SΔ) := by
    have hv_eq : v = B.symm (B v) := (B.symm_apply_apply v).symm
    calc ‖v‖
      _ = ‖B.symm (B v)‖ := congrArg norm hv_eq
      _ ≤ C_B * ‖B v‖ :=
          (B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).le_opNorm (B v)
      _ = C_B * ‖∑ k : Fin N, (ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k))‖ := by
          rw [hBv, norm_neg]
      _ ≤ C_B * ∑ k : Fin N, ‖ψ k (u₁ k.castSucc) (ζ₁ k) - ψ k (u₂ k.castSucc) (ζ₂ k)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ C_B * ∑ k : Fin N, δ * (‖u₁ k.castSucc - u₂ k.castSucc‖ + Δ k) := by
          gcongr with k; exact hψ_le k
      _ = C_B * (δ * ((∑ k : Fin N, ‖u₁ k.castSucc - u₂ k.castSucc‖) + SΔ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ C_B * (δ * ((N : ℝ) * ((1 + δ) ^ N * (M_B + δ) * SΔ) + SΔ)) := by gcongr
      _ = C_B * (δ * (1 + (1 + δ) ^ N * (M_B + δ) * (N : ℝ)) * SΔ) := by ring
  have hvk : ∀ k : Fin N, v k = ζ₁ k - ζ₂ k := fun k ↦ by
    change EuclideanSpace.proj (𝕜 := ℝ) k v = ζ₁ k - ζ₂ k
    simp only [v, e, map_sum, map_smul, EuclideanSpace.coe_proj,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hSΔ_le : SΔ ≤ (N : ℝ) * ‖v‖ := by
    calc SΔ
      _ = ∑ k : Fin N, |v k| := Finset.sum_congr rfl fun k _ ↦ by rw [hvk k]
      _ ≤ ∑ _k : Fin N, ‖v‖ := Finset.sum_le_sum fun k _ ↦ by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k
      _ = (N : ℝ) * ‖v‖ := by simp
  have hSΔ_contr : SΔ ≤
      (δ * (C_B * (N : ℝ) * (1 + (1 + δ) ^ N * (M_B + δ) * (N : ℝ)))) * SΔ := by
    calc SΔ
      _ ≤ (N : ℝ) * ‖v‖ := hSΔ_le
      _ ≤ (N : ℝ) * (C_B * (δ * (1 + (1 + δ) ^ N * (M_B + δ) * (N : ℝ)) * SΔ)) := by gcongr
      _ = (δ * (C_B * (N : ℝ) * (1 + (1 + δ) ^ N * (M_B + δ) * (N : ℝ)))) * SΔ := by ring
  have hSΔ_nonneg : 0 ≤ SΔ := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hSΔ_zero : SΔ = 0 := by
    by_contra hne
    have hpos : 0 < SΔ := lt_of_le_of_ne hSΔ_nonneg (Ne.symm hne)
    nlinarith [hsmall]
  ext k
  have hk0 : Δ k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (ζ₁ j - ζ₂ j))).mp hSΔ_zero k
      (Finset.mem_univ k)
  exact sub_eq_zero.mp (abs_eq_zero.mp hk0)

/-- **Unique solvability of the gRP under Lipschitz frame deflection**: under the geometric frame
deflection bound of `eq_of_isGRPSolution_of_frame_deflection`, every right state $u_R$ reachable
from $u_L$ by a wave chain whose intermediate states lie in $S$ admits a unique gRP wave-strength
vector $\zeta$ with intermediate states in $S$. -/
theorem existsUnique_grpSolution_of_frame_deflection {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (B : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (S : Set (EuclideanSpace ℝ (Fin N))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdeflect : ∀ k : Fin N, ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      ∀ z₁ ∈ grpBranchDomain W w k u₁, ∀ z₂ ∈ grpBranchDomain W w k u₂,
      ‖(grpBranch W w k u₁ z₁ - u₁ - z₁ • B (EuclideanSpace.single k 1)) -
        (grpBranch W w k u₂ z₂ - u₂ - z₂ • B (EuclideanSpace.single k 1))‖ ≤
        δ * (‖u₁ - u₂‖ + |z₁ - z₂|))
    (hsmall : δ * (‖(B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ *
      (N : ℝ) * (1 + (1 + δ) ^ N *
        (‖(B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ + δ) * (N : ℝ))) < 1)
    {uL uR : EuclideanSpace ℝ (Fin N)}
    (hreach : ∃ ζ₀ : Fin N → ℝ, IsGRPSolution W uL uR w ζ₀ ∧
      ∀ k : Fin N, grpChain W w uL ζ₀ k.castSucc ∈ S) :
    ∃! ζ : Fin N → ℝ, IsGRPSolution W uL uR w ζ ∧
      ∀ k : Fin N, grpChain W w uL ζ k.castSucc ∈ S := by
  obtain ⟨ζ₀, hζ₀, hS₀⟩ := hreach
  exact ⟨ζ₀, ⟨hζ₀, hS₀⟩, fun ζ ⟨hζ, hS⟩ ↦
    eq_of_isGRPSolution_of_frame_deflection W w B S hδ hdeflect hsmall hζ hζ₀ hS hS₀⟩

/-- **Global unique solvability on `grpCompositeRange` under Lipschitz frame deflection**: when
the frame deflection bound holds on the full state domain $S = \mathcal{U}$, every
$u_R \in \mathrm{grpCompositeRange}\ W\ w\ u_L$ has a unique gRP solution $\zeta$. -/
theorem existsUnique_grpSolution_of_frame_deflection_on_range {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (w : Fin N → ℝ)
    (B : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdeflect : ∀ k : Fin N, ∀ u₁ ∈ L.domain, ∀ u₂ ∈ L.domain,
      ∀ z₁ ∈ grpBranchDomain W w k u₁, ∀ z₂ ∈ grpBranchDomain W w k u₂,
      ‖(grpBranch W w k u₁ z₁ - u₁ - z₁ • B (EuclideanSpace.single k 1)) -
        (grpBranch W w k u₂ z₂ - u₂ - z₂ • B (EuclideanSpace.single k 1))‖ ≤
        δ * (‖u₁ - u₂‖ + |z₁ - z₂|))
    (hsmall : δ * (‖(B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ *
      (N : ℝ) * (1 + (1 + δ) ^ N *
        (‖(B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ + δ) * (N : ℝ))) < 1)
    {uL uR : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    (huR : uR ∈ grpCompositeRange W w uL) :
    ∃! ζ : Fin N → ℝ, IsGRPSolution W uL uR w ζ := by
  obtain ⟨ζ₀, hζ₀⟩ := (mem_grpCompositeRange_iff W w huL uR).mp huR
  exact ⟨ζ₀, hζ₀, fun ζ hζ ↦
    eq_of_isGRPSolution_of_frame_deflection W w B L.domain hδ hdeflect hsmall hζ hζ₀
      (fun k ↦ grpChain_mem_domain W w huL hζ.2.1 k.castSucc)
      (fun k ↦ grpChain_mem_domain W w huL hζ₀.2.1 k.castSucc)⟩

/-- Local restriction of `chordCounterexampleWaveFamily` to wave strengths in $(-r, r)$ for
$r > 0$. -/
noncomputable def chordCounterexampleLocalWaveFamily (r : ℝ) (hr : 0 < r) :
    WaveCurveFamily chordCounterexampleLaw where
  simpleDomain := fun _ _ ↦ Set.Ioo (-r) r
  isOpen_simpleDomain := fun _ _ _ ↦ isOpen_Ioo
  ordConnected_simpleDomain := fun _ _ _ ↦ ordConnected_Ioo
  zero_mem_simpleDomain := fun _ _ _ ↦ ⟨neg_lt_zero.mpr hr, hr⟩
  simpleCurve := chordCounterexampleCurve
  simpleCurve_mem_domain := fun _ _ _ _ _ ↦ by simp
  simpleCurve_zero := fun _ u _ ↦ by simp [chordCounterexampleCurve]
  hasDerivAt_simpleCurve := fun k u _ s _ ↦ by
    have hd := ((hasDerivAt_id s).smul_const (chordCounterexampleEigenvec k u)).const_add u
    rw [one_smul] at hd; rwa [chordLaw_eigenvec, chordEigenvec_curve]
  simpleCurve_add := fun k u _ z₁ _ z₂ _ _ ↦ by
    change chordCounterexampleCurve k u (z₁ + z₂) = chordCounterexampleCurve k u z₁ +
      z₂ • chordCounterexampleEigenvec k (chordCounterexampleCurve k u z₁)
    rw [chordEigenvec_curve]; simp only [chordCounterexampleCurve, add_smul, add_assoc]
  elemDomain := fun _ _ ↦ Set.Ioo (-r) r
  isOpen_elemDomain := fun _ _ _ ↦ isOpen_Ioo
  ordConnected_elemDomain := fun _ _ _ ↦ ordConnected_Ioo
  zero_mem_elemDomain := fun _ _ _ ↦ ⟨neg_lt_zero.mpr hr, hr⟩
  nonneg_simpleDomain_subset_elemDomain := fun _ _ _ _ h ↦ h.1
  elemCurve := chordCounterexampleCurve
  shockSpeed := fun k u _ ↦ chordCounterexampleEigenval k u
  elemCurve_mem_domain := fun _ _ _ _ _ ↦ by simp
  elemCurve_zero := fun _ u _ ↦ by simp [chordCounterexampleCurve]
  contDiffOn_elemCurve := fun _ _ _ ↦
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  hasDerivAt_elemCurve_zero := fun k u _ ↦ by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (chordCounterexampleEigenvec k u)).const_add u
    rw [one_smul] at hd; rwa [chordLaw_eigenvec]
  elemCurve_eq_simpleCurve_of_nonneg := fun _ _ _ _ _ _ _ ↦ rfl
  elemCurve_eq_simpleCurve_of_linearlyDegenerate := fun _ _ _ _ ↦
    ⟨rfl, fun _ _ ↦ ⟨rfl, by rw [chordLaw_eigenval]⟩⟩
  isLaxShock_elemCurve_of_neg := fun k hgnl ↦
    False.elim <| chordCounterexampleLaw.not_isGenuinelyNonlinear_and_isLinearlyDegenerate
      ⟨0, by simp⟩ k ⟨hgnl, isLinearlyDegenerate_chordCounterexampleLaw k⟩

private noncomputable def chordRefFrameCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, 0], ![0, 0, 1]]).toEuclideanLin.toContinuousLinearMap

private noncomputable def chordRefFrameInvCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.of ![![(1 : ℝ), 0, -1], ![0, 1, 0], ![0, 0, 1]]).toEuclideanLin.toContinuousLinearMap

private noncomputable def chordRefFrame :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := chordRefFrameCLM
      invFun := chordRefFrameInvCLM
      map_add' := chordRefFrameCLM.map_add
      map_smul' := chordRefFrameCLM.map_smul
      left_inv := fun v ↦ by
        refine ext_vec3 ?_ ?_ ?_ <;>
          simp [chordRefFrameCLM, chordRefFrameInvCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            dotProduct, Fin.sum_univ_three]
      right_inv := fun v ↦ by
        refine ext_vec3 ?_ ?_ ?_ <;>
          simp [chordRefFrameCLM, chordRefFrameInvCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            dotProduct, Fin.sum_univ_three] }
  continuous_toFun := chordRefFrameCLM.continuous
  continuous_invFun := chordRefFrameInvCLM.continuous

private lemma norm_chordRefFrame_le :
    ‖(chordRefFrame : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  change ‖chordRefFrame v‖ ≤ 2 * ‖v‖
  have hsq : ‖chordRefFrame v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 : (chordRefFrame v) 0 = v 0 + v 2 := by
      simp [chordRefFrame, chordRefFrameCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three]
    have h1 : (chordRefFrame v) 1 = v 1 := by
      simp [chordRefFrame, chordRefFrameCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three]
    have h2 : (chordRefFrame v) 2 = v 2 := by
      simp [chordRefFrame, chordRefFrameCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  nlinarith [norm_nonneg (chordRefFrame v), norm_nonneg v]

private lemma norm_chordRefFrame_symm_le :
    ‖(chordRefFrame.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  change ‖chordRefFrame.symm v‖ ≤ 2 * ‖v‖
  have hsq : ‖chordRefFrame.symm v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 : (chordRefFrame.symm v) 0 = v 0 - v 2 := by
      change (chordRefFrameInvCLM v) 0 = v 0 - v 2
      simp [chordRefFrameInvCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    have h1 : (chordRefFrame.symm v) 1 = v 1 := by
      change (chordRefFrameInvCLM v) 1 = v 1
      simp [chordRefFrameInvCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three]
    have h2 : (chordRefFrame.symm v) 2 = v 2 := by
      change (chordRefFrameInvCLM v) 2 = v 2
      simp [chordRefFrameInvCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (v 0 + v 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  nlinarith [norm_nonneg (chordRefFrame.symm v), norm_nonneg v]

/-- **Non-vacuity witness for geometric frame-deflection uniqueness**: on the same $3 \times 3$
nonlinear quadratic system `chordCounterexampleLaw` whose global gRP is non-unique
(`grp_chord_independence_not_unique`), restricting to the ball $B(0, 1/100)$ and wave strengths
$(-1/100, 1/100)$ yields a genuine non-zero Lipschitz deflection ($\delta = 1/100 > 0$) relative
to the reference frame at the origin, and `existsUnique_grpSolution_of_frame_deflection` guarantees
a unique local gRP solution for the non-trivial endpoint $u_R \ne 0$ with all three families
active ($\zeta_0 = (1/200, 1/200, 1/200)$). -/
theorem grpSolution_frame_deflection_witness :
    let W := chordCounterexampleLocalWaveFamily (1 / 100) (by norm_num)
    let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 100)
    let uR : EuclideanSpace ℝ (Fin 3) :=
      (1 / 100 : ℝ) • EuclideanSpace.single 0 1 +
        (1 / 200 : ℝ) • EuclideanSpace.single 1 1 +
        (1 / 200 + 1 / 40000 : ℝ) • EuclideanSpace.single 2 1
    uR ≠ 0 ∧
    IsGRPSolution W 0 uR 0 ![1 / 200, 1 / 200, 1 / 200] ∧
    (∀ k : Fin 3, grpChain W 0 0 ![1 / 200, 1 / 200, 1 / 200] k.castSucc ∈ S) ∧
    ∃! ζ : Fin 3 → ℝ, IsGRPSolution W 0 uR 0 ζ ∧
      ∀ k : Fin 3, grpChain W 0 0 ζ k.castSucc ∈ S := by
  intro W S uR
  have hB_single : ∀ k : Fin 3, chordRefFrame (EuclideanSpace.single k 1) =
      match k with | 0 => mkVec3 1 0 0 | 1 => mkVec3 0 1 0 | 2 => mkVec3 1 0 1 := fun k ↦ by
    fin_cases k <;> (refine ext_vec3 ?_ ?_ ?_ <;>
      simp [chordRefFrame, chordRefFrameCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mkVec3])
  have hbranch_eq : ∀ k u z, grpBranch W 0 k u z = chordCounterexampleCurve k u z := fun k u z ↦ by
    simp [W, grpBranch, chordCounterexampleLocalWaveFamily]
  have hdom_eq : ∀ k u, grpBranchDomain W 0 k u = Set.Ioo (-(1 / 100 : ℝ)) (1 / 100) := fun k u ↦ by
    simp [W, grpBranchDomain, chordCounterexampleLocalWaveFamily]
  have hdeflect : ∀ k : Fin 3, ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      ∀ z₁ ∈ grpBranchDomain W 0 k u₁, ∀ z₂ ∈ grpBranchDomain W 0 k u₂,
      ‖(grpBranch W 0 k u₁ z₁ - u₁ - z₁ • chordRefFrame (EuclideanSpace.single k 1)) -
        (grpBranch W 0 k u₂ z₂ - u₂ - z₂ • chordRefFrame (EuclideanSpace.single k 1))‖ ≤
        (1 / 100 : ℝ) * (‖u₁ - u₂‖ + |z₁ - z₂|) := by
    intro k u₁ hu₁ u₂ hu₂ z₁ hz₁ z₂ hz₂
    rw [hdom_eq] at hz₁ hz₂
    rw [hbranch_eq, hbranch_eq, hB_single k]
    fin_cases k
    · dsimp only [Fin.zero_eta, Fin.isValue]
      have h0 : ∀ u z, chordCounterexampleCurve 0 u z - u - z • mkVec3 1 0 0 = 0 := fun u z ↦ by
        refine ext_vec3 ?_ ?_ ?_ <;>
          simp [chordCounterexampleCurve, chordCounterexampleEigenvec, mkVec3]
      rw [h0, h0, sub_self, norm_zero]
      positivity
    · dsimp only [Fin.mk_one, Fin.isValue]
      have h1 : ∀ u z, chordCounterexampleCurve 1 u z - u - z • mkVec3 0 1 0 =
          (z * u 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun u z ↦ by
        refine ext_vec3 ?_ ?_ ?_ <;>
          simp [chordCounterexampleCurve, chordCounterexampleEigenvec, mkVec3]
      rw [h1, h1, ← sub_smul, norm_smul, Real.norm_eq_abs,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 2, mul_one]
      have hz1_le : |z₁| ≤ 1 / 100 := (abs_lt.mpr hz₁).le
      have hu2_lt : ‖u₂‖ < 1 / 100 := by simpa [S] using mem_ball_zero_iff.mp hu₂
      have hu2_0 : |u₂ 0| ≤ 1 / 100 :=
        (show |u₂ 0| ≤ ‖u₂‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u₂ 0).trans
          hu2_lt.le
      have hdiff_0 : |u₁ 0 - u₂ 0| ≤ ‖u₁ - u₂‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u₁ - u₂) 0
      calc |z₁ * u₁ 0 - z₂ * u₂ 0|
        _ = |z₁ * (u₁ 0 - u₂ 0) + (z₁ - z₂) * u₂ 0| := by ring_nf
        _ ≤ |z₁ * (u₁ 0 - u₂ 0)| + |(z₁ - z₂) * u₂ 0| := abs_add_le _ _
        _ = |z₁| * |u₁ 0 - u₂ 0| + |z₁ - z₂| * |u₂ 0| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 100 : ℝ) * ‖u₁ - u₂‖ + |z₁ - z₂| * (1 / 100 : ℝ) := by gcongr
        _ = (1 / 100 : ℝ) * (‖u₁ - u₂‖ + |z₁ - z₂|) := by ring
    · dsimp only [Fin.reduceFinMk, Fin.isValue]
      have h2 : ∀ u z, chordCounterexampleCurve 2 u z - u - z • mkVec3 1 0 1 = 0 := fun u z ↦ by
        refine ext_vec3 ?_ ?_ ?_ <;>
          simp [chordCounterexampleCurve, chordCounterexampleEigenvec, mkVec3]
      rw [h2, h2, sub_self, norm_zero]
      positivity
  have hsmall : (1 / 100 : ℝ) *
      (‖(chordRefFrame.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ *
        ((3 : ℕ) : ℝ) * (1 + (1 + (1 / 100 : ℝ)) ^ 3 *
          (‖(chordRefFrame : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ +
            (1 / 100 : ℝ)) * ((3 : ℕ) : ℝ))) < 1 := by
    have h1 := norm_chordRefFrame_le
    have h2 := norm_chordRefFrame_symm_le
    calc (1 / 100 : ℝ) *
          (‖(chordRefFrame.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ *
            ((3 : ℕ) : ℝ) * (1 + (1 + (1 / 100 : ℝ)) ^ 3 *
              (‖(chordRefFrame : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ +
                (1 / 100 : ℝ)) * ((3 : ℕ) : ℝ)))
      _ ≤ (1 / 100 : ℝ) * (2 * ((3 : ℕ) : ℝ) * (1 + (1 + (1 / 100 : ℝ)) ^ 3 *
            (2 + (1 / 100 : ℝ)) * ((3 : ℕ) : ℝ))) := by gcongr
      _ < 1 := by norm_num
  let ζ₀ : Fin 3 → ℝ := ![1 / 200, 1 / 200, 1 / 200]
  have hc1 : grpChain W 0 0 ζ₀ 1 = mkVec3 (1 / 200) 0 0 := by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, grpChain_succ,
      show (0 : Fin 3).castSucc = 0 from rfl, grpChain_zero, hbranch_eq]
    refine ext_vec3 ?_ ?_ ?_ <;>
      simp [ζ₀, chordCounterexampleCurve, chordCounterexampleEigenvec, mkVec3]
  have hc2 : grpChain W 0 0 ζ₀ 2 = mkVec3 (1 / 200) (1 / 200) (1 / 40000) := by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, grpChain_succ, hbranch_eq]
    change chordCounterexampleCurve 1 (grpChain W 0 0 ζ₀ 1) (ζ₀ 1) = _
    rw [hc1]
    refine ext_vec3 ?_ ?_ ?_ <;>
      simp [ζ₀, chordCounterexampleCurve, chordCounterexampleEigenvec, mkVec3]; norm_num
  have hsol₀ : IsGRPSolution W 0 uR 0 ζ₀ := by
    refine ⟨by simp, fun k ↦ ?_, ?_⟩
    · rw [grpBranchMem, hdom_eq]
      fin_cases k <;> simp [ζ₀] <;> norm_num
    · rw [show Fin.last 3 = (2 : Fin 3).succ from rfl, grpChain_succ, hbranch_eq]
      change chordCounterexampleCurve 2 (grpChain W 0 0 ζ₀ 2) (ζ₀ 2) = uR
      rw [hc2]
      refine ext_vec3 ?_ ?_ ?_ <;>
        simp [ζ₀, uR, chordCounterexampleCurve, chordCounterexampleEigenvec, mkVec3] <;> norm_num
  have hS₀ : ∀ k : Fin 3, grpChain W 0 0 ζ₀ k.castSucc ∈ S := by
    intro k
    fin_cases k
    · change grpChain W 0 0 ζ₀ 0 ∈ S
      rw [grpChain_zero]
      exact Metric.mem_ball_self (by norm_num)
    · change grpChain W 0 0 ζ₀ 1 ∈ S
      rw [hc1, mem_ball_zero_iff]
      have hsq : ‖mkVec3 (1 / 200) 0 0‖ ^ 2 < (1 / 100 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, mkVec3_zero, mkVec3_one,
          mkVec3_two]
        norm_num
      nlinarith [norm_nonneg (mkVec3 (1 / 200) 0 0)]
    · change grpChain W 0 0 ζ₀ 2 ∈ S
      rw [hc2, mem_ball_zero_iff]
      have hsq : ‖mkVec3 (1 / 200) (1 / 200) (1 / 40000)‖ ^ 2 < (1 / 100 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, mkVec3_zero, mkVec3_one,
          mkVec3_two]
        norm_num
      nlinarith [norm_nonneg (mkVec3 (1 / 200) (1 / 200) (1 / 40000))]
  have huR_ne : uR ≠ 0 := fun h ↦ by
    have h0 := congrArg (· (0 : Fin 3)) h
    simp [uR] at h0
  exact ⟨huR_ne, hsol₀, hS₀,
    existsUnique_grpSolution_of_frame_deflection W 0 chordRefFrame S (by norm_num) hdeflect hsmall
      ⟨ζ₀, hsol₀, hS₀⟩⟩

/-- Left bounding speed of a $k$-wave. -/
@[expose] noncomputable def grpWaveLeftSpeed {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (w : Fin N → ℝ) (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : ℝ :=
  if w k = 0 ∧ ζ < 0 then W.shockSpeed k u ζ else L.eigenval k u

/-- Right bounding speed of a $k$-wave. -/
@[expose] noncomputable def grpWaveRightSpeed {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (w : Fin N → ℝ) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : ℝ :=
  if w k = 0 ∧ ζ < 0 then W.shockSpeed k u ζ else L.eigenval k (grpBranch W w k u ζ)

theorem grpWaveLeftSpeed_def {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (w : Fin N → ℝ) (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    grpWaveLeftSpeed W w k u ζ =
      if w k = 0 ∧ ζ < 0 then W.shockSpeed k u ζ else L.eigenval k u := rfl

theorem grpWaveRightSpeed_def {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (w : Fin N → ℝ) (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    grpWaveRightSpeed W w k u ζ =
      if w k = 0 ∧ ζ < 0 then W.shockSpeed k u ζ else L.eigenval k (grpBranch W w k u ζ) := rfl

/-- **Wave-speed non-overlap across families $k < k'$** at a common intermediate level. -/
theorem grpWaveRightSpeed_lt_grpWaveLeftSpeed {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (hpure : L.HasPureFieldTypes) (hlax : L.HasExtendedLax)
    {w : Fin N → ℝ} {k k' : Fin N} (hkk' : k < k')
    {u_l : EuclideanSpace ℝ (Fin N)} (hu_l : u_l ∈ L.domain) {ζ₁ ζ₂ : ℝ}
    (hζ₁ : grpBranchMem W w k u_l ζ₁) (hζ₂ : grpBranchMem W w k' (grpBranch W w k u_l ζ₁) ζ₂) :
    grpWaveRightSpeed W w k u_l ζ₁ < grpWaveLeftSpeed W w k' (grpBranch W w k u_l ζ₁) ζ₂ := by
  let u_m := grpBranch W w k u_l ζ₁
  have hu_m : u_m ∈ L.domain := grpBranch_mem_domain W w k hu_l hζ₁
  have hR_cases : grpWaveRightSpeed W w k u_l ζ₁ = L.eigenval k u_m ∨
      L.IsLaxShock k u_l u_m (grpWaveRightSpeed W w k u_l ζ₁) := by
    by_cases hc : w k = 0 ∧ ζ₁ < 0
    · rcases hpure k with hgnl | hld
      · right; simpa [grpWaveRightSpeed, u_m, grpBranch, hc.1, hc.2] using
          W.isLaxShock_elemCurve_of_neg k hgnl u_l hu_l ζ₁
            (by simpa [grpBranchMem, grpBranchDomain, hc.1] using hζ₁) hc.2
      · left; obtain ⟨hd, hce⟩ := W.elemCurve_eq_simpleCurve_of_linearlyDegenerate k hld u_l hu_l
        have hmS : ζ₁ ∈ W.simpleDomain k u_l := by
          rw [← hd]; simpa [grpBranchMem, grpBranchDomain, hc.1] using hζ₁
        simp only [grpWaveRightSpeed, u_m, grpBranch, hc.1, hc.2, and_self, ↓reduceIte,
          (hce ζ₁ hmS).1, (hce ζ₁ hmS).2]
        exact (W.eigenval_simpleCurve_eq_of_isLinearlyDegenerate hld hu_l hmS).symm
    · left; simp [grpWaveRightSpeed, hc, u_m]
  have hL_cases : grpWaveLeftSpeed W w k' u_m ζ₂ = L.eigenval k' u_m ∨
      L.IsLaxShock k' u_m (grpBranch W w k' u_m ζ₂) (grpWaveLeftSpeed W w k' u_m ζ₂) := by
    by_cases hc : w k' = 0 ∧ ζ₂ < 0
    · rcases hpure k' with hgnl | hld
      · right; simpa [grpWaveLeftSpeed, grpBranch, hc.1, hc.2] using
          W.isLaxShock_elemCurve_of_neg k' hgnl u_m hu_m ζ₂
            (by simpa [grpBranchMem, grpBranchDomain, hc.1] using hζ₂) hc.2
      · left; obtain ⟨hd, hce⟩ := W.elemCurve_eq_simpleCurve_of_linearlyDegenerate k' hld u_m hu_m
        have hmS : ζ₂ ∈ W.simpleDomain k' u_m := by
          rw [← hd]; simpa [grpBranchMem, grpBranchDomain, hc.1] using hζ₂
        simp [grpWaveLeftSpeed, hc.1, hc.2, (hce ζ₂ hmS).2]
    · left; simp [grpWaveLeftSpeed, hc]
  rcases hR_cases with hR | hR <;> rcases hL_cases with hL | hL
  · rw [hR, hL]; exact L.strictly_hyperbolic u_m hu_m hkk'
  · rw [hR]; exact hL.2.2.2.1 k hkk'
  · rw [hL]; exact hR.2.2.2.2 k' hkk'
  · exact hlax u_m hu_m k k' hkk' u_l (grpBranch W w k' u_m ζ₂) _ _ hR hL

/-- Wave-speed non-overlap across zero-strength skipped families $k < j < k'$ along `grpChain`. -/
theorem grpChain_waveSpeed_lt_of_zero_intermediate {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (hpure : L.HasPureFieldTypes) (hlax : L.HasExtendedLax)
    {w : Fin N → ℝ} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {k k' : Fin N} (hkk' : k < k') (hzero : ∀ j : Fin N, k < j → j < k' → ζ j = 0) :
    grpWaveRightSpeed W w k (grpChain W w uL ζ k.castSucc) (ζ k) <
      grpWaveLeftSpeed W w k' (grpChain W w uL ζ k'.castSucc) (ζ k') := by
  have hconst : ∀ m (hm : k.val + 1 ≤ m) (hm' : m ≤ k'.val),
      grpChain W w uL ζ ⟨m, Nat.lt_succ_of_le (hm'.trans k'.isLt.le)⟩ =
        grpChain W w uL ζ k.succ := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm hm'; rcases eq_or_lt_of_le hm with heq | hlt
      · congr 1; exact Fin.ext heq.symm
      · let j : Fin N := ⟨m, by omega⟩
        change grpChain W w uL ζ j.succ = grpChain W w uL ζ k.succ
        rw [grpChain_succ, hzero j (Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ hlt))
          (Fin.lt_def.mpr hm'), grpBranch_zero W w j (grpChain_mem_domain W w huL hζ j.castSucc)]
        exact ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hm')
  have heq : grpChain W w uL ζ k'.castSucc =
      grpBranch W w k (grpChain W w uL ζ k.castSucc) (ζ k) :=
    (hconst k'.val (Nat.succ_le_of_lt hkk') le_rfl).trans (grpChain_succ W w uL ζ k)
  rw [heq]
  exact grpWaveRightSpeed_lt_grpWaveLeftSpeed W hpure hlax hkk'
    (grpChain_mem_domain W w huL hζ k.castSucc) (hζ k) (heq ▸ hζ k')

end ChordCounterexampleAndUniqueness

end Papers.arxiv_2411_09086
