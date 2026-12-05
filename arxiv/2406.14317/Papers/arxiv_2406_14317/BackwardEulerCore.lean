module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.Defs
public import Papers.arxiv_2406_14317.FluxLemmas
public import Papers.arxiv_2406_14317.DGSEMAlgebra

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import PaperLib.Topology.FixedPoint.TychonoffBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination

/-!
# Backward Euler Implicit DGSEM Core Fixed-Point and Entropy Engine

Foundational helpers, generic backward Euler fixed-point existence (`exists_backwardEuler_gen`),
convex-combination entropy stability (`backwardEuler_entropy_gen`), and two-point EC Riemann-fan
decompositions (`ecTwoPt_vol`) for `arXiv:2406.14317` (Section 3). All declarations rely only on
standard Lean axioms.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - `th:exist_uniq_sol_BE_GV` existence (L591–645), `th:ES_sol_BE_GV` (L764–794),
  - `rk:square_entropy2` (L802–804).
- See `Papers/arxiv-2406.14317/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev DGField (K : Type*) (p : ℕ) := K → Fin (p + 1) → Fin (p + 1) → ℝ

/-! ### 1. Matrix Ratio Identities and Uniform Entropy/Flux Helpers -/

section Helpers

private lemma gllDiffMatrix_div_weight_eq_neg_transpose {p : ℕ} (hp : 1 ≤ p)
    {k l : Fin (p + 1)} (hne : k ≠ l) :
    gllDiffMatrix p k l / gllRefWeights p l = -(gllDiffMatrix p l k / gllRefWeights p k) := by
  have hent := congrArg (fun M : Matrix _ _ ℝ ↦ M k l) (gll_sbp_identity hp)
  simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
    sbpBoundaryOp_apply_of_ne (by omega : 2 ≤ p + 1) hne] at hent
  rw [← neg_div, div_eq_div_iff (gllRefWeights_pos hp l).ne' (gllRefWeights_pos hp k).ne']
  linarith

/-- Because `Q^p + (Q^p)^T = diag(-1, 0, ..., 0, 1)`, off-diagonal entries satisfy
`|D^p_{kl}| / ω_l = |D^p_{lk}| / ω_k`, so `maxOffDiagDiffRatio p` equals the transpose ratio
`max_{k ≠ l} |D^p_{lk}| / ω_k`. -/
theorem maxOffDiagDiffRatio_eq_transpose_ratio {p : ℕ} (hp : 1 ≤ p) :
    maxOffDiagDiffRatio p =
      (((Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))).sup fun kl ↦
        if kl.1 ≠ kl.2 then
          ‖gllDiffMatrix p kl.2 kl.1 / gllRefWeights p kl.1‖₊
        else 0 : ℝ≥0) : ℝ) := by
  rw [maxOffDiagDiffRatio_def]; congr 1; refine Finset.sup_congr rfl fun kl _ ↦ ?_
  split_ifs with hne
  · rw [gllDiffMatrix_div_weight_eq_neg_transpose hp hne, nnNorm_neg]
  · rfl

/-- Strict positivity `0 < maxOffDiagDiffRatio p` for `1 ≤ p`. -/
theorem maxOffDiagDiffRatio_gt_zero {p : ℕ} (hp : 1 ≤ p) : 0 < maxOffDiagDiffRatio p := by
  have hSBP := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 0) (gll_sbp_identity hp)
  simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
    sbpBoundaryOp_apply_of_two_le (by omega : 2 ≤ p + 1)] at hSBP
  have h00 : gllDiffMatrix p 0 0 ≠ 0 := fun h ↦ by rw [h] at hSBP; simp at hSBP
  obtain ⟨l, hl0, hDl⟩ : ∃ l : Fin (p + 1), l ≠ 0 ∧ gllDiffMatrix p 0 l ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact h00 ((Finset.sum_eq_single 0 (fun l _ hl ↦ hnone l hl)
      (fun h ↦ absurd (Finset.mem_univ 0) h)).symm.trans (sum_gllDiffMatrix_row p 0))
  exact (div_pos (abs_pos.mpr hDl) (gllRefWeights_pos hp l)).trans_le
    (div_le_maxOffDiagDiffRatio hp hl0.symm)

private lemma entropyVar_sub_eq_deriv2_mul_Icc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M a b : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) (hne : a ≠ b) :
    ∃ c ∈ Set.Icc m M, entropyVar ϑ a - entropyVar ϑ b = deriv (deriv ϑ) c * (a - b) := by
  wlog hlt : b < a generalizing a b
  · obtain ⟨c, hc, hce⟩ := this hb ha hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)
    exact ⟨c, hc, by linarith⟩
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (entropyVar ϑ) (deriv (deriv ϑ))
    hlt (continuous_entropyVar hϑ).continuousOn fun x _ ↦ hasDerivAt_entropyVar hϑ x
  exact ⟨c, ⟨hb.1.trans hc.1.le, hc.2.le.trans ha.2⟩,
    by rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]⟩

/-- Uniform strictly positive lower bound `0 < βMin ≤ 1 / 4` on `betaEC ϑ uL uR` for
`uL, uR ∈ [m, M]`. -/
theorem exists_betaEC_pos_lower_bound {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M : ℝ} (hmM : m ≤ M) :
    ∃ βMin : ℝ, 0 < βMin ∧ βMin ≤ 1 / 4 ∧
      ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, βMin ≤ betaEC ϑ uL uR := by
  have hc2 := (continuous_deriv2_entropy hϑ).continuousOn (s := Set.Icc m M)
  obtain ⟨uMin, _, huMin⟩ := isCompact_Icc.exists_isMinOn ⟨m, left_mem_Icc.mpr hmM⟩ hc2
  obtain ⟨uMax, huMax_m, huMax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, left_mem_Icc.mpr hmM⟩ hc2
  set cMin := deriv (deriv ϑ) uMin; set cMax := deriv (deriv ϑ) uMax
  have hcMin : 0 < cMin := ((isStrictConvexEntropy_iff ϑ).mp hϑ).2 uMin
  have hc_le : cMin ≤ cMax := huMin huMax_m; have hcMax : 0 < cMax := hcMin.trans_le hc_le
  have hβ_le : cMin / (4 * cMax) ≤ 1 / 4 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith [hc_le])
  refine ⟨cMin / (4 * cMax), by positivity, hβ_le, fun uL huL uR huR ↦ ?_⟩
  by_cases heq : uL = uR; · subst heq; rw [betaEC_self]; exact hβ_le
  rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
  let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
  have hgi := (((continuousOn_entropyInv_comp hϑ uL uR).sub
    (continuousOn_const (c := uL))).div_const (uR - uL)).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      θ * (cMin / cMax) ≤ (wFn θ - uL) / (uR - uL) := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · dsimp only [wFn]
      rw [show (0 : ℝ) * entropyVar ϑ uR + (1 - 0) * entropyVar ϑ uL = entropyVar ϑ uL by ring,
        entropyInv_entropyVar hϑ]
      simp
    have hw_eq : entropyVar ϑ (wFn θ) - entropyVar ϑ uL =
        θ * (entropyVar ϑ uR - entropyVar ϑ uL) := by
      dsimp only [wFn]; rw [entropyVar_entropyInv_convexComb (uL := uL) hϑ hθ]; ring
    have hw_ne : wFn θ ≠ uL := fun h ↦ by
      rw [h, sub_self] at hw_eq
      exact mul_ne_zero hθ_pos.ne' (sub_ne_zero.mpr
        ((strictMono_entropyVar hϑ).injective.ne (Ne.symm heq))) hw_eq.symm
    obtain ⟨c1, hc1_m, hc1_e⟩ := entropyVar_sub_eq_deriv2_mul_Icc hϑ huR huL (Ne.symm heq)
    obtain ⟨c2, hc2_m, hc2_e⟩ := entropyVar_sub_eq_deriv2_mul_Icc hϑ
      (Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ)) huL hw_ne
    have hc2_pos := ((isStrictConvexEntropy_iff ϑ).mp hϑ).2 c2
    rw [show (wFn θ - uL) / (uR - uL) = θ * (deriv (deriv ϑ) c1 / deriv (deriv ϑ) c2) by
      rw [hc1_e, hc2_e] at hw_eq
      field_simp [sub_ne_zero.mpr (Ne.symm heq), hc2_pos.ne'] at hw_eq ⊢; linarith]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (((isStrictConvexEntropy_iff ϑ).mp hϑ).2
      c1).le (huMin hc1_m) hc2_pos (huMax hc2_m)) hθ.1
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun θ : ℝ ↦ θ * (cMin / cMax)).intervalIntegrable 0 1) hgi hpt
  rw [intervalIntegral.integral_mul_const, show ∫ θ in (0 : ℝ)..1, θ = 1 / 2 by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (1 / 2 : ℝ) * (t * t))
      (fun x _ ↦ (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)).congr_deriv
        (by dsimp [id]; ring)) ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)]
    norm_num] at hmono
  exact (mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq' (by ring)

/-- A `0`-Lipschitz physical flux is constant on `[m, M]`. -/
theorem flux_eq_of_lipschitz_zero {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M u v : ℝ}
    (hf : IsFluxLipschitzOn f m M 0) (hu : u ∈ Set.Icc m M) (hv : v ∈ Set.Icc m M) :
    f u = f v :=
  sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa using norm_flux_sub_le_of_isFluxLipschitzOn hf hv hu))

/-- For any smooth entropy pair `(η, q)`, if `f` is `0`-Lipschitz on `[m, M]`, then `q` is
constant on `[m, M]`. -/
theorem smoothEntropy_q_eq_of_lipschitz_zero {f q : ℝ → EuclideanSpace ℝ (Fin 2)} {m M : ℝ}
    {η : ℝ → ℝ} (hf : IsFluxLipschitzOn f m M 0) (hPair : IsSmoothEntropyPair f m M η q)
    {u v : ℝ} (hu : u ∈ Set.Icc m M) (hv : v ∈ Set.Icc m M) : q u = q v := by
  obtain ⟨hcd, _, hq⟩ := (isSmoothEntropyPair_iff f m M η q).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hqb := hq v hv u hu
  rw [flux_eq_of_lipschitz_zero hf hu hv, intervalIntegral.integral_congr
      (g := fun w ↦ deriv (deriv η) w • f v) fun w hw ↦ by
        rw [flux_eq_of_lipschitz_zero hf (Set.uIcc_subset_Icc hv hu hw) hv],
    intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      ((hcd1.continuous_deriv le_rfl).intervalIntegrable v u), sub_smul] at hqb
  exact sub_eq_zero.mp (by rw [hqb]; abel)

private lemma continuousOn_hIf_of_mono {f : ℝ → Vec2} {m M L₁ L₂ : ℝ}
    {hIf : ℝ → ℝ → Vec2 → ℝ} (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : Vec2} (hn : ‖n‖ = 1) :
    ContinuousOn (fun x : ℝ × ℝ ↦ hIf x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M) := by
  have hS := hMono.toScalar hn; rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL : 0 < L₁ + L₂ + 1 := by linarith [hS.nonneg_left, hS.nonneg_right]
  refine ⟨ε / (L₁ + L₂ + 1), div_pos hε hL, fun {y} hy hdist ↦ ?_⟩
  have hd1 : |y.1 - x.1| ≤ dist y x := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |y.2 - x.2| ≤ dist y x := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have htri := (abs_sub_le (hIf y.1 y.2 n) (hIf x.1 y.2 n) (hIf x.1 x.2 n)).trans
    (add_le_add (hS.lip_left hy.1 hx.1 hy.2) (hS.lip_right hx.1 hy.2 hx.2))
  have hlt := (mul_lt_mul_of_pos_right (lt_add_one (L₁ + L₂)) (div_pos hε hL)).trans_eq
    (mul_div_cancel₀ ε hL.ne')
  rw [Real.dist_eq]; nlinarith [dist_nonneg (x := y) (y := x), hS.nonneg_left, hS.nonneg_right]

/-- Strict positivity of every nodal volume Jacobian `mesh.jac κ i j`. -/
theorem dgsemCellJac_pos {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (κ : K) (i j : Fin (p + 1)) : 0 < mesh.jac κ i j :=
  lt_of_lt_of_le (by positivity [mesh.β_pos, mesh.h_pos]) (mesh.jac_lower κ i j)

/-- Expresses `∑_{i,j} ω_i ω_j J_κ^{ij} (A_κ^{ij} - B_κ^{ij}) / dt` in terms of
`dgsemCellAverage`. -/
theorem sum_weights_jac_sub_div_dt {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (κ : K)
    (dt : ℝ) (A B : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * ((A κ i j - B κ i j) / dt) =
      (dgsemCellMeasure mesh κ / dt) *
        (dgsemCellAverage mesh κ A - dgsemCellAverage mesh κ B) := by
  have hvol := (dgsemCellMeasure_pos mesh κ).ne'
  rw [dgsemCellAverage_def, dgsemCellAverage_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hvol]

/-- Monotonicity of `entropyRatioBound ϑ` under interval inclusion `[m', M'] ⊆ [m, M]`. -/
theorem entropyRatioBound_mono {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m m' M' M : ℝ} (hsub : Set.Icc m' M' ⊆ Set.Icc m M) :
    entropyRatioBound ϑ m' M' ≤ entropyRatioBound ϑ m M := by
  by_cases hmM' : m' < M'
  · rw [entropyRatioBound_def, entropyRatioBound_def]
    exact csSup_le_csSup (bddAbove_entropyRatioSet hϑ m M)
      ⟨_, M', right_mem_Icc.mpr hmM'.le, m', left_mem_Icc.mpr hmM'.le, hmM'.ne', rfl⟩
      fun r ⟨uR, huR, uL, huL, hne, hr⟩ ↦ ⟨uR, hsub huR, uL, hsub huL, hne, hr⟩
  · rw [entropyRatioBound_def, show { r : ℝ | ∃ uR ∈ Set.Icc m' M', ∃ uL ∈ Set.Icc m' M',
        uR ≠ uL ∧ r = deriv (deriv ϑ) uR * (uR - uL) /
          (entropyVar ϑ uR - entropyVar ϑ uL) } = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun r ⟨_, huR, _, huL, hne, _⟩ ↦
        hne (le_antisymm (huR.2.trans ((not_lt.mp hmM').trans huL.1))
          (huL.2.trans ((not_lt.mp hmM').trans huR.1))), Real.sSup_empty]
    exact entropyRatioBound_nonneg hϑ m M

/-- Restriction of `IsFluxLipschitzOn` to a subinterval `[m', M'] ⊆ [m, M]`. -/
theorem isFluxLipschitzOn_mono_Icc {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m m' M' M Lf : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) (hsub : Set.Icc m' M' ⊆ Set.Icc m M) :
    IsFluxLipschitzOn f m' M' Lf :=
  let h := (isFluxLipschitzOn_iff f m M Lf).mp hf
  (isFluxLipschitzOn_iff f m' M' Lf).mpr ⟨h.1, fun _ hL _ hR ↦ h.2 _ (hsub hL) _ (hsub hR)⟩

/-- Restriction of `IsECFlux` to a subinterval `[m', M'] ⊆ [m, M]`. -/
theorem isECFlux_mono_Icc {ϑ : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m m' M' M : ℝ}
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hIsEC : IsECFlux ϑ f m M hEc)
    (hsub : Set.Icc m' M' ⊆ Set.Icc m M) : IsECFlux ϑ f m' M' hEc :=
  let h := (isECFlux_iff ϑ f m M hEc).mp hIsEC
  (isECFlux_iff ϑ f m' M' hEc).mpr
    ⟨fun _ hu ↦ h.1 _ (hsub hu), fun _ hL _ hR ↦ h.2 _ (hsub hL) _ (hsub hR)⟩

/-- Restriction of `IsMonotoneInterfaceFlux` to a subinterval `[m', M'] ⊆ [m, M]`. -/
theorem isMonotoneInterfaceFlux_mono_Icc {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m m' M' M L₁ L₂ : ℝ} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hsub : Set.Icc m' M' ⊆ Set.Icc m M) : IsMonotoneInterfaceFlux f m' M' L₁ L₂ hIf :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (isMonotoneInterfaceFlux_iff f m M L₁ L₂ hIf).mp hMono
  (isMonotoneInterfaceFlux_iff f m' M' L₁ L₂ hIf).mpr ⟨h1, h2, fun _ hu ↦ h3 _ (hsub hu),
    fun _ hL _ hR ↦ h4 _ (hsub hL) _ (hsub hR), fun n hn _ hR ↦ (h5 n hn _ (hsub hR)).mono hsub,
    fun n hn _ hL ↦ (h6 n hn _ (hsub hL)).mono hsub,
    fun n hn _ h1' _ h2' _ hR ↦ h7 n hn _ (hsub h1') _ (hsub h2') _ (hsub hR),
    fun n hn _ hL _ h1' _ h2' ↦ h8 n hn _ (hsub hL) _ (hsub h1') _ (hsub h2')⟩

/-- Congruence of `IsBackwardEulerDGSEMSolution` under two volume fluxes agreeing on `[m, M]`. -/
theorem isBackwardEulerDGSEMSolution_congr_hEc {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (hEc₁ hEc₂ hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {m M dt : ℝ} {d : K → ℝ} {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hMem : ∀ κ : K, ∀ i j : Fin (p + 1), U κ i j ∈ Set.Icc m M)
    (heq : ∀ a ∈ Set.Icc m M, ∀ b ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2),
      hEc₁ a b n = hEc₂ a b n) :
    IsBackwardEulerDGSEMSolution mesh f hEc₁ hIf dt d UPrev U ↔
      IsBackwardEulerDGSEMSolution mesh f hEc₂ hIf dt d UPrev U := by
  simp only [isBackwardEulerDGSEMSolution_iff]; refine forall₃_congr fun κ i j ↦ ?_
  have hr : dgsemResidual mesh f hEc₁ hIf U κ i j = dgsemResidual mesh f hEc₂ hIf U κ i j := by
    simp only [dgsemResidual_def]; congr 2; congr 1 <;> congr 1 <;>
      exact Finset.sum_congr rfl fun k _ ↦ by rw [heq _ (hMem κ i j) _ (hMem κ _ _)]
  rw [hr]

private lemma continuousOn_sum' {ι α : Type*} [Fintype ι] [TopologicalSpace α] {s : Set α}
    (g : ι → α → ℝ) (hg : ∀ i, ContinuousOn (g i) s) : ContinuousOn (fun x ↦ ∑ i, g i x) s := by
  classical
  have h := Finset.sum_induction (s := Finset.univ) g (fun f ↦ ContinuousOn f s)
    (fun _ _ a b ↦ a.add b) continuousOn_const fun i _ ↦ hg i
  rwa [show (∑ i, g i) = fun x ↦ ∑ i, g i x from funext fun x ↦ Finset.sum_apply x _ g] at h

/-- Sign factor `sgn ∈ {1, -1}` satisfying `sgn * |D| = D`, `sgn • n ≠ 0`, and `‖sgn • n‖ = ‖n‖`.
-/
theorem sgn_smul_props (D : ℝ) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    let sgn : ℝ := if 0 ≤ D then (1 : ℝ) else -1
    sgn * |D| = D ∧ sgn • n ≠ 0 ∧ ‖sgn • n‖ = ‖n‖ := by
  refine ⟨?_, smul_ne_zero (by split_ifs <;> norm_num) hn,
    by rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp⟩
  split_ifs with h <;>
    [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]]

/-- Off-diagonal bound `|D^p_{kl}| ≤ maxOffDiagDiffRatio p * ω_l`. -/
theorem div_maxOffDiagDiffRatio_mul {p : ℕ} (hp : 1 ≤ p) (k l : Fin (p + 1))
    (hkl : k ≠ l) : |gllDiffMatrix p k l| ≤ maxOffDiagDiffRatio p * gllRefWeights p l :=
  (div_le_iff₀ (gllRefWeights_pos hp l)).mp (div_le_maxOffDiagDiffRatio hp hkl)

private lemma sum_mul_Icc_bounds {ι : Type*} [Fintype ι] (a b : ι → ℝ) {m M : ℝ}
    (h : ∀ t, a t * m ≤ b t ∧ b t ≤ a t * M) :
    (∑ t, a t) * m ≤ ∑ t, b t ∧ ∑ t, b t ≤ (∑ t, a t) * M := by
  simp_rw [Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun t _ ↦ (h t).1, Finset.sum_le_sum fun t _ ↦ (h t).2⟩

end Helpers

/-! ### 2. Generic Backward Euler Fixed-Point and Entropy Engine -/

section CoreEngine

/-- Directional fixed-point coefficient `(dt / J) * dk * ωk * nNorm / (2 * βMin)`. -/
noncomputable def beCoeffDir (dt J dk ωk βMin nNorm : ℝ) : ℝ :=
  (dt / J) * dk * ωk * nNorm / (2 * βMin)

theorem beCoeffDir_def (dt J dk ωk βMin nNorm : ℝ) :
    beCoeffDir dt J dk ωk βMin nNorm = (dt / J) * dk * ωk * nNorm / (2 * βMin) := by rfl

@[simp, grind =]
theorem beCoeffDir_apply (dt J dk ωk βMin nNorm : ℝ) :
    beCoeffDir dt J dk ωk βMin nNorm = (dt / J) * dk * ωk * nNorm / (2 * βMin) := by rfl

private noncomputable def beCoeffB {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (dt αIf : ℝ) (κ : K) (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
  if (i, j) = edgeNode p e k then 2 * dt * αIf * gllRefWeights p k * mesh.faceJac κ e k /
    (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j) else 0

/-- Directional fixed-point numerator term `beCoeffDir * uL - (dt / J) * (2 * D * (hEc uL uR n -
⟪f uL, n⟫) + (ωk * dk * ‖n‖ / 2) * (uL - uR))`. -/
noncomputable def beTermDir (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt J dk ωk βMin D : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (uL uR : ℝ) : ℝ :=
  beCoeffDir dt J dk ωk βMin ‖n‖ * uL -
    (dt / J) * (2 * D * (hEc uL uR n - ⟪f uL, n⟫_ℝ) + (ωk * dk * ‖n‖ / 2) * (uL - uR))

theorem beTermDir_def (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt J dk ωk βMin D : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (uL uR : ℝ) :
    beTermDir f hEc dt J dk ωk βMin D n uL uR =
      beCoeffDir dt J dk ωk βMin ‖n‖ * uL -
        (dt / J) * (2 * D * (hEc uL uR n - ⟪f uL, n⟫_ℝ) +
          (ωk * dk * ‖n‖ / 2) * (uL - uR)) := by rfl

@[simp, grind =]
theorem beTermDir_apply (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt J dk ωk βMin D : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (uL uR : ℝ) :
    beTermDir f hEc dt J dk ωk βMin D n uL uR =
      beCoeffDir dt J dk ωk βMin ‖n‖ * uL -
        (dt / J) * (2 * D * (hEc uL uR n - ⟪f uL, n⟫_ℝ) +
          (ωk * dk * ‖n‖ / 2) * (uL - uR)) := by rfl

private noncomputable def beTermB {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (f : ℝ → Vec2) (hIf : ℝ → ℝ → Vec2 → ℝ) (dt αIf : ℝ) (U : DGField K p)
    (κ : K) (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
  if (i, j) = edgeNode p e k then beCoeffB mesh dt αIf κ i j e k * U κ i j -
    (dt * gllRefWeights p k * mesh.faceJac κ e k /
      (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j)) *
    (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
      ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ) else 0

private noncomputable def beDenom {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (dt : ℝ) (d : K → ℝ) (αIf βMin : ℝ) (κ : K) (i j : Fin (p + 1)) : ℝ :=
  1 + (∑ k : Fin (p + 1), if k = i then 0 else
      beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖mesh.nXi κ i k j‖) +
    (∑ k : Fin (p + 1), if k = j then 0 else
      beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖mesh.nEta κ i j k‖) +
    ∑ e : EdgeSide, ∑ k : Fin (p + 1), beCoeffB mesh dt αIf κ i j e k

private noncomputable def beNumer {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) (dt : ℝ) (d : K → ℝ) (αIf βMin : ℝ)
    (UPrev U : DGField K p) (κ : K) (i j : Fin (p + 1)) : ℝ :=
  UPrev κ i j +
    (∑ k : Fin (p + 1), if k = i then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
      (gllRefWeights p k) βMin (gllDiffMatrix p i k) (mesh.nXi κ i k j) (U κ i j) (U κ k j)) +
    (∑ k : Fin (p + 1), if k = j then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
      (gllRefWeights p k) βMin (gllDiffMatrix p j k) (mesh.nEta κ i j k) (U κ i j) (U κ i k)) +
    ∑ e : EdgeSide, ∑ k : Fin (p + 1), beTermB mesh f hIf dt αIf U κ i j e k

private noncomputable def beStepOp {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) (dt : ℝ) (d : K → ℝ) (αIf βMin : ℝ)
    (UPrev U : DGField K p) (κ : K) (i j : Fin (p + 1)) : ℝ :=
  beNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j / beDenom mesh dt d αIf βMin κ i j

private lemma beCoeffDir_nonneg {dt J dk ωk βMin nNorm : ℝ} (hdt : 0 < dt) (hJ : 0 < J)
    (hdk : 0 ≤ dk) (hωk : 0 < ωk) (hβ : 0 < βMin) (hn : 0 ≤ nNorm) :
    0 ≤ beCoeffDir dt J dk ωk βMin nNorm := by rw [beCoeffDir_def]; positivity

private lemma beCoeffB_nonneg {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) {dt αIf : ℝ}
    (hdt : 0 < dt) (hα : 0 < αIf) (κ : K) (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) :
    0 ≤ beCoeffB mesh dt αIf κ i j e k := by
  dsimp only [beCoeffB]; split_ifs
  · have := gllRefWeights_pos mesh.hp i; have := gllRefWeights_pos mesh.hp j
    have := gllRefWeights_pos mesh.hp k; have := mesh.faceJac_pos κ e k
    have := dgsemCellJac_pos mesh κ i j; positivity
  · exact le_rfl

private lemma beDenom_ge_one {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) {dt : ℝ} {d : K → ℝ}
    {αIf βMin : ℝ} (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf) (hβ : 0 < βMin)
    (κ : K) (i j : Fin (p + 1)) : 1 ≤ beDenom mesh dt d αIf βMin κ i j := by
  have hnn : ∀ (idx₀ k : Fin (p + 1)) (n : Vec2), 0 ≤ if k = idx₀ then 0 else
      beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖n‖ := fun _ k _ ↦ by
    split_ifs <;> [exact le_rfl; exact beCoeffDir_nonneg hdt (dgsemCellJac_pos mesh κ i j) (hd κ)
      (gllRefWeights_pos mesh.hp k) hβ (norm_nonneg _)]
  dsimp only [beDenom]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hnn i k (mesh.nXi κ i k j),
    Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hnn j k (mesh.nEta κ i j k),
    Finset.sum_nonneg (s := Finset.univ) fun e _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ beCoeffB_nonneg mesh hdt hα κ i j e k]

private lemma dgsemResidual_sub_metric_id {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) (U : DGField K p) (κ : K) (i j : Fin (p + 1)) :
    dgsemResidual mesh f hEc hIf U κ i j =
      (2 * gllRefWeights p j * ∑ k, stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
          (hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) - ⟪f (U κ i j), mesh.nXi κ i k j⟫_ℝ) +
        2 * gllRefWeights p i * ∑ k, stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k *
          (hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) - ⟪f (U κ i j), mesh.nEta κ i j k⟫_ℝ)) +
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), if (i, j) = edgeNode p e k then
        gllRefWeights p k * mesh.faceJac κ e k *
          (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
            ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ) else 0 := by
  have hm := congrArg (fun v ↦ 2 * gllRefWeights p i * gllRefWeights p j * ⟪f (U κ i j), v⟫_ℝ)
    (mesh.metric_id κ i j)
  simp only [inner_add_right, inner_zero_right, mul_zero, inner_sum, inner_smul_right,
    mul_add, Finset.mul_sum] at hm
  rw [dgsemResidual_def, mul_add]; congr 1
  have hz : (2 * gllRefWeights p j * ∑ k, stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
        ⟪f (U κ i j), mesh.nXi κ i k j⟫_ℝ) +
      (2 * gllRefWeights p i * ∑ k, stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k *
        ⟪f (U κ i j), mesh.nEta κ i j k⟫_ℝ) = 0 := by
    rw [← hm]; simp_rw [Finset.mul_sum, stiffnessMatrix_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith

private lemma beDir_diff_scaled {p : ℕ} (f : ℝ → Vec2) (hEc : ℝ → ℝ → Vec2 → ℝ)
    {dt J dk βMin wi wj : ℝ} (hJ : J ≠ 0) (hwi : wi ≠ 0) (hwj : wj ≠ 0)
    (idx₀ : Fin (p + 1)) (D : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2)
    (uSeq : Fin (p + 1) → ℝ) (hwi_eq : wi = gllRefWeights p idx₀)
    (hCons : hEc (uSeq idx₀) (uSeq idx₀) (n idx₀) = ⟪f (uSeq idx₀), n idx₀⟫_ℝ) :
    (∑ k, if k = idx₀ then 0 else beCoeffDir dt J dk (gllRefWeights p k) βMin ‖n k‖) *
        uSeq idx₀ - ∑ k, (if k = idx₀ then 0 else beTermDir f hEc dt J dk (gllRefWeights p k)
        βMin (D k) (n k) (uSeq idx₀) (uSeq k)) =
      (dt / (wi * wj * J)) * (2 * wj * ∑ k, (gllRefWeights p idx₀ * D k) *
          (hEc (uSeq idx₀) (uSeq k) (n k) - ⟪f (uSeq idx₀), n k⟫_ℝ) +
        dk * wi * wj * ∑ k, gllRefWeights p k / 2 * ‖n k‖ * (uSeq idx₀ - uSeq k)) := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h1 : ∑ k, ((if k = idx₀ then 0 else beCoeffDir dt J dk (gllRefWeights p k) βMin ‖n k‖) *
      uSeq idx₀ - if k = idx₀ then 0 else beTermDir f hEc dt J dk (gllRefWeights p k) βMin
        (D k) (n k) (uSeq idx₀) (uSeq k)) =
      (dt / J) * ∑ k, (2 * D k * (hEc (uSeq idx₀) (uSeq k) (n k) - ⟪f (uSeq idx₀), n k⟫_ℝ) +
        (gllRefWeights p k * dk * ‖n k‖ / 2) * (uSeq idx₀ - uSeq k)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [beTermDir_apply]; split_ifs with hk <;> [simp [hk, hCons]; ring]
  rw [h1, show (dt / J) = (dt / (wi * wj * J)) * (wi * wj) by field_simp [hwi, hwj, hJ],
    mul_assoc, Finset.mul_sum]
  congr 1; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by (try rw [← hwi_eq]); ring

private lemma beStepOp_fixedPt_iff {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) {m M dt : ℝ} {d : K → ℝ} {αIf βMin : ℝ}
    (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf) (hβ : 0 < βMin)
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : Vec2, hEc u u n = ⟪f u, n⟫_ℝ)
    (UPrev U : DGField K p) (hU : ∀ κ : K, ∀ i j : Fin (p + 1), U κ i j ∈ Set.Icc m M) :
    beStepOp mesh f hEc hIf dt d αIf βMin UPrev U = U ↔
      IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev U := by
  rw [isBackwardEulerDGSEMSolution_iff, show beStepOp mesh f hEc hIf dt d αIf βMin UPrev U = U ↔
      ∀ κ i j, beStepOp mesh f hEc hIf dt d αIf βMin UPrev U κ i j = U κ i j from
    ⟨fun h κ i j ↦ congrFun (congrFun (congrFun h κ) i) j, fun h ↦ funext₃ h⟩]
  refine forall₃_congr fun κ i j ↦ ?_; set J := mesh.jac κ i j; set u := U κ i j
  have hden := lt_of_lt_of_le one_pos (beDenom_ge_one mesh hdt hd hα hβ κ i j)
  have hwi := (gllRefWeights_pos mesh.hp i).ne'; have hwj := (gllRefWeights_pos mesh.hp j).ne'
  have hJ_ne : J ≠ 0 := (dgsemCellJac_pos mesh κ i j).ne'
  have hX := beDir_diff_scaled f hEc (dt := dt) (dk := d κ) (βMin := βMin) hJ_ne hwi hwj i
    (gllDiffMatrix p i) (mesh.nXi κ i · j) (U κ · j) rfl (hEc_cons u (hU κ i j) _)
  have hY := beDir_diff_scaled f hEc (dt := dt) (dk := d κ) (βMin := βMin) hJ_ne hwj hwi j
    (gllDiffMatrix p j) (mesh.nEta κ i j) (U κ i) rfl (hEc_cons u (hU κ i j) _)
  rw [mul_comm (gllRefWeights p j) (gllRefWeights p i)] at hY
  have hB : (∑ e, ∑ k, beCoeffB mesh dt αIf κ i j e k) * u -
      ∑ e, ∑ k, beTermB mesh f hIf dt αIf U κ i j e k =
      (dt / (gllRefWeights p i * gllRefWeights p j * J)) * ∑ e, ∑ k,
        if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
          (hIf u (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
            ⟪f u, mesh.faceNormal κ e k⟫_ℝ) else 0 := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [beTermB, beCoeffB]; split_ifs <;> [ring; simp]
  have hDiff : beDenom mesh dt d αIf βMin κ i j * u -
      beNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j =
      (dt / (gllRefWeights p i * gllRefWeights p j * J)) *
        (gllRefWeights p i * gllRefWeights p j * J * ((u - UPrev κ i j) / dt) +
          dgsemResidual mesh f hEc hIf U κ i j + dgsemGraphViscosity mesh d U κ i j) := by
    rw [show beDenom mesh dt d αIf βMin κ i j * u -
        beNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j = (u - UPrev κ i j) +
        ((∑ k, if k = i then 0 else beCoeffDir dt J (d κ) (gllRefWeights p k) βMin
          ‖mesh.nXi κ i k j‖) * u - ∑ k, if k = i then 0 else beTermDir f hEc dt J (d κ)
          (gllRefWeights p k) βMin (gllDiffMatrix p i k) (mesh.nXi κ i k j) u (U κ k j)) +
        ((∑ k, if k = j then 0 else beCoeffDir dt J (d κ) (gllRefWeights p k) βMin
          ‖mesh.nEta κ i j k‖) * u - ∑ k, if k = j then 0 else beTermDir f hEc dt J (d κ)
          (gllRefWeights p k) βMin (gllDiffMatrix p j k) (mesh.nEta κ i j k) u (U κ i k)) +
        ((∑ e, ∑ k, beCoeffB mesh dt αIf κ i j e k) * u -
          ∑ e, ∑ k, beTermB mesh f hIf dt αIf U κ i j e k) by
        dsimp only [beDenom, beNumer, u, J]; ring, hX, hY, hB]
    conv_lhs => rw [show u - UPrev κ i j = (dt / (gllRefWeights p i * gllRefWeights p j * J)) *
      (gllRefWeights p i * gllRefWeights p j * J * ((u - UPrev κ i j) / dt)) by
      field_simp [hdt.ne', hwi, hwj, hJ_ne]]
    rw [← mul_add, ← mul_add, ← mul_add]; congr 1
    rw [dgsemResidual_sub_metric_id, dgsemGraphViscosity_def]; simp_rw [stiffnessMatrix_apply]
    have hG : (d κ * gllRefWeights p i * gllRefWeights p j * ∑ k, gllRefWeights p k / 2 *
          ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j)) + (d κ * gllRefWeights p j * gllRefWeights p i *
          ∑ k, gllRefWeights p k / 2 * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) =
        d κ * gllRefWeights p i * gllRefWeights p j * ∑ k, (gllRefWeights p k / 2 *
          ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) + gllRefWeights p k / 2 *
          ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [u, J] at *; linarith [hG]
  rw [beStepOp, div_eq_iff hden.ne', eq_comm, ← sub_eq_zero, mul_comm u, hDiff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (div_ne_zero hdt.ne' (mul_ne_zero (mul_ne_zero hwi hwj) hJ_ne)),
    fun h ↦ Or.inr h⟩

private lemma beStepOp_continuousOn {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → Vec2} {hEc hIf : ℝ → ℝ → Vec2 → ℝ} {m M L₁ L₂ dt : ℝ} {d : K → ℝ} {αIf βMin : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc m M))
    (hEc_cont : ∀ n : Vec2,
      ContinuousOn (fun x : ℝ × ℝ ↦ hEc x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M))
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (UPrev : DGField K p) :
    ContinuousOn (fun (x : (K × Fin (p + 1) × Fin (p + 1)) → ℝ)
        (t : K × Fin (p + 1) × Fin (p + 1)) ↦
      beStepOp mesh f hEc hIf dt d αIf βMin UPrev (fun κ i j ↦ x (κ, i, j)) t.1 t.2.1 t.2.2)
      (Set.pi Set.univ fun _ ↦ Set.Icc m M) := by
  let ι := K × Fin (p + 1) × Fin (p + 1)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m M
  refine continuousOn_pi.mpr fun ⟨κ, i, j⟩ ↦ ContinuousOn.div_const ?_ _
  have hc : ∀ a, ContinuousOn (fun x : ι → ℝ ↦ x a) box := fun a ↦ (continuous_apply a).continuousOn
  have hm : ∀ a x, x ∈ box → x a ∈ Set.Icc m M := fun a x hx ↦ hx a (Set.mem_univ a)
  have hcf : ∀ a n, ContinuousOn (fun x : ι → ℝ ↦ ⟪f (x a), n⟫_ℝ) box := fun a n ↦
    (hf_cont.comp (hc a) fun x hx ↦ hm a x hx).inner (𝕜 := ℝ) continuousOn_const
  have hc_dir : ∀ {idx₀ k : Fin (p + 1)} (D : ℝ) (n : Vec2) (a b : ι),
      ContinuousOn (fun x ↦ if k = idx₀ then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
        (gllRefWeights p k) βMin D n (x a) (x b)) box := fun {idx₀ k} D n a b ↦ by
    by_cases hk : k = idx₀; · simpa [hk] using continuousOn_const
    simp only [hk, ↓reduceIte, beTermDir_apply]
    exact (continuousOn_const.mul (hc a)).sub (continuousOn_const.mul ((continuousOn_const.mul
      (((hEc_cont n).comp ((hc a).prodMk (hc b)) fun x hx ↦ ⟨hm a x hx, hm b x hx⟩).sub
        (hcf a n))).add (continuousOn_const.mul ((hc a).sub (hc b)))))
  refine ((continuousOn_const.add (continuousOn_sum' _ fun k ↦
    hc_dir (gllDiffMatrix p i k) (mesh.nXi κ i k j) (κ, i, j) (κ, k, j))).add
    (continuousOn_sum' _ fun k ↦ hc_dir (gllDiffMatrix p j k) (mesh.nEta κ i j k) (κ, i, j)
      (κ, i, k))).add (continuousOn_sum' _ fun e ↦ continuousOn_sum' _ fun k ↦ ?_)
  by_cases hbp : (i, j) = edgeNode p e k; swap; · simpa [beTermB, hbp] using continuousOn_const
  simp only [beTermB, ite_eq_left_iff.mpr fun h ↦ absurd hbp h, outerTrace_def]
  let opp : ι := ((mesh.opp (κ, e, k)).1,
    edgeNode p (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2)
  exact (continuousOn_const.mul (hc (κ, i, j))).sub (continuousOn_const.mul
    (((continuousOn_hIf_of_mono hMono (mesh.faceNormal_norm κ e k)).comp ((hc (κ, i, j)).prodMk
      (hc opp)) fun x hx ↦ ⟨hm (κ, i, j) x hx, hm opp x hx⟩).sub (hcf (κ, i, j) _)))

/-- Two-point EC volume convex-combination and entropy decomposition for `beCoeffDir` and
`beTermDir`. -/
theorem ecTwoPt_vol {ϑ : ℝ → ℝ} {f q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {qEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {η : ℝ → ℝ}
    {m M Lf dt J dk ωk D βMin uL uR : ℝ} {n : EuclideanSpace ℝ (Fin 2)}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hmM : m ≤ M) (hdt : 0 < dt) (hJ : 0 < J) (hωk : 0 < ωk)
    (hn : n ≠ 0) (hdk_nn : 0 ≤ dk) (hβ_pos : 0 < βMin) (hβ_low : βMin ≤ betaEC ϑ uL uR)
    (hCFL_ec : m < M → Lf * (8 * betaEC ϑ uL uR * |D|) ≤ dk * ωk)
    (hdk_zero : m < M → dk = 0 → Lf = 0) (hη_conv : ConvexOn ℝ (Set.Icc m M) η)
    (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_const : m < M → Lf = 0 → qEc uL uR n = ⟪q uL, n⟫_ℝ)
    (hqEc_smul : ∀ c : ℝ, qEc uL uR (c • n) = c * qEc uL uR n)
    (hqEc_self : ∀ u : ℝ, qEc u u n = ⟪q u, n⟫_ℝ)
    (hFan : ∀ α > 0, Lf ≤ α → ∀ nEff : EuclideanSpace ℝ (Fin 2), nEff ≠ 0 → ‖nEff‖ = ‖n‖ →
      η (calU ϑ f uL uR nEff α) ≤ (η uL + olEta ϑ η uL uR) / 2 -
        (qEc uL uR nEff - ⟪q uL, nEff⟫_ℝ) / (2 * α * ‖nEff‖))
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J dk ωk βMin ‖n‖ ∧
      uStar ∈ Set.Icc m M ∧
      a * uL + b * uStar = beTermDir f (ecFlux ϑ f) dt J dk ωk βMin D n uL uR ∧
      a * η uL + b * η uStar - beCoeffDir dt J dk ωk βMin ‖n‖ * η uL ≤
        (dt / J) * ((ωk * dk * ‖n‖ / 2) * (η uR - η uL) -
          2 * D * (qEc uL uR n - ⟪q uL, n⟫_ℝ)) := by
  set C := beCoeffDir dt J dk ωk βMin ‖n‖
  have hC_nn : 0 ≤ C := beCoeffDir_nonneg hdt hJ hdk_nn hωk hβ_pos (norm_nonneg n)
  by_cases hm_eq : m = M
  · subst hm_eq; have hL := le_antisymm huL.2 huL.1; have hR := le_antisymm huR.2 huR.1
    exact ⟨C, 0, uL, hC_nn, le_rfl, add_zero C, huL,
      by rw [hL, hR]; simp only [beTermDir_apply, ecFlux_self hϑ, C]; ring,
      by rw [hL, hR]; simp only [hqEc_self, C]; ring_nf; exact le_rfl⟩
  have hm_lt : m < M := lt_of_le_of_ne hmM hm_eq
  by_cases hdk0 : dk = 0
  · have hec0 : ecFlux ϑ f uL uR n = ⟪f uL, n⟫_ℝ := by
      have h := abs_ecFlux_sub_right_le hϑ (hdk_zero hm_lt hdk0 ▸ hf) huL huR huL n
      rwa [ecFlux_self hϑ, zero_mul, zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
    exact ⟨0, 0, uL, le_rfl, le_rfl, by simp only [C, beCoeffDir_apply, hdk0]; ring, huL,
      by simp only [beTermDir_apply, beCoeffDir_apply, hdk0, hec0]; ring,
      by simp only [C, beCoeffDir_apply, hdk0, hq_const hm_lt (hdk_zero hm_lt hdk0)];
         ring_nf; exact le_rfl⟩
  have hdk_pos : 0 < dk := lt_of_le_of_ne hdk_nn (Ne.symm hdk0)
  by_cases hD0 : D = 0
  · set c := (dt / J) * (ωk * dk * ‖n‖ / 2)
    have hc_le : c ≤ C := (show c = (dt / J) * dk * ωk * ‖n‖ / 2 by ring).symm ▸
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [(betaEC_pos_and_le_half hϑ uL uR).2])
    exact ⟨C - c, c, uR, sub_nonneg.mpr hc_le, by positivity, by ring, huR,
      by simp [beTermDir_apply, C, c, hD0]; ring, by simp [c, hD0]; ring_nf; exact le_rfl⟩
  have hβ_pos' := (betaEC_pos_and_le_half hϑ uL uR).1; have hnn := norm_ne_zero_iff.mpr hn
  set β := betaEC ϑ uL uR; set γ := (dt / J) * dk * ωk * ‖n‖ / (2 * β)
  set sgn := if 0 ≤ D then (1 : ℝ) else -1; set α := dk * ωk / (8 * β * |D|)
  have hγ_le : γ ≤ C := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  obtain ⟨hsgnD, hnEff_ne, hnEff_norm⟩ := sgn_smul_props D hn
  have hα_pos : 0 < α := by positivity [abs_pos.mpr hD0]
  have hCFL : Lf ≤ α := (le_div_iff₀ (by positivity [abs_pos.mpr hD0])).mpr (hCFL_ec hm_lt)
  have h2α : γ * sgn / (2 * α * ‖n‖) = (dt / J) * 2 * D := by
    rw [← hsgnD]; dsimp only [γ, α]
    field_simp [hJ.ne', hβ_pos'.ne', hnn, abs_ne_zero.mpr hD0, hdk_pos.ne', hωk.ne']; ring
  have hγβ : γ * β = (dt / J) * (ωk * dk * ‖n‖ / 2) := by
    dsimp only [γ]; field_simp [hJ.ne', hβ_pos'.ne']
  refine ⟨C - γ, γ, calU ϑ f uL uR (sgn • n) α, sub_nonneg.mpr hγ_le, by positivity,
    by ring, hec_over_fan_mpp hϑ hf hnEff_ne hα_pos hCFL huL huR, ?_, ?_⟩
  · rw [calU_apply, hnEff_norm, ecFlux_smul_dir, real_inner_smul_right, beTermDir_apply]
    rw [show γ * ((1 - β) * uL + β * uR - (sgn * ecFlux ϑ f uL uR n - sgn * ⟪f uL, n⟫_ℝ) /
        (2 * α * ‖n‖)) = γ * ((1 - β) * uL + β * uR) -
        (γ * sgn / (2 * α * ‖n‖)) * (ecFlux ϑ f uL uR n - ⟪f uL, n⟫_ℝ) by ring, h2α]
    linear_combination -(uL - uR) * hγβ
  · have hFan1 := hFan α hα_pos hCFL (sgn • n) hnEff_ne hnEff_norm
    rw [hnEff_norm, hqEc_smul sgn, real_inner_smul_right] at hFan1
    have hmul := mul_le_mul_of_nonneg_left hFan1 (by positivity : 0 ≤ γ)
    rw [show γ * ((η uL + olEta ϑ η uL uR) / 2 - (sgn * qEc uL uR n - sgn * ⟪q uL, n⟫_ℝ) /
        (2 * α * ‖n‖)) = γ * η uL + (γ / 2) * (olEta ϑ η uL uR - η uL) -
        (γ * sgn / (2 * α * ‖n‖)) * (qEc uL uR n - ⟪q uL, n⟫_ℝ) by ring, h2α] at hmul
    have hOl2 := mul_le_mul_of_nonneg_left (olEta_sub_le hϑ hη_conv hη_cont huL huR)
      (by positivity : 0 ≤ γ / 2)
    rw [show (γ / 2) * (2 * β * (η uR - η uL)) = (γ * β) * (η uR - η uL) by ring, hγβ] at hOl2
    linarith

private lemma convexOn_weighted_sum_le {ι : Type*} [Fintype ι] {m M : ℝ} {η : ℝ → ℝ}
    (hη : ConvexOn ℝ (Set.Icc m M) η) (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, u i ∈ Set.Icc m M) (hS : 0 < ∑ i, w i) :
    (∑ i, w i) * η ((∑ i, w i * u i) / ∑ i, w i) ≤ ∑ i, w i * η (u i) := by
  have hmap := hη.map_sum_le (t := Finset.univ) (fun i _ ↦ div_nonneg (hw i) hS.le)
    (by rw [← Finset.sum_div, div_self hS.ne']) fun i _ ↦ hu i
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hmap
  exact (mul_le_mul_of_nonneg_left hmap hS.le).trans_eq (mul_div_cancel₀ _ hS.ne')

private lemma beTermB_eq_threePointStep {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ} {dt αIf : ℝ} (hdt : 0 < dt) (hα : 0 < αIf)
    (U : DGField K p) (κ : K) (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1))
    (hIf_cons : hIf (U κ i j) (U κ i j) (mesh.faceNormal κ e k) =
      ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ) :
    beTermB mesh f hIf dt αIf U κ i j e k = beCoeffB mesh dt αIf κ i j e k *
      threePointStep hIf (U κ i j) (U κ i j) (outerTrace mesh U κ e k)
        (mesh.faceNormal κ e k) αIf := by
  dsimp only [beTermB, beCoeffB]; split_ifs
  · rw [threePointStep_apply, hIf_cons]
    field_simp [hdt.ne', hα.ne', (gllRefWeights_pos mesh.hp i).ne',
      (gllRefWeights_pos mesh.hp j).ne', (gllRefWeights_pos mesh.hp k).ne',
      (dgsemCellJac_pos mesh κ i j).ne', (mesh.faceJac_pos κ e k).ne']
  · rw [zero_mul]

/-- Generic backward Euler DGSEM existence theorem via Tychonoff fixed-point theorem on
`[m, M]^{K × (p+1)²}`. -/
theorem exists_backwardEuler_gen {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hEc hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M L₁ L₂ dt αIf βMin : ℝ} {d : K → ℝ}
    (hmM : m ≤ M) (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf) (hβ : 0 < βMin)
    (hf_cont : ContinuousOn f (Set.Icc m M))
    (hEc_cont : ∀ n : EuclideanSpace ℝ (Fin 2),
      ContinuousOn (fun x : ℝ × ℝ ↦ hEc x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M))
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hCFL_if : L₁ + L₂ ≤ 2 * αIf)
    (hTwoPt : ∀ (κ : K) (J ωk D : ℝ) (n : EuclideanSpace ℝ (Fin 2)),
      0 < J → 0 < ωk → n ≠ 0 → |D| ≤ maxOffDiagDiffRatio p * ωk →
      ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J (d κ) ωk βMin ‖n‖ ∧
          uStar ∈ Set.Icc m M ∧
          a * uL + b * uStar = beTermDir f hEc dt J (d κ) ωk βMin D n uL uR)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃ UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, UNext κ i j ∈ Set.Icc m M) ∧
        IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext := by
  let ι := K × Fin (p + 1) × Fin (p + 1)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m M
  let F : (ι → ℝ) → (ι → ℝ) := fun x t ↦
    beStepOp mesh f hEc hIf dt d αIf βMin UPrev (fun κ i j ↦ x (κ, i, j)) t.1 t.2.1 t.2.2
  have hMaps : Set.MapsTo F box box := fun x hx ⟨κ, i, j⟩ _ ↦ by
    have hxm : ∀ κ' i' j', x (κ', i', j') ∈ Set.Icc m M := fun κ' i' j' ↦ hx _ (Set.mem_univ _)
    let U : DGField K p := fun κ' i' j' ↦ x (κ', i', j')
    have hDir : ∀ (idx₀ : Fin (p + 1)) (D uR : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2),
        (∀ k ≠ idx₀, |D k| ≤ maxOffDiagDiffRatio p * gllRefWeights p k) → (∀ k, n k ≠ 0) →
        (∀ k, uR k ∈ Set.Icc m M) → (∑ k, if k = idx₀ then 0 else beCoeffDir dt (mesh.jac κ i j)
          (d κ) (gllRefWeights p k) βMin ‖n k‖) * m ≤ (∑ k, if k = idx₀ then 0 else beTermDir f hEc
          dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin (D k) (n k) (U κ i j) (uR k)) ∧
        (∑ k, if k = idx₀ then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
          (gllRefWeights p k) βMin (D k) (n k) (U κ i j) (uR k)) ≤ (∑ k, if k = idx₀ then 0 else
          beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖n k‖) * M :=
      fun idx₀ D uR n hD hn huR ↦ sum_mul_Icc_bounds _ _ fun k ↦ by
        by_cases hk : k = idx₀; · simp [hk]
        simp only [hk, ↓reduceIte]
        obtain ⟨a, b, uStar, ha, hb, hab, huS, hEq⟩ := hTwoPt κ (mesh.jac κ i j)
          (gllRefWeights p k) (D k) (n k) (dgsemCellJac_pos mesh κ i j)
          (gllRefWeights_pos mesh.hp k) (hn k) (hD k hk) (U κ i j) (hxm κ i j) (uR k) (huR k)
        rw [← hab, ← hEq]
        exact ⟨by nlinarith [(hxm κ i j).1, huS.1], by nlinarith [(hxm κ i j).2, huS.2]⟩
    have sX := hDir i (gllDiffMatrix p i) (U κ · j) (mesh.nXi κ i · j)
      (fun _ hk ↦ div_maxOffDiagDiffRatio_mul mesh.hp i _ hk.symm)
      (fun k ↦ norm_pos_iff.mp (mesh.nXi_pos κ i k j)) (fun k ↦ hxm κ k j)
    have sY := hDir j (gllDiffMatrix p j) (U κ i) (mesh.nEta κ i j)
      (fun _ hk ↦ div_maxOffDiagDiffRatio_mul mesh.hp j _ hk.symm)
      (fun k ↦ norm_pos_iff.mp (mesh.nEta_pos κ i j k)) (fun k ↦ hxm κ i k)
    have sB := sum_mul_Icc_bounds
      (fun ek : EdgeSide × Fin (p + 1) ↦ beCoeffB mesh dt αIf κ i j ek.1 ek.2)
      (fun ek ↦ beTermB mesh f hIf dt αIf U κ i j ek.1 ek.2) fun ⟨e, k⟩ ↦ by
        rw [beTermB_eq_threePointStep mesh hdt hα U κ i j e k
          (((isMonotoneInterfaceFlux_iff f m M L₁ L₂ hIf).mp hMono).2.2.1 _ (hxm κ i j) _
            (mesh.faceNormal_norm κ e k))]
        by_cases hbp : (i, j) = edgeNode p e k
        · have hs := threePointStep_mem_Icc (hMono.toScalar (mesh.faceNormal_norm κ e k)) hα
            hCFL_if (hxm κ i j) (hxm κ i j)
            (show outerTrace mesh U κ e k ∈ Set.Icc m M by rw [outerTrace_def]; exact hxm _ _ _)
          have hcb := beCoeffB_nonneg mesh hdt hα κ i j e k
          exact ⟨mul_le_mul_of_nonneg_left hs.1 hcb, mul_le_mul_of_nonneg_left hs.2 hcb⟩
        · simp [beCoeffB, hbp]
    simp only [Fintype.sum_prod_type] at sB
    have hden := lt_of_lt_of_le one_pos (beDenom_ge_one mesh hdt hd hα hβ κ i j)
    change m ≤ beNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j / _ ∧
      beNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j / _ ≤ M
    dsimp only [beDenom, beNumer] at *
    exact ⟨(le_div_iff₀ hden).mpr (by linarith [(hUPrev κ i j).1]),
      (div_le_iff₀ hden).mpr (by linarith [(hUPrev κ i j).2])⟩
  obtain ⟨x, hx_box, hx_fix⟩ := FixedPoint.exists_fixedPt_pi_Icc hmM
    (beStepOp_continuousOn mesh hf_cont hEc_cont hMono UPrev) hMaps
  exact ⟨fun κ i j ↦ x (κ, i, j), fun κ i j ↦ hx_box (κ, i, j) (Set.mem_univ _),
    (beStepOp_fixedPt_iff mesh f hEc hIf hdt hd hα hβ hEc_cons UPrev
      (fun κ i j ↦ x (κ, i, j)) (fun κ i j ↦ hx_box (κ, i, j) (Set.mem_univ _))).mp
      (funext₃ fun κ i j ↦ congrFun hx_fix (κ, i, j))⟩

private lemma beTwoPt_diag_or {p : ℕ} {f q : ℝ → Vec2} {hEc qEc : ℝ → ℝ → Vec2 → ℝ}
    {η : ℝ → ℝ} {m M dt J dk βMin u : ℝ} (hq_cons : ∀ v ∈ Set.Icc m M, ∀ n, qEc v v n = ⟪q v, n⟫_ℝ)
    (hu : u ∈ Set.Icc m M)
    (hTwoPt : ∀ (ωk D : ℝ) (n : Vec2), 0 < ωk → n ≠ 0 → |D| ≤ maxOffDiagDiffRatio p * ωk →
      ∀ uR ∈ Set.Icc m M, ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        a + b = beCoeffDir dt J dk ωk βMin ‖n‖ ∧ uStar ∈ Set.Icc m M ∧
        a * u + b * uStar = beTermDir f hEc dt J dk ωk βMin D n u uR ∧
        a * η u + b * η uStar - beCoeffDir dt J dk ωk βMin ‖n‖ * η u ≤
          (dt / J) * ((ωk * dk * ‖n‖ / 2) * (η uR - η u) -
            2 * D * (qEc u uR n - ⟪q u, n⟫_ℝ)))
    (idx₀ k : Fin (p + 1)) (D uR : ℝ) (n : Vec2)
    (hD : k ≠ idx₀ → |D| ≤ maxOffDiagDiffRatio p * gllRefWeights p k) (hn : n ≠ 0)
    (hω : 0 < gllRefWeights p k) (huR : uR ∈ Set.Icc m M) (hdiag : k = idx₀ → uR = u) :
    ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = (if k = idx₀ then 0 else
        beCoeffDir dt J dk (gllRefWeights p k) βMin ‖n‖) ∧ uStar ∈ Set.Icc m M ∧
      a * u + b * uStar = (if k = idx₀ then 0 else
        beTermDir f hEc dt J dk (gllRefWeights p k) βMin D n u uR) ∧
      a * η u + b * η uStar - (if k = idx₀ then 0 else
        beCoeffDir dt J dk (gllRefWeights p k) βMin ‖n‖) * η u ≤ (dt / J) *
          ((gllRefWeights p k * dk * ‖n‖ / 2) * (η uR - η u) -
            2 * D * (qEc u uR n - ⟪q u, n⟫_ℝ)) := by
  by_cases hk : k = idx₀
  · subst hk; exact ⟨0, 0, u, le_rfl, le_rfl, by simp, hu, by simp,
      by rw [hdiag rfl, hq_cons u hu n]; simp⟩
  · simpa [hk] using hTwoPt (gllRefWeights p k) D n hω hn (hD hk) uR huR

private lemma convexOn_be_combine {ιX ιY ιB : Type*} [Fintype ιX] [Fintype ιY] [Fintype ιB]
    {m M : ℝ} {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Icc m M) η) {u0 u denom : ℝ}
    (hu0 : u0 ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (hden : 0 < denom)
    {aX bX uX : ιX → ℝ} {aY bY uY : ιY → ℝ} {cB uB : ιB → ℝ}
    (haX : ∀ i, 0 ≤ aX i) (hbX : ∀ i, 0 ≤ bX i) (huX : ∀ i, uX i ∈ Set.Icc m M)
    (haY : ∀ i, 0 ≤ aY i) (hbY : ∀ i, 0 ≤ bY i) (huY : ∀ i, uY i ∈ Set.Icc m M)
    (hcB : ∀ i, 0 ≤ cB i) (huB : ∀ i, uB i ∈ Set.Icc m M)
    (hDen : denom = 1 + (∑ i, (aX i + bX i)) + (∑ i, (aY i + bY i)) + ∑ i, cB i)
    (hNum : denom * u = u0 + (∑ i, (aX i * u + bX i * uX i)) +
      (∑ i, (aY i * u + bY i * uY i)) + ∑ i, cB i * uB i) :
    η u - η u0 ≤ (∑ i, (aX i * η u + bX i * η (uX i) - (aX i + bX i) * η u)) +
      (∑ i, (aY i * η u + bY i * η (uY i) - (aY i + bY i) * η u)) +
      ∑ i, cB i * (η (uB i) - η u) := by
  let w : Bool ⊕ ιX ⊕ ιY ⊕ ιB → ℝ
    | .inl false => 1 | .inl true => (∑ i, aX i) + ∑ i, aY i
    | .inr (.inl i) => bX i | .inr (.inr (.inl i)) => bY i | .inr (.inr (.inr i)) => cB i
  let z : Bool ⊕ ιX ⊕ ιY ⊕ ιB → ℝ
    | .inl false => u0 | .inl true => u
    | .inr (.inl i) => uX i | .inr (.inr (.inl i)) => uY i | .inr (.inr (.inr i)) => uB i
  have hw_sum : ∑ t, w t = denom := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, hDen, Finset.sum_add_distrib]; ring
  have hwz_sum : ∑ t, w t * z t = denom * u := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, z, hNum, Finset.sum_add_distrib,
      ← Finset.sum_mul]; ring
  have hJen := convexOn_weighted_sum_le hη w z
    (fun | .inl false => zero_le_one
         | .inl true => add_nonneg (Finset.sum_nonneg fun i _ ↦ haX i)
             (Finset.sum_nonneg fun i _ ↦ haY i)
         | .inr (.inl i) => hbX i | .inr (.inr (.inl i)) => hbY i | .inr (.inr (.inr i)) => hcB i)
    (fun | .inl false => hu0 | .inl true => hu
         | .inr (.inl i) => huX i | .inr (.inr (.inl i)) => huY i | .inr (.inr (.inr i)) => huB i)
    (hw_sum ▸ hden)
  rw [hwz_sum, hw_sum, mul_div_cancel_left₀ _ hden.ne'] at hJen
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, z, hDen, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, add_mul, mul_sub] at hJen ⊢; linarith

private lemma beEnt_scale_dir {p : ℕ} {qEc : ℝ → ℝ → Vec2 → ℝ} {q : ℝ → Vec2} {η : ℝ → ℝ}
    {dt J dk u : ℝ} (hdt : dt ≠ 0) (hJ : J ≠ 0) (idx₀ : Fin (p + 1)) (wj : ℝ)
    (n : Fin (p + 1) → Vec2) (v : Fin (p + 1) → ℝ) :
    (gllRefWeights p idx₀ * wj * J / dt) * ∑ k, (dt / J) *
        ((gllRefWeights p k * dk * ‖n k‖ / 2) * (η (v k) - η u) -
          2 * gllDiffMatrix p idx₀ k * (qEc u (v k) (n k) - ⟪q u, n k⟫_ℝ)) =
      wj * ∑ k, (dk * gllRefWeights p idx₀ * gllRefWeights p k / 2) * ‖n k‖ *
        (η (v k) - η u) - 2 * wj * ∑ k, stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p)
          idx₀ k * (qEc u (v k) (n k) - ⟪q u, n k⟫_ℝ) := by
  simp_rw [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [stiffnessMatrix_apply]; field_simp [hdt, hJ]

/-- Generic elementwise discrete entropy inequality for backward Euler DGSEM solutions. -/
theorem backwardEuler_entropy_gen {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hEc hIf Q qEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {η : ℝ → ℝ}
    {m M L₁ L₂ dt αIf βMin : ℝ} {d : K → ℝ}
    (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf) (hβ : 0 < βMin)
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hCFL_if : L₁ + L₂ ≤ 2 * αIf)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η)
    (hq_symm : ∀ a b : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), qEc a b n = qEc b a n)
    (hq_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), qEc u u n = ⟪q u, n⟫_ℝ)
    (hTwoPt_ent : ∀ (κ : K) (J ωk D : ℝ) (n : EuclideanSpace ℝ (Fin 2)),
      0 < J → 0 < ωk → n ≠ 0 → |D| ≤ maxOffDiagDiffRatio p * ωk →
      ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J (d κ) ωk βMin ‖n‖ ∧
          uStar ∈ Set.Icc m M ∧
          a * uL + b * uStar = beTermDir f hEc dt J (d κ) ωk βMin D n uL uR ∧
          a * η uL + b * η uStar - beCoeffDir dt J (d κ) ωk βMin ‖n‖ * η uL ≤
            (dt / J) * ((ωk * d κ * ‖n‖ / 2) * (η uR - η uL) -
              2 * D * (qEc uL uR n - ⟪q uL, n⟫_ℝ)))
    (hBdry_ent : ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2),
      ‖n‖ = 1 →
      η (threePointStep hIf uL uL uR n αIf) ≤ η uL - (Q uL uR n - ⟪q uL, n⟫_ℝ) / (2 * αIf))
    {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hUNext : ∀ κ i j, UNext κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) - (dt / dgsemCellMeasure mesh κ) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          Q (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) := by
  have hFix := (beStepOp_fixedPt_iff mesh f hEc hIf hdt hd hα hβ hEc_cons UPrev UNext hUNext).mpr
    hSol
  have hIf_cons := ((isMonotoneInterfaceFlux_iff f m M L₁ L₂ hIf).mp hMono).2.2.1
  let uO := outerTrace mesh UNext κ; let nB := mesh.faceNormal κ
  have huO : ∀ e k, uO e k ∈ Set.Icc m M := fun e k ↦ by
    dsimp only [uO]; rw [outerTrace_def]; exact hUNext _ _ _
  have hNode (i j : Fin (p + 1)) : gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
      ((η (UNext κ i j) - η (UPrev κ i j)) / dt) ≤ (gllRefWeights p j * ∑ k,
        (d κ * gllRefWeights p i * gllRefWeights p k / 2) * ‖mesh.nXi κ i k j‖ *
          (η (UNext κ k j) - η (UNext κ i j)) + gllRefWeights p i * ∑ k,
        (d κ * gllRefWeights p j * gllRefWeights p k / 2) * ‖mesh.nEta κ i j k‖ *
          (η (UNext κ i k) - η (UNext κ i j))) - dgsemResidual mesh q qEc Q UNext κ i j := by
    let u := UNext κ i j; let J := mesh.jac κ i j
    have hJpos := dgsemCellJac_pos mesh κ i j; have hJ_ne : J ≠ 0 := hJpos.ne'
    have hwi := gllRefWeights_pos mesh.hp i; have hwj := gllRefWeights_pos mesh.hp j
    have hTwo := fun ωk D n hω hn hD uR huR ↦
      hTwoPt_ent κ J ωk D n hJpos hω hn hD u (hUNext κ i j) uR huR
    choose aX bX uX haX hbX habX huX hEqX hEntX using fun k ↦
      beTwoPt_diag_or hq_cons (hUNext κ i j) hTwo i k (gllDiffMatrix p i k) (UNext κ k j)
        (mesh.nXi κ i k j) (fun hk ↦ div_maxOffDiagDiffRatio_mul mesh.hp i k hk.symm)
        (norm_pos_iff.mp (mesh.nXi_pos κ i k j)) (gllRefWeights_pos mesh.hp k)
        (hUNext κ k j) (fun hk ↦ by subst hk; rfl)
    choose aY bY uY haY hbY habY huY hEqY hEntY using fun k ↦
      beTwoPt_diag_or hq_cons (hUNext κ i j) hTwo j k (gllDiffMatrix p j k) (UNext κ i k)
        (mesh.nEta κ i j k) (fun hk ↦ div_maxOffDiagDiffRatio_mul mesh.hp j k hk.symm)
        (norm_pos_iff.mp (mesh.nEta_pos κ i j k)) (gllRefWeights_pos mesh.hp k)
        (hUNext κ i k) (fun hk ↦ by subst hk; rfl)
    let uB (ek : EdgeSide × Fin (p + 1)) :=
      if (i, j) = edgeNode p ek.1 ek.2 then threePointStep hIf u u (uO ek.1 ek.2) (nB ek.1 ek.2)
        αIf else u
    have huB : ∀ ek, uB ek ∈ Set.Icc m M := fun ⟨e, k⟩ ↦ by
      dsimp only [uB]; split_ifs
      exacts [threePointStep_mem_Icc (hMono.toScalar (mesh.faceNormal_norm κ e k)) hα hCFL_if
        (hUNext κ i j) (hUNext κ i j) (huO e k), hUNext κ i j]
    have hden := lt_of_lt_of_le one_pos (beDenom_ge_one mesh hdt hd hα hβ κ i j)
    have hComb := convexOn_be_combine hη_conv (hUPrev κ i j) (hUNext κ i j) hden
      haX hbX huX haY hbY huY (fun ek ↦ beCoeffB_nonneg mesh hdt hα κ i j ek.1 ek.2) huB
      (by simp only [Fintype.sum_prod_type]; dsimp only [beDenom]
          simp_rw [show mesh.jac κ i j = J from rfl, habX, habY])
      (by simp only [Fintype.sum_prod_type]
          have hfx := congrFun (congrFun (congrFun hFix κ) i) j
          rw [beStepOp, div_eq_iff hden.ne', mul_comm] at hfx
          rw [← hfx]; dsimp only [beNumer, J]; simp_rw [hEqX, hEqY]
          congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [beTermB_eq_threePointStep mesh hdt hα UNext κ i j e k
            (hIf_cons _ (hUNext κ i j) _ (mesh.faceNormal_norm κ e k))]
          dsimp only [uB]; split_ifs with hbp <;> [rfl; simp [beCoeffB, hbp]])
    have hB_ent : (gllRefWeights p i * gllRefWeights p j * J / dt) *
          ∑ ek : EdgeSide × Fin (p + 1), beCoeffB mesh dt αIf κ i j ek.1 ek.2 *
            (η (uB ek) - η u) ≤
        -(∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
          (Q u (uO e k) (nB e k) - ⟪q u, nB e k⟫_ℝ) else 0) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only [uB, beCoeffB]; split_ifs with hbp; swap; · simp
      rw [← mul_assoc]; have hwk := gllRefWeights_pos mesh.hp k; have hfJ := mesh.faceJac_pos κ e k
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hBdry_ent u (hUNext κ i j) (uO e k)
        (huO e k) (nB e k) (mesh.faceNormal_norm κ e k)) (η u)) (by positivity)).trans_eq
        (by field_simp [hdt.ne', hα.ne', hwi.ne', hwj.ne', hJ_ne, hwk.ne', hfJ.ne']; ring)
    have hScale := mul_le_mul_of_nonneg_left (hComb.trans (add_le_add (add_le_add
      (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ habX k ▸ hEntX k)
      (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ habY k ▸ hEntY k)) le_rfl))
      (by positivity : 0 < gllRefWeights p i * gllRefWeights p j * J / dt).le
    rw [mul_add, mul_add] at hScale
    have hSX := beEnt_scale_dir (qEc := qEc) (q := q) (η := η) (dk := d κ) (u := u) hdt.ne' hJ_ne
      i (gllRefWeights p j) (mesh.nXi κ i · j) (UNext κ · j)
    have hSY := beEnt_scale_dir (qEc := qEc) (q := q) (η := η) (dk := d κ) (u := u) hdt.ne' hJ_ne
      j (gllRefWeights p i) (mesh.nEta κ i j) (UNext κ i)
    rw [mul_comm (gllRefWeights p j) (gllRefWeights p i)] at hSY
    have hRes_ij := dgsemResidual_sub_metric_id mesh q qEc Q UNext κ i j
    rw [show (gllRefWeights p i * gllRefWeights p j * J / dt) * (η u - η (UPrev κ i j)) =
      gllRefWeights p i * gllRefWeights p j * J * ((η u - η (UPrev κ i j)) / dt) by
      field_simp [hdt.ne'], hSX, hSY] at hScale
    dsimp only [u, uO, nB, J] at *; linarith [hScale, hB_ent, hRes_ij]
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hNode i j
  rw [sum_weights_jac_sub_div_dt mesh κ dt (fun κ' i j ↦ η (UNext κ' i j))
    (fun κ' i j ↦ η (UPrev κ' i j))] at hSum
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hSum
  have hGV0 : (∑ i, ∑ j, gllRefWeights p j * ∑ k, (d κ * gllRefWeights p i * gllRefWeights p k /
        2) * ‖mesh.nXi κ i k j‖ * (η (UNext κ k j) - η (UNext κ i j))) +
      (∑ i, ∑ j, gllRefWeights p i * ∑ k, (d κ * gllRefWeights p j * gllRefWeights p k / 2) *
        ‖mesh.nEta κ i j k‖ * (η (UNext κ i k) - η (UNext κ i j))) = 0 := by
    have hgv := congrArg ((1 / 2 : ℝ) * ·)
      (sum_graphViscosity_skew_diff_eq_zero mesh d (fun i j ↦ η (UNext κ i j)) κ)
    rw [mul_zero] at hgv; rw [← hgv]; simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hRes_q := sum_dgsemResidual_eq mesh q qEc Q UNext κ
    (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, hq_symm])
    (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, hq_symm]) (fun i j n ↦ hq_cons _ (hUNext κ i j) n)
  have hK := dgsemCellMeasure_pos mesh κ
  have hmul := mul_le_mul_of_nonneg_left (show (dgsemCellMeasure mesh κ / dt) *
      (dgsemCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) -
        dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j))) ≤
      -(∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k * Q (UNext κ (edgeNode p e k).1
        (edgeNode p e k).2) (uO e k) (nB e k)) by linarith) (div_nonneg hdt.le hK.le)
  rw [← mul_assoc, show (dt / dgsemCellMeasure mesh κ) * (dgsemCellMeasure mesh κ / dt) = 1 by
    field_simp [hdt.ne', hK.ne'], one_mul, mul_neg] at hmul; linarith

end CoreEngine

end Papers.arxiv_2406_14317
