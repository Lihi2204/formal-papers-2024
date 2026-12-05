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

public import Papers.arxiv_2406_14317.SparseSpaceTimeAlgebra

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import PaperLib.Topology.FixedPoint.TychonoffBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sparse Low-Order Space-Time Implicit DGSEM: Fixed-Point Existence (Theorem 4.2)

Fixed-point reformulation, convex decomposition (`spSt_convex_decomp`), and Brouwer/Tychonoff
existence of `[m, M]`-valued solutions (`exists_sparseSpaceTimeDGSEMSolution_mem_Icc`) for the
sparse low-order space-time implicit DGSEM (`arXiv:2406.14317`, Remark `rk:sparse_low_order`,
L1006–1009).
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

/-! ### 3. Fixed-Point Formulation, Convex Decomposition, and Existence (Theorem 4.2) -/

section SparseExistence

private lemma sp_entropyVar_sub_eq_deriv2_mul_Icc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M a b : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) (hne : a ≠ b) :
    ∃ c ∈ Set.Icc m M, entropyVar ϑ a - entropyVar ϑ b = deriv (deriv ϑ) c * (a - b) := by
  wlog hlt : b < a generalizing a b
  · exact let ⟨c, hc, h⟩ := this hb ha hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)
      ⟨c, hc, by linarith⟩
  obtain ⟨c, ho, hs⟩ := exists_hasDerivAt_eq_slope (entropyVar ϑ) (deriv (deriv ϑ)) hlt
    (continuous_entropyVar hϑ).continuousOn fun x _ ↦ hasDerivAt_entropyVar hϑ x
  exact ⟨c, ⟨hb.1.trans ho.1.le, ho.2.le.trans ha.2⟩,
    by rw [hs, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]⟩

theorem sp_exists_betaEC_lower_bound {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {m M : ℝ}
    (hmM : m ≤ M) : ∃ βMin : ℝ, 0 < βMin ∧ βMin ≤ 1 / 4 ∧
      ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, βMin ≤ betaEC ϑ uL uR := by
  have hϑ2 := ((isStrictConvexEntropy_iff ϑ).mp hϑ).2
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, left_mem_Icc.mpr hmM⟩
    (continuous_deriv2_entropy hϑ).continuousOn
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨m, left_mem_Icc.mpr hmM⟩
    (continuous_deriv2_entropy hϑ).continuousOn
  set cMax := deriv (deriv ϑ) xmax; set cMin := deriv (deriv ϑ) xmin
  have hcMin_pos : 0 < cMin := hϑ2 xmin
  have hcMax_pos : 0 < cMax := hcMin_pos.trans_le (hxmax hxmin_mem)
  have hβ_le : cMin / (4 * cMax) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [show cMin ≤ cMax from hxmax hxmin_mem])
  refine ⟨cMin / (4 * cMax), by positivity, hβ_le, fun uL huL uR huR ↦ ?_⟩
  by_cases heq : uL = uR; · subst heq; rw [betaEC_self]; exact hβ_le
  rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
  let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ * (cMin / cMax) ≤ (wFn θ - uL) / (uR - uL) := by
    intro θ hθ; rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simp only [wFn, zero_mul, sub_zero, one_mul, zero_add, entropyInv_entropyVar hϑ, sub_self,
        zero_div, le_refl]
    have hw_v : entropyVar ϑ (wFn θ) - entropyVar ϑ uL =
      θ * (entropyVar ϑ uR - entropyVar ϑ uL) := by
      dsimp only [wFn]; rw [entropyVar_entropyInv_convexComb (uL := uL) (uR := uR) hϑ hθ]; ring
    have hw_ne : wFn θ ≠ uL := fun h ↦ absurd hw_v.symm (by
      rw [h, sub_self]; exact mul_ne_zero hθ_pos.ne'
        (sub_ne_zero.mpr ((strictMono_entropyVar hϑ).injective.ne (Ne.symm heq))))
    obtain ⟨c1, hc1_m, hc1_e⟩ := sp_entropyVar_sub_eq_deriv2_mul_Icc hϑ huR huL (Ne.symm heq)
    obtain ⟨c2, hc2_m, hc2_e⟩ := sp_entropyVar_sub_eq_deriv2_mul_Icc hϑ
      (Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ)) huL hw_ne
    rw [show (wFn θ - uL) / (uR - uL) = θ * (deriv (deriv ϑ) c1 / deriv (deriv ϑ) c2) by
      rw [hc1_e, hc2_e] at hw_v
      field_simp [sub_ne_zero.mpr (Ne.symm heq), (hϑ2 c2).ne'] at hw_v ⊢; linarith]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (hϑ2 c1).le (hxmin hc1_m) (hϑ2 c2) (hxmax hc2_m)) hθ.1
  have hint_lin := (continuous_id.mul_const (cMin / cMax)).intervalIntegrable (μ := volume) 0 1
  have hint := intervalIntegral.integral_mono_on zero_le_one hint_lin
    ((((continuousOn_entropyInv_comp hϑ uL uR).sub continuousOn_const).div_const
      _).intervalIntegrable_of_Icc zero_le_one) hpt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x * x / 2 * (cMin / cMax))
    (fun x _ ↦ (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 |>.mul_const _).congr_deriv
      (by dsimp; ring)) hint_lin] at hint
  simp only [Pi.sub_apply, one_mul, zero_mul, zero_div, sub_zero] at hint
  exact (mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq' (by ring)

private lemma sp_continuousOn_hIf_of_mono {f : ℝ → SpVec2} {m M L₁ L₂ : ℝ}
    {hIf : ℝ → ℝ → SpVec2 → ℝ} (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : SpVec2} (hn : ‖n‖ = 1) :
    ContinuousOn (fun x : ℝ × ℝ ↦ hIf x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M) := by
  have hS := hMono.toScalar hn; rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL : 0 < L₁ + L₂ + 1 := by linarith [hS.nonneg_left, hS.nonneg_right]
  refine ⟨ε / (L₁ + L₂ + 1), div_pos hε hL, fun {y} hy hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have htri := (abs_sub_le (hIf y.1 y.2 n) (hIf x.1 y.2 n) (hIf x.1 x.2 n)).trans
    (add_le_add (hS.lip_left hy.1 hx.1 hy.2) (hS.lip_right hx.1 hy.2 hx.2))
  have hlt := (mul_lt_mul_of_pos_right (lt_add_one (L₁ + L₂)) (div_pos hε hL)).trans_eq
    (mul_div_cancel₀ ε hL.ne')
  rw [Real.dist_eq]; nlinarith [hS.nonneg_left, hS.nonneg_right, hdist.1, hdist.2]

theorem sp_sgn_smul_props (D : ℝ) {n : SpVec2} (hn : n ≠ 0) :
    let s : ℝ := if 0 ≤ D then 1 else -1; s * |D| = D ∧ s • n ≠ 0 ∧ ‖s • n‖ = ‖n‖ := by
  have hs : (if 0 ≤ D then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  refine ⟨by split_ifs with h <;>
    [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]],
    smul_ne_zero hs hn, by rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp⟩

theorem sp_flux_const_on_Icc_of_Lf_zero {f : ℝ → SpVec2} {m M : ℝ}
    (hf : IsFluxLipschitzOn f m M 0) {a b : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) :
    f a = f b := norm_sub_eq_zero_iff.mp <| le_antisymm
  ((norm_flux_sub_le_of_isFluxLipschitzOn hf hb ha).trans_eq (zero_mul _)) (norm_nonneg _)

theorem sp_qEC_const_on_Icc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {q : ℝ → SpVec2}
    {m M a b : ℝ} (hq : ∀ w ∈ Set.Icc m M, q w = q a) (ha : a ∈ Set.Icc m M)
    (hb : b ∈ Set.Icc m M) (n : SpVec2) : qEC ϑ q a b n = ⟪q a, n⟫_ℝ := by
  rw [qEC_apply, intervalIntegral.integral_congr (g := fun _ ↦ ⟪q a, n⟫_ℝ) fun θ hθ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hθ
    rw [hq _ (Set.uIcc_subset_Icc ha hb (entropyInv_mem_uIcc hϑ hθ))]]; simp

/-- Off-diagonal temporal convex-combination coefficient for sparse space-time DGSEM. -/
@[expose] noncomputable def spStCoeffT (q : ℕ) (dn : ℝ) (r k : Fin (q + 1)) : ℝ :=
  if k = r then 0 else gllRefWeights q r * (dn * gllRefWeights q k + 2 * |sparseDiffMatrix q r k|)

/-- Directional spatial convex-combination weight scale for sparse space-time DGSEM. -/
@[expose] noncomputable def spStDirCoeff (pref dk ωk βMin nNorm : ℝ) : ℝ :=
  pref * (dk * ωk * nNorm / (2 * βMin))

/-- Directional Riemann-fan fraction for sparse space-time DGSEM. -/
@[expose] noncomputable def spStDirFrac (ϑ : ℝ → ℝ) (dk ωk nNorm D u uk : ℝ) : ℝ :=
  if dk = 0 then 0 else if D =
    0 then (dk * ωk / 2) * nNorm else dk * ωk * nNorm / (2 * betaEC ϑ u uk)

theorem spStDirFrac_def (ϑ : ℝ → ℝ) (dk ωk nNorm D u uk : ℝ) :
    spStDirFrac ϑ dk ωk nNorm D u uk =
      if dk = 0 then 0 else if D = 0 then (dk * ωk / 2) * nNorm
      else dk * ωk * nNorm / (2 * betaEC ϑ u uk) := by
  rfl

/-- Boolean-indexed directional convex-combination weights for sparse space-time DGSEM. -/
@[expose] noncomputable def spStDirWeight (ϑ : ℝ → ℝ) (pref dk ωk nNorm D βMin u uk : ℝ) :
    Bool → ℝ
  | false => spStDirCoeff pref dk ωk βMin nNorm - pref * spStDirFrac ϑ dk ωk nNorm D u uk
  | true => pref * spStDirFrac ϑ dk ωk nNorm D u uk

theorem spStDirWeight_false (ϑ : ℝ → ℝ) (pref dk ωk nNorm D βMin u uk : ℝ) :
    spStDirWeight ϑ pref dk ωk nNorm D βMin u uk false =
      spStDirCoeff pref dk ωk βMin nNorm - pref * spStDirFrac ϑ dk ωk nNorm D u uk := by
  rfl

theorem spStDirWeight_true (ϑ : ℝ → ℝ) (pref dk ωk nNorm D βMin u uk : ℝ) :
    spStDirWeight ϑ pref dk ωk nNorm D βMin u uk true =
      pref * spStDirFrac ϑ dk ωk nNorm D u uk := by
  rfl

/-- Directional intermediate Riemann-fan state for sparse space-time DGSEM. -/
@[expose] noncomputable def spStDirPt (ϑ : ℝ → ℝ) (f : ℝ →
    SpVec2) (dk ωk D u uk : ℝ) (n : SpVec2) : ℝ :=
  if dk = 0 then u else if D = 0 then uk
  else calU ϑ f u uk ((if 0 ≤ D then (1 : ℝ) else -1) • n) ((dk * ωk) / (8 * betaEC ϑ u uk * |D|))

theorem spStDirPt_def (ϑ : ℝ → ℝ) (f : ℝ → SpVec2) (dk ωk D u uk : ℝ) (n : SpVec2) :
    spStDirPt ϑ f dk ωk D u uk n =
      if dk = 0 then u else if D = 0 then uk
      else calU ϑ f u uk ((if 0 ≤ D then (1 : ℝ) else -1) • n)
        ((dk * ωk) / (8 * betaEC ϑ u uk * |D|)) := by
  rfl

/-- Directional split residual contribution in the sparse space-time fixed-point operator. -/
@[expose] noncomputable def spStDirRes (ϑ : ℝ → ℝ) (f : ℝ → SpVec2) (pref dk ωk βMin D : ℝ)
    (n : SpVec2) (u uk : ℝ) : ℝ :=
  spStDirCoeff pref dk ωk βMin ‖n‖ * u -
    pref * (2 * D * (ecFlux ϑ f u uk n - ⟪f u, n⟫_ℝ) + (dk * ωk / 2) * ‖n‖ * (u - uk))

/-- Boundary interface convex-combination weight for sparse space-time DGSEM. -/
@[expose] noncomputable def spStCoeffB {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) (αIf : ℝ)
    (q : ℕ) (dt : ℝ) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) (e : EdgeSide)
    (k : Fin (p + 1)) : ℝ := if (i, j) = edgeNode p e k then
  (gllRefWeights q r * dt / (2 * gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j)) *
    (2 * αIf * gllRefWeights p k * mesh.faceJac κ e k) else 0

theorem spStCoeffB_def {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) (αIf : ℝ)
    (q : ℕ) (dt : ℝ) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) (e : EdgeSide)
    (k : Fin (p + 1)) :
    spStCoeffB mesh αIf q dt κ i j r e k = if (i, j) = edgeNode p e k then
      (gllRefWeights q r * dt / (2 * gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j)) *
        (2 * αIf * gllRefWeights p k * mesh.faceJac κ e k) else 0 := by
  rfl

/-- Positive denominator of the sparse space-time fixed-point map. -/
@[expose] noncomputable def spStDenom {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (βMin αIf : ℝ) (q : ℕ) (dt dn : ℝ) (d : K → ℝ) (κ : K) (i j : Fin (p + 1))
    (r : Fin (q + 1)) : ℝ :=
  let pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
  (if r = 0 then (1 : ℝ) else 0) + 1 + (∑ m : Fin (q + 1), spStCoeffT q dn r m) +
    (∑ k, if k = i then 0 else spStDirCoeff pref (d κ)
      (gllRefWeights p k) βMin ‖mesh.nXi κ i k j‖) +
    (∑ k, if k = j then 0 else spStDirCoeff pref (d κ)
      (gllRefWeights p k) βMin ‖mesh.nEta κ i j k‖) +
    (∑ e : EdgeSide, ∑ k : Fin (p + 1), spStCoeffB mesh αIf q dt κ i j r e k)

/-- Numerator of the sparse space-time fixed-point map. -/
@[expose] noncomputable def spStNumer {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (ϑ : ℝ → ℝ) (f : ℝ → SpVec2) (hIf : ℝ → ℝ → SpVec2 → ℝ) (βMin αIf : ℝ) (q : ℕ) (dt dn : ℝ)
    (d : K → ℝ) (UPrev : SpDGField K p) (U : SpSTField K p q) (κ : K) (i j : Fin (p + 1))
    (r : Fin (q + 1)) : ℝ :=
  let u := U κ i j r; let pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
  (if r = 0 then UPrev κ i j else 0) + u + (∑ m, if m = r then 0 else spStCoeffT q dn r m * u -
      gllRefWeights q r * (dn * gllRefWeights q m * (u - U κ i j m) + 2 * sparseDiffMatrix q r m *
        (ecTimeFlux ϑ u (U κ i j m) - u))) +
    (∑ k, if k = i then 0 else spStDirRes ϑ f pref (d κ) (gllRefWeights p k) βMin
      (sparseDiffMatrix p i k) (mesh.nXi κ i k j) u (U κ k j r)) +
    (∑ k, if k = j then 0 else spStDirRes ϑ f pref (d κ) (gllRefWeights p k) βMin
      (sparseDiffMatrix p j k) (mesh.nEta κ i j k) u (U κ i k r)) +
    (∑ e, ∑ k, if (i, j) = edgeNode p e k then spStCoeffB mesh αIf q dt κ i j r e k *
      threePointStep hIf u u (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
        (mesh.faceNormal κ e k) αIf else 0)

theorem spStCoeff_nonneg {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q)
    {βMin αIf dt dn : ℝ} (hβ : 0 < βMin) (hα : 0 < αIf) (hdt : 0 ≤ dt) (hdn : 0 ≤ dn)
    {d : K → ℝ} (hd : ∀ κ, 0 ≤ d κ) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) :
    (∀ m, 0 ≤ spStCoeffT q dn r m) ∧ (∀ e k, 0 ≤ spStCoeffB mesh αIf q dt κ i j r e k) ∧
      1 ≤ spStDenom mesh βMin αIf q dt dn d κ i j r := by
  have hjac := sparse_jac_pos mesh κ i j; have hwr := (gllRefWeights_pos hq r).le
  have hwi := (gllRefWeights_pos mesh.hp i).le; have hwj := (gllRefWeights_pos mesh.hp j).le
  have hT : ∀ m, 0 ≤ spStCoeffT q dn r m := fun m ↦ by
    dsimp only [spStCoeffT]; split_ifs <;> positivity [hwr, (gllRefWeights_pos hq m).le]
  have hB : ∀ e k, 0 ≤ spStCoeffB mesh αIf q dt κ i j r e k := fun e k ↦ by
    dsimp only [spStCoeffB]; split_ifs <;> positivity [hwr, hdt, hwi, hwj,
      (gllRefWeights_pos mesh.hp k).le, (mesh.faceJac_pos κ e k).le]
  refine ⟨hT, hB, ?_⟩; dsimp only [spStDenom]
  have hr0 : (0 : ℝ) ≤ if r = 0 then 1 else 0 := by split_ifs <;> norm_num
  have hdir : ∀ (idx₀ : Fin (p + 1)) (n : Fin (p + 1) → SpVec2), 0 ≤ ∑ k, if k = idx₀ then 0 else
      spStDirCoeff (gllRefWeights q r * dt / (2 * mesh.jac κ i j)) (d κ) (gllRefWeights p k) βMin
        ‖n k‖ := fun _ n ↦ Finset.sum_nonneg fun k _ ↦ by
    dsimp only [spStDirCoeff]; split_ifs <;> positivity [hd κ, (gllRefWeights_pos mesh.hp k).le]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ hT m, hdir i (mesh.nXi κ i · j),
    hdir j (mesh.nEta κ i j), Finset.sum_nonneg (s := Finset.univ) fun e _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hB e k]

private lemma spStDir_diff_scaled {p : ℕ} (ϑ : ℝ → ℝ) (hϑ : IsStrictConvexEntropy ϑ)
    (f : ℝ → SpVec2) (βMin ωr dt dk ωi ωj jacκ : ℝ) (hwi : ωi ≠ 0) (hwj : ωj ≠ 0)
    (hjac : jacκ ≠ 0) (idx₀ : Fin (p + 1)) (D : Fin (p + 1) → ℝ)
    (hD : ∀ k, ωi * D k = sparseStiffness p idx₀ k) (n : Fin (p + 1) → SpVec2)
    (uSeq : Fin (p + 1) → ℝ) :
    (∑ k, if k = idx₀ then 0 else spStDirCoeff (ωr * dt / (2 * jacκ)) dk (gllRefWeights p k)
        βMin ‖n k‖) * uSeq idx₀ - (∑ k, if k = idx₀ then 0 else spStDirRes ϑ f
        (ωr * dt / (2 * jacκ)) dk (gllRefWeights p k) βMin (D k) (n k) (uSeq idx₀) (uSeq k)) =
      (ωr * dt / 2) * ((ωi * ωj * jacκ)⁻¹ *
        (2 * (ωj * ∑ k, sparseStiffness p idx₀ k * ecFlux ϑ f (uSeq idx₀) (uSeq k) (n k)) +
          dk * ωi * ωj * ∑ k, (gllRefWeights p k / 2) * ‖n k‖ * (uSeq idx₀ - uSeq k))) -
        (ωr * dt / jacκ) * ∑ k, D k * ⟪f (uSeq idx₀), n k⟫_ℝ := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  trans ∑ k, ((ωr * dt / 2) * ((ωi * ωj * jacκ)⁻¹ *
      (2 * (ωj * ((ωi * D k) * ecFlux ϑ f (uSeq idx₀) (uSeq k) (n k))) +
        dk * ωi * ωj * ((gllRefWeights p k / 2) * ‖n k‖ * (uSeq idx₀ - uSeq k)))) -
      (ωr * dt / jacκ) * (D k * ⟪f (uSeq idx₀), n k⟫_ℝ))
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [spStDirRes]; split_ifs with hk
    · simp only [hk, sub_self, mul_zero, add_zero, zero_mul]
      rw [ecFlux_self hϑ]; field_simp [hwi, hwj, hjac]; ring
    · field_simp [hwi, hwj, hjac]; ring
  · simp_rw [hD, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem spStStepOp_fixedPt_iff {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    (hq : 1 ≤ q) {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → SpVec2}
    {hIf : ℝ → ℝ → SpVec2 → ℝ} {m M L₁ L₂ βMin αIf dt dn : ℝ} (hβ : 0 < βMin) (hα : 0 < αIf)
    (hdt : 0 ≤ dt) (hdn : 0 ≤ dn) {d : K → ℝ} (hd : ∀ κ, 0 ≤ d κ)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (UPrev : SpDGField K p)
    (U : SpSTField K p q) (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M) :
    (∀ κ i j r, spStNumer mesh ϑ f hIf βMin αIf q dt dn d UPrev U κ i j r /
        spStDenom mesh βMin αIf q dt dn d κ i j r = U κ i j r) ↔
      IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U := by
  rw [isSparseSpaceTimeDGSEMSolution_iff]; refine forall₄_congr fun κ i j r ↦ ?_
  have hden := zero_lt_one.trans_le (spStCoeff_nonneg mesh hq hβ hα hdt hdn hd κ i j r).2.2
  have hvol := (sparse_cellVol_pos mesh κ i j).ne'; have hwi := (gllRefWeights_pos mesh.hp i).ne'
  have hwj := (gllRefWeights_pos mesh.hp j).ne'; have hjac := (sparse_jac_pos mesh κ i j).ne'
  have hT_diff : (if r = 0 then (1 : ℝ) else 0) * U κ i j r + (∑ k, spStCoeffT q dn r k) *
        U κ i j r - ((if r = 0 then UPrev κ i j else 0) + ∑ k, if k = r then 0 else
          spStCoeffT q dn r k * U κ i j r - gllRefWeights q r * (dn * gllRefWeights q k *
            (U κ i j r - U κ i j k) + 2 * sparseDiffMatrix q r k *
            (ecTimeFlux ϑ (U κ i j r) (U κ i j k) - U κ i j r))) =
      sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r := by
    let Q := sparseStiffness q
    have hD0 : ∑ k, 2 * Q r k * U κ i j r = 0 := by
      simp_rw [← Finset.sum_mul, Q, ← Finset.mul_sum, sparseStiffness_row_sum, mul_zero, zero_mul]
    have hT_sum : (∑ k, spStCoeffT q dn r k) * U κ i j r - ∑ k, (if k = r then 0 else
          spStCoeffT q dn r k * U κ i j r - gllRefWeights q r * (dn * gllRefWeights q k *
            (U κ i j r - U κ i j k) + 2 * sparseDiffMatrix q r k *
            (ecTimeFlux ϑ (U κ i j r) (U κ i j k) - U κ i j r))) =
        (∑ k, 2 * Q r k * ecTimeFlux ϑ (U κ i j r) (U κ i j k)) +
          dn * gllRefWeights q r * ∑ k, gllRefWeights q k * (U κ i j r - U κ i j k) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      trans ∑ k, (2 * Q r k * (ecTimeFlux ϑ (U κ i j r) (U κ i j k) - U κ i j r) +
          dn * gllRefWeights q r * (gllRefWeights q k * (U κ i j r - U κ i j k)))
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [spStCoeffT, Q]
        rw [← stiffnessMatrix_sparseDiffMatrix hq, stiffnessMatrix_apply]; split_ifs with hkr
        · simp only [hkr, sub_self, mul_zero, add_zero]; rw [ecTimeFlux_self hϑ]; ring
        · ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hD0, sub_zero]
    dsimp only [Q] at hT_sum; rw [sparseSpaceTimeTimeOp_def]
    split_ifs with hr <;> [simp [hr] at hT_sum ⊢; skip] <;> linarith
  have hQ_eq : ∀ idx₀ k : Fin (p + 1),
      gllRefWeights p idx₀ * sparseDiffMatrix p idx₀ k = sparseStiffness p idx₀ k := fun idx₀ k ↦ by
    rw [← stiffnessMatrix_sparseDiffMatrix mesh.hp, stiffnessMatrix_apply]
  have hX := spStDir_diff_scaled ϑ hϑ f βMin (gllRefWeights q r) dt (d κ) (gllRefWeights p i)
    (gllRefWeights p j) (mesh.jac κ i j) hwi hwj hjac i (sparseDiffMatrix p i) (hQ_eq i)
    (mesh.nXi κ i · j) (U κ · j r)
  have hY := spStDir_diff_scaled ϑ hϑ f βMin (gllRefWeights q r) dt (d κ) (gllRefWeights p j)
    (gllRefWeights p i) (mesh.jac κ i j) hwj hwi hjac j (sparseDiffMatrix p j) (hQ_eq j)
    (mesh.nEta κ i j) (U κ i · r)
  rw [mul_comm (gllRefWeights p j) (gllRefWeights p i)] at hY
  have hB : (∑ e, ∑ k, spStCoeffB mesh αIf q dt κ i j r e k) * U κ i j r - (∑ e, ∑ k, if (i, j) =
        edgeNode p e k then spStCoeffB mesh αIf q dt κ i j r e k * threePointStep hIf (U κ i j r)
        (U κ i j r) (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
        (mesh.faceNormal κ e k) αIf else 0) = (gllRefWeights q r * dt / 2) * (gllRefWeights p i *
        gllRefWeights p j * mesh.jac κ i j)⁻¹ * ∑ e, ∑ k, if (i, j) = edgeNode p e k then
        gllRefWeights p k * mesh.faceJac κ e k * (hIf (U κ i j r) (sparseOuterTrace mesh
          (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) -
          ⟪f (U κ i j r), mesh.faceNormal κ e k⟫_ℝ) else 0 := by
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [spStCoeffB]; split_ifs with hij <;> [skip; ring]
    rw [threePointStep_apply, (hMono.toScalar (mesh.faceNormal_norm κ e k)).consistent
      (hU κ i j r)]; field_simp [hwi, hwj, hjac, hα.ne']; ring
  have hMet := congrArg (fun v ↦ ⟪f (U κ i j r), v⟫_ℝ) (mesh.metric_id κ i j)
  simp only [inner_add_right, inner_zero_right, inner_sum, inner_smul_right] at hMet
  rw [div_eq_iff hden.ne', eq_comm, ← sub_eq_zero, mul_comm (U κ i j r)]
  rw [show spStDenom mesh βMin αIf q dt dn d κ i j r * U κ i j r -
      spStNumer mesh ϑ f hIf βMin αIf q dt dn d UPrev U κ i j r =
      (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j)⁻¹ *
        (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * sparseSpaceTimeTimeOp q
          (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r + (gllRefWeights q r * dt / 2) *
          (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
            sparseDgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j)) from by
    dsimp only [spStDenom, spStNumer] at hT_diff hX hY ⊢
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hvol, one_mul,
      mul_left_comm _ (gllRefWeights q r * dt / 2), sparseDgsemResidual_def,
      sparseDgsemGraphViscosity_def, Finset.sum_add_distrib, mul_add]
    linear_combination hT_diff + hX + hY + hB - (gllRefWeights q r * dt / mesh.jac κ i j) * hMet]
  exact mul_eq_zero.trans (or_iff_right (inv_ne_zero hvol))

theorem spStDir_cfl_bound {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M Lf dk ωk maxRat D u uk : ℝ} (hmM : m < M) (hdk : 0 < dk) (hωk : 0 < ωk)
    (hLf_nn : 0 ≤ Lf) (hmax_nn : 0 ≤ maxRat) (hrat : |D| ≤ maxRat * ωk)
    (hd_ge : 4 * Lf * entropyRatioBound ϑ m M * maxRat ≤ dk) (hD0 : D ≠ 0) :
    0 < (dk * ωk) / (8 * betaEC ϑ u uk * |D|) ∧ Lf ≤ (dk * ωk) / (8 * betaEC ϑ u uk * |D|) := by
  have hLu := one_le_entropyRatioBound hϑ hmM; have hβ := betaEC_pos_and_le_half hϑ u uk
  have hden : 0 < 8 * betaEC ϑ u uk * |D| := by positivity [hβ.1, abs_pos.mpr hD0]
  refine ⟨div_pos (mul_pos hdk hωk) hden, (le_div_iff₀ hden).mpr ?_⟩
  have h1 : 4 * Lf * maxRat ≤ dk := by
    nlinarith [mul_le_mul_of_nonneg_left hLu (by positivity : 0 ≤ 4 * Lf), hmax_nn, hd_ge]
  have h2 : 8 * betaEC ϑ u uk * |D| ≤ 4 * (maxRat * ωk) := by
    nlinarith [hβ.1, hβ.2, hrat, abs_nonneg D]
  nlinarith [mul_le_mul_of_nonneg_left h2 hLf_nn, hωk.le]

private lemma spStDir_weights_nonneg_and_pt_mem {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → SpVec2} {m M Lf βMin pref dk ωk maxRat D u uk : ℝ} (hmM : m < M) (hβ_pos : 0 < βMin)
    (hβ_min : βMin ≤ betaEC ϑ u uk) (hpref : 0 ≤ pref) (hdk : 0 ≤ dk)
    (hωk : 0 < ωk) (hf : IsFluxLipschitzOn f m M Lf) (n : SpVec2) (hn_pos : 0 < ‖n‖)
    (hmax_nn : 0 ≤ maxRat) (hrat : |D| ≤ maxRat * ωk)
    (hd_ge : 4 * Lf * entropyRatioBound ϑ m M * maxRat ≤ dk) (hu : u ∈ Set.Icc m M)
    (huk : uk ∈ Set.Icc m M) : (∀ b : Bool, 0 ≤ spStDirWeight ϑ pref dk ωk ‖n‖ D βMin u uk b) ∧
      spStDirPt ϑ f dk ωk D u uk n ∈ Set.Icc m M := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hnn : 0 ≤ dk * ωk * ‖n‖ := by positivity [norm_nonneg n]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b <;> dsimp only [spStDirWeight, spStDirCoeff, spStDirFrac]
    · split_ifs with hd0 hD0
      · rw [mul_zero, sub_zero]; positivity
      · rw [← mul_sub, show (dk * ωk / 2) * ‖n‖ = dk * ωk * ‖n‖ / 2 by ring]
        exact mul_nonneg hpref (sub_nonneg.mpr
          (div_le_div_of_nonneg_left hnn (mul_pos two_pos hβ_pos)
            (by linarith [(betaEC_pos_and_le_half hϑ u uk).2, hβ_min])))
      · rw [← mul_sub]; exact mul_nonneg hpref (sub_nonneg.mpr (div_le_div_of_nonneg_left hnn
          (mul_pos two_pos hβ_pos) (mul_le_mul_of_nonneg_left hβ_min zero_le_two)))
    · have := (betaEC_pos_and_le_half hϑ u uk).1; split_ifs <;> positivity [norm_nonneg n]
  · dsimp only [spStDirPt]; by_cases hd0 : dk = 0; · simp [hd0, hu]
    by_cases hD0 : D = 0; · simp [hd0, hD0, huk]
    simp only [hd0, hD0, ↓reduceIte]
    obtain ⟨hα', hLf'⟩ := spStDir_cfl_bound hϑ hmM (lt_of_le_of_ne hdk (Ne.symm hd0)) hωk
      hLf_nn hmax_nn hrat hd_ge hD0
    exact hec_over_fan_mpp hϑ hf (sp_sgn_smul_props D (norm_pos_iff.mp hn_pos)).2.1 hα' hLf' hu huk

private lemma spStDir_mul_pt {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → SpVec2}
    {m M Lf βMin pref dk ωk D u uk : ℝ} (hf : IsFluxLipschitzOn f m M Lf) (n : SpVec2)
    (hn_pos : 0 < ‖n‖) (hωk : 0 < ωk) (hd0_or : dk = 0 → Lf = 0 ∨ D = 0)
    (hu : u ∈ Set.Icc m M) (huk : uk ∈ Set.Icc m M) :
    spStDirWeight ϑ pref dk ωk ‖n‖ D βMin u uk false * u +
        spStDirWeight ϑ pref dk ωk ‖n‖ D βMin u uk true * spStDirPt ϑ f dk ωk D u uk n =
      spStDirRes ϑ f pref dk ωk βMin D n u uk := by
  dsimp only [spStDirWeight, spStDirRes]
  suffices hsub : (pref * spStDirFrac ϑ dk ωk ‖n‖ D u uk) * (u - spStDirPt ϑ f dk ωk D u uk n) =
      pref * (2 * D * (ecFlux ϑ f u uk n - ⟪f u, n⟫_ℝ) + (dk * ωk / 2) * ‖n‖ * (u - uk)) by
    linear_combination -hsub
  dsimp only [spStDirFrac, spStDirPt]; by_cases hd0 : dk = 0
  · simp only [hd0, ↓reduceIte, mul_zero, zero_mul, zero_div]
    rcases hd0_or hd0 with rfl | rfl <;> [rw [← qEC_eq_ecFlux, sp_qEC_const_on_Icc hϑ
      (fun _ hw ↦ sp_flux_const_on_Icc_of_Lf_zero hf hw hu) hu huk n]; skip] <;> simp
  by_cases hD0 : D = 0; · simp only [hd0, hD0, ↓reduceIte]; ring
  simp only [hd0, hD0, ↓reduceIte]; set s : ℝ := if 0 ≤ D then 1 else -1; set β := betaEC ϑ u uk
  have hβ_ne : β ≠ 0 := (betaEC_pos_and_le_half hϑ u uk).1.ne'
  obtain ⟨hDs, _, hns⟩ := sp_sgn_smul_props D (norm_pos_iff.mp hn_pos)
  rw [calU_apply, hns, ecFlux_smul_dir, inner_smul_right, ← mul_sub]; conv_rhs => rw [← hDs]
  field_simp [hd0, hωk.ne', hβ_ne, abs_ne_zero.mpr hD0, hn_pos.ne']; ring

private lemma sp_continuousOn_sum' {ι α : Type*} [Fintype ι] [TopologicalSpace α] {s : Set α}
    (g : ι → α → ℝ) (hg : ∀ i, ContinuousOn (g i) s) : ContinuousOn (fun x ↦ ∑ i, g i x) s := by
  classical
  have h := Finset.sum_induction (s := Finset.univ) g (fun f ↦ ContinuousOn f s)
    (fun _ _ a b ↦ a.add b) continuousOn_const fun i _ ↦ hg i
  rwa [show (∑ i, g i) = fun x ↦ ∑ i, g i x from funext fun x ↦ Finset.sum_apply x _ g] at h

private lemma spStStepOp_continuousOn {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → SpVec2} {hIf : ℝ → ℝ → SpVec2 → ℝ}
    {m M L₁ L₂ βMin αIf dt dn : ℝ} {d : K → ℝ} (hf_cont : ContinuousOn f (Set.Icc m M))
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (UPrev : SpDGField K p) :
    ContinuousOn (fun (x : (K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)) → ℝ)
        (t : K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)) ↦
          spStNumer mesh ϑ f hIf βMin αIf q dt dn d UPrev (fun κ i j r ↦ x (κ, i, j, r))
            t.1 t.2.1 t.2.2.1 t.2.2.2 /
          spStDenom mesh βMin αIf q dt dn d t.1 t.2.1 t.2.2.1 t.2.2.2)
      (Set.pi Set.univ fun _ ↦ Set.Icc m M) := by
  let ι := K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m M
  refine continuousOn_pi.mpr fun ⟨κ, i, j, r⟩ ↦ ContinuousOn.div_const ?_ _
  have hc (a : ι) : ContinuousOn (fun x : ι → ℝ ↦ x a) box := (continuous_apply a).continuousOn
  have hm : ∀ (a : ι) x, x ∈ box → x a ∈ Set.Icc m M := fun a _ hx ↦ hx a (Set.mem_univ a)
  have hc_dir : ∀ {idx₀ k : Fin (p + 1)} (D : ℝ) (n : SpVec2) (a b : ι),
      ContinuousOn (fun x : ι → ℝ ↦ if k = idx₀ then 0 else spStDirRes ϑ f
        (gllRefWeights q r * dt / (2 * mesh.jac κ i j)) (d κ) (gllRefWeights p k) βMin D n
        (x a) (x b)) box := fun {idx₀ k} D n a b ↦ by
    by_cases hk : k = idx₀; · simpa [hk] using continuousOn_const
    simp only [hk, ↓reduceIte, spStDirRes]
    have hcf := (hf_cont.comp (hc a) (hm a)).inner (𝕜 := ℝ) (continuousOn_const (c := n))
    have hce := (ecFlux_continuousOn hϑ hf_cont n).comp ((hc a).prodMk (hc b))
      fun x hx ↦ ⟨hm a x hx, hm b x hx⟩
    exact (continuousOn_const.mul (hc a)).sub (continuousOn_const.mul
      ((continuousOn_const.mul (hce.sub hcf)).add (continuousOn_const.mul ((hc a).sub (hc b)))))
  refine ((((continuousOn_const.add (hc (κ, i, j, r))).add (sp_continuousOn_sum' _ fun m' ↦ ?_)).add
    (sp_continuousOn_sum' _ fun k ↦ hc_dir (sparseDiffMatrix p i k) (mesh.nXi κ i k j) (κ, i, j, r)
      (κ, k, j, r))).add (sp_continuousOn_sum' _ fun k ↦ hc_dir (sparseDiffMatrix p j k)
      (mesh.nEta κ i j k) (κ, i, j, r) (κ, i, k, r))).add
    (sp_continuousOn_sum' _ fun e ↦ sp_continuousOn_sum' _ fun k ↦ ?_)
  · by_cases hmr : m' = r; · simpa [hmr] using continuousOn_const
    simp only [hmr, ↓reduceIte]; have hct := (ecTimeFlux_continuousOn hϑ m M).comp
      ((hc (κ, i, j, r)).prodMk (hc (κ, i, j, m'))) fun x hx ↦ ⟨hm _ x hx, hm _ x hx⟩
    exact (continuousOn_const.mul (hc _)).sub (continuousOn_const.mul ((continuousOn_const.mul
      ((hc _).sub (hc _))).add (continuousOn_const.mul (hct.sub (hc _)))))
  · by_cases hbp : (i, j) = edgeNode p e k; swap; · simpa [hbp] using continuousOn_const
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd hbp h, threePointStep_apply, sparseOuterTrace_def]
    let t := mesh.opp (κ, e, k)
    have hc_If : ∀ a b, ContinuousOn (fun x : ι → ℝ ↦ hIf (x a) (x b) (mesh.faceNormal κ e k))
        box := fun a b ↦ (sp_continuousOn_hIf_of_mono hMono (mesh.faceNormal_norm κ e k)).comp
      ((hc a).prodMk (hc b)) fun x hx ↦ ⟨hm a x hx, hm b x hx⟩
    exact continuousOn_const.mul ((hc _).sub (((hc_If _ (t.1, (edgeNode p t.2.1 t.2.2).1,
      (edgeNode p t.2.1 t.2.2).2, r)).sub (hc_If _ _)).div_const _))

theorem spStViscosity_nonneg_and_Lf_zero {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {m M Lf dn : ℝ} (hmM : m < M) (hLf : 0 ≤ Lf)
    {d : K → ℝ} (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn) :
    (∀ κ, 0 ≤ d κ) ∧ 0 ≤ dn ∧ (∀ κ, d κ = 0 → Lf = 0) := by
  have hLu := one_le_entropyRatioBound hϑ hmM; have hp := sparseMaxOffDiagDiffRatio_pos mesh.hp
  refine ⟨fun κ ↦ le_trans (by positivity) (hd κ),
    by nlinarith [sparseMaxOffDiagDiffRatio_nonneg q], fun κ h0 ↦ ?_⟩
  have h4 := hd κ; rw [h0] at h4; nlinarith [mul_pos (zero_lt_one.trans_le hLu) hp]

theorem spSt_convex_decomp {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q)
    {f : ℝ → SpVec2} {hIf : ℝ → ℝ → SpVec2 → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ βMin αIf dt dn : ℝ} (hmM : m < M) (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hβ_pos : 0 < βMin) (hβ_min : ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, βMin ≤ betaEC ϑ uL uR)
    (hα_pos : 0 < αIf) (hCFL_If : L₁ + L₂ ≤ 2 * αIf) (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    (UPrev : SpDGField K p) (U : SpSTField K p q) (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) :
    let u := U κ i j r
    let pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
    let bT : Fin (q + 1) → ℝ := fun m' ↦ if m' = r then 0 else gllRefWeights q r *
      (dn * gllRefWeights q m' - 4 * sparseDiffMatrix q r m' * betaEC ϑ u (U κ i j m'))
    let aT : Fin (q + 1) → ℝ := fun m' ↦ spStCoeffT q dn r m' - bT m'
    let wX : Bool → Fin (p + 1) → ℝ := fun b k ↦ if k = i then 0 else spStDirWeight ϑ pref (d κ)
      (gllRefWeights p k) ‖mesh.nXi κ i k j‖ (sparseDiffMatrix p i k) βMin u (U κ k j r) b
    let ptX : Fin (p + 1) → ℝ := fun k ↦ if k = i then u else spStDirPt ϑ f (d κ)
      (gllRefWeights p k) (sparseDiffMatrix p i k) u (U κ k j r) (mesh.nXi κ i k j)
    let wY : Bool → Fin (p + 1) → ℝ := fun b k ↦ if k = j then 0 else spStDirWeight ϑ pref (d κ)
      (gllRefWeights p k) ‖mesh.nEta κ i j k‖ (sparseDiffMatrix p j k) βMin u (U κ i k r) b
    let ptY : Fin (p + 1) → ℝ := fun k ↦ if k = j then u else spStDirPt ϑ f (d κ)
      (gllRefWeights p k) (sparseDiffMatrix p j k) u (U κ i k r) (mesh.nEta κ i j k)
    let ptB : EdgeSide × Fin (p + 1) → ℝ := fun ek ↦ if (i, j) = edgeNode p ek.1 ek.2 then
      threePointStep hIf u u (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ ek.1 ek.2)
        (mesh.faceNormal κ ek.1 ek.2) αIf else u
    let w : Unit ⊕ Unit ⊕ Fin (q + 1) ⊕ Fin (p + 1) ⊕ Fin (p + 1) ⊕ (EdgeSide × Fin (p + 1)) → ℝ :=
      Sum.elim (fun _ ↦ if r = 0 then 1 else 0) (Sum.elim
        (fun _ ↦ 1 + (∑ m', aT m') + (∑ k, wX false k) + (∑ k, wY false k)) (Sum.elim bT
        (Sum.elim (wX true)
          (Sum.elim (wY true) (fun ek ↦ spStCoeffB mesh αIf q dt κ i j r ek.1 ek.2)))))
    let pt : Unit ⊕ Unit ⊕ Fin (q + 1) ⊕ Fin (p + 1) ⊕ Fin (p + 1) ⊕ (EdgeSide × Fin (p + 1)) → ℝ :=
      Sum.elim (fun _ ↦ UPrev κ i j) (Sum.elim (fun _ ↦ u) (Sum.elim (U κ i j)
        (Sum.elim ptX (Sum.elim ptY ptB))))
    (∀ t, 0 ≤ w t) ∧ (∀ t, pt t ∈ Set.Icc m M) ∧
      ∑ t, w t = spStDenom mesh βMin αIf q dt dn d κ i j r ∧
      ∑ t, w t * pt t = spStNumer mesh ϑ f hIf βMin αIf q dt dn d UPrev U κ i j r := by
  intro u pref bT aT wX ptX wY ptY ptB w pt
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  obtain ⟨hd_nn, hdn_nn, hd0_Lf⟩ := spStViscosity_nonneg_and_Lf_zero mesh hϑ hmM hLf_nn hd hdn
  have hpref : 0 ≤ pref := div_nonneg (mul_nonneg (gllRefWeights_pos hq r).le hdt)
    (by linarith [sparse_jac_pos mesh κ i j])
  have hrat_p : ∀ {k idx₀ : Fin (p + 1)}, k ≠ idx₀ →
      |sparseDiffMatrix p idx₀ k| ≤ sparseMaxOffDiagDiffRatio p * gllRefWeights p k := fun h ↦
    (div_le_iff₀ (gllRefWeights_pos mesh.hp _)).mp (div_sparseDiffMatrix_le mesh.hp (Ne.symm h))
  have hT_ab : ∀ m', 0 ≤ bT m' ∧ 0 ≤ aT m' ∧ aT m' * u + bT m' * U κ i j m' =
      (if m' = r then 0 else spStCoeffT q dn r m' * u - gllRefWeights q r *
        (dn * gllRefWeights q m' * (u - U κ i j m') + 2 * sparseDiffMatrix q r m' *
          (ecTimeFlux ϑ u (U κ i j m') - u))) := fun m' ↦ by
    by_cases hm' : m' = r; · simp [bT, aT, spStCoeffT, hm']
    have hβ := betaEC_pos_and_le_half hϑ u (U κ i j m')
    have hrat :=
      (div_le_iff₀ (gllRefWeights_pos hq m')).mp (div_sparseDiffMatrix_le hq (Ne.symm hm'))
    have hbd : |4 * sparseDiffMatrix q r m' * betaEC ϑ u (U κ i j m')| ≤
        2 * |sparseDiffMatrix q r m'| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hβ.1]
      nlinarith [abs_nonneg (sparseDiffMatrix q r m'), hβ.2]
    have h3 : 2 * sparseMaxOffDiagDiffRatio q ≤ dn := by
      nlinarith [one_le_entropyRatioBound hϑ hmM, sparseMaxOffDiagDiffRatio_nonneg q]
    have hb_nn : 0 ≤ bT m' := by
      dsimp only [bT]; simp only [hm', ↓reduceIte]
      exact mul_nonneg (gllRefWeights_pos hq r).le (sub_nonneg.mpr ((le_abs_self _).trans
        (hbd.trans (by nlinarith [(gllRefWeights_pos hq m').le]))))
    have ha_nn : 0 ≤ aT m' := by
      dsimp only [aT, bT, spStCoeffT]; simp only [hm', ↓reduceIte, ← mul_sub]
      exact mul_nonneg (gllRefWeights_pos hq r).le (by linarith [(abs_le.mp hbd).1])
    refine ⟨hb_nn, ha_nn, ?_⟩
    dsimp only [aT, bT]; simp only [hm', ↓reduceIte]; rw [ecTimeFlux_eq_betaEC hϑ]; ring
  have hwX : ∀ k, (∀ b, 0 ≤ wX b k) ∧ ptX k ∈ Set.Icc m M := fun k ↦ by
    by_cases hk : k = i
    · simp only [wX, ptX, hk, ↓reduceIte]; exact ⟨fun _ ↦ le_rfl, hU κ i j r⟩
    simpa only [wX, ptX, hk, ↓reduceIte] using spStDir_weights_nonneg_and_pt_mem hϑ hmM hβ_pos
      (hβ_min _ (hU κ i j r) _ (hU κ k j r)) hpref (hd_nn κ) (gllRefWeights_pos mesh.hp k) hf
      (mesh.nXi κ i k j) (mesh.nXi_pos κ i k j) (sparseMaxOffDiagDiffRatio_nonneg p) (hrat_p hk)
      (hd κ) (hU κ i j r) (hU κ k j r)
  have hwY : ∀ k, (∀ b, 0 ≤ wY b k) ∧ ptY k ∈ Set.Icc m M := fun k ↦ by
    by_cases hk : k = j
    · simp only [wY, ptY, hk, ↓reduceIte]; exact ⟨fun _ ↦ le_rfl, hU κ i j r⟩
    simpa only [wY, ptY, hk, ↓reduceIte] using spStDir_weights_nonneg_and_pt_mem hϑ hmM hβ_pos
      (hβ_min _ (hU κ i j r) _ (hU κ i k r)) hpref (hd_nn κ) (gllRefWeights_pos mesh.hp k) hf
      (mesh.nEta κ i j k) (mesh.nEta_pos κ i j k) (sparseMaxOffDiagDiffRatio_nonneg p) (hrat_p hk)
      (hd κ) (hU κ i j r) (hU κ i k r)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · rcases t with _ | _ | m' | k | k | ⟨e, k⟩
    · dsimp only [w]; split_ifs <;> norm_num
    · exact add_nonneg (add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun m' _ ↦
        (hT_ab m').2.1)) (Finset.sum_nonneg fun k _ ↦ (hwX k).1 false))
        (Finset.sum_nonneg fun k _ ↦ (hwY k).1 false)
    · exact (hT_ab m').1
    · exact (hwX k).1 true
    · exact (hwY k).1 true
    · exact (spStCoeff_nonneg mesh hq hβ_pos hα_pos hdt hdn_nn hd_nn κ i j r).2.1 e k
  · rcases t with _ | _ | m' | k | k | ⟨e, k⟩
    · exact hUPrev κ i j
    · exact hU κ i j r
    · exact hU κ i j m'
    · exact (hwX k).2
    · exact (hwY k).2
    · by_cases hbp : (i, j) = edgeNode p e k
      · simpa only [pt, Sum.elim_inr, ptB, hbp, ↓reduceIte] using threePointStep_mem_Icc
          (hMono.toScalar (mesh.faceNormal_norm κ e k)) hα_pos hCFL_If (hU κ i j r) (hU κ i j r)
          (sparseOuterTrace_mem_Icc mesh (fun κ' i' j' ↦ hU κ' i' j' r) κ e k)
      · simpa only [pt, Sum.elim_inr, ptB, hbp, ↓reduceIte] using hU κ i j r
  · simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      Fintype.sum_prod_type, spStDenom]
    have hT_s : (∑ m', aT m') + ∑ m', bT m' = ∑ m', spStCoeffT q dn r m' := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m' _ ↦ by dsimp only [aT]; ring
    have hX_s : (∑ k, wX false k) + ∑ k, wX true k =
        ∑ k, if k = i then 0 else spStDirCoeff pref (d κ) (gllRefWeights p k) βMin
          ‖mesh.nXi κ i k j‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [wX, spStDirWeight]; split_ifs <;> ring
    have hY_s : (∑ k, wY false k) + ∑ k, wY true k =
        ∑ k, if k = j then 0 else spStDirCoeff pref (d κ) (gllRefWeights p k) βMin
          ‖mesh.nEta κ i j k‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [wY, spStDirWeight]; split_ifs <;> ring
    linarith
  · simp only [w, pt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, Fintype.sum_prod_type, spStNumer]
    have h0 : (if r = 0 then (1 : ℝ) else 0) * UPrev κ i j = if r = 0 then UPrev κ i j else 0 := by
      split_ifs <;> simp
    have hT_s : (∑ m', aT m') * u + ∑ m', bT m' * U κ i j m' = ∑ m', if m' = r then 0 else
        spStCoeffT q dn r m' * u - gllRefWeights q r * (dn * gllRefWeights q m' * (u - U κ i j m') +
          2 * sparseDiffMatrix q r m' * (ecTimeFlux ϑ u (U κ i j m') - u)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m' _ ↦ (hT_ab m').2.2
    have hX_s : (∑ k, wX false k) * u + ∑ k, wX true k * ptX k = ∑ k, if k = i then 0 else
        spStDirRes ϑ f pref (d κ) (gllRefWeights p k) βMin (sparseDiffMatrix p i k)
          (mesh.nXi κ i k j) u (U κ k j r) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k = i; · simp [wX, hk]
      simpa only [wX, ptX, hk, ↓reduceIte] using spStDir_mul_pt hϑ hf (mesh.nXi κ i k j)
        (mesh.nXi_pos κ i k j) (gllRefWeights_pos mesh.hp k) (fun h ↦ Or.inl (hd0_Lf κ h))
        (hU κ i j r) (hU κ k j r)
    have hY_s : (∑ k, wY false k) * u + ∑ k, wY true k * ptY k = ∑ k, if k = j then 0 else
        spStDirRes ϑ f pref (d κ) (gllRefWeights p k) βMin (sparseDiffMatrix p j k)
          (mesh.nEta κ i j k) u (U κ i k r) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k = j; · simp [wY, hk]
      simpa only [wY, ptY, hk, ↓reduceIte] using spStDir_mul_pt hϑ hf (mesh.nEta κ i j k)
        (mesh.nEta_pos κ i j k) (gllRefWeights_pos mesh.hp k) (fun h ↦ Or.inl (hd0_Lf κ h))
        (hU κ i j r) (hU κ i k r)
    have hB_s : ∑ e, ∑ k, spStCoeffB mesh αIf q dt κ i j r e k * ptB (e, k) = ∑ e, ∑ k,
        if (i, j) = edgeNode p e k then spStCoeffB mesh αIf q dt κ i j r e k * threePointStep hIf
          u u (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
          (mesh.faceNormal κ e k) αIf else 0 :=
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [ptB, spStCoeffB]; split_ifs <;> ring
    rw [h0, ← hT_s, ← hX_s, ← hY_s, ← hB_s]; ring

/-- **Theorem 4.2 (Sparse Low-Order Existence, `rk:sparse_low_order`,
`th:exist_uniq_sol_stDGSEM_GV`)**: under the sparse graph-viscosity thresholds `hd` and `hdn`, the
sparse low-order space-time implicit DGSEM admits a solution `U` taking all nodal values in
`[m, M]`. -/
theorem exists_sparseSpaceTimeDGSEMSolution_mem_Icc {K : Type*} {p q : ℕ}
    (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃ U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc m M) ∧
        IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
          dt dn d UPrev U := by
  by_cases hK : Nonempty K; swap
  · exact ⟨fun _ _ _ _ ↦ 0, fun κ ↦ False.elim (hK ⟨κ⟩),
      (isSparseSpaceTimeDGSEMSolution_iff _ _ _ _ _ _ _ _ _ _ _).mpr fun κ ↦ False.elim (hK ⟨κ⟩)⟩
  obtain ⟨κ₀⟩ := hK; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  by_cases hm_eq : m = M
  · subst hm_eq
    refine ⟨fun _ _ _ _ ↦ m, fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
      (isSparseSpaceTimeDGSEMSolution_iff _ _ _ _ _ _ _ _ _ _ _).mpr fun κ i j r ↦ ?_⟩
    have hMet := congrArg (fun v ↦ ⟪f m, v⟫_ℝ) (mesh.metric_id κ i j)
    simp only [inner_add_right, inner_zero_right, inner_sum, inner_smul_right] at hMet
    have hT0 : sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (fun _ ↦ m) r = 0 := by
      rw [sparseSpaceTimeTimeOp_def, le_antisymm (hUPrev κ i j).2 (hUPrev κ i j).1]
      simp only [ecTimeFlux_self hϑ, sub_self, ite_self, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sparseStiffness_row_sum, mul_zero, zero_mul]
    have hR0 : sparseDgsemResidual mesh f (ecFlux ϑ f) hIf (fun _ _ _ ↦ m) κ i j = 0 := by
      rw [sparseDgsemResidual_def]; simp only [ecFlux_self hϑ, sparseOuterTrace_def,
        (hMono.toScalar (mesh.faceNormal_norm κ _ _)).consistent ⟨le_rfl, le_rfl⟩, sub_self,
        mul_zero, Finset.sum_const_zero, ite_self, add_zero,
        ← stiffnessMatrix_sparseDiffMatrix mesh.hp, stiffnessMatrix_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      linear_combination 2 * gllRefWeights p i * gllRefWeights p j * hMet
    simp [hT0, hR0, sparseDgsemGraphViscosity_def]
  have hm_lt : m < M := lt_of_le_of_ne hmM hm_eq
  obtain ⟨βMin, hβ_pos, _, hβ_min⟩ := sp_exists_betaEC_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_If : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  obtain ⟨hd_nn, hdn_nn, _⟩ := spStViscosity_nonneg_and_Lf_zero mesh hϑ hm_lt
    ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 hd hdn
  let ι := K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)
  let T : (ι → ℝ) → (ι → ℝ) := fun x t ↦
    spStNumer mesh ϑ f hIf βMin αIf q dt dn d UPrev (fun κ i j r ↦ x (κ, i, j, r))
      t.1 t.2.1 t.2.2.1 t.2.2.2 / spStDenom mesh βMin αIf q dt dn d t.1 t.2.1 t.2.2.1 t.2.2.2
  have hT_maps : Set.MapsTo T (Set.pi Set.univ fun _ ↦ Set.Icc m M)
      (Set.pi Set.univ fun _ ↦ Set.Icc m M) := fun x hx ⟨κ, i, j, r⟩ _ ↦ by
    let U : SpSTField K p q := fun κ' i' j' r' ↦ x (κ', i', j', r')
    have hU : ∀ κ' i' j' r', U κ' i' j' r' ∈ Set.Icc m M := fun _ _ _ _ ↦ hx _ (Set.mem_univ _)
    obtain ⟨hw_nn, hpt_mem, hw_sum, hw_pt⟩ := spSt_convex_decomp mesh hq hm_lt hϑ hf hMono
      hβ_pos hβ_min hα_pos hCFL_If hdt d hd hdn UPrev U hUPrev hU κ i j r
    have hden :=
      zero_lt_one.trans_le (spStCoeff_nonneg mesh hq hβ_pos hα_pos hdt hdn_nn hd_nn κ i j r).2.2
    dsimp only [T]; rw [← hw_pt, ← hw_sum]; constructor
    · rw [le_div_iff₀ (hw_sum ▸ hden), mul_comm m, Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hpt_mem t).1 (hw_nn t)
    · rw [div_le_iff₀ (hw_sum ▸ hden), mul_comm M, Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hpt_mem t).2 (hw_nn t)
  obtain ⟨x, hx_mem, hx_fix⟩ := FixedPoint.exists_fixedPt_pi_Icc hmM
    (spStStepOp_continuousOn mesh hϑ (continuousOn_of_isFluxLipschitzOn hf) hMono UPrev) hT_maps
  exact ⟨fun κ i j r ↦ x (κ, i, j, r), fun _ _ _ _ ↦ hx_mem _ (Set.mem_univ _),
    (spStStepOp_fixedPt_iff mesh hq hϑ hβ_pos hα_pos hdt hdn_nn hd_nn hMono UPrev _ fun _ _ _ _ ↦
      hx_mem _ (Set.mem_univ _)).mp fun κ i j r ↦ congrFun hx_fix (κ, i, j, r)⟩

end SparseExistence

end Papers.arxiv_2406_14317
