module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.Defs
public import Papers.arxiv_2412_16347.AUCMatrix
public import Papers.arxiv_2412_16347.FundamentalSolution

/-!
# Regularity of Quadratic Storage Functions (Section 3)

This module formalizes Section 3 of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems* (`arXiv:2412.16347`,
`main.tex`, lines 555–665):

* `passiveInequality` and `passiveInequality_quad` — Lemma 3.1 (`lem:passiveInequality`):
  storage functions decrease along homogeneous trajectories `t ↦ X(t) x₀`, and for quadratic
  storage functions `V_Q`, the congruent matrix `Q^X(t) = X(t)ᴴ Q(t) X(t)` is weakly
  monotonically decreasing (hence in `AUC_loc` with `deriv Q^X ≤ 0` a.e.).
* `storageFunction_auc` — Theorem 3.2 (`thm:storageFunctionAUC`): every matrix function
  `Q : T → S_+^n(ℂ)` inducing a quadratic storage function lies in `AUC_loc(T, S_+^n(ℂ))`.
* `storageFunction_discontinuities` — Lemma 3.3 (`lem:storageFunctionDiscontinuities`):
  replacing `Q(t)` at discontinuities by any `Qt(t) ∈ S_+^n(ℂ)` between the one-sided limits
  `Q(t⁺) ≤ Qt(t) ≤ Q(t⁻)` preserves the storage function property.
* `storageFunction_rightLimit` — Theorem 3.4 (unnamed theorem, `main.tex:652-659`):
  the pointwise right limit `Qt(t) = lim_{s → t⁺} Q(s)` agrees with `Q` a.e., satisfies
  `Qt(t) ≤ Q(t)` everywhere on `T`, is right-continuous, and defines a storage function.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Helper: zero-input state-input-output trajectory -/

private theorem hom_isStateInputOutputSol {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T sys.A t₀ X) (x₀ : Fin n → ℂ) :
    IsStateInputOutputSol sys (fun t => X t *ᵥ x₀) 0 (fun t => sys.C t *ᵥ (X t *ᵥ x₀)) := by
  have hhom := (fundamentalSolution_hom_eq hT sys.hA ht₀ hX x₀).1
  have hcont : ContinuousOn (fun t => X t *ᵥ x₀) T := hhom.1.continuousOn hT.isOpen
  have hx_inf : TauCeti.MemLpLocReal ⊤ T (fun t => X t *ᵥ x₀) :=
    memLpLocReal_of_continuousOn hcont
  have hy_mem : TauCeti.MemLpLocReal 2 T (fun t => sys.C t *ᵥ (X t *ᵥ x₀)) := by
    have : ENNReal.HolderTriple 2 ⊤ 2 := ⟨by simp⟩
    exact memLpLocReal_mulVec sys.hC hx_inf
  rw [isStateInputOutputSol_iff]
  refine ⟨hhom.1, TauCeti.memLpLocReal_zero, hy_mem, ?_, ?_⟩
  · filter_upwards [hhom.2.1] with t ht
    simp [ht]
  · exact Filter.Eventually.of_forall fun t => by simp

/-! ### Lemma 3.1 (`lem:passiveInequality`) -/

/-- Lemma 3.1 (`lem:passiveInequality`, first part): along every homogeneous trajectory
`t ↦ X(t) x₀` of a passive LTV system, any storage function `V` is weakly decreasing in time. -/
theorem passiveInequality {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {V : ℝ → (Fin n → ℂ) → ℝ} (hV : IsStorageFunction sys V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T sys.A t₀ X) (x₀ : Fin n → ℂ)
    {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s) :
    V s (X s *ᵥ x₀) ≤ V r (X r *ᵥ x₀) := by
  have hsol := hom_isStateInputOutputSol hT sys ht₀ hX x₀
  have hdiss := (isStorageFunction_iff.mp hV).2.2 _ _ _ hsol r hr s hs hrs
  have hzero :
      ∫ t in r..s, supplyRate (0 : ℝ → Fin m → ℂ) (fun t => sys.C t *ᵥ (X t *ᵥ x₀)) t = 0 := by
    simp [supplyRate_apply]
  rw [hzero] at hdiss
  linarith

/-- Lemma 3.1 (`lem:passiveInequality`, second part): for a quadratic storage function `V_Q`
with `Q : T → S_+^n(ℂ)`, the transformed matrix `Q^X(t) = X(t)ᴴ Q(t) X(t)` is pointwise PSD,
weakly monotonically decreasing on `T`, lies in `AUC_loc(T, S_+^n(ℂ))`, and satisfies
`deriv Q^X(t) ≤ 0` for a.e. `t ∈ T`. -/
theorem passiveInequality_quad {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hV : IsStorageFunction sys (quadStorage Q))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T sys.A t₀ X) :
    let QX : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (X t)ᴴ * Q t * X t
    (∀ t ∈ T, (QX t).PosSemidef) ∧
      IsWeaklyDecreasing T QX ∧
      IsMatrixAUCLoc T QX ∧
      (∀ᵐ t ∂volume.restrict T, deriv QX t ≤ 0) := by
  intro QX
  have hQX_psd : ∀ t ∈ T, (QX t).PosSemidef := fun t ht =>
    (hQ_psd t ht).conjTranspose_mul_mul_same (X t)
  have hQX_herm : ∀ t ∈ T, (QX t).IsHermitian := fun t ht => (hQX_psd t ht).isHermitian
  have hQX_dec : IsWeaklyDecreasing T QX := by
    rw [isWeaklyDecreasing_iff]
    refine ⟨hQX_herm, fun r hr s hs hrs => ?_⟩
    rw [isHermitian_le_iff_re_dotProduct (hQX_herm s hs) (hQX_herm r hr)]
    intro x₀
    have hineq := passiveInequality hT sys hV ht₀ hX x₀ hr hs hrs
    have hquad : ∀ t : ℝ, quadStorage Q t (X t *ᵥ x₀) =
        (1 / 2 : ℝ) * (star x₀ ⬝ᵥ QX t *ᵥ x₀).re := by
      intro t
      rw [quadStorage_apply]
      congr 2
      simp only [QX, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [hquad s, hquad r] at hineq
    linarith
  have hchar := (weaklyDecreasing_iff_auc_and_deriv_nonpos hT hQX_herm).mp hQX_dec
  exact ⟨hQX_psd, hQX_dec, hchar.1, hchar.2⟩

/-! ### Theorem 3.2 (`thm:storageFunctionAUC`) -/

/-- Theorem 3.2 (`thm:storageFunctionAUC`): if `V_Q` with `Q : T → S_+^n(ℂ)` is a storage
function for an LTV system on an open interval `T`, then `Q ∈ AUC_loc(T, S_+^n(ℂ))`. -/
theorem storageFunction_auc {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hV : IsStorageFunction sys (quadStorage Q)) :
    IsMatrixAUCLoc T Q := by
  obtain ⟨t₀, ht₀⟩ := hT.nonempty
  obtain ⟨X, hX⟩ := fundamentalSolution_exists hT sys.hA ht₀
  have hQX_auc := (passiveInequality_quad hT sys hQ_psd hV ht₀ hX).2.2.1
  have hX_unit := fundamentalSolution_isUnit hT sys.hA ht₀ hX
  have hXinv_ac := (fundamentalSolution_inv_W11Loc hT sys.hA ht₀ hX).1
  have hcong := aucLoc_congruence hT hQX_auc hXinv_ac
  have heq : ∀ t ∈ T, ((X t)⁻¹)ᴴ * ((X t)ᴴ * Q t * X t) * (X t)⁻¹ = Q t := by
    intro t ht
    have hdet : IsUnit (X t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hX_unit t ht)
    have hmulR : X t * (X t)⁻¹ = 1 := Matrix.mul_nonsing_inv (X t) hdet
    have hmulL : ((X t)⁻¹)ᴴ * (X t)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hmulR, Matrix.conjTranspose_one]
    calc
      ((X t)⁻¹)ᴴ * ((X t)ᴴ * Q t * X t) * (X t)⁻¹
          = (((X t)⁻¹)ᴴ * (X t)ᴴ) * Q t * (X t * (X t)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * Q t * 1 := by rw [hmulL, hmulR]
      _ = Q t := by simp
  rw [isMatrixAUCLoc_iff] at hcong ⊢
  refine ⟨fun t ht => (hQ_psd t ht).isHermitian, fun a ha b hb hab => ?_⟩
  have hsub := hcong.2 a ha b hb hab
  rw [isMatrixAUC_iff] at hsub ⊢
  refine ⟨fun t ht => (hQ_psd t (hT.Icc_subset ha hb ht)).isHermitian, ?_⟩
  obtain ⟨G, hG_H, hG_int, hG_le⟩ := hsub.2
  refine ⟨G, hG_H, hG_int, fun r hr s hs hrs => ?_⟩
  have hle := hG_le r hr s hs hrs
  rw [heq s (hT.Icc_subset ha hb hs), heq r (hT.Icc_subset ha hb hr)] at hle
  exact hle

/-! ### Lemma 3.3 (`lem:storageFunctionDiscontinuities`) -/

private theorem tendsto_quadStorage_of_tendsto {n : ℕ} {x : ℝ → Fin n → ℂ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {t₀ : ℝ} {l : Filter ℝ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    (hx : Tendsto x l (𝓝 (x t₀))) (hQ : Tendsto Q l (𝓝 Q₀)) :
    Tendsto (fun t => quadStorage Q t (x t)) l
      (𝓝 ((1 / 2 : ℝ) * (star (x t₀) ⬝ᵥ Q₀ *ᵥ x t₀).re)) := by
  have hmul : Tendsto (fun t => Q t *ᵥ x t) l (𝓝 (Q₀ *ᵥ x t₀)) :=
    (continuous_matrix_mulVec.tendsto (Q₀, x t₀)).comp (hQ.prodMk_nhds hx)
  have hstar : Tendsto (fun t => star (x t)) l (𝓝 (star (x t₀))) :=
    (continuous_star.tendsto (x t₀)).comp hx
  have hcont_dot : Continuous (fun p : (Fin n → ℂ) × (Fin n → ℂ) => p.1 ⬝ᵥ p.2) := by
    simp only [dotProduct]
    fun_prop
  have hdot : Tendsto (fun t => star (x t) ⬝ᵥ Q t *ᵥ x t) l
      (𝓝 (star (x t₀) ⬝ᵥ Q₀ *ᵥ x t₀)) :=
    (hcont_dot.tendsto (star (x t₀), Q₀ *ᵥ x t₀)).comp (hstar.prodMk_nhds hmul)
  have hre : Tendsto (fun t => (star (x t) ⬝ᵥ Q t *ᵥ x t).re) l
      (𝓝 (star (x t₀) ⬝ᵥ Q₀ *ᵥ x t₀).re) :=
    (Complex.continuous_re.tendsto _).comp hdot
  simpa only [quadStorage_apply] using hre.const_mul (1 / 2 : ℝ)

/-- Lemma 3.3 (`lem:storageFunctionDiscontinuities`): if `V_Q` with `Q ∈ AUC_loc(T, S_+^n(ℂ))`
is a storage function for `sys`, and `Qt : T → S_+^n(ℂ)` satisfies
`lim_{s → t⁺} Q(s) ≤ Qt(t) ≤ lim_{s → t⁻} Q(s)` for all `t ∈ T`, then `V_{Qt}` is also a
storage function for `sys`. -/
theorem storageFunction_discontinuities {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q Qt : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_auc : IsMatrixAUCLoc T Q)
    (hV : IsStorageFunction sys (quadStorage Q))
    (hQt_psd : ∀ t ∈ T, (Qt t).PosSemidef)
    (hbound : ∀ t ∈ T, ∀ Q_minus Q_plus : Matrix (Fin n) (Fin n) ℂ,
      Tendsto Q (𝓝[<] t) (𝓝 Q_minus) → Tendsto Q (𝓝[>] t) (𝓝 Q_plus) →
      Q_plus ≤ Qt t ∧ Qt t ≤ Q_minus) :
    IsStorageFunction sys (quadStorage Qt) := by
  rw [isStorageFunction_iff]
  refine ⟨fun t ht x => quadStorage_nonneg (hQt_psd t ht) x,
    fun t _ => quadStorage_zero Qt t, ?_⟩
  intro x u y hsol t₀ ht₀ t₁ ht₁ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  obtain ⟨Q₀_minus, Q₀_plus, hQ₀_minus, hQ₀_plus⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht₀
  obtain ⟨Q₁_minus, Q₁_plus, hQ₁_minus, hQ₁_plus⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht₁
  have hQ₀_H := (auc_jumps hT hQ_auc ht₀ hQ₀_minus hQ₀_plus).2.1
  have hQ₁_H := (auc_jumps hT hQ_auc ht₁ hQ₁_minus hQ₁_plus).1
  have hb₀ := (hbound t₀ ht₀ Q₀_minus Q₀_plus hQ₀_minus hQ₀_plus).1
  have hb₁ := (hbound t₁ ht₁ Q₁_minus Q₁_plus hQ₁_minus hQ₁_plus).2
  have hsol' := isStateInputOutputSol_iff.mp hsol
  have hx_cont : ContinuousOn x T := hsol'.1.continuousOn hT.isOpen
  have hx_t₀ : Tendsto x (𝓝[>] t₀) (𝓝 (x t₀)) :=
    (hx_cont.continuousAt (hT.mem_nhds ht₀)).tendsto.mono_left nhdsWithin_le_nhds
  have hx_t₁ : Tendsto x (𝓝[<] t₁) (𝓝 (x t₁)) :=
    (hx_cont.continuousAt (hT.mem_nhds ht₁)).tendsto.mono_left nhdsWithin_le_nhds
  have hsup_int : IntervalIntegrable (supplyRate u y) volume t₀ t₁ :=
    memLpLocReal_one_intervalIntegrable hT (memLpLocReal_supplyRate hsol'.2.1 hsol'.2.2.1) ht₀ ht₁
  have hdiss_step : ∀ r s : ℝ, t₀ < r → r < s → s < t₁ →
      quadStorage Q s (x s) - quadStorage Q r (x r) ≤ ∫ t in r..s, supplyRate u y t := by
    intro r s htr hrs hst
    have hrT : r ∈ T := hT.Icc_subset ht₀ ht₁ ⟨htr.le, (hrs.trans hst).le⟩
    have hsT : s ∈ T := hT.Icc_subset ht₀ ht₁ ⟨(htr.trans hrs).le, hst.le⟩
    exact (isStorageFunction_iff.mp hV).2.2 x u y hsol r hrT s hsT hrs.le
  have hmid : ∀ r : ℝ, t₀ < r → r < t₁ →
      (1 / 2 : ℝ) * (star (x t₁) ⬝ᵥ Q₁_minus *ᵥ x t₁).re - quadStorage Q r (x r) ≤
        ∫ t in r..t₁, supplyRate u y t := by
    intro r htr hrt₁
    have hL : Tendsto (fun s => quadStorage Q s (x s) - quadStorage Q r (x r)) (𝓝[<] t₁)
        (𝓝 ((1 / 2 : ℝ) * (star (x t₁) ⬝ᵥ Q₁_minus *ᵥ x t₁).re - quadStorage Q r (x r))) :=
      (tendsto_quadStorage_of_tendsto hx_t₁ hQ₁_minus).sub_const _
    have hR : Tendsto (fun s => ∫ t in r..s, supplyRate u y t) (𝓝[<] t₁)
        (𝓝 (∫ t in r..t₁, supplyRate u y t)) := by
      have hcont_int : ContinuousOn (fun s => ∫ t in r..s, supplyRate u y t) (uIcc t₀ t₁) :=
        intervalIntegral.continuousOn_primitive_interval' hsup_int
          (by rw [Set.uIcc_of_le hlt.le]; exact ⟨htr.le, hrt₁.le⟩)
      have hmem : uIcc t₀ t₁ ∈ 𝓝[<] t₁ := by
        rw [Set.uIcc_of_le hlt.le]
        exact Filter.mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self
      have ht₁_mem : t₁ ∈ uIcc t₀ t₁ := by
        rw [Set.uIcc_of_le hlt.le]; exact right_mem_Icc.mpr hlt.le
      exact (hcont_int t₁ ht₁_mem).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
    have hev : ∀ᶠ s in 𝓝[<] t₁,
        quadStorage Q s (x s) - quadStorage Q r (x r) ≤ ∫ t in r..s, supplyRate u y t := by
      filter_upwards [Ioo_mem_nhdsLT hrt₁] with s hs
      exact hdiss_step r s htr hs.1 hs.2
    exact le_of_tendsto_of_tendsto hL hR hev
  have hlim : (1 / 2 : ℝ) * (star (x t₁) ⬝ᵥ Q₁_minus *ᵥ x t₁).re -
      (1 / 2 : ℝ) * (star (x t₀) ⬝ᵥ Q₀_plus *ᵥ x t₀).re ≤
      ∫ t in t₀..t₁, supplyRate u y t := by
    have hL : Tendsto
        (fun r => (1 / 2 : ℝ) * (star (x t₁) ⬝ᵥ Q₁_minus *ᵥ x t₁).re - quadStorage Q r (x r))
        (𝓝[>] t₀)
        (𝓝 ((1 / 2 : ℝ) * (star (x t₁) ⬝ᵥ Q₁_minus *ᵥ x t₁).re -
          (1 / 2 : ℝ) * (star (x t₀) ⬝ᵥ Q₀_plus *ᵥ x t₀).re)) :=
      tendsto_const_nhds.sub (tendsto_quadStorage_of_tendsto hx_t₀ hQ₀_plus)
    have hR : Tendsto (fun r => ∫ t in r..t₁, supplyRate u y t) (𝓝[>] t₀)
        (𝓝 (∫ t in t₀..t₁, supplyRate u y t)) := by
      have hcont_int : ContinuousOn (fun r => ∫ t in t₁..r, supplyRate u y t) (uIcc t₀ t₁) :=
        intervalIntegral.continuousOn_primitive_interval' hsup_int
          (by rw [Set.uIcc_of_le hlt.le]; exact right_mem_Icc.mpr hlt.le)
      have hneg : ContinuousOn (fun r => ∫ t in r..t₁, supplyRate u y t) (uIcc t₀ t₁) :=
        hcont_int.neg.congr fun r _ => by rw [Pi.neg_apply, intervalIntegral.integral_symm]
      have hmem : uIcc t₀ t₁ ∈ 𝓝[>] t₀ := by
        rw [Set.uIcc_of_le hlt.le]
        exact Filter.mem_of_superset (Ioo_mem_nhdsGT hlt) Ioo_subset_Icc_self
      have ht₀_mem : t₀ ∈ uIcc t₀ t₁ := by
        rw [Set.uIcc_of_le hlt.le]; exact left_mem_Icc.mpr hlt.le
      exact (hneg t₀ ht₀_mem).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
    have hev : ∀ᶠ r in 𝓝[>] t₀,
        (1 / 2 : ℝ) * (star (x t₁) ⬝ᵥ Q₁_minus *ᵥ x t₁).re - quadStorage Q r (x r) ≤
          ∫ t in r..t₁, supplyRate u y t := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with r hr
      exact hmid r hr.1 hr.2
    exact le_of_tendsto_of_tendsto hL hR hev
  have hq₁ : quadStorage Qt t₁ (x t₁) ≤
      (1 / 2 : ℝ) * (star (x t₁) ⬝ᵥ Q₁_minus *ᵥ x t₁).re := by
    rw [quadStorage_apply]
    have h := (isHermitian_le_iff_re_dotProduct (hQt_psd t₁ ht₁).isHermitian hQ₁_H).mp hb₁ (x t₁)
    linarith
  have hq₀ : (1 / 2 : ℝ) * (star (x t₀) ⬝ᵥ Q₀_plus *ᵥ x t₀).re ≤
      quadStorage Qt t₀ (x t₀) := by
    rw [quadStorage_apply]
    have h := (isHermitian_le_iff_re_dotProduct hQ₀_H (hQt_psd t₀ ht₀).isHermitian).mp hb₀ (x t₀)
    linarith
  linarith

/-! ### Theorem 3.4 (Right-continuous equivalent storage function, `main.tex:652-659`) -/

/-- Theorem 3.4 (`main.tex:652-659`): if `V_Q` with `Q ∈ AUC_loc(T, S_+^n(ℂ))` is a storage
function for `sys`, then its pointwise right limit `Qt(t) := lim_{s → t⁺} Q(s)` satisfies
`Qt = Q` a.e. on `T`, `Qt(t) ∈ S_+^n(ℂ)` and `Qt(t) ≤ Q(t)` for all `t ∈ T`, `Qt` is
right-continuous on `T`, and `V_{Qt}` is a storage function for `sys`. -/
theorem storageFunction_rightLimit {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hQ_auc : IsMatrixAUCLoc T Q)
    (hV : IsStorageFunction sys (quadStorage Q)) :
    let Qt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => limUnder (𝓝[>] t) Q
    (∀ t ∈ T, Tendsto Q (𝓝[>] t) (𝓝 (Qt t))) ∧
      (Qt =ᵐ[volume.restrict T] Q) ∧
      (∀ t ∈ T, (Qt t).PosSemidef) ∧
      (∀ t ∈ T, Qt t ≤ Q t) ∧
      (∀ t ∈ T, ContinuousWithinAt Qt (Ici t) t) ∧
      IsStorageFunction sys (quadStorage Qt) := by
  intro Qt
  have hQt_tendsto : ∀ t ∈ T, Tendsto Q (𝓝[>] t) (𝓝 (Qt t)) := by
    intro t ht
    obtain ⟨_, Q_plus, _, hplus⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht
    exact tendsto_nhds_limUnder ⟨Q_plus, hplus⟩
  have hQt_psd : ∀ t ∈ T, (Qt t).PosSemidef := fun t ht =>
    auc_rightLim_posSemidef hT hQ_psd ht (hQt_tendsto t ht)
  have hQt_le : ∀ t ∈ T, Qt t ≤ Q t := by
    intro t ht
    obtain ⟨Q_minus, _, hminus, _⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht
    exact (auc_jumps hT hQ_auc ht hminus (hQt_tendsto t ht)).2.2.1
  have hQt_ae : Qt =ᵐ[volume.restrict T] Q := by
    apply ae_restrict_of_forall_Icc_subset hT.isOpen
    intro a b hab habT
    have hauc := (isMatrixAUCLoc_iff.mp hQ_auc).2 a (habT (left_mem_Icc.mpr hab))
      b (habT (right_mem_Icc.mpr hab)) hab
    filter_upwards [hauc.ae_differentiableAt hab, ae_restrict_mem measurableSet_Icc]
      with t hdiff ht
    have hcont : Tendsto Q (𝓝[>] t) (𝓝 (Q t)) :=
      hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hQt_tendsto t (habT ht)) hcont
  have hQt_rcont : ∀ t ∈ T, ContinuousWithinAt Qt (Ici t) t := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlim := Metric.tendsto_nhds.mp (hQt_tendsto t₀ ht₀) (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hlim
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hT.isOpen t₀ ht₀
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist => ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt
    · simpa using hε
    have htT : t ∈ T := hball₂ (lt_of_lt_of_le hdist (min_le_right _ _))
    have hdist_le : dist (Qt t) (Qt t₀) ≤ ε / 2 := by
      have hdist_t : Tendsto (fun s => dist (Q s) (Qt t₀)) (𝓝[>] t) (𝓝 (dist (Qt t) (Qt t₀))) :=
        (continuous_id.dist continuous_const).tendsto (Qt t) |>.comp (hQt_tendsto t htT)
      have hev : ∀ᶠ s in 𝓝[>] t, dist (Q s) (Qt t₀) ≤ ε / 2 := by
        have hlt_δ₁ : t < t₀ + δ₁ := by
          have h1 : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
          rw [Real.dist_eq, abs_lt] at h1
          linarith
        filter_upwards [Ioo_mem_nhdsGT hlt_δ₁] with s hs
        have hs_dist : dist s t₀ < δ₁ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hlt, hs.1, hs.2]
        exact (hball₁ hs_dist (hlt.trans hs.1)).le
      exact le_of_tendsto hdist_t hev
    linarith
  have hQt_stor : IsStorageFunction sys (quadStorage Qt) := by
    apply storageFunction_discontinuities hT sys hQ_auc hV hQt_psd
    intro t ht Q_minus Q_plus hminus hplus
    have heq : Qt t = Q_plus := tendsto_nhds_unique (hQt_tendsto t ht) hplus
    have hjumps := auc_jumps hT hQ_auc ht hminus hplus
    rw [heq]
    exact ⟨le_rfl, hjumps.2.2.1.trans hjumps.2.2.2⟩
  exact ⟨hQt_tendsto, hQt_ae, hQt_psd, hQt_le, hQt_rcont, hQt_stor⟩

end Papers.arxiv_2412_16347
