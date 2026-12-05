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
public import Papers.arxiv_2412_16347.Regularity
public import Papers.arxiv_2412_16347.NullSpaceWeaklyDecreasing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Null-Space Decomposition of Quadratic Storage Functions (Section 5.2)

This module formalizes Section 5.2 of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems* (`arXiv:2412.16347`,
`main.tex`, lines 1028–1165), using only standard Lean axioms:

* Theorem 5.4 (`nsd_Q_rank_antitone`, `nsd_Q_invertible_congruence`,
  `nsd_Q_unitary_congruence`, `nsd_Q_W11Loc`, and bundled `nsd_Q`): rank monotonicity,
  `W^{1,1}_loc` invertible and unitary congruence decompositions into null-space block form
  (with the sharp left-limit rank repair from Theorem 5.1), and preservation of `W^{1,1}_loc`
  regularity,
* Example 5.6 (`example_unitary_not_sufficient`): an explicit scalar passive LTV system on `ℝ`
  with `Q(t) = (1 + t²) I₁` showing that an invertible `W^{1,1}_loc` congruence can make
  `Vᴴ Q V` weakly decreasing whereas no pointwise unitary congruence can,
* Theorem 5.7 (`exists_passive_LTV_iff_congruence_weaklyDecreasing`): a pointwise positive
  semidefinite matrix function `Q` defines a quadratic storage function for some passive LTV
  system if and only if there exists an invertible `V ∈ W^{1,1}_loc` such that `Vᴴ Q V` is
  weakly monotonically decreasing.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Auxiliary linear-algebraic and regularity lemmas -/

/-- Constant matrix functions are locally absolutely continuous on every set. -/
private theorem locallyAbsolutelyContinuousOn_const {E : Type*} [PseudoMetricSpace E]
    (c : E) (T : Set ℝ) : LocallyAbsolutelyContinuousOn (fun _ : ℝ => c) T := by
  rw [locallyAbsolutelyContinuousOn_iff]
  intro a b _ _
  exact (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Invertible congruence preserves matrix rank. -/
private theorem rank_conjTranspose_mul_mul_of_isUnit {n : ℕ}
    {M X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X) :
    (Xᴴ * M * X).rank = M.rank := by
  have hle₁ : (Xᴴ * M * X).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left (Xᴴ * M) X).trans (Matrix.rank_mul_le_right Xᴴ M)
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hmulR : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdet
  have hmulL : (X⁻¹)ᴴ * Xᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hmulR, Matrix.conjTranspose_one]
  have hrec : (X⁻¹)ᴴ * (Xᴴ * M * X) * X⁻¹ = M := by
    calc
      (X⁻¹)ᴴ * (Xᴴ * M * X) * X⁻¹
          = ((X⁻¹)ᴴ * Xᴴ) * M * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [hmulL, hmulR]
      _ = M := by simp
  have hle₂ : M.rank ≤ (Xᴴ * M * X).rank := by
    calc
      M.rank = ((X⁻¹)ᴴ * (Xᴴ * M * X) * X⁻¹).rank := by rw [hrec]
      _ ≤ ((X⁻¹)ᴴ * (Xᴴ * M * X)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Xᴴ * M * X).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle₁ hle₂

/-- The inverse of an invertible matrix is invertible. -/
private theorem isUnit_inv_of_isUnit {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsUnit L) :
    IsUnit L⁻¹ := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  exact ⟨⟨L⁻¹, L, Matrix.nonsing_inv_mul L hdet, Matrix.mul_nonsing_inv L hdet⟩, rfl⟩

/-- The inverse of an invertible lower-triangular matrix is lower triangular. -/
private theorem lowerTriangular_inv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL_unit : IsUnit L) (hL_lt : ∀ i j : Fin n, i < j → L i j = 0) :
    ∀ i j : Fin n, i < j → L⁻¹ i j = 0 := by
  have hdet_u : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL_unit
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hdet_u
  have hbt : L.BlockTriangular OrderDual.toDual := fun i j hij => hL_lt i j hij
  have hdet_eq : L.det = ∏ i : Fin n, L i i := Matrix.det_of_isLowerTriangular L hbt
  have hdiag : ∀ i : Fin n, L i i ≠ 0 := by
    intro i hi
    apply hdet_u.ne_zero
    rw [hdet_eq]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  suffices h : ∀ k : ℕ, ∀ i : Fin n, i.1 = k → ∀ j : Fin n, i < j → L⁻¹ i j = 0 by
    intro i j hij
    exact h i.1 i rfl j hij
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik j hij
    have hne : i ≠ j := ne_of_lt hij
    have hentry : (L * L⁻¹) i j = 0 := by
      rw [hmul, Matrix.one_apply_ne hne]
    rw [Matrix.mul_apply] at hentry
    have hsum : ∑ a : Fin n, L i a * L⁻¹ a j = L i i * L⁻¹ i j := by
      rw [Finset.sum_eq_single i]
      · intro a _ hai
        rcases lt_or_gt_of_ne hai with hal | hia
        · have hak : a.1 < k := hik ▸ hal
          rw [ih a.1 hak a rfl j (hal.trans hij), mul_zero]
        · rw [hL_lt i a hia, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hsum] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left (hdiag i)

/-- The derivative of a locally absolutely continuous finite-dimensional function is locally
integrable (`L¹_loc`). -/
private theorem memLpLocReal_one_deriv_of_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : Set ℝ} (hT : IsOpenInterval T) {f : ℝ → E}
    (hf : LocallyAbsolutelyContinuousOn f T) :
    TauCeti.MemLpLocReal 1 T (deriv f) := by
  rw [TauCeti.memLpLocReal_iff]
  intro K hKT hK
  obtain ⟨a, b, ha, hb, hab, hK_sub⟩ := hT.exists_Icc_superset_compact hK hKT
  have hfab : AbsolutelyContinuousOnInterval f a b :=
    locallyAbsolutelyContinuousOn_iff.mp hf hab (hT.Icc_subset ha hb)
  have hint_Ioc : IntegrableOn (deriv f) (Ioc a b) volume :=
    hfab.integrableOn_deriv_Ioc
  have hint_Icc : IntegrableOn (deriv f) (Icc a b) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact memLp_one_iff_integrable.mpr (hint_Icc.mono_set hK_sub)

/-- A continuously differentiable scalar function on `ℝ` is locally absolutely continuous on
`univ`. -/
private theorem locallyAbsolutelyContinuousOn_of_continuous_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hcont : Continuous f') :
    LocallyAbsolutelyContinuousOn f univ := by
  rw [locallyAbsolutelyContinuousOn_iff]
  intro a b hab _
  have hnorm_cont : ContinuousOn (fun t => ‖f' t‖) (Icc a b) :=
    continuous_norm.comp_continuousOn hcont.continuousOn
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hnorm_cont
  let M : NNReal := ‖f' tM‖₊
  have hlip : LipschitzOnWith M f (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ => (hderiv t).hasDerivWithinAt)
      (fun t ht => NNReal.coe_le_coe.mp (htM ht))
  rw [← uIcc_of_le hab] at hlip
  exact hlip.absolutelyContinuousOnInterval

/-- Embedding `r ↦ (r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)` is Lipschitz. -/
private theorem lipschitzWith_real_smul_one_fin1 :
    LipschitzWith ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖₊
      (fun r : ℝ => ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
  refine LipschitzWith.of_dist_le_mul fun r s => ?_
  rw [dist_eq_norm, Real.dist_eq, ← sub_smul, ← Complex.ofReal_sub,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, coe_nnNorm, mul_comm]

/-! ### Theorem 5.4 (`thm:NSD_Q`): Null-space decomposition for quadratic storage functions -/

/-- Theorem 5.4(1) (`thm:NSD_Q`): If `V_Q` is a quadratic storage function for an LTV system on an
open interval `T` with pointwise positive semidefinite `Q`, then `t ↦ rank(Q(t))` is weakly
decreasing on `T`. -/
theorem nsd_Q_rank_antitone {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hV : IsStorageFunction sys (quadStorage Q)) :
    AntitoneOn (fun t => (Q t).rank) T := by
  obtain ⟨t₀, ht₀⟩ := hT.nonempty
  obtain ⟨X, hX⟩ := fundamentalSolution_exists hT sys.hA ht₀
  have hX_unit := fundamentalSolution_isUnit hT sys.hA ht₀ hX
  have hQX := passiveInequality_quad hT sys hQ_psd hV ht₀ hX
  have hanti := nullspaceDec_rank_antitone hQX.1 hQX.2.1
  intro s hs t ht hst
  have hle := hanti hs ht hst
  dsimp only at hle
  rwa [rank_conjTranspose_mul_mul_of_isUnit (hX_unit t ht),
    rank_conjTranspose_mul_mul_of_isUnit (hX_unit s hs)] at hle

/-- Theorem 5.4(2) (`thm:NSD_Q`): There exists a pointwise invertible `V ∈ W^{1,1}_loc(T, GL_n)`
such that `Qt(t) := V(t)ᴴ Q(t) V(t)` is pointwise positive semidefinite, weakly decreasing, in
`AUC_loc`, and puts `Qt(t)` and both one-sided limits `Qt(t⁻)` and `Qt(t⁺)` into null-space block
form of their exact ranks, with `rank(Q(s)) → rank(Qt(t⁺))` as `s → t⁺` and
`rank(Q(s)) → r_minus ≥ rank(Qt(t⁻))` as `s → t⁻`. -/
theorem nsd_Q_invertible_congruence {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hV : IsStorageFunction sys (quadStorage Q)) :
    ∃ V : ℝ → Matrix (Fin n) (Fin n) ℂ,
      LocallyAbsolutelyContinuousOn V T ∧
      (∀ t ∈ T, IsUnit (V t)) ∧
      let Qt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (V t)ᴴ * Q t * V t
      IsMatrixAUCLoc T Qt ∧
        (∀ t ∈ T, (Qt t).PosSemidef) ∧
        IsWeaklyDecreasing T Qt ∧
        (∀ t ∈ T, HasNullSpaceBlockForm (Qt t) (Q t).rank (Matrix.rank_le_height (Q t))) ∧
        (∀ t ∈ T, ∀ Qt_minus Qt_plus : Matrix (Fin n) (Fin n) ℂ,
          Tendsto Qt (𝓝[<] t) (𝓝 Qt_minus) →
          Tendsto Qt (𝓝[>] t) (𝓝 Qt_plus) →
          HasNullSpaceBlockForm Qt_minus Qt_minus.rank (Matrix.rank_le_height Qt_minus) ∧
          HasNullSpaceBlockForm Qt_plus Qt_plus.rank (Matrix.rank_le_height Qt_plus) ∧
          Tendsto (fun s => (Q s).rank) (𝓝[>] t) (𝓝 Qt_plus.rank) ∧
          ∃ r_minus : ℕ, Tendsto (fun s => (Q s).rank) (𝓝[<] t) (𝓝 r_minus) ∧
            Qt_minus.rank ≤ r_minus) := by
  obtain ⟨t₀, ht₀⟩ := hT.nonempty
  obtain ⟨X, hX⟩ := fundamentalSolution_exists hT sys.hA ht₀
  have hX_unit := fundamentalSolution_isUnit hT sys.hA ht₀ hX
  have hQX := passiveInequality_quad hT sys hQ_psd hV ht₀ hX
  let QX : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (X t)ᴴ * Q t * X t
  obtain ⟨V₀, hV₀_unit, hQt_auc, hQt_psd, hQt_dec, hQt_blk, hQt_lim⟩ :=
    nullspaceDec_constant_congruence hT hQX.1 hQX.2.1
  let V : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => X t * V₀
  have hV_ac : LocallyAbsolutelyContinuousOn V T :=
    LocallyAbsolutelyContinuousOn.mul_matrix (isFundamentalMatrix_iff.mp hX).1
      (locallyAbsolutelyContinuousOn_const V₀ T)
  have hV_unit : ∀ t ∈ T, IsUnit (V t) := fun t ht => (hX_unit t ht).mul hV₀_unit
  have hQt_eq : (fun t => (V t)ᴴ * Q t * V t) = (fun t => V₀ᴴ * QX t * V₀) := by
    ext t i j
    have hmat : (V t)ᴴ * Q t * V t = V₀ᴴ * QX t * V₀ := by
      simp only [V, QX, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmat]
  refine ⟨V, hV_ac, hV_unit, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hQt_eq] using hQt_auc
  · intro t ht
    dsimp only
    rw [congrFun hQt_eq t]
    exact hQt_psd t ht
  · simpa only [hQt_eq] using hQt_dec
  · intro t ht
    have hblk := hQt_blk t ht
    have hrk : ((X t)ᴴ * Q t * X t).rank = (Q t).rank :=
      rank_conjTranspose_mul_mul_of_isUnit (hX_unit t ht)
    dsimp only
    rw [congrFun hQt_eq t]
    simpa [QX, hrk] using hblk
  · intro t ht Qt_minus Qt_plus hm hp
    rw [hQt_eq] at hm hp
    obtain ⟨hbm, hbp, ⟨r_min, hr_lt, hle_m⟩, hr_gt⟩ := hQt_lim t ht Qt_minus Qt_plus hm hp
    have hmem_gt : ∀ᶠ s in 𝓝[>] t, s ∈ T :=
      nhdsWithin_le_nhds (hT.mem_nhds ht)
    have hmem_lt : ∀ᶠ s in 𝓝[<] t, s ∈ T :=
      nhdsWithin_le_nhds (hT.mem_nhds ht)
    have hr_gt' : Tendsto (fun s => (Q s).rank) (𝓝[>] t) (𝓝 Qt_plus.rank) := by
      refine hr_gt.congr' ?_
      filter_upwards [hmem_gt] with s hs
      exact rank_conjTranspose_mul_mul_of_isUnit (hX_unit s hs)
    have hr_lt' : Tendsto (fun s => (Q s).rank) (𝓝[<] t) (𝓝 r_min) := by
      refine hr_lt.congr' ?_
      filter_upwards [hmem_lt] with s hs
      exact rank_conjTranspose_mul_mul_of_isUnit (hX_unit s hs)
    exact ⟨hbm, hbp, hr_gt', ⟨r_min, hr_lt', hle_m⟩⟩

/-- Theorem 5.4(3) (`thm:NSD_Q`): There exists a pointwise unitary `U ∈ W^{1,1}_loc(T, U(n))`
such that `Qh(t) := U(t)ᴴ Q(t) U(t)` is pointwise positive semidefinite, in `AUC_loc`, and puts
`Qh(t)` and both one-sided limits `Qh(t⁻)` and `Qh(t⁺)` into null-space block form of their exact
ranks, with `rank(Q(s)) → rank(Qh(t⁺))` as `s → t⁺` and
`rank(Q(s)) → r_minus ≥ rank(Qh(t⁻))` as `s → t⁻`. -/
theorem nsd_Q_unitary_congruence {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hV : IsStorageFunction sys (quadStorage Q)) :
    ∃ U : ℝ → Matrix (Fin n) (Fin n) ℂ,
      LocallyAbsolutelyContinuousOn U T ∧
      (∀ t ∈ T, U t ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      let Qh : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (U t)ᴴ * Q t * U t
      IsMatrixAUCLoc T Qh ∧
        (∀ t ∈ T, (Qh t).PosSemidef) ∧
        (∀ t ∈ T, HasNullSpaceBlockForm (Qh t) (Q t).rank (Matrix.rank_le_height (Q t))) ∧
        (∀ t ∈ T, ∀ Qh_minus Qh_plus : Matrix (Fin n) (Fin n) ℂ,
          Tendsto Qh (𝓝[<] t) (𝓝 Qh_minus) →
          Tendsto Qh (𝓝[>] t) (𝓝 Qh_plus) →
          HasNullSpaceBlockForm Qh_minus Qh_minus.rank (Matrix.rank_le_height Qh_minus) ∧
          HasNullSpaceBlockForm Qh_plus Qh_plus.rank (Matrix.rank_le_height Qh_plus) ∧
          Tendsto (fun s => (Q s).rank) (𝓝[>] t) (𝓝 Qh_plus.rank) ∧
          ∃ r_minus : ℕ, Tendsto (fun s => (Q s).rank) (𝓝[<] t) (𝓝 r_minus) ∧
            Qh_minus.rank ≤ r_minus) := by
  obtain ⟨V, hV_ac, hV_unit, hQt_auc, _, _, hQt_blk, hQt_lim⟩ :=
    nsd_Q_invertible_congruence hT sys hQ_psd hV
  obtain ⟨U, L, hU_ac, hL_ac, hU_unitary, hL_unit, hL_lt, _, hV_eq⟩ :=
    exists_ql_factorization_W11Loc hV_ac hV_unit
  let Qt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (V t)ᴴ * Q t * V t
  let Qh : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (U t)ᴴ * Q t * U t
  have hQ_auc : IsMatrixAUCLoc T Q := storageFunction_auc hT sys hQ_psd hV
  have hQh_auc : IsMatrixAUCLoc T Qh := aucLoc_congruence hT hQ_auc hU_ac
  have hQh_psd : ∀ t ∈ T, (Qh t).PosSemidef := fun t ht =>
    (hQ_psd t ht).conjTranspose_mul_mul_same (U t)
  have hLinv_unit : ∀ t ∈ T, IsUnit (L t)⁻¹ := fun t ht => isUnit_inv_of_isUnit (hL_unit t ht)
  have hLinv_lt : ∀ t ∈ T, ∀ i j : Fin n, i < j → (L t)⁻¹ i j = 0 := fun t ht =>
    lowerTriangular_inv (hL_unit t ht) (hL_lt t ht)
  have hQh_eq_Qt : ∀ t ∈ T, Qh t = ((L t)⁻¹)ᴴ * Qt t * (L t)⁻¹ := by
    intro t ht
    have hdet : IsUnit (L t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hL_unit t ht)
    have hmulR : L t * (L t)⁻¹ = 1 := Matrix.mul_nonsing_inv (L t) hdet
    have hU_eq : U t = V t * (L t)⁻¹ := by
      rw [hV_eq t ht, Matrix.mul_assoc, hmulR, Matrix.mul_one]
    simp only [Qh, Qt, hU_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hQh_blk : ∀ t ∈ T,
      HasNullSpaceBlockForm (Qh t) (Q t).rank (Matrix.rank_le_height (Q t)) := by
    intro t ht
    rw [hQh_eq_Qt t ht]
    exact (hQt_blk t ht).lowerTriangular_congruence (hLinv_unit t ht) (hLinv_lt t ht)
  have hLinv_cont : ContinuousOn (fun t => (L t)⁻¹) T :=
    inverseContinuous_cont hL_unit (hL_ac.continuousOn hT.isOpen)
  refine ⟨U, hU_ac, hU_unitary, hQh_auc, hQh_psd, hQh_blk, ?_⟩
  intro t ht Qh_minus Qh_plus hm hp
  obtain ⟨Qt_minus, Qt_plus, hQt_m, hQt_p⟩ := auc_exists_leftLim_rightLim hT hQt_auc ht
  obtain ⟨hbm, hbp, hr_gt, ⟨r_min, hr_lt, hle_m⟩⟩ := hQt_lim t ht Qt_minus Qt_plus hQt_m hQt_p
  have hL_at : ContinuousAt (fun s => (L s)⁻¹) t :=
    hLinv_cont.continuousAt (hT.mem_nhds ht)
  have hL_lt_t : Tendsto (fun s => (L s)⁻¹) (𝓝[<] t) (𝓝 (L t)⁻¹) :=
    hL_at.tendsto.mono_left nhdsWithin_le_nhds
  have hL_gt_t : Tendsto (fun s => (L s)⁻¹) (𝓝[>] t) (𝓝 (L t)⁻¹) :=
    hL_at.tendsto.mono_left nhdsWithin_le_nhds
  have hLh_lt_t : Tendsto (fun s => ((L s)⁻¹)ᴴ) (𝓝[<] t) (𝓝 ((L t)⁻¹)ᴴ) := by
    simpa only [Function.comp_def, Matrix.star_eq_conjTranspose] using
      (continuous_star.tendsto (L t)⁻¹).comp hL_lt_t
  have hLh_gt_t : Tendsto (fun s => ((L s)⁻¹)ᴴ) (𝓝[>] t) (𝓝 ((L t)⁻¹)ᴴ) := by
    simpa only [Function.comp_def, Matrix.star_eq_conjTranspose] using
      (continuous_star.tendsto (L t)⁻¹).comp hL_gt_t
  have hQh_m_tend : Tendsto Qh (𝓝[<] t) (𝓝 (((L t)⁻¹)ᴴ * Qt_minus * (L t)⁻¹)) := by
    have hprod : Tendsto (fun s => ((L s)⁻¹)ᴴ * Qt s * (L s)⁻¹) (𝓝[<] t)
        (𝓝 (((L t)⁻¹)ᴴ * Qt_minus * (L t)⁻¹)) :=
      (hLh_lt_t.mul hQt_m).mul hL_lt_t
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hT.mem_nhds ht)] with s hs
    exact (hQh_eq_Qt s hs).symm
  have hQh_p_tend : Tendsto Qh (𝓝[>] t) (𝓝 (((L t)⁻¹)ᴴ * Qt_plus * (L t)⁻¹)) := by
    have hprod : Tendsto (fun s => ((L s)⁻¹)ᴴ * Qt s * (L s)⁻¹) (𝓝[>] t)
        (𝓝 (((L t)⁻¹)ᴴ * Qt_plus * (L t)⁻¹)) :=
      (hLh_gt_t.mul hQt_p).mul hL_gt_t
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hT.mem_nhds ht)] with s hs
    exact (hQh_eq_Qt s hs).symm
  have hm_eq : Qh_minus = ((L t)⁻¹)ᴴ * Qt_minus * (L t)⁻¹ :=
    tendsto_nhds_unique hm hQh_m_tend
  have hp_eq : Qh_plus = ((L t)⁻¹)ᴴ * Qt_plus * (L t)⁻¹ :=
    tendsto_nhds_unique hp hQh_p_tend
  have hr_m_eq : Qh_minus.rank = Qt_minus.rank := by
    rw [hm_eq]; exact rank_conjTranspose_mul_mul_of_isUnit (hLinv_unit t ht)
  have hr_p_eq : Qh_plus.rank = Qt_plus.rank := by
    rw [hp_eq]; exact rank_conjTranspose_mul_mul_of_isUnit (hLinv_unit t ht)
  have hbm_h : HasNullSpaceBlockForm Qh_minus Qh_minus.rank (Matrix.rank_le_height Qh_minus) := by
    have h0 := hbm.lowerTriangular_congruence (hLinv_unit t ht) (hLinv_lt t ht)
    rw [← hm_eq] at h0
    simpa [hr_m_eq] using h0
  have hbp_h : HasNullSpaceBlockForm Qh_plus Qh_plus.rank (Matrix.rank_le_height Qh_plus) := by
    have h0 := hbp.lowerTriangular_congruence (hLinv_unit t ht) (hLinv_lt t ht)
    rw [← hp_eq] at h0
    simpa [hr_p_eq] using h0
  exact ⟨hbm_h, hbp_h, hr_p_eq ▸ hr_gt, ⟨r_min, hr_lt, hr_m_eq ▸ hle_m⟩⟩

/-- Theorem 5.4(4) (`thm:NSD_Q`): If `Q ∈ W^{1,1}_loc(T, ℂ^{n×n})` and
`V ∈ W^{1,1}_loc(T, ℂ^{n×n})`, then the congruent matrix function `t ↦ V(t)ᴴ Q(t) V(t)` also lies
in `W^{1,1}_loc(T, ℂ^{n×n})`. -/
theorem nsd_Q_W11Loc {n : ℕ} {T : Set ℝ}
    {Q V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_ac : LocallyAbsolutelyContinuousOn Q T)
    (hV_ac : LocallyAbsolutelyContinuousOn V T) :
    LocallyAbsolutelyContinuousOn (fun t => (V t)ᴴ * Q t * V t) T :=
  LocallyAbsolutelyContinuousOn.mul_matrix
    (LocallyAbsolutelyContinuousOn.mul_matrix
      (LocallyAbsolutelyContinuousOn.conjTranspose hV_ac) hQ_ac) hV_ac

/-- Theorem 5.4 (`thm:NSD_Q`, combined): Bundles all four statements of Theorem 5.4 for a quadratic
storage function `V_Q` induced by pointwise positive semidefinite `Q` on an open interval `T`. -/
theorem nsd_Q {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hV : IsStorageFunction sys (quadStorage Q)) :
    AntitoneOn (fun t => (Q t).rank) T ∧
      ∃ V U : ℝ → Matrix (Fin n) (Fin n) ℂ,
        LocallyAbsolutelyContinuousOn V T ∧
        (∀ t ∈ T, IsUnit (V t)) ∧
        LocallyAbsolutelyContinuousOn U T ∧
        (∀ t ∈ T, U t ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
        let Qt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (V t)ᴴ * Q t * V t
        let Qh : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (U t)ᴴ * Q t * U t
        IsMatrixAUCLoc T Qt ∧ (∀ t ∈ T, (Qt t).PosSemidef) ∧ IsWeaklyDecreasing T Qt ∧
        (∀ t ∈ T, HasNullSpaceBlockForm (Qt t) (Q t).rank (Matrix.rank_le_height (Q t))) ∧
        (∀ t ∈ T, ∀ Qt_minus Qt_plus : Matrix (Fin n) (Fin n) ℂ,
          Tendsto Qt (𝓝[<] t) (𝓝 Qt_minus) → Tendsto Qt (𝓝[>] t) (𝓝 Qt_plus) →
          HasNullSpaceBlockForm Qt_minus Qt_minus.rank (Matrix.rank_le_height Qt_minus) ∧
          HasNullSpaceBlockForm Qt_plus Qt_plus.rank (Matrix.rank_le_height Qt_plus) ∧
          Tendsto (fun s => (Q s).rank) (𝓝[>] t) (𝓝 Qt_plus.rank) ∧
          ∃ r_minus : ℕ, Tendsto (fun s => (Q s).rank) (𝓝[<] t) (𝓝 r_minus) ∧
            Qt_minus.rank ≤ r_minus) ∧
        IsMatrixAUCLoc T Qh ∧ (∀ t ∈ T, (Qh t).PosSemidef) ∧
        (∀ t ∈ T, HasNullSpaceBlockForm (Qh t) (Q t).rank (Matrix.rank_le_height (Q t))) ∧
        (∀ t ∈ T, ∀ Qh_minus Qh_plus : Matrix (Fin n) (Fin n) ℂ,
          Tendsto Qh (𝓝[<] t) (𝓝 Qh_minus) → Tendsto Qh (𝓝[>] t) (𝓝 Qh_plus) →
          HasNullSpaceBlockForm Qh_minus Qh_minus.rank (Matrix.rank_le_height Qh_minus) ∧
          HasNullSpaceBlockForm Qh_plus Qh_plus.rank (Matrix.rank_le_height Qh_plus) ∧
          Tendsto (fun s => (Q s).rank) (𝓝[>] t) (𝓝 Qh_plus.rank) ∧
          ∃ r_minus : ℕ, Tendsto (fun s => (Q s).rank) (𝓝[<] t) (𝓝 r_minus) ∧
            Qh_minus.rank ≤ r_minus) ∧
        (LocallyAbsolutelyContinuousOn Q T →
          LocallyAbsolutelyContinuousOn Qt T ∧ LocallyAbsolutelyContinuousOn Qh T) := by
  have hanti := nsd_Q_rank_antitone hT sys hQ_psd hV
  obtain ⟨V, hV_ac, hV_unit, hQt_auc, hQt_psd, hQt_dec, hQt_blk, hQt_lim⟩ :=
    nsd_Q_invertible_congruence hT sys hQ_psd hV
  obtain ⟨U, hU_ac, hU_unitary, hQh_auc, hQh_psd, hQh_blk, hQh_lim⟩ :=
    nsd_Q_unitary_congruence hT sys hQ_psd hV
  exact ⟨hanti, V, U, hV_ac, hV_unit, hU_ac, hU_unitary, hQt_auc, hQt_psd, hQt_dec, hQt_blk,
    hQt_lim, hQh_auc, hQh_psd, hQh_blk, hQh_lim, fun hQ_ac =>
      ⟨nsd_Q_W11Loc hQ_ac hV_ac, nsd_Q_W11Loc hQ_ac hU_ac⟩⟩

/-! ### Example 5.6 (`eq:example_unitaryTransformationsNotSufficient`) -/

/-- Example 5.6 (`eq:example_unitaryTransformationsNotSufficient`):
On `T = ℝ`, consider the 1D homogeneous LTV system with
`A(t) = 0` (`t ≤ 0`) and `A(t) = -(2t / (1 + t²)) • 1` (`t > 0`),
fundamental solution `X(t) = 1` (`t ≤ 0`) and `X(t) = (1 / (1 + t²)) • 1` (`t > 0`),
and quadratic storage weight `Q(t) = (1 + t²) • 1`.
Then `V_Q` is a storage function (so the system is passive), `X ∈ W^{1,1}_loc(ℝ, GL_1)` makes
`Xᴴ Q X` weakly decreasing, yet no pointwise unitary `U : ℝ → U(1)` makes `Uᴴ Q U` weakly
decreasing. -/
theorem example_unitary_not_sufficient :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun t => if t ≤ 0 then 0
        else (((-(2 * t / (1 + t ^ 2)) : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let X : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun t => if t ≤ 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ)
        else (((1 / (1 + t ^ 2) : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun t => (((1 + t ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    ∃ sys : LTVSystem 1 0 univ,
      sys.A = A ∧
      IsFundamentalMatrix univ A 0 X ∧
      LocallyAbsolutelyContinuousOn Q univ ∧
      (∀ t : ℝ, (Q t).PosDef) ∧
      IsStorageFunction sys (quadStorage Q) ∧
      IsPassive sys ∧
      LocallyAbsolutelyContinuousOn X univ ∧
      (∀ t : ℝ, IsUnit (X t)) ∧
      IsWeaklyDecreasing univ (fun t => (X t)ᴴ * Q t * X t) ∧
      ∀ U : ℝ → Matrix (Fin 1) (Fin 1) ℂ,
        (∀ t : ℝ, U t ∈ Matrix.unitaryGroup (Fin 1) ℂ) →
        ¬ IsWeaklyDecreasing univ (fun t => (U t)ᴴ * Q t * U t) := by
  intro A X Q
  let a : ℝ → ℝ := fun t => if t ≤ 0 then 0 else -(2 * t / (1 + t ^ 2))
  let x : ℝ → ℝ := fun t => if t ≤ 0 then 1 else 1 / (1 + t ^ 2)
  let q : ℝ → ℝ := fun t => 1 + t ^ 2
  have hpos_den : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have hne_den : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => (hpos_den t).ne'
  have hA_eq : A = fun t => ((a t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext t i j; dsimp only [A, a]; split_ifs <;> simp
  have hX_eq : X = fun t => ((x t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext t i j; dsimp only [X, x]; split_ifs <;> simp
  have hQ_eq : Q = fun t => ((q t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := rfl
  have ha_cont : Continuous a := by
    have h1 : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Iic 0) := continuousOn_const
    have h2 : ContinuousOn (fun t : ℝ => -(2 * t / (1 + t ^ 2))) (Ici 0) := by
      refine ContinuousOn.neg ?_
      exact (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add (continuousOn_id.pow 2)) (fun t _ => hne_den t)
    have hcont_Iic : ContinuousOn a (Iic 0) :=
      h1.congr fun t ht => by simp [a, Set.mem_Iic.mp ht]
    have hcont_Ici : ContinuousOn a (Ici 0) := by
      refine h2.congr fun t ht => ?_
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
      · simp [a]
      · simp [a, not_le.mpr hgt]
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hcont_Iic.union_of_isClosed hcont_Ici isClosed_Iic isClosed_Ici
  have hx_cont : Continuous x := by
    have h1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Iic 0) := continuousOn_const
    have h2 : ContinuousOn (fun t : ℝ => 1 / (1 + t ^ 2)) (Ici 0) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2))
        (fun t _ => hne_den t)
    have hcont_Iic : ContinuousOn x (Iic 0) :=
      h1.congr fun t ht => by simp [x, Set.mem_Iic.mp ht]
    have hcont_Ici : ContinuousOn x (Ici 0) := by
      refine h2.congr fun t ht => ?_
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
      · simp [x]
      · simp [x, not_le.mpr hgt]
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hcont_Iic.union_of_isClosed hcont_Ici isClosed_Iic isClosed_Ici
  have hinv_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => 1 / (1 + s ^ 2)) (-(2 * t / (1 + t ^ 2)) * (1 / (1 + t ^ 2))) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hd2 := hd1.inv (hne_den t)
    convert hd2 using 1
    · ext s; simp [one_div]
    · field_simp [hne_den t]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (a t * x t) t := by
    intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hzero : a t * x t = 0 := by simp [a, hlt.le]
      rw [hzero]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      simp [x, (Set.mem_Iio.mp hs).le]
    · have hzero : a 0 * x 0 = 0 := by simp [a]
      rw [hzero]
      have hL : HasDerivWithinAt x 0 (Iic 0) 0 := by
        refine (hasDerivWithinAt_const 0 (Iic 0) (1 : ℝ)).congr
          (fun s hs => by simp [x, Set.mem_Iic.mp hs]) (by simp [x])
      have hR : HasDerivWithinAt x 0 (Ici 0) 0 := by
        have h0 := (hinv_deriv 0).hasDerivWithinAt (s := Ici 0)
        simp only [mul_zero, zero_div, neg_zero, zero_mul] at h0
        refine h0.congr (fun s hs => ?_) (by simp [x])
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hpos
        · simp [x]
        · simp [x, not_le.mpr hpos]
      have hunion := hL.union hR
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hax : a t * x t = -(2 * t / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := by
        simp [a, x, not_le.mpr hgt]
      rw [hax]
      refine (hinv_deriv t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      simp [x, not_le.mpr (Set.mem_Ioi.mp hs)]
  have hx_ac : LocallyAbsolutelyContinuousOn x univ :=
    locallyAbsolutelyContinuousOn_of_continuous_hasDerivAt hx_deriv (ha_cont.mul hx_cont)
  have hX_ac : LocallyAbsolutelyContinuousOn X univ := by
    rw [hX_eq, locallyAbsolutelyContinuousOn_iff]
    intro r s hrs _
    exact lipschitzWith_real_smul_one_fin1.comp_absolutelyContinuousOnInterval
      (locallyAbsolutelyContinuousOn_iff.mp hx_ac hrs (subset_univ _))
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * t) t := fun t => by
    simpa [q] using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  have hq_ac : LocallyAbsolutelyContinuousOn q univ :=
    locallyAbsolutelyContinuousOn_of_continuous_hasDerivAt hq_deriv
      (continuous_const.mul continuous_id)
  have hQ_ac : LocallyAbsolutelyContinuousOn Q univ := by
    rw [hQ_eq, locallyAbsolutelyContinuousOn_iff]
    intro r s hrs _
    exact lipschitzWith_real_smul_one_fin1.comp_absolutelyContinuousOnInterval
      (locallyAbsolutelyContinuousOn_iff.mp hq_ac hrs (subset_univ _))
  have hA_cont : Continuous A := by
    rw [hA_eq]
    exact lipschitzWith_real_smul_one_fin1.continuous.comp ha_cont
  have hA_mem : TauCeti.MemLpLocReal 1 univ A :=
    memLpLocReal_mono_exp (memLpLocReal_of_continuousOn hA_cont.continuousOn) le_top
  let sys : LTVSystem 1 0 univ :=
    ⟨A, 0, 0, 0, hA_mem, TauCeti.memLpLocReal_zero, TauCeti.memLpLocReal_zero,
      TauCeti.memLpLocReal_zero⟩
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (A t * X t) t := by
    intro t
    let φ : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun r => ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          map_add' := fun r s => by rw [Complex.ofReal_add, add_smul]
          map_smul' := fun r s => by
            ext i j
            simp [Complex.real_smul]
            ring }
    have hd : HasDerivAt (fun s => φ (x s)) (φ (a t * x t)) t :=
      φ.hasFDerivAt.comp_hasDerivAt t (hx_deriv t)
    have hfun : (fun s => φ (x s)) = X := by rw [hX_eq]; rfl
    have hval : φ (a t * x t) = A t * X t := by
      rw [hA_eq, hX_eq]
      ext i j
      fin_cases i
      fin_cases j
      simp [φ, Matrix.mul_apply, Complex.ofReal_mul]
    rwa [hfun, hval] at hd
  have hX_fund : IsFundamentalMatrix univ A 0 X := by
    rw [isFundamentalMatrix_iff]
    refine ⟨hX_ac, Filter.Eventually.of_forall fun t => (hX_deriv t).deriv, by simp [X]⟩
  have hQ_posDef : ∀ t : ℝ, (Q t).PosDef := by
    intro t
    have hpos : (0 : ℂ) < ((1 + t ^ 2 : ℝ) : ℂ) := by
      rw [Complex.lt_def]
      exact ⟨by rw [Complex.ofReal_re, Complex.zero_re]; exact hpos_den t,
        by rw [Complex.ofReal_im, Complex.zero_im]⟩
    exact Matrix.PosDef.one.smul hpos
  have hQ_psd : ∀ t ∈ (univ : Set ℝ), (Q t).PosSemidef := fun t _ => (hQ_posDef t).posSemidef
  have hX_unit : ∀ t : ℝ, IsUnit (X t) := by
    intro t
    have hxt : x t ≠ 0 := by
      dsimp only [x]
      split_ifs
      · exact one_ne_zero
      · exact div_ne_zero one_ne_zero (hne_den t)
    rw [hX_eq, Matrix.isUnit_iff_isUnit_det]
    simp only [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hxt)
  let wt : ℝ → ℝ := fun t => if t ≤ 0 then 1 + t ^ 2 else 1 / (1 + t ^ 2)
  have hXQX_eq : ∀ t : ℝ, (X t)ᴴ * Q t * X t =
      ((wt t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    intro t
    rw [hX_eq, hQ_eq]
    have hstar : (((x t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ) =
        (x t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [Matrix.conjTranspose_smul]
    rw [hstar, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.one_mul, Matrix.one_mul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    dsimp only [x, q, wt]
    split_ifs
    · ring
    · field_simp [hne_den t]
  have hwt_anti : Antitone wt := by
    intro s t hst
    dsimp only [wt]
    split_ifs with ht hs
    · nlinarith
    · exfalso; linarith
    · have h1 : 1 / (1 + t ^ 2) ≤ 1 := by
        rw [div_le_one (hpos_den t)]; nlinarith
      nlinarith
    · rw [one_div_le_one_div (hpos_den t) (hpos_den s)]
      nlinarith
  have hXQX_dec : IsWeaklyDecreasing univ (fun t => (X t)ᴴ * Q t * X t) := by
    rw [isWeaklyDecreasing_iff]
    refine ⟨fun t _ => ((hQ_psd t trivial).conjTranspose_mul_mul_same (X t)).isHermitian,
      fun s _ t _ hst => ?_⟩
    dsimp only
    rw [hXQX_eq s, hXQX_eq t, Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    have hnn : (0 : ℂ) ≤ ((wt s - wt t : ℝ) : ℂ) := by
      rw [RCLike.nonneg_iff]
      simp [sub_nonneg, hwt_anti hst]
    exact Matrix.PosSemidef.one.smul hnn
  have hstor : IsStorageFunction sys (quadStorage Q) := by
    rw [isStorageFunction_iff]
    refine ⟨fun t _ v => quadStorage_nonneg (hQ_psd t trivial) v,
      fun t _ => quadStorage_zero Q t, ?_⟩
    intro v u y hsol t₀ _ t₁ _ hle
    have hint0 : ∫ t in t₀..t₁, supplyRate u y t = 0 := by
      simp [supplyRate_apply, dotProduct]
    rw [hint0]
    have hsol' := isStateInputOutputSol_iff.mp hsol
    have hode : ∀ᵐ t ∂volume.restrict univ, deriv v t = A t *ᵥ v t := by
      filter_upwards [hsol'.2.2.2.1] with t ht
      have hu0 : u t = 0 := Subsingleton.elim _ _
      simpa [sys, hu0] using ht
    have hv_eq := (fundamentalSolution_hom_eq isOpenInterval_univ hA_mem (mem_univ 0)
      hX_fund (v 0)).2 v hsol'.1 hode rfl
    have hquad : ∀ t : ℝ, quadStorage Q t (v t) =
        (1 / 2 : ℝ) * (star (v 0) ⬝ᵥ ((X t)ᴴ * Q t * X t) *ᵥ v 0).re := by
      intro t
      rw [quadStorage_apply, hv_eq (mem_univ t)]
      congr 2
      simp only [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [hquad t₁, hquad t₀]
    have hle_mat := (isWeaklyDecreasing_iff.mp hXQX_dec).2 (mem_univ t₀) (mem_univ t₁) hle
    have hH := (isWeaklyDecreasing_iff.mp hXQX_dec).1
    have hre := (isHermitian_le_iff_re_dotProduct (hH t₁ trivial) (hH t₀ trivial)).mp hle_mat (v 0)
    linarith
  have hno_unitary : ∀ U : ℝ → Matrix (Fin 1) (Fin 1) ℂ,
      (∀ t : ℝ, U t ∈ Matrix.unitaryGroup (Fin 1) ℂ) →
      ¬ IsWeaklyDecreasing univ (fun t => (U t)ᴴ * Q t * U t) := by
    intro U hU hdec
    have hcong : ∀ t : ℝ, (U t)ᴴ * Q t * U t = Q t := by
      intro t
      have hu : (U t)ᴴ * U t = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU t)
      simp only [Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu]
    have hle_mat : Q 1 ≤ Q 0 := by
      have h10 := (isWeaklyDecreasing_iff.mp hdec).2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
        (zero_le_one)
      dsimp only at h10
      rwa [hcong 1, hcong 0] at h10
    have hre := (isHermitian_le_iff_re_dotProduct (hQ_posDef 1).isHermitian
      (hQ_posDef 0).isHermitian).mp hle_mat (fun _ => (1 : ℂ))
    simp [Q, Matrix.mulVec, dotProduct] at hre
    linarith
  exact ⟨sys, rfl, hX_fund, hQ_ac, hQ_posDef, hstor, isPassive_iff.mpr ⟨quadStorage Q, hstor⟩,
    hX_ac, hX_unit, hXQX_dec, hno_unitary⟩

/-! ### Theorem 5.7: Characterization of quadratic storage functions via congruence -/

/-- Theorem 5.7 (`main.tex:1157-1165`): A pointwise positive semidefinite matrix function
`Q : T → S_+^n(ℂ)` on an open interval `T` defines a quadratic storage function for some passive
LTV system on `T` if and only if there exists a pointwise invertible `V ∈ W^{1,1}_loc(T, GL_n)`
such that `t ↦ V(t)ᴴ Q(t) V(t)` is weakly monotonically decreasing on `T`. -/
theorem exists_passive_LTV_iff_congruence_weaklyDecreasing {n : ℕ} {T : Set ℝ}
    (hT : IsOpenInterval T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) :
    (∃ (m : ℕ) (sys : LTVSystem n m T), IsStorageFunction sys (quadStorage Q)) ↔
      (∃ V : ℝ → Matrix (Fin n) (Fin n) ℂ,
        LocallyAbsolutelyContinuousOn V T ∧
        (∀ t ∈ T, IsUnit (V t)) ∧
        IsWeaklyDecreasing T (fun t => (V t)ᴴ * Q t * V t)) := by
  constructor
  · rintro ⟨m, sys, hstor⟩
    obtain ⟨V, hV_ac, hV_unit, _, _, hQt_dec, _, _⟩ :=
      nsd_Q_invertible_congruence hT sys hQ_psd hstor
    exact ⟨V, hV_ac, hV_unit, hQt_dec⟩
  · rintro ⟨V, hV_ac, hV_unit, hQt_dec⟩
    let A : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => deriv V t * (V t)⁻¹
    have hdV_mem : TauCeti.MemLpLocReal 1 T (deriv V) :=
      memLpLocReal_one_deriv_of_ac hT hV_ac
    have hVinv_cont : ContinuousOn (fun t => (V t)⁻¹) T :=
      inverseContinuous_cont hV_unit (hV_ac.continuousOn hT.isOpen)
    have hVinv_mem : TauCeti.MemLpLocReal ⊤ T (fun t => (V t)⁻¹) :=
      memLpLocReal_of_continuousOn hVinv_cont
    have hA_mem : TauCeti.MemLpLocReal 1 T A := by
      have : ENNReal.HolderTriple 1 ⊤ 1 := ⟨by simp⟩
      exact memLpLocReal_mul_matrix hdV_mem hVinv_mem
    let sys : LTVSystem n 0 T :=
      ⟨A, 0, 0, 0, hA_mem, TauCeti.memLpLocReal_zero, TauCeti.memLpLocReal_zero,
        TauCeti.memLpLocReal_zero⟩
    refine ⟨0, sys, ?_⟩
    rw [isStorageFunction_iff]
    refine ⟨fun t ht x => quadStorage_nonneg (hQ_psd t ht) x,
      fun t _ => quadStorage_zero Q t, ?_⟩
    intro x u y hsol t₀ ht₀ t₁ ht₁ hle
    have hint0 : ∫ t in t₀..t₁, supplyRate u y t = 0 := by
      simp [supplyRate_apply, dotProduct]
    rw [hint0]
    have hsol' := isStateInputOutputSol_iff.mp hsol
    obtain ⟨hVinv_ac, hVinv_deriv⟩ := inverseContinuous_W11Loc hT hV_unit hV_ac
    let xt : ℝ → Fin n → ℂ := fun t => (V t)⁻¹ *ᵥ x t
    have hxt_ac : LocallyAbsolutelyContinuousOn xt T :=
      LocallyAbsolutelyContinuousOn.mulVec hVinv_ac hsol'.1
    have hxt_deriv0 : ∀ᵐ t ∂volume.restrict T, deriv xt t = 0 := by
      filter_upwards [deriv_mulVec_ae hT.isOpen hVinv_ac hsol'.1, hVinv_deriv,
        hsol'.2.2.2.1] with t hprod hinv hode
      have hu0 : u t = 0 := Subsingleton.elim _ _
      have hode' : deriv x t = (deriv V t * (V t)⁻¹) *ᵥ x t := by
        simpa [sys, A, hu0] using hode
      rw [hprod, hinv, hode']
      simp only [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, neg_add_cancel]
    have hxt_ab : AbsolutelyContinuousOnInterval xt t₀ t₁ :=
      locallyAbsolutelyContinuousOn_iff.mp hxt_ac hle (hT.Icc_subset ht₀ ht₁)
    have hftc : ∫ s in t₀..t₁, deriv xt s = xt t₁ - xt t₀ :=
      hxt_ab.integral_deriv_eq_sub_of_finiteDimensional
    have hint_zero : ∫ s in t₀..t₁, deriv xt s = 0 := by
      have hcongr : ∫ s in t₀..t₁, deriv xt s = ∫ _ in t₀..t₁, (0 : Fin n → ℂ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' hT.isOpen.measurableSet).mp hxt_deriv0] with s hs hs_mem
        have hsT : s ∈ T :=
          hT.Icc_subset ht₀ ht₁ (by rw [← uIcc_of_le hle]; exact uIoc_subset_uIcc hs_mem)
        exact hs hsT
      rw [hcongr, intervalIntegral.integral_zero]
    have hxt_eq : xt t₁ = xt t₀ := sub_eq_zero.mp (hftc.symm.trans hint_zero)
    let c : Fin n → ℂ := xt t₀
    have hx_eq : ∀ t ∈ T, xt t = c → x t = V t *ᵥ c := by
      intro t ht hxt_c
      have hdet : IsUnit (V t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hV_unit t ht)
      calc
        x t = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x t := by rw [Matrix.one_mulVec]
        _ = (V t * (V t)⁻¹) *ᵥ x t := by rw [Matrix.mul_nonsing_inv (V t) hdet]
        _ = V t *ᵥ xt t := by rw [Matrix.mulVec_mulVec]
        _ = V t *ᵥ c := by rw [hxt_c]
    have hx₀ : x t₀ = V t₀ *ᵥ c := hx_eq t₀ ht₀ rfl
    have hx₁ : x t₁ = V t₁ *ᵥ c := hx_eq t₁ ht₁ hxt_eq
    have hquad : ∀ t : ℝ, quadStorage Q t (V t *ᵥ c) =
        (1 / 2 : ℝ) * (star c ⬝ᵥ ((V t)ᴴ * Q t * V t) *ᵥ c).re := by
      intro t
      rw [quadStorage_apply]
      congr 2
      simp only [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [hx₁, hx₀, hquad t₁, hquad t₀]
    have hle_mat := (isWeaklyDecreasing_iff.mp hQt_dec).2 ht₀ ht₁ hle
    have hH := (isWeaklyDecreasing_iff.mp hQt_dec).1
    have hre := (isHermitian_le_iff_re_dotProduct (hH t₁ ht₁) (hH t₀ ht₀)).mp hle_mat c
    linarith

end Papers.arxiv_2412_16347
