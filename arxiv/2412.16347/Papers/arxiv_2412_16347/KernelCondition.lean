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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Necessary Kernel Condition for Quadratic Storage Functions (Section 6)

This module formalizes Lemmas 6.1 and 6.2 and Theorem 6.3 of Riccardo Morandin and Dorothea
Hinsen, *Dissipative energy functionals of passive linear time-varying systems*
(`arXiv:2412.16347`, `main.tex`, lines 1167–1279), using only standard Lean axioms:

* `ae_nonneg_of_integral_nonneg` — Lemma 6.1 (`lem:positiveIntegrals`): a locally integrable real
  function whose integral over every compact subinterval is nonnegative is nonnegative a.e.
* `ae_zero_of_integral_zero` — Lemma 6.2 (`lem:nullIntegrals`): a locally integrable complex
  matrix function whose integral over every compact subinterval vanishes is zero a.e.
* `kernelInclusion` — Theorem 6.3 (`thm:kernelInclusion`, eq. `eq:kernelInclusion`): for every
  quadratic storage function `V_Q` of a passive LTV system,
  `ker Q(t) ⊆ ker (Q(t) A(t) + deriv Q(t)) ∩ ker C(t)` holds for a.e. `t ∈ T`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Lemma 6.1 (`lem:positiveIntegrals`) -/

/-- Lemma 6.1 (`lem:positiveIntegrals`): if `f ∈ L¹_loc(T, ℝ)` satisfies
`∫_{t₀}^{t₁} f(t) dt ≥ 0` for all `t₀ ≤ t₁` in an open interval `T`, then `f ≥ 0` a.e. on `T`. -/
theorem ae_nonneg_of_integral_nonneg {T : Set ℝ} (hT : IsOpenInterval T)
    {f : ℝ → ℝ} (hf : TauCeti.MemLpLocReal 1 T f)
    (hint : ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → 0 ≤ ∫ t in t₀..t₁, f t) :
    ∀ᵐ t ∂volume.restrict T, 0 ≤ f t := by
  refine ae_restrict_of_forall_Icc_subset hT.isOpen fun a b hab habT => ?_
  have haT : a ∈ T := habT (left_mem_Icc.mpr hab)
  have hbT : b ∈ T := habT (right_mem_Icc.mpr hab)
  have hf_int : IntervalIntegrable f volume a b :=
    memLpLocReal_one_intervalIntegrable hT hf haT hbT
  have hneq_b : ∀ᵐ x ∂volume, x ≠ b := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hf_int.ae_hasDerivAt_integral, hneq_b] with x hderiv hxb hx_mem
  have hxb_lt : x < b := lt_of_le_of_ne hx_mem.2 hxb
  have hmem_uIcc : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have ha_uIcc : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab
  have hhd : HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x := hderiv hmem_uIcc a ha_uIcc
  have hslope : Tendsto (slope (fun y => ∫ t in a..y, f t) x) (𝓝[>] x) (𝓝 (f x)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hhd.hasDerivWithinAt (s := univ))).mono_left
      (nhdsWithin_mono x fun y (hy : y ∈ Ioi x) => ⟨trivial, ne_of_gt hy⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hxb_lt] with y hy
  have hy_mem : y ∈ Icc a b := ⟨hx_mem.1.trans hy.1.le, hy.2.le⟩
  have hsub : (∫ t in a..y, f t) - ∫ t in a..x, f t = ∫ t in x..y, f t :=
    intervalIntegral.integral_interval_sub_left
      (hf_int.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hy_mem.1]; exact Icc_subset_Icc le_rfl hy_mem.2))
      (hf_int.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hx_mem.1]; exact Icc_subset_Icc le_rfl hx_mem.2))
  rw [slope_def_field, hsub]
  exact div_nonneg (hint x (habT hx_mem) y (habT hy_mem) hy.1.le) (sub_pos.mpr hy.1).le

/-! ### Lemma 6.2 (`lem:nullIntegrals`) -/

private def matrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem ae_zero_of_clm_integral_zero {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {B : ℝ → Matrix (Fin n) (Fin m) ℂ} (hB : TauCeti.MemLpLocReal 1 T B)
    (hint : ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → ∫ t in t₀..t₁, B t = 0)
    (L : Matrix (Fin n) (Fin m) ℂ →L[ℝ] ℝ) :
    ∀ᵐ t ∂volume.restrict T, L (B t) = 0 := by
  have hLB_mem : TauCeti.MemLpLocReal 1 T (fun t => L (B t)) := by
    rw [TauCeti.memLpLocReal_iff] at hB ⊢
    exact fun K hKT hK =>
      memLp_one_iff_integrable.mpr (L.integrable_comp (memLp_one_iff_integrable.mp (hB K hKT hK)))
  have hLB_int : ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → ∫ t in t₀..t₁, L (B t) = 0 := by
    intro t₀ ht₀ t₁ ht₁ hle
    have hBi : IntervalIntegrable B volume t₀ t₁ :=
      memLpLocReal_one_intervalIntegrable hT hB ht₀ ht₁
    rw [L.intervalIntegral_comp_comm hBi, hint t₀ ht₀ t₁ ht₁ hle, map_zero]
  have hpos := ae_nonneg_of_integral_nonneg hT hLB_mem
    fun t₀ ht₀ t₁ ht₁ hle => (hLB_int t₀ ht₀ t₁ ht₁ hle).ge
  have hneg_mem : TauCeti.MemLpLocReal 1 T (fun t => -(L (B t))) := by
    rw [TauCeti.memLpLocReal_iff] at hLB_mem ⊢
    exact fun K hKT hK => (hLB_mem K hKT hK).neg
  have hneg := ae_nonneg_of_integral_nonneg hT hneg_mem fun t₀ ht₀ t₁ ht₁ hle => by
    rw [intervalIntegral.integral_neg, hLB_int t₀ ht₀ t₁ ht₁ hle, neg_zero]
  filter_upwards [hpos, hneg] with t hp hn
  linarith

/-- Lemma 6.2 (`lem:nullIntegrals`): if `B ∈ L¹_loc(T, ℂ^{n×m})` satisfies
`∫_{t₀}^{t₁} B(t) dt = 0` for all `t₀ ≤ t₁` in an open interval `T`, then `B = 0` a.e. on `T`. -/
theorem ae_zero_of_integral_zero {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {B : ℝ → Matrix (Fin n) (Fin m) ℂ} (hB : TauCeti.MemLpLocReal 1 T B)
    (hint : ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → ∫ t in t₀..t₁, B t = 0) :
    ∀ᵐ t ∂volume.restrict T, B t = 0 := by
  have hre : ∀ i j, ∀ᵐ t ∂volume.restrict T, (B t i j).re = 0 := fun i j =>
    ae_zero_of_clm_integral_zero hT hB hint (Complex.reCLM.comp (matrixEntryCLM i j))
  have him : ∀ i j, ∀ᵐ t ∂volume.restrict T, (B t i j).im = 0 := fun i j =>
    ae_zero_of_clm_integral_zero hT hB hint (Complex.imCLM.comp (matrixEntryCLM i j))
  have hall_re : ∀ᵐ t ∂volume.restrict T, ∀ i j, (B t i j).re = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hre i
  have hall_im : ∀ᵐ t ∂volume.restrict T, ∀ i j, (B t i j).im = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact him i
  filter_upwards [hall_re, hall_im] with t htr hti
  ext i j
  exact Complex.ext (htr i j) (hti i j)

/-! ### Theorem 6.3 (`thm:kernelInclusion`) -/

private theorem hasDerivAt_mul_matrix_kc {l m n : ℕ}
    {X : ℝ → Matrix (Fin l) (Fin m) ℂ} {Y : ℝ → Matrix (Fin m) (Fin n) ℂ}
    {X' : Matrix (Fin l) (Fin m) ℂ} {Y' : Matrix (Fin m) (Fin n) ℂ} {t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => X s * Y s) (X' * Y t + X t * Y') t := by
  let B : Matrix (Fin l) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin n) ℂ →L[ℝ]
      Matrix (Fin l) (Fin n) ℂ :=
    LinearMap.mkContinuous₂
      { toFun := fun A =>
          { toFun := fun M => A * M
            map_add' := fun M₁ M₂ => Matrix.mul_add A M₁ M₂
            map_smul' := fun c M => Matrix.mul_smul A c M }
        map_add' := fun A₁ A₂ => by ext M i j; simp [Matrix.add_mul]
        map_smul' := fun c A => by ext M i j; simp [Matrix.smul_mul] }
      1 (fun A M => by simpa using Matrix.l2_opNorm_mul A M)
  have hB : HasDerivAt (fun s => B (X s) (Y s)) (B X' (Y t) + B (X t) Y') t :=
    (B.hasFDerivAt.comp_hasDerivAt t hX).clm_apply hY
  simpa [B] using hB

private theorem hom_sol_of_fundamental {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T sys.A t₀ X) (x₀ : Fin n → ℂ) :
    IsStateInputOutputSol sys (fun t => X t *ᵥ x₀) 0 (fun t => sys.C t *ᵥ (X t *ᵥ x₀)) := by
  have hhom := (fundamentalSolution_hom_eq hT sys.hA ht₀ hX x₀).1
  have hx_inf : TauCeti.MemLpLocReal ⊤ T (fun t => X t *ᵥ x₀) :=
    memLpLocReal_of_continuousOn (hhom.1.continuousOn hT.isOpen)
  have hy_mem : TauCeti.MemLpLocReal 2 T (fun t => sys.C t *ᵥ (X t *ᵥ x₀)) := by
    have : ENNReal.HolderTriple 2 ⊤ 2 := ⟨by simp⟩
    exact memLpLocReal_mulVec sys.hC hx_inf
  rw [isStateInputOutputSol_iff]
  refine ⟨hhom.1, TauCeti.memLpLocReal_zero, hy_mem, ?_, ?_⟩
  · filter_upwards [hhom.2.1] with t ht
    simp [ht]
  · exact Filter.Eventually.of_forall fun _ => by simp

private theorem quadStorage_add_ker {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hH : (Q t).IsHermitian) {w z : Fin n → ℂ} (hz : Q t *ᵥ z = 0) :
    quadStorage Q t (w + z) = quadStorage Q t w := by
  rw [quadStorage_apply, quadStorage_apply]
  congr 2
  have h1 : Q t *ᵥ (w + z) = Q t *ᵥ w := by rw [Matrix.mulVec_add, hz, add_zero]
  have h2 : star z ⬝ᵥ Q t *ᵥ w = 0 := by
    have hconj : star (star z ⬝ᵥ Q t *ᵥ w) = star w ⬝ᵥ (Q t)ᴴ *ᵥ z := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hH.eq, hz] at hconj
    simpa using congrArg star hconj
  rw [h1, star_add, add_dotProduct, h2, add_zero]

private theorem kernelInclusion_on_constRank_subinterval {n m : ℕ} {T I : Set ℝ}
    (hT : IsOpenInterval T) (hI : IsOpenInterval I) (hIT : I ⊆ T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hQ_auc : IsMatrixAUCLoc T Q)
    (hV : IsStorageFunction sys (quadStorage Q))
    {t_base : ℝ} (ht_base : t_base ∈ T) {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX : IsFundamentalMatrix T sys.A t_base X)
    (hrank : ∀ s ∈ I, ∀ t ∈ I, ((X s)ᴴ * Q s * X s).rank = ((X t)ᴴ * Q t * X t).rank) :
    ∀ᵐ t ∂volume.restrict I,
      LinearMap.ker (Q t).mulVecLin ≤
        LinearMap.ker (Q t * sys.A t + deriv Q t).mulVecLin ⊓
          LinearMap.ker (sys.C t).mulVecLin := by
  let QX : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (X t)ᴴ * Q t * X t
  have hQX_all := passiveInequality_quad hT sys hQ_psd hV ht_base hX
  have hQX_psd : ∀ t ∈ T, (QX t).PosSemidef := hQX_all.1
  have hQX_dec : IsWeaklyDecreasing T QX := hQX_all.2.1
  have hX_unit : ∀ t ∈ T, IsUnit (X t) := fundamentalSolution_isUnit hT sys.hA ht_base hX
  obtain ⟨t₀, ht₀I⟩ := hI.nonempty
  have hker_QX_const : ∀ t ∈ I,
      LinearMap.ker (QX t).mulVecLin = LinearMap.ker (QX t₀).mulVecLin := by
    have haux : ∀ a ∈ I, ∀ c ∈ I, a ≤ c →
        LinearMap.ker (QX a).mulVecLin = LinearMap.ker (QX c).mulVecLin := by
      intro a ha c hc hac
      have hle : LinearMap.ker (QX a).mulVecLin ≤ LinearMap.ker (QX c).mulVecLin :=
        ker_le_ker_of_posSemidef_le (hQX_psd c (hIT hc)) (hQX_psd a (hIT ha))
          ((isWeaklyDecreasing_iff.mp hQX_dec).2 (hIT ha) (hIT hc) hac)
      have h1 := rank_add_finrank_ker (QX a)
      have h2 := rank_add_finrank_ker (QX c)
      have hrk : (QX a).rank = (QX c).rank := hrank a ha c hc
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    intro t htI
    rcases le_total t₀ t with h | h
    · exact (haux t₀ ht₀I t htI h).symm
    · exact haux t htI t₀ ht₀I h
  let K₀ : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (QX t₀).mulVecLin
  let r : ℕ := Module.finrank ℂ K₀
  let e : Module.Basis (Fin r) ℂ K₀ := Module.finBasis ℂ K₀
  let V₀ : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i j => (e j : Fin n → ℂ) i
  let V : ℝ → Matrix (Fin n) (Fin r) ℂ := fun t => X t * V₀
  have hV₀_mulVec : ∀ c : Fin r → ℂ, V₀ *ᵥ c = ∑ j : Fin r, c j • (e j : Fin n → ℂ) := by
    intro c
    ext i
    simp [V₀, Matrix.mulVec, dotProduct, mul_comm]
  have hQX_V₀ : ∀ t ∈ I, QX t * V₀ = 0 := by
    intro t htI
    ext i j
    have hej : (e j : Fin n → ℂ) ∈ LinearMap.ker (QX t).mulVecLin := by
      rw [hker_QX_const t htI]; exact (e j).2
    have hcol : QX t *ᵥ (e j : Fin n → ℂ) = 0 := LinearMap.mem_ker.mp hej
    have hmul : (QX t * V₀) i j = (QX t *ᵥ (e j : Fin n → ℂ)) i := by
      simp [V₀, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hcol]; rfl
  have hQV : ∀ t ∈ I, Q t * V t = 0 := by
    intro t htI
    have hdet : IsUnit (X t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hX_unit t (hIT htI))
    have hmulR : X t * (X t)⁻¹ = 1 := Matrix.mul_nonsing_inv (X t) hdet
    have hmulL : ((X t)⁻¹)ᴴ * (X t)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hmulR, Matrix.conjTranspose_one]
    have h1 : (X t)ᴴ * (Q t * V t) = 0 := by
      have h2 := hQX_V₀ t htI
      simpa only [QX, V, Matrix.mul_assoc] using h2
    calc
      Q t * V t = (1 : Matrix (Fin n) (Fin n) ℂ) * (Q t * V t) := by simp
      _ = (((X t)⁻¹)ᴴ * (X t)ᴴ) * (Q t * V t) := by rw [hmulL]
      _ = ((X t)⁻¹)ᴴ * ((X t)ᴴ * (Q t * V t)) := by simp only [Matrix.mul_assoc]
      _ = ((X t)⁻¹)ᴴ * (0 : Matrix (Fin n) (Fin r) ℂ) := by rw [h1]
      _ = 0 := by simp
  have hker_span : ∀ t ∈ I, ∀ w ∈ LinearMap.ker (Q t).mulVecLin,
      ∃ c : Fin r → ℂ, w = V t *ᵥ c := by
    intro t htI w hw
    have hdet : IsUnit (X t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hX_unit t (hIT htI))
    let z : Fin n → ℂ := (X t)⁻¹ *ᵥ w
    have hXz : X t *ᵥ z = w := by
      simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (X t) hdet]
    have hzK : z ∈ K₀ := by
      change z ∈ LinearMap.ker (QX t₀).mulVecLin
      rw [← hker_QX_const t htI, LinearMap.mem_ker]
      have hQw : Q t *ᵥ w = 0 := LinearMap.mem_ker.mp hw
      change ((X t)ᴴ * Q t * X t) *ᵥ z = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXz, hQw,
        Matrix.mulVec_zero]
    let c : Fin r → ℂ := fun j => e.repr ⟨z, hzK⟩ j
    refine ⟨c, ?_⟩
    have hVc : V₀ *ᵥ c = z := by
      rw [hV₀_mulVec]
      have h : (↑(∑ j : Fin r, (e.repr ⟨z, hzK⟩ j) • e j) : Fin n → ℂ) = z :=
        congrArg Subtype.val (e.sum_repr ⟨z, hzK⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at h
      exact h
    change w = (X t * V₀) *ᵥ c
    rw [← Matrix.mulVec_mulVec, hVc, hXz]
  have hQ_diff : ∀ᵐ t ∂volume.restrict I, DifferentiableAt ℝ Q t := by
    refine ae_restrict_of_forall_Icc_subset hI.isOpen fun a b hab habI => ?_
    have hauc := (isMatrixAUCLoc_iff.mp hQ_auc).2 a (hIT (habI (left_mem_Icc.mpr hab)))
      b (hIT (habI (right_mem_Icc.mpr hab))) hab
    exact hauc.ae_differentiableAt hab
  have hX_ac : LocallyAbsolutelyContinuousOn X T := (isFundamentalMatrix_iff.mp hX).1
  have hX_diff : ∀ᵐ t ∂volume.restrict I, DifferentiableAt ℝ X t :=
    ae_restrict_of_ae_restrict_of_subset hIT (LocallyAbsolutelyContinuousOn.ae_differentiableAt
      hT.isOpen hX_ac)
  have hX_ode : ∀ᵐ t ∂volume.restrict I, deriv X t = sys.A t * X t :=
    ae_restrict_of_ae_restrict_of_subset hIT (isFundamentalMatrix_iff.mp hX).2.1
  have hpart1 : ∀ᵐ t ∂volume.restrict I, (Q t * sys.A t + deriv Q t) * V t = 0 := by
    filter_upwards [hQ_diff, hX_diff, hX_ode, ae_restrict_mem hI.isOpen.measurableSet] with
        t hQt hXt hode htI
    have hV_deriv : HasDerivAt V (sys.A t * V t) t := by
      have h1 := hasDerivAt_mul_matrix_kc hXt.hasDerivAt (hasDerivAt_const t V₀)
      simpa [V, hode, Matrix.mul_assoc] using h1
    have hQV_deriv : HasDerivAt (fun s => Q s * V s) (deriv Q t * V t + Q t * (sys.A t * V t)) t :=
      hasDerivAt_mul_matrix_kc hQt.hasDerivAt hV_deriv
    have hQV_zero : deriv (fun s => Q s * V s) t = 0 := by
      have hev : (fun s => Q s * V s) =ᶠ[𝓝 t] fun _ => (0 : Matrix (Fin n) (Fin r) ℂ) := by
        filter_upwards [hI.mem_nhds htI] with s hs
        exact hQV s hs
      rw [hev.deriv_eq, deriv_const]
    have hsum := hQV_deriv.deriv.symm.trans hQV_zero
    calc
      (Q t * sys.A t + deriv Q t) * V t = Q t * (sys.A t * V t) + deriv Q t * V t := by
        rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = deriv Q t * V t + Q t * (sys.A t * V t) := add_comm _ _
      _ = 0 := hsum
  have hCV_mem_T : TauCeti.MemLpLocReal 1 T (fun t => sys.C t * V t) := by
    have hV_cont : ContinuousOn V T := by
      have hX_cont : ContinuousOn X T := hX_ac.continuousOn hT.isOpen
      let R : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin r) ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A * V₀
            map_add' := fun A₁ A₂ => Matrix.add_mul A₁ A₂ V₀
            map_smul' := fun c A => Matrix.smul_mul c A V₀ }
      exact R.continuous.comp_continuousOn hX_cont
    have hV_inf : TauCeti.MemLpLocReal ⊤ T V := memLpLocReal_of_continuousOn hV_cont
    have : ENNReal.HolderTriple 2 ⊤ 2 := ⟨by simp⟩
    exact memLpLocReal_mono_exp (memLpLocReal_mul_matrix (p := 2) (q := ⊤) (r := 2) sys.hC hV_inf)
      (by norm_num)
  have hCV_mem_I : TauCeti.MemLpLocReal 1 I (fun t => sys.C t * V t) := by
    rw [TauCeti.memLpLocReal_iff] at hCV_mem_T ⊢
    exact fun K hKI hK => hCV_mem_T K (hKI.trans hIT) hK
  have hpart2 : ∀ᵐ t ∂volume.restrict I, sys.C t * V t = 0 := by
    by_contra hnot
    have hex : ∃ a ∈ I, ∃ b ∈ I, a ≤ b ∧ ∫ t in a..b, sys.C t * V t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot (ae_zero_of_integral_zero hI hCV_mem_I hall)
    obtain ⟨a, haI, b, hbI, hab, hM_ne⟩ := hex
    let M : Matrix (Fin m) (Fin r) ℂ := ∫ t in a..b, sys.C t * V t
    have hM_entry : ∃ i₀ : Fin m, ∃ j₀ : Fin r, M i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hM_ne (by ext i j; exact hall i j)
    obtain ⟨i₀, j₀, hα_ne⟩ := hM_entry
    let u₀ : Fin m → ℂ := Pi.single i₀ 1
    let v₀ : Fin r → ℂ := Pi.single j₀ 1
    let α : ℂ := M i₀ j₀
    have hα_dot : star u₀ ⬝ᵥ M *ᵥ v₀ = α := by
      simp [u₀, v₀, α, dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_ite_eq']
    let u : ℝ → Fin m → ℂ := fun _ => u₀
    have hu_mem : TauCeti.MemLpLocReal 2 T u :=
      memLpLocReal_mono_exp (memLpLocReal_of_continuousOn continuousOn_const) (by simp)
    obtain ⟨x_b, y_b, hsol_b, hxb_a⟩ := solution_tv_exists hT sys (hIT haI) 0 hu_mem
    let x_h : ℝ → Fin n → ℂ := fun t => X t *ᵥ (V₀ *ᵥ v₀)
    let y_h : ℝ → Fin m → ℂ := fun t => sys.C t *ᵥ x_h t
    have hsol_h : IsStateInputOutputSol sys x_h 0 y_h :=
      hom_sol_of_fundamental hT sys ht_base hX (V₀ *ᵥ v₀)
    have hxh_eq : ∀ t : ℝ, x_h t = V t *ᵥ v₀ := fun t => by
      simp [x_h, V, Matrix.mulVec_mulVec]
    have hQxh : ∀ t ∈ I, Q t *ᵥ x_h t = 0 := by
      intro t htI
      rw [hxh_eq t, Matrix.mulVec_mulVec, hQV t htI, Matrix.zero_mulVec]
    have hsol_b' := isStateInputOutputSol_iff.mp hsol_b
    have hsol_h' := isStateInputOutputSol_iff.mp hsol_h
    have hsup_b_int : IntervalIntegrable (supplyRate u y_b) volume a b :=
      memLpLocReal_one_intervalIntegrable hT
        (memLpLocReal_supplyRate hsol_b'.2.1 hsol_b'.2.2.1) (hIT haI) (hIT hbI)
    have hCV_int : IntervalIntegrable (fun t => sys.C t * V t) volume a b :=
      memLpLocReal_one_intervalIntegrable hI hCV_mem_I haI hbI
    have hineq : ∀ μ : ℝ,
        quadStorage Q b (x_b b) ≤ (∫ t in a..b, supplyRate u y_b t) + μ * Complex.normSq α := by
      intro μ
      let c : ℂ := (μ : ℂ) * star α
      have hsol_c := IsStateInputOutputSol.add hT.isOpen hsol_b
        (IsStateInputOutputSol.smul hT.isOpen c hsol_h)
      have hu_eq : (u + fun t => c • (0 : ℝ → Fin m → ℂ) t) = u := by
        ext t i; simp
      rw [hu_eq] at hsol_c
      have hdiss := (isStorageFunction_iff.mp hV).2.2 _ _ _ hsol_c a (hIT haI) b (hIT hbI) hab
      have hQb : quadStorage Q b ((x_b + fun t => c • x_h t) b) = quadStorage Q b (x_b b) := by
        have hcz : Q b *ᵥ (c • x_h b) = 0 := by rw [Matrix.mulVec_smul, hQxh b hbI, smul_zero]
        simpa [Pi.add_apply] using quadStorage_add_ker (hQ_psd b (hIT hbI)).isHermitian hcz
      have hQa : quadStorage Q a ((x_b + fun t => c • x_h t) a) = 0 := by
        have hcz : Q a *ᵥ (c • x_h a) = 0 := by rw [Matrix.mulVec_smul, hQxh a haI, smul_zero]
        have h1 : quadStorage Q a (0 + c • x_h a) = quadStorage Q a 0 :=
          quadStorage_add_ker (hQ_psd a (hIT haI)).isHermitian hcz
        simpa [Pi.add_apply, hxb_a, quadStorage_zero] using h1
      let L : Matrix (Fin m) (Fin r) ℂ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => (c * (star u₀ ⬝ᵥ A *ᵥ v₀)).re
            map_add' := fun A₁ A₂ => by
              simp [Matrix.add_mulVec, dotProduct_add, mul_add]
            map_smul' := fun s A => by
              simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
                Complex.real_smul]
              have : (c * ((s : ℂ) * (star u₀ ⬝ᵥ A *ᵥ v₀))).re =
                  s * (c * (star u₀ ⬝ᵥ A *ᵥ v₀)).re := by
                have hcomm : c * ((s : ℂ) * (star u₀ ⬝ᵥ A *ᵥ v₀)) =
                    (s : ℂ) * (c * (star u₀ ⬝ᵥ A *ᵥ v₀)) := by ring
                rw [hcomm, Complex.re_ofReal_mul]
              exact this }
      have hsup_split : ∀ t : ℝ,
          supplyRate u (y_b + fun s => c • y_h s) t =
            supplyRate u y_b t + L (sys.C t * V t) := by
        intro t
        simp only [supplyRate_apply, Pi.add_apply, u, star_add, add_dotProduct, Complex.add_re]
        congr 1
        have hstar_smul : star (c • y_h t) ⬝ᵥ u₀ = star c * (star (y_h t) ⬝ᵥ u₀) := by
          simp [dotProduct, Finset.mul_sum, mul_assoc]
        rw [hstar_smul, ← Complex.conj_re]
        have hconj : star (star c * (star (y_h t) ⬝ᵥ u₀)) = c * (star u₀ ⬝ᵥ y_h t) := by
          rw [star_mul', star_star]
          congr 1
          simp [dotProduct, star_sum, star_mul', mul_comm]
        rw [show (starRingEnd ℂ) (star c * (star (y_h t) ⬝ᵥ u₀)) =
            star (star c * (star (y_h t) ⬝ᵥ u₀)) from rfl, hconj]
        simp [L, y_h, hxh_eq t, Matrix.mulVec_mulVec]
      have hL_int : IntervalIntegrable (fun t => L (sys.C t * V t)) volume a b :=
        ⟨L.integrable_comp hCV_int.1, L.integrable_comp hCV_int.2⟩
      have hsup_eq : ∫ t in a..b, supplyRate u (y_b + fun s => c • y_h s) t =
          (∫ t in a..b, supplyRate u y_b t) + μ * Complex.normSq α := by
        simp_rw [hsup_split]
        rw [intervalIntegral.integral_add hsup_b_int hL_int, L.intervalIntegral_comp_comm hCV_int]
        congr 1
        change (c * (star u₀ ⬝ᵥ M *ᵥ v₀)).re = μ * Complex.normSq α
        rw [hα_dot]
        have hca : c * α = ((μ * Complex.normSq α : ℝ) : ℂ) := by
          simp only [c, Complex.ofReal_mul]
          rw [mul_assoc, show star α * α = (Complex.normSq α : ℂ) by
            simpa [mul_comm] using Complex.mul_conj α]
        rw [hca, Complex.ofReal_re]
      rw [hQb, hQa, sub_zero, hsup_eq] at hdiss
      exact hdiss
    have hns_pos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα_ne
    let μ₀ : ℝ := (quadStorage Q b (x_b b) - (∫ t in a..b, supplyRate u y_b t) - 1) /
      Complex.normSq α
    have hcontra := hineq μ₀
    have hcalc : μ₀ * Complex.normSq α =
        quadStorage Q b (x_b b) - (∫ t in a..b, supplyRate u y_b t) - 1 :=
      div_mul_cancel₀ _ hns_pos.ne'
    linarith
  filter_upwards [hpart1, hpart2, ae_restrict_mem hI.isOpen.measurableSet] with t h1 h2 htI
  intro w hw
  obtain ⟨c, rfl⟩ := hker_span t htI w hw
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (Q t * sys.A t + deriv Q t) *ᵥ (V t *ᵥ c) = 0
    rw [Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    change sys.C t *ᵥ (V t *ᵥ c) = 0
    rw [Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]

/-- Theorem 6.3 (`thm:kernelInclusion`, eq. `eq:kernelInclusion`): if `V_Q` with
`Q : T → S_+^n(ℂ)` is a quadratic storage function for an LTV system `sys` on an open interval
`T`, then `ker Q(t) ⊆ ker (Q(t) A(t) + deriv Q(t)) ∩ ker C(t)` holds for a.e. `t ∈ T`. -/
theorem kernelInclusion {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef)
    (hV : IsStorageFunction sys (quadStorage Q)) :
    ∀ᵐ t ∂volume.restrict T,
      LinearMap.ker (Q t).mulVecLin ≤
        LinearMap.ker (Q t * sys.A t + deriv Q t).mulVecLin ⊓
          LinearMap.ker (sys.C t).mulVecLin := by
  have hQ_auc : IsMatrixAUCLoc T Q := storageFunction_auc hT sys hQ_psd hV
  obtain ⟨t_base, ht_base⟩ := hT.nonempty
  obtain ⟨X, hX⟩ := fundamentalSolution_exists hT sys.hA ht_base
  have hQX := passiveInequality_quad hT sys hQ_psd hV ht_base hX
  obtain ⟨S, _, hS_const⟩ := nullspaceDec_finite_rankDrops hT hQX.1 hQX.2.1
  let U : Set ℝ := T \ (S : Set ℝ)
  have hU_open : IsOpen U := hT.isOpen.sdiff S.finite_toSet.isClosed
  have hS_null : volume (S : Set ℝ) = 0 := S.finite_toSet.measure_zero volume
  have hU_ae : ∀ᵐ t ∂volume.restrict U,
      LinearMap.ker (Q t).mulVecLin ≤
        LinearMap.ker (Q t * sys.A t + deriv Q t).mulVecLin ⊓
          LinearMap.ker (sys.C t).mulVecLin := by
    let Qrat : Set (ℚ × ℚ) := {q | (q.1 : ℝ) < q.2 ∧ Ioo (q.1 : ℝ) q.2 ⊆ U}
    have hcov : U = ⋃ q ∈ Qrat, Ioo (q.1 : ℝ) q.2 := by
      refine Subset.antisymm ?_ (iUnion₂_subset fun q hq => hq.2)
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      refine mem_biUnion (show (q₁, q₂) ∈ Qrat from ⟨hq₁b.trans hq₂a, fun y hy => hball ?_⟩)
        ⟨hq₁b, hq₂a⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    rw [hcov, ae_restrict_biUnion_iff _ (Set.to_countable Qrat)]
    intro q hq
    exact kernelInclusion_on_constRank_subinterval hT (isOpenInterval_Ioo hq.1)
      (hq.2.trans sdiff_subset) sys hQ_psd hQ_auc hV ht_base hX
      (hS_const (Ioo (q.1 : ℝ) q.2) ordConnected_Ioo hq.2)
  rw [ae_restrict_iff' hT.isOpen.measurableSet]
  rw [ae_restrict_iff' hU_open.measurableSet] at hU_ae
  have hnotS : ∀ᵐ t ∂volume, t ∉ (S : Set ℝ) := by
    rw [ae_iff]; simpa using hS_null
  filter_upwards [hU_ae, hnotS] with t htU htS htT
  exact htU ⟨htT, htS⟩

end Papers.arxiv_2412_16347
