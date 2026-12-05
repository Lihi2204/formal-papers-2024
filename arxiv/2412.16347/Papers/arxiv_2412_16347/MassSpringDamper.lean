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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mass-Spring-Damper Example (Section 6, Example 6.4)

This module formalizes Example 6.4 of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems*
(`arXiv:2412.16347`, `main.tex`, lines 1283–1438), using only standard Lean axioms:

* `msdSystem` and `msdQ` — the mass-spring-damper LTV system with time-varying spring stiffness
  `k ∈ L¹_loc(ℝ)` and total-energy matrix `Q(t) = diag(k(t), 1/m)` (eq. `eq:msd_ltv`);
* `msd_W11Loc_storage_iff` — for `k ∈ W^{1,1}_loc(ℝ, ℝ)` with `k ≥ 0`, `V_Q` is a storage
  function if and only if `deriv k ≤ 0` a.e. on `ℝ`;
* `msdBreakingStiffness` — the breaking-spring stiffness `k(t) = 1` for `t < 0`, `1 - (2/3) t`
  for `0 ≤ t < 1`, and `0` for `t ≥ 1`;
* `msdBreaking_aucLoc_not_W11Loc`, `msdBreaking_nullSpaceBlockForm`, `msdBreaking_kernels`,
  `msdBreaking_isStorageFunction`, and `msdBreaking_isPassive` — verifying all properties of
  Example 6.4 (including `Q ∈ AUC_loc \ W^{1,1}_loc`, the unitary swap null-space block form,
  explicit verification of the kernel inclusion of Theorem 6.3, and the three-case proof that
  `V_Q` is a storage function so the system is passive).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Mass-spring-damper LTV system and energy matrix (Example 6.4) -/

/-- State dynamics matrix `A(t)` of the mass-spring-damper system (Example 6.4). -/
def msdA (m b : ℝ) (k : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ((1 / m : ℝ) : ℂ); -(k t : ℂ), -((b / m : ℝ) : ℂ)]

theorem msdA_def (m b : ℝ) (k : ℝ → ℝ) :
    msdA m b k = fun t => !![0, ((1 / m : ℝ) : ℂ); -(k t : ℂ), -((b / m : ℝ) : ℂ)] := by rfl

@[simp]
theorem msdA_apply (m b : ℝ) (k : ℝ → ℝ) (t : ℝ) :
    msdA m b k t = !![0, ((1 / m : ℝ) : ℂ); -(k t : ℂ), -((b / m : ℝ) : ℂ)] := by rfl

/-- Input matrix `B` of the mass-spring-damper system (Example 6.4). -/
def msdB : Matrix (Fin 2) (Fin 1) ℂ := !![(0 : ℂ); 1]

theorem msdB_def : msdB = !![(0 : ℂ); 1] := by rfl

/-- Output matrix `C` of the mass-spring-damper system (Example 6.4). -/
def msdC (m : ℝ) : Matrix (Fin 1) (Fin 2) ℂ := !![0, ((1 / m : ℝ) : ℂ)]

theorem msdC_def (m : ℝ) : msdC m = !![0, ((1 / m : ℝ) : ℂ)] := by rfl

/-- Total-energy matrix `Q(t) = diag(k(t), 1/m)` of the mass-spring-damper system (Example 6.4). -/
def msdQ (m : ℝ) (k : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(k t : ℂ), 0; 0, ((1 / m : ℝ) : ℂ)]

theorem msdQ_def (m : ℝ) (k : ℝ → ℝ) :
    msdQ m k = fun t => !![(k t : ℂ), 0; 0, ((1 / m : ℝ) : ℂ)] := by rfl

@[simp]
theorem msdQ_apply (m : ℝ) (k : ℝ → ℝ) (t : ℝ) :
    msdQ m k t = !![(k t : ℂ), 0; 0, ((1 / m : ℝ) : ℂ)] := by rfl

private theorem memLpLocReal_msdA (m b : ℝ) {k : ℝ → ℝ} (hk : TauCeti.MemLpLocReal 1 univ k) :
    TauCeti.MemLpLocReal 1 univ (msdA m b k) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, ((1 / m : ℝ) : ℂ); 0, -((b / m : ℝ) : ℂ)]
  let E₁₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; -1, 0]
  let L : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun s => s • E₁₀
        map_add' := fun s₁ s₂ => add_smul s₁ s₂ E₁₀
        map_smul' := fun r s => by simp [smul_smul] }
  have hsplit : msdA m b k = fun t => A₀ + L (k t) := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [msdA_apply, A₀, L, E₁₀, Complex.real_smul]
  rw [hsplit, TauCeti.memLpLocReal_iff]
  intro K hKT hK
  have h0 : MemLp (fun _ : ℝ => A₀) 1 (volume.restrict K) :=
    (memLpLocReal_mono_exp (memLpLocReal_of_continuousOn (continuousOn_const (c := A₀)))
      (by simp)) K hKT hK
  have h1 : MemLp (fun t => L (k t)) 1 (volume.restrict K) :=
    memLp_one_iff_integrable.mpr (L.integrable_comp (memLp_one_iff_integrable.mp (hk K hKT hK)))
  exact h0.add h1

/-- The mass-spring-damper LTV system on `ℝ` (Example 6.4, eq. `eq:msd_ltv`). -/
def msdSystem (m b : ℝ) (k : ℝ → ℝ) (hk : TauCeti.MemLpLocReal 1 univ k) :
    LTVSystem 2 1 univ where
  A := msdA m b k
  B := fun _ => msdB
  C := fun _ => msdC m
  D := fun _ => 0
  hA := memLpLocReal_msdA m b hk
  hB := memLpLocReal_mono_exp (memLpLocReal_of_continuousOn continuousOn_const) (by simp)
  hC := memLpLocReal_mono_exp (memLpLocReal_of_continuousOn continuousOn_const) (by simp)
  hD := memLpLocReal_of_continuousOn continuousOn_const

@[simp]
theorem msdSystem_A (m b : ℝ) (k : ℝ → ℝ) (hk : TauCeti.MemLpLocReal 1 univ k) :
    (msdSystem m b k hk).A = msdA m b k := by rfl

@[simp]
theorem msdSystem_B (m b : ℝ) (k : ℝ → ℝ) (hk : TauCeti.MemLpLocReal 1 univ k) :
    (msdSystem m b k hk).B = fun _ => msdB := by rfl

@[simp]
theorem msdSystem_C (m b : ℝ) (k : ℝ → ℝ) (hk : TauCeti.MemLpLocReal 1 univ k) :
    (msdSystem m b k hk).C = fun _ => msdC m := by rfl

@[simp]
theorem msdSystem_D (m b : ℝ) (k : ℝ → ℝ) (hk : TauCeti.MemLpLocReal 1 univ k) :
    (msdSystem m b k hk).D = fun _ => 0 := by rfl

private theorem dotProduct_msdQ (m : ℝ) (k : ℝ → ℝ) (t : ℝ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ msdQ m k t *ᵥ x =
      ((k t * Complex.normSq (x 0) + (1 / m) * Complex.normSq (x 1) : ℝ) : ℂ) := by
  have hns : ∀ w : ℂ, star w * w = (Complex.normSq w : ℂ) := fun w => by
    simpa [mul_comm] using Complex.mul_conj w
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, msdQ_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, add_zero, zero_add]
  have h0 : star (x 0) * ((k t : ℂ) * x 0) = (k t : ℂ) * (Complex.normSq (x 0) : ℂ) := by
    rw [← hns (x 0)]; ring
  have h1 : star (x 1) * (((1 / m : ℝ) : ℂ) * x 1) =
      ((1 / m : ℝ) : ℂ) * (Complex.normSq (x 1) : ℂ) := by
    rw [← hns (x 1)]; ring
  rw [h0, h1]
  push_cast
  ring

theorem quadStorage_msdQ (m : ℝ) (k : ℝ → ℝ) (t : ℝ) (x : Fin 2 → ℂ) :
    quadStorage (msdQ m k) t x =
      (1 / 2 : ℝ) * (k t * Complex.normSq (x 0) + (1 / m) * Complex.normSq (x 1)) := by
  rw [quadStorage_apply, dotProduct_msdQ, Complex.ofReal_re]

theorem msdQ_posSemidef {m : ℝ} (hm : 0 < m) {k : ℝ → ℝ} {t : ℝ} (hk : 0 ≤ k t) :
    (msdQ m k t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [msdQ_apply, Matrix.conjTranspose_apply]
  · rw [dotProduct_msdQ, Complex.le_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    have h1 : 0 ≤ 1 / m := by positivity
    have h2 : 0 ≤ Complex.normSq (x 0) := Complex.normSq_nonneg _
    have h3 : 0 ≤ Complex.normSq (x 1) := Complex.normSq_nonneg _
    positivity

/-! ### Energy balance helpers along mass-spring-damper solutions -/

private theorem hasDerivAt_coord {x : ℝ → Fin 2 → ℂ} {x' : Fin 2 → ℂ} {t : ℝ}
    (hx : HasDerivAt x x' t) (i : Fin 2) :
    HasDerivAt (fun s => x s i) (x' i) t :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun v : Fin 2 → ℂ => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).hasFDerivAt.comp_hasDerivAt t hx

private theorem hasDerivAt_normSq {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Complex.normSq (w s)) (2 * (star (w t) * w').re) t := by
  have hre : HasDerivAt (fun s => (w s).re) w'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have him : HasDerivAt (fun s => (w s).im) w'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hsum := (hre.fun_mul hre).fun_add (him.fun_mul him)
  have hval : (w'.re * (w t).re + (w t).re * w'.re) + (w'.im * (w t).im + (w t).im * w'.im) =
      2 * (star (w t) * w').re := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hval] at hsum
  simpa [Complex.normSq_apply] using hsum

private theorem ac_coord {x : ℝ → Fin 2 → ℂ} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t => x t i) a b := by
  have hlip : LipschitzWith 1 (fun v : Fin 2 → ℂ => v i) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      exact norm_le_pi_norm (u - v) i
  exact hlip.comp_absolutelyContinuousOnInterval hx

private theorem ac_normSq {w : ℝ → ℂ} {a b : ℝ} (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t => Complex.normSq (w t)) a b := by
  have hlip_re : LipschitzWith 1 (fun u : ℂ => u.re) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (u - v)
  have hlip_im : LipschitzWith 1 (fun u : ℂ => u.im) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (u - v)
  have hre : AbsolutelyContinuousOnInterval (fun t => (w t).re) a b :=
    hlip_re.comp_absolutelyContinuousOnInterval hw
  have him : AbsolutelyContinuousOnInterval (fun t => (w t).im) a b :=
    hlip_im.comp_absolutelyContinuousOnInterval hw
  have hns : (fun t => Complex.normSq (w t)) =
      (fun t => (w t).re * (w t).re) + (fun t => (w t).im * (w t).im) := by
    ext t; simp [Complex.normSq_apply]
  rw [hns]
  exact (hre.fun_mul hre).add (him.fun_mul him)

private theorem msd_energy_identity_on_Icc {m b : ℝ} (hm : 0 < m)
    {k : ℝ → ℝ} {hk : TauCeti.MemLpLocReal 1 univ k}
    {x : ℝ → Fin 2 → ℂ} {u y : ℝ → Fin 1 → ℂ}
    (hsol : IsStateInputOutputSol (msdSystem m b k hk) x u y)
    {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) (hk_ac : AbsolutelyContinuousOnInterval k t₀ t₁) :
    quadStorage (msdQ m k) t₁ (x t₁) - quadStorage (msdQ m k) t₀ (x t₀) =
      (∫ t in t₀..t₁,
          ((1 / 2 : ℝ) * deriv k t * Complex.normSq (x t 0) -
            (b / m ^ 2) * Complex.normSq (x t 1))) +
        ∫ t in t₀..t₁, supplyRate u y t := by
  have hsol' := isStateInputOutputSol_iff.mp hsol
  have hx_ac : AbsolutelyContinuousOnInterval x t₀ t₁ :=
    locallyAbsolutelyContinuousOn_iff.mp hsol'.1 hle (subset_univ _)
  have hz_ac : AbsolutelyContinuousOnInterval (fun t => x t 0) t₀ t₁ := ac_coord hx_ac 0
  have hp_ac : AbsolutelyContinuousOnInterval (fun t => x t 1) t₀ t₁ := ac_coord hx_ac 1
  have hnsz_ac : AbsolutelyContinuousOnInterval (fun t => Complex.normSq (x t 0)) t₀ t₁ :=
    ac_normSq hz_ac
  have hnsp_ac : AbsolutelyContinuousOnInterval (fun t => Complex.normSq (x t 1)) t₀ t₁ :=
    ac_normSq hp_ac
  let E : ℝ → ℝ := fun t => quadStorage (msdQ m k) t (x t)
  have hE_eq : E = fun t =>
      (1 / 2 : ℝ) * (k t * Complex.normSq (x t 0) + (1 / m) * Complex.normSq (x t 1)) := by
    ext t; exact quadStorage_msdQ m k t (x t)
  have hE_ac : AbsolutelyContinuousOnInterval E t₀ t₁ := by
    rw [hE_eq]
    exact ((hk_ac.fun_mul hnsz_ac).add (hnsp_ac.const_mul (1 / m))).const_mul (1 / 2 : ℝ)
  have hftc : ∫ t in t₀..t₁, deriv E t = E t₁ - E t₀ := hE_ac.integral_deriv_eq_sub
  have hx_diff : ∀ᵐ t ∂volume, DifferentiableAt ℝ x t := by
    simpa [Measure.restrict_univ] using
      LocallyAbsolutelyContinuousOn.ae_differentiableAt isOpen_univ hsol'.1
  have hode : ∀ᵐ t ∂volume, deriv x t = msdA m b k t *ᵥ x t + msdB *ᵥ u t := by
    simpa [Measure.restrict_univ] using hsol'.2.2.2.1
  have hout : ∀ᵐ t ∂volume, y t = msdC m *ᵥ x t := by
    simpa [Measure.restrict_univ] using hsol'.2.2.2.2
  have hderiv_ae : ∀ᵐ t ∂volume, t ∈ uIoc t₀ t₁ →
      deriv E t = ((1 / 2 : ℝ) * deriv k t * Complex.normSq (x t 0) -
        (b / m ^ 2) * Complex.normSq (x t 1)) + supplyRate u y t := by
    filter_upwards [hk_ac.ae_differentiableAt, hx_diff, hode, hout] with t hkt hxt hodet houtt ht
    have ht_uIcc : t ∈ uIcc t₀ t₁ := uIoc_subset_uIcc ht
    have hkt' : HasDerivAt k (deriv k t) t := (hkt ht_uIcc).hasDerivAt
    have hzt : HasDerivAt (fun s => x s 0) (deriv x t 0) t :=
      hasDerivAt_coord hxt.hasDerivAt 0
    have hpt : HasDerivAt (fun s => x s 1) (deriv x t 1) t :=
      hasDerivAt_coord hxt.hasDerivAt 1
    have hnszt : HasDerivAt (fun s => Complex.normSq (x s 0))
        (2 * (star (x t 0) * deriv x t 0).re) t := hasDerivAt_normSq hzt
    have hnspt : HasDerivAt (fun s => Complex.normSq (x s 1))
        (2 * (star (x t 1) * deriv x t 1).re) t := hasDerivAt_normSq hpt
    have hEt : HasDerivAt E
        ((1 / 2 : ℝ) * ((deriv k t * Complex.normSq (x t 0) +
          k t * (2 * (star (x t 0) * deriv x t 0).re)) +
          (1 / m) * (2 * (star (x t 1) * deriv x t 1).re))) t := by
      rw [hE_eq]
      exact ((hkt'.fun_mul hnszt).fun_add (hnspt.const_mul (1 / m))).const_mul (1 / 2 : ℝ)
    rw [hEt.deriv]
    have hdz : deriv x t 0 = ((1 / m : ℝ) : ℂ) * x t 1 := by
      have h0 := congrFun hodet 0
      simpa [msdA_apply, msdB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hdp : deriv x t 1 =
        -(k t : ℂ) * x t 0 - ((b / m : ℝ) : ℂ) * x t 1 + u t 0 := by
      have h1 := congrFun hodet 1
      simp only [msdA_apply, msdB_def, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul] at h1
      rw [h1]; ring
    have hy0 : y t 0 = ((1 / m : ℝ) : ℂ) * x t 1 := by
      have h0 := congrFun houtt 0
      simpa [msdC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hsup : supplyRate u y t = (1 / m) * (star (x t 1) * u t 0).re := by
      rw [supplyRate_apply, dotProduct, Fin.sum_univ_one, Pi.star_apply, hy0, star_mul',
        Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    have hterm1 : (star (x t 0) * deriv x t 0).re = (1 / m) * (star (x t 0) * x t 1).re := by
      rw [hdz, show star (x t 0) * (((1 / m : ℝ) : ℂ) * x t 1) =
        ((1 / m : ℝ) : ℂ) * (star (x t 0) * x t 1) by ring, Complex.re_ofReal_mul]
    have hconj_eq : (star (x t 1) * x t 0).re = (star (x t 0) * x t 1).re := by
      have h := Complex.conj_re (star (x t 0) * x t 1)
      have hstar : (starRingEnd ℂ) (star (x t 0) * x t 1) = star (x t 1) * x t 0 := by
        change star (star (x t 0) * x t 1) = star (x t 1) * x t 0
        rw [star_mul', star_star, mul_comm]
      rw [hstar] at h
      exact h
    have hterm2 : (star (x t 1) * deriv x t 1).re =
        -k t * (star (x t 0) * x t 1).re - (b / m) * Complex.normSq (x t 1) +
          (star (x t 1) * u t 0).re := by
      rw [hdp]
      have hexp : star (x t 1) * (-(k t : ℂ) * x t 0 - ((b / m : ℝ) : ℂ) * x t 1 + u t 0) =
          (-(k t : ℂ)) * (star (x t 1) * x t 0) -
            ((b / m : ℝ) : ℂ) * (Complex.normSq (x t 1) : ℂ) +
            star (x t 1) * u t 0 := by
        have hns : star (x t 1) * x t 1 = (Complex.normSq (x t 1) : ℂ) := by
          simpa [mul_comm] using Complex.mul_conj (x t 1)
        calc
          star (x t 1) * (-(k t : ℂ) * x t 0 - ((b / m : ℝ) : ℂ) * x t 1 + u t 0)
              = (-(k t : ℂ)) * (star (x t 1) * x t 0) -
                  ((b / m : ℝ) : ℂ) * (star (x t 1) * x t 1) +
                  star (x t 1) * u t 0 := by ring
          _ = _ := by rw [hns]
      rw [hexp, Complex.add_re, Complex.sub_re,
        show (-(k t : ℂ)) = ((-k t : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul, hconj_eq, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hterm1, hterm2, hsup]
    have hmne : m ≠ 0 := hm.ne'
    field_simp [hmne]
    ring
  have hsup_int : IntervalIntegrable (supplyRate u y) volume t₀ t₁ :=
    memLpLocReal_one_intervalIntegrable isOpenInterval_univ
      (memLpLocReal_supplyRate hsol'.2.1 hsol'.2.2.1) trivial trivial
  have hfirst_int : IntervalIntegrable
      (fun t => (1 / 2 : ℝ) * deriv k t * Complex.normSq (x t 0) -
        (b / m ^ 2) * Complex.normSq (x t 1)) volume t₀ t₁ := by
    have h1 : IntervalIntegrable (fun t => deriv k t * ((1 / 2 : ℝ) * Complex.normSq (x t 0)))
        volume t₀ t₁ :=
      hk_ac.intervalIntegrable_deriv.mul_continuousOn (continuousOn_const.mul hnsz_ac.continuousOn)
    have h1' : IntervalIntegrable (fun t => (1 / 2 : ℝ) * deriv k t * Complex.normSq (x t 0))
        volume t₀ t₁ :=
      h1.congr fun t _ => by ring
    have h2 : IntervalIntegrable (fun t => (b / m ^ 2) * Complex.normSq (x t 1)) volume t₀ t₁ :=
      (continuousOn_const.mul hnsp_ac.continuousOn).intervalIntegrable
    exact h1'.sub h2
  have hcong : ∫ t in t₀..t₁, deriv E t =
      ∫ t in t₀..t₁,
        (((1 / 2 : ℝ) * deriv k t * Complex.normSq (x t 0) -
          (b / m ^ 2) * Complex.normSq (x t 1)) + supplyRate u y t) :=
    intervalIntegral.integral_congr_ae hderiv_ae
  rw [← hftc, hcong, intervalIntegral.integral_add hfirst_int hsup_int]

/-! ### Part A: Smooth (`W^{1,1}_loc`) stiffness characterization (Example 6.4) -/

/-- Example 6.4 (first part): for a mass-spring-damper system with `m > 0`, `b > 0`, and locally
absolutely continuous nonnegative stiffness `k ∈ W^{1,1}_loc(ℝ, ℝ)`, the total energy `V_Q` is a
storage function if and only if `deriv k ≤ 0` a.e. on `ℝ`. -/
theorem msd_W11Loc_storage_iff {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    {k : ℝ → ℝ} (hk : TauCeti.MemLpLocReal 1 univ k)
    (hk_ac : LocallyAbsolutelyContinuousOn k univ) (hk_nonneg : ∀ t, 0 ≤ k t) :
    IsStorageFunction (msdSystem m b k hk) (quadStorage (msdQ m k)) ↔
      ∀ᵐ t ∂volume, deriv k t ≤ 0 := by
  constructor
  · intro hV
    let x : ℝ → Fin 2 → ℂ := fun _ => ![1, 0]
    let u : ℝ → Fin 1 → ℂ := fun t => ![(k t : ℂ)]
    have hk_cont : ContinuousOn k univ := hk_ac.continuousOn isOpen_univ
    have hu_cont : ContinuousOn u univ := by
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      exact Complex.continuous_ofReal.comp_continuousOn hk_cont
    have hsol : IsStateInputOutputSol (msdSystem m b k hk) x u 0 := by
      rw [isStateInputOutputSol_iff]
      refine ⟨locallyAbsolutelyContinuousOn_iff.mpr fun _ _ _ _ =>
          (LipschitzWith.const (![(1 : ℂ), 0])).lipschitzOnWith.absolutelyContinuousOnInterval,
        memLpLocReal_mono_exp (memLpLocReal_of_continuousOn hu_cont) (by simp),
        TauCeti.memLpLocReal_zero, ?_, ?_⟩
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [deriv_const]
        ext i
        fin_cases i <;> simp [x, u, msdA_apply, msdB_def]
      · refine Filter.Eventually.of_forall fun t => ?_
        ext i
        fin_cases i
        simp [x, u, msdC_def]
    have hanti : Antitone k := by
      intro t₀ t₁ hle
      have hdiss := (isStorageFunction_iff.mp hV).2.2 x u 0 hsol t₀ trivial t₁ trivial hle
      have hsup : ∫ t in t₀..t₁, supplyRate u (0 : ℝ → Fin 1 → ℂ) t = 0 := by
        simp [supplyRate_apply]
      have hq : ∀ t, quadStorage (msdQ m k) t (x t) = (1 / 2 : ℝ) * k t := fun t => by
        rw [quadStorage_msdQ]; simp [x]
      rw [hq t₁, hq t₀, hsup] at hdiss
      linarith
    have hk_diff : ∀ᵐ t ∂volume, DifferentiableAt ℝ k t := by
      simpa [Measure.restrict_univ] using
        LocallyAbsolutelyContinuousOn.ae_differentiableAt isOpen_univ hk_ac
    filter_upwards [hk_diff] with t ht
    have hslope : Tendsto (slope k t) (𝓝[>] t) (𝓝 (deriv k t)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (ht.hasDerivAt.hasDerivWithinAt (s := univ))).mono_left
        (nhdsWithin_mono t fun s (hs : s ∈ Ioi t) => ⟨trivial, ne_of_gt hs⟩)
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hs.le)) (sub_pos.mpr hs).le
  · intro hderiv
    rw [isStorageFunction_iff]
    refine ⟨fun t _ x => quadStorage_nonneg (msdQ_posSemidef hm (hk_nonneg t)) x,
      fun t _ => quadStorage_zero _ t, ?_⟩
    intro x u y hsol t₀ _ t₁ _ hle
    have hid := msd_energy_identity_on_Icc hm hsol hle
      (locallyAbsolutelyContinuousOn_iff.mp hk_ac hle (subset_univ _))
    rw [hid]
    have hnonpos : ∫ t in t₀..t₁,
        ((1 / 2 : ℝ) * deriv k t * Complex.normSq (x t 0) -
          (b / m ^ 2) * Complex.normSq (x t 1)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hle]
      refine MeasureTheory.integral_nonpos_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [hderiv] with t ht
      have h1 : (1 / 2 : ℝ) * deriv k t * Complex.normSq (x t 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht)
          (Complex.normSq_nonneg _)
      have h2 : 0 ≤ (b / m ^ 2) * Complex.normSq (x t 1) := by
        have : 0 ≤ b / m ^ 2 := by positivity
        exact mul_nonneg this (Complex.normSq_nonneg _)
      change _ ≤ (0 : ℝ)
      linarith
    linarith

/-! ### Part B: Breaking-spring stiffness example (Example 6.4) -/

/-- The discontinuous breaking-spring stiffness `k` of Example 6.4:
`1` for `t < 0`, `1 - (2/3) t` for `0 ≤ t < 1`, and `0` for `t ≥ 1`. -/
def msdBreakingStiffness (t : ℝ) : ℝ :=
  if t < 0 then 1 else if t < 1 then 1 - (2 / 3 : ℝ) * t else 0

theorem msdBreakingStiffness_def :
    msdBreakingStiffness =
      fun t => if t < 0 then 1 else if t < 1 then 1 - (2 / 3 : ℝ) * t else 0 := by rfl

@[simp]
theorem msdBreakingStiffness_apply (t : ℝ) :
    msdBreakingStiffness t =
      if t < 0 then 1 else if t < 1 then 1 - (2 / 3 : ℝ) * t else 0 := by rfl

theorem msdBreakingStiffness_nonneg (t : ℝ) : 0 ≤ msdBreakingStiffness t := by
  rw [msdBreakingStiffness_apply]
  split_ifs with h0 h1 <;> linarith

theorem msdBreakingStiffness_pos_of_lt_one {t : ℝ} (ht : t < 1) : 0 < msdBreakingStiffness t := by
  rw [msdBreakingStiffness_apply]
  split_ifs with h0 <;> linarith

theorem msdBreakingStiffness_antitone : Antitone msdBreakingStiffness := by
  intro r s hrs
  simp only [msdBreakingStiffness_apply]
  split_ifs <;> linarith

theorem msdBreakingStiffness_memLpLocReal :
    TauCeti.MemLpLocReal 1 univ msdBreakingStiffness := by
  have hmeas : Measurable msdBreakingStiffness := by
    rw [msdBreakingStiffness_def]
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    exact Measurable.ite measurableSet_Iio
      (measurable_const.sub (measurable_const.mul measurable_id)) measurable_const
  rw [TauCeti.memLpLocReal_iff]
  intro K _ hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (msdBreakingStiffness_nonneg t), msdBreakingStiffness_apply]
  split_ifs <;> linarith

/-- Example 6.4: for `m > 0`, the breaking-spring energy matrix `Q` lies in `AUC_loc(ℝ, S_+^2(ℂ))`
but is not locally absolutely continuous on `ℝ` (it is discontinuous at `t = 1`). -/
theorem msdBreaking_aucLoc_not_W11Loc {m : ℝ} (hm : 0 < m) :
    IsMatrixAUCLoc univ (msdQ m msdBreakingStiffness) ∧
      ¬ LocallyAbsolutelyContinuousOn (msdQ m msdBreakingStiffness) univ := by
  constructor
  · have hH : ∀ t ∈ (univ : Set ℝ), (msdQ m msdBreakingStiffness t).IsHermitian := fun t _ =>
      (msdQ_posSemidef hm (msdBreakingStiffness_nonneg t)).isHermitian
    rw [isMatrixAUCLoc_iff]
    refine ⟨hH, fun t₀ _ t₁ _ _ => ?_⟩
    rw [isMatrixAUC_iff]
    refine ⟨fun t _ => hH t trivial, fun _ => 0, fun _ _ => Matrix.isHermitian_zero,
      integrableOn_zero, ?_⟩
    intro r _ s _ hrs
    have hzero : ∫ _t in r..s, (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by simp
    rw [hzero, sub_nonpos,
      isHermitian_le_iff_re_dotProduct (hH s trivial) (hH r trivial)]
    intro x
    rw [dotProduct_msdQ, dotProduct_msdQ, Complex.ofReal_re, Complex.ofReal_re]
    have hk := msdBreakingStiffness_antitone hrs
    have hns : 0 ≤ Complex.normSq (x 0) := Complex.normSq_nonneg _
    nlinarith
  · intro hac
    have hcont : ContinuousAt (msdQ m msdBreakingStiffness) 1 :=
      (hac.continuousOn isOpen_univ).continuousAt Filter.univ_mem
    let e00 : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp
        (LinearMap.toContinuousLinearMap
          { toFun := fun A => A 0 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl })
    have hk_cont : ContinuousAt msdBreakingStiffness 1 := by
      have h1 := e00.continuous.continuousAt.comp hcont
      have hfun : (fun t => e00 (msdQ m msdBreakingStiffness t)) = msdBreakingStiffness := by
        ext t
        change ((msdQ m msdBreakingStiffness t) 0 0).re = msdBreakingStiffness t
        simp [msdQ_apply]
      rwa [Function.comp_def, hfun] at h1
    have hlim_left : Tendsto msdBreakingStiffness (𝓝[<] 1) (𝓝 (1 / 3 : ℝ)) := by
      have hcont_lin : Tendsto (fun t : ℝ => 1 - (2 / 3 : ℝ) * t) (𝓝[<] 1) (𝓝 (1 / 3 : ℝ)) := by
        have h : ContinuousAt (fun t : ℝ => 1 - (2 / 3 : ℝ) * t) 1 := by fun_prop
        convert h.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
      refine hcont_lin.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      have ht0 : ¬ t < 0 := not_lt.mpr ht.1.le
      simp [msdBreakingStiffness_apply, ht0, ht.2]
    have hlim_val : Tendsto msdBreakingStiffness (𝓝[<] 1) (𝓝 (0 : ℝ)) := by
      have h1 : msdBreakingStiffness 1 = 0 := by simp [msdBreakingStiffness_apply]
      rw [← h1]
      exact hk_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hcontra : (1 / 3 : ℝ) = 0 := tendsto_nhds_unique hlim_left hlim_val
    norm_num at hcontra

/-- The unitary coordinate-swap matrix `U = [[0, 1], [1, 0]]` of Example 6.4. -/
def msdSwapMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]

theorem msdSwapMatrix_def : msdSwapMatrix = !![(0 : ℂ), 1; 1, 0] := by rfl

/-- Example 6.4: `U = [[0, 1], [1, 0]]` is unitary and puts `Q(t)` in null-space block form of
rank `2` for `t < 1` and rank `1` for `t ≥ 1`. -/
theorem msdBreaking_nullSpaceBlockForm {m : ℝ} (hm : 0 < m) :
    msdSwapMatrix ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ∀ t : ℝ,
        HasNullSpaceBlockForm
          (msdSwapMatrixᴴ * msdQ m msdBreakingStiffness t * msdSwapMatrix)
          (if t < 1 then 2 else 1) (by split_ifs <;> omega) := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [msdSwapMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two]
  · intro t
    have hcong : msdSwapMatrixᴴ * msdQ m msdBreakingStiffness t * msdSwapMatrix =
        !![((1 / m : ℝ) : ℂ), 0; 0, (msdBreakingStiffness t : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [msdSwapMatrix, msdQ_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two]
    rw [hcong]
    by_cases ht : t < 1
    · simp only [ht, ↓reduceIte]
      rw [hasNullSpaceBlockForm_iff]
      refine ⟨?_, fun i j hij => by omega⟩
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      · have hdot : star x ⬝ᵥ
            (!![((1 / m : ℝ) : ℂ), 0; 0, (msdBreakingStiffness t : ℂ)].submatrix
              (Fin.castLE le_rfl) (Fin.castLE le_rfl)) *ᵥ x =
            (((1 / m) * Complex.normSq (x 0) +
              msdBreakingStiffness t * Complex.normSq (x 1) : ℝ) : ℂ) := by
          have hns : ∀ w : ℂ, star w * w = (Complex.normSq w : ℂ) := fun w => by
            simpa [mul_comm] using Complex.mul_conj w
          simp only [Fin.castLE_rfl, Matrix.submatrix_id_id, dotProduct, Matrix.mulVec,
            Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
          have h0 : star (x 0) * (((1 / m : ℝ) : ℂ) * x 0) =
              ((1 / m : ℝ) : ℂ) * (Complex.normSq (x 0) : ℂ) := by
            rw [← hns (x 0)]; ring
          have h1 : star (x 1) * ((msdBreakingStiffness t : ℂ) * x 1) =
              (msdBreakingStiffness t : ℂ) * (Complex.normSq (x 1) : ℂ) := by
            rw [← hns (x 1)]; ring
          rw [h0, h1]; push_cast; ring
        rw [hdot, Complex.lt_def]
        refine ⟨?_, by simp⟩
        simp only [Complex.zero_re, Complex.ofReal_re]
        have hkpos : 0 < msdBreakingStiffness t := msdBreakingStiffness_pos_of_lt_one ht
        have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hx (by ext i; fin_cases i <;> simp [hall.1, hall.2])
        rcases hne with h0 | h1
        · have : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr h0
          have : 0 ≤ Complex.normSq (x 1) := Complex.normSq_nonneg _
          positivity
        · have : 0 ≤ Complex.normSq (x 0) := Complex.normSq_nonneg _
          have : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr h1
          positivity
    · simp only [ht, ↓reduceIte]
      rw [hasNullSpaceBlockForm_iff]
      have hk0 : msdBreakingStiffness t = 0 := by
        have ht0 : ¬ t < 0 := fun h => ht (h.trans zero_lt_one)
        simp [msdBreakingStiffness_apply, ht0, ht]
      refine ⟨?_, fun i j hij => ?_⟩
      · rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x hx => ?_⟩
        · ext i j
          fin_cases i; fin_cases j
          simp [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
        · have hdot : star x ⬝ᵥ
              (!![((1 / m : ℝ) : ℂ), 0; 0, (msdBreakingStiffness t : ℂ)].submatrix
                (Fin.castLE (by omega)) (Fin.castLE (by omega))) *ᵥ x =
              (((1 / m) * Complex.normSq (x 0) : ℝ) : ℂ) := by
            have hns : star (x 0) * x 0 = (Complex.normSq (x 0) : ℂ) := by
              simpa [mul_comm] using Complex.mul_conj (x 0)
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply,
              Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Fin.castLE_zero]
            have h0 : star (x 0) * (((1 / m : ℝ) : ℂ) * x 0) =
                ((1 / m : ℝ) : ℂ) * (Complex.normSq (x 0) : ℂ) := by
              rw [← hns]; ring
            rw [h0]; push_cast; ring
          rw [hdot, Complex.lt_def]
          refine ⟨?_, by simp⟩
          simp only [Complex.zero_re, Complex.ofReal_re]
          have h0 : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i; exact h)
          have : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr h0
          positivity
      · fin_cases i <;> fin_cases j <;> simp_all

private theorem mem_span_e0_iff (v : Fin 2 → ℂ) :
    v ∈ Submodule.span ℂ ({(![(1 : ℂ), 0] : Fin 2 → ℂ)} : Set (Fin 2 → ℂ)) ↔ v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp
  · intro hv1
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [hv1]

private theorem deriv_msdQ_breaking_neg {m t : ℝ} (ht : t < 0) :
    deriv (msdQ m msdBreakingStiffness) t = 0 := by
  have hev : msdQ m msdBreakingStiffness =ᶠ[𝓝 t] fun _ =>
      !![(1 : ℂ), 0; 0, ((1 / m : ℝ) : ℂ)] := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s < 0 := Set.mem_Iio.mp hs
    simp [msdQ_apply, msdBreakingStiffness_apply, hs']
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_msdQ_breaking_mid {m t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    deriv (msdQ m msdBreakingStiffness) t = !![((-2 / 3 : ℝ) : ℂ), 0; 0, 0] := by
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
  let C₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, ((1 / m : ℝ) : ℂ)]
  let L : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun s => s • E₀₀
        map_add' := fun s₁ s₂ => add_smul s₁ s₂ E₀₀
        map_smul' := fun r s => by simp [smul_smul] }
  have hev : msdQ m msdBreakingStiffness =ᶠ[𝓝 t] fun s => C₀ + L (-(2 / 3 : ℝ) * s) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    have hs0 : ¬ s < 0 := not_lt.mpr hs.1.le
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [msdQ_apply, msdBreakingStiffness_apply, hs0, hs.2, C₀, L, E₀₀, Complex.real_smul,
        sub_eq_add_neg]
  have hd : HasDerivAt (fun s => C₀ + L (-(2 / 3 : ℝ) * s)) (L (-(2 / 3 : ℝ))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(2 / 3 : ℝ) * s) (-(2 / 3 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 / 3 : ℝ))
    have hL : HasDerivAt (fun s => L (-(2 / 3 : ℝ) * s)) (L (-(2 / 3 : ℝ))) t :=
      L.hasFDerivAt.comp_hasDerivAt t hlin
    simpa using (hasDerivAt_const t C₀).fun_add hL
  rw [hev.deriv_eq, hd.deriv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L, E₀₀, Complex.real_smul]; norm_num

private theorem deriv_msdQ_breaking_gt_one {m t : ℝ} (ht : 1 < t) :
    deriv (msdQ m msdBreakingStiffness) t = 0 := by
  have hev : msdQ m msdBreakingStiffness =ᶠ[𝓝 t] fun _ =>
      !![(0 : ℂ), 0; 0, ((1 / m : ℝ) : ℂ)] := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : ¬ s < 0 := not_lt.mpr (zero_le_one.trans hs.le)
    have hs1 : ¬ s < 1 := not_lt.mpr hs.le
    simp [msdQ_apply, msdBreakingStiffness_apply, hs0, hs1]
  rw [hev.deriv_eq, deriv_const]

/-- Example 6.4: explicit computation of `ker Q(t)`, `ker (Q(t) A(t) + deriv Q(t))`, and
`ker C(t)` for the breaking-spring mass-spring-damper system, verifying the necessary kernel
inclusion of Theorem 6.3 (`eq:kernelInclusion`). -/
theorem msdBreaking_kernels {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    let sys := msdSystem m b msdBreakingStiffness msdBreakingStiffness_memLpLocReal
    let Q := msdQ m msdBreakingStiffness
    let e₀ : Fin 2 → ℂ := ![1, 0]
    (∀ t < 1, LinearMap.ker (Q t).mulVecLin = ⊥) ∧
    (∀ t < 1, t ≠ 0 → LinearMap.ker (Q t * sys.A t + deriv Q t).mulVecLin = ⊥) ∧
    (∀ t : ℝ, 1 < t → LinearMap.ker (Q t).mulVecLin = Submodule.span ℂ {e₀}) ∧
    (∀ t : ℝ, 1 < t →
      LinearMap.ker (Q t * sys.A t + deriv Q t).mulVecLin = Submodule.span ℂ {e₀}) ∧
    (∀ t : ℝ, LinearMap.ker (sys.C t).mulVecLin = Submodule.span ℂ {e₀}) := by
  intro sys Q e₀
  have h1mne : ((1 / m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hbm2ne : ((b / m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hk_ne : (msdBreakingStiffness t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (msdBreakingStiffness_pos_of_lt_one ht).ne'
    have h0 : (msdBreakingStiffness t : ℂ) * v 0 = 0 := by
      simpa [Q, msdQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have h1 : ((1 / m : ℝ) : ℂ) * v 1 = 0 := by
      simpa [Q, msdQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left hk_ne
    · exact (mul_eq_zero.mp h1).resolve_left h1mne
  · intro t ht1 ht0
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hderiv : deriv Q t = 0 := deriv_msdQ_breaking_neg hneg
      have h0 : ((1 / m : ℝ) : ℂ) * v 1 = 0 := by
        simpa [Q, sys, msdSystem_A, hderiv, msdQ_apply, msdA_apply, hneg,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using congrFun hv 0
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h0).resolve_left h1mne
      have h1 : -((1 / m : ℝ) : ℂ) * v 0 = 0 := by
        have h1' := congrFun hv 1
        simp only [Q, sys, msdSystem_A, hderiv, add_zero, msdQ_apply, msdA_apply,
          msdBreakingStiffness_apply, hneg, ↓reduceIte, hv1,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one,
          zero_mul, mul_zero, add_zero, zero_add, Pi.zero_apply] at h1'
        simpa [mul_neg] using h1'
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr h1mne)
      ext i; fin_cases i <;> simp [hv0, hv1]
    · have hderiv : deriv Q t = !![((-2 / 3 : ℝ) : ℂ), 0; 0, 0] :=
        deriv_msdQ_breaking_mid hpos ht1
      have hk_pos : 0 < msdBreakingStiffness t := msdBreakingStiffness_pos_of_lt_one ht1
      have h0 : ((-2 / 3 : ℝ) : ℂ) * v 0 +
          (msdBreakingStiffness t : ℂ) * ((1 / m : ℝ) : ℂ) * v 1 = 0 := by
        have h0' := congrFun hv 0
        simp only [Q, sys, msdSystem_A, hderiv, msdQ_apply, msdA_apply, Matrix.add_apply,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add, Pi.zero_apply] at h0'
        exact h0'
      have h1 : ((1 / m : ℝ) : ℂ) * -(msdBreakingStiffness t : ℂ) * v 0 +
          ((1 / m : ℝ) : ℂ) * -((b / m : ℝ) : ℂ) * v 1 = 0 := by
        have h1' := congrFun hv 1
        simp only [Q, sys, msdSystem_A, hderiv, msdQ_apply, msdA_apply, Matrix.add_apply,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, add_zero, zero_add, Pi.zero_apply] at h1'
        exact h1'
      have hcomb : (((msdBreakingStiffness t) ^ 2 / m ^ 2 +
          (2 / 3 : ℝ) * b / m ^ 2 : ℝ) : ℂ) * v 1 = 0 := by
        have hlin : ((msdBreakingStiffness t : ℂ) * ((1 / m : ℝ) : ℂ)) *
            (((-2 / 3 : ℝ) : ℂ) * v 0 +
              (msdBreakingStiffness t : ℂ) * ((1 / m : ℝ) : ℂ) * v 1) +
            (((-2 / 3 : ℝ) : ℂ)) *
            (((1 / m : ℝ) : ℂ) * -(msdBreakingStiffness t : ℂ) * v 0 +
              ((1 / m : ℝ) : ℂ) * -((b / m : ℝ) : ℂ) * v 1) = 0 := by
          rw [h0, h1]; ring
        convert hlin using 1
        push_cast
        ring
      have hcoeff_pos : 0 < (msdBreakingStiffness t) ^ 2 / m ^ 2 + (2 / 3 : ℝ) * b / m ^ 2 := by
        positivity
      have hv1 : v 1 = 0 :=
        (mul_eq_zero.mp hcomb).resolve_left (Complex.ofReal_ne_zero.mpr hcoeff_pos.ne')
      rw [hv1, mul_zero, add_zero] at h0
      have hv0 : v 0 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by norm_num))
      ext i; fin_cases i <;> simp [hv0, hv1]
  · intro t ht
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_span_e0_iff]
    have ht0 : ¬ t < 0 := not_lt.mpr (zero_le_one.trans ht.le)
    have ht1 : ¬ t < 1 := not_lt.mpr ht.le
    constructor
    · intro hv
      have h1 : ((1 / m : ℝ) : ℂ) * v 1 = 0 := by
        simpa [Q, msdQ_apply, ht0, ht1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrFun hv 1
      exact (mul_eq_zero.mp h1).resolve_left h1mne
    · intro hv1
      ext i; fin_cases i <;>
        simp [Q, msdQ_apply, ht0, ht1, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t ht
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_span_e0_iff]
    have hderiv : deriv Q t = 0 := deriv_msdQ_breaking_gt_one ht
    have ht0 : ¬ t < 0 := not_lt.mpr (zero_le_one.trans ht.le)
    have ht1 : ¬ t < 1 := not_lt.mpr ht.le
    constructor
    · intro hv
      have h1 : -((b / m ^ 2 : ℝ) : ℂ) * v 1 = 0 := by
        have h1' := congrFun hv 1
        simp only [Q, sys, msdSystem_A, hderiv, add_zero, msdQ_apply, msdA_apply,
          msdBreakingStiffness_apply, ht0, ht1, ↓reduceIte,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
          zero_mul, add_zero, zero_add, Pi.zero_apply] at h1'
        convert h1' using 1; push_cast; ring
      exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hbm2ne)
    · intro hv1
      ext i; fin_cases i <;>
        simp [Q, sys, msdSystem_A, hderiv, msdQ_apply, msdA_apply, ht0, ht1, hv1,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_span_e0_iff]
    constructor
    · intro hv
      have h0 : ((1 / m : ℝ) : ℂ) * v 1 = 0 := by
        simpa [sys, msdSystem_C, msdC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrFun hv 0
      exact (mul_eq_zero.mp h0).resolve_left h1mne
    · intro hv1
      ext i; fin_cases i
      simp [sys, msdSystem_C, msdC_def, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem msdBreaking_ac_of_lt_one {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) (ht₁ : t₁ < 1) :
    AbsolutelyContinuousOnInterval msdBreakingStiffness t₀ t₁ := by
  have hlip : LipschitzOnWith (2 / 3 : NNReal) msdBreakingStiffness (uIcc t₀ t₁) := by
    rw [uIcc_of_le hle]
    intro r hr s hs
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hr1 : r < 1 := hr.2.trans_lt ht₁
    have hs1 : s < 1 := hs.2.trans_lt ht₁
    simp only [Real.dist_eq, msdBreakingStiffness_apply, hr1, hs1, ↓reduceIte, NNReal.coe_div,
      NNReal.coe_ofNat]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (r - s), neg_abs_le (r - s)]
  exact hlip.absolutelyContinuousOnInterval

private theorem msdBreaking_deriv_nonpos_of_lt_one {t₀ t₁ : ℝ} (ht₁ : t₁ < 1) :
    ∀ᵐ t ∂volume, t ∈ Ioc t₀ t₁ → deriv msdBreakingStiffness t ≤ 0 := by
  have hneq0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
  filter_upwards [hneq0] with t ht0 ht
  have ht_lt1 : t < 1 := ht.2.trans_lt ht₁
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hev : msdBreakingStiffness =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      have hs' : s < 0 := Set.mem_Iio.mp hs
      simp [msdBreakingStiffness_apply, hs']
    rw [hev.deriv_eq, deriv_const]
  · have hev : msdBreakingStiffness =ᶠ[𝓝 t] fun s => 1 - (2 / 3 : ℝ) * s := by
      filter_upwards [Ioo_mem_nhds hpos ht_lt1] with s hs
      have hs0 : ¬ s < 0 := not_lt.mpr hs.1.le
      simp [msdBreakingStiffness_apply, hs0, hs.2]
    have hd : HasDerivAt (fun s : ℝ => 1 - (2 / 3 : ℝ) * s) (-(2 / 3 : ℝ)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (2 / 3 : ℝ))
    rw [hev.deriv_eq, hd.deriv]
    norm_num

private theorem msdBreaking_kinetic_ineq {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    {x : ℝ → Fin 2 → ℂ} {u y : ℝ → Fin 1 → ℂ}
    (hsol : IsStateInputOutputSol
      (msdSystem m b msdBreakingStiffness msdBreakingStiffness_memLpLocReal) x u y)
    {r t₁ : ℝ} (hr1 : r < 1) (ht₁ : 1 ≤ t₁) :
    (1 / (2 * m)) * Complex.normSq (x t₁ 1) - (1 / (2 * m)) * Complex.normSq (x r 1) ≤
      (∫ t in r..1, (-(msdBreakingStiffness t / m) * (star (x t 1) * x t 0).re)) +
        ∫ t in r..t₁, supplyRate u y t := by
  have hsol' := isStateInputOutputSol_iff.mp hsol
  have hrt₁ : r ≤ t₁ := hr1.le.trans ht₁
  have hx_ac : AbsolutelyContinuousOnInterval x r t₁ :=
    locallyAbsolutelyContinuousOn_iff.mp hsol'.1 hrt₁ (subset_univ _)
  have hp_ac : AbsolutelyContinuousOnInterval (fun t => x t 1) r t₁ := ac_coord hx_ac 1
  have hnsp_ac : AbsolutelyContinuousOnInterval (fun t => Complex.normSq (x t 1)) r t₁ :=
    ac_normSq hp_ac
  let K : ℝ → ℝ := fun t => (1 / (2 * m)) * Complex.normSq (x t 1)
  have hK_ac : AbsolutelyContinuousOnInterval K r t₁ := hnsp_ac.const_mul (1 / (2 * m))
  have hftc : ∫ t in r..t₁, deriv K t = K t₁ - K r := hK_ac.integral_deriv_eq_sub
  have hx_diff : ∀ᵐ t ∂volume, DifferentiableAt ℝ x t := by
    simpa [Measure.restrict_univ] using
      LocallyAbsolutelyContinuousOn.ae_differentiableAt isOpen_univ hsol'.1
  have hode : ∀ᵐ t ∂volume, deriv x t =
      msdA m b msdBreakingStiffness t *ᵥ x t + msdB *ᵥ u t := by
    simpa [Measure.restrict_univ] using hsol'.2.2.2.1
  have hout : ∀ᵐ t ∂volume, y t = msdC m *ᵥ x t := by
    simpa [Measure.restrict_univ] using hsol'.2.2.2.2
  let g : ℝ → ℝ := fun t => -(msdBreakingStiffness t / m) * (star (x t 1) * x t 0).re
  have hderiv_le : ∀ᵐ t ∂volume, deriv K t ≤ g t + supplyRate u y t := by
    filter_upwards [hx_diff, hode, hout] with t hxt hodet houtt
    have hpt : HasDerivAt (fun s => x s 1) (deriv x t 1) t :=
      hasDerivAt_coord hxt.hasDerivAt 1
    have hKt : HasDerivAt K ((1 / (2 * m)) * (2 * (star (x t 1) * deriv x t 1).re)) t :=
      (hasDerivAt_normSq hpt).const_mul (1 / (2 * m))
    rw [hKt.deriv]
    have hdp : deriv x t 1 =
        -(msdBreakingStiffness t : ℂ) * x t 0 - ((b / m : ℝ) : ℂ) * x t 1 + u t 0 := by
      have h1 := congrFun hodet 1
      simp only [msdA_apply, msdB_def, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul] at h1
      rw [h1]; ring
    have hy0 : y t 0 = ((1 / m : ℝ) : ℂ) * x t 1 := by
      have h0 := congrFun houtt 0
      simpa [msdC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hsup : supplyRate u y t = (1 / m) * (star (x t 1) * u t 0).re := by
      rw [supplyRate_apply, dotProduct, Fin.sum_univ_one, Pi.star_apply, hy0, star_mul',
        Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    have hterm : (star (x t 1) * deriv x t 1).re =
        -msdBreakingStiffness t * (star (x t 1) * x t 0).re -
          (b / m) * Complex.normSq (x t 1) + (star (x t 1) * u t 0).re := by
      rw [hdp]
      have hns : star (x t 1) * x t 1 = (Complex.normSq (x t 1) : ℂ) := by
        simpa [mul_comm] using Complex.mul_conj (x t 1)
      have hexp : star (x t 1) *
          (-(msdBreakingStiffness t : ℂ) * x t 0 - ((b / m : ℝ) : ℂ) * x t 1 + u t 0) =
          ((-msdBreakingStiffness t : ℝ) : ℂ) * (star (x t 1) * x t 0) -
            ((b / m : ℝ) : ℂ) * (Complex.normSq (x t 1) : ℂ) +
            star (x t 1) * u t 0 := by
        rw [← hns]; push_cast; ring
      rw [hexp, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.ofReal_re]
    have hdiss : 0 ≤ (b / m ^ 2) * Complex.normSq (x t 1) := by
      have : 0 ≤ b / m ^ 2 := by positivity
      exact mul_nonneg this (Complex.normSq_nonneg _)
    have heq : (1 / (2 * m)) * (2 * (star (x t 1) * deriv x t 1).re) =
        g t + supplyRate u y t - (b / m ^ 2) * Complex.normSq (x t 1) := by
      rw [hterm, hsup]
      dsimp only [g]
      have hmne : m ≠ 0 := hm.ne'
      field_simp [hmne]
      ring
    linarith
  have hg_int : ∀ a c : ℝ, IntervalIntegrable g volume a c := by
    intro a c
    have hx_cont : ContinuousOn x univ := hsol'.1.continuousOn isOpen_univ
    have hprod_cont : ContinuousOn (fun t => (star (x t 1) * x t 0).re) (uIcc a c) := by
      have h0 : ContinuousOn (fun t => x t 0) univ := (continuous_apply 0).comp_continuousOn hx_cont
      have h1 : ContinuousOn (fun t => x t 1) univ := (continuous_apply 1).comp_continuousOn hx_cont
      exact (Complex.continuous_re.comp_continuousOn
        ((continuous_star.comp_continuousOn h1).mul h0)).mono (subset_univ _)
    have hk_int : IntervalIntegrable (fun t => -(msdBreakingStiffness t / m)) volume a c :=
      ((memLpLocReal_one_intervalIntegrable isOpenInterval_univ
        msdBreakingStiffness_memLpLocReal trivial trivial).div_const m).neg
    exact hk_int.mul_continuousOn hprod_cont
  have hsup_int : IntervalIntegrable (supplyRate u y) volume r t₁ :=
    memLpLocReal_one_intervalIntegrable isOpenInterval_univ
      (memLpLocReal_supplyRate hsol'.2.1 hsol'.2.2.1) trivial trivial
  have hle_int : K t₁ - K r ≤ (∫ t in r..t₁, g t) + ∫ t in r..t₁, supplyRate u y t := by
    rw [← hftc, ← intervalIntegral.integral_add (hg_int r t₁) hsup_int]
    exact intervalIntegral.integral_mono_ae_restrict hrt₁ hK_ac.intervalIntegrable_deriv
      ((hg_int r t₁).add hsup_int) (ae_restrict_of_ae hderiv_le)
  have hg_tail : ∫ t in (1 : ℝ)..t₁, g t = 0 := by
    rw [intervalIntegral.integral_of_le ht₁]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht0 : ¬ t < 0 := not_lt.mpr (zero_le_one.trans ht.1.le)
    have ht1' : ¬ t < 1 := not_lt.mpr ht.1.le
    simp [g, msdBreakingStiffness_apply, ht0, ht1']
  have hg_split : ∫ t in r..t₁, g t = ∫ t in r..1, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int r 1) (hg_int 1 t₁),
      hg_tail, add_zero]
  rw [hg_split] at hle_int
  exact hle_int

/-- Example 6.4: the total energy `V_Q` with the breaking-spring stiffness `msdBreakingStiffness`
is a storage function for the mass-spring-damper system (for all `m > 0`, `b > 0`). -/
theorem msdBreaking_isStorageFunction {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    IsStorageFunction
      (msdSystem m b msdBreakingStiffness msdBreakingStiffness_memLpLocReal)
      (quadStorage (msdQ m msdBreakingStiffness)) := by
  rw [isStorageFunction_iff]
  refine ⟨fun t _ x => quadStorage_nonneg (msdQ_posSemidef hm (msdBreakingStiffness_nonneg t)) x,
    fun t _ => quadStorage_zero _ t, ?_⟩
  intro x u y hsol t₀ _ t₁ _ hle
  have hcase1 : ∀ a c : ℝ, a ≤ c → c < 1 →
      quadStorage (msdQ m msdBreakingStiffness) c (x c) -
        quadStorage (msdQ m msdBreakingStiffness) a (x a) ≤
        ∫ t in a..c, supplyRate u y t := by
    intro a c hac hc1
    rw [msd_energy_identity_on_Icc hm hsol hac (msdBreaking_ac_of_lt_one hac hc1)]
    have hnonpos : ∫ t in a..c,
        ((1 / 2 : ℝ) * deriv msdBreakingStiffness t * Complex.normSq (x t 0) -
          (b / m ^ 2) * Complex.normSq (x t 1)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hac]
      refine MeasureTheory.integral_nonpos_of_ae ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [msdBreaking_deriv_nonpos_of_lt_one (t₀ := a) hc1] with t ht htmem
      have hdt : deriv msdBreakingStiffness t ≤ 0 := ht htmem
      have h1 : (1 / 2 : ℝ) * deriv msdBreakingStiffness t * Complex.normSq (x t 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hdt)
          (Complex.normSq_nonneg _)
      have h2 : 0 ≤ (b / m ^ 2) * Complex.normSq (x t 1) := by
        have : 0 ≤ b / m ^ 2 := by positivity
        exact mul_nonneg this (Complex.normSq_nonneg _)
      change _ ≤ (0 : ℝ)
      linarith
    linarith
  by_cases ht₁ : t₁ < 1
  · exact hcase1 t₀ t₁ hle ht₁
  · push Not at ht₁
    by_cases ht₀ : 1 ≤ t₀
    · have hk_zero_ac : AbsolutelyContinuousOnInterval msdBreakingStiffness t₀ t₁ := by
        refine ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).congr
          fun t ht => ?_
        rw [uIcc_of_le hle] at ht
        have h1 : ¬ t < 1 := not_lt.mpr (ht₀.trans ht.1)
        have h0 : ¬ t < 0 := not_lt.mpr (zero_le_one.trans (ht₀.trans ht.1))
        simp [msdBreakingStiffness_apply, h0, h1]
      rw [msd_energy_identity_on_Icc hm hsol hle hk_zero_ac]
      have hnonpos : ∫ t in t₀..t₁,
          ((1 / 2 : ℝ) * deriv msdBreakingStiffness t * Complex.normSq (x t 0) -
            (b / m ^ 2) * Complex.normSq (x t 1)) ≤ 0 := by
        rw [intervalIntegral.integral_of_le hle]
        refine MeasureTheory.integral_nonpos_of_ae ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with t ht
        have ht_gt : 1 < t := ht₀.trans_lt ht.1
        have hev : msdBreakingStiffness =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht_gt] with s hs
          have h1 : ¬ s < 1 := not_lt.mpr hs.le
          have h0 : ¬ s < 0 := not_lt.mpr (zero_le_one.trans hs.le)
          simp [msdBreakingStiffness_apply, h0, h1]
        have hderiv0 : deriv msdBreakingStiffness t = 0 := by rw [hev.deriv_eq, deriv_const]
        have h2 : 0 ≤ (b / m ^ 2) * Complex.normSq (x t 1) := by
          have : 0 ≤ b / m ^ 2 := by positivity
          exact mul_nonneg this (Complex.normSq_nonneg _)
        change (1 / 2 : ℝ) * deriv msdBreakingStiffness t * Complex.normSq (x t 0) -
            (b / m ^ 2) * Complex.normSq (x t 1) ≤ 0
        rw [hderiv0]
        linarith
      linarith
    · push Not at ht₀
      have hsol' := isStateInputOutputSol_iff.mp hsol
      have hsup_int : ∀ a c : ℝ, IntervalIntegrable (supplyRate u y) volume a c := fun a c =>
        memLpLocReal_one_intervalIntegrable isOpenInterval_univ
          (memLpLocReal_supplyRate hsol'.2.1 hsol'.2.2.1) trivial trivial
      let g : ℝ → ℝ := fun t => -(msdBreakingStiffness t / m) * (star (x t 1) * x t 0).re
      have hg_int : IntervalIntegrable g volume t₀ 1 := by
        have hx_cont : ContinuousOn x univ := hsol'.1.continuousOn isOpen_univ
        have hprod_cont : ContinuousOn (fun t => (star (x t 1) * x t 0).re) (uIcc t₀ 1) := by
          have h0 : ContinuousOn (fun t => x t 0) univ :=
            (continuous_apply 0).comp_continuousOn hx_cont
          have h1 : ContinuousOn (fun t => x t 1) univ :=
            (continuous_apply 1).comp_continuousOn hx_cont
          exact (Complex.continuous_re.comp_continuousOn
            ((continuous_star.comp_continuousOn h1).mul h0)).mono (subset_univ _)
        exact ((memLpLocReal_one_intervalIntegrable isOpenInterval_univ
          msdBreakingStiffness_memLpLocReal trivial trivial).div_const m).neg.mul_continuousOn
          hprod_cont
      have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
          quadStorage (msdQ m msdBreakingStiffness) t₁ (x t₁) -
            quadStorage (msdQ m msdBreakingStiffness) t₀ (x t₀) ≤
            (∫ t in t₀..t₁, supplyRate u y t) + ∫ t in r..1, g t := by
        filter_upwards [Ioo_mem_nhdsLT ht₀] with r hr
        have hpart1 := hcase1 t₀ r hr.1.le hr.2
        have hpart2 := msdBreaking_kinetic_ineq hm hb hsol hr.2 ht₁
        have hk_t₁ : msdBreakingStiffness t₁ = 0 := by
          have h0 : ¬ t₁ < 0 := not_lt.mpr (zero_le_one.trans ht₁)
          have h1 : ¬ t₁ < 1 := not_lt.mpr ht₁
          simp [msdBreakingStiffness_apply, h0, h1]
        have hVt₁ : quadStorage (msdQ m msdBreakingStiffness) t₁ (x t₁) =
            (1 / (2 * m)) * Complex.normSq (x t₁ 1) := by
          rw [quadStorage_msdQ, hk_t₁]; ring
        have hVr : quadStorage (msdQ m msdBreakingStiffness) r (x r) =
            (1 / 2 : ℝ) * msdBreakingStiffness r * Complex.normSq (x r 0) +
              (1 / (2 * m)) * Complex.normSq (x r 1) := by
          rw [quadStorage_msdQ]; ring
        have hpot_nonneg : 0 ≤ (1 / 2 : ℝ) * msdBreakingStiffness r * Complex.normSq (x r 0) :=
          mul_nonneg (mul_nonneg (by norm_num) (msdBreakingStiffness_nonneg r))
            (Complex.normSq_nonneg _)
        have hsup_add : (∫ t in t₀..r, supplyRate u y t) + (∫ t in r..t₁, supplyRate u y t) =
            ∫ t in t₀..t₁, supplyRate u y t :=
          intervalIntegral.integral_add_adjacent_intervals (hsup_int t₀ r) (hsup_int r t₁)
        linarith
      have hlim : Tendsto (fun r => (∫ t in t₀..t₁, supplyRate u y t) + ∫ t in r..1, g t)
          (𝓝[<] (1 : ℝ)) (𝓝 (∫ t in t₀..t₁, supplyRate u y t)) := by
        have hcont_int : ContinuousOn (fun r => ∫ t in (1 : ℝ)..r, g t) (uIcc t₀ 1) :=
          intervalIntegral.continuousOn_primitive_interval' hg_int
            (by rw [uIcc_of_le ht₀.le]; exact right_mem_Icc.mpr ht₀.le)
        have hneg : ContinuousOn (fun r => ∫ t in r..1, g t) (uIcc t₀ 1) :=
          hcont_int.neg.congr fun r _ => by rw [Pi.neg_apply, intervalIntegral.integral_symm]
        have hmem : uIcc t₀ 1 ∈ 𝓝[<] (1 : ℝ) := by
          rw [uIcc_of_le ht₀.le]
          exact Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀) Ioo_subset_Icc_self
        have h1_mem : (1 : ℝ) ∈ uIcc t₀ 1 := by
          rw [uIcc_of_le ht₀.le]; exact right_mem_Icc.mpr ht₀.le
        have hg_tendsto : Tendsto (fun r => ∫ t in r..1, g t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa using (hneg 1 h1_mem).tendsto.mono_left
            (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
        simpa using tendsto_const_nhds.add hg_tendsto
      exact ge_of_tendsto hlim hev

/-- Example 6.4: the mass-spring-damper system with the breaking-spring stiffness is passive. -/
theorem msdBreaking_isPassive {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    IsPassive (msdSystem m b msdBreakingStiffness msdBreakingStiffness_memLpLocReal) :=
  isPassive_iff.mpr ⟨quadStorage (msdQ m msdBreakingStiffness), msdBreaking_isStorageFunction hm hb⟩

end Papers.arxiv_2412_16347
