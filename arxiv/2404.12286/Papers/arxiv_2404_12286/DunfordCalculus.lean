module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2404_12286.PolynomialConjugates

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2404_12286.Foundations
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Dunford Functional Calculus and CCR-Domain Nonexistence (Appendix A)

Formalization of Appendix A (lines 2338–2448) of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`,
`CAOT2.tex`):

- `dunfordOp`, `inner_dunfordOp`, `dunfordOp_eq_tsum`: Dunford integral and sesquilinear form
  (`\label{ses}`)
- `polyLogFn`, `polyLogCoeff`, `polyLogRadius`, `dunfordLogPoly`: holomorphic logarithm of a
  polynomial zero-free on the closed unit disc
- `exp_polyLogFn`, `hasDerivAt_polyLogFn`, `dunfordLogPoly_eq_tsum`, `dunfordOp_polyLogFn_indep`
- `isUnit_polyEvalL_of_no_roots`, `notMem_spectrum_polyEvalL_iff`
- `opComm_numberOp_dunfordLogPoly_leftShift`, `opComm_numberOp_dunfordLogPoly_rightShift`
- `lemma_A_1_general`, `lemma_A_1`, `lemma_A_1_conj`: Lemma A.1 (`\label{T5}`)
- `theorem_A_2`: Theorem A.2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Dunford Integral and Power-Series Representation -/

/-- Standard Dunford integral `(2πi)⁻¹ ∮_{|z|=r} h(z) (z 1 - A)⁻¹ dz` on `ℓ²(ℕ)`. -/
def dunfordOp (r : ℝ) (h : ℂ → ℂ) (A : ell2 →L[ℂ] ell2) : ell2 →L[ℂ] ell2 :=
  ((2 * Real.pi * Complex.I : ℂ)⁻¹) •
    ∮ z in C(0, r), h z • Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A)

private theorem norm_clm_pow_le (A : ell2 →L[ℂ] ell2) (m : ℕ) : ‖A ^ m‖ ≤ ‖A‖ ^ m := by
  cases m with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ m => exact norm_pow_le' A (Nat.succ_pos m)

private theorem resolvent_isUnit_hasSum {A : ell2 →L[ℂ] ell2} {z : ℂ} (hz : ‖A‖ < ‖z‖) :
    IsUnit (z • ContinuousLinearMap.id ℂ ell2 - A) ∧
      HasSum (fun m : ℕ ↦ (z⁻¹ ^ (m + 1)) • A ^ m)
        (Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg A).trans_lt hz).ne'
  have hlt : ‖z⁻¹ • A‖ < 1 := by
    rw [norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_lt_one ((norm_nonneg A).trans_lt hz)).mpr hz
  have hfac : z • ContinuousLinearMap.id ℂ ell2 - A = z • (1 - z⁻¹ • A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]; rfl
  have hu1 : IsUnit (1 - z⁻¹ • A) := isUnit_one_sub_of_norm_lt_one hlt
  have hu : IsUnit (z • ContinuousLinearMap.id ℂ ell2 - A) := by
    rw [hfac, show z • (1 - z⁻¹ • A) = (z • (1 : ell2 →L[ℂ] ell2)) * (1 - z⁻¹ • A) by
      rw [smul_mul_assoc, one_mul]]
    exact (IsUnit.mk0 z hz0 |>.map (algebraMap ℂ (ell2 →L[ℂ] ell2))).mul hu1
  have hinv : Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A) =
      z⁻¹ • Ring.inverse (1 - z⁻¹ • A) := by
    have hmul : (z • ContinuousLinearMap.id ℂ ell2 - A) *
        (z⁻¹ • Ring.inverse (1 - z⁻¹ • A)) = 1 := by
      rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, Ring.mul_inverse_cancel _ hu1]
    have hmul' := congrArg (Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A) * ·) hmul
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul, mul_one] at hmul'
    exact hmul'.symm
  refine ⟨hu, hinv ▸ ((hasSum_geom_series_inverse (z⁻¹ • A) hlt).const_smul z⁻¹).congr_fun
    fun m ↦ by rw [smul_pow, smul_smul, pow_succ']⟩

private theorem continuousOn_resolvent {A : ell2 →L[ℂ] ell2} {r : ℝ} (hr : ‖A‖ < r) :
    ContinuousOn (fun z : ℂ ↦ Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A))
      (sphere 0 r) := by
  have hrp : 0 < r := (norm_nonneg A).trans_lt hr
  have hsum : Summable (fun m : ℕ ↦ r⁻¹ * (‖A‖ / r) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hrp).mpr hr)).mul_left r⁻¹
  have hu : TendstoUniformlyOn
      (fun K (z : ℂ) ↦ ∑ m ∈ Finset.range K, (z⁻¹ ^ (m + 1)) • A ^ m)
      (fun z : ℂ ↦ Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A)) atTop (sphere (0 : ℂ) r) :=
    (tendstoUniformlyOn_tsum_nat hsum fun m (z : ℂ) hz ↦ by
      rw [norm_smul, norm_pow, norm_inv, mem_sphere_zero_iff_norm.mp hz, pow_succ', div_pow,
        inv_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (norm_clm_pow_le A m)
        (by positivity)).trans_eq (by rw [div_eq_inv_mul])) (by positivity)).congr_right
      fun (z : ℂ) hz ↦
        (resolvent_isUnit_hasSum (by simpa [mem_sphere_zero_iff_norm.mp hz] using hr)).2.tsum_eq
  exact hu.continuousOn (Eventually.of_forall fun K ↦
    continuousOn_finsetSum (f := fun m (z : ℂ) ↦ (z⁻¹ ^ (m + 1)) • A ^ m) (Finset.range K)
      fun m _ ↦ ((continuousOn_id.inv₀ fun (z : ℂ) hz ↦ norm_ne_zero_iff.mp (by
        dsimp; rw [mem_sphere_zero_iff_norm.mp hz]; exact hrp.ne')).pow _).smul
        continuousOn_const).frequently

/-- Sesquilinear form representation of `dunfordOp` matching eq. `\label{ses}`. -/
theorem inner_dunfordOp {r : ℝ} {h : ℂ → ℂ} {A : ell2 →L[ℂ] ell2}
    (hr : ‖A‖ < r) (hh : ContinuousOn h (sphere 0 r)) (φ ψ : ell2) :
    ⟪φ, dunfordOp r h A ψ⟫_ℂ =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, r), h z * ⟪φ, Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A) ψ⟫_ℂ := by
  have hint : CircleIntegrable
      (fun z ↦ h z • Ring.inverse (z • ContinuousLinearMap.id ℂ ell2 - A)) 0 r :=
    (hh.smul (continuousOn_resolvent hr)).circleIntegrable ((norm_nonneg A).trans hr.le)
  let L : (ell2 →L[ℂ] ell2) →L[ℂ] ℂ := (innerSL ℂ φ).comp (ContinuousLinearMap.apply ℂ ell2 ψ)
  change L (dunfordOp r h A) = _
  rw [dunfordOp, map_smul, ← L.circleIntegral_comp_comm hint]; simp [L, smul_eq_mul]

private theorem circleIntegral_tsum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 < r) {F : ℕ → ℂ → E} {f : ℂ → E} {M : ℕ → ℝ}
    (hcont : ∀ k, ContinuousOn (F k) (sphere 0 r))
    (hbound : ∀ k, ∀ z ∈ sphere (0 : ℂ) r, ‖F k z‖ ≤ M k)
    (hM : Summable M) (hsum : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun k ↦ F k z) (f z)) :
    HasSum (fun k ↦ ∮ z in C(0, r), F k z) (∮ z in C(0, r), f z) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ r * M k) (fun k ↦ ?_) (fun k ↦ ?_) (Eventually.of_forall fun _ _ ↦ hM.mul_left r)
    intervalIntegrable_const (Eventually.of_forall fun θ _ ↦
      (hsum _ (circleMap_mem_sphere 0 hr.le θ)).const_smul _)
  · have hFc : Continuous (fun θ : ℝ ↦ F k (circleMap 0 r θ)) :=
      continuousOn_univ.mp ((hcont k).comp (continuous_circleMap 0 r).continuousOn
        fun θ _ ↦ circleMap_mem_sphere 0 hr.le θ)
    have hd : Continuous (fun θ : ℝ ↦ deriv (circleMap 0 r) θ) := by
      simp only [deriv_circleMap]; fun_prop
    exact (hd.smul hFc).aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ ↦ ?_
    rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hr, Complex.norm_I,
      mul_one]
    exact mul_le_mul_of_nonneg_left (hbound k _ (circleMap_mem_sphere 0 hr.le θ)) hr.le

/-- Power-series evaluation of `dunfordOp`: `dunfordOp r h A = ∑' k, c_k • A^k`. -/
theorem dunfordOp_eq_tsum {r : ℝ} {h : ℂ → ℂ} {c : ℕ → ℂ} {A : ell2 →L[ℂ] ell2}
    (hA : ‖A‖ < r) (hc : Summable (fun k : ℕ ↦ ‖c k‖ * r ^ k))
    (hh : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun k : ℕ ↦ c k * z ^ k) (h z)) :
    dunfordOp r h A = ∑' k : ℕ, c k • A ^ k := by
  have hr : 0 < r := (norm_nonneg A).trans_lt hA
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hh_cont : ContinuousOn h (sphere 0 r) :=
    ((tendstoUniformlyOn_tsum_nat hc fun k (z : ℂ) hz ↦ by
      rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz]).congr_right fun z hz ↦
        (hh z hz).tsum_eq).continuousOn (Eventually.of_forall fun K ↦
      continuousOn_finsetSum (f := fun k (z : ℂ) ↦ c k * z ^ k) (Finset.range K) fun k _ ↦
        (continuous_const.mul (continuous_pow k)).continuousOn).frequently
  let M : ℝ := ∑' k : ℕ, ‖c k‖ * r ^ k
  have hMle : ∀ z ∈ sphere (0 : ℂ) r, ‖h z‖ ≤ M := fun z hz ↦ by
    rw [← (hh z hz).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hc.congr fun k ↦ by
      rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz])).trans_eq (tsum_congr fun k ↦ by
      rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz])
  have hinv_cont : ∀ m : ℕ, ContinuousOn (fun z : ℂ ↦ z⁻¹ ^ (m + 1)) (sphere 0 r) := fun m ↦
    (continuousOn_id.inv₀ fun (z : ℂ) hz ↦
      norm_ne_zero_iff.mp (by dsimp; rw [mem_sphere_zero_iff_norm.mp hz]; exact hr.ne')).pow _
  have hsum1 := circleIntegral_tsum_eq hr
    (F := fun m z ↦ (h z * z⁻¹ ^ (m + 1)) • A ^ m) (M := fun m ↦ (M * r⁻¹) * (‖A‖ / r) ^ m)
    (fun m ↦ (hh_cont.mul (hinv_cont m)).smul continuousOn_const)
    (fun m z hz ↦ by
      rw [norm_smul, norm_mul, norm_pow, norm_inv, mem_sphere_zero_iff_norm.mp hz]
      calc ‖h z‖ * r⁻¹ ^ (m + 1) * ‖A ^ m‖
          ≤ M * r⁻¹ ^ (m + 1) * ‖A‖ ^ m := by
            gcongr
            · exact hMle z hz
            · exact norm_clm_pow_le A m
        _ = M * r⁻¹ * (‖A‖ / r) ^ m := by rw [pow_succ', div_pow, inv_pow]; field_simp [hr.ne'])
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hA)).mul_left _)
    (fun z hz ↦ by
      have hz' : ‖A‖ < ‖z‖ := by simpa [mem_sphere_zero_iff_norm.mp hz] using hA
      simpa only [smul_smul] using (resolvent_isUnit_hasSum hz').2.const_smul (h z))
  have hcoeff : ∀ m : ℕ, ∮ z in C(0, r), h z * z⁻¹ ^ (m + 1) = (2 * Real.pi * Complex.I) * c m := by
    intro m
    have hsum2 := circleIntegral_tsum_eq hr
      (F := fun k z ↦ (c k * z ^ k) * z⁻¹ ^ (m + 1)) (M := fun k ↦ ‖c k‖ * r ^ k * r⁻¹ ^ (m + 1))
      (fun k ↦ ((continuous_const.mul (continuous_pow k)).continuousOn).mul (hinv_cont m))
      (fun k z hz ↦ by rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
        mem_sphere_zero_iff_norm.mp hz])
      (hc.mul_right _) (fun z hz ↦ (hh z hz).mul_right (z⁻¹ ^ (m + 1)))
    have hterm : ∀ k : ℕ, ∮ z in C(0, r), (c k * z ^ k) * z⁻¹ ^ (m + 1) =
        if k = m then (2 * Real.pi * Complex.I) * c m else 0 := fun k ↦ by
      have hrew : ∀ z ∈ sphere (0 : ℂ) r,
          (c k * z ^ k) * z⁻¹ ^ (m + 1) = c k * (z - 0) ^ ((k : ℤ) - (m : ℤ) - 1) := fun z hz ↦ by
        have hz0 : z ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr.ne')
        rw [sub_zero, sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hz0, zpow_add₀ hz0, zpow_natCast,
          zpow_neg, zpow_natCast, zpow_neg_one, inv_pow, pow_succ]; ring
      rw [circleIntegral.integral_congr hr.le hrew, circleIntegral.integral_const_mul]
      split_ifs with hkm
      · subst hkm
        have h1 : ∮ z in C(0, r), (z - 0) ^ ((k : ℤ) - (k : ℤ) - 1) = 2 * Real.pi * Complex.I := by
          simpa using circleIntegral.integral_sub_inv_of_mem_ball
            (c := (0 : ℂ)) (w := 0) (by simp [hr])
        rw [h1, mul_comm]
      · rw [circleIntegral.integral_sub_zpow_of_ne (by omega : (k : ℤ) - (m : ℤ) - 1 ≠ -1),
          mul_zero]
    rw [← hsum2.tsum_eq]; simp_rw [hterm, tsum_ite_eq]
  exact ((hsum1.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).congr_fun fun m ↦ by
    rw [circleIntegral.integral_smul_const, hcoeff m, smul_smul, ← mul_assoc,
      inv_mul_cancel₀ h2pi, one_mul]).tsum_eq.symm

/-! ### 2. Holomorphic Polynomial Logarithm and Spectral Characterization -/

/-- Holomorphic logarithm `log(p(0)) + ∑_{α ∈ roots p} log(1 - z / α)` of a polynomial `p`. -/
def polyLogFn (p : Polynomial ℂ) (z : ℂ) : ℂ :=
  Complex.log (p.eval 0) + (p.roots.map (fun α ↦ Complex.log (1 - z / α))).sum

/-- Taylor coefficients of `polyLogFn p` at `0`. -/
def polyLogCoeff (p : Polynomial ℂ) : ℕ → ℂ
  | 0 => Complex.log (p.eval 0)
  | k + 1 => -(((k + 1 : ℕ) : ℂ)⁻¹) * (p.roots.map (fun α ↦ (α⁻¹) ^ (k + 1))).sum

/-- Canonical contour radius `r > 1` strictly inside the zero-free disc of `p`. -/
def polyLogRadius (p : Polynomial ℂ) : ℝ :=
  if h : p.roots.toFinset.Nonempty then (1 + p.roots.toFinset.inf' h (fun α ↦ ‖α‖)) / 2 else 2

/-- Holomorphic polynomial logarithm `log p(A)` defined via the Dunford integral `dunfordOp`. -/
def dunfordLogPoly (p : Polynomial ℂ) (A : ell2 →L[ℂ] ell2) : ell2 →L[ℂ] ell2 :=
  dunfordOp (polyLogRadius p) (polyLogFn p) A

private theorem hasSum_multiset_map {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Multiset ℂ} {F : ℂ → ℕ → E} {L : ℂ → E}
    (h : ∀ α ∈ s, HasSum (F α) (L α)) :
    HasSum (fun k ↦ (s.map (fun α ↦ F α k)).sum) ((s.map L).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simpa using (h α (Multiset.mem_cons_self _ _)).add
      (ih fun β hβ ↦ h β (Multiset.mem_cons_of_mem hβ))

private theorem poly_eval_zero_free_roots {p : Polynomial ℂ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) : p ≠ 0 ∧ ∀ α ∈ p.roots, 1 < ‖α‖ := by
  have hpne : p ≠ 0 := fun h0 ↦ hp 0 (by simp) (by simp [h0])
  exact ⟨hpne, fun α hα ↦ by
    by_contra hle; push Not at hle; exact hp α hle ((Polynomial.mem_roots hpne).mp hα)⟩

private theorem polyLogRadius_bounds {p : Polynomial ℂ} (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) :
    1 < polyLogRadius p ∧ ∀ α ∈ p.roots, polyLogRadius p < ‖α‖ := by
  obtain ⟨_, hroot⟩ := poly_eval_zero_free_roots hp
  unfold polyLogRadius; split_ifs with hne
  · have h1 : 1 < p.roots.toFinset.inf' hne (fun α ↦ ‖α‖) :=
      (Finset.lt_inf'_iff hne).mpr fun α hα ↦ hroot α (Multiset.mem_toFinset.mp hα)
    exact ⟨by linarith, fun α hα ↦ by
      linarith [Finset.inf'_le (f := fun β : ℂ ↦ ‖β‖) (Multiset.mem_toFinset.mpr hα)]⟩
  · exact ⟨by norm_num, fun α hα ↦ False.elim (hne ⟨α, Multiset.mem_toFinset.mpr hα⟩)⟩

private theorem splits_complex (f : Polynomial ℂ) : f.Splits := by
  simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) f

theorem exp_polyLogFn {p : Polynomial ℂ} (hp0 : p.eval 0 ≠ 0) {z : ℂ} (hz : p.eval z ≠ 0) :
    Complex.exp (polyLogFn p z) = p.eval z := by
  have hpne : p ≠ 0 := fun h0 ↦ hp0 (by simp [h0])
  have hsp := splits_complex p
  have hroot0 : ∀ α ∈ p.roots, α ≠ 0 := fun α hα h0 ↦ by
    rw [h0] at hα; exact hp0 ((Polynomial.mem_roots hpne).mp hα)
  have h1m : ∀ α ∈ p.roots, 1 - z / α ≠ 0 := fun α hα h0 ↦ by
    have hza : z = α := by
      have := (eq_div_iff (hroot0 α hα)).mp (sub_eq_zero.mp h0); simpa using this.symm
    exact hz (hza ▸ (Polynomial.mem_roots hpne).mp hα)
  have hprod : p.eval z = p.eval 0 * (p.roots.map (fun α ↦ 1 - z / α)).prod := by
    have hev : ∀ w : ℂ, p.eval w = p.leadingCoeff * (p.roots.map (fun α ↦ w - α)).prod := fun w ↦ by
      conv_lhs => rw [hsp.eq_prod_roots]
      simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      congr 2; exact Multiset.map_congr rfl fun α _ ↦ by simp
    rw [hev z, hev 0, mul_assoc, ← Multiset.prod_map_mul]
    congr 2; exact Multiset.map_congr rfl fun α hα ↦ by
      have := hroot0 α hα; field_simp [this]; ring
  rw [polyLogFn, Complex.exp_add, Complex.exp_log hp0, Complex.exp_multiset_sum, Multiset.map_map,
    hprod]
  exact congrArg (p.eval 0 * ·) (congrArg Multiset.prod
    (Multiset.map_congr rfl fun α hα ↦ Complex.exp_log (h1m α hα)))

theorem hasDerivAt_polyLogFn {p : Polynomial ℂ} (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0)
    {z : ℂ} (hz : ∀ α ∈ p.roots, ‖z‖ < ‖α‖) :
    HasDerivAt (polyLogFn p) (p.derivative.eval z / p.eval z) z := by
  obtain ⟨hpne, _⟩ := poly_eval_zero_free_roots hp
  have hsp := splits_complex p
  have hder_sum : HasDerivAt (polyLogFn p) ((p.roots.map (fun α ↦ (z - α)⁻¹)).sum) z := by
    have hms : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖z‖ < ‖α‖) →
        HasDerivAt (fun w ↦ (s.map (fun α ↦ Complex.log (1 - w / α))).sum)
          ((s.map (fun α ↦ (z - α)⁻¹)).sum) z := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simpa using hasDerivAt_const z (0 : ℂ)
      | cons α s ih =>
        have hlt := hs α (Multiset.mem_cons_self _ _)
        have hα0 : α ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg z).trans_lt hlt).ne'
        have hslit : 1 - z / α ∈ Complex.slitPlane := by
          rw [sub_eq_add_neg]; exact Complex.mem_slitPlane_of_norm_lt_one (by
            rw [norm_neg, norm_div]; exact (div_lt_one ((norm_nonneg z).trans_lt hlt)).mpr hlt)
        have h1 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w / α)) ((z - α)⁻¹) z := by
          have hd := (Complex.hasDerivAt_log hslit).comp z
            ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const α))
          refine hd.congr_deriv (eq_inv_of_mul_eq_one_left ?_)
          have h1m : 1 - z / α ≠ 0 := Complex.slitPlane_ne_zero hslit
          have haz : α - z ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hlt; exact lt_irrefl _ hlt
          field_simp [hα0, h1m, haz]; ring
        simp_rw [Multiset.map_cons, Multiset.sum_cons]
        exact h1.fun_add (ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ))
    exact ((hasDerivAt_const z (Complex.log (p.eval 0))).fun_add (hms p.roots hz)).congr_deriv
      (zero_add _)
  have hne : p.eval z ≠ 0 := fun h0 ↦ by linarith [hz z ((Polynomial.mem_roots hpne).mpr h0)]
  have hlogder : p.derivative.eval z = (p.roots.map (fun α ↦ (z - α)⁻¹)).sum * p.eval z := by
    have hms : ∀ s : Multiset ℂ, (∀ α ∈ s, z - α ≠ 0) →
        ((s.map (fun α ↦ X - C α)).prod).derivative.eval z =
          (s.map (fun α ↦ (z - α)⁻¹)).sum * ((s.map (fun α ↦ X - C α)).prod).eval z := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons α s ih =>
        have hα := hs α (Multiset.mem_cons_self _ _)
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
          derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
          eval_sub, eval_X, eval_C]
        rw [ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)]; field_simp [hα]
    conv_lhs => rw [hsp.eq_prod_roots, derivative_C_mul, eval_mul, eval_C]
    conv_rhs => rhs; rw [hsp.eq_prod_roots, eval_mul, eval_C]
    rw [hms p.roots fun α hα h0 ↦ by have := hz α hα; rw [sub_eq_zero.mp h0] at this; linarith]
    ring
  rwa [hlogder, mul_div_cancel_right₀ _ hne]

private theorem polyLogFn_hasSum {p : Polynomial ℂ} (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ α ∈ p.roots, r < ‖α‖) :
    Summable (fun k : ℕ ↦ ‖polyLogCoeff p k‖ * r ^ k) ∧
      ∀ z : ℂ, ‖z‖ ≤ r → HasSum (fun k : ℕ ↦ polyLogCoeff p k * z ^ k) (polyLogFn p z) := by
  obtain ⟨_, hroot⟩ := poly_eval_zero_free_roots hp
  have hms_sum : Summable (fun k : ℕ ↦ (p.roots.map (fun α ↦ (r / ‖α‖) ^ (k + 1))).sum) :=
    (hasSum_multiset_map (L := fun α ↦ ∑' k : ℕ, (r / ‖α‖) ^ (k + 1)) fun α hα ↦
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity)
        ((div_lt_one (by linarith [hroot α hα])).mpr (hr α hα)))).hasSum).summable
  refine ⟨(summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      hms_sum), fun z hz ↦ ?_⟩
  · simp only [polyLogCoeff, norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
    have hle : ∀ s : Multiset ℂ, ‖(s.map (fun α ↦ (α⁻¹) ^ (k + 1))).sum‖ * r ^ (k + 1) ≤
        (s.map (fun α ↦ (r / ‖α‖) ^ (k + 1))).sum := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons α s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr0 _)).trans
          (by rw [add_mul, norm_pow, norm_inv, div_pow, inv_pow, ← div_eq_inv_mul]
              exact add_le_add le_rfl ih)
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans
      (by simpa using hle p.roots)
  · refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, polyLogCoeff, pow_zero, mul_one, polyLogFn,
      add_sub_cancel_left]
    refine (hasSum_multiset_map
        (F := fun α k ↦ -(((k + 1 : ℕ) : ℂ)⁻¹) * (α⁻¹) ^ (k + 1) * z ^ (k + 1))
        fun α hα ↦ ?_).congr_fun fun k ↦ by
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_right]
    have hlt : ‖z / α‖ < 1 := by
      rw [norm_div]; exact (div_lt_one (hr0.trans_lt (hr α hα))).mpr (hz.trans_lt (hr α hα))
    have ht := (Complex.hasSum_taylorSeries_neg_log' hlt).neg; rw [neg_neg] at ht
    exact ht.congr_fun fun k ↦ by rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; push_cast; ring

theorem dunfordLogPoly_eq_tsum {p : Polynomial ℂ} (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0)
    {A : ell2 →L[ℂ] ell2} (hA : ‖A‖ ≤ 1) :
    dunfordLogPoly p A = ∑' k : ℕ, polyLogCoeff p k • A ^ k := by
  obtain ⟨hr1, hrr⟩ := polyLogRadius_bounds hp
  obtain ⟨hc, hh⟩ := polyLogFn_hasSum hp (by linarith) hrr
  exact dunfordOp_eq_tsum (hA.trans_lt hr1) hc fun z hz ↦ hh z (mem_sphere_zero_iff_norm.mp hz).le

theorem dunfordOp_polyLogFn_indep {p : Polynomial ℂ} (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0)
    {A : ell2 →L[ℂ] ell2} (hA : ‖A‖ ≤ 1) {r : ℝ} (hAr : ‖A‖ < r)
    (hr : ∀ α ∈ p.roots, r < ‖α‖) :
    dunfordOp r (polyLogFn p) A = dunfordLogPoly p A := by
  obtain ⟨hc, hh⟩ := polyLogFn_hasSum hp ((norm_nonneg A).trans hAr.le) hr
  rw [dunfordOp_eq_tsum hAr hc fun z hz ↦ hh z (mem_sphere_zero_iff_norm.mp hz).le,
    dunfordLogPoly_eq_tsum hp hA]

private theorem aeval_isUnit_and_logDeriv_tsum {p : Polynomial ℂ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) {A : ell2 →L[ℂ] ell2} (hA : ‖A‖ ≤ 1) :
    IsUnit (Polynomial.aeval A p) ∧
      HasSum (fun k : ℕ ↦ ((k : ℂ) * polyLogCoeff p k) • A ^ k)
        (A * Polynomial.aeval A p.derivative * Ring.inverse (Polynomial.aeval A p)) := by
  obtain ⟨hpne, hroot⟩ := poly_eval_zero_free_roots hp
  have hsp := splits_complex p
  have hfac : ∀ α ∈ p.roots, IsUnit (A - α • ContinuousLinearMap.id ℂ ell2) ∧
      HasSum (fun m : ℕ ↦ (-((α⁻¹) ^ (m + 1))) • A ^ (m + 1))
        (A * Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2)) := fun α hα ↦ by
    obtain ⟨hu, hs⟩ := resolvent_isUnit_hasSum (hA.trans_lt (hroot α hα))
    have hneg : A - α • ContinuousLinearMap.id ℂ ell2 = -(α • ContinuousLinearMap.id ℂ ell2 - A) :=
      by abel
    have hinv : Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2) =
        -Ring.inverse (α • ContinuousLinearMap.id ℂ ell2 - A) := by
      have hmul : (A - α • ContinuousLinearMap.id ℂ ell2) *
          (-Ring.inverse (α • ContinuousLinearMap.id ℂ ell2 - A)) = 1 := by
        rw [hneg, show -(α • ContinuousLinearMap.id ℂ ell2 - A) *
            (-Ring.inverse (α • ContinuousLinearMap.id ℂ ell2 - A)) =
            (α • ContinuousLinearMap.id ℂ ell2 - A) *
              Ring.inverse (α • ContinuousLinearMap.id ℂ ell2 - A) by
          ext x n
          simp only [mul_apply_eq_comp, neg_apply, sub_apply, smul_apply,
            ContinuousLinearMap.id_apply, map_neg, lp.coeFn_neg, lp.coeFn_sub, lp.coeFn_smul,
            Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring, Ring.mul_inverse_cancel _ hu]
      have hmul' := congrArg (Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2) * ·) hmul
      rw [← mul_assoc, Ring.inverse_mul_cancel _ (hneg ▸ hu.neg), one_mul, mul_one] at hmul'
      exact hmul'.symm
    exact ⟨hneg ▸ hu.neg, by
      rw [hinv, show A * (-Ring.inverse (α • ContinuousLinearMap.id ℂ ell2 - A)) =
          -(A * Ring.inverse (α • ContinuousLinearMap.id ℂ ell2 - A)) by
        ext x; simp [mul_apply_eq_comp]]
      exact (hs.mul_left A).neg.congr_fun fun m ↦ by
        rw [mul_smul_comm, ← pow_succ']; ext x; simp⟩
  have hunit_ms : ∀ s : Multiset ℂ, (∀ α ∈ s, IsUnit (A - α • ContinuousLinearMap.id ℂ ell2)) →
      IsUnit (Polynomial.aeval A (s.map (fun α ↦ X - C α)).prod) ∧
        Polynomial.aeval A (s.map (fun α ↦ X - C α)).prod.derivative =
          (s.map (fun α ↦ Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2))).sum *
            Polynomial.aeval A (s.map (fun α ↦ X - C α)).prod := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      have hα := hs α (Multiset.mem_cons_self _ _)
      obtain ⟨hus, hds⟩ := ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)
      have hevα : Polynomial.aeval A (X - C α) = A - α • ContinuousLinearMap.id ℂ ell2 := by
        simp [Algebra.algebraMap_eq_smul_one]; rfl
      refine ⟨by rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hevα]; exact hα.mul hus, ?_⟩
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
        derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, map_add, map_mul, hevα, hds]
      have hcomm : (A - α • ContinuousLinearMap.id ℂ ell2) *
          (s.map (fun β ↦ Ring.inverse (A - β • ContinuousLinearMap.id ℂ ell2))).sum =
          (s.map (fun β ↦ Ring.inverse (A - β • ContinuousLinearMap.id ℂ ell2))).sum *
            (A - α • ContinuousLinearMap.id ℂ ell2) := by
        clear hus hds ih hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons β s ihs =>
          simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, add_mul, ihs]; congr 1
          by_cases hβ : IsUnit (A - β • ContinuousLinearMap.id ℂ ell2)
          · obtain ⟨u, hu⟩ := hβ
            have hc : Commute (A - α • ContinuousLinearMap.id ℂ ell2) (u : ell2 →L[ℂ] ell2) := by
              rw [hu]
              have h := congrArg (Polynomial.aeval A) (mul_comm (X - C α) (X - C β))
              simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h
              exact h
            rw [← hu, Ring.inverse_unit]; exact hc.units_inv_right
          · rw [Ring.inverse_non_unit _ hβ, mul_zero, zero_mul]
      rw [add_mul, ← mul_assoc, ← mul_assoc, hcomm, Ring.inverse_mul_cancel _ hα, one_mul,
        mul_assoc]
  obtain ⟨hu_ms, hd_ms⟩ := hunit_ms p.roots fun α hα ↦ (hfac α hα).1
  have hu_p : IsUnit (Polynomial.aeval A p) := by
    rw [hsp.eq_prod_roots, map_mul, aeval_C]
    exact (IsUnit.mk0 p.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hpne) |>.map
      (algebraMap ℂ (ell2 →L[ℂ] ell2))).mul hu_ms
  have hlogder : Polynomial.aeval A p.derivative * Ring.inverse (Polynomial.aeval A p) =
      (p.roots.map (fun α ↦ Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2))).sum := by
    have h1 : Polynomial.aeval A p.derivative =
        (p.roots.map (fun α ↦ Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2))).sum *
          Polynomial.aeval A p := by
      conv_lhs => rw [hsp.eq_prod_roots, derivative_C_mul, aeval_C_mul, hd_ms]
      conv_rhs => rhs; rw [hsp.eq_prod_roots, aeval_C_mul]
      rw [mul_smul_comm]
    rw [h1, mul_assoc, Ring.mul_inverse_cancel _ hu_p, mul_one]
  refine ⟨hu_p, (hasSum_nat_add_iff' 1).mp ?_⟩
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_assoc, hlogder]
  rw [show (0 : ℂ) • A ^ 0 = 0 by ext x; simp, sub_zero]
  have hmul_ms : A * (p.roots.map
        (fun α ↦ Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2))).sum =
      (p.roots.map (fun α ↦ A * Ring.inverse (A - α • ContinuousLinearMap.id ℂ ell2))).sum := by
    clear hfac hu_ms hd_ms hu_p hlogder
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons α s ih => simp [mul_add, ih]
  rw [hmul_ms]
  refine (hasSum_multiset_map fun α hα ↦ (hfac α hα).2).congr_fun fun m ↦ ?_
  have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [show (p.roots.map (fun α ↦ (-((α⁻¹) ^ (m + 1))) • A ^ (m + 1))).sum =
      (-((p.roots.map (fun α ↦ (α⁻¹) ^ (m + 1))).sum)) • A ^ (m + 1) by
    clear hm0; induction p.roots using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero, Multiset.sum_zero, neg_zero]; ext x; simp
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons]
      ext x n
      simp only [add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring]
  congr 1; simp only [polyLogCoeff]; field_simp [hm0]

theorem isUnit_polyEvalL_of_no_roots {p : Polynomial ℂ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) : IsUnit (polyEvalL p) :=
  (aeval_isUnit_and_logDeriv_tsum hp norm_leftShift_le).1

/-- Spectral characterization `0 ∉ σ(p(L)) ↔ ∀ z, ‖z‖ ≤ 1 → p(z) ≠ 0`. -/
theorem notMem_spectrum_polyEvalL_iff (p : Polynomial ℂ) :
    (0 : ℂ) ∉ spectrum ℂ (polyEvalL p) ↔ ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0 := by
  rw [spectrum.zero_notMem_iff]
  refine ⟨fun hu z hz hpz ↦ ?_, isUnit_polyEvalL_of_no_roots⟩
  let B := Ring.inverse (polyEvalL p)
  have hBp : B * polyEvalL p = 1 := Ring.inverse_mul_cancel _ hu
  have hge : ∀ k : ℕ, 1 ≤ ‖B‖ * ‖p.eval ((((1 - ((k + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * z))‖ := fun k ↦ by
    set w : ℂ := ((1 - ((k + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * z
    have hr_nn : 0 ≤ 1 - ((k + 2 : ℕ) : ℝ)⁻¹ := by
      have : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos (k + 1))
      linarith
    have hw : ‖w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn]
      exact (mul_le_of_le_one_right hr_nn hz).trans_lt
        (by linarith [show (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹ by positivity])
    have hvsum : Summable (fun n : ℕ ↦ ‖w ^ n‖ ^ 2) :=
      (summable_geometric_of_lt_one (sq_nonneg ‖w‖) (by nlinarith [norm_nonneg w])).congr fun n ↦ by
        rw [norm_pow, ← pow_mul, mul_comm 2 n, pow_mul]
    let v : ell2 := mkEll2 (fun n ↦ w ^ n) hvsum
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg (fun u : ell2 ↦ u 0) h0; simp [v] at this
    have heig : ∀ q : Polynomial ℂ, polyEvalL q v = q.eval w • v := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add f g hf hg =>
        simp only [polyEvalL_def, map_add, add_apply, eval_add, add_smul] at hf hg ⊢; rw [hf, hg]
      | monomial j c =>
        ext n; rw [polyEvalL_def, aeval_monomial_eq, smul_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, leftShift_pow_apply, eval_monomial, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, mkEll2_apply, mkEll2_apply, pow_add]; ring
    have hnorm : ‖v‖ ≤ ‖B‖ * ‖p.eval w‖ * ‖v‖ := by
      have h1 : v = B (polyEvalL p v) := by rw [← mul_apply_eq_comp, hBp]; rfl
      calc ‖v‖ = ‖B (p.eval w • v)‖ := by rw [← heig p, ← h1]
        _ ≤ ‖B‖ * ‖p.eval w • v‖ := B.le_opNorm _
        _ = ‖B‖ * ‖p.eval w‖ * ‖v‖ := by rw [norm_smul, mul_assoc]
    nlinarith
  have hw_lim : Tendsto (fun k : ℕ ↦ (((1 - ((k + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * z)) atTop (𝓝 z) := by
    have h0 := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa [Function.comp_def] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const z)
  have h1le : 1 ≤ ‖B‖ * ‖p.eval z‖ :=
    ge_of_tendsto' (((continuous_const (y := ‖B‖)).mul p.continuous.norm).continuousAt.tendsto.comp
      hw_lim) hge
  rw [hpz, norm_zero, mul_zero] at h1le; linarith

/-! ### 3. Commutator Formulas, Lemma A.1, and Theorem A.2 -/

private theorem opComm_clm_apply {B : ell2 →L[ℂ] ell2} {φ : ell2}
    (hφ : φ ∈ (opComm numberOp (B.toLinearMap.toPMap ⊤)).domain) :
    opComm numberOp (B.toLinearMap.toPMap ⊤) ⟨φ, hφ⟩ =
      numberOp ⟨B φ, (mem_opComm_domain_iff.mp hφ).1.2⟩ -
        B (numberOp ⟨φ, (mem_opComm_domain_iff.mp hφ).2.1⟩) := rfl

private theorem numberOp_dunfordLogPoly_comm_aux {p : Polynomial ℂ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) {A : ell2 →L[ℂ] ell2} (hA : ‖A‖ ≤ 1)
    {s : ℂ} (hcomm : ∀ (k : ℕ) (φ : ell2) (hφ : φ ∈ numberOp.domain) (n : ℕ),
      (n : ℂ) * (A ^ k) φ n = (A ^ k) (numberOp ⟨φ, hφ⟩) n + s * (k : ℂ) * (A ^ k) φ n)
    {φ : ell2} (hφ : φ ∈ numberOp.domain) :
    ∃ hmem : dunfordLogPoly p A φ ∈ numberOp.domain,
      numberOp ⟨dunfordLogPoly p A φ, hmem⟩ - dunfordLogPoly p A (numberOp ⟨φ, hφ⟩) =
        s • ((A * Polynomial.aeval A p.derivative * Ring.inverse (Polynomial.aeval A p)) φ) := by
  obtain ⟨hr1, hrr⟩ := polyLogRadius_bounds hp
  obtain ⟨hc, _⟩ := polyLogFn_hasSum hp (by linarith) hrr
  have hsum_op : HasSum (fun k : ℕ ↦ polyLogCoeff p k • A ^ k) (dunfordLogPoly p A) := by
    rw [dunfordLogPoly_eq_tsum hp hA]
    refine (Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hc)).hasSum
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_clm_pow_le A k) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg A) hA k).trans
        (by rw [one_pow]; exact one_le_pow₀ hr1.le)) (norm_nonneg _))
  have hlog := (aeval_isUnit_and_logDeriv_tsum hp hA).2
  have hTarget : ∀ n : ℕ, (n : ℂ) * dunfordLogPoly p A φ n =
      (dunfordLogPoly p A (numberOp ⟨φ, hφ⟩) +
        s • ((A * Polynomial.aeval A p.derivative * Ring.inverse (Polynomial.aeval A p)) φ)) n :=
    fun n ↦ by
      let ev := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).comp (ContinuousLinearMap.apply ℂ ell2 φ)
      let evN := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).comp
        (ContinuousLinearMap.apply ℂ ell2 (numberOp ⟨φ, hφ⟩))
      refine ((hsum_op.map ev ev.continuous).mul_left (n : ℂ)).unique
        (((hsum_op.map evN evN.continuous).add ((hlog.map ev ev.continuous).mul_left s)).congr_fun
          fun k ↦ ?_)
      change (n : ℂ) * (polyLogCoeff p k * (A ^ k) φ n) =
        polyLogCoeff p k * (A ^ k) (numberOp ⟨φ, hφ⟩) n +
          s * ((k : ℂ) * polyLogCoeff p k * (A ^ k) φ n)
      rw [mul_left_comm, hcomm k φ hφ n]; ring
  obtain ⟨hmem, heq⟩ := mem_numberOp_of_eq hTarget
  exact ⟨hmem, by rw [heq, add_sub_cancel_left]⟩

/-- Commutator `[N, dunfordLogPoly p L] φ = -(L p'(L) p(L)⁻¹) φ` on `D(N)`. -/
theorem opComm_numberOp_dunfordLogPoly_leftShift {p : Polynomial ℂ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) (φ : numberOp.domain) :
    ∃ hmem : φ.1 ∈ (opComm numberOp ((dunfordLogPoly p leftShift).toLinearMap.toPMap ⊤)).domain,
      opComm numberOp ((dunfordLogPoly p leftShift).toLinearMap.toPMap ⊤) ⟨φ.1, hmem⟩ =
        -((leftShift * polyEvalL p.derivative * Ring.inverse (polyEvalL p)) φ.1) := by
  obtain ⟨hmem, heq⟩ := numberOp_dunfordLogPoly_comm_aux hp norm_leftShift_le (s := -1)
    (fun k ψ hψ n ↦ by simp only [leftShift_pow_apply, numberOp_apply]; push_cast; ring) φ.2
  refine ⟨mem_opComm_domain_iff.mpr ⟨⟨trivial, hmem⟩, ⟨φ.2, trivial⟩⟩, ?_⟩
  rw [opComm_clm_apply]; simpa [polyEvalL_def] using heq

/-- Commutator `[N, dunfordLogPoly q L*] φ = (L* q'(L*) q(L*)⁻¹) φ` on `D(N)`. -/
theorem opComm_numberOp_dunfordLogPoly_rightShift {q : Polynomial ℂ}
    (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → q.eval z ≠ 0) (φ : numberOp.domain) :
    ∃ hmem : φ.1 ∈ (opComm numberOp ((dunfordLogPoly q rightShift).toLinearMap.toPMap ⊤)).domain,
      opComm numberOp ((dunfordLogPoly q rightShift).toLinearMap.toPMap ⊤) ⟨φ.1, hmem⟩ =
        (rightShift * polyEvalR q.derivative * Ring.inverse (polyEvalR q)) φ.1 := by
  obtain ⟨hmem, heq⟩ := numberOp_dunfordLogPoly_comm_aux hq (by rw [norm_rightShift]) (s := 1)
    (fun k ψ hψ n ↦ by
      simp only [rightShift_pow_apply]
      by_cases hk : k ≤ n
      · simp only [hk, ↓reduceIte, numberOp_apply, Nat.cast_sub hk]; ring
      · simp [hk]) φ.2
  refine ⟨mem_opComm_domain_iff.mpr ⟨⟨trivial, hmem⟩, ⟨φ.2, trivial⟩⟩, ?_⟩
  rw [opComm_clm_apply]; simpa [polyEvalR_def] using heq

/-- **Lemma A.1 (general two-polynomial form)**: for any `p, q ∈ ℂ[X]` of equal degree zero-free
on the closed unit disc, `i(dunfordLogPoly p L - dunfordLogPoly q L*)` has no infinite-dimensional
CCR-domain for `N`. -/
theorem lemma_A_1_general {p q : Polynomial ℂ} (hdeg : p.natDegree = q.natDegree)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → q.eval z ≠ 0)
    (D : Submodule ℂ ell2) (hinf : ¬ Module.Finite ℂ D) :
    ¬ IsCCRDomain numberOp ((Complex.I •
      (dunfordLogPoly p leftShift - dunfordLogPoly q rightShift)).toLinearMap.toPMap ⊤) D := by
  rintro ⟨_, hDdom, hCCR⟩
  let n := p.natDegree
  have huP : IsUnit (polyEvalL p) := (aeval_isUnit_and_logDeriv_tsum hp norm_leftShift_le).1
  have huQ : IsUnit (polyEvalR q) :=
    (aeval_isUnit_and_logDeriv_tsum hq (by rw [norm_rightShift])).1
  let Qinv := Ring.inverse (polyEvalR q)
  have hQQinv : polyEvalR q * Qinv = 1 := Ring.mul_inverse_cancel _ huQ
  have hQinvQ : Qinv * polyEvalR q = 1 := Ring.inverse_mul_cancel _ huQ
  let E : Submodule ℂ ell2 := D.map Qinv.toLinearMap
  have hEinf : ¬ Module.Finite ℂ E := fun hfin ↦ hinf <|
    Module.Finite.of_injective
      (LinearMap.codRestrict E (Qinv.toLinearMap.domRestrict D) fun x ↦ ⟨x.1, x.2, rfl⟩)
      fun x y h ↦ Subtype.ext <| by
        have hval : Qinv x.1 = Qinv y.1 := congrArg Subtype.val h
        have := congrArg (polyEvalR q) hval
        simpa [← mul_apply_eq_comp, hQQinv] using this
  let π : ell2 →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i ↦ v i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker_ne : ∃ η ∈ E, η ≠ 0 ∧ π η = 0 := by
    by_contra hall; push Not at hall
    exact hEinf (Module.Finite.of_injective (π.comp E.subtype) fun x y hxy ↦ Subtype.ext <| by
      by_contra hne
      exact hall (x.1 - y.1) (E.sub_mem x.2 y.2) (sub_ne_zero.mpr hne) (by
        rw [map_sub, sub_eq_zero]; exact hxy))
  obtain ⟨η, ⟨φ, hφD, rfl⟩, hη_ne, hπη⟩ := hker_ne
  let ψ : ell2 := (leftShift ^ n) (Qinv φ)
  have hη_eq : (rightShift ^ n) ψ = Qinv φ := by
    ext j; rw [rightShift_pow_apply]
    by_cases hj : n ≤ j
    · simp only [hj, ↓reduceIte, ψ, leftShift_pow_apply, Nat.sub_add_cancel hj]
    · simp only [hj, ↓reduceIte]; exact (congrFun hπη ⟨j, Nat.lt_of_not_le hj⟩).symm
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ hη_ne (by change Qinv φ = 0; rw [← hη_eq, h0, map_zero])
  have hφ_eq : φ = polyEvalR q ((rightShift ^ n) ψ) := by
    rw [hη_eq, ← mul_apply_eq_comp, hQQinv]; rfl
  have hφN : φ ∈ numberOp.domain := (mem_opComm_domain_iff.mp (hDdom hφD)).2.1
  obtain ⟨_, hcommL⟩ := opComm_numberOp_dunfordLogPoly_leftShift hp ⟨φ, hφN⟩
  obtain ⟨_, hcommR⟩ := opComm_numberOp_dunfordLogPoly_rightShift hq ⟨φ, hφN⟩
  have heig : (leftShift * polyEvalL p.derivative * Ring.inverse (polyEvalL p) +
      rightShift * polyEvalR q.derivative * Qinv) φ = φ := by
    have h1 := hCCR ⟨φ, hφD⟩
    rw [opComm_clm_apply] at h1 hcommL hcommR
    ext k
    have hk := congrArg (fun v : ell2 ↦ v k) h1
    have hLk := congrArg (fun v : ell2 ↦ v k) hcommL
    have hRk := congrArg (fun v : ell2 ↦ v k) hcommR
    simp only [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_neg, lp.coeFn_add, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.add_apply, smul_eq_mul, smul_apply, sub_apply, add_apply,
      numberOp_apply] at hk hLk hRk ⊢
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -hk + Complex.I * (hLk - hRk))
  let H : Polynomial ℂ :=
    polyRev n (X * p.derivative) * q + polyRev n p * (X * q.derivative) - polyRev n p * q
  have hRcomm : ∀ f : Polynomial ℂ, polyEvalR f ((rightShift ^ n) ψ) =
      (rightShift ^ n) (polyEvalR f ψ) := fun f ↦ by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp]
    exact congrArg (fun T : ell2 →L[ℂ] ell2 ↦ T ψ) (by
      simpa [polyEvalR_def] using congrArg (Polynomial.aeval rightShift) (mul_comm f (X ^ n)))
  have hHψ : polyEvalR H ψ = 0 := by
    have hPcomm : polyEvalL p * (leftShift * polyEvalL p.derivative * Ring.inverse (polyEvalL p)) =
        leftShift * polyEvalL p.derivative := by
      have hc : polyEvalL p * (leftShift * polyEvalL p.derivative) =
          (leftShift * polyEvalL p.derivative) * polyEvalL p := by
        have h := congrArg (Polynomial.aeval leftShift) (mul_comm p (X * p.derivative))
        simp only [map_mul, aeval_X] at h; exact h
      rw [← mul_assoc, hc, mul_assoc, Ring.mul_inverse_cancel _ huP, mul_one]
    have hT1 : polyEvalL p ((leftShift * polyEvalL p.derivative * Ring.inverse (polyEvalL p)) φ) =
        polyEvalR (polyRev n (X * p.derivative) * q) ψ := by
      rw [← mul_apply_eq_comp, hPcomm, hφ_eq, hRcomm q, ← mul_apply_eq_comp,
        show leftShift * polyEvalL p.derivative = polyEvalL (X * p.derivative) by
          simp [polyEvalL_def],
        polyEvalL_mul_rightShift_pow (m := n) (natDegree_X_mul_derivative_le le_rfl),
        ← mul_apply_eq_comp]; simp [polyEvalR_def]
    have hT2 : polyEvalL p ((rightShift * polyEvalR q.derivative * Qinv) φ) =
        polyEvalR (polyRev n p * (X * q.derivative)) ψ := by
      rw [hφ_eq, mul_apply_eq_comp (rightShift * polyEvalR q.derivative) Qinv,
        ← mul_apply_eq_comp Qinv, hQinvQ, one_apply_eq_self,
        show rightShift * polyEvalR q.derivative = polyEvalR (X * q.derivative) by
          simp [polyEvalR_def],
        hRcomm (X * q.derivative), ← mul_apply_eq_comp,
        polyEvalL_mul_rightShift_pow (m := n) le_rfl, ← mul_apply_eq_comp]; simp [polyEvalR_def]
    have hT3 : polyEvalL p φ = polyEvalR (polyRev n p * q) ψ := by
      rw [hφ_eq, hRcomm q, ← mul_apply_eq_comp, polyEvalL_mul_rightShift_pow (m := n) le_rfl,
        ← mul_apply_eq_comp]; simp [polyEvalR_def]
    have hap := congrArg (polyEvalL p) heig
    rw [add_apply, map_add, hT1, hT2, hT3] at hap
    simp only [H, polyEvalR_def, map_sub, map_add, sub_apply, add_apply]
    exact sub_eq_zero.mpr hap
  have hH0 : H = 0 := by
    by_contra hne; exact hψ_ne (polyEvalR_injective_of_ne_zero hne (hHψ.trans (map_zero _).symm))
  have hrev0 : ∀ f : Polynomial ℂ, (polyRev n f).eval 0 = f.coeff n := fun f ↦ by
    change Polynomial.evalRingHom 0 (polyRev n f) = f.coeff n
    simp only [polyRev_def, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, eval_C, eval_X]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hne
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hne)), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have h0eq : ((n : ℂ) - 1) * p.coeff n * q.eval 0 = 0 := by
    have h := congrArg (Polynomial.eval 0) hH0
    simp only [H, eval_sub, eval_add, eval_mul, eval_X, zero_mul, mul_zero, add_zero, eval_zero,
      hrev0] at h
    have hXd : (X * p.derivative).coeff n = (n : ℂ) * p.coeff n := by
      cases hn : n with
      | zero => simp
      | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
    rw [hXd] at h; linear_combination h
  have hn1 : n = 1 := by
    have h1 : (n : ℂ) - 1 = 0 := by
      rcases mul_eq_zero.mp h0eq with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1' | h2'
        · exact h1'
        · exact absurd h2' (Polynomial.leadingCoeff_ne_zero.mpr (poly_eval_zero_free_roots hp).1)
      · exact absurd h2 (hq 0 (by simp))
    exact_mod_cast sub_eq_zero.mp h1
  have hlin : ∀ f : Polynomial ℂ, f.natDegree = 1 → f = C (f.coeff 0) + C (f.coeff 1) * X :=
    fun f hf ↦ by
      conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hf, Finset.sum_range_succ, Finset.sum_range_one]
      simp
  have hcoeff1 : p.coeff 1 * q.coeff 1 = p.coeff 0 * q.coeff 0 := by
    have h := congrArg (fun f : Polynomial ℂ ↦ f.coeff 1) hH0
    have hH1 : H = C (p.coeff 1 * q.coeff 1 - p.coeff 0 * q.coeff 0) * X := by
      dsimp only [H]; rw [hn1]
      conv_lhs => rw [hlin p hn1, hlin q (hdeg.symm.trans hn1)]
      simp [polyRev_def, Finset.sum_range_succ]; ring
    have h' : p.coeff 1 * q.coeff 1 - p.coeff 0 * q.coeff 0 = 0 := by simpa [hH1] using h
    exact sub_eq_zero.mp h'
  have hlt_lin : ∀ f : Polynomial ℂ, f.natDegree = 1 → (∀ z : ℂ, ‖z‖ ≤ 1 → f.eval z ≠ 0) →
      ‖f.coeff 1‖ < ‖f.coeff 0‖ := fun f hfd hf ↦ by
    have hf1 : f.coeff 1 ≠ 0 :=
      hfd ▸ Polynomial.leadingCoeff_ne_zero.mpr (poly_eval_zero_free_roots hf).1
    by_contra hle; push Not at hle
    refine hf (-(f.coeff 0 / f.coeff 1)) (by
      rw [norm_neg, norm_div]
      exact (div_le_one (norm_pos_iff.mpr hf1)).mpr hle) ?_
    rw [hlin f hfd]; simp [div_eq_mul_inv]; field_simp [hf1]; ring
  have hneq : ‖p.coeff 1 * q.coeff 1‖ < ‖p.coeff 0 * q.coeff 0‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul'' (hlt_lin p hn1 hp) (hlt_lin q (hdeg.symm.trans hn1) hq)
      (norm_nonneg _) (norm_nonneg _)
  rw [hcoeff1] at hneq; exact lt_irrefl _ hneq

/-- **Lemma A.1** (`\label{T5}`): if `0 ∉ σ(p(L))`, then
`i (dunfordLogPoly p L - dunfordLogPoly p L*)` has no infinite-dimensional CCR-domain for `N`. -/
theorem lemma_A_1 {p : Polynomial ℂ} (hspec : (0 : ℂ) ∉ spectrum ℂ (polyEvalL p))
    (D : Submodule ℂ ell2) (hinf : ¬ Module.Finite ℂ D) :
    ¬ IsCCRDomain numberOp
      ((Complex.I • (dunfordLogPoly p leftShift -
        dunfordLogPoly p rightShift)).toLinearMap.toPMap ⊤) D :=
  have hp := (notMem_spectrum_polyEvalL_iff p).mp hspec
  lemma_A_1_general rfl hp hp D hinf

/-- Conjugate-polynomial version of **Lemma A.1**: if `0 ∉ σ(p(L))`, then
`i (dunfordLogPoly p L - dunfordLogPoly (polyConj p) L*)` has no infinite-dimensional CCR-domain. -/
theorem lemma_A_1_conj {p : Polynomial ℂ} (hspec : (0 : ℂ) ∉ spectrum ℂ (polyEvalL p))
    (D : Submodule ℂ ell2) (hinf : ¬ Module.Finite ℂ D) :
    ¬ IsCCRDomain numberOp
      ((Complex.I • (dunfordLogPoly p leftShift -
        dunfordLogPoly (polyConj p) rightShift)).toLinearMap.toPMap ⊤) D := by
  have hp := (notMem_spectrum_polyEvalL_iff p).mp hspec
  have hdeg : p.natDegree = (polyConj p).natDegree :=
    (Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective p).symm
  have hq : ∀ z : ℂ, ‖z‖ ≤ 1 → (polyConj p).eval z ≠ 0 := fun z hz h0 ↦ by
    have h1 := congrArg (starRingEnd ℂ) h0
    rw [map_zero, polyConj_def, Polynomial.eval_map, Polynomial.hom_eval₂,
      show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from by ext w; simp,
      Polynomial.eval₂_id] at h1
    exact hp (conj z) (by simpa using hz) h1
  exact lemma_A_1_general hdeg hp hq D hinf

/-- **Theorem A.2**: for `|ω| > 1` and any `m : ℕ`, the operator
`i (log(ω 1 - L^m) - log(\bar{ω} 1 - (L*)^m))` has no infinite-dimensional CCR-domain for `N`. -/
theorem theorem_A_2 (m : ℕ) {ω : ℂ} (hω : 1 < ‖ω‖)
    (D : Submodule ℂ ell2) (hinf : ¬ Module.Finite ℂ D) :
    ¬ IsCCRDomain numberOp
      ((Complex.I • (dunfordLogPoly (C ω - X ^ m) leftShift -
        dunfordLogPoly (C (conj ω) - X ^ m) rightShift)).toLinearMap.toPMap ⊤) D := by
  have hconj : polyConj (C ω - X ^ m) = C (conj ω) - X ^ m := by simp [polyConj_def]
  rw [← hconj]
  refine lemma_A_1_conj ((notMem_spectrum_polyEvalL_iff _).mpr fun z hz h0 ↦ ?_) D hinf
  have heq : ω = z ^ m := sub_eq_zero.mp (by simpa using h0)
  have hle : ‖z ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
  linarith [heq ▸ hle]

end Papers.arxiv_2404_12286

end
