module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import PaperLib.Analysis.C1Vanishing.Basic
public import Papers.arxiv_2409_19805.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Reduction of Theorem 1 to Theorem 2 (`arxiv-2409.19805`)

Formalization of Section 1.2 (`\label{rem: z_0}`) and Section 2 (`\label{lem}` and the reduction
of `\label{thm1}` to `\label{thm2}`) of Barrionuevo, Gonçalves, Medeiros, and Oliveira,
*On the Uniqueness of the Norton-Sullivan Quasiconformal extension*
(`FinalBGOM.tex`), in `namespace Papers.«arxiv-2409.19805»`.

## Main declarations

- Identity-perturbation builders and balls: `idAddC1`, `idAddTest`, `IsInTestBall`,
  `tendstoBLPlus_idAddC1_of_le`, `tendstoBLPlus_idAddC1`, `tendstoBLPlus_idAddTest`,
  `derivSubOneNorm`.
- Rescaling and Norton–Sullivan linearization: `c1RescaleCLM`, `nortonSullivanLinear`,
  `coe_nortonSullivanMap_idAddC1`, `nortonSullivanLinear_rescale`.
- Remark 1 (`\label{rem: z_0}`): `shiftCLM`, `eq_nortonSullivanLinear_of_shiftCLM_eq`,
  `linear_at_I_of_linear_at_pt`, `linear_weak_at_I_of_linear_weak_at_pt`.
- Lemma 1 (`\label{lem}`): `eq_of_eq_on_derivSubOneNorm_lt`.
- Section 2 extension, gluing, and reduction: `exists_unique_c1VanishingCLM_of_linear_at_I`,
  `exists_testBall_tendstoBLPlus`, `eq_of_eq_on_testBall_I`, `eq_of_eq_at_I_on_c1Vanishing`,
  `eq_nortonSullivanMap_of_thm2_at_I`.

## Source correspondence

- `FinalBGOM.tex`: Section 1.2 (`\label{rem: z_0}`), Section 2
  (`\label{sec2}`, Lemma 1 `\label{lem}`, Proof of Theorem 1 `\label{thm1}` from Theorem 2
  `\label{thm2}`), and the gluing approximation used in Step 4 of Section 4.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology UpperHalfPlane
open scoped BoundedContinuousFunction Distributions Topology UpperHalfPlane ZeroAtInfty

namespace Papers.arxiv_2409_19805

/-! ### 1. Identity Perturbations, Derivative-Deviation Norm, and Test-Function Balls -/

section Perturbations

/-- Perturbation of the identity `x ↦ x + φ x` for `φ : C1VanishingMap` with `‖φ.derivC0‖ < 1`,
as an element of `BL₊(ℝ)`. -/
def idAddC1 (φ : C1VanishingMap) (hφ : ‖φ.derivC0‖ < 1) : BiLipschitzC1 where
  toFun x := x + φ x
  isBiLipschitzC1' := by
    rw [isBiLipschitzC1_iff]
    refine ⟨contDiff_id.add φ.contDiff, 1 - ‖φ.derivC0‖, 1 + ‖φ.derivC0‖, sub_pos.mpr hφ,
      fun x ↦ ?_⟩
    have hder : HasDerivAt (fun t ↦ t + φ t) (1 + deriv φ x) x :=
      (hasDerivAt_id x).add (φ.hasDerivAt x)
    have habs : |deriv φ x| ≤ ‖φ.derivC0‖ := by
      simpa only [Real.norm_eq_abs, C1VanishingMap.derivC0_apply] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm φ.derivC0 x
    rw [hder.deriv]
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

lemma idAddC1_def (φ : C1VanishingMap) (hφ : ‖φ.derivC0‖ < 1) :
    (idAddC1 φ hφ : ℝ → ℝ) = fun x ↦ x + φ x := rfl
@[simp] lemma idAddC1_apply (φ : C1VanishingMap) (hφ : ‖φ.derivC0‖ < 1) (x : ℝ) :
    idAddC1 φ hφ x = x + φ x := rfl
lemma deriv_idAddC1 (φ : C1VanishingMap) (hφ : ‖φ.derivC0‖ < 1) (x : ℝ) :
    deriv (idAddC1 φ hφ) x = 1 + deriv φ x := ((hasDerivAt_id x).add (φ.hasDerivAt x)).deriv

/-- Perturbation of the identity `x ↦ x + φ x` for a test function `φ : 𝓓(⊤, ℝ)` with
`C1VanishingMap.derivNorm φ < 1`, as an element of `BL₊(ℝ)`. -/
noncomputable def idAddTest (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1) :
    BiLipschitzC1 :=
  idAddC1 (C1VanishingMap.ofTestFunction φ)
    (by simpa only [← C1VanishingMap.derivNorm_def] using hφ)

lemma idAddTest_eq_idAddC1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1) :
    idAddTest φ hφ = idAddC1 (C1VanishingMap.ofTestFunction φ)
      (by simpa only [← C1VanishingMap.derivNorm_def] using hφ) := rfl
@[simp] lemma idAddTest_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1)
    (x : ℝ) : idAddTest φ hφ x = x + φ x := rfl
lemma deriv_idAddTest (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1) (x : ℝ) :
    deriv (idAddTest φ hφ) x = 1 + deriv φ x :=
  deriv_idAddC1 _ (by simpa only [← C1VanishingMap.derivNorm_def] using hφ) x

/-- Membership predicate for the test-function ball `ℬ_∞(ε₀)` of functions `φ ∈ 𝓓(⊤, ℝ)` with
`C1VanishingMap.derivNorm φ < ε₀`. -/
def IsInTestBall (ε₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : Prop := C1VanishingMap.derivNorm φ < ε₀
lemma isInTestBall_def (ε₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    IsInTestBall ε₀ φ = (C1VanishingMap.derivNorm φ < ε₀) := rfl
@[simp, grind =] lemma isInTestBall_iff {ε₀ : ℝ} {φ : 𝓓((⊤ : Opens ℝ), ℝ)} :
    IsInTestBall ε₀ φ ↔ C1VanishingMap.derivNorm φ < ε₀ := Iff.rfl

/-- `TendstoBLPlus` continuity of `φ ↦ idAddC1 φ` under a uniform strict derivative bound
`‖(φn n).derivC0‖ ≤ r < 1`. -/
theorem tendstoBLPlus_idAddC1_of_le {φn : ℕ → C1VanishingMap} {φ : C1VanishingMap}
    {r : ℝ} (hr : r < 1) (hφn_le : ∀ n, ‖(φn n).derivC0‖ ≤ r) (hφ_le : ‖φ.derivC0‖ ≤ r)
    (hlim : Tendsto φn atTop (𝓝 φ)) :
    TendstoBLPlus (fun n ↦ idAddC1 (φn n) ((hφn_le n).trans_lt hr))
      (idAddC1 φ (hφ_le.trans_lt hr)) := by
  rw [tendstoBLPlus_iff]
  obtain ⟨hunif, hdunif⟩ := C1VanishingMap.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨fun K _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
    fun K _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_, 1 - r, 1 + r, sub_pos.mpr hr,
    fun n x ↦ ?_⟩
  · filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn x _
    simpa only [idAddC1_apply, Real.dist_eq, add_sub_add_left_eq_sub] using hn x
  · filter_upwards [Metric.tendstoUniformly_iff.mp hdunif ε hε] with n hn x _
    simpa only [deriv_idAddC1, Real.dist_eq, add_sub_add_left_eq_sub] using hn x
  · have habs : |deriv (φn n) x| ≤ ‖(φn n).derivC0‖ := by
      simpa only [Real.norm_eq_abs, C1VanishingMap.derivC0_apply] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm (φn n).derivC0 x
    rw [deriv_idAddC1]; have hle := habs.trans (hφn_le n)
    exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩

/-- `TendstoBLPlus` continuity of `φ ↦ idAddC1 φ` for any convergent sequence in
`C1VanishingMap` whose terms and limit satisfy `‖·.derivC0‖ < 1`. -/
theorem tendstoBLPlus_idAddC1 {φn : ℕ → C1VanishingMap} {φ : C1VanishingMap}
    (hφn : ∀ n, ‖(φn n).derivC0‖ < 1) (hφ : ‖φ.derivC0‖ < 1)
    (hlim : Tendsto φn atTop (𝓝 φ)) :
    TendstoBLPlus (fun n ↦ idAddC1 (φn n) (hφn n)) (idAddC1 φ hφ) := by
  have hnorm_lim : Tendsto (fun n ↦ ‖(φn n).derivC0‖) atTop (𝓝 ‖φ.derivC0‖) :=
    (C1VanishingMap.derivC0CLM.continuous.norm.tendsto φ).comp hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim ((1 - ‖φ.derivC0‖) / 2)
    (half_pos (sub_pos.mpr hφ))
  set r₀ := (‖φ.derivC0‖ + 1) / 2
  have hr₀ : r₀ < 1 := by dsimp [r₀]; linarith
  have hφ_le₀ : ‖φ.derivC0‖ ≤ r₀ := by dsimp [r₀]; linarith
  have hsup_lt : (Finset.range (N + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) (fun k ↦ ‖(φn k).derivC0‖) < 1 := by
    rw [Finset.sup'_lt_iff]; exact fun k _ ↦ hφn k
  refine tendstoBLPlus_idAddC1_of_le (max_lt hr₀ hsup_lt) (fun n ↦ ?_)
    (hφ_le₀.trans (le_max_left _ _)) hlim
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' (fun k ↦ ‖(φn k).derivC0‖) (Finset.mem_range.mpr hn)).trans
      (le_max_right _ _)
  · have hdist := (Real.dist_eq _ _ ▸ hN n (by omega)).le
    exact le_trans (by dsimp [r₀]; linarith [(abs_le.mp hdist).2]) (le_max_left _ _)

/-- `TendstoBLPlus` continuity of `φ ↦ idAddTest φ` when `ofTestFunction ∘ φn` converges in
`C1VanishingMap` and all terms and limit satisfy `derivNorm < 1`. -/
theorem tendstoBLPlus_idAddTest {φn : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)} {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφn : ∀ n, C1VanishingMap.derivNorm (φn n) < 1) (hφ : C1VanishingMap.derivNorm φ < 1)
    (hlim : Tendsto (fun n ↦ C1VanishingMap.ofTestFunction (φn n)) atTop
      (𝓝 (C1VanishingMap.ofTestFunction φ))) :
    TendstoBLPlus (fun n ↦ idAddTest (φn n) (hφn n)) (idAddTest φ hφ) :=
  tendstoBLPlus_idAddC1 (fun n ↦ by simpa only [← C1VanishingMap.derivNorm_def] using hφn n)
    (by simpa only [← C1VanishingMap.derivNorm_def] using hφ) hlim

/-- Supremum norm `‖f' - 1‖_∞` of the derivative deviation from `1` for `f : BiLipschitzC1`. -/
noncomputable def derivSubOneNorm (f : BiLipschitzC1) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ |deriv f x - 1|)
lemma derivSubOneNorm_def (f : BiLipschitzC1) :
    derivSubOneNorm f = sSup (Set.range fun x : ℝ ↦ |deriv f x - 1|) := rfl

private lemma bddAbove_range_abs_deriv_sub_one (f : BiLipschitzC1) :
    BddAbove (Set.range fun x : ℝ ↦ |deriv f x - 1|) := by
  obtain ⟨b, B, _, hbd⟩ := f.exists_deriv_bounds
  exact ⟨max |b - 1| |B - 1|, fun _ ⟨x, hx⟩ ↦ hx ▸ abs_sub_le_iff.mpr
    ⟨by linarith [(hbd x).2, le_abs_self (B - 1), le_max_right |b - 1| |B - 1|],
     by linarith [(hbd x).1, neg_le_abs (b - 1), le_max_left |b - 1| |B - 1|]⟩⟩

lemma derivSubOneNorm_nonneg (f : BiLipschitzC1) : 0 ≤ derivSubOneNorm f :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _
lemma abs_deriv_sub_one_le_derivSubOneNorm (f : BiLipschitzC1) (x : ℝ) :
    |deriv f x - 1| ≤ derivSubOneNorm f := le_csSup (bddAbove_range_abs_deriv_sub_one f) ⟨x, rfl⟩
lemma derivSubOneNorm_le_iff {f : BiLipschitzC1} {C : ℝ} :
    derivSubOneNorm f ≤ C ↔ ∀ x : ℝ, |deriv f x - 1| ≤ C :=
  ⟨fun h x ↦ (abs_deriv_sub_one_le_derivSubOneNorm f x).trans h,
   fun h ↦ csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ h x⟩
lemma derivSubOneNorm_lt_iff {f : BiLipschitzC1} {ε : ℝ} :
    derivSubOneNorm f < ε ↔ ∃ r < ε, ∀ x : ℝ, |deriv f x - 1| ≤ r :=
  ⟨fun h ↦ ⟨derivSubOneNorm f, h, abs_deriv_sub_one_le_derivSubOneNorm f⟩,
   fun ⟨_, hr, hx⟩ ↦ (derivSubOneNorm_le_iff.mpr hx).trans_lt hr⟩

@[simp] lemma derivSubOneNorm_idAddC1 (φ : C1VanishingMap) (hφ : ‖φ.derivC0‖ < 1) :
    derivSubOneNorm (idAddC1 φ hφ) = ‖φ.derivC0‖ := by
  refine le_antisymm (derivSubOneNorm_le_iff.mpr fun x ↦ ?_)
    ((ZeroAtInftyContinuousMap.norm_le (derivSubOneNorm_nonneg _)).mpr fun x ↦ ?_)
  · rw [deriv_idAddC1, add_sub_cancel_left]; simpa only [Real.norm_eq_abs,
      C1VanishingMap.derivC0_apply] using ZeroAtInftyContinuousMap.norm_coe_le_norm φ.derivC0 x
  · simpa only [Real.norm_eq_abs, C1VanishingMap.derivC0_apply, deriv_idAddC1,
      add_sub_cancel_left] using abs_deriv_sub_one_le_derivSubOneNorm (idAddC1 φ hφ) x

@[simp] lemma derivSubOneNorm_idAddTest (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hφ : C1VanishingMap.derivNorm φ < 1) :
    derivSubOneNorm (idAddTest φ hφ) = C1VanishingMap.derivNorm φ := by
  rw [idAddTest_eq_idAddC1, derivSubOneNorm_idAddC1, C1VanishingMap.derivNorm_def]

end Perturbations

/-! ### 2. Rescaling, Linearized Norton–Sullivan Extensions, and Remark 1 (`\label{rem: z_0}`) -/

section Remark1

private lemma hasDerivAt_c1Rescale (x y : ℝ) (φ : C1VanishingMap) (t : ℝ) :
    HasDerivAt (fun s ↦ y⁻¹ * φ (x + y * s)) (y⁻¹ * (deriv φ (x + y * t) * y)) t :=
  ((φ.hasDerivAt (x + y * t)).comp t
    (by simpa using ((hasDerivAt_id t).const_mul y).const_add x :
      HasDerivAt (fun s : ℝ ↦ x + y * s) y t)).const_mul y⁻¹

/-- Affine rescaling `φ ↦ (t ↦ y⁻¹ * φ (x + y * t))` on `C1VanishingMap` for `y ≠ 0`. -/
noncomputable def c1RescaleCLM (x y : ℝ) (hy : y ≠ 0) : C1VanishingMap →L[ℝ] C1VanishingMap :=
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ y hy).trans (Homeomorph.addLeft x)
  let L : C1VanishingMap →ₗ[ℝ] C1VanishingMap :=
    { toFun := fun φ ↦
        { toFun := fun t ↦ y⁻¹ * φ (x + y * t)
          contDiff' := contDiff_const.mul
            (φ.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
          zero_at_infty' := by
            have hc0 : ⇑(φ.toC0.comp e.toCocompactMap) = fun t ↦ φ (x + y * t) := funext fun _ ↦ rfl
            have h0 : Tendsto (fun t ↦ φ (x + y * t)) (cocompact ℝ) (𝓝 0) :=
              hc0 ▸ zero_at_infty (φ.toC0.comp e.toCocompactMap)
            simpa only [mul_zero] using h0.const_mul y⁻¹
          deriv_zero_at_infty' := by
            have hder : deriv (fun t ↦ y⁻¹ * φ (x + y * t)) = fun t ↦ deriv φ (x + y * t) := by
              ext t; rw [(hasDerivAt_c1Rescale x y φ t).deriv, mul_comm (deriv φ _), ← mul_assoc,
                inv_mul_cancel₀ hy, one_mul]
            have hc1 : ⇑(φ.derivC0.comp e.toCocompactMap) = fun t ↦ deriv φ (x + y * t) :=
              funext fun _ ↦ rfl
            rw [hder, ← hc1]; exact zero_at_infty (φ.derivC0.comp e.toCocompactMap) }
      map_add' := fun _ _ ↦ by
        ext t; simp only [C1VanishingMap.coe_mk, C1VanishingMap.coe_add, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext t; simp only [C1VanishingMap.coe_mk, C1VanishingMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
  LinearMap.mkContinuous L (max |y|⁻¹ 1) fun φ ↦ by
    have hc0 : ‖(L φ).toC0‖ ≤ |y|⁻¹ * ‖φ.toC0‖ :=
      (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun t ↦ by
        change |y⁻¹ * φ (x + y * t)| ≤ |y|⁻¹ * ‖φ.toC0‖; rw [abs_mul, abs_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, C1VanishingMap.toC0_apply]
          using ZeroAtInftyContinuousMap.norm_coe_le_norm φ.toC0 (x + y * t))
          (inv_nonneg.mpr (abs_nonneg y))
    have hc1 : ‖(L φ).derivC0‖ ≤ ‖φ.derivC0‖ :=
      (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun t ↦ by
        have hder : deriv (L φ) t = deriv φ (x + y * t) := by
          change deriv (fun s ↦ y⁻¹ * φ (x + y * s)) t = deriv φ (x + y * t)
          rw [(hasDerivAt_c1Rescale x y φ t).deriv, mul_comm (deriv φ _), ← mul_assoc,
            inv_mul_cancel₀ hy, one_mul]
        simpa only [Real.norm_eq_abs, C1VanishingMap.derivC0_apply, hder] using
          ZeroAtInftyContinuousMap.norm_coe_le_norm φ.derivC0 (x + y * t)
    rw [C1VanishingMap.norm_eq_add, C1VanishingMap.norm_eq_add]
    exact (add_le_add hc0 hc1).trans ((add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))).trans_eq (by ring))

@[simp] lemma c1RescaleCLM_apply (x y : ℝ) (hy : y ≠ 0) (φ : C1VanishingMap) (t : ℝ) :
    c1RescaleCLM x y hy φ t = y⁻¹ * φ (x + y * t) := rfl

lemma deriv_c1RescaleCLM (x y : ℝ) (hy : y ≠ 0) (φ : C1VanishingMap) (t : ℝ) :
    deriv (c1RescaleCLM x y hy φ) t = deriv φ (x + y * t) := by
  have hfn : (c1RescaleCLM x y hy φ : ℝ → ℝ) = fun s ↦ y⁻¹ * φ (x + y * s) := funext fun _ ↦ rfl
  rw [hfn, (hasDerivAt_c1Rescale x y φ t).deriv, mul_comm (deriv φ _), ← mul_assoc,
    inv_mul_cancel₀ hy, one_mul]

@[simp] lemma norm_derivC0_c1RescaleCLM (x y : ℝ) (hy : y ≠ 0) (φ : C1VanishingMap) :
    ‖(c1RescaleCLM x y hy φ).derivC0‖ = ‖φ.derivC0‖ := by
  refine le_antisymm
    ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun t ↦ by
      simpa only [Real.norm_eq_abs, C1VanishingMap.derivC0_apply, deriv_c1RescaleCLM] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm φ.derivC0 (x + y * t))
    ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun s ↦ by
      have hs : x + y * (y⁻¹ * (s - x)) = s := by field_simp; ring
      simpa only [Real.norm_eq_abs, C1VanishingMap.derivC0_apply, deriv_c1RescaleCLM, hs] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm (c1RescaleCLM x y hy φ).derivC0 (y⁻¹ * (s - x)))

lemma ofTestFunction_rescaleAffine (x y : ℝ) (hy : y ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    C1VanishingMap.ofTestFunction (C1VanishingMap.rescaleAffine x y φ) =
      c1RescaleCLM x y hy (C1VanishingMap.ofTestFunction φ) := by
  ext t; simp only [C1VanishingMap.ofTestFunction_apply, C1VanishingMap.rescaleAffine_apply,
    c1RescaleCLM_apply]

lemma c1RescaleCLM_comp_inv (x y : ℝ) (hy : y ≠ 0) (φ : C1VanishingMap) :
    c1RescaleCLM (-x / y) y⁻¹ (inv_ne_zero hy) (c1RescaleCLM x y hy φ) = φ := by
  ext t; simp only [c1RescaleCLM_apply, inv_inv]
  rw [show x + y * (-x / y + y⁻¹ * t) = t by field_simp; ring, ← mul_assoc,
    mul_inv_cancel₀ hy, one_mul]

lemma rescaleAffine_add (x y : ℝ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    C1VanishingMap.rescaleAffine x y (φ + ψ) =
      C1VanishingMap.rescaleAffine x y φ + C1VanishingMap.rescaleAffine x y ψ := by
  ext t; simp only [C1VanishingMap.rescaleAffine_apply, FunLike.coe_add, Pi.add_apply]; ring

lemma rescaleAffine_smul (x y c : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    C1VanishingMap.rescaleAffine x y (c • φ) = c • C1VanishingMap.rescaleAffine x y φ := by
  ext t; simp only [C1VanishingMap.rescaleAffine_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]; ring

/-- Linearization of `nortonSullivanMap a α hα` at the identity map evaluated at `z : ℍ`,
as a continuous `ℝ`-linear functional `C1VanishingMap →L[ℝ] ℂ`. -/
noncomputable def nortonSullivanLinear (a α : ℝ) (_ : 0 ≤ α) (z : ℍ) :
    C1VanishingMap →L[ℝ] ℂ :=
  let LM : C1VanishingMap →ₗ[ℝ] ℂ :=
    { toFun := fun φ ↦
        if 0 < α then
          (((1 - a / α) * φ (z.re + a * z.im) +
              (a / α) * φ (z.re - (α - a) * z.im) : ℝ) : ℂ) +
            Complex.I * ((α⁻¹ * (φ (z.re + a * z.im) - φ (z.re - (α - a) * z.im)) : ℝ) : ℂ)
        else
          ((φ (z.re + a * z.im) - a * z.im * deriv φ (z.re + a * z.im) : ℝ) : ℂ) +
            Complex.I * ((z.im * deriv φ (z.re + a * z.im) : ℝ) : ℂ)
      map_add' := fun φ ψ ↦ by
        split_ifs
        · simp only [C1VanishingMap.coe_add, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_sub,
            Complex.ofReal_mul]; ring
        · have hd := deriv_add (φ.differentiableAt (z.re + a * z.im))
            (ψ.differentiableAt (z.re + a * z.im))
          simp only [C1VanishingMap.coe_add, Pi.add_apply, hd, Complex.ofReal_add,
            Complex.ofReal_sub, Complex.ofReal_mul]; ring
      map_smul' := fun c φ ↦ by
        split_ifs
        · simp only [C1VanishingMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]; ring
        · have hd : deriv (c • (φ : ℝ → ℝ)) (z.re + a * z.im) = c * deriv φ (z.re + a * z.im) :=
            ((φ.hasDerivAt (z.re + a * z.im)).const_mul c).deriv
          simp only [C1VanishingMap.coe_smul, Pi.smul_apply, smul_eq_mul, hd, RingHom.id_apply,
            Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub]; ring }
  LinearMap.mkContinuous LM (|1 - a / α| + |a / α| + 2 * |α⁻¹| + (1 + |a * z.im| + |z.im|))
    fun φ ↦ by
      have hre_im : ∀ u v : ℝ, ‖(u : ℂ) + Complex.I * (v : ℂ)‖ ≤ |u| + |v| := fun u v ↦
        (norm_add_le _ _).trans (by
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            le_rfl])
      have h0 := φ.abs_apply_le_norm; have h1 := φ.abs_deriv_le_norm
      change ‖LM φ‖ ≤ _; dsimp only [LM]; split_ifs
      · refine (hre_im _ _).trans ?_
        have hA : |(1 - a / α) * φ (z.re + a * z.im) + (a / α) * φ (z.re - (α - a) * z.im)| ≤
            (|1 - a / α| + |a / α|) * ‖φ‖ := (abs_add_le _ _).trans <| by
          rw [abs_mul, abs_mul]; exact (add_le_add (mul_le_mul_of_nonneg_left (h0 _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (h0 _) (abs_nonneg _))).trans_eq (by ring)
        have hB : |α⁻¹ * (φ (z.re + a * z.im) - φ (z.re - (α - a) * z.im))| ≤
            2 * |α⁻¹| * ‖φ‖ := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (h0 _) (h0 _))) (abs_nonneg _)).trans_eq (by ring)
        calc |(1 - a / α) * φ (z.re + a * z.im) + (a / α) * φ (z.re - (α - a) * z.im)| +
              |α⁻¹ * (φ (z.re + a * z.im) - φ (z.re - (α - a) * z.im))|
            ≤ (|1 - a / α| + |a / α| + 2 * |α⁻¹|) * ‖φ‖ := (add_le_add hA hB).trans_eq (by ring)
          _ ≤ (|1 - a / α| + |a / α| + 2 * |α⁻¹| + (1 + |a * z.im| + |z.im|)) * ‖φ‖ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
      · refine (hre_im _ _).trans ?_
        have hA : |φ (z.re + a * z.im) - a * z.im * deriv φ (z.re + a * z.im)| ≤
            (1 + |a * z.im|) * ‖φ‖ := by
          calc _ ≤ |φ (z.re + a * z.im)| + |a * z.im * deriv φ (z.re + a * z.im)| := abs_sub _ _
            _ ≤ ‖φ‖ + |a * z.im| * ‖φ‖ := by
                rw [abs_mul]; exact add_le_add (h0 _)
                  (mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _))
            _ = (1 + |a * z.im|) * ‖φ‖ := by ring
        have hB : |z.im * deriv φ (z.re + a * z.im)| ≤ |z.im| * ‖φ‖ :=
          (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _))
        calc |φ (z.re + a * z.im) - a * z.im * deriv φ (z.re + a * z.im)| +
              |z.im * deriv φ (z.re + a * z.im)|
            ≤ (1 + |a * z.im| + |z.im|) * ‖φ‖ := (add_le_add hA hB).trans_eq (by ring)
          _ ≤ (|1 - a / α| + |a / α| + 2 * |α⁻¹| + (1 + |a * z.im| + |z.im|)) * ‖φ‖ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)

lemma nortonSullivanLinear_def (a α : ℝ) (hα : 0 ≤ α) (z : ℍ) (φ : C1VanishingMap) :
    nortonSullivanLinear a α hα z φ =
      if 0 < α then
        (((1 - a / α) * φ (z.re + a * z.im) +
            (a / α) * φ (z.re - (α - a) * z.im) : ℝ) : ℂ) +
          Complex.I * ((α⁻¹ * (φ (z.re + a * z.im) - φ (z.re - (α - a) * z.im)) : ℝ) : ℂ)
      else
        ((φ (z.re + a * z.im) - a * z.im * deriv φ (z.re + a * z.im) : ℝ) : ℂ) +
          Complex.I * ((z.im * deriv φ (z.re + a * z.im) : ℝ) : ℂ) := rfl

lemma nortonSullivanLinear_apply_of_pos (a : ℝ) {α : ℝ} (hα : 0 < α) (z : ℍ)
    (φ : C1VanishingMap) :
    nortonSullivanLinear a α hα.le z φ =
      (((1 - a / α) * φ (z.re + a * z.im) +
          (a / α) * φ (z.re - (α - a) * z.im) : ℝ) : ℂ) +
        Complex.I * ((α⁻¹ * (φ (z.re + a * z.im) - φ (z.re - (α - a) * z.im)) : ℝ) : ℂ) := by
  rw [nortonSullivanLinear_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

lemma nortonSullivanLinear_apply_zero (a : ℝ) (z : ℍ) (φ : C1VanishingMap) :
    nortonSullivanLinear a 0 le_rfl z φ =
      ((φ (z.re + a * z.im) - a * z.im * deriv φ (z.re + a * z.im) : ℝ) : ℂ) +
        Complex.I * ((z.im * deriv φ (z.re + a * z.im) : ℝ) : ℂ) := by
  rw [nortonSullivanLinear_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]

/-- Exact identity `(nortonSullivanMap a α hα (idAddC1 φ hφ) z : ℂ) = z + nortonSullivanLinear`
for `φ : C1VanishingMap` with `‖φ.derivC0‖ < 1`. -/
theorem coe_nortonSullivanMap_idAddC1 (a α : ℝ) (hα : 0 ≤ α) (φ : C1VanishingMap)
    (hφ : ‖φ.derivC0‖ < 1) (z : ℍ) :
    (nortonSullivanMap a α hα (idAddC1 φ hφ) z : ℂ) =
      (z : ℂ) + nortonSullivanLinear a α hα z φ := by
  rcases hα.lt_or_eq with hpos | rfl
  · rw [nortonSullivanMap_apply_of_pos a hpos, nortonSullivanLinear_apply_of_pos a hpos]
    exact Complex.ext
      (by simp only [idAddC1_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero,
          UpperHalfPlane.coe_re]; field_simp [hpos.ne']; ring)
      (by simp only [idAddC1_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, zero_add, UpperHalfPlane.coe_im]
          field_simp [hpos.ne']; ring)
  · rw [nortonSullivanMap_apply_zero a, nortonSullivanLinear_apply_zero a]
    exact Complex.ext
      (by simp only [idAddC1_apply, deriv_idAddC1, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero,
          mul_zero, add_zero, UpperHalfPlane.coe_re]; ring)
      (by simp only [idAddC1_apply, deriv_idAddC1, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_mul,
          zero_add, UpperHalfPlane.coe_im]; ring)

/-- Rescaling invariance of `nortonSullivanLinear` between `UpperHalfPlane.I` and `z₀ : ℍ`. -/
theorem nortonSullivanLinear_rescale (a α : ℝ) (hα : 0 ≤ α) (z₀ : ℍ) (ψ : C1VanishingMap) :
    (z₀.im : ℂ) *
        nortonSullivanLinear a α hα UpperHalfPlane.I
          (c1RescaleCLM z₀.re z₀.im z₀.im_pos.ne' ψ) =
      nortonSullivanLinear a α hα z₀ ψ := by
  have hy0 : z₀.im ≠ 0 := z₀.im_pos.ne'
  rcases hα.lt_or_eq with hpos | rfl
  · rw [nortonSullivanLinear_apply_of_pos a hpos, nortonSullivanLinear_apply_of_pos a hpos]
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_add, mul_one, zero_sub,
      c1RescaleCLM_apply, show z₀.re + z₀.im * -(α - a) = z₀.re - (α - a) * z₀.im by ring,
      show z₀.re + z₀.im * a = z₀.re + a * z₀.im by ring]
    exact Complex.ext
      (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.I_re, Complex.I_im, mul_zero]; field_simp [hy0]; ring)
      (by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.I_re, Complex.I_im, one_mul, zero_add]; field_simp [hy0])
  · rw [nortonSullivanLinear_apply_zero a, nortonSullivanLinear_apply_zero a]
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_add, mul_one, c1RescaleCLM_apply,
      deriv_c1RescaleCLM, show z₀.re + z₀.im * a = z₀.re + a * z₀.im by ring]
    exact Complex.ext
      (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.I_re, Complex.I_im, mul_zero]; field_simp [hy0]; ring)
      (by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.I_re, Complex.I_im, one_mul, zero_add])

private lemma idAddC1_eq_affine_conj (z₀ : ℍ) (φ : C1VanishingMap) (hφ : ‖φ.derivC0‖ < 1) :
    idAddC1 φ hφ =
      BiLipschitzC1.affine z₀.im⁻¹ (-z₀.re / z₀.im) (inv_pos.mpr z₀.im_pos) *
        idAddC1 (c1RescaleCLM (-z₀.re / z₀.im) z₀.im⁻¹ (inv_ne_zero z₀.im_pos.ne') φ)
          (by rwa [norm_derivC0_c1RescaleCLM]) *
        BiLipschitzC1.affine z₀.im z₀.re z₀.im_pos := by
  ext t; simp only [BiLipschitzC1.mul_apply, BiLipschitzC1.affine_apply, idAddC1_apply,
    c1RescaleCLM_apply, inv_inv]
  have hy0 : z₀.im ≠ 0 := z₀.im_pos.ne'
  rw [show -z₀.re / z₀.im + z₀.im⁻¹ * (z₀.im * t + z₀.re) = t by field_simp [hy0]; ring]
  field_simp [hy0]; ring

/-- Conjugation formula expressing `E (idAddC1 φ hφ) I` in terms of `E (idAddC1 ψ _) z₀`. -/
theorem coe_act_idAddC1_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} (hE : IsAdmissibleExtension E)
    (z₀ : ℍ) (φ : C1VanishingMap) (hφ : ‖φ.derivC0‖ < 1) :
    (E (idAddC1 φ hφ) UpperHalfPlane.I : ℂ) =
      (z₀.im : ℂ)⁻¹ *
        ((E (idAddC1 (c1RescaleCLM (-z₀.re / z₀.im) z₀.im⁻¹ (inv_ne_zero z₀.im_pos.ne') φ)
            (by rwa [norm_derivC0_c1RescaleCLM])) z₀ : ℂ) - (z₀.re : ℂ)) := by
  obtain ⟨_, hP2, hP3, _⟩ := (isAdmissibleExtension_iff).mp hE
  have hAff : E (BiLipschitzC1.affine z₀.im z₀.re z₀.im_pos) UpperHalfPlane.I = z₀ :=
    UpperHalfPlane.ext <| by
      rw [hP2 z₀.im z₀.re z₀.im_pos UpperHalfPlane.I, UpperHalfPlane.coe_I]
      exact Complex.ext (by simp [UpperHalfPlane.coe_re]) (by simp [UpperHalfPlane.coe_im])
  rw [idAddC1_eq_affine_conj z₀ φ hφ, hP3, hP3, hAff, hP2]
  have hcoe : ((-z₀.re / z₀.im : ℝ) : ℂ) = -(z₀.re : ℂ) * (z₀.im : ℂ)⁻¹ := by push_cast; ring
  rw [hcoe]; push_cast; ring

/-- Dual conjugation formula expressing `E (idAddC1 ψ hψ) z₀` in terms of `E (idAddC1 · _) I`. -/
theorem coe_act_idAddC1_at_pt {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} (hE : IsAdmissibleExtension E)
    (z₀ : ℍ) (ψ : C1VanishingMap) (hψ : ‖ψ.derivC0‖ < 1) :
    (E (idAddC1 ψ hψ) z₀ : ℂ) =
      (z₀.re : ℂ) + (z₀.im : ℂ) *
        (E (idAddC1 (c1RescaleCLM z₀.re z₀.im z₀.im_pos.ne' ψ)
            (by rwa [norm_derivC0_c1RescaleCLM])) UpperHalfPlane.I : ℂ) := by
  have hy0 : z₀.im ≠ 0 := z₀.im_pos.ne'
  set φ := c1RescaleCLM z₀.re z₀.im hy0 ψ
  have hφ : ‖φ.derivC0‖ < 1 := by rwa [norm_derivC0_c1RescaleCLM]
  have hI := coe_act_idAddC1_at_I hE z₀ φ hφ
  have hEq :
      idAddC1 (c1RescaleCLM (-z₀.re / z₀.im) z₀.im⁻¹ (inv_ne_zero hy0) φ)
          (by rwa [norm_derivC0_c1RescaleCLM]) =
        idAddC1 ψ hψ := by ext t; simp [c1RescaleCLM_comp_inv z₀.re z₀.im hy0 ψ, φ]
  rw [hEq] at hI
  have hyc : ((z₀.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  rw [hI]; field_simp [hyc]; ring

private lemma isInTestBall_rescale {ε x y : ℝ} (hy : y ≠ 0) {φ : 𝓓((⊤ : Opens ℝ), ℝ)} :
    IsInTestBall ε (C1VanishingMap.rescaleAffine x y φ) ↔ IsInTestBall ε φ := by
  rw [isInTestBall_iff, isInTestBall_iff, C1VanishingMap.derivNorm_rescale_affine hy]

private lemma coe_act_idAddTest_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) (z₀ : ℍ) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ) :
    let ψ := C1VanishingMap.rescaleAffine (-z₀.re / z₀.im) z₀.im⁻¹ φ
    have hψ : IsInTestBall ε₀ ψ := (isInTestBall_rescale (inv_ne_zero z₀.im_pos.ne')).mpr hφ
    (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I : ℂ) =
      Complex.I + (z₀.im : ℂ)⁻¹ *
        ((E (idAddTest ψ ((isInTestBall_iff.mp hψ).trans hε₀.2)) z₀ : ℂ) - (z₀ : ℂ)) := by
  intro ψ hψ; have hy0 : z₀.im ≠ 0 := z₀.im_pos.ne'
  have hI := coe_act_idAddC1_at_I hE z₀ (C1VanishingMap.ofTestFunction φ)
    (by simpa only [← C1VanishingMap.derivNorm_def] using (isInTestBall_iff.mp hφ).trans hε₀.2)
  have hres :
      idAddC1 (c1RescaleCLM (-z₀.re / z₀.im) z₀.im⁻¹ (inv_ne_zero hy0)
          (C1VanishingMap.ofTestFunction φ))
          (by simpa only [norm_derivC0_c1RescaleCLM, ← C1VanishingMap.derivNorm_def] using
            (isInTestBall_iff.mp hφ).trans hε₀.2) =
        idAddTest ψ ((isInTestBall_iff.mp hψ).trans hε₀.2) := by
    ext t; simp only [idAddC1_apply, c1RescaleCLM_apply, C1VanishingMap.ofTestFunction_apply,
      idAddTest_apply, ψ, C1VanishingMap.rescaleAffine_apply]
  have hid : idAddC1 (C1VanishingMap.ofTestFunction φ)
      (by simpa only [← C1VanishingMap.derivNorm_def] using (isInTestBall_iff.mp hφ).trans hε₀.2) =
      idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2) := rfl
  rw [hid, hres] at hI
  have hz₀ : ((z₀ : ℂ) - (z₀.re : ℂ)) = (z₀.im : ℂ) * Complex.I :=
    Complex.ext (by simp [UpperHalfPlane.coe_re]) (by simp [UpperHalfPlane.coe_im])
  have hyc : ((z₀.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  rw [hI, show (E (idAddTest ψ _) z₀ : ℂ) - (z₀.re : ℂ) =
      (z₀.im : ℂ) * Complex.I + ((E (idAddTest ψ _) z₀ : ℂ) - (z₀ : ℂ)) by rw [← hz₀]; ring,
    mul_add, ← mul_assoc]
  field_simp [hyc]

/-- Remark 1 (`\label{rem: z_0}`) for Theorem 1: linearity of `E` on `id + ℬ_∞(ε₀)` at `z₀ : ℍ`
reduces to linearity on `id + ℬ_∞(ε₀)` at `UpperHalfPlane.I`. -/
theorem linear_at_I_of_linear_at_pt {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) {z₀ : ℍ} {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ}
    (hlin : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) z₀ : ℂ) = (z₀ : ℂ) + Λ φ) :
    ∃ Λ' : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ,
      ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
        (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I : ℂ) =
          Complex.I + Λ' φ := by
  refine ⟨{
      toFun := fun φ ↦
        (z₀.im : ℂ)⁻¹ * Λ (C1VanishingMap.rescaleAffine (-z₀.re / z₀.im) z₀.im⁻¹ φ)
      map_add' := fun _ _ ↦ by simp only [rescaleAffine_add, map_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [rescaleAffine_smul, map_smul, Complex.real_smul, RingHom.id_apply]; ring },
    fun φ hφ ↦ ?_⟩
  rw [coe_act_idAddTest_at_I hE z₀ hε₀ φ hφ,
    hlin _ ((isInTestBall_rescale (inv_ne_zero z₀.im_pos.ne')).mpr hφ)]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, add_sub_cancel_left]

/-- Shifted continuous linear functional `ψ ↦ y₀⁻¹ * Λ (t ↦ y₀ * ψ ((t - x₀) / y₀))`
associated with Remark 1 (`\label{rem: z_0}`) at `z₀ = x₀ + i y₀`. -/
noncomputable def shiftCLM (z₀ : ℍ) (Λ : C1VanishingMap →L[ℝ] ℂ) : C1VanishingMap →L[ℝ] ℂ :=
  (z₀.im⁻¹ : ℝ) •
    (Λ.comp (c1RescaleCLM (-z₀.re / z₀.im) z₀.im⁻¹ (inv_ne_zero z₀.im_pos.ne')))

lemma shiftCLM_apply (z₀ : ℍ) (Λ : C1VanishingMap →L[ℝ] ℂ) (ψ : C1VanishingMap) :
    shiftCLM z₀ Λ ψ =
      (z₀.im : ℂ)⁻¹ *
        Λ (c1RescaleCLM (-z₀.re / z₀.im) z₀.im⁻¹ (inv_ne_zero z₀.im_pos.ne') ψ) := by
  simp only [shiftCLM, smul_apply, ContinuousLinearMap.comp_apply, Complex.real_smul,
    Complex.ofReal_inv]

/-- Recovering `Λ = nortonSullivanLinear a α hα z₀` from
`shiftCLM z₀ Λ = nortonSullivanLinear a α hα UpperHalfPlane.I`. -/
theorem eq_nortonSullivanLinear_of_shiftCLM_eq {z₀ : ℍ} {Λ : C1VanishingMap →L[ℝ] ℂ}
    {a α : ℝ} {hα : 0 ≤ α}
    (hshift : shiftCLM z₀ Λ = nortonSullivanLinear a α hα UpperHalfPlane.I) :
    Λ = nortonSullivanLinear a α hα z₀ := by
  ext ψ; have hy0 : z₀.im ≠ 0 := z₀.im_pos.ne'
  have hyc : ((z₀.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  have h1 := congrArg (fun L : C1VanishingMap →L[ℝ] ℂ ↦ L (c1RescaleCLM z₀.re z₀.im hy0 ψ)) hshift
  rw [shiftCLM_apply, c1RescaleCLM_comp_inv] at h1
  rw [← nortonSullivanLinear_rescale a α hα z₀ ψ, ← h1]; field_simp [hyc]

/-- Remark 1 (`\label{rem: z_0}`) for Theorem 2: the weak differentiability condition at `z₀ : ℍ`
reduces to `UpperHalfPlane.I` with shifted bounded linear functional `shiftCLM z₀ Λ` and quadratic
remainder bound preserved. -/
theorem linear_weak_at_I_of_linear_weak_at_pt {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) {z₀ : ℍ} {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hlin : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) z₀ : ℂ) =
        (z₀ : ℂ) + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), IsInTestBall ε φ → ‖R φ‖ ≤ c * C1VanishingMap.derivNorm φ ^ 2) :
    let R' : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ :=
      fun φ ↦ (z₀.im : ℂ)⁻¹ * R (C1VanishingMap.rescaleAffine (-z₀.re / z₀.im) z₀.im⁻¹ φ)
    (∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I : ℂ) =
        Complex.I + shiftCLM z₀ Λ (C1VanishingMap.ofTestFunction φ) + R' φ) ∧
      (∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        IsInTestBall ε φ → ‖R' φ‖ ≤ c * C1VanishingMap.derivNorm φ ^ 2) := by
  intro R'; have hy0 : z₀.im ≠ 0 := z₀.im_pos.ne'
  refine ⟨fun φ hφ ↦ ?_, fun c hc ↦ ?_⟩
  · rw [coe_act_idAddTest_at_I hE z₀ hε₀ φ hφ,
      hlin _ ((isInTestBall_rescale (inv_ne_zero hy0)).mpr hφ), shiftCLM_apply,
      ← ofTestFunction_rescaleAffine (-z₀.re / z₀.im) z₀.im⁻¹ (inv_ne_zero hy0) φ]
    dsimp [R']; ring
  · obtain ⟨ε, hε, hRε⟩ := hR (c * z₀.im) (mul_pos hc z₀.im_pos)
    refine ⟨ε, hε, fun φ hφ ↦ ?_⟩
    have hbd := hRε _ ((isInTestBall_rescale (x := -z₀.re / z₀.im) (inv_ne_zero hy0)).mpr hφ)
    rw [C1VanishingMap.derivNorm_rescale_affine (inv_ne_zero hy0)] at hbd
    dsimp [R']; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z₀.im_pos]
    exact (mul_le_mul_of_nonneg_left hbd (inv_pos.mpr z₀.im_pos).le).trans_eq (by field_simp [hy0])

end Remark1

/-! ### 3. Lemma 1 (`\label{lem}`): Agreement Near the Identity Implies Global Agreement -/

section Lemma1

/-- Lemma 1 (`\label{lem}`): Two admissible extensions `E₁, E₂ ∈ 𝒜` that agree on all
`f ∈ BL₊(ℝ)` with `‖f' - 1‖_∞ < ε₀` (for some `ε₀ ∈ (0, 1)`) coincide everywhere. -/
theorem eq_of_eq_on_derivSubOneNorm_lt {E₁ E₂ : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE₁ : IsAdmissibleExtension E₁) (hE₂ : IsAdmissibleExtension E₂)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : ∀ f : BiLipschitzC1, derivSubOneNorm f < ε₀ → E₁ f = E₂ f) :
    E₁ = E₂ := by
  set q : ℝ := 1 + ε₀ / 2
  have hq_gt_one : 1 < q := by dsimp [q]; linarith [hε₀.1]
  have hq_pos : 0 < q := lt_trans zero_lt_one hq_gt_one
  have hq_inv : 1 - q⁻¹ < ε₀ := by
    have h2 : 2 + ε₀ ≠ 0 := by linarith [hε₀.1]
    rw [show 1 - q⁻¹ = (ε₀ / 2) / q by dsimp [q]; field_simp [h2]; ring]
    exact (div_le_self (by linarith [hε₀.1]) hq_gt_one.le).trans_lt (by linarith [hε₀.1])
  have hP3₁ := (isAdmissibleExtension_iff.mp hE₁).2.2.1
  have hP3₂ := (isAdmissibleExtension_iff.mp hE₂).2.2.1
  have hstep : ∀ (n : ℕ) (g : BiLipschitzC1),
      (∀ x : ℝ, (q ^ n)⁻¹ ≤ deriv g x ∧ deriv g x ≤ q ^ n) → E₁ g = E₂ g := by
    intro n; induction n with
    | zero =>
      intro g hg; refine heq g (derivSubOneNorm_lt_iff.mpr ⟨0, hε₀.1, fun x ↦ ?_⟩)
      have hx := hg x; simp only [pow_zero, inv_one] at hx
      rw [show deriv g x = 1 from le_antisymm hx.2 hx.1, sub_self, abs_zero]
    | succ n ih =>
      intro g hg; set α : ℝ := ((n : ℝ) + 1)⁻¹; have hα_pos : 0 < α := inv_pos.mpr (by positivity)
      set u : ℝ → ℝ := fun t ↦ (deriv g t) ^ α
      have hu_cont : Continuous u :=
        g.continuous_deriv.rpow_const fun t ↦ Or.inl (g.deriv_pos t).ne'
      set g₁Fun : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, u t
      have hg₁_hasDeriv : ∀ x : ℝ, HasDerivAt g₁Fun (u x) x := fun x ↦
        intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 x)
          (hu_cont.stronglyMeasurableAtFilter _ _) hu_cont.continuousAt
      have hg₁_deriv : ∀ x : ℝ, deriv g₁Fun x = (deriv g x) ^ α := fun x ↦ (hg₁_hasDeriv x).deriv
      have hg₁_c1 : ContDiff ℝ 1 g₁Fun := contDiff_one_iff_deriv.mpr
        ⟨fun x ↦ (hg₁_hasDeriv x).differentiableAt, by simpa only [funext hg₁_deriv] using hu_cont⟩
      have hqn_pos : 0 < q ^ (n + 1) := pow_pos hq_pos (n + 1)
      have hpow_top : (q ^ (n + 1)) ^ α = q := by
        rw [← Real.rpow_natCast q (n + 1), ← Real.rpow_mul hq_pos.le,
          show (((n + 1 : ℕ) : ℝ)) * α = 1 by push_cast; dsimp [α]; field_simp, Real.rpow_one]
      have hpow_bot : ((q ^ (n + 1))⁻¹) ^ α = q⁻¹ := by rw [Real.inv_rpow hqn_pos.le, hpow_top]
      have hg₁_bd : ∀ x : ℝ, q⁻¹ ≤ deriv g₁Fun x ∧ deriv g₁Fun x ≤ q := fun x ↦ by
        rw [hg₁_deriv x]
        exact ⟨hpow_bot ▸ Real.rpow_le_rpow (inv_pos.mpr hqn_pos).le (hg x).1 hα_pos.le,
          hpow_top ▸ Real.rpow_le_rpow (g.deriv_pos x).le (hg x).2 hα_pos.le⟩
      let g₁ : BiLipschitzC1 :=
        ⟨g₁Fun, isBiLipschitzC1_iff.mpr ⟨hg₁_c1, q⁻¹, q, inv_pos.mpr hq_pos, hg₁_bd⟩⟩
      have hE_g₁ : E₁ g₁ = E₂ g₁ := heq g₁ (derivSubOneNorm_lt_iff.mpr
        ⟨max (q - 1) (1 - q⁻¹), max_lt (by dsimp [q]; linarith [hε₀.1]) hq_inv, fun x ↦ by
          have hx : q⁻¹ ≤ deriv g₁ x ∧ deriv g₁ x ≤ q := hg₁_bd x
          exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, le_max_left (q - 1) (1 - q⁻¹)],
            by linarith [hx.1, le_max_right (q - 1) (1 - q⁻¹)]⟩⟩)
      let h : BiLipschitzC1 := g * g₁⁻¹
      have hh_bd : ∀ y : ℝ, (q ^ n)⁻¹ ≤ deriv h y ∧ deriv h y ≤ q ^ n := fun y ↦ by
        set x := g₁⁻¹ y
        have hder_comp : deriv h y * deriv g₁ x = deriv g x := by
          have := congrArg (fun fn : ℝ → ℝ ↦ deriv fn x)
            (show (h : ℝ → ℝ) ∘ (g₁ : ℝ → ℝ) = (g : ℝ → ℝ) by ext t; simp [h])
          rw [deriv_comp x (h.differentiable _) (g₁.differentiable _)] at this
          simpa [x] using this
        have hg₁x_eq : deriv g₁ x = (deriv g x) ^ α := hg₁_deriv x
        rw [← eq_div_iff (g₁.deriv_pos x).ne', hg₁x_eq] at hder_comp
        nth_rw 1 [← Real.rpow_one (deriv g x)] at hder_comp
        rw [← Real.rpow_sub (g.deriv_pos x)] at hder_comp
        have h1α : 0 ≤ 1 - α :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        have htop : (q ^ (n + 1)) ^ (1 - α) = q ^ n := by
          rw [← Real.rpow_natCast q (n + 1), ← Real.rpow_mul hq_pos.le,
            show ((n + 1 : ℕ) : ℝ) * (1 - α) = (n : ℝ) by push_cast; dsimp [α]; field_simp; ring,
            Real.rpow_natCast]
        have hbot : ((q ^ (n + 1))⁻¹) ^ (1 - α) = (q ^ n)⁻¹ := by
          rw [Real.inv_rpow hqn_pos.le, htop]
        rw [hder_comp]
        exact ⟨hbot ▸ Real.rpow_le_rpow (inv_pos.mpr hqn_pos).le (hg x).1 h1α,
          htop ▸ Real.rpow_le_rpow (g.deriv_pos x).le (hg x).2 h1α⟩
      have hE_h : E₁ h = E₂ h := ih h hh_bd
      ext z; rw [show g = h * g₁ by simp [h], hP3₁ h g₁ z, hP3₂ h g₁ z, hE_g₁, hE_h]
  ext f z; obtain ⟨b, B, hb, hbd⟩ := f.exists_deriv_bounds
  set L : ℝ := max (max B b⁻¹) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb_inv : L⁻¹ ≤ b := (inv_le_comm₀ hb hL_pos).mp ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually
    (eventually_ge_atTop L) |>.exists
  exact hstep n f (fun x ↦ ⟨(inv_le_inv₀ (pow_pos hq_pos n) hL_pos).mpr hn |>.trans
      (hb_inv.trans (hbd x).1),
    (hbd x).2.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hn)⟩) ▸ rfl

end Lemma1

/-! ### 4. Bounded Extension of `Λ` from `𝓓(⊤, ℝ)` to `C1VanishingMap` -/

section BoundedExtension

private lemma bddAbove_of_tendsto_real {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, u n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  set M₀ := (Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) u
  refine ⟨max (max a 0 + 1) M₀, le_trans (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' u (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · have hd := (Real.dist_eq _ _ ▸ hN n (by omega)).le
    exact le_trans (by linarith [(abs_le.mp hd).2, le_max_left a 0]) (le_max_left _ _)

private lemma tendsto_linear_of_tendsto_ofTestFunction {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ}
    (hlin : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I : ℂ) =
        Complex.I + Λ φ)
    {un : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)} {u : C1VanishingMap}
    (hlim : Tendsto (fun n ↦ C1VanishingMap.ofTestFunction (un n)) atTop (𝓝 u))
    {M : ℝ} (hM : 0 < M) (hun : ∀ n, C1VanishingMap.derivNorm (un n) < ε₀ * M)
    (hu : ‖u.derivC0‖ < ε₀ * M) :
    Tendsto (fun n ↦ Λ (un n)) atTop (𝓝 ((M : ℂ) * ((E (idAddC1 (M⁻¹ • u) (by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
          inv_mul_lt_iff₀ hM, mul_one]
        exact hu.trans ((mul_lt_mul_of_pos_right hε₀.2 hM).trans_eq (one_mul M))))
      UpperHalfPlane.I : ℂ) - Complex.I))) := by
  have hP4 := (isAdmissibleExtension_iff.mp hE).2.2.2
  have hM_inv : 0 < M⁻¹ := inv_pos.mpr hM
  have hball : ∀ n, IsInTestBall ε₀ (M⁻¹ • un n) := fun n ↦ by
    rw [isInTestBall_iff, C1VanishingMap.derivNorm_smul, abs_of_pos hM_inv, inv_mul_lt_iff₀ hM]
    simpa only [mul_comm M ε₀] using hun n
  have hu_lt : ‖(M⁻¹ • u).derivC0‖ < 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hM_inv, inv_mul_lt_iff₀ hM, mul_one]
    exact hu.trans ((mul_lt_mul_of_pos_right hε₀.2 hM).trans_eq (one_mul M))
  have hbl : TendstoBLPlus
      (fun n ↦ idAddTest (M⁻¹ • un n) ((isInTestBall_iff.mp (hball n)).trans hε₀.2))
      (idAddC1 (M⁻¹ • u) hu_lt) :=
    tendstoBLPlus_idAddC1
      (fun n ↦ by simpa only [← C1VanishingMap.derivNorm_def] using
        (isInTestBall_iff.mp (hball n)).trans hε₀.2)
      hu_lt (by simpa only [Function.comp_def, map_smul] using
        (continuous_const_smul M⁻¹).continuousAt.tendsto.comp hlim)
  refine (tendsto_const_nhds.mul
      (((UpperHalfPlane.continuous_coe.tendsto _).comp (hP4 _ _ hbl UpperHalfPlane.I)).sub
        tendsto_const_nhds)).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [hlin (M⁻¹ • un n) (hball n), add_sub_cancel_left, map_smul, Complex.real_smul]
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  push_cast; field_simp [hMc]

private lemma exists_limit_linear_of_tendsto {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ}
    (hlin : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I : ℂ) =
        Complex.I + Λ φ)
    {un : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)} {u : C1VanishingMap}
    (hlim : Tendsto (fun n ↦ C1VanishingMap.ofTestFunction (un n)) atTop (𝓝 u)) :
    ∃ z : ℂ, Tendsto (fun n ↦ Λ (un n)) atTop (𝓝 z) ∧
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), u = C1VanishingMap.ofTestFunction φ → z = Λ φ) := by
  have hnorm : Tendsto (fun n ↦ C1VanishingMap.derivNorm (un n)) atTop (𝓝 ‖u.derivC0‖) := by
    simpa only [Function.comp_def, C1VanishingMap.derivC0CLM_apply,
        C1VanishingMap.derivNorm_def] using
      (C1VanishingMap.derivC0CLM.continuous.norm.tendsto u).comp hlim
  obtain ⟨C, _, hC⟩ := bddAbove_of_tendsto_real hnorm
  set K := max C ‖u.derivC0‖; set M := max 1 (ε₀⁻¹ * (K + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hεM : K < ε₀ * M := (lt_add_one K).trans_le ((inv_mul_le_iff₀ hε₀.1).mp (le_max_right _ _))
  refine ⟨_, tendsto_linear_of_tendsto_ofTestFunction hE hε₀ hlin hlim hM_pos
    (fun k ↦ (hC k).trans_lt ((le_max_left _ _).trans_lt hεM))
    ((le_max_right _ _).trans_lt hεM), fun φ hu ↦ ?_⟩
  subst hu
  have hball_φ : IsInTestBall ε₀ (M⁻¹ • φ) := by
    rw [isInTestBall_iff, C1VanishingMap.derivNorm_smul, abs_of_pos (inv_pos.mpr hM_pos),
      inv_mul_lt_iff₀ hM_pos]
    exact (by simpa only [C1VanishingMap.derivNorm_def] using le_max_right C _ :
      C1VanishingMap.derivNorm φ ≤ K).trans_lt (mul_comm ε₀ M ▸ hεM)
  have hid :
      idAddC1 (M⁻¹ • C1VanishingMap.ofTestFunction φ) (by
          rw [map_smul, norm_smul, Real.norm_eq_abs, ← C1VanishingMap.derivNorm_def,
            ← C1VanishingMap.derivNorm_smul]
          exact (isInTestBall_iff.mp hball_φ).trans hε₀.2) =
        idAddTest (M⁻¹ • φ) ((isInTestBall_iff.mp hball_φ).trans hε₀.2) := by ext t; simp
  rw [hid, hlin _ hball_φ, add_sub_cancel_left, map_smul, Complex.real_smul]
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  push_cast; field_simp [hMc]

/-- Section 2 bounded extension lemma (`FinalBGOM.tex`, lines 655–687): any `ℝ`-linear functional
`Λ : 𝓓(⊤, ℝ) →ₗ[ℝ] ℂ` satisfying `E (id + φ)(i) = i + Λ φ` on `ℬ_∞(ε₀)` extends uniquely to a
continuous linear functional `Λtilde : C1VanishingMap →L[ℝ] ℂ` satisfying
`E (id + ψ)(i) = i + Λtilde ψ` for all `ψ ∈ C¹₀(ℝ)` with `‖ψ'‖_∞ < ε₀`. -/
theorem exists_unique_c1VanishingCLM_of_linear_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ}
    (hlin : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      (E (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I : ℂ) =
        Complex.I + Λ φ) :
    ∃! Λtilde : C1VanishingMap →L[ℝ] ℂ,
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), Λtilde (C1VanishingMap.ofTestFunction φ) = Λ φ) ∧
      (∀ (ψ : C1VanishingMap) (hψ : ‖ψ.derivC0‖ < ε₀),
        (E (idAddC1 ψ (hψ.trans hε₀.2)) UpperHalfPlane.I : ℂ) = Complex.I + Λtilde ψ) := by
  obtain ⟨η, χ, hη_nonneg, hη_int, hη_supp, hχ_one, _⟩ :=
    C1VanishingMap.exists_mollifier_and_cutoff_testFunctions
  let mollLin : ℝ → C1VanishingMap →ₗ[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) := fun T ↦
    { toFun := C1VanishingMap.mollifyCutoff η χ T
      map_add' := C1VanishingMap.mollifyCutoff_add η χ T
      map_smul' := fun c ψ ↦ C1VanishingMap.mollifyCutoff_smul η χ T c ψ }
  let ΛT_lin : ℝ → C1VanishingMap →ₗ[ℝ] ℂ := fun T ↦ Λ.comp (mollLin T)
  have hΛT_cont : ∀ T : ℝ, Continuous (ΛT_lin T) := fun T ↦
    continuous_iff_seqContinuous.mpr fun ψn ψ hψ ↦ by
      have hlim : Tendsto
          (fun n ↦ C1VanishingMap.ofTestFunction (C1VanishingMap.mollifyCutoff η χ T (ψn n)))
          atTop (𝓝 (C1VanishingMap.ofTestFunction (C1VanishingMap.mollifyCutoff η χ T ψ))) := by
        simpa only [Function.comp_def, ← C1VanishingMap.mollifyCutoffCLM_apply] using
          ((C1VanishingMap.mollifyCutoffCLM η χ T).continuous.tendsto ψ).comp hψ
      obtain ⟨z, hz_tend, hz_eq⟩ := exists_limit_linear_of_tendsto hE hε₀ hlin hlim
      change Tendsto (fun n ↦ ΛT_lin T (ψn n)) atTop (𝓝 (ΛT_lin T ψ))
      rw [show (fun n ↦ ΛT_lin T (ψn n)) = fun n ↦ Λ (C1VanishingMap.mollifyCutoff η χ T (ψn n))
        from rfl]
      simpa only [ΛT_lin, LinearMap.comp_apply, mollLin, LinearMap.coe_mk, AddHom.coe_mk,
        ← hz_eq _ rfl] using hz_tend
  let Λk : ℕ → C1VanishingMap →L[ℝ] ℂ := fun k ↦
    { ΛT_lin ((k : ℝ) + 1) with cont := hΛT_cont ((k : ℝ) + 1) }
  have hk_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hconv : ∀ ψ : C1VanishingMap, ∃ z : ℂ, Tendsto (fun k ↦ Λk k ψ) atTop (𝓝 z) := fun ψ ↦
    let ⟨z, hz, _⟩ := exists_limit_linear_of_tendsto hE hε₀ hlin
      ((C1VanishingMap.tendsto_ofTestFunction_mollifyCutoff hη_nonneg hη_int hη_supp hχ_one
        ψ).comp hk_atTop)
    ⟨z, hz⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus (fun ψ ↦ by
    obtain ⟨z, hz⟩ := hconv ψ; obtain ⟨C, _, hC⟩ := bddAbove_of_tendsto_real hz.norm
    exact ⟨C, hC⟩)
  let Lfun : C1VanishingMap → ℂ := fun ψ ↦ (hconv ψ).choose
  have hL_tend : ∀ ψ : C1VanishingMap, Tendsto (fun k ↦ Λk k ψ) atTop (𝓝 (Lfun ψ)) :=
    fun ψ ↦ (hconv ψ).choose_spec
  let Λtilde : C1VanishingMap →L[ℝ] ℂ := LinearMap.mkContinuous
    { toFun := Lfun
      map_add' := fun ψ₁ ψ₂ ↦ tendsto_nhds_unique (hL_tend (ψ₁ + ψ₂))
        (by simpa only [map_add] using (hL_tend ψ₁).add (hL_tend ψ₂))
      map_smul' := fun c ψ ↦ tendsto_nhds_unique (hL_tend (c • ψ))
        (by simpa only [RingHom.id_apply, map_smul] using (hL_tend ψ).const_smul c) }
    (max C' 0) fun ψ ↦ le_of_tendsto (hL_tend ψ).norm (Eventually.of_forall fun k ↦
      (Λk k).le_opNorm ψ |>.trans (mul_le_mul_of_nonneg_right
        ((hC' k).trans (le_max_left _ _)) (norm_nonneg ψ)))
  have hΛtilde_φ : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), Λtilde (C1VanishingMap.ofTestFunction φ) = Λ φ :=
    fun φ ↦ by
      obtain ⟨z, hz_tend, hz_eq⟩ := exists_limit_linear_of_tendsto hE hε₀ hlin
        ((C1VanishingMap.tendsto_ofTestFunction_mollifyCutoff hη_nonneg hη_int hη_supp hχ_one
          (C1VanishingMap.ofTestFunction φ)).comp hk_atTop)
      change Lfun (C1VanishingMap.ofTestFunction φ) = Λ φ; rw [← hz_eq φ rfl]
      exact tendsto_nhds_unique (hL_tend (C1VanishingMap.ofTestFunction φ)) hz_tend
  refine ⟨Λtilde, ⟨hΛtilde_φ, fun ψ hψ ↦ ?_⟩, fun Λ' ⟨hΛ'φ, _⟩ ↦
    C1VanishingMap.continuousLinearMap_ext fun φ ↦ (hΛ'φ φ).trans (hΛtilde_φ φ).symm⟩
  have hlim := (C1VanishingMap.tendsto_ofTestFunction_mollifyCutoff hη_nonneg hη_int hη_supp
    hχ_one ψ).comp hk_atTop
  have hnorm : Tendsto
      (fun k : ℕ ↦ C1VanishingMap.derivNorm (C1VanishingMap.mollifyCutoff η χ ((k : ℝ) + 1) ψ))
      atTop (𝓝 ‖ψ.derivC0‖) := by
    simpa only [Function.comp_def, C1VanishingMap.derivC0CLM_apply, C1VanishingMap.derivNorm_def]
      using (C1VanishingMap.derivC0CLM.continuous.norm.tendsto ψ).comp hlim
  obtain ⟨N, hN⟩ := (hnorm.eventually (gt_mem_nhds hψ)).exists_forall_of_atTop
  have hlim_val := tendsto_linear_of_tendsto_ofTestFunction hE hε₀ hlin
    (by simpa only [Function.comp_def] using hlim.comp (tendsto_add_atTop_nat N) :
      Tendsto (fun k : ℕ ↦ C1VanishingMap.ofTestFunction
        (C1VanishingMap.mollifyCutoff η χ (((k + N : ℕ) : ℝ) + 1) ψ)) atTop (𝓝 ψ))
    zero_lt_one (fun k ↦ by simpa only [mul_one] using hN (k + N) (Nat.le_add_left N k))
    (by simpa only [mul_one] using hψ)
  have hE_eq :
      E (idAddC1 ((1 : ℝ)⁻¹ • ψ) (by simpa using hψ.trans hε₀.2)) UpperHalfPlane.I =
        E (idAddC1 ψ (hψ.trans hε₀.2)) UpperHalfPlane.I := by congr 1; ext t; simp
  rw [hE_eq, Complex.ofReal_one, one_mul] at hlim_val
  have hL_eq : Lfun ψ = (E (idAddC1 ψ (hψ.trans hε₀.2)) UpperHalfPlane.I : ℂ) - Complex.I :=
    tendsto_nhds_unique ((hL_tend ψ).comp (tendsto_add_atTop_nat N)) hlim_val
  change (E (idAddC1 ψ (hψ.trans hε₀.2)) UpperHalfPlane.I : ℂ) = Complex.I + Lfun ψ
  rw [hL_eq]; ring

end BoundedExtension

/-! ### 5. Cutoff-to-`BL₊` Gluing Approximation -/

section Gluing

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private lemma unitBump_deriv_eq_zero_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    deriv (unitBump : ℝ → ℝ) u = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun _ ↦ unitBump.le_one.trans_eq
    (unitBump.one_of_mem_closedBall
      (by simpa [Real.closedBall_eq_Icc, unitBump] using abs_le.mp hu)).symm)

private lemma unitBump_deriv_eq_zero_of_two_le_abs {u : ℝ} (hu : 2 ≤ |u|) :
    deriv (unitBump : ℝ → ℝ) u = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun _ ↦
    (Function.notMem_support.mp (by
      rw [unitBump.support_eq, mem_ball_zero_iff, Real.norm_eq_abs]
      dsimp [unitBump]; linarith) : unitBump u = 0).symm ▸ unitBump.nonneg)

private lemma exists_bound_deriv_unitBump :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ u : ℝ, |deriv (unitBump : ℝ → ℝ) u| ≤ Cb := by
  have hcont : Continuous fun u ↦ |deriv (unitBump : ℝ → ℝ) u| :=
    (unitBump.contDiff.continuous_deriv le_rfl).abs
  obtain ⟨u₀, -, hu₀⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_two⟩ hcont.continuousOn
  refine ⟨max |deriv (unitBump : ℝ → ℝ) u₀| 1, le_max_right _ _, fun u ↦ ?_⟩
  by_cases hu : |u| ≤ 2
  · exact (hu₀ (by simpa [mem_closedBall, Real.dist_eq] using hu)).trans (le_max_left _ _)
  · rw [unitBump_deriv_eq_zero_of_two_le_abs (not_le.mp hu).le, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

private noncomputable def dyadicCutoff (K : ℕ) (T x : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, unitBump (x / ((2 : ℝ) ^ j * T))

private lemma contDiff_dyadicCutoff (K : ℕ) (T : ℝ) : ContDiff ℝ 1 (dyadicCutoff K T) :=
  contDiff_const.mul (ContDiff.sum fun _ _ ↦
    (unitBump.contDiff (n := 1)).comp (contDiff_id.div_const _))

private lemma dyadicCutoff_nonneg_le_one {K : ℕ} (hK : 1 ≤ K) (T x : ℝ) :
    0 ≤ dyadicCutoff K T x ∧ dyadicCutoff K T x ≤ 1 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  exact ⟨mul_nonneg (inv_nonneg.mpr hK_pos.le) (Finset.sum_nonneg fun _ _ ↦ unitBump.nonneg),
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ ↦ unitBump.le_one).trans_eq (by simp))
      (inv_nonneg.mpr hK_pos.le)).trans_eq (inv_mul_cancel₀ hK_pos.ne')⟩

private lemma dyadicCutoff_eq_one_of_abs_le {K : ℕ} (hK : 1 ≤ K) {T : ℝ} (hT : 0 < T)
    {x : ℝ} (hx : |x| ≤ T) : dyadicCutoff K T x = 1 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hterm : ∀ j ∈ Finset.range K, unitBump (x / ((2 : ℝ) ^ j * T)) = 1 := fun j _ ↦ by
    refine unitBump.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (pow_pos two_pos j) hT)]
    exact div_le_one_of_le₀ (hx.trans (le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))))
      (by positivity)
  rw [dyadicCutoff, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hK_pos.ne']

private lemma dyadicCutoff_eq_zero_of_le_abs {K : ℕ} {T : ℝ} (hT : 0 < T) {x : ℝ}
    (hx : (2 : ℝ) ^ K * T ≤ |x|) : dyadicCutoff K T x = 0 := by
  have hterm : ∀ j ∈ Finset.range K, unitBump (x / ((2 : ℝ) ^ j * T)) = 0 := fun j hj ↦
    Function.notMem_support.mp <| by
      rw [unitBump.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos (pow_pos two_pos j) hT)]
      have h2 : 2 * ((2 : ℝ) ^ j * T) ≤ |x| := by
        calc 2 * ((2 : ℝ) ^ j * T) = (2 : ℝ) ^ (j + 1) * T := by rw [pow_succ']; ring
          _ ≤ (2 : ℝ) ^ K * T :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj))
              hT.le
          _ ≤ |x| := hx
      change ¬ _ < 2; rwa [not_lt, le_div_iff₀ (mul_pos (pow_pos two_pos j) hT)]
  rw [dyadicCutoff, Finset.sum_congr rfl hterm, Finset.sum_const_zero, mul_zero]

private lemma deriv_dyadicCutoff_bounds {K : ℕ} (hK : 1 ≤ K) {T : ℝ} (hT : 0 < T)
    {Cb : ℝ} (hCb_pos : 0 ≤ Cb) (hCb : ∀ u : ℝ, |deriv (unitBump : ℝ → ℝ) u| ≤ Cb) (x : ℝ) :
    |deriv (dyadicCutoff K T) x| ≤ Cb / (K * T) ∧
      |x * deriv (dyadicCutoff K T) x| ≤ 2 * Cb / K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  set term : ℕ → ℝ := fun j ↦
    ((2 : ℝ) ^ j * T)⁻¹ * deriv (unitBump : ℝ → ℝ) (x / ((2 : ℝ) ^ j * T))
  have hder_eq : deriv (dyadicCutoff K T) x = (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, term j := by
    have hterm_deriv : ∀ j : ℕ, HasDerivAt (fun s ↦ unitBump (s / ((2 : ℝ) ^ j * T))) (term j) x :=
      fun j ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s / ((2 : ℝ) ^ j * T)) (1 / ((2 : ℝ) ^ j * T)) x :=
          (hasDerivAt_id x).div_const ((2 : ℝ) ^ j * T)
        rw [one_div] at h1
        simpa only [Function.comp_def, term, mul_comm] using
          ((((unitBump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp x h1)
    exact ((HasDerivAt.fun_sum fun j _ ↦ hterm_deriv j).const_mul (K : ℝ)⁻¹).deriv
  have hsupp_term : ∀ j : ℕ, term j ≠ 0 →
      (2 : ℝ) ^ j * T < |x| ∧ |x| < (2 : ℝ) ^ (j + 1) * T := fun j hj ↦ by
    have hdj : deriv (unitBump : ℝ → ℝ) (x / ((2 : ℝ) ^ j * T)) ≠ 0 := fun h0 ↦ by
      simp [term, h0] at hj
    have h1 : 1 < |x / ((2 : ℝ) ^ j * T)| :=
      not_le.mp fun hle ↦ hdj (unitBump_deriv_eq_zero_of_abs_le_one hle)
    have h2 : |x / ((2 : ℝ) ^ j * T)| < 2 :=
      not_le.mp fun hle ↦ hdj (unitBump_deriv_eq_zero_of_two_le_abs hle)
    have hden_pos : 0 < (2 : ℝ) ^ j * T := mul_pos (pow_pos two_pos j) hT
    rw [abs_div, abs_of_pos hden_pos, one_lt_div hden_pos] at h1
    rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos] at h2
    exact ⟨h1, h2.trans_eq (by rw [pow_succ']; ring)⟩
  have huniq : ∀ j₁ j₂ : ℕ, term j₁ ≠ 0 → term j₂ ≠ 0 → j₁ = j₂ := fun j₁ j₂ h1 h2 ↦ by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd ((hsupp_term j₂ h2).1.trans ((hsupp_term j₁ h1).2.trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hlt) hT.le))) (lt_irrefl _)
    · rfl
    · exact absurd ((hsupp_term j₁ h1).1.trans ((hsupp_term j₂ h2).2.trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hgt) hT.le))) (lt_irrefl _)
  rw [hder_eq]
  by_cases hex : ∃ j ∈ Finset.range K, term j ≠ 0
  · obtain ⟨j, hj_mem, hj_ne⟩ := hex
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by_contra fun hne ↦ hi (huniq i j hne hj_ne))
      (fun hnot ↦ absurd hj_mem hnot)]
    have hden_pos : 0 < (2 : ℝ) ^ j * T := mul_pos (pow_pos two_pos j) hT
    have h1 : |term j| ≤ T⁻¹ * Cb := by
      dsimp only [term]; rw [abs_mul, abs_inv, abs_of_pos hden_pos]
      exact mul_le_mul ((inv_le_inv₀ hden_pos hT).mpr
        (le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num)))) (hCb _) (abs_nonneg _)
        (inv_nonneg.mpr hT.le)
    have h2 : |x * term j| ≤ 2 * Cb := by
      dsimp only [term]; rw [← mul_assoc, abs_mul, abs_mul, abs_inv, abs_of_pos hden_pos]
      have hratio : |x| * ((2 : ℝ) ^ j * T)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
        exact (hsupp_term j hj_ne).2.le.trans_eq (by rw [pow_succ']; ring)
      exact mul_le_mul hratio (hCb _) (abs_nonneg _) zero_le_two
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_inv, abs_of_pos hK_pos]
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK_pos.le)).trans_eq (by ring)
    · rw [← mul_assoc, mul_comm x (K : ℝ)⁻¹, mul_assoc, abs_mul, abs_inv, abs_of_pos hK_pos]
      exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hK_pos.le)).trans_eq (by ring)
  · push Not at hex
    rw [Finset.sum_eq_zero hex, mul_zero, mul_zero, abs_zero]
    exact ⟨div_nonneg hCb_pos (mul_nonneg hK_pos.le hT.le),
      div_nonneg (mul_nonneg zero_le_two hCb_pos) hK_pos.le⟩

private lemma tendstoUniformlyOn_of_inv_nat {G : ℕ → ℝ → ℝ} {H : ℝ → ℝ}
    (hbd : ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ, |x| ≤ R → |G n x - H x| < 1 / ((n : ℝ) + 1)) :
    ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn G H atTop K := fun K hK ↦ by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N₁, hN₁⟩ := hbd R
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) δ hδ
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn x hx ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn) x
    (by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hR hx)
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
  rw [Real.dist_eq, abs_sub_comm]; exact h1.trans h2

/-- Approximation of any `f ∈ BL₊(ℝ)` with `‖f' - 1‖_∞ < ε₀ / 10` by a sequence `id + φₙ`
with `φₙ ∈ ℬ_∞(ε₀)` converging in `BL₊(ℝ)`. -/
theorem exists_testBall_tendstoBLPlus {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    {f : BiLipschitzC1} (hf : derivSubOneNorm f < ε₀ / 10) :
    ∃ (φn : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)) (hφn : ∀ n, IsInTestBall ε₀ (φn n)),
      TendstoBLPlus
        (fun n ↦ idAddTest (φn n) ((isInTestBall_iff.mp (hφn n)).trans hε₀.2)) f := by
  obtain ⟨Cb, hCb_ge_one, hCb⟩ := exists_bound_deriv_unitBump
  have hCb_pos : 0 < Cb := lt_of_lt_of_le zero_lt_one hCb_ge_one
  set r := derivSubOneNorm f; set K : ℕ := Nat.ceil (2 * Cb) + 1
  have hK_ge_one : 1 ≤ K := Nat.le_add_left 1 _
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK_ge_one)
  have hK_bd : 2 * Cb / K ≤ 1 :=
    (div_le_one hK_pos).mpr ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  set T₀ : ℝ := max 1 (10 * |f 0| * Cb / ε₀); set g : ℝ → ℝ := fun x ↦ f x - x
  have hg_c1 : ContDiff ℝ 1 g := f.contDiff.sub contDiff_id
  have hg_deriv : ∀ x : ℝ, deriv g x = deriv f x - 1 := fun x ↦
    ((f.differentiable x).hasDerivAt.sub (hasDerivAt_id x)).deriv
  have hg_deriv_bd : ∀ x : ℝ, |deriv g x| ≤ r := fun x ↦
    hg_deriv x ▸ abs_deriv_sub_one_le_derivSubOneNorm f x
  have hg_val_bd : ∀ x : ℝ, |g x| ≤ |f 0| + r * |x| := fun x ↦ by
    have hmvt : |g x - g 0| ≤ r * |x - 0| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hg_c1.differentiable one_ne_zero t)
          (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hg_deriv_bd t) convex_univ
          (mem_univ 0) (mem_univ x)
    rw [sub_zero, show g 0 = f 0 by simp [g]] at hmvt
    calc |g x| = |g x - f 0 + f 0| := by ring_nf
      _ ≤ |g x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ |f 0| + r * |x| := (add_le_add_left hmvt _).trans_eq (by ring)
  let hT : ℕ → C1VanishingMap := fun n ↦
    let T := T₀ + (n : ℝ) + 1; have hT_pos : 0 < T := by positivity
    { toFun := fun x ↦ g x * dyadicCutoff K T x
      contDiff' := hg_c1.mul (contDiff_dyadicCutoff K T)
      zero_at_infty' := tendsto_nhds_of_eventually_eq (mem_cocompact.mpr
        ⟨closedBall (0 : ℝ) ((2 : ℝ) ^ K * T), isCompact_closedBall _ _, fun x hx ↦ by
          change g x * dyadicCutoff K T x = 0
          rw [mem_compl_iff, mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hx
          rw [dyadicCutoff_eq_zero_of_le_abs hT_pos hx.le, mul_zero]⟩)
      deriv_zero_at_infty' := tendsto_nhds_of_eventually_eq (mem_cocompact.mpr
        ⟨closedBall (0 : ℝ) ((2 : ℝ) ^ K * T), isCompact_closedBall _ _, fun x hx ↦ by
          change deriv (fun s ↦ g s * dyadicCutoff K T s) x = 0
          have hev : (fun s ↦ g s * dyadicCutoff K T s) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isClosed_closedBall (α := ℝ)).isOpen_compl.mem_nhds hx] with s hs
            rw [mem_compl_iff, mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hs
            rw [dyadicCutoff_eq_zero_of_le_abs hT_pos hs.le, mul_zero]
          rw [hev.deriv_eq, deriv_const']⟩) }
  have hhT_deriv_bd : ∀ (n : ℕ) (x : ℝ), |deriv (hT n) x| ≤ 3 * ε₀ / 10 := fun n x ↦ by
    set T := T₀ + (n : ℝ) + 1; have hT_pos : 0 < T := by positivity
    have hprod : deriv (hT n) x =
        deriv g x * dyadicCutoff K T x + g x * deriv (dyadicCutoff K T) x := by
      change deriv (fun s ↦ g s * dyadicCutoff K T s) x = _
      exact ((hg_c1.differentiable one_ne_zero x).hasDerivAt.mul
        ((contDiff_dyadicCutoff K T).differentiable one_ne_zero x).hasDerivAt).deriv
    have hcut_bd := dyadicCutoff_nonneg_le_one hK_ge_one T x
    have hdcut_bd := deriv_dyadicCutoff_bounds hK_ge_one hT_pos hCb_pos.le hCb x
    have hf0_bd : |f 0| * (Cb / (K * T)) ≤ ε₀ / 10 := by
      have hT_ge : 10 * |f 0| * Cb / ε₀ ≤ T :=
        (le_max_right _ _).trans (le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg le_rfl (Nat.cast_nonneg n)) zero_le_one)
      have h3 : 10 * |f 0| * Cb ≤ ε₀ * (K * T) := ((div_le_iff₀ hε₀.1).mp hT_ge).trans <| by
        rw [mul_comm T ε₀]; exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hT_pos.le (by exact_mod_cast hK_ge_one)) hε₀.1.le
      rw [mul_div_assoc', div_le_iff₀ (mul_pos hK_pos hT_pos)]
      linarith [h3]
    have hterm1 : |deriv g x| * |dyadicCutoff K T x| ≤ r :=
      (mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hcut_bd.1], hcut_bd.2⟩)).trans (hg_deriv_bd x)
    have hterm2 : |g x| * |deriv (dyadicCutoff K T) x| ≤ |f 0| * (Cb / (K * T)) + r := by
      have hr0 : 0 ≤ r := derivSubOneNorm_nonneg f
      calc |g x| * |deriv (dyadicCutoff K T) x|
          ≤ (|f 0| + r * |x|) * |deriv (dyadicCutoff K T) x| :=
            mul_le_mul_of_nonneg_right (hg_val_bd x) (abs_nonneg _)
        _ = |f 0| * |deriv (dyadicCutoff K T) x| + r * |x * deriv (dyadicCutoff K T) x| := by
            rw [abs_mul]; ring
        _ ≤ |f 0| * (Cb / (K * T)) + r * (2 * Cb / K) := by gcongr; exacts [hdcut_bd.1, hdcut_bd.2]
        _ ≤ |f 0| * (Cb / (K * T)) + r * 1 := by gcongr
        _ = |f 0| * (Cb / (K * T)) + r := by ring
    rw [hprod]
    calc |deriv g x * dyadicCutoff K T x + g x * deriv (dyadicCutoff K T) x|
        ≤ |deriv g x| * |dyadicCutoff K T x| + |g x| * |deriv (dyadicCutoff K T) x| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ r + (|f 0| * (Cb / (K * T)) + r) := add_le_add hterm1 hterm2
      _ ≤ ε₀ / 10 + (ε₀ / 10 + ε₀ / 10) := add_le_add hf.le (add_le_add hf0_bd hf.le)
      _ = 3 * ε₀ / 10 := by ring
  have happrox : ∀ n : ℕ, ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      dist (C1VanishingMap.ofTestFunction φ) (hT n) < min (ε₀ / 5) (1 / ((n : ℝ) + 1)) :=
    fun n ↦ by
      obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp C1VanishingMap.denseRange_ofTestFunction (hT n)
        (min (ε₀ / 5) (1 / ((n : ℝ) + 1))) (lt_min (by linarith [hε₀.1]) (by positivity))
      exact ⟨φ, dist_comm (hT n) (C1VanishingMap.ofTestFunction φ) ▸ hφ⟩
  choose φn hφn_dist using happrox
  have hφn_half : ∀ n : ℕ, C1VanishingMap.derivNorm (φn n) < ε₀ / 2 := fun n ↦ by
    rw [C1VanishingMap.derivNorm_def]
    have hd : ‖(C1VanishingMap.ofTestFunction (φn n) - hT n).derivC0‖ < ε₀ / 5 :=
      (C1VanishingMap.norm_derivC0_le_norm _).trans_lt
        ((dist_eq_norm (C1VanishingMap.ofTestFunction (φn n)) (hT n) ▸
          hφn_dist n).trans_le (min_le_left _ _))
    have hh : ‖(hT n).derivC0‖ ≤ 3 * ε₀ / 10 :=
      (ZeroAtInftyContinuousMap.norm_le (by linarith [hε₀.1])).mpr fun x ↦ hhT_deriv_bd n x
    have hs : (C1VanishingMap.ofTestFunction (φn n) - hT n).derivC0 + (hT n).derivC0 =
        (C1VanishingMap.ofTestFunction (φn n)).derivC0 := by
      rw [← map_add C1VanishingMap.derivC0 (C1VanishingMap.ofTestFunction (φn n) - hT n) (hT n),
        sub_add_cancel]
    have htri :=
      hs ▸ norm_add_le (C1VanishingMap.ofTestFunction (φn n) - hT n).derivC0 (hT n).derivC0
    linarith
  refine ⟨φn, fun n ↦ isInTestBall_iff.mpr ((hφn_half n).trans (by linarith [hε₀.1])), ?_⟩
  rw [tendstoBLPlus_iff]
  refine ⟨tendstoUniformlyOn_of_inv_nat fun R ↦ ?_, tendstoUniformlyOn_of_inv_nat fun R ↦ ?_,
    1 - ε₀ / 2, 1 + ε₀ / 2, by linarith [hε₀.2], fun n x ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (max R 0)
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have hT₀_pos : 0 ≤ T₀ := zero_le_one.trans (le_max_left _ _)
    have hx_le : |x| ≤ T₀ + (n : ℝ) + 1 :=
      (hx.trans ((le_max_left R 0).trans (hN.trans (Nat.cast_le.mpr hn)))).trans
        (by linarith)
    have hh_eq : hT n x = f x - x := by
      change g x * dyadicCutoff K (T₀ + (n : ℝ) + 1) x = f x - x
      rw [dyadicCutoff_eq_one_of_abs_le hK_ge_one (by positivity) hx_le, mul_one]
    have h1 := (C1VanishingMap.ofTestFunction (φn n) - hT n).abs_apply_le_norm x
    have h2 := (dist_eq_norm (C1VanishingMap.ofTestFunction (φn n)) (hT n) ▸
      hφn_dist n).trans_le (min_le_right _ _)
    rw [idAddTest_apply, show x + φn n x - f x = φn n x - hT n x by rw [hh_eq]; ring]
    simpa [C1VanishingMap.coe_sub, Pi.sub_apply] using h1.trans_lt h2
  · obtain ⟨N, hN⟩ := exists_nat_ge (max R 0)
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have hT₀_pos : 0 ≤ T₀ := zero_le_one.trans (le_max_left _ _)
    have hx_lt : |x| < T₀ + (n : ℝ) + 1 :=
      (hx.trans ((le_max_left R 0).trans (hN.trans (Nat.cast_le.mpr hn)))).trans_lt
        (by linarith)
    have hh_deriv : deriv (hT n) x = deriv f x - 1 := by
      have hev : (hT n : ℝ → ℝ) =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx_lt)] with s hs
        change g s * dyadicCutoff K (T₀ + (n : ℝ) + 1) s = g s
        rw [dyadicCutoff_eq_one_of_abs_le hK_ge_one (by positivity) (abs_lt.mpr hs).le, mul_one]
      rw [hev.deriv_eq, hg_deriv]
    have h1 := (C1VanishingMap.ofTestFunction (φn n) - hT n).abs_deriv_le_norm x
    have h2 := (dist_eq_norm (C1VanishingMap.ofTestFunction (φn n)) (hT n) ▸
      hφn_dist n).trans_le (min_le_right _ _)
    have hsub : deriv (C1VanishingMap.ofTestFunction (φn n) - hT n) x =
        deriv (φn n) x - deriv (hT n) x :=
      deriv_sub ((C1VanishingMap.ofTestFunction (φn n)).differentiableAt x)
        ((hT n).differentiableAt x)
    rw [deriv_idAddTest, show 1 + deriv (φn n) x - deriv f x =
      deriv (φn n) x - deriv (hT n) x by rw [hh_deriv]; ring]
    exact hsub ▸ h1.trans_lt h2
  · have habs : |deriv (φn n) x| ≤ ε₀ / 2 :=
      (C1VanishingMap.abs_deriv_le_derivNorm (φn n) x).trans (hφn_half n).le
    rw [deriv_idAddTest]; exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

end Gluing

/-! ### 6. Reduction of Theorem 1 to Theorem 2 -/

section Reduction

/-- If two admissible extensions `E₁, E₂ ∈ 𝒜` agree on `id + ℬ_∞(ε₀)` at `UpperHalfPlane.I`,
then `E₁ = E₂` globally on `BL₊(ℝ)`. -/
theorem eq_of_eq_on_testBall_I {E₁ E₂ : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE₁ : IsAdmissibleExtension E₁) (hE₂ : IsAdmissibleExtension E₂)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      E₁ (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I =
        E₂ (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) UpperHalfPlane.I) :
    E₁ = E₂ := by
  have heq_all_z : ∀ (z : ℍ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : IsInTestBall ε₀ φ),
      E₁ (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) z =
        E₂ (idAddTest φ ((isInTestBall_iff.mp hφ).trans hε₀.2)) z := by
    intro z φ hφ
    have hφ_lt : ‖(C1VanishingMap.ofTestFunction φ).derivC0‖ < 1 := by
      simpa only [← C1VanishingMap.derivNorm_def] using (isInTestBall_iff.mp hφ).trans hε₀.2
    have hψ_ball : IsInTestBall ε₀ (C1VanishingMap.rescaleAffine z.re z.im φ) :=
      (isInTestBall_rescale z.im_pos.ne').mpr hφ
    have hEq_test :
        idAddC1 (c1RescaleCLM z.re z.im z.im_pos.ne' (C1VanishingMap.ofTestFunction φ))
            (by rwa [norm_derivC0_c1RescaleCLM]) =
          idAddTest (C1VanishingMap.rescaleAffine z.re z.im φ)
            ((isInTestBall_iff.mp hψ_ball).trans hε₀.2) := by
      ext t; simp only [idAddC1_apply, c1RescaleCLM_apply, C1VanishingMap.ofTestFunction_apply,
        idAddTest_apply, C1VanishingMap.rescaleAffine_apply]
    apply UpperHalfPlane.ext
    rw [idAddTest_eq_idAddC1, coe_act_idAddC1_at_pt hE₁ z (C1VanishingMap.ofTestFunction φ) hφ_lt,
      coe_act_idAddC1_at_pt hE₂ z (C1VanishingMap.ofTestFunction φ) hφ_lt, hEq_test, heq _ hψ_ball]
  have hP4₁ := (isAdmissibleExtension_iff.mp hE₁).2.2.2
  have hP4₂ := (isAdmissibleExtension_iff.mp hE₂).2.2.2
  refine eq_of_eq_on_derivSubOneNorm_lt hE₁ hE₂ (ε₀ := ε₀ / 10)
    ⟨by linarith [hε₀.1], by linarith [hε₀.2]⟩ fun f hf ↦ ?_
  obtain ⟨φn, hφn, hbl⟩ := exists_testBall_tendstoBLPlus hε₀ hf
  ext z; have h1 := hP4₁ _ _ hbl z
  have hcongr : (fun n ↦ E₁ (idAddTest (φn n) ((isInTestBall_iff.mp (hφn n)).trans hε₀.2)) z) =
      fun n ↦ E₂ (idAddTest (φn n) ((isInTestBall_iff.mp (hφn n)).trans hε₀.2)) z :=
    funext fun n ↦ heq_all_z z (φn n) (hφn n)
  rw [hcongr] at h1
  exact congrArg (UpperHalfPlane.coe : ℍ → ℂ) (tendsto_nhds_unique h1 (hP4₂ _ _ hbl z))

/-- If two admissible extensions `E₁, E₂ ∈ 𝒜` agree on `id + ψ` at `UpperHalfPlane.I` for all
`ψ ∈ C¹₀(ℝ)` with `‖ψ'‖_∞ < ε₀`, then `E₁ = E₂`. -/
theorem eq_of_eq_at_I_on_c1Vanishing {E₁ E₂ : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE₁ : IsAdmissibleExtension E₁) (hE₂ : IsAdmissibleExtension E₂)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : ∀ (ψ : C1VanishingMap) (hψ : ‖ψ.derivC0‖ < ε₀),
      E₁ (idAddC1 ψ (hψ.trans hε₀.2)) UpperHalfPlane.I =
        E₂ (idAddC1 ψ (hψ.trans hε₀.2)) UpperHalfPlane.I) :
    E₁ = E₂ :=
  eq_of_eq_on_testBall_I hE₁ hE₂ hε₀ fun φ hφ ↦
    heq (C1VanishingMap.ofTestFunction φ)
      (by simpa only [← C1VanishingMap.derivNorm_def] using isInTestBall_iff.mp hφ)

/-- Section 2 reduction theorem (`FinalBGOM.tex`, lines 689–693): if `E ∈ 𝒜` agrees up to
first order at `UpperHalfPlane.I` with `nortonSullivanLinear a α hα UpperHalfPlane.I` on
`{ψ ∈ C¹₀(ℝ) : ‖ψ'‖_∞ < ε₀}`, and `nortonSullivanMap a α hα` is admissible, then
`E = nortonSullivanMap a α hα`. -/
theorem eq_nortonSullivanMap_of_thm2_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) {a α : ℝ} (hα : 0 ≤ α)
    (hNS : IsAdmissibleExtension (nortonSullivanMap a α hα))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hlin : ∀ (ψ : C1VanishingMap) (hψ : ‖ψ.derivC0‖ < ε₀),
      (E (idAddC1 ψ (hψ.trans hε₀.2)) UpperHalfPlane.I : ℂ) =
        Complex.I + nortonSullivanLinear a α hα UpperHalfPlane.I ψ) :
    E = nortonSullivanMap a α hα := by
  refine eq_of_eq_at_I_on_c1Vanishing hE hNS hε₀ fun ψ hψ ↦ UpperHalfPlane.ext ?_
  rw [hlin ψ hψ, coe_nortonSullivanMap_idAddC1 a α hα ψ (hψ.trans hε₀.2) UpperHalfPlane.I,
    UpperHalfPlane.coe_I]

end Reduction

end Papers.arxiv_2409_19805
