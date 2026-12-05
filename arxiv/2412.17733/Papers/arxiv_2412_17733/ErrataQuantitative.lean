module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CircleReal.Basic
public import PaperLib.Analysis.Sobolev.CircleReal.Operators
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Nat.Log

/-!
# Counterexample to Uniform-in-`r` Amplitude Threshold in `thm: quant`

This module formalizes under standard Lean axioms an explicit `C^∞` polynomial family `quantPhi`
on the periodic Sobolev Hilbert scale `{CircleRealSobolev r}_{r ≥ 0}` (`ρ = 2`, 1D kernel
`μ₂ = 0`) that satisfies all hypotheses `(i)`–`(viii)` of Theorem 6.2 (`thm: quant`) in Faver,
Hupkes, and Wright (`arXiv:2412.17733v1`) and admits a genuine `H²` solution branch for
`|a| < 1 / 4`, yet admits no `r`-independent amplitude threshold `a_⋆ > 0` for higher-regularity
liftability (`thmQuant_no_uniform_amplitude_bound`).
-/

@[expose] public section

open Complex Filter Real Sobolev TauCeti Topology
open scoped InnerProductSpace Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

private theorem h02_le : (0 : ℝ) ≤ 2 := by norm_num

private theorem weight_add_two_le_four_sq (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    CircleSobolev.weight (r + 2) n ≤ 4 * |(n : ℝ)| ^ 2 * CircleSobolev.weight r n := by
  have hwt : CircleSobolev.weight (r + 2) n = CircleSobolev.weight r n * (1 + |(n : ℝ)|) ^ 2 := by
    rw [CircleSobolev.weight_add, CircleSobolev.weight_def, CircleSobolev.weight_def, Real.rpow_two]
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  calc CircleSobolev.weight (r + 2) n
      = CircleSobolev.weight r n * (1 + |(n : ℝ)|) ^ 2 := hwt
    _ ≤ CircleSobolev.weight r n * (4 * |(n : ℝ)| ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (CircleSobolev.weight_nonneg r n)
    _ = 4 * |(n : ℝ)| ^ 2 * CircleSobolev.weight r n := by ring

private theorem coeff_zero_of_inner_constMode_zero {r : ℝ} (hr : 0 ≤ r) {u : CircleRealSobolev r}
    (h : inner ℝ (CircleRealSobolev.inclusion hr u) (CircleRealSobolev.constMode 1) = 0) :
    u.coeff 0 = 0 := by
  have hre : (u.coeff 0).re = 0 := by
    rw [CircleRealSobolev.inner_eq_tsum, tsum_eq_single (0 : ℤ) (fun n hn ↦ by simp [hn])] at h
    simpa [Complex.inner] using h
  exact Complex.ext hre (CircleRealSobolev.im_coeff_zero u)

theorem quantL0_weight_bound {r t : ℝ} (h : r + 2 ≤ t) (n : ℤ) :
    CircleSobolev.weight (r - t) n * ‖(n : ℂ) ^ 2‖ ≤ 1 := by
  calc CircleSobolev.weight (r - t) n * ‖(n : ℂ) ^ 2‖
      ≤ CircleSobolev.weight (-2) n * ‖(n : ℂ) ^ 2‖ :=
        mul_le_mul_of_nonneg_right (CircleSobolev.weight_le_weight (by linarith) n) (norm_nonneg _)
    _ ≤ 1 := by
        rw [CircleSobolev.weight_neg, CircleSobolev.weight_def, Real.rpow_two,
          norm_pow, Complex.norm_intCast, inv_mul_le_one₀ (by positivity)]
        nlinarith [abs_nonneg (n : ℝ)]

/-- Second-order elliptic multiplier `L₀ : H^t →L[ℝ] H^r` (`r + 2 ≤ t`) with Fourier symbol `n²`. -/
noncomputable def quantL0 (r t : ℝ) (h : r + 2 ≤ t) :
    CircleRealSobolev t →L[ℝ] CircleRealSobolev r :=
  CircleRealSobolev.realMultiplier (fun n : ℤ ↦ (n : ℂ) ^ 2)
    (fun n ↦ by simp) zero_le_one (quantL0_weight_bound h)

@[simp]
theorem coeff_quantL0 (r t : ℝ) (h : r + 2 ≤ t) (u : CircleRealSobolev t) (n : ℤ) :
    (quantL0 r t h u).coeff n = (n : ℂ) ^ 2 * u.coeff n := rfl

theorem opNorm_quantL0_le (r t : ℝ) (h : r + 2 ≤ t) : ‖quantL0 r t h‖ ≤ 1 :=
  CircleRealSobolev.opNorm_realMultiplier_le (fun n : ℤ ↦ (n : ℂ) ^ 2)
    (fun n ↦ by simp) zero_le_one (quantL0_weight_bound h)

/-- Mean-value linear functional `P₀(u) = (u.coeff 0).re = ⟪u, constMode 1⟫_{H⁰}` on
`CircleRealSobolev r`. -/
noncomputable def quantP0 (r : ℝ) : CircleRealSobolev r →L[ℝ] ℝ :=
  Complex.reCLM.comp (CircleRealSobolev.coeffCLM 0)

@[simp]
theorem quantP0_apply (r : ℝ) (u : CircleRealSobolev r) :
    quantP0 r u = (u.coeff 0).re := by simp [quantP0]

theorem abs_quantP0_le (r : ℝ) (u : CircleRealSobolev r) : |quantP0 r u| ≤ ‖u‖ := by
  rw [quantP0_apply]; have h2 := CircleRealSobolev.norm_coeff_le u 0
  simp only [CircleSobolev.weight_def, Int.cast_zero, abs_zero, add_zero,
    Real.one_rpow, one_mul] at h2
  exact (Complex.abs_re_le_norm _).trans h2

theorem weight_two_mul_le {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    CircleSobolev.weight s (2 * k) ≤ 2 ^ s * CircleSobolev.weight s k := by
  rw [CircleSobolev.weight_def, CircleSobolev.weight_def,
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hs
  push_cast; rw [abs_mul, abs_of_pos two_pos]; linarith

/-- Frequency-doubling operator `(D₂ u)(x) = u(2x)` on `CircleRealSobolev t` (`t ≥ 0`). -/
noncomputable def quantDouble {t : ℝ} (ht : 0 ≤ t) :
    CircleRealSobolev t →L[ℝ] CircleRealSobolev t :=
  let S_ev : Set ℤ := {n : ℤ | Even n}
  let e : ℤ ≃ S_ev :=
    { toFun := fun k ↦ ⟨2 * k, even_two_mul k⟩, invFun := fun n ↦ n.1 / 2
      left_inv := fun k ↦ Int.mul_ediv_cancel_left k two_ne_zero
      right_inv := fun n ↦ Subtype.ext (Int.mul_ediv_cancel' (even_iff_two_dvd.1 n.2)) }
  let toFun : CircleRealSobolev t → CircleRealSobolev t := fun u ↦
    CircleRealSobolev.ofRealCoeffOfSummable (fun n ↦ if Even n then u.coeff (n / 2) else 0)
      (fun n ↦ by
        by_cases hn : Even n
        · have hn' : Even (-n) := even_neg.2 hn; obtain ⟨k, rfl⟩ := hn
          simp only [hn', ↓reduceIte, Even.add_self, show (-(k + k)) / 2 = -k by omega,
            show (k + k) / 2 = k by omega, u.coeff_neg_eq]
        · simp [hn, mt even_neg.1 hn])
      (by
        let F : ℤ → ℝ := fun k ↦ 2 ^ (2 * t) * (CircleSobolev.weight t k * ‖u.coeff k‖) ^ 2
        have hF : Summable F :=
          ((CircleRealSobolev.hasSum_sq_weight_mul_norm_coeff u).summable).mul_left _
        have h_ind : (fun n : ℤ ↦ if Even n then F (n / 2) else 0) =
            S_ev.indicator fun n ↦ F (n / 2) :=
          funext fun n ↦ by by_cases h : Even n <;> simp [S_ev, h]
        have hsum_ev : Summable fun n : ℤ ↦ if Even n then F (n / 2) else 0 := by
          rw [h_ind, ← summable_subtype_iff_indicator, ← e.summable_iff]
          exact hF.congr fun k ↦ by simp [e, Int.mul_ediv_cancel_left k two_ne_zero]
        refine hsum_ev.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
        by_cases hn : Even n
        · simp only [hn, ↓reduceIte, F]; obtain ⟨k, rfl⟩ := hn
          rw [show (k + k) / 2 = k by omega]
          have hw := weight_two_mul_le ht k; rw [show 2 * k = k + k by ring] at hw
          have hle := mul_le_mul_of_nonneg_right hw (norm_nonneg (u.coeff k))
          calc (CircleSobolev.weight t (k + k) * ‖u.coeff k‖) ^ 2
              ≤ (2 ^ t * (CircleSobolev.weight t k * ‖u.coeff k‖)) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
                  (by simpa [mul_assoc] using hle) 2
            _ = 2 ^ (2 * t) * (CircleSobolev.weight t k * ‖u.coeff k‖) ^ 2 := by
                rw [mul_pow, ← Real.rpow_natCast (2 ^ t) 2, ← Real.rpow_mul (by positivity),
                  Nat.cast_ofNat, mul_comm t 2]
        · simp [hn])
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ CircleRealSobolev.ext_coeff fun n ↦ by
        simp only [toFun, CircleRealSobolev.coeff_ofRealCoeffOfSummable,
          CircleRealSobolev.coeff_add]; split_ifs <;> simp
      map_smul' := fun c u ↦ CircleRealSobolev.ext_coeff fun n ↦ by
        simp only [toFun, CircleRealSobolev.coeff_ofRealCoeffOfSummable,
          CircleRealSobolev.coeff_smul, RingHom.id_apply]; split_ifs <;> simp }
    (2 ^ t) fun u ↦ by
      change ‖toFun u‖ ≤ 2 ^ t * ‖u‖
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg u))).1 ?_
      rw [CircleRealSobolev.norm_sq_eq_tsum, mul_pow, ← Real.rpow_natCast (2 ^ t) 2,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm t 2,
        CircleRealSobolev.norm_sq_eq_tsum, ← tsum_mul_left]
      have hsub : (∑' n : ℤ, CircleSobolev.weight (2 * t) n * ‖(toFun u).coeff n‖ ^ 2) =
          ∑' p : S_ev, CircleSobolev.weight (2 * t) p.1 * ‖(toFun u).coeff p.1‖ ^ 2 := by
        refine (tsum_subtype_eq_of_support_subset (s := S_ev) fun n hn ↦ ?_).symm
        by_contra he; have hne : ¬ Even n := he
        have h0 : (toFun u).coeff n = 0 := by simp [toFun, hne]
        simp [h0] at hn
      have h_eq : (∑' k : ℤ, CircleSobolev.weight (2 * t) (e k).1 *
          ‖(toFun u).coeff (e k).1‖ ^ 2) =
          ∑' k : ℤ, CircleSobolev.weight (2 * t) (2 * k) * ‖u.coeff k‖ ^ 2 :=
        tsum_congr fun k ↦ by
          simp [e, toFun, even_two_mul k, Int.mul_ediv_cancel_left k two_ne_zero]
      rw [hsub, ← e.tsum_eq, h_eq]
      have hs_sub : Summable fun k : ℤ ↦ CircleSobolev.weight (2 * t) (2 * k) * ‖u.coeff k‖ ^ 2 :=
        ((CircleRealSobolev.hasSum_norm_sq (toFun u)).summable.comp_injective
          (fun x y h ↦ by dsimp at h; omega : Function.Injective (fun k : ℤ ↦ 2 * k))).congr
          fun k ↦ by simp [toFun, even_two_mul k, Int.mul_ediv_cancel_left k two_ne_zero]
      refine hs_sub.tsum_le_tsum (fun k ↦ ?_)
        ((CircleRealSobolev.hasSum_norm_sq u).summable.mul_left _)
      calc CircleSobolev.weight (2 * t) (2 * k) * ‖u.coeff k‖ ^ 2
          ≤ (2 ^ (2 * t) * CircleSobolev.weight (2 * t) k) * ‖u.coeff k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (weight_two_mul_le (by linarith : 0 ≤ 2 * t) k) (sq_nonneg _)
        _ = 2 ^ (2 * t) * (CircleSobolev.weight (2 * t) k * ‖u.coeff k‖ ^ 2) := by ring

@[simp]
theorem coeff_quantDouble {t : ℝ} (ht : 0 ≤ t) (u : CircleRealSobolev t) (n : ℤ) :
    (quantDouble ht u).coeff n = if Even n then u.coeff (n / 2) else 0 := rfl

theorem opNorm_quantDouble_le {t : ℝ} (ht : 0 ≤ t) : ‖quantDouble ht‖ ≤ 2 ^ t := by
  unfold quantDouble; exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Frequency-doubling second-order operator `T = L₀ ∘ D₂ : H^t →L[ℝ] H^r` (`r + 2 ≤ t`). -/
noncomputable def quantT {r t : ℝ} (ht : 0 ≤ t) (h : r + 2 ≤ t) :
    CircleRealSobolev t →L[ℝ] CircleRealSobolev r :=
  (quantL0 r t h).comp (quantDouble ht)

@[simp]
theorem coeff_quantT {r t : ℝ} (ht : 0 ≤ t) (h : r + 2 ≤ t) (u : CircleRealSobolev t) (n : ℤ) :
    (quantT ht h u).coeff n = if Even n then (n : ℂ) ^ 2 * u.coeff (n / 2) else 0 := by
  simp only [quantT, ContinuousLinearMap.comp_apply, coeff_quantL0, coeff_quantDouble]
  split_ifs <;> simp

theorem opNorm_quantT_le {r t : ℝ} (ht : 0 ≤ t) (h : r + 2 ≤ t) : ‖quantT ht h‖ ≤ 2 ^ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  calc ‖quantL0 r t h (quantDouble ht u)‖
      ≤ ‖quantL0 r t h‖ * ‖quantDouble ht u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (2 ^ t * ‖u‖) := mul_le_mul (opNorm_quantL0_le r t h)
        ((ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_mul_of_nonneg_right (opNorm_quantDouble_le ht) (norm_nonneg u)))
        (norm_nonneg _) zero_le_one
    _ = 2 ^ t * ‖u‖ := one_mul _

/-- Smooth polynomial family `Φ_{r,t} : H^t × ℝ → H^r` (`0 ≤ t`, `r + 2 ≤ t`). -/
noncomputable def quantPhiAt (r t : ℝ) (ht : 0 ≤ t) (h : r + 2 ≤ t)
    (φ : CircleRealSobolev t) (ω : ℝ) : CircleRealSobolev r :=
  quantL0 r t h φ + (ω * quantP0 t φ) • CircleRealSobolev.constMode 1 -
    quantP0 t φ • (quantP0 t φ • CircleRealSobolev.cosMode 1 1 + quantT ht h φ)

/-- The base map `Φ : H² × ℝ → H⁰` of the uniform-amplitude counterexample. -/
noncomputable def quantPhi (φ : CircleRealSobolev 2) (ω : ℝ) : CircleRealSobolev 0 :=
  quantPhiAt 0 2 (by norm_num) (by norm_num) φ ω

/-- Mixed partial derivative `D²_{φω} Φ(0, ω) : H^t →L[ℝ] H^r` (constant in `ω`). -/
noncomputable def quantDPhiOmega (r t : ℝ) : CircleRealSobolev t →L[ℝ] CircleRealSobolev r :=
  (quantP0 t).smulRight (CircleRealSobolev.constMode 1)

@[simp]
theorem quantDPhiOmega_apply (r t : ℝ) (u : CircleRealSobolev t) :
    quantDPhiOmega r t u = quantP0 t u • CircleRealSobolev.constMode 1 := rfl

/-- Bilinear part `B(u, v) = -P₀(u) • (P₀(v) • cosMode 1 1 + T v)` of `quantPhiAt`. -/
noncomputable def quantBilinear (r t : ℝ) (ht : 0 ≤ t) (h : r + 2 ≤ t) :
    CircleRealSobolev t →L[ℝ] CircleRealSobolev t →L[ℝ] CircleRealSobolev r :=
  -((ContinuousLinearMap.smulRightL ℝ (CircleRealSobolev t) (CircleRealSobolev r) (quantP0 t)).comp
    ((quantP0 t).smulRight (CircleRealSobolev.cosMode 1 1) + quantT ht h)).flip

@[simp]
theorem quantBilinear_apply (r t : ℝ) (ht : 0 ≤ t) (h : r + 2 ≤ t) (u v : CircleRealSobolev t) :
    quantBilinear r t ht h u v =
      -(quantP0 t u • (quantP0 t v • CircleRealSobolev.cosMode 1 1 + quantT ht h v)) := rfl

theorem quantPhiAt_eq (r t : ℝ) (ht : 0 ≤ t) (h : r + 2 ≤ t) (φ : CircleRealSobolev t) (ω : ℝ) :
    quantPhiAt r t ht h φ ω =
      quantL0 r t h φ + ω • quantDPhiOmega r t φ + quantBilinear r t ht h φ φ := by
  rw [quantPhiAt, quantDPhiOmega_apply, quantBilinear_apply, smul_smul, sub_eq_add_neg]

theorem quantPhiAt_zero (r t : ℝ) (ht : 0 ≤ t) (h : r + 2 ≤ t) (ω : ℝ) :
    quantPhiAt r t ht h 0 ω = 0 := by simp [quantPhiAt_eq]

private theorem hasFDerivAt_quantPhi_at (φ : CircleRealSobolev 2) (ω : ℝ) :
    HasFDerivAt (fun x ↦ quantPhi x ω) (quantL0 0 2 (by norm_num) + ω • quantDPhiOmega 0 2 +
      (quantBilinear 0 2 (by norm_num) (by norm_num) φ +
        (quantBilinear 0 2 (by norm_num) (by norm_num)).flip φ)) φ := by
  have h1 := (quantL0 0 2 (by norm_num) + ω • quantDPhiOmega 0 2).hasFDerivAt (x := φ)
  let B := quantBilinear 0 2 (by norm_num) (by norm_num)
  have h2 : HasFDerivAt (fun x ↦ B x x) (B φ + B.flip φ) φ :=
    ((B.hasFDerivAt (x := φ)).clm_apply (hasFDerivAt_id φ)).congr_fderiv
      (ContinuousLinearMap.ext fun k ↦ by simp [B, ContinuousLinearMap.comp_id, add_comm])
  have heq : (fun x ↦ quantPhi x ω) = fun x ↦
      (quantL0 0 2 (by norm_num) x + ω • quantDPhiOmega 0 2 x) + B x x :=
    funext fun x ↦ quantPhiAt_eq 0 2 (by norm_num) (by norm_num) x ω
  rw [heq]; exact h1.add h2

private theorem quantL0_ker_iff (ψ : CircleRealSobolev 2) : quantL0 0 2 (by norm_num) ψ = 0 ↔
    ψ ∈ Submodule.span ℝ ({CircleRealSobolev.constMode 1} : Set (CircleRealSobolev 2)) := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun h0 ↦ ⟨(ψ.coeff 0).re, CircleRealSobolev.ext_coeff fun n ↦ ?_⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ CircleRealSobolev.ext_coeff fun n ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp [CircleRealSobolev.im_coeff_zero ψ, Complex.ext_iff]
    · have hc := congrArg (fun u : CircleRealSobolev 0 ↦ u.coeff n) h0
      simp only [coeff_quantL0, CircleRealSobolev.coeff_zero] at hc
      simp [(mul_eq_zero.1 hc).resolve_left (pow_ne_zero 2 (Int.cast_ne_zero.2 hn)), hn]
  · simp only [coeff_quantL0, CircleRealSobolev.coeff_smul, CircleRealSobolev.coeff_constMode,
      Pi.single_apply, CircleRealSobolev.coeff_zero]; split_ifs with hn <;> simp_all

private theorem quantL0_adjoint_ker_iff (η : CircleRealSobolev 0) :
    η ∈ LinearMap.ker (ContinuousLinearMap.adjoint (quantL0 0 2 (by norm_num))).toLinearMap ↔
      η ∈ Submodule.span ℝ ({CircleRealSobolev.constMode 1} : Set (CircleRealSobolev 0)) := by
  have hadj : ContinuousLinearMap.adjoint (quantL0 0 2 (by norm_num)) η = 0 ↔
      ∀ ψ : CircleRealSobolev 2, inner ℝ (quantL0 0 2 (by norm_num) ψ) η = 0 :=
    ⟨fun h ψ ↦ by rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right],
     fun h ↦ ext_inner_left ℝ fun ψ ↦ by simpa [ContinuousLinearMap.adjoint_inner_right] using h ψ⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hadj, Submodule.mem_span_singleton]
  refine ⟨fun h0 ↦ ⟨(η.coeff 0).re, CircleRealSobolev.ext_coeff fun n ↦ ?_⟩,
    fun ⟨a, ha⟩ ψ ↦ ha ▸ ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp [CircleRealSobolev.im_coeff_zero η, Complex.ext_iff]
    · have hcos_n := h0 (CircleRealSobolev.cosMode n 1)
      have hsin_n := h0 (CircleRealSobolev.sinMode n 1)
      have hqcos : quantL0 0 2 (by norm_num) (CircleRealSobolev.cosMode (s := 2) n 1) =
          ((n : ℝ) ^ 2) • CircleRealSobolev.cosMode (s := 0) n 1 :=
        CircleRealSobolev.ext_coeff fun m ↦ by
          simp only [coeff_quantL0, CircleRealSobolev.coeff_cosMode, CircleRealSobolev.coeff_smul,
            Complex.real_smul, Pi.single_apply]; split_ifs <;> simp_all
      have hqsin : quantL0 0 2 (by norm_num) (CircleRealSobolev.sinMode (s := 2) n 1) =
          ((n : ℝ) ^ 2) • CircleRealSobolev.sinMode (s := 0) n 1 :=
        CircleRealSobolev.ext_coeff fun m ↦ by
          simp only [coeff_quantL0, CircleRealSobolev.coeff_sinMode, CircleRealSobolev.coeff_smul,
            Complex.real_smul, Pi.single_apply]; split_ifs <;> simp_all
      rw [hqcos, real_inner_smul_left] at hcos_n; rw [hqsin, real_inner_smul_left] at hsin_n
      have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.2 hn)
      have hic := (mul_eq_zero.1 hcos_n).resolve_left hn2
      have his := (mul_eq_zero.1 hsin_n).resolve_left hn2
      rw [CircleRealSobolev.inner_eq_tsum] at hic his
      have hne : n ≠ -n := fun h ↦ hn (by omega)
      have hneg_re : (η.coeff (-n)).re = (η.coeff n).re := by
        rw [η.coeff_neg_eq, star_def, Complex.conj_re]
      have hneg_im : (η.coeff (-n)).im = -(η.coeff n).im := by
        rw [η.coeff_neg_eq, star_def, Complex.conj_im]
      rw [tsum_eq_sum (s := ({n, -n} : Finset ℤ)) fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [CircleRealSobolev.coeff_cosMode, hm.1, hm.2], Finset.sum_pair hne] at hic
      rw [tsum_eq_sum (s := ({n, -n} : Finset ℤ)) fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [CircleRealSobolev.coeff_sinMode, hm.1, hm.2], Finset.sum_pair hne] at his
      have hre0 : (η.coeff n).re = 0 := by
        simpa [hne, hne.symm, Complex.inner, hneg_re, hneg_im, Complex.div_re, Complex.div_im]
          using hic
      have him0 : (η.coeff n).im = 0 := by
        replace his : -((η.coeff n).im * 2⁻¹) + (η.coeff n).im * (-2 / (2 * 2)) = 0 := by
          simpa [hne, hne.symm, Complex.inner, hneg_re, hneg_im, Complex.div_re, Complex.div_im]
            using his
        linarith
      have hzero : η.coeff n = 0 := Complex.ext hre0 him0
      simp [hzero, hn]
  · rw [CircleRealSobolev.inner_eq_tsum, tsum_eq_single (0 : ℤ) (fun n hn ↦ by simp [hn])]; simp

private theorem quantL0_bootstrap {r : ℝ} (hr : 0 ≤ r) (φ : CircleRealSobolev 2)
    (η : CircleRealSobolev r)
    (hEq : quantL0 0 2 (by norm_num) φ = CircleRealSobolev.inclusion hr η) :
    ∃ φ_r : CircleRealSobolev (r + 2),
      CircleRealSobolev.inclusion (by linarith : (2 : ℝ) ≤ r + 2) φ_r = φ := by
  let c : ℤ → ℂ := fun n ↦ if n = 0 then φ.coeff 0 else η.coeff n / (n : ℂ) ^ 2
  have hc_neg (n : ℤ) : c (-n) = star (c n) := by
    by_cases hn : n = 0
    · subst hn; simpa [c] using φ.coeff_neg_eq 0
    · simp only [c, hn, neg_ne_zero.2 hn, ↓reduceIte, Int.cast_neg, neg_sq, star_div₀,
        η.coeff_neg_eq]; congr 1; simp
  have hc_sum : Summable fun n : ℤ ↦ (CircleSobolev.weight (r + 2) n * ‖c n‖) ^ 2 := by
    have hs0 : Summable fun n : ℤ ↦
        if n = 0 then (CircleSobolev.weight (r + 2) 0 * ‖φ.coeff 0‖) ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦
        ite_eq_right_iff.2 fun h0 ↦ absurd h0 (by simpa using hn)
    have hsη : Summable fun n : ℤ ↦ (4 * (CircleSobolev.weight r n * ‖η.coeff n‖)) ^ 2 :=
      ((CircleRealSobolev.hasSum_sq_weight_mul_norm_coeff η).summable.mul_left 16).congr
        fun n ↦ by ring
    refine (hs0.add hsη).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp only [c, ↓reduceIte]
      linarith [sq_nonneg (4 * (CircleSobolev.weight r 0 * ‖η.coeff 0‖))]
    · simp only [c, hn, ↓reduceIte, norm_div, norm_pow, Complex.norm_intCast]
      have hpos : (0 : ℝ) < |(n : ℝ)| ^ 2 := sq_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 hn))
      have hle : CircleSobolev.weight (r + 2) n * (‖η.coeff n‖ / |(n : ℝ)| ^ 2) ≤
          4 * (CircleSobolev.weight r n * ‖η.coeff n‖) := by
        calc CircleSobolev.weight (r + 2) n * (‖η.coeff n‖ / |(n : ℝ)| ^ 2)
            ≤ (4 * |(n : ℝ)| ^ 2 * CircleSobolev.weight r n) * (‖η.coeff n‖ / |(n : ℝ)| ^ 2) :=
              mul_le_mul_of_nonneg_right (weight_add_two_le_four_sq r hn) (by positivity)
          _ = 4 * (CircleSobolev.weight r n * ‖η.coeff n‖) := by field_simp [hpos.ne']
      linarith [pow_le_pow_left₀
        (mul_nonneg (CircleSobolev.weight_nonneg _ _) (by positivity)) hle 2]
  refine ⟨CircleRealSobolev.ofRealCoeffOfSummable c hc_neg hc_sum,
    CircleRealSobolev.ext_coeff fun n ↦ ?_⟩
  simp only [CircleRealSobolev.coeff_inclusion, CircleRealSobolev.coeff_ofRealCoeffOfSummable, c]
  split_ifs with hn
  · subst hn; rfl
  · have hc0 := congrArg (fun u : CircleRealSobolev 0 ↦ u.coeff n) hEq
    simp only [coeff_quantL0, CircleRealSobolev.coeff_inclusion] at hc0
    rw [← hc0, mul_div_cancel_left₀ _ (pow_ne_zero 2 (Int.cast_ne_zero.2 hn))]

/-- Complete verification of all hypotheses `(i)`–`(viii)` of `thm: quant` for `Φ_ε = quantPhi`
(`ε ∈ (0, 1)`, `ω_ε = 0`, `ν₁^ε = μ₁^ε = constMode 1`, `ν₂^ε = μ₂^ε = 0`, `ρ = 2`). -/
theorem quantPhi_satisfies_thmQuant_hypotheses :
    let ν₁ : CircleRealSobolev 0 := CircleRealSobolev.constMode 1
    let ν₁_2 : CircleRealSobolev 2 := CircleRealSobolev.constMode 1
    (∀ ω : ℝ, quantPhi 0 ω = 0) ∧
    (ContDiff ℝ (⊤ : ℕ∞) (fun p : CircleRealSobolev 2 × ℝ ↦ quantPhi p.1 p.2)) ∧
    (∀ ω : ℝ, fderiv ℝ (fun φ ↦ quantPhi φ ω) 0 =
      quantL0 0 2 (by norm_num) + ω • quantDPhiOmega 0 2) ∧
    (HasDerivAt (fun ω : ℝ ↦ fderiv ℝ (fun φ ↦ quantPhi φ ω) 0) (quantDPhiOmega 0 2) 0) ∧
    (∀ φ ω, HasFDerivAt (fun ψ ↦ fderiv ℝ (fun x ↦ quantPhi x ω) ψ)
      (quantBilinear 0 2 (by norm_num) (by norm_num) +
        (quantBilinear 0 2 (by norm_num) (by norm_num)).flip) φ) ∧
    (‖ν₁‖ = 1) ∧
    (∀ ψ : CircleRealSobolev 2, quantL0 0 2 (by norm_num) ψ = 0 ↔
        ψ ∈ Submodule.span ℝ ({ν₁_2} : Set (CircleRealSobolev 2))) ∧
    (∀ η : CircleRealSobolev 0,
      η ∈ LinearMap.ker (ContinuousLinearMap.adjoint (quantL0 0 2 (by norm_num))).toLinearMap ↔
        η ∈ Submodule.span ℝ ({ν₁} : Set (CircleRealSobolev 0))) ∧
    (|inner ℝ (quantDPhiOmega 0 2 ν₁_2) ν₁| = 1) ∧
    (∀ {r : ℝ} (_hr : 0 ≤ r) (ψ : CircleRealSobolev (r + 2)) (η : CircleRealSobolev r),
      quantL0 r (r + 2) le_rfl ψ = η →
      inner ℝ (CircleRealSobolev.inclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ) ν₁ = 0 →
      ‖ψ‖ ≤ 4 * ‖η‖) ∧
    (∀ {r : ℝ} (hr : 0 ≤ r) (φ : CircleRealSobolev 2) (η : CircleRealSobolev r),
      quantL0 0 2 (by norm_num) φ = CircleRealSobolev.inclusion hr η →
      ∃ φ_r : CircleRealSobolev (r + 2),
        CircleRealSobolev.inclusion (by linarith : (2 : ℝ) ≤ r + 2) φ_r = φ) ∧
    (∀ {r : ℝ} (hr : 0 ≤ r), ‖quantDPhiOmega r (r + 2)‖ ≤ 1 ∧
      ‖quantBilinear r (r + 2) (by linarith) le_rfl +
        (quantBilinear r (r + 2) (by linarith) le_rfl).flip‖ ≤
        2 * (‖CircleRealSobolev.cosMode (s := r) 1 1‖ + 2 ^ (r + 2)) ∧
      (∀ u : CircleRealSobolev (r + 2),
        CircleRealSobolev.inclusion hr (quantDPhiOmega r (r + 2) u) =
          quantDPhiOmega 0 2 (CircleRealSobolev.inclusion (by linarith) u)) ∧
      (∀ u v : CircleRealSobolev (r + 2), CircleRealSobolev.inclusion hr
          ((quantBilinear r (r + 2) (by linarith) le_rfl +
            (quantBilinear r (r + 2) (by linarith) le_rfl).flip) u v) =
          (quantBilinear 0 2 (by norm_num) (by norm_num) +
            (quantBilinear 0 2 (by norm_num) (by norm_num)).flip)
            (CircleRealSobolev.inclusion (by linarith) u)
            (CircleRealSobolev.inclusion (by linarith) v))) := by
  refine ⟨fun ω ↦ quantPhiAt_zero 0 2 (by norm_num) (by norm_num) ω, ?_, ?_, ?_, ?_, ?_,
    quantL0_ker_iff, quantL0_adjoint_ker_iff, ?_, ?_, quantL0_bootstrap, ?_⟩
  · have heq : (fun p : CircleRealSobolev 2 × ℝ ↦ quantPhi p.1 p.2) =
        fun p ↦ quantL0 0 2 (by norm_num) p.1 + p.2 • quantDPhiOmega 0 2 p.1 +
          quantBilinear 0 2 (by norm_num) (by norm_num) p.1 p.1 :=
      funext fun p ↦ quantPhiAt_eq 0 2 (by norm_num) (by norm_num) p.1 p.2
    rw [heq]
    exact (((quantL0 0 2 (by norm_num)).contDiff.comp contDiff_fst).add
      (contDiff_snd.smul ((quantDPhiOmega 0 2).contDiff.comp contDiff_fst))).add
      (((quantBilinear 0 2 (by norm_num) (by norm_num)).contDiff.comp contDiff_fst).clm_apply
        contDiff_fst)
  · intro ω; simpa using (hasFDerivAt_quantPhi_at 0 ω).fderiv
  · rw [show (fun ω : ℝ ↦ fderiv ℝ (fun φ ↦ quantPhi φ ω) 0) =
      fun ω : ℝ ↦ quantL0 0 2 (by norm_num) + ω • quantDPhiOmega 0 2 from
      funext fun ω ↦ by simpa using (hasFDerivAt_quantPhi_at 0 ω).fderiv]
    exact ((hasDerivAt_const (0 : ℝ) (quantL0 0 2 (by norm_num))).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (quantDPhiOmega 0 2))).congr_deriv (by simp)
  · intro φ ω
    rw [show fderiv ℝ (fun x ↦ quantPhi x ω) = fun ψ ↦ quantL0 0 2 (by norm_num) +
        ω • quantDPhiOmega 0 2 + (quantBilinear 0 2 (by norm_num) (by norm_num) ψ +
          (quantBilinear 0 2 (by norm_num) (by norm_num)).flip ψ) from
      funext fun ψ ↦ (hasFDerivAt_quantPhi_at ψ ω).fderiv]
    exact ((hasFDerivAt_const (𝕜 := ℝ) (quantL0 0 2 (by norm_num) +
      ω • quantDPhiOmega 0 2) φ).add
      ((quantBilinear 0 2 (by norm_num) (by norm_num) +
        (quantBilinear 0 2 (by norm_num) (by norm_num)).flip).hasFDerivAt (x := φ))).congr_fderiv
      (by simp)
  · simp [CircleRealSobolev.norm_constMode]
  · simp [quantDPhiOmega_apply, CircleRealSobolev.norm_constMode]
  · intro r hr ψ η hEq hOrtho
    have hψ0 := coeff_zero_of_inner_constMode_zero (by linarith : (0 : ℝ) ≤ r + 2) hOrtho
    refine CircleRealSobolev.norm_le_of_forall_le fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp only [hψ0, norm_zero, mul_zero]
      exact mul_nonneg zero_le_four (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    · have hc := congrArg (fun u : CircleRealSobolev r ↦ u.coeff n) hEq
      simp only [coeff_quantL0] at hc; rw [← hc, norm_mul, norm_pow, Complex.norm_intCast]
      calc CircleSobolev.weight (r + 2) n * ‖ψ.coeff n‖
          ≤ (4 * |(n : ℝ)| ^ 2 * CircleSobolev.weight r n) * ‖ψ.coeff n‖ :=
            mul_le_mul_of_nonneg_right (weight_add_two_le_four_sq r hn) (norm_nonneg _)
        _ = 4 * (CircleSobolev.weight r n * (|(n : ℝ)| ^ 2 * ‖ψ.coeff n‖)) := by ring
  · intro r hr; have hr2 : 0 ≤ r + 2 := by linarith
    have hD : ‖quantDPhiOmega r (r + 2)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [quantDPhiOmega_apply, norm_smul, Real.norm_eq_abs, CircleRealSobolev.norm_constMode 1,
        abs_one, mul_one, one_mul]; exact abs_quantP0_le (r + 2) u
    have hB_norm : ‖quantBilinear r (r + 2) hr2 le_rfl‖ ≤
        ‖CircleRealSobolev.cosMode (s := r) 1 1‖ + 2 ^ (r + 2) := by
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
      rw [quantBilinear_apply, norm_neg, norm_smul, Real.norm_eq_abs]
      have h2 : ‖quantP0 (r + 2) v • CircleRealSobolev.cosMode (s := r) 1 1 + quantT hr2 le_rfl v‖ ≤
          (‖CircleRealSobolev.cosMode (s := r) 1 1‖ + 2 ^ (r + 2)) * ‖v‖ :=
        ((norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])).trans (by
          have h1 := abs_quantP0_le (r + 2) v
          have h3 := (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (opNorm_quantT_le hr2 le_rfl) (norm_nonneg v))
          nlinarith [norm_nonneg (CircleRealSobolev.cosMode (s := r) 1 1)])
      have h1 := abs_quantP0_le (r + 2) u
      calc |quantP0 (r + 2) u| * ‖quantP0 (r + 2) v • CircleRealSobolev.cosMode (s := r) 1 1 +
            quantT hr2 le_rfl v‖
          ≤ ‖u‖ * ((‖CircleRealSobolev.cosMode (s := r) 1 1‖ + 2 ^ (r + 2)) * ‖v‖) := by gcongr
        _ = (‖CircleRealSobolev.cosMode (s := r) 1 1‖ + 2 ^ (r + 2)) * ‖u‖ * ‖v‖ := by ring
    have hB_flip : ‖quantBilinear r (r + 2) hr2 le_rfl +
        (quantBilinear r (r + 2) hr2 le_rfl).flip‖ ≤
        2 * (‖CircleRealSobolev.cosMode (s := r) 1 1‖ + 2 ^ (r + 2)) := by
      calc ‖quantBilinear r (r + 2) hr2 le_rfl + (quantBilinear r (r + 2) hr2 le_rfl).flip‖
          ≤ ‖quantBilinear r (r + 2) hr2 le_rfl‖ +
              ‖(quantBilinear r (r + 2) hr2 le_rfl).flip‖ := norm_add_le _ _
        _ = ‖quantBilinear r (r + 2) hr2 le_rfl‖ +
              ‖quantBilinear r (r + 2) hr2 le_rfl‖ := by rw [ContinuousLinearMap.opNorm_flip]
        _ ≤ 2 * (‖CircleRealSobolev.cosMode (s := r) 1 1‖ + 2 ^ (r + 2)) := by linarith
    refine ⟨hD, hB_flip, fun u ↦ CircleRealSobolev.ext_coeff fun n ↦ ?_,
      fun u v ↦ CircleRealSobolev.ext_coeff fun n ↦ ?_⟩
    · simp [quantDPhiOmega_apply]
    · simp only [add_apply, ContinuousLinearMap.flip_apply, CircleRealSobolev.coeff_inclusion,
        CircleRealSobolev.coeff_add, quantBilinear_apply, CircleRealSobolev.coeff_neg_apply,
        CircleRealSobolev.coeff_smul, Complex.real_smul, quantP0_apply,
        CircleRealSobolev.coeff_cosMode, coeff_quantT]

private noncomputable def dyadicCoeff (a : ℝ) (n : ℤ) : ℂ :=
  if n ≠ 0 ∧ n.natAbs = 2 ^ Nat.log 2 n.natAbs then
    ((a ^ (Nat.log 2 n.natAbs + 1) / 2 : ℝ) : ℂ) else 0

private theorem dyadicCoeff_neg (a : ℝ) (n : ℤ) : dyadicCoeff a (-n) = star (dyadicCoeff a n) := by
  simp only [dyadicCoeff, Int.natAbs_neg, ne_eq, neg_eq_zero]; split_ifs <;> simp

private theorem dyadicCoeff_two_pow (a : ℝ) (m : ℕ) :
    dyadicCoeff a (2 ^ m : ℤ) = ((a ^ (m + 1) / 2 : ℝ) : ℂ) := by
  have hne : (2 ^ m : ℤ) ≠ 0 := by positivity
  have habs : (2 ^ m : ℤ).natAbs = 2 ^ m := by exact_mod_cast Int.natAbs_pow 2 m
  simp [dyadicCoeff, hne, habs, Nat.log_pow (by norm_num : 1 < 2) m]

private theorem dyadicCoeff_neg_two_pow (a : ℝ) (m : ℕ) :
    dyadicCoeff a (-(2 ^ m : ℤ)) = ((a ^ (m + 1) / 2 : ℝ) : ℂ) := by
  rw [dyadicCoeff_neg, dyadicCoeff_two_pow]; simp

private theorem dyadicCoeff_eq_zero_of_not_pow {a : ℝ} {n : ℤ}
    (h : ∀ m : ℕ, n ≠ 2 ^ m ∧ n ≠ -(2 ^ m)) : dyadicCoeff a n = 0 := by
  simp only [dyadicCoeff, ne_eq, ite_eq_right_iff, and_imp]; intro _ habs; exfalso
  set m := Nat.log 2 n.natAbs; rcases Int.natAbs_eq n with hn | hn
  · exact (h m).1 (by rw [hn, habs]; norm_cast)
  · exact (h m).2 (by rw [hn, habs]; norm_cast)

/-- Explicit `H²` solution branch `(ψ^a, ξ^a = 0)` for `quantPhi (a • (constMode 1 + ψ^a)) 0 = 0`
whenever `|a| < 1 / 4`, showing that the low-regularity fixed-point branch genuinely exists. -/
theorem quantPhi_exists_H2_branch {a : ℝ} (ha : |a| < 1 / 4) :
    ∃ ψ : CircleRealSobolev 2,
      inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ)
        (CircleRealSobolev.constMode 1) = 0 ∧
      quantPhi (a • (CircleRealSobolev.constMode 1 + ψ)) 0 = 0 ∧
      (∀ m : ℕ, ψ.coeff (2 ^ m) = ((a ^ (m + 1) / 2 : ℝ) : ℂ)) := by
  let f_nat : ℕ → ℝ := fun m ↦ (CircleSobolev.weight 2 (2 ^ m) * |a ^ (m + 1) / 2|) ^ 2
  have hf_summable : Summable f_nat := by
    have hgeom : Summable fun m : ℕ ↦ 4 * a ^ 2 * ((4 * |a|) ^ 2) ^ m := by
      refine (summable_geometric_of_lt_one (sq_nonneg _) ?_).mul_left _
      have hlt1 : 4 * |a| < 1 := by linarith
      nlinarith [abs_nonneg a]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hgeom
    have hwt' : CircleSobolev.weight 2 (2 ^ m : ℤ) ≤ 4 * (2 : ℝ) ^ (2 * m) := by
      rw [CircleSobolev.weight_def, Real.rpow_two, show |((2 ^ m : ℤ) : ℝ)| = (2 : ℝ) ^ m by
        simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ m)]]
      have h1 : (1 : ℝ) + 2 ^ m ≤ 2 * 2 ^ m := by
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
      calc (1 + (2 : ℝ) ^ m) ^ 2 ≤ (2 * (2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * (2 : ℝ) ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 2]; norm_num
    have hle :
        CircleSobolev.weight 2 (2 ^ m : ℤ) * |a ^ (m + 1) / 2| ≤ 2 * |a| * (4 * |a|) ^ m := by
      calc CircleSobolev.weight 2 (2 ^ m : ℤ) * |a ^ (m + 1) / 2|
          ≤ (4 * (2 : ℝ) ^ (2 * m)) * (|a| ^ (m + 1) / 2) := by
            rw [abs_div, abs_two, abs_pow]; exact mul_le_mul_of_nonneg_right hwt' (by positivity)
        _ = 2 * |a| * (4 * |a|) ^ m := by rw [pow_succ, mul_pow, pow_mul]; ring
    calc (CircleSobolev.weight 2 (2 ^ m : ℤ) * |a ^ (m + 1) / 2|) ^ 2
        ≤ (2 * |a| * (4 * |a|) ^ m) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg _ _) (abs_nonneg _)) hle 2
      _ = 4 * a ^ 2 * ((4 * |a|) ^ 2) ^ m := by
          rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← pow_mul, mul_comm m 2]; ring
  let g_int : ℤ → ℝ := fun n ↦ (CircleSobolev.weight 2 n * ‖dyadicCoeff a n‖) ^ 2
  have hg_nat : Summable fun n : ℕ ↦ g_int (n : ℤ) := by
    refine summable_of_sum_range_le (c := ∑' m : ℕ, f_nat m) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    have hsub : (Finset.range N).filter (fun n : ℕ ↦ g_int (n : ℤ) ≠ 0) ⊆
        (Finset.range N).image (fun m : ℕ ↦ (2 ^ m : ℕ)) := fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hn ⊢
      have hne0 : dyadicCoeff a (n : ℤ) ≠ 0 := fun hz ↦ hn.2 (by simp [g_int, hz])
      simp only [dyadicCoeff, ne_eq, Int.natAbs_natCast, ite_eq_right_iff, not_forall,
        exists_prop] at hne0
      have hlt_n : Nat.log 2 n < n := by
        conv_rhs => rw [hne0.1.2]
        exact Nat.lt_two_pow_self
      exact ⟨Nat.log 2 n, hlt_n.trans hn.1, hne0.1.2.symm⟩
    calc ∑ n ∈ Finset.range N, g_int (n : ℤ)
        = ∑ n ∈ (Finset.range N).filter (fun n : ℕ ↦ g_int (n : ℤ) ≠ 0), g_int (n : ℤ) :=
          (Finset.sum_filter_ne_zero _).symm
      _ ≤ ∑ n ∈ (Finset.range N).image (fun m : ℕ ↦ (2 ^ m : ℕ)), g_int (n : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ m ∈ Finset.range N, f_nat m := by
          rw [Finset.sum_image (f := fun n : ℕ ↦ g_int (n : ℤ))
            (fun x _ y _ h ↦ Nat.pow_right_injective le_rfl h)]
          exact Finset.sum_congr rfl fun m _ ↦ by
            simp [g_int, f_nat, dyadicCoeff_two_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_div, abs_pow]
      _ ≤ ∑' m : ℕ, f_nat m := hf_summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hc_sum : Summable g_int := Summable.of_nat_of_neg hg_nat
    (hg_nat.congr fun n ↦ by simp [g_int, dyadicCoeff_neg, CircleSobolev.weight_neg_right])
  let ψ : CircleRealSobolev 2 :=
    CircleRealSobolev.ofRealCoeffOfSummable (dyadicCoeff a) (dyadicCoeff_neg a) hc_sum
  have hψ0 : ψ.coeff 0 = 0 := by simp [ψ, dyadicCoeff]
  have h_ortho : inner ℝ (CircleRealSobolev.inclusion h02_le ψ)
      (CircleRealSobolev.constMode 1) = 0 := by
    rw [CircleRealSobolev.inner_eq_tsum, tsum_eq_single (0 : ℤ) (fun n hn ↦ by simp [hn])]
    simp [hψ0]
  have h_sol : quantPhi (a • (CircleRealSobolev.constMode 1 + ψ)) 0 = 0 := by
    refine CircleRealSobolev.ext_coeff fun n ↦ ?_
    have hP_tot : quantP0 2 (a • (CircleRealSobolev.constMode 1 + ψ)) = a := by
      simp [quantP0_apply, hψ0]
    simp only [quantPhi, quantPhiAt, hP_tot, zero_mul, zero_smul, add_zero,
      CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_smul, coeff_quantL0,
      CircleRealSobolev.coeff_add, CircleRealSobolev.coeff_constMode, coeff_quantT,
      CircleRealSobolev.coeff_cosMode, CircleRealSobolev.coeff_zero, Complex.real_smul]
    by_cases hn0 : n = 0
    · subst hn0; simp [hψ0]
    · rw [Pi.single_eq_of_ne hn0, zero_add]
      by_cases hn1 : n = 1
      · subst hn1; simp [show ¬ Even (1 : ℤ) by decide, show ψ.coeff 1 = ((a / 2 : ℝ) : ℂ) by
          simpa [ψ] using dyadicCoeff_two_pow a 0]; ring
      · by_cases hnm1 : n = -1
        · subst hnm1; simp [show ¬ Even (-1 : ℤ) by decide,
            show ψ.coeff (-1) = ((a / 2 : ℝ) : ℂ) by simpa [ψ] using dyadicCoeff_neg_two_pow a 0]
          ring
        · simp only [Pi.single_eq_of_ne hn1, Pi.single_eq_of_ne hnm1, add_zero, mul_zero, zero_add]
          by_cases hev : Even n
          · simp only [hev, ↓reduceIte]; obtain ⟨t, rfl⟩ := hev
            have ht_ne : t ≠ 0 := fun ht0 ↦ hn0 (by omega)
            rw [show (t + t) / 2 = t by omega, Pi.single_eq_of_ne ht_ne, zero_add]
            by_cases hpow : ∃ m : ℕ, t.natAbs = 2 ^ m
            · obtain ⟨m, hm⟩ := hpow; rcases Int.natAbs_eq t with ht_eq | ht_eq
              · have ht_pos : t = (2 ^ m : ℤ) := by rw [ht_eq, hm]; norm_cast
                rw [show t + t = (2 ^ (m + 1) : ℤ) by rw [ht_pos, pow_succ']; ring, ht_pos]
                simp [ψ, dyadicCoeff_two_pow]; ring
              · have ht_neg : t = -(2 ^ m : ℤ) := by rw [ht_eq, hm]; push_cast; rfl
                rw [show t + t = -(2 ^ (m + 1) : ℤ) by rw [ht_neg, pow_succ']; ring, ht_neg]
                simp [ψ, dyadicCoeff_neg_two_pow]; ring
            · have h1 : ψ.coeff (t + t) = 0 := dyadicCoeff_eq_zero_of_not_pow fun k ↦ by
                cases k with
                | zero => exact ⟨hn1, hnm1⟩
                | succ m =>
                  constructor <;> intro hk <;> apply hpow ⟨m, ?_⟩
                  · have : (t + t).natAbs = (2 ^ (m + 1) : ℤ).natAbs := by rw [hk]
                    rw [show (t + t).natAbs = 2 * t.natAbs by omega,
                      show (2 ^ (m + 1) : ℤ).natAbs = 2 ^ (m + 1) by
                        exact_mod_cast Int.natAbs_pow 2 (m + 1), pow_succ'] at this; omega
                  · have : (t + t).natAbs = (-(2 ^ (m + 1) : ℤ)).natAbs := by rw [hk]
                    rw [show (t + t).natAbs = 2 * t.natAbs by omega, Int.natAbs_neg,
                      show (2 ^ (m + 1) : ℤ).natAbs = 2 ^ (m + 1) by
                        exact_mod_cast Int.natAbs_pow 2 (m + 1), pow_succ'] at this; omega
              have h2 : ψ.coeff t = 0 := dyadicCoeff_eq_zero_of_not_pow fun k ↦ by
                constructor <;> intro hk <;> apply hpow ⟨k, ?_⟩ <;> [rw [hk]; rw [hk]] <;>
                  exact_mod_cast (by simp [Int.natAbs_neg, Int.natAbs_pow])
              simp [h1, h2]
          · simp only [hev, ↓reduceIte]
            have h1 : ψ.coeff n = 0 := dyadicCoeff_eq_zero_of_not_pow fun k ↦ by
              cases k with
              | zero => exact ⟨hn1, hnm1⟩
              | succ m =>
                constructor <;> intro hk <;> apply hev <;> rw [hk, pow_succ']
                · exact even_two_mul _
                · exact even_neg.2 (even_two_mul _)
            simp [h1]
  exact ⟨ψ, h_ortho, h_sol, fun m ↦ by simpa [ψ] using dyadicCoeff_two_pow a m⟩

/-- Disproof of the uniform-in-`r` amplitude threshold `a_⋆` in `thm: quant`:
for `quantPhi` (which satisfies all hypotheses `(i)`–`(viii)`), for every `a_star > 0` there exist
`a ∈ (0, a_star)` and `r ≥ 2` such that no solution `φ = a • (constMode 1 + ψ)` with
`⟪ψ, constMode 1⟫_{H⁰} = 0` and `ψ ∈ CircleRealSobolev r` satisfies `quantPhi φ ω = 0`. -/
theorem thmQuant_no_uniform_amplitude_bound (a_star : ℝ) (ha_star : 0 < a_star) :
    ∃ a, 0 < a ∧ a < a_star ∧ ∃ (r : ℝ) (hr : 2 ≤ r),
      ¬ ∃ (ψ : CircleRealSobolev 2) (ψ_r : CircleRealSobolev r) (ω : ℝ),
        inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ)
          (CircleRealSobolev.constMode 1) = 0 ∧
        CircleRealSobolev.inclusion hr ψ_r = ψ ∧
        quantPhi (a • (CircleRealSobolev.constMode 1 + ψ)) ω = 0 := by
  let a : ℝ := min (a_star / 2) (1 / 2)
  have ha_pos : 0 < a := lt_min (half_pos ha_star) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / a); let r : ℝ := max 2 (N : ℝ)
  have hr2 : 2 ≤ r := le_max_left _ _
  have h2r_ge : 2 / a ≤ (2 : ℝ) ^ r := by
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ r := by
      rw [← Real.rpow_natCast (2 : ℝ) N]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
    linarith
  refine ⟨a, ha_pos, (min_le_left _ _).trans_lt (half_lt_self ha_star), r, hr2, ?_⟩
  rintro ⟨ψ, ψ_r, ω, h_ortho, h_inc, h_sol⟩
  have hψ0 := coeff_zero_of_inner_constMode_zero h02_le h_ortho
  have hP_tot : quantP0 2 (a • (CircleRealSobolev.constMode 1 + ψ)) = a := by
    simp [quantP0_apply, hψ0]
  have h_coeff_dyadic : ∀ m : ℕ, ψ.coeff (2 ^ m) = ((a ^ (m + 1) / 2 : ℝ) : ℂ) := by
    intro m; induction m with
    | zero =>
      have hc1 := congrArg (fun u : CircleRealSobolev 0 ↦ u.coeff 1) h_sol
      simp only [quantPhi, quantPhiAt, hP_tot, CircleRealSobolev.coeff_zero,
        CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_add, CircleRealSobolev.coeff_smul,
        coeff_quantL0, CircleRealSobolev.coeff_constMode, coeff_quantT,
        CircleRealSobolev.coeff_cosMode, Complex.real_smul, Complex.ofReal_one,
        Int.cast_one, one_pow, one_mul, show ¬ Even (1 : ℤ) by decide, ↓reduceIte,
        Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : ℤ) ≠ 0 by decide),
        Pi.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)] at hc1
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha_pos.ne'
      have h_fac : (a : ℂ) * (ψ.coeff 1 - (a : ℂ) / 2) = 0 := by linear_combination hc1
      simpa using sub_eq_zero.1 ((mul_eq_zero.1 h_fac).resolve_left haC)
    | succ m ih =>
      have hcm := congrArg (fun u : CircleRealSobolev 0 ↦ u.coeff (2 ^ (m + 1))) h_sol
      have hne0 : (2 ^ (m + 1) : ℤ) ≠ 0 := by positivity
      have hne0_prev : (2 ^ m : ℤ) ≠ 0 := by positivity
      have hne1 : (2 ^ (m + 1) : ℤ) ≠ 1 := by
        have : (2 : ℤ) ≤ 2 ^ (m + 1) := by
          simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.succ_pos m))
        omega
      have hnem1 : (2 ^ (m + 1) : ℤ) ≠ -1 := by
        have : (0 : ℤ) < 2 ^ (m + 1) := by positivity
        omega
      have hev : Even (2 ^ (m + 1) : ℤ) := by rw [pow_succ']; exact even_two_mul _
      have hdiv : (2 ^ (m + 1) : ℤ) / 2 = (2 ^ m : ℤ) := by rw [pow_succ']; omega
      simp only [quantPhi, quantPhiAt, hP_tot, CircleRealSobolev.coeff_zero,
        CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_add, CircleRealSobolev.coeff_smul,
        coeff_quantL0, CircleRealSobolev.coeff_constMode, coeff_quantT,
        CircleRealSobolev.coeff_cosMode, Complex.real_smul,
        Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne0_prev,
        Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hnem1, hev, ↓reduceIte, hdiv, ih] at hcm
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha_pos.ne'
      have hnC : ((2 ^ (m + 1) : ℤ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.2 hne0)
      have h_fac : ((a : ℂ) * ((2 ^ (m + 1) : ℤ) : ℂ) ^ 2) *
          (ψ.coeff (2 ^ (m + 1)) - ((a ^ (m + 2) / 2 : ℝ) : ℂ)) = 0 := by
        push_cast at hcm ⊢; linear_combination hcm
      exact sub_eq_zero.1 ((mul_eq_zero.1 h_fac).resolve_left (mul_ne_zero haC hnC))
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (‖ψ_r‖ / a); let m : ℕ := max 1 m₀
  have hm_gt : ‖ψ_r‖ / a < (m : ℝ) := hm₀.trans_le (by exact_mod_cast le_max_right _ _)
  have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) :=
    by exact_mod_cast (by have := Nat.lt_two_pow_self (n := m - 1); omega : m ≤ 2 ^ (m - 1))
  have hcoeff_r : ψ_r.coeff (2 ^ m) = ((a ^ (m + 1) / 2 : ℝ) : ℂ) := by
    have hc := congrArg (fun u : CircleRealSobolev 2 ↦ u.coeff (2 ^ m)) h_inc
    simp only [CircleRealSobolev.coeff_inclusion] at hc; rw [hc, h_coeff_dyadic m]
  have hbound : CircleSobolev.weight r (2 ^ m) * ‖ψ_r.coeff (2 ^ m)‖ ≤ ‖ψ_r‖ := by
    have hnc := CircleRealSobolev.norm_coeff_le ψ_r (2 ^ m); rw [CircleSobolev.weight_neg] at hnc
    have hwpos := CircleSobolev.weight_pos r (2 ^ m)
    have hmul := mul_le_mul_of_nonneg_left hnc hwpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hwpos.ne', one_mul] at hmul
  have hw_lb : (2 / a) ^ m ≤ CircleSobolev.weight r (2 ^ m) := by
    rw [CircleSobolev.weight_def, show |((2 ^ m : ℤ) : ℝ)| = (2 : ℝ) ^ m by
      simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ m)]]
    have h2m_le : ((2 : ℝ) ^ m) ^ r ≤ (1 + (2 : ℝ) ^ m) ^ r :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hmul_exp : ((2 : ℝ) ^ m) ^ r = ((2 : ℝ) ^ r) ^ m := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ r) m, ← Real.rpow_mul (by norm_num), mul_comm]
    exact (pow_le_pow_left₀ (by positivity) h2r_ge m).trans (hmul_exp ▸ h2m_le)
  have hnorm_c : ‖ψ_r.coeff (2 ^ m)‖ = a ^ (m + 1) / 2 := by
    rw [hcoeff_r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hprod_lb : (2 : ℝ) ^ (m - 1) * a ≤ CircleSobolev.weight r (2 ^ m) * ‖ψ_r.coeff (2 ^ m)‖ := by
    rw [hnorm_c]
    calc (2 : ℝ) ^ (m - 1) * a = (2 / a) ^ m * (a ^ (m + 1) / 2) := by
          have hm1 : 1 ≤ m := le_max_left _ _; rw [div_pow, pow_succ a m]
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ (2 : ℝ) (m - 1)]
          field_simp [ha_pos.ne']
      _ ≤ CircleSobolev.weight r (2 ^ m) * (a ^ (m + 1) / 2) :=
          mul_le_mul_of_nonneg_right hw_lb (by positivity)
  have hlt_contr : ‖ψ_r‖ < (2 : ℝ) ^ (m - 1) * a :=
    ((div_lt_iff₀ ha_pos).1 hm_gt).trans_le (mul_le_mul_of_nonneg_right hm_pow ha_pos.le)
  linarith

end Papers.arxiv_2412_17733
