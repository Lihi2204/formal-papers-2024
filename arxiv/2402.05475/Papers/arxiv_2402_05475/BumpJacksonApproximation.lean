module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.MultiplierDuality
public import PaperLib.Analysis.Approximation.Jackson.Direct
public import PaperLib.Analysis.Fourier.PeriodicBumpDiscretization

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real Periodic Convolution, Minkowski Inequality, and Jackson–Bump Estimates

Real periodic convolution, Minkowski's integral inequality, and $L_p$-Jackson bump-approximation
machinery supporting Section 3 of Alexander Kushpel, *"Optimal linear approximation and isometric
extensions"* (`arXiv:2402.05475v1`), proved under standard Lean axioms:

1. `realCircleConv`: continuous real periodic convolution and Fourier-mode vanishing for the
   Jackson kernel (`realCosCoeff_realCircleConv_jackson_eq_zero`,
   `realSinCoeff_realCircleConv_jackson_eq_zero`, `realCosCoeff_realCircleConv_zero`).
2. `integral_rpow_integral_mul_le` and `eLpNorm_integral_mul_le`: Minkowski's integral inequality on
   `AddCircle (2 * Real.pi)` for `1 ≤ p < ∞`.
3. `integral_abs_sub_rpow_le_of_hasDerivAt`, `eLpNorm_realCircleConv_jackson_sub_le`,
   `exists_eLpNorm_periodicBumpSynthesis_deriv_le`, and `exists_jackson_bump_approx`: uniform $L_p$
   (`1 ≤ p < ∞`) Jackson error bound `‖J_m * g - g‖_p ≤ C_J * (M / m) * ‖g‖_p` for smooth
   periodic bump syntheses `g = AddCircle.periodicBumpSynthesis M c`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

section JacksonConvolution

local instance instFactPosTwoPiDisc : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Real periodic convolution `(K * f)(x) = ∫ y, K y * f (x - y) ∂haarAddCircle` on
`AddCircle (2 * Real.pi)`. -/
def realCircleConv (K f : AddCircle (2 * Real.pi) → ℝ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ y : AddCircle (2 * Real.pi), K y * f (x - y) ∂AddCircle.haarAddCircle

/-- Definitional formula for `realCircleConv`. -/
theorem realCircleConv_def (K f : AddCircle (2 * Real.pi) → ℝ) :
    realCircleConv K f =
      fun x ↦ ∫ y : AddCircle (2 * Real.pi), K y * f (x - y) ∂AddCircle.haarAddCircle := by
  rfl

/-- Pointwise evaluation formula for `realCircleConv`. -/
@[simp]
theorem realCircleConv_apply (K f : AddCircle (2 * Real.pi) → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    realCircleConv K f x =
      ∫ y : AddCircle (2 * Real.pi), K y * f (x - y) ∂AddCircle.haarAddCircle := by
  rfl

private lemma continuous_integral_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [FirstCountableTopology X] [CompactSpace X] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {F : X → Y → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun x ↦ ∫ y, F x y ∂μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine continuous_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · intro x
    exact (hF.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · intro x; filter_upwards with y; exact hM (x, y) (Set.mem_univ _)
  · filter_upwards with y
    exact hF.comp (Continuous.prodMk continuous_id continuous_const)

/-- Continuity of `realCircleConv K f` for continuous `K` and `f`. -/
@[fun_prop]
theorem continuous_realCircleConv {K f : AddCircle (2 * Real.pi) → ℝ}
    (hK : Continuous K) (hf : Continuous f) :
    Continuous (realCircleConv K f) :=
  continuous_integral_compact
    ((hK.comp continuous_snd).mul (hf.comp (continuous_fst.sub continuous_snd)))

private lemma ofReal_realCircleConv {K f : AddCircle (2 * Real.pi) → ℝ}
    (hK : Continuous K) (hf : Continuous f) (x : AddCircle (2 * Real.pi)) :
    ((realCircleConv K f x : ℝ) : ℂ) =
      AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (f y : ℂ)) x := by
  have hKc : Continuous (fun y ↦ (K y : ℂ)) := Complex.continuous_ofReal.comp hK
  have hf_int : Integrable (fun y ↦ (f y : ℂ)) AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hslice : Integrable (fun y ↦ (K y : ℂ) • (f (x - y) : ℂ)) AddCircle.haarAddCircle :=
    AddCircle.integrable_circleConv_slice_of_continuous_left hKc hf_int x
  have hre : (AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (f y : ℂ)) x).re =
      realCircleConv K f x := by
    rw [AddCircle.circleConv_apply, realCircleConv_apply]
    simpa [smul_eq_mul] using (Complex.reCLM.integral_comp_comm hslice).symm
  have him : (AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (f y : ℂ)) x).im = 0 := by
    rw [AddCircle.circleConv_apply]
    have hc := (Complex.imCLM.integral_comp_comm hslice).symm
    change (∫ y : AddCircle (2 * Real.pi),
        (K y : ℂ) • (f (x - y) : ℂ) ∂AddCircle.haarAddCircle).im = _ at hc
    rw [hc]; simp [smul_eq_mul]
  exact Complex.ext hre.symm (by simpa using him.symm)

private lemma fourierCoeff_eq_zero_of_mem_trigPolySubspace {D : ℕ}
    {P : C(AddCircle (2 * Real.pi), ℂ)}
    (hP : P ∈ AddCircle.trigPolySubspace (2 * Real.pi) D)
    {k : ℤ} (hk : (D : ℤ) < |k|) :
    fourierCoeff (P : AddCircle (2 * Real.pi) → ℂ) k = 0 := by
  rw [AddCircle.trigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem _ hg =>
    rcases hg with ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    have hkj : k ≠ j := fun h ↦ by
      have habs : |k| ≤ (D : ℤ) := abs_le.mpr ⟨h ▸ hj.1, h ▸ hj.2⟩
      omega
    rw [fourierCoeff_fourier, Pi.single_eq_of_ne hkj]
  | zero => simp [fourierCoeff]
  | add g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    have i₁ : Integrable (g₁ : AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
      g₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have i₂ : Integrable (g₂ : AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
      g₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    change fourierCoeff (⇑g₁ + ⇑g₂) k = 0
    rw [congr_fun (fourierCoeff.add i₁ i₂) k, Pi.add_apply, ih₁, ih₂, add_zero]
  | smul c g hg ih =>
    change fourierCoeff (c • (g : AddCircle (2 * Real.pi) → ℂ)) k = 0
    rw [fourierCoeff.const_smul, ih, smul_zero]

private lemma fourierCoeff_realCircleConv_eq {K f : AddCircle (2 * Real.pi) → ℝ}
    (hK : Continuous K) (hf : Continuous f) (k : ℤ) :
    fourierCoeff (fun x ↦ (realCircleConv K f x : ℂ)) k =
      fourierCoeff (fun y ↦ (K y : ℂ)) k * fourierCoeff (fun y ↦ (f y : ℂ)) k := by
  have hKc : Integrable (fun y : AddCircle (2 * Real.pi) ↦ (K y : ℂ)) AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp hK).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf_int : Integrable (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ))
      AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hof : (fun x ↦ (realCircleConv K f x : ℂ)) =
      AddCircle.circleConv (fun y ↦ (K y : ℂ)) (fun y ↦ (f y : ℂ)) :=
    funext (ofReal_realCircleConv hK hf)
  rw [hof, AddCircle.fourierCoeff_circleConv_mul hKc hf_int k]

private lemma fourierCoeff_jackson_re_eq_zero {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 * m - 2 < k) :
    fourierCoeff (fun y : AddCircle (2 * Real.pi) ↦ ((AddCircle.circleJacksonKernel m y).re : ℂ))
      (k : ℤ) = 0 := by
  have heq :
      (fun y : AddCircle (2 * Real.pi) ↦ ((AddCircle.circleJacksonKernel m y).re : ℂ)) =
        (⟨AddCircle.circleJacksonKernel m, AddCircle.continuous_circleJacksonKernel m⟩ :
          C(AddCircle (2 * Real.pi), ℂ)) := by
    ext y; exact AddCircle.ofReal_re_circleJacksonKernel m y
  rw [heq]
  exact fourierCoeff_eq_zero_of_mem_trigPolySubspace
    (AddCircle.circleJacksonKernel_mem_trigPolySubspace hm)
    (by rw [abs_of_nonneg (Int.natCast_nonneg k)]; exact_mod_cast hk)

/-- Real cosine Fourier coefficients of `realCircleConv` against the Jackson kernel vanish above
degree `2 * m - 2`. -/
theorem realCosCoeff_realCircleConv_jackson_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) {k : ℕ} (hk : 2 * m - 2 < k) :
    AddCircle.realCosCoeff
      (realCircleConv (fun y ↦ (AddCircle.circleJacksonKernel m y).re) f) k = 0 := by
  have hK_cont : Continuous
      (fun y : AddCircle (2 * Real.pi) ↦ (AddCircle.circleJacksonKernel m y).re) :=
    Complex.continuous_re.comp (AddCircle.continuous_circleJacksonKernel m)
  rw [AddCircle.realCosCoeff_def, fourierCoeff_realCircleConv_eq hK_cont hf (k : ℤ),
    fourierCoeff_jackson_re_eq_zero hm hk, zero_mul, Complex.zero_re, mul_zero]

/-- Real sine Fourier coefficients of `realCircleConv` against the Jackson kernel vanish above
degree `2 * m - 2`. -/
theorem realSinCoeff_realCircleConv_jackson_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) {k : ℕ} (hk : 2 * m - 2 < k) :
    AddCircle.realSinCoeff
      (realCircleConv (fun y ↦ (AddCircle.circleJacksonKernel m y).re) f) k = 0 := by
  have hK_cont : Continuous
      (fun y : AddCircle (2 * Real.pi) ↦ (AddCircle.circleJacksonKernel m y).re) :=
    Complex.continuous_re.comp (AddCircle.continuous_circleJacksonKernel m)
  rw [AddCircle.realSinCoeff_def, fourierCoeff_realCircleConv_eq hK_cont hf (k : ℤ),
    fourierCoeff_jackson_re_eq_zero hm hk, zero_mul, Complex.zero_im, mul_zero]

/-- Convolution preserves vanishing zeroth real cosine Fourier coefficient. -/
theorem realCosCoeff_realCircleConv_zero {K f : AddCircle (2 * Real.pi) → ℝ}
    (hK : Continuous K) (hf : Continuous f) (hf0 : AddCircle.realCosCoeff f 0 = 0) :
    AddCircle.realCosCoeff (realCircleConv K f) 0 = 0 := by
  have hfc0 : fourierCoeff (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) 0 = 0 := by
    have hre : (fourierCoeff (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) 0).re = 0 := by
      have := hf0; rw [AddCircle.realCosCoeff_def] at this; push_cast at this; linarith
    have him : (fourierCoeff (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) 0).im = 0 := by
      have := AddCircle.realSinCoeff_zero f
      rw [AddCircle.realSinCoeff_def] at this; push_cast at this; linarith
    exact Complex.ext hre him
  rw [AddCircle.realCosCoeff_def, Nat.cast_zero, fourierCoeff_realCircleConv_eq hK hf 0,
    hfc0, mul_zero, Complex.zero_re, mul_zero]

/-- **Minkowski's integral inequality** on `AddCircle (2 * Real.pi)` for continuous nonnegative
kernels `K ≥ 0`, continuous `H(x, y)`, and `1 ≤ p < ∞`. -/
theorem integral_rpow_integral_mul_le {p : ℝ} (hp : 1 ≤ p)
    {K : AddCircle (2 * Real.pi) → ℝ} (hK_cont : Continuous K) (hK_nn : ∀ y, 0 ≤ K y)
    {H : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ}
    (hH_cont : Continuous (Function.uncurry H)) :
    (∫ x : AddCircle (2 * Real.pi),
        |∫ y : AddCircle (2 * Real.pi), K y * H x y ∂AddCircle.haarAddCircle| ^ p
          ∂AddCircle.haarAddCircle) ^ (1 / p) ≤
      ∫ y : AddCircle (2 * Real.pi),
        K y * (∫ x : AddCircle (2 * Real.pi), |H x y| ^ p
          ∂AddCircle.haarAddCircle) ^ (1 / p)
        ∂AddCircle.haarAddCircle := by
  let G : AddCircle (2 * Real.pi) → ℝ :=
    fun x ↦ ∫ y : AddCircle (2 * Real.pi), K y * |H x y| ∂AddCircle.haarAddCircle
  have hG_cont : Continuous G :=
    continuous_integral_compact ((hK_cont.comp continuous_snd).mul hH_cont.abs)
  have hG_nn (x : AddCircle (2 * Real.pi)) : 0 ≤ G x :=
    integral_nonneg fun y ↦ mul_nonneg (hK_nn y) (abs_nonneg _)
  have hF_le_G (x : AddCircle (2 * Real.pi)) :
      |∫ y : AddCircle (2 * Real.pi), K y * H x y ∂AddCircle.haarAddCircle| ≤ G x := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn y)]
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h_pow_le :
      (∫ x : AddCircle (2 * Real.pi),
          |∫ y : AddCircle (2 * Real.pi), K y * H x y ∂AddCircle.haarAddCircle| ^ p
            ∂AddCircle.haarAddCircle) ^ (1 / p) ≤
        (∫ x : AddCircle (2 * Real.pi), G x ^ p ∂AddCircle.haarAddCircle) ^ (1 / p) := by
    refine Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    refine integral_mono ?_ ?_ fun x ↦ Real.rpow_le_rpow (abs_nonneg _) (hF_le_G x) hp_pos.le
    · have hF_cont : Continuous fun x : AddCircle (2 * Real.pi) ↦
          ∫ y : AddCircle (2 * Real.pi), K y * H x y ∂AddCircle.haarAddCircle :=
        continuous_integral_compact ((hK_cont.comp continuous_snd).mul hH_cont)
      exact (hF_cont.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · exact (hG_cont.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine h_pow_le.trans ?_
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [Real.rpow_one, one_div, inv_one, G]
    have hcont_prod : Continuous (Function.uncurry
        fun (x y : AddCircle (2 * Real.pi)) ↦ K y * |H x y|) :=
      (hK_cont.comp continuous_snd).mul hH_cont.abs
    rw [integral_integral_swap_of_hasCompactSupport hcont_prod (.of_compactSpace _)]
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul _ _))
  · let I_G : ℝ := ∫ x : AddCircle (2 * Real.pi), G x ^ p ∂AddCircle.haarAddCircle
    have hIG_nn : 0 ≤ I_G := integral_nonneg fun x ↦ Real.rpow_nonneg (hG_nn x) _
    have hPhi_cont : Continuous fun y : AddCircle (2 * Real.pi) ↦
        (∫ x : AddCircle (2 * Real.pi), |H x y| ^ p ∂AddCircle.haarAddCircle) ^ (1 / p) := by
      have hH_swap : Continuous (Function.uncurry fun y x ↦ |H x y| ^ p) :=
        ((hH_cont.comp continuous_swap).abs).rpow_const fun _ ↦ Or.inr hp_pos.le
      exact (continuous_integral_compact hH_swap).rpow_const fun _ ↦ Or.inr (by positivity)
    have hRHS_nn : 0 ≤ ∫ y : AddCircle (2 * Real.pi),
        K y * (∫ x : AddCircle (2 * Real.pi), |H x y| ^ p ∂AddCircle.haarAddCircle) ^ (1 / p)
          ∂AddCircle.haarAddCircle :=
      integral_nonneg fun y ↦ mul_nonneg (hK_nn y)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    rcases hIG_nn.eq_or_lt with hIG0 | hIG_pos
    · change I_G ^ (1 / p) ≤ _
      rw [← hIG0, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]; exact hRHS_nn
    · let r : ℝ := p / (p - 1)
      have hconj : p.HolderConjugate r := Real.holderConjugate_iff.mpr
        ⟨hp1, by dsimp [r]; field_simp [sub_ne_zero.mpr hp1.ne']; ring⟩
      let ψ : AddCircle (2 * Real.pi) → ℝ := fun x ↦ G x ^ (p - 1)
      have hψ_cont : Continuous ψ :=
        hG_cont.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp1).le
      have hψ_nn (x : AddCircle (2 * Real.pi)) : 0 ≤ ψ x := Real.rpow_nonneg (hG_nn x) _
      have hG_mul_ψ (x : AddCircle (2 * Real.pi)) : G x * ψ x = G x ^ p := by
        rcases (hG_nn x).eq_or_lt with hx0 | hx_pos
        · simp [ψ, ← hx0, (sub_pos.mpr hp1).ne', hp_pos.ne']
        · change G x * G x ^ (p - 1) = G x ^ p
          conv_lhs => lhs; rw [← Real.rpow_one (G x)]
          rw [← Real.rpow_add hx_pos]
          congr 1; ring
      have hψ_rpow (x : AddCircle (2 * Real.pi)) : ψ x ^ r = G x ^ p := by
        change (G x ^ (p - 1)) ^ r = G x ^ p
        rw [← Real.rpow_mul (hG_nn x), hconj.sub_one_mul_conj]
      have hprod_cont : Continuous (Function.uncurry
          fun (x y : AddCircle (2 * Real.pi)) ↦ ψ x * (K y * |H x y|)) :=
        (hψ_cont.comp continuous_fst).mul ((hK_cont.comp continuous_snd).mul hH_cont.abs)
      have hIG_eq : I_G = ∫ y : AddCircle (2 * Real.pi),
          K y * (∫ x : AddCircle (2 * Real.pi), ψ x * |H x y| ∂AddCircle.haarAddCircle)
            ∂AddCircle.haarAddCircle := by
        calc I_G = ∫ x, G x * ψ x ∂AddCircle.haarAddCircle :=
              integral_congr_ae (Eventually.of_forall fun x ↦ (hG_mul_ψ x).symm)
          _ = ∫ x, ∫ y, ψ x * (K y * |H x y|) ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle :=
              integral_congr_ae (Eventually.of_forall fun x ↦ by
                dsimp [G]; rw [mul_comm, ← integral_const_mul])
          _ = ∫ y, ∫ x, ψ x * (K y * |H x y|) ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle :=
              integral_integral_swap_of_hasCompactSupport hprod_cont (.of_compactSpace _)
          _ = ∫ y, K y * ∫ x, ψ x * |H x y| ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
              refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
              dsimp only
              rw [integral_congr_ae (Eventually.of_forall fun x ↦
                show ψ x * (K y * |H x y|) = K y * (ψ x * |H x y|) by ring), integral_const_mul]
      have hholder (y : AddCircle (2 * Real.pi)) :
          ∫ x : AddCircle (2 * Real.pi), ψ x * |H x y| ∂AddCircle.haarAddCircle ≤
            I_G ^ (1 / r) *
              (∫ x : AddCircle (2 * Real.pi), |H x y| ^ p ∂AddCircle.haarAddCircle) ^ (1 / p) := by
        have hmem_ψ : MemLp ψ (ENNReal.ofReal r) AddCircle.haarAddCircle :=
          hψ_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
        have hmem_H : MemLp (fun x ↦ |H x y|) (ENNReal.ofReal p) AddCircle.haarAddCircle :=
          ((hH_cont.comp (Continuous.prodMk continuous_id continuous_const)).abs)
            |>.memLp_of_hasCompactSupport (.of_compactSpace _)
        have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
          (Eventually.of_forall hψ_nn) (Eventually.of_forall fun _ ↦ abs_nonneg _) hmem_ψ hmem_H
        simpa only [hψ_rpow] using hh
      have hIG_le : I_G ≤ I_G ^ (1 / r) * ∫ y : AddCircle (2 * Real.pi),
          K y * (∫ x : AddCircle (2 * Real.pi), |H x y| ^ p ∂AddCircle.haarAddCircle) ^ (1 / p)
            ∂AddCircle.haarAddCircle := by
        conv_lhs => rw [hIG_eq]
        rw [← integral_const_mul]
        refine integral_mono ?_ ?_ fun y ↦ ?_
        · have hinner : Continuous fun y : AddCircle (2 * Real.pi) ↦
              ∫ x : AddCircle (2 * Real.pi), ψ x * |H x y| ∂AddCircle.haarAddCircle :=
            continuous_integral_compact
              ((hψ_cont.comp continuous_snd).mul (hH_cont.comp continuous_swap).abs)
          exact (hK_cont.mul hinner).integrable_of_hasCompactSupport (.of_compactSpace _)
        · exact ((hK_cont.mul hPhi_cont).const_mul _).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        · calc K y * ∫ x, ψ x * |H x y| ∂AddCircle.haarAddCircle
              ≤ K y * (I_G ^ (1 / r) *
                  (∫ x, |H x y| ^ p ∂AddCircle.haarAddCircle) ^ (1 / p)) :=
                mul_le_mul_of_nonneg_left (hholder y) (hK_nn y)
            _ = I_G ^ (1 / r) *
                  (K y * (∫ x, |H x y| ^ p ∂AddCircle.haarAddCircle) ^ (1 / p)) := by ring
      have hr_pos : 0 < I_G ^ (1 / r) := Real.rpow_pos_of_pos hIG_pos _
      have hsplit_IG : I_G ^ (1 / p) * I_G ^ (1 / r) = I_G := by
        rw [← Real.rpow_add hIG_pos, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
      conv at hIG_le => lhs; rw [← hsplit_IG]
      change I_G ^ (1 / p) ≤ _
      rw [mul_comm (I_G ^ (1 / r))] at hIG_le
      exact le_of_mul_le_mul_right hIG_le hr_pos

/-- Minkowski's integral inequality in `eLpNorm` form (`1 ≤ p < ∞`) on `AddCircle (2 * Real.pi)`. -/
theorem eLpNorm_integral_mul_le {p : ℝ≥0} (hp : 1 ≤ p)
    {K : AddCircle (2 * Real.pi) → ℝ} (hK_cont : Continuous K) (hK_nn : ∀ y, 0 ≤ K y)
    {H : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ}
    (hH_cont : Continuous (Function.uncurry H)) :
    eLpNorm (fun x ↦ ∫ y : AddCircle (2 * Real.pi), K y * H x y ∂AddCircle.haarAddCircle)
        (p : ℝ≥0∞) AddCircle.haarAddCircle ≤
      ENNReal.ofReal (∫ y : AddCircle (2 * Real.pi),
        K y * (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal
          ∂AddCircle.haarAddCircle) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
  have hF_cont : Continuous fun x : AddCircle (2 * Real.pi) ↦
      ∫ y : AddCircle (2 * Real.pi), K y * H x y ∂AddCircle.haarAddCircle :=
    continuous_integral_compact ((hK_cont.comp continuous_snd).mul hH_cont)
  have hF_mem : MemLp (fun x ↦ ∫ y, K y * H x y ∂AddCircle.haarAddCircle)
      (p : ℝ≥0∞) AddCircle.haarAddCircle :=
    hF_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hH_mem (y : AddCircle (2 * Real.pi)) :
      MemLp (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle :=
    (hH_cont.comp (Continuous.prodMk continuous_id continuous_const)).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hF_eval : (eLpNorm (fun x ↦ ∫ y, K y * H x y ∂AddCircle.haarAddCircle)
        (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal =
      (∫ x, |∫ y, K y * H x y ∂AddCircle.haarAddCircle| ^ (p : ℝ)
        ∂AddCircle.haarAddCircle) ^ (1 / (p : ℝ)) := by
    rw [hF_mem.eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp [Real.norm_eq_abs, one_div]
  have hH_eval (y : AddCircle (2 * Real.pi)) :
      (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal =
      (∫ x, |H x y| ^ (p : ℝ) ∂AddCircle.haarAddCircle) ^ (1 / (p : ℝ)) := by
    rw [(hH_mem y).eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp [Real.norm_eq_abs, one_div]
  rw [← ENNReal.ofReal_toReal hF_mem.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hF_eval]
  simp_rw [hH_eval]
  exact integral_rpow_integral_mul_le (by exact_mod_cast hp) hK_cont hK_nn hH_cont

/-- Shift $L_p$-modulus bound for $C^1$ functions on `AddCircle (2 * Real.pi)` (`1 ≤ p < ∞`):
`(∫ x, |g (x - y) - g x| ^ p) ^ (1 / p) ≤ dist y 0 * (∫ x, |g' x| ^ p) ^ (1 / p)`. -/
theorem integral_abs_sub_rpow_le_of_hasDerivAt {p : ℝ} (hp : 1 ≤ p)
    {g g' : AddCircle (2 * Real.pi) → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (s : AddCircle (2 * Real.pi)))
      (g' (t : AddCircle (2 * Real.pi))) t)
    (y : AddCircle (2 * Real.pi)) :
    (∫ x : AddCircle (2 * Real.pi), |g (x - y) - g x| ^ p
        ∂AddCircle.haarAddCircle) ^ (1 / p) ≤
      dist y 0 * (∫ x : AddCircle (2 * Real.pi), |g' x| ^ p
        ∂AddCircle.haarAddCircle) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨s, hs_coe, hs_abs, -⟩ := AddCircle.exists_coe_eq_and_abs_eq_norm y
  have hs_dist : |s| = dist y 0 := by rw [hs_abs, dist_zero_right]
  rcases eq_or_ne s 0 with rfl | hs0
  · have hy0 : y = 0 := by simpa using hs_coe.symm
    have h0 : (∫ x : AddCircle (2 * Real.pi), |g (x - y) - g x| ^ p ∂AddCircle.haarAddCircle) ^
        (1 / p) = 0 := by
      have h0z : (fun x : AddCircle (2 * Real.pi) ↦ |g (x - y) - g x| ^ p) = fun _ ↦ 0 :=
        funext fun x ↦ by simp [hy0, Real.zero_rpow hp_pos.ne']
      rw [h0z, integral_zero, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    rw [h0]
    exact mul_nonneg dist_nonneg
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  · let a : ℝ := min 0 s
    let b : ℝ := max 0 s
    have hab_lt : a < b := by rcases lt_or_gt_of_ne hs0 with h | h <;> simp [a, b, h]
    have hab_le : a ≤ b := hab_lt.le
    have hba_eq : b - a = dist y 0 := by
      rw [← hs_dist]
      rcases lt_or_gt_of_ne hs0 with h | h <;> simp [a, b, h.le, abs_of_neg, abs_of_pos, h]
    let μ_ab : Measure ℝ := volume.restrict (Set.Ioc a b)
    have hfin_ab : IsFiniteMeasure μ_ab :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hμ_ab_real : μ_ab.real Set.univ = dist y 0 := by
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab_le), hba_eq]
    have hpt (x : AddCircle (2 * Real.pi)) :
        |g (x - y) - g x| ≤ ∫ u : ℝ, |g' (x - (u : AddCircle (2 * Real.pi)))| ∂μ_ab := by
      induction x using QuotientAddGroup.induction_on with | H t =>
      let φ : ℝ → ℝ := fun u ↦ g (((t - u : ℝ) : AddCircle (2 * Real.pi)))
      have hφ (u : ℝ) : HasDerivAt φ (-g' (((t - u : ℝ) : AddCircle (2 * Real.pi)))) u := by
        have h1 : HasDerivAt (fun r : ℝ ↦ t - r) (0 - 1) u :=
          (hasDerivAt_const u t).sub (hasDerivAt_id u)
        exact ((hderiv (t - u)).comp u h1).congr_deriv (by ring)
      have hint_d : IntervalIntegrable
          (fun u : ℝ ↦ -g' (((t - u : ℝ) : AddCircle (2 * Real.pi)))) volume a b :=
        ((hg'.comp (AddCircle.continuous_mk' (2 * Real.pi) |>.comp
          (continuous_const.sub continuous_id))).neg).intervalIntegrable a b
      have hsub_int : |φ b - φ a| ≤
          ∫ u : ℝ in a..b, |-g' (((t - u : ℝ) : AddCircle (2 * Real.pi)))| := by
        have hni := intervalIntegral.norm_integral_le_integral_norm
          (f := fun u : ℝ ↦ -g' (((t - u : ℝ) : AddCircle (2 * Real.pi)))) (μ := volume) hab_le
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hφ u) hint_d] at hni
        simpa only [Real.norm_eq_abs] using hni
      have hcoe (u : ℝ) : (((t - u : ℝ) : AddCircle (2 * Real.pi))) =
          (t : AddCircle (2 * Real.pi)) - (u : AddCircle (2 * Real.pi)) := rfl
      have hφ_diff : |g ((t : AddCircle (2 * Real.pi)) - y) -
          g (t : AddCircle (2 * Real.pi))| = |φ b - φ a| := by
        rcases lt_or_gt_of_ne hs0 with h | h
        · simp [φ, a, b, h.le, ← hs_coe, hcoe, abs_sub_comm]
        · simp [φ, a, b, h.le, ← hs_coe, hcoe]
      rw [hφ_diff]
      refine hsub_int.trans_eq ?_
      rw [intervalIntegral.integral_of_le hab_le]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [abs_neg, hcoe]
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (f := g') hg'.continuousOn
    have hM_nn : 0 ≤ M := (norm_nonneg (g' 0)).trans (hM 0 (Set.mem_univ _))
    have hg'_trans (u : ℝ) :
        ∫ x : AddCircle (2 * Real.pi), |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p
            ∂AddCircle.haarAddCircle =
          ∫ x : AddCircle (2 * Real.pi), |g' x| ^ p ∂AddCircle.haarAddCircle := by
      have h := MeasureTheory.integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
        (fun x : AddCircle (2 * Real.pi) ↦ |g' x| ^ p) (-(u : AddCircle (2 * Real.pi)))
      simpa only [sub_eq_add_neg] using h
    have hswap_int : Integrable (Function.uncurry fun (x : AddCircle (2 * Real.pi)) (u : ℝ) ↦
          |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p)
        (AddCircle.haarAddCircle.prod μ_ab) := by
      have hcont : Continuous (Function.uncurry fun (x : AddCircle (2 * Real.pi)) (u : ℝ) ↦
          |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p) :=
        ((hg'.comp (continuous_fst.sub
          ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd))).abs).rpow_const
          fun _ ↦ Or.inr hp_pos.le
      refine (integrable_const (M ^ p)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun xu ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using hM _ (Set.mem_univ _)) hp_pos.le
    have hdiff_cont : Continuous fun x : AddCircle (2 * Real.pi) ↦ |g (x - y) - g x| ^ p :=
      ((hg.comp (continuous_id.sub continuous_const)).sub hg).abs.rpow_const
        fun _ ↦ Or.inr hp_pos.le
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp only [Real.rpow_one, one_div, inv_one]
      have hdiff_int1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦ |g (x - y) - g x|)
          AddCircle.haarAddCircle :=
        ((hg.comp (continuous_id.sub continuous_const)).sub hg).abs.integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hswap1 : Integrable (Function.uncurry fun (x : AddCircle (2 * Real.pi)) (u : ℝ) ↦
          |g' (x - (u : AddCircle (2 * Real.pi)))|) (AddCircle.haarAddCircle.prod μ_ab) := by
        simpa [Real.rpow_one] using hswap_int
      have h1 : ∫ x : AddCircle (2 * Real.pi), |g (x - y) - g x| ∂AddCircle.haarAddCircle ≤
          ∫ x : AddCircle (2 * Real.pi), ∫ u : ℝ,
            |g' (x - (u : AddCircle (2 * Real.pi)))| ∂μ_ab ∂AddCircle.haarAddCircle :=
        integral_mono hdiff_int1 hswap1.integral_prod_left hpt
      rw [MeasureTheory.integral_integral_swap hswap1] at h1
      refine h1.trans_eq ?_
      have hg'_trans1 (u : ℝ) :
          ∫ x : AddCircle (2 * Real.pi), |g' (x - (u : AddCircle (2 * Real.pi)))|
              ∂AddCircle.haarAddCircle =
            ∫ x : AddCircle (2 * Real.pi), |g' x| ∂AddCircle.haarAddCircle := by
        simpa [Real.rpow_one] using hg'_trans u
      simp_rw [hg'_trans1]
      rw [integral_const, smul_eq_mul, hμ_ab_real]
    · let q : ℝ := p / (p - 1)
      have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr
        ⟨hp1, by dsimp [q]; field_simp [sub_ne_zero.mpr hp1.ne']; ring⟩
      have hpt_rpow (x : AddCircle (2 * Real.pi)) :
          |g (x - y) - g x| ^ p ≤
            (dist y 0) ^ (p - 1) *
              ∫ u : ℝ, |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p ∂μ_ab := by
        let fn : ℝ → ℝ := fun u ↦ |g' (x - (u : AddCircle (2 * Real.pi)))|
        have hfn_cont : Continuous fn :=
          (hg'.comp (continuous_const.sub (AddCircle.continuous_mk' (2 * Real.pi)))).abs
        have hfn_mem : MemLp fn (ENNReal.ofReal p) μ_ab :=
          MemLp.of_bound hfn_cont.aestronglyMeasurable M
            (Eventually.of_forall fun u ↦ by
              change ‖|g' (x - (u : AddCircle (2 * Real.pi)))|‖ ≤ M
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              simpa [Real.norm_eq_abs] using hM _ (Set.mem_univ _))
        have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal q) μ_ab := memLp_const 1
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ ↦ zero_le_one) hfn_mem h1_mem
        have h1_int :
            (∫ _u : ℝ, (1 : ℝ) ^ q ∂μ_ab) ^ (1 / q) = (dist y 0) ^ (1 / q) := by
          simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one, hμ_ab_real]
        have hint_mul : ∫ u : ℝ, fn u * 1 ∂μ_ab = ∫ u : ℝ, fn u ∂μ_ab := by simp
        rw [hint_mul, h1_int] at hholder
        have hle_prod : |g (x - y) - g x| ≤
            (∫ u : ℝ, fn u ^ p ∂μ_ab) ^ (1 / p) * (dist y 0) ^ (1 / q) :=
          (hpt x).trans hholder
        have hpow : |g (x - y) - g x| ^ p ≤
            ((∫ u : ℝ, fn u ^ p ∂μ_ab) ^ (1 / p) * (dist y 0) ^ (1 / q)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hle_prod hp_pos.le
        have hInt_nn : 0 ≤ ∫ u : ℝ, fn u ^ p ∂μ_ab :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        rw [Real.mul_rpow (Real.rpow_nonneg hInt_nn _) (Real.rpow_nonneg dist_nonneg _),
          ← Real.rpow_mul hInt_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul dist_nonneg,
          show (1 / q) * p = p - 1 by
            have := hconj.inv_add_inv_eq_one
            have hq_inv : 1 / q = 1 - 1 / p := by
              rw [one_div, one_div] at *; linarith
            rw [hq_inv, sub_mul, one_mul, one_div_mul_cancel hp_pos.ne']] at hpow
        exact hpow.trans_eq (mul_comm _ _)
      have hswap' : Integrable (Function.uncurry fun (x : AddCircle (2 * Real.pi)) (u : ℝ) ↦
            |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p)
          (AddCircle.haarAddCircle.prod μ_ab) := hswap_int
      have hdiff_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ |g (x - y) - g x| ^ p)
          AddCircle.haarAddCircle :=
        hdiff_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hrhs_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦
            (dist y 0) ^ (p - 1) *
              ∫ u : ℝ, |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p ∂μ_ab)
          AddCircle.haarAddCircle :=
        hswap'.integral_prod_left.const_mul _
      have hint_x :
          ∫ x : AddCircle (2 * Real.pi), |g (x - y) - g x| ^ p ∂AddCircle.haarAddCircle ≤
            (dist y 0) ^ (p - 1) * ∫ x : AddCircle (2 * Real.pi),
              ∫ u : ℝ, |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p ∂μ_ab
              ∂AddCircle.haarAddCircle := by
        calc ∫ x, |g (x - y) - g x| ^ p ∂AddCircle.haarAddCircle
            ≤ ∫ x, (dist y 0) ^ (p - 1) *
                ∫ u : ℝ, |g' (x - (u : AddCircle (2 * Real.pi)))| ^ p ∂μ_ab
                ∂AddCircle.haarAddCircle := integral_mono hdiff_int hrhs_int hpt_rpow
          _ = _ := integral_const_mul _ _
      rw [MeasureTheory.integral_integral_swap hswap'] at hint_x
      simp_rw [hg'_trans] at hint_x
      rw [integral_const, smul_eq_mul, hμ_ab_real] at hint_x
      have hdist_pos : 0 < dist y 0 := by rw [← hs_dist]; exact abs_pos.mpr hs0
      have hdist_pow : (dist y 0) ^ (p - 1) * (dist y 0 *
          ∫ x : AddCircle (2 * Real.pi), |g' x| ^ p ∂AddCircle.haarAddCircle) =
          (dist y 0) ^ p *
            ∫ x : AddCircle (2 * Real.pi), |g' x| ^ p ∂AddCircle.haarAddCircle := by
        rw [← mul_assoc]
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one (dist y 0)]
        rw [← Real.rpow_add hdist_pos, sub_add_cancel]
      rw [hdist_pow] at hint_x
      have hrpow := Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_x
        (by positivity : 0 ≤ 1 / p)
      refine hrpow.trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg dist_nonneg _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Jackson $L_p$-approximation estimate (`1 ≤ p < ∞`) for `C^1` functions on
`AddCircle (2 * Real.pi)`:
`eLpNorm (realCircleConv (circleJacksonKernel m · |>.re) g - g) p haarAddCircle ≤
  ENNReal.ofReal (2 * Real.pi / (Real.sqrt 2 * m)) * eLpNorm g' p haarAddCircle`. -/
theorem eLpNorm_realCircleConv_jackson_sub_le {p : ℝ≥0} (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    {g g' : AddCircle (2 * Real.pi) → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (s : AddCircle (2 * Real.pi)))
      (g' (t : AddCircle (2 * Real.pi))) t) :
    eLpNorm (fun x ↦ realCircleConv (fun y ↦ (AddCircle.circleJacksonKernel m y).re) g x - g x)
        (p : ℝ≥0∞) AddCircle.haarAddCircle ≤
      ENNReal.ofReal (2 * Real.pi / (Real.sqrt 2 * (m : ℝ))) *
        eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle := by
  let K : AddCircle (2 * Real.pi) → ℝ := fun y ↦ (AddCircle.circleJacksonKernel m y).re
  let H : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ := fun x y ↦ g (x - y) - g x
  have hK_cont : Continuous K :=
    Complex.continuous_re.comp (AddCircle.continuous_circleJacksonKernel m)
  have hK_nn (y : AddCircle (2 * Real.pi)) : 0 ≤ K y :=
    AddCircle.circleJacksonKernel_re_nonneg m y
  have hH_cont : Continuous (Function.uncurry H) :=
    (hg.comp (continuous_fst.sub continuous_snd)).sub (hg.comp continuous_fst)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
  have hdiff_eq (x : AddCircle (2 * Real.pi)) :
      realCircleConv K g x - g x = ∫ y : AddCircle (2 * Real.pi), K y * H x y
        ∂AddCircle.haarAddCircle := by
    have hi1 : Integrable (fun y : AddCircle (2 * Real.pi) ↦ K y * g (x - y))
        AddCircle.haarAddCircle :=
      (hK_cont.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hi2 : Integrable (fun y : AddCircle (2 * Real.pi) ↦ K y * g x)
        AddCircle.haarAddCircle :=
      (hK_cont.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [realCircleConv_apply]
    have hg_eq : g x = ∫ y : AddCircle (2 * Real.pi), K y * g x ∂AddCircle.haarAddCircle := by
      rw [integral_mul_const, AddCircle.integral_re_circleJacksonKernel (T := 2 * Real.pi) hm,
        one_mul]
    conv_lhs => rhs; rw [hg_eq]
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp [H]; ring
  have hg'_mem : MemLp g' (p : ℝ≥0∞) AddCircle.haarAddCircle :=
    hg'.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hg'_eval : (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal =
      (∫ x : AddCircle (2 * Real.pi), |g' x| ^ (p : ℝ) ∂AddCircle.haarAddCircle) ^
        (1 / (p : ℝ)) := by
    rw [hg'_mem.eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp [Real.norm_eq_abs, one_div]
  have hH_mem (y : AddCircle (2 * Real.pi)) :
      MemLp (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle :=
    (hH_cont.comp (Continuous.prodMk continuous_id continuous_const)).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hH_eval (y : AddCircle (2 * Real.pi)) :
      (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal ≤
        dist y 0 * (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal := by
    rw [(hH_mem y).eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _), hg'_eval]
    simp only [Real.norm_eq_abs, one_div, H]
    simpa [one_div] using
      integral_abs_sub_rpow_le_of_hasDerivAt (by exact_mod_cast hp) hg hg' hderiv y
  have hH_cont_norm : Continuous fun y : AddCircle (2 * Real.pi) ↦
      (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal := by
    have h_swap : Continuous (Function.uncurry fun y x ↦ |H x y| ^ (p : ℝ)) :=
      ((hH_cont.comp continuous_swap).abs).rpow_const fun _ ↦ Or.inr hp_pos.le
    have h_eq : (fun y : AddCircle (2 * Real.pi) ↦
          (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal) =
        fun y ↦ (∫ x : AddCircle (2 * Real.pi), |H x y| ^ (p : ℝ)
          ∂AddCircle.haarAddCircle) ^ (1 / (p : ℝ)) := by
      ext y
      rw [(hH_mem y).eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      simp [Real.norm_eq_abs, one_div]
    rw [h_eq]
    exact (continuous_integral_compact h_swap).rpow_const fun _ ↦ Or.inr (by positivity)
  have hmink := eLpNorm_integral_mul_le hp hK_cont hK_nn hH_cont
  have hint_le :
      ∫ y : AddCircle (2 * Real.pi),
          K y * (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal
          ∂AddCircle.haarAddCircle ≤
        2 * Real.pi / (Real.sqrt 2 * (m : ℝ)) *
          (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal := by
    have h1 :
        ∫ y : AddCircle (2 * Real.pi),
            K y * (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal
            ∂AddCircle.haarAddCircle ≤
          ∫ y : AddCircle (2 * Real.pi),
            (dist y 0 * K y) * (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal
            ∂AddCircle.haarAddCircle := by
      refine integral_mono
        ((hK_cont.mul hH_cont_norm).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((continuous_id.dist continuous_const).mul hK_cont).mul continuous_const
          |>.integrable_of_hasCompactSupport (.of_compactSpace _))
        fun y ↦ ?_
      calc K y * (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal
          ≤ K y * (dist y 0 * (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal) :=
            mul_le_mul_of_nonneg_left (hH_eval y) (hK_nn y)
        _ = (dist y 0 * K y) * (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal := by ring
    refine h1.trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (AddCircle.integral_dist_mul_circleJacksonKernel_le_sqrt_two (T := 2 * Real.pi) hm)
      ENNReal.toReal_nonneg
  calc eLpNorm (fun x ↦ realCircleConv K g x - g x) (p : ℝ≥0∞) AddCircle.haarAddCircle
      = eLpNorm (fun x ↦ ∫ y, K y * H x y ∂AddCircle.haarAddCircle) (p : ℝ≥0∞)
          AddCircle.haarAddCircle := by rw [funext hdiff_eq]
    _ ≤ ENNReal.ofReal (∫ y, K y *
          (eLpNorm (fun x ↦ H x y) (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal
          ∂AddCircle.haarAddCircle) := hmink
    _ ≤ ENNReal.ofReal (2 * Real.pi / (Real.sqrt 2 * (m : ℝ)) *
          (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal) :=
        ENNReal.ofReal_le_ofReal hint_le
    _ = ENNReal.ofReal (2 * Real.pi / (Real.sqrt 2 * (m : ℝ))) *
          eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hg'_mem.eLpNorm_ne_top]

private lemma deriv_unitBump_eq_zero_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo (1 / 4) (3 / 4)) :
    deriv AddCircle.unitBump t = 0 := by
  have hc : Continuous (deriv AddCircle.unitBump) :=
    AddCircle.contDiff_unitBump.continuous_deriv (by norm_num)
  have hlt : ∀ s : ℝ, s < 1 / 4 → deriv AddCircle.unitBump s = 0 := fun s hs ↦ by
    have hev : (fun r : ℝ ↦ AddCircle.unitBump r) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun r hr ↦
        AddCircle.unitBump_of_le_quarter hr.le
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hgt : ∀ s : ℝ, 3 / 4 < s → deriv AddCircle.unitBump s = 0 := fun s hs ↦ by
    have hev : (fun r : ℝ ↦ AddCircle.unitBump r) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦
        AddCircle.unitBump_of_three_quarters_le hr.le
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | hlt_t
    · let u : ℕ → ℝ := fun n ↦ 1 / 4 - 1 / ((n : ℝ) + 1)
      have hu_lim : Tendsto u atTop (𝓝 (1 / 4 : ℝ)) := by
        simpa [u] using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hu_zero : ∀ n : ℕ, deriv AddCircle.unitBump (u n) = 0 := fun n ↦
        hlt _ (by dsimp [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have h_lim := (hc.continuousAt.tendsto).comp hu_lim
      simp only [Function.comp_def, hu_zero] at h_lim
      exact tendsto_nhds_unique h_lim tendsto_const_nhds
    · exact hlt t hlt_t
  · rcases eq_or_lt_of_le hge with h_eq | hgt_t
    · rw [← h_eq]
      let u : ℕ → ℝ := fun n ↦ 3 / 4 + 1 / ((n : ℝ) + 1)
      have hu_lim : Tendsto u atTop (𝓝 (3 / 4 : ℝ)) := by
        simpa [u] using (tendsto_const_nhds (x := (3 / 4 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hu_zero : ∀ n : ℕ, deriv AddCircle.unitBump (u n) = 0 := fun n ↦
        hgt _ (by dsimp [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have h_lim := (hc.continuousAt.tendsto).comp hu_lim
      simp only [Function.comp_def, hu_zero] at h_lim
      exact tendsto_nhds_unique h_lim tendsto_const_nhds
    · exact hgt t hgt_t

private def periodicBumpDeriv (M : ℕ) (j : Fin M) (x : AddCircle (2 * Real.pi)) : ℝ :=
  (M : ℝ) / (2 * Real.pi) *
    deriv AddCircle.unitBump
      ((M : ℝ) * (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) / (2 * Real.pi) - (j : ℝ))

private lemma periodicBumpDeriv_coe_of_mem_Ico (M : ℕ) (j : Fin M) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    periodicBumpDeriv M j (θ : AddCircle (2 * Real.pi)) =
      (M : ℝ) / (2 * Real.pi) * deriv AddCircle.unitBump ((M : ℝ) * θ / (2 * Real.pi) - (j : ℝ)) :=
  by rw [periodicBumpDeriv, AddCircle.equivIco_coe_of_mem (by simpa using hθ)]

private lemma continuous_periodicBumpDeriv (M : ℕ) (j : Fin M) :
    Continuous (periodicBumpDeriv M j) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Fin.elim0 j
  have hc_du : Continuous (deriv AddCircle.unitBump) :=
    AddCircle.contDiff_unitBump.continuous_deriv (by norm_num)
  rw [show periodicBumpDeriv M j = AddCircle.liftIco (2 * Real.pi) 0
      (fun θ ↦ (M : ℝ) / (2 * Real.pi) *
        deriv AddCircle.unitBump ((M : ℝ) * θ / (2 * Real.pi) - (j : ℝ))) by
    ext x; simp [periodicBumpDeriv, AddCircle.liftIco]]
  refine AddCircle.liftIco_zero_continuous ?_
    ((hc_du.comp (by fun_prop)).const_mul _).continuousOn
  have h0 : deriv AddCircle.unitBump ((M : ℝ) * 0 / (2 * Real.pi) - (j : ℝ)) = 0 :=
    deriv_unitBump_eq_zero_of_not_mem_Ioo (fun h ↦ by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      rw [Set.mem_Ioo, mul_zero, zero_div, zero_sub] at h
      linarith [h.1])
  have h2pi : deriv AddCircle.unitBump ((M : ℝ) * (2 * Real.pi) / (2 * Real.pi) - (j : ℝ)) = 0 :=
    deriv_unitBump_eq_zero_of_not_mem_Ioo (fun h ↦ by
      have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.2
      rw [Set.mem_Ioo, show (M : ℝ) * (2 * Real.pi) / (2 * Real.pi) = M by
        field_simp [Real.pi_ne_zero]] at h
      linarith [h.2])
  rw [h0, h2pi]

private lemma periodicBumpDeriv_disjoint (M : ℕ) {j₁ j₂ : Fin M} (hj : j₁ ≠ j₂)
    (x : AddCircle (2 * Real.pi)) :
    periodicBumpDeriv M j₁ x * periodicBumpDeriv M j₂ x = 0 := by
  by_cases h1 : periodicBumpDeriv M j₁ x = 0
  · simp [h1]
  by_cases h2 : periodicBumpDeriv M j₂ x = 0
  · simp [h2]
  have hdu1 : deriv AddCircle.unitBump
      ((M : ℝ) * (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) / (2 * Real.pi) - (j₁ : ℝ)) ≠ 0 :=
    fun h ↦ h1 (by simp [periodicBumpDeriv, h])
  have hdu2 : deriv AddCircle.unitBump
      ((M : ℝ) * (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) / (2 * Real.pi) - (j₂ : ℝ)) ≠ 0 :=
    fun h ↦ h2 (by simp [periodicBumpDeriv, h])
  set s : ℝ := (M : ℝ) * (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) / (2 * Real.pi)
  have hs1 : s - (j₁ : ℝ) ∈ Set.Ioo (1 / 4) (3 / 4) :=
    by_contra fun hnot ↦ hdu1 (deriv_unitBump_eq_zero_of_not_mem_Ioo hnot)
  have hs2 : s - (j₂ : ℝ) ∈ Set.Ioo (1 / 4) (3 / 4) :=
    by_contra fun hnot ↦ hdu2 (deriv_unitBump_eq_zero_of_not_mem_Ioo hnot)
  rw [Set.mem_Ioo] at hs1 hs2
  have hdiff : |(j₁ : ℝ) - (j₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hge1 : 1 ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show (j₁ : ℤ) - (j₂ : ℤ) ≠ 0 by omega)
  linarith

private lemma periodicBumpDeriv_coe_eq_zero_of_not_mem_Ioo {M : ℕ} (hM : 1 ≤ M) (j : Fin M)
    {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi))
    (hsupp : θ ∉ Set.Ioo (2 * Real.pi * (j : ℝ) / M + Real.pi / (2 * M))
      (2 * Real.pi * (j : ℝ) / M + 3 * Real.pi / (2 * M))) :
    periodicBumpDeriv M j (θ : AddCircle (2 * Real.pi)) = 0 := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have harg : (M : ℝ) * θ / (2 * Real.pi) - (j : ℝ) ∉ Set.Ioo (1 / 4) (3 / 4) := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hsupp ⊢
    rcases hsupp with hle | hge
    · left; rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hle hMp.le
      linarith [show (M : ℝ) * (2 * Real.pi * (j : ℝ) / M + Real.pi / (2 * M)) =
        (1 / 4 + (j : ℝ)) * (2 * Real.pi) by field_simp [hMp.ne']; ring]
    · right; rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hge hMp.le
      linarith [show (M : ℝ) * (2 * Real.pi * (j : ℝ) / M + 3 * Real.pi / (2 * M)) =
        (3 / 4 + (j : ℝ)) * (2 * Real.pi) by field_simp [hMp.ne']; ring]
  rw [periodicBumpDeriv_coe_of_mem_Ico M j hθ, deriv_unitBump_eq_zero_of_not_mem_Ioo harg, mul_zero]

private lemma hasDerivAt_periodicBump {M : ℕ} (hM : 1 ≤ M) (j : Fin M) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ AddCircle.periodicBump M j (s : AddCircle (2 * Real.pi)))
      (periodicBumpDeriv M j (t : AddCircle (2 * Real.pi))) t := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases ht0 : (t : AddCircle (2 * Real.pi)) = 0
  · have hd0 : periodicBumpDeriv M j (t : AddCircle (2 * Real.pi)) = 0 := by
      rw [ht0, ← QuotientAddGroup.mk_zero,
        periodicBumpDeriv_coe_of_mem_Ico M j ⟨le_rfl, Real.two_pi_pos⟩]
      have harg : (M : ℝ) * 0 / (2 * Real.pi) - (j : ℝ) ∉ Set.Ioo (1 / 4) (3 / 4) := fun h ↦ by
        rw [Set.mem_Ioo, mul_zero, zero_div, zero_sub] at h
        linarith [h.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [deriv_unitBump_eq_zero_of_not_mem_Ioo harg, mul_zero]
    rw [hd0]
    let δ : ℝ := Real.pi / (2 * (M : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hev : (fun s : ℝ ↦ AddCircle.periodicBump M j (s : AddCircle (2 * Real.pi))) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        t ∈ Set.Ioo (t - δ) (t + δ))) fun s hs ↦ ?_
      change AddCircle.periodicBump M j (s : AddCircle (2 * Real.pi)) = 0
      let u : ℝ := s - t
      have hu_eq : (s : AddCircle (2 * Real.pi)) = (u : AddCircle (2 * Real.pi)) := by
        have hs' : s = t + u := by dsimp [u]; ring
        rw [hs', QuotientAddGroup.mk_add, ht0, zero_add]
      rw [hu_eq]
      by_cases hu_nn : 0 ≤ u
      · have hu_lt : u < 2 * Real.pi := by
          have : δ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
            (by nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast hM])
          linarith [hs.2]
        rw [AddCircle.periodicBump_coe_of_mem_Ico M j ⟨hu_nn, hu_lt⟩]
        refine AddCircle.unitBump_of_le_quarter ?_
        have hu_le : u ≤ δ := by dsimp [u]; linarith [hs.2]
        have hmul : (M : ℝ) * u / (2 * Real.pi) ≤ 1 / 4 := by
          calc (M : ℝ) * u / (2 * Real.pi) ≤ (M : ℝ) * δ / (2 * Real.pi) := by gcongr
            _ = 1 / 4 := by dsimp [δ]; field_simp [hMp.ne', Real.pi_ne_zero]; ring
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      · push Not at hu_nn
        have hu_gt : -δ < u := by dsimp [u]; linarith [hs.1]
        have hδ_le : δ ≤ Real.pi := by
          calc δ = Real.pi / (2 * (M : ℝ)) := rfl
            _ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
                (by nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast hM])
            _ ≤ Real.pi := by linarith [Real.pi_pos]
        let θ : ℝ := u + 2 * Real.pi
        have hθ_eq : (u : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)) := by
          simp [θ]
        have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) :=
          ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
        rw [hθ_eq, AddCircle.periodicBump_coe_of_mem_Ico M j hθ_mem]
        refine AddCircle.unitBump_of_three_quarters_le ?_
        have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.2
        have hmul : 3 / 4 ≤ (M : ℝ) * θ / (2 * Real.pi) - (j : ℝ) := by
          have hlo : (M : ℝ) * (2 * Real.pi - δ) / (2 * Real.pi) - (j : ℝ) ≤
              (M : ℝ) * θ / (2 * Real.pi) - (j : ℝ) := by
            have : 2 * Real.pi - δ ≤ θ := by dsimp [θ]; linarith
            gcongr
          refine le_trans ?_ hlo
          have heq : (M : ℝ) * (2 * Real.pi - δ) / (2 * Real.pi) - (j : ℝ) =
              ((M : ℝ) - (j : ℝ)) - 1 / 4 := by
            dsimp [δ]; field_simp [hMp.ne', Real.pi_ne_zero]; ring
          rw [heq]; linarith
        exact hmul
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · let θ₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (t : AddCircle (2 * Real.pi)) : ℝ)
    have hθ₀_coe : (θ₀ : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) :=
      AddCircle.coe_equivIco
    have hθ₀_mem : θ₀ ∈ Set.Ico 0 (2 * Real.pi) := by
      simpa only [zero_add] using
        (AddCircle.equivIco (2 * Real.pi) 0 (t : AddCircle (2 * Real.pi))).2
    have hθ₀_pos : 0 < θ₀ := by
      refine lt_of_le_of_ne hθ₀_mem.1 fun h0 ↦ ht0 ?_
      rw [← hθ₀_coe, ← h0, QuotientAddGroup.mk_zero]
    let δ : ℝ := min θ₀ (2 * Real.pi - θ₀)
    have hδ_pos : 0 < δ := lt_min hθ₀_pos (sub_pos.mpr hθ₀_mem.2)
    let ψ : ℝ → ℝ := fun s ↦ AddCircle.unitBump ((M : ℝ) * (θ₀ + (s - t)) / (2 * Real.pi) - (j : ℝ))
    have hψ_deriv : HasDerivAt ψ
        (periodicBumpDeriv M j (t : AddCircle (2 * Real.pi))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (M : ℝ) * (θ₀ + (s - t)) / (2 * Real.pi) - (j : ℝ))
          ((M : ℝ) / (2 * Real.pi)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ θ₀ + (s - t)) (0 + (1 - 0)) t :=
          (hasDerivAt_const t θ₀).add ((hasDerivAt_id t).sub (hasDerivAt_const t t))
        rw [zero_add, sub_zero] at h1
        convert ((h1.const_mul (M : ℝ)).div_const (2 * Real.pi)).sub_const (j : ℝ) using 1
        ring
      have harg_t : (M : ℝ) * (θ₀ + (t - t)) / (2 * Real.pi) - (j : ℝ) =
          (M : ℝ) * θ₀ / (2 * Real.pi) - (j : ℝ) := by simp
      have hu_deriv : HasDerivAt AddCircle.unitBump
          (deriv AddCircle.unitBump ((M : ℝ) * (θ₀ + (t - t)) / (2 * Real.pi) - (j : ℝ)))
          ((M : ℝ) * (θ₀ + (t - t)) / (2 * Real.pi) - (j : ℝ)) :=
        (AddCircle.contDiff_unitBump.differentiable (by norm_num) _).hasDerivAt
      have hcomp := hu_deriv.comp t hlin
      exact hcomp.congr_deriv (by rw [periodicBumpDeriv, harg_t, mul_comm])
    have hev :
        (fun s : ℝ ↦ AddCircle.periodicBump M j (s : AddCircle (2 * Real.pi))) =ᶠ[𝓝 t] ψ := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        t ∈ Set.Ioo (t - δ) (t + δ))) fun s hs ↦ ?_
      change AddCircle.periodicBump M j (s : AddCircle (2 * Real.pi)) = ψ s
      let θ : ℝ := θ₀ + (s - t)
      have hθ_coe : (θ : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi)) := by
        calc (θ : AddCircle (2 * Real.pi))
            = (θ₀ : AddCircle (2 * Real.pi)) +
                ((s : AddCircle (2 * Real.pi)) - (t : AddCircle (2 * Real.pi))) := rfl
          _ = (t : AddCircle (2 * Real.pi)) +
                ((s : AddCircle (2 * Real.pi)) - (t : AddCircle (2 * Real.pi))) := by
              rw [hθ₀_coe]
          _ = (s : AddCircle (2 * Real.pi)) := by abel
      have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := by
        have hlo : -δ < s - t := by linarith [hs.1]
        have hhi : s - t < δ := by linarith [hs.2]
        have hδ1 : δ ≤ θ₀ := min_le_left _ _
        have hδ2 : δ ≤ 2 * Real.pi - θ₀ := min_le_right _ _
        exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
      rw [← hθ_coe, AddCircle.periodicBump_coe_of_mem_Ico M j hθ_mem]
    exact hψ_deriv.congr_of_eventuallyEq hev

/-- Uniform $L_p$-derivative bound (`1 ≤ p < ∞`) for `AddCircle.periodicBumpSynthesis M c`:
there exists a universal constant `C_d > 0` (independent of `M`, `p`, and `c`) and continuous
derivative `g'` such that `∀ t, HasDerivAt (g ∘ coe) (g' (coe t)) t` and
`eLpNorm g' p haarAddCircle ≤ ENNReal.ofReal (C_d * M) * eLpNorm g p haarAddCircle`. -/
theorem exists_eLpNorm_periodicBumpSynthesis_deriv_le :
    ∃ C_d > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ {p : ℝ≥0}, 1 ≤ p → ∀ c : Fin M → ℝ,
      ∃ g' : AddCircle (2 * Real.pi) → ℝ, Continuous g' ∧
        (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ AddCircle.periodicBumpSynthesis M c
            (s : AddCircle (2 * Real.pi))) (g' (t : AddCircle (2 * Real.pi))) t) ∧
        eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle ≤
          ENNReal.ofReal (C_d * (M : ℝ)) *
            eLpNorm (AddCircle.periodicBumpSynthesis M c) (p : ℝ≥0∞) AddCircle.haarAddCircle := by
  have hc_du : Continuous (deriv AddCircle.unitBump) :=
    AddCircle.contDiff_unitBump.continuous_deriv (by norm_num)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc_du.continuousOn (s := Set.Icc (1 / 4 : ℝ) (3 / 4)))
  let Cu : ℝ := max 1 K₀
  have hCu_pos : 0 < Cu := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdu_bound (u : ℝ) : |deriv AddCircle.unitBump u| ≤ Cu := by
    by_cases hu : u ∈ Set.Ioo (1 / 4) (3 / 4)
    · have hbound : |deriv AddCircle.unitBump u| ≤ K₀ := by
        simpa [Real.norm_eq_abs] using hK₀ u (Set.Ioo_subset_Icc_self hu)
      exact hbound.trans (le_max_right _ _)
    · rw [deriv_unitBump_eq_zero_of_not_mem_Ioo hu, abs_zero]; exact hCu_pos.le
  refine ⟨4 * Cu, by positivity, fun {M} hM {p} hp c ↦ ?_⟩
  let g' : AddCircle (2 * Real.pi) → ℝ := fun x ↦ ∑ j : Fin M, c j * periodicBumpDeriv M j x
  have hg'_cont : Continuous g' :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_periodicBumpDeriv M j)
  refine ⟨g', hg'_cont, fun t ↦ ?_, ?_⟩
  · have hsum_fn :
        (fun s : ℝ ↦ AddCircle.periodicBumpSynthesis M c (s : AddCircle (2 * Real.pi))) =
          fun s : ℝ ↦
            ∑ j : Fin M, c j * AddCircle.periodicBump M j (s : AddCircle (2 * Real.pi)) := by
      ext s; exact AddCircle.periodicBumpSynthesis_apply M c (s : AddCircle (2 * Real.pi))
    rw [hsum_fn]
    simpa [g', Finset.sum_apply] using HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_periodicBump hM j t).const_mul (c j)
  · have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
    have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
    have hg'_mem : MemLp g' (p : ℝ≥0∞) AddCircle.haarAddCircle :=
      hg'_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
    have hdisj_pow (x : AddCircle (2 * Real.pi)) :
        |g' x| ^ (p : ℝ) = ∑ j : Fin M, |c j| ^ (p : ℝ) * |periodicBumpDeriv M j x| ^ (p : ℝ) := by
      dsimp only [g']
      by_cases hex : ∃ j₀ : Fin M, periodicBumpDeriv M j₀ x ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hex
        have hother (j : Fin M) (hjj₀ : j ≠ j₀) : periodicBumpDeriv M j x = 0 :=
          (mul_eq_zero.mp (periodicBumpDeriv_disjoint M hjj₀ x)).resolve_right hj₀
        rw [Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ by simp [hother j hjj₀])
            (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
          Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ by
            simp [hother j hjj₀, Real.zero_rpow hp_pos.ne'])
            (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
          abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      · push Not at hex; simp [hex, Real.zero_rpow hp_pos.ne']
    have hterm_le (j : Fin M) :
        ∫ x : AddCircle (2 * Real.pi), |periodicBumpDeriv M j x| ^ (p : ℝ)
            ∂AddCircle.haarAddCircle ≤
          (M : ℝ)⁻¹ * ((M : ℝ) * Cu) ^ (p : ℝ) := by
      let a : ℝ := 2 * Real.pi * (j : ℝ) / M + Real.pi / (2 * M)
      let b : ℝ := 2 * Real.pi * (j : ℝ) / M + 3 * Real.pi / (2 * M)
      have ha0 : 0 ≤ a := by dsimp [a]; positivity
      have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith [Real.pi_pos]
      have hb2pi : b ≤ 2 * Real.pi := by
        dsimp [b]; have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.2
        rw [div_add_div _ _ hMp.ne' (by positivity), div_le_iff₀ (by positivity)]
        have h1 : 2 * Real.pi * (j : ℝ) * (2 * (M : ℝ)) + (M : ℝ) * (3 * Real.pi) =
            Real.pi * (4 * (j : ℝ) * (M : ℝ) + 3 * (M : ℝ)) := by ring
        have h2 : 2 * Real.pi * ((M : ℝ) * (2 * (M : ℝ))) =
            Real.pi * (4 * (M : ℝ) * (M : ℝ)) := by ring
        rw [h1, h2]; exact mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_pos.le
      let F : ℝ → ℝ := fun θ ↦ |periodicBumpDeriv M j (θ : AddCircle (2 * Real.pi))| ^ (p : ℝ)
      have hF_cont : Continuous F :=
        (((continuous_periodicBumpDeriv M j).comp
          (AddCircle.continuous_mk' (2 * Real.pi))).abs).rpow_const fun _ ↦ Or.inr hp_pos.le
      have hF_pt (θ : ℝ) : F θ ≤ ((M : ℝ) / (2 * Real.pi) * Cu) ^ (p : ℝ) := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
        rw [periodicBumpDeriv, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hdu_bound _) (by positivity)
      let ind : ℝ → ℝ := (Set.Icc a b).indicator fun _ ↦ ((M : ℝ) / (2 * Real.pi) * Cu) ^ (p : ℝ)
      have hind_int : IntervalIntegrable ind volume 0 (2 * Real.pi) :=
        intervalIntegrable_iff.mpr ((integrableOn_const
          (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc)
      have hint_2pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ ≤
          (b - a) * ((M : ℝ) / (2 * Real.pi) * Cu) ^ (p : ℝ) := by
        refine (intervalIntegral.integral_mono_on (by positivity) (hF_cont.intervalIntegrable _ _)
          hind_int fun θ hθ ↦ ?_).trans_eq ?_
        · rw [Set.mem_Icc] at hθ
          dsimp only [ind]
          by_cases hθab : θ ∈ Set.Icc a b
          · rw [Set.indicator_of_mem hθab]; exact hF_pt θ
          · rw [Set.indicator_of_notMem hθab]
            have hnot_oo : θ ∉ Set.Ioo a b := fun h ↦ hθab (Set.Ioo_subset_Icc_self h)
            rcases eq_or_lt_of_le hθ.2 with rfl | hlt2pi
            · have h0_eq : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
                  ((0 : ℝ) : AddCircle (2 * Real.pi)) := by simp
              have h0_not : (0 : ℝ) ∉ Set.Ioo a b := fun h ↦ by linarith [h.1]
              dsimp [F]
              rw [h0_eq, periodicBumpDeriv_coe_eq_zero_of_not_mem_Ioo hM j ⟨le_rfl, by positivity⟩
                h0_not, abs_zero, Real.zero_rpow hp_pos.ne']
            · dsimp [F]
              rw [periodicBumpDeriv_coe_eq_zero_of_not_mem_Ioo hM j ⟨hθ.1, hlt2pi⟩ hnot_oo,
                abs_zero, Real.zero_rpow hp_pos.ne']
        · dsimp [ind]
          rw [intervalIntegral.integral_of_le (by positivity),
            MeasureTheory.integral_indicator_const _ measurableSet_Icc,
            Measure.real, Measure.restrict_apply measurableSet_Icc, smul_eq_mul]
          have hvol : volume (Set.Icc a b ∩ Set.Ioc 0 (2 * Real.pi)) = ENNReal.ofReal (b - a) :=
            le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_Icc)
              (Real.volume_Ioo.symm.trans_le (measure_mono fun x hx ↦
                ⟨⟨hx.1.le, hx.2.le⟩, ⟨lt_of_le_of_lt ha0 hx.1, hx.2.le.trans hb2pi⟩⟩))
          rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
        ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
          (fun x : AddCircle (2 * Real.pi) ↦ |periodicBumpDeriv M j x| ^ (p : ℝ)), zero_add]
      have hba : b - a = Real.pi / (M : ℝ) := by dsimp [a, b]; ring
      have hpow_le : ((M : ℝ) / (2 * Real.pi) * Cu) ^ (p : ℝ) ≤ ((M : ℝ) * Cu) ^ (p : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hp_pos.le
        have h2pi1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        calc (M : ℝ) / (2 * Real.pi) * Cu = ((M : ℝ) * Cu) / (2 * Real.pi) := by ring
          _ ≤ (M : ℝ) * Cu := div_le_self (by positivity) h2pi1
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ
          ≤ (2 * Real.pi)⁻¹ * ((b - a) * ((M : ℝ) / (2 * Real.pi) * Cu) ^ (p : ℝ)) := by
            gcongr
        _ ≤ (2 * Real.pi)⁻¹ * ((Real.pi / (M : ℝ)) * ((M : ℝ) * Cu) ^ (p : ℝ)) := by
            rw [hba]; gcongr
        _ = (1 / 2 : ℝ) * ((M : ℝ)⁻¹ * ((M : ℝ) * Cu) ^ (p : ℝ)) := by
            field_simp [Real.pi_ne_zero, hMp.ne']
        _ ≤ (M : ℝ)⁻¹ * ((M : ℝ) * Cu) ^ (p : ℝ) := by
            have : 0 ≤ (M : ℝ)⁻¹ * ((M : ℝ) * Cu) ^ (p : ℝ) := by positivity
            linarith
    have hint_g' : ∫ x : AddCircle (2 * Real.pi), |g' x| ^ (p : ℝ) ∂AddCircle.haarAddCircle ≤
        ((M : ℝ) * Cu) ^ (p : ℝ) * ((M : ℝ)⁻¹ * ∑ j : Fin M, |c j| ^ (p : ℝ)) := by
      simp_rw [hdisj_pow]
      have hsum_int :
          ∫ x : AddCircle (2 * Real.pi),
              ∑ j : Fin M, |c j| ^ (p : ℝ) * |periodicBumpDeriv M j x| ^ (p : ℝ)
              ∂AddCircle.haarAddCircle =
            ∑ j : Fin M, |c j| ^ (p : ℝ) * ∫ x : AddCircle (2 * Real.pi),
              |periodicBumpDeriv M j x| ^ (p : ℝ) ∂AddCircle.haarAddCircle := by
        rw [integral_finsetSum Finset.univ
          (f := fun j x ↦ |c j| ^ (p : ℝ) * |periodicBumpDeriv M j x| ^ (p : ℝ))
          fun j _ ↦ (continuous_const.mul
            (((continuous_periodicBumpDeriv M j).abs).rpow_const fun _ ↦ Or.inr hp_pos.le))
            |>.integrable_of_hasCompactSupport (.of_compactSpace _)]
        refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      rw [hsum_int]
      calc ∑ j : Fin M, |c j| ^ (p : ℝ) *
              ∫ x, |periodicBumpDeriv M j x| ^ (p : ℝ) ∂AddCircle.haarAddCircle
          ≤ ∑ j : Fin M, |c j| ^ (p : ℝ) * ((M : ℝ)⁻¹ * ((M : ℝ) * Cu) ^ (p : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm_le j)
              (Real.rpow_nonneg (abs_nonneg _) _)
        _ = ((M : ℝ) * Cu) ^ (p : ℝ) * ((M : ℝ)⁻¹ * ∑ j : Fin M, |c j| ^ (p : ℝ)) := by
            rw [← Finset.sum_mul]; ring
    have hg_bounds := AddCircle.eLpNorm_periodicBumpSynthesis_bounds (M := M) hM hp c
    have hg_mem :
        MemLp (AddCircle.periodicBumpSynthesis M c) (p : ℝ≥0∞) AddCircle.haarAddCircle :=
      (AddCircle.continuous_periodicBumpSynthesis M c).memLp_of_hasCompactSupport
        (.of_compactSpace _)
    let _ : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
    have hnorm_le : (M : ℝ) ^ (-(1 : ℝ) / p) * ‖WithLp.toLp (p : ℝ≥0∞) c‖ ≤
        4 * (eLpNorm (AddCircle.periodicBumpSynthesis M c) (p : ℝ≥0∞)
          AddCircle.haarAddCircle).toReal := by
      have h1 := ENNReal.toReal_mono hg_mem.eLpNorm_ne_top hg_bounds.1
      have hnn : 0 ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / p) * ‖WithLp.toLp (p : ℝ≥0∞) c‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
          (norm_nonneg (WithLp.toLp (p : ℝ≥0∞) c))
      rw [ENNReal.toReal_ofReal hnn] at h1
      linarith
    have hnorm_eq : ((M : ℝ)⁻¹ * ∑ j : Fin M, |c j| ^ (p : ℝ)) ^ (1 / (p : ℝ)) =
        (M : ℝ) ^ (-(1 : ℝ) / p) * ‖WithLp.toLp (p : ℝ≥0∞) c‖ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hMp.le)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        Real.inv_rpow hMp.le, ← Real.rpow_neg hMp.le, neg_div]
      congr 1
      rw [PiLp.norm_eq_sum (by simpa using hp_pos)]
      simp [Real.norm_eq_abs]
    have hg'_eval : (eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle).toReal =
        (∫ x : AddCircle (2 * Real.pi), |g' x| ^ (p : ℝ) ∂AddCircle.haarAddCircle) ^
          (1 / (p : ℝ)) := by
      rw [hg'_mem.eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      simp [Real.norm_eq_abs, one_div]
    rw [← ENNReal.ofReal_toReal hg'_mem.eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal hg_mem.eLpNorm_ne_top, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hg'_eval]
    calc (∫ x, |g' x| ^ (p : ℝ) ∂AddCircle.haarAddCircle) ^ (1 / (p : ℝ))
        ≤ (((M : ℝ) * Cu) ^ (p : ℝ) * ((M : ℝ)⁻¹ * ∑ j : Fin M, |c j| ^ (p : ℝ))) ^
            (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hint_g' (by positivity)
      _ = ((M : ℝ) * Cu) * ((M : ℝ) ^ (-(1 : ℝ) / p) * ‖WithLp.toLp (p : ℝ≥0∞) c‖) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
              (mul_nonneg (inv_nonneg.mpr hMp.le)
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
            hnorm_eq]
      _ ≤ ((M : ℝ) * Cu) * (4 * (eLpNorm (AddCircle.periodicBumpSynthesis M c) (p : ℝ≥0∞)
            AddCircle.haarAddCircle).toReal) := by
          gcongr
      _ = (4 * Cu * (M : ℝ)) *
            (eLpNorm (AddCircle.periodicBumpSynthesis M c) (p : ℝ≥0∞)
              AddCircle.haarAddCircle).toReal := by ring

/-- Uniform $L_p$ Jackson–bump approximation theorem (`1 ≤ p < ∞`): there exists `C_J > 0`
(independent of `M, m, p, c`) such that convolving `g = periodicBumpSynthesis M c` with the
`m`-th Jackson kernel gives a trigonometric polynomial `g_J` of degree `≤ 2 * m - 2` (preserving
vanishing zeroth cosine coefficient) with `‖g_J - g‖_p ≤ C_J * (M / m) * ‖g‖_p`. -/
theorem exists_jackson_bump_approx :
    ∃ C_J > 0, ∀ {M m : ℕ}, 1 ≤ M → 1 ≤ m → ∀ {p : ℝ≥0}, 1 ≤ p → ∀ c : Fin M → ℝ,
      let g := AddCircle.periodicBumpSynthesis M c
      let g_J := realCircleConv (fun y ↦ (AddCircle.circleJacksonKernel m y).re) g
      Continuous g_J ∧
        (∀ k : ℕ, 2 * m - 2 < k →
          AddCircle.realCosCoeff g_J k = 0 ∧ AddCircle.realSinCoeff g_J k = 0) ∧
        (AddCircle.realCosCoeff g 0 = 0 → AddCircle.realCosCoeff g_J 0 = 0) ∧
        eLpNorm (g_J - g) (p : ℝ≥0∞) AddCircle.haarAddCircle ≤
          ENNReal.ofReal (C_J * ((M : ℝ) / (m : ℝ))) *
            eLpNorm g (p : ℝ≥0∞) AddCircle.haarAddCircle := by
  obtain ⟨C_d, hCd_pos, hd⟩ := exists_eLpNorm_periodicBumpSynthesis_deriv_le
  let C_J : ℝ := 2 * Real.pi / Real.sqrt 2 * C_d
  have hCJ_pos : 0 < C_J := by positivity
  refine ⟨C_J, hCJ_pos, fun {M m} hM hm {p} hp c ↦ ?_⟩
  intro g g_J
  let K : AddCircle (2 * Real.pi) → ℝ := fun y ↦ (AddCircle.circleJacksonKernel m y).re
  have hK_cont : Continuous K :=
    Complex.continuous_re.comp (AddCircle.continuous_circleJacksonKernel m)
  have hg_cont : Continuous g := AddCircle.continuous_periodicBumpSynthesis M c
  obtain ⟨g', hg'_cont, hderiv, hg'_norm⟩ := hd hM hp c
  refine ⟨continuous_realCircleConv hK_cont hg_cont, ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨realCosCoeff_realCircleConv_jackson_eq_zero hm hg_cont hk,
      realSinCoeff_realCircleConv_jackson_eq_zero hm hg_cont hk⟩
  · intro hg0
    exact realCosCoeff_realCircleConv_zero hK_cont hg_cont hg0
  · have h_sub := eLpNorm_realCircleConv_jackson_sub_le hp hm hg_cont hg'_cont hderiv
    calc eLpNorm (g_J - g) (p : ℝ≥0∞) AddCircle.haarAddCircle
        ≤ ENNReal.ofReal (2 * Real.pi / (Real.sqrt 2 * (m : ℝ))) *
            eLpNorm g' (p : ℝ≥0∞) AddCircle.haarAddCircle := h_sub
      _ ≤ ENNReal.ofReal (2 * Real.pi / (Real.sqrt 2 * (m : ℝ))) *
            (ENNReal.ofReal (C_d * (M : ℝ)) *
              eLpNorm g (p : ℝ≥0∞) AddCircle.haarAddCircle) := by
          gcongr
      _ = ENNReal.ofReal (C_J * ((M : ℝ) / (m : ℝ))) *
            eLpNorm g (p : ℝ≥0∞) AddCircle.haarAddCircle := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [C_J]; ring

end JacksonConvolution

end Papers.arxiv_2402_05475
