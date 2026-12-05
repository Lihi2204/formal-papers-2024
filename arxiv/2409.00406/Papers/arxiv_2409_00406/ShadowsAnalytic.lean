module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Papers.arxiv_2409_00406.AnalyticSigma
public import Papers.arxiv_2409_00406.WeierstrassSigmaAnalytic
public import Papers.arxiv_2409_00406.DualAnalyticSigma
public import Papers.arxiv_2409_00406.ShadowsBasic
public import Papers.arxiv_2409_00406.ShadowsOperators
public import Papers.arxiv_2409_00406.DualQRTBiHamiltonian
public import Papers.arxiv_2409_00406.DualQRTHamiltonian
public import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta
public import TauCeti.Analysis.Complex.PartialDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Papers.arxiv_2409_00406.AnalyticSigmaIVP
import Papers.arxiv_2409_00406.ShadowsVop
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Analytic Fourth and Fifth Somos-5 Shadows and Linear Independence

Formalization under standard Lean axioms of `y^{(iv)}`, Lemma 4.2,
joint analyticity of `\wp(z; g_2, g_3)` and the local modular branch `\kappa(J)`, `y^{(v)}`
(`S5shadows.tex:544–670, 683–695, 1281–1310`,
`baseSomos5Seq`, and the QRT tangent/transverse bridge, `arXiv:2409.00406v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2409_00406
open Complex DualNumber Filter PeriodPair Topology TrivSqZeroExt

private lemma sig_ne (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) : L.weierstrassSigma z ≠ 0 :=
  mt (L.weierstrassSigma_eq_zero_iff z).mp hz
private lemma periodPair_Δ_ne (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 :=
  L.weierstrassCurve_Δ ▸ L.weierstrassCurve_Δ_ne_zero
private lemma sigmaInv_ne (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrassSigmaInvariants ![z, L.g₂, L.g₃] ≠ 0 :=
  (weierstrassSigmaInvariants_periodPair L z).symm ▸ sig_ne L hz

/-! ### 1. Analytic Fourth Shadow `y^{(iv)}` and Algebraic Equivalence -/

/-- Non-vanishing of every entry of `analyticSomos5Seq` under the non-lattice hypotheses. -/
theorem analyticSomos5Seq_ne_zero (L : PeriodPair) {Aplus Aminus Bminus κ z₀ : ℂ}
    (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0) (hκ : κ ∉ L.lattice) {n : ℤ}
    (hzn : (n : ℂ) * κ + z₀ ∉ L.lattice) :
    analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n ≠ 0 := by
  have hσκ := sig_ne L hκ; rw [analyticSomos5Seq_apply]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by split_ifs <;> assumption) (zpow_ne_zero _
    (by split_ifs <;> [exact mul_ne_zero (pow_ne_zero 4 hσκ) hBm; exact hBm])))
    (zpow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 4 hσκ))))) (sig_ne L hzn)
/-- Analytic fourth shadow `y_n^{(iv)} = \zeta_L(n \kappa + z_0) x_n`. -/
def shadowY4Analytic (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ) (n : ℤ) : ℂ :=
  L.weierstrassZeta ((n : ℂ) * κ + z₀) * analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n
theorem shadowY4Analytic_def (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ) :
    shadowY4Analytic L Aplus Aminus Bminus κ z₀ = fun n : ℤ ↦ L.weierstrassZeta
      ((n : ℂ) * κ + z₀) * analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n := by rfl
@[simp, grind =] theorem shadowY4Analytic_apply (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ)
    (n : ℤ) : shadowY4Analytic L Aplus Aminus Bminus κ z₀ n = L.weierstrassZeta
      ((n : ℂ) * κ + z₀) * analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n := by rfl
private lemma inl_pow_dual (a : ℂ) (m : ℕ) : (inl a : DualNumber ℂ) ^ m = inl (a ^ m) := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, pow_succ, ih, ← inl_mul]
private lemma dual_ringInverse_of_mul {a b : DualNumber ℂ} (h : a * b = 1) : Ring.inverse a = b :=
  (Ring.inverse_unit ⟨a, b, h, by rw [mul_comm]; exact h⟩).trans rfl
private lemma dual_ringInverse_inl {a : ℂ} (ha : a ≠ 0) :
    Ring.inverse (inl a : DualNumber ℂ) = inl a⁻¹ :=
  dual_ringInverse_of_mul (by ext <;> simp [mul_inv_cancel₀ ha])
private lemma sigmaDual_inl (L : PeriodPair) (z : ℂ) :
    sigmaDual (inl z) (inl L.g₂) (inl L.g₃) = inl (L.weierstrassSigma z) := by
  ext <;> [simp [sigmaDual_fst]; (rw [sigmaDual_def, evalDual3_snd, Fin.sum_univ_three]; simp)]
/-- `shadowY4Analytic` solves the homogeneous linearized Somos-5 recurrence. -/
theorem isLinearizedShadow_shadowY4Analytic (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) :
    IsLinearizedShadow (sigmaAlpha L κ) (sigmaBeta L κ)
      (analyticSomos5Seq L Aplus Aminus Bminus κ z₀)
      (shadowY4Analytic L Aplus Aminus Bminus κ z₀) := by
  have hκ := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ := sig_ne L hκ; have hσ2κ := sig_ne L h2κ; let Z₀ : DualNumber ℂ := inl z₀ + inr 1
  let X := dualAnalyticSomos5Seq (inl Aplus) (inl Aminus) (inl Bminus) Z₀ (inl κ)
    (inl L.g₂) (inl L.g₃)
  have hσm (m : ℕ) : sigmaDual ((m : DualNumber ℂ) * inl κ) (inl L.g₂) (inl L.g₃) =
      inl (L.weierstrassSigma ((m : ℂ) * κ)) := by
    rw [show (m : DualNumber ℂ) = inl (m : ℂ) by ext <;> simp, ← inl_mul, sigmaDual_inl]
  have h2K : sigmaDual (2 * inl κ) (inl L.g₂) (inl L.g₃) =
      inl (L.weierstrassSigma (2 * κ)) := by simpa using hσm 2
  have hdual := (isDualSomos5_iff.mp (@isDualSomos5_dualAnalyticSomos5Seq (inl Aplus) (inl Aminus)
    (inl Bminus) Z₀ (inl κ) (inl L.g₂) (inl L.g₃) (by simpa using periodPair_Δ_ne L)
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simpa using hBm.isUnit))
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simpa [h2K] using hσ2κ.isUnit)))).2
  rw [show dualSigmaAlpha (inl κ) (inl L.g₂) (inl L.g₃) = inl (sigmaAlpha L κ) by
      rw [dualSigmaAlpha_def, show (3 : DualNumber ℂ) = ↑(3 : ℕ) from rfl, hσm 3, sigmaDual_inl,
        inl_pow_dual, dual_ringInverse_inl (pow_ne_zero 9 hσκ), ← inl_mul, sigmaAlpha_apply,
        div_eq_mul_inv]; norm_num,
    show dualSigmaBeta (inl κ) (inl L.g₂) (inl L.g₃) = inl (sigmaBeta L κ) by
      rw [dualSigmaBeta_def, show (4 : DualNumber ℂ) = ↑(4 : ℕ) from rfl, hσm 4, h2K,
        sigmaDual_inl, inl_pow_dual, ← inl_mul, ← inl_neg, dual_ringInverse_inl
        (mul_ne_zero hσ2κ (pow_ne_zero 12 hσκ)), ← inl_mul, sigmaBeta_apply,
        div_eq_mul_inv]; norm_num,
    show (fun n ↦ (X n).fst) = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ from funext fun n ↦
      (@dualAnalyticSomos5Seq_fst_eq L (inl Aplus) (inl Aminus) (inl Bminus) Z₀ (inl κ)
        (inl L.g₂) (inl L.g₃) rfl rfl hBm hκ n).trans (by simp [Z₀]),
    show (fun n ↦ (X n).snd) = shadowY4Analytic L Aplus Aminus Bminus κ z₀ from funext fun n ↦ by
      rw [@dualAnalyticSomos5Seq_snd_eq_fixedB L (inl Aplus) (inl Aminus) (inl Bminus) Z₀ (inl κ)
        (inl L.g₂) (inl L.g₃) rfl rfl hAp hAm hBm hκ n (by simpa [Z₀] using hz n)]
      by_cases hn : n % 2 = 0 <;> simp only [hn, ↓reduceIte, sigmaDual_inl, inl_pow_dual,
        ← inl_mul, Z₀, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add,
        zero_div, zero_mul, mul_zero, one_mul, shadowY4Analytic_apply] <;>
        field_simp [analyticSomos5Seq_ne_zero L hAp hAm hBm hκ (hz n)]] at hdual
  simpa [isLinearizedShadow_def] using hdual
/-- Lemma 4.2: `shadowY4Bar` via `shadowY4Analytic`, `shadowY3`,
`shadowY1`, and `shadowY2`. -/
theorem shadowY4Bar_analyticSomos5Seq_eq (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) (n : ℤ) :
    let x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
    let C := L.weierstrassSigma (2 * κ) / L.weierstrassSigma κ ^ 4
    let ctilde := L.weierstrassZeta κ - L.weierstrassZeta (2 * κ)
    shadowY4Bar x n = C * (shadowY4Analytic L Aplus Aminus Bminus κ z₀ n +
      ctilde * shadowY3 x n - L.weierstrassZeta z₀ * (shadowY1 x n + shadowY2 x n)) := by
  intro x C ctilde
  have hint : intPrefixSum (volterraSub x) n =
      C * (L.weierstrassZeta ((n : ℂ) * κ + z₀) + (n : ℂ) * ctilde - L.weierstrassZeta z₀) := by
    dsimp only [C, ctilde]; induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [intPrefixSum_add_one, ih, volterraSub_analyticSomos5Seq_eq_weierstrassZeta L hAp hAm
          hBm h2κ k (hz (k - 1)) (hz k) (hz (k + 1)),
        add_comm z₀ (((k + 1 : ℤ) : ℂ) * κ), add_comm z₀ ((k : ℤ) * κ)]
      push_cast; ring
    | pred k ih =>
      rw [intPrefixSum_sub_one, ih, volterraSub_analyticSomos5Seq_eq_weierstrassZeta L hAp hAm
          hBm h2κ (-k - 1) (hz (-k - 1 - 1)) (hz (-k - 1)) (hz (-k - 1 + 1)),
        add_comm z₀ (((-k - 1 + 1 : ℤ) : ℂ) * κ), add_comm z₀ (((-k - 1 : ℤ) : ℂ) * κ),
        show ((-k - 1 + 1 : ℤ) : ℂ) * κ + z₀ = ((-k : ℤ) : ℂ) * κ + z₀ by push_cast; ring]
      push_cast; ring
  rw [shadowY4Bar_apply, hint, shadowY4Analytic_apply, shadowY3_apply, shadowY1_add_shadowY2]; ring
private lemma shadowOpL_add {α₀ β₀ : ℂ} {x y₁ y₂ : ℤ → ℂ} (n : ℤ) : shadowOpL α₀ β₀ x
    (fun m ↦ y₁ m + y₂ m) n = shadowOpL α₀ β₀ x y₁ n + shadowOpL α₀ β₀ x y₂ n := by
  simp only [shadowOpL_apply, Fin.sum_univ_five]; ring
private lemma shadowOpL_const_mul {α₀ β₀ : ℂ} (c : ℂ) {x y : ℤ → ℂ} (n : ℤ) :
    shadowOpL α₀ β₀ x (fun m ↦ c * y m) n = c * shadowOpL α₀ β₀ x y n := by
  simp only [shadowOpL_apply, Fin.sum_univ_five]; ring
/-- `shadowY4Analytic` lies in the kernel of `shadowOpL (sigmaAlpha L κ) (sigmaBeta L κ)`. -/
theorem shadowOpL_shadowY4Analytic (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) (n : ℤ) :
    shadowOpL (sigmaAlpha L κ) (sigmaBeta L κ) (analyticSomos5Seq L Aplus Aminus Bminus κ z₀)
      (shadowY4Analytic L Aplus Aminus Bminus κ z₀) n = 0 := by
  set x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
  set C := L.weierstrassSigma (2 * κ) / L.weierstrassSigma κ ^ 4
  have hκ := notMem_lattice_of_two_mul_notMem h2κ
  have hC : C ≠ 0 := div_ne_zero (sig_ne L h2κ) (pow_ne_zero 4 (sig_ne L hκ))
  have hu (m : ℤ) : IsUnit (x m) := (analyticSomos5Seq_ne_zero L hAp hAm hBm hκ (hz m)).isUnit
  rw [show shadowY4Analytic L Aplus Aminus Bminus κ z₀ = fun m ↦ (C⁻¹ * shadowY4Bar x m +
      (-(L.weierstrassZeta κ - L.weierstrassZeta (2 * κ))) * shadowY3 x m) +
      (L.weierstrassZeta z₀ * shadowY1 x m + L.weierstrassZeta z₀ * shadowY2 x m) from funext
      fun m ↦ by
        have h4 := shadowY4Bar_analyticSomos5Seq_eq L hAp hAm hBm h2κ hz m
        dsimp only at h4; rw [h4, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]; ring]
  have hx_s : IsSomos5 (sigmaAlpha L κ) (sigmaBeta L κ) x :=
    isSomos5_analyticSomos5Seq L hBm h2κ
  have hy4_ker := shadowOpL_shadowY4Bar hx_s hu n
  simp only [shadowOpL_add, shadowOpL_const_mul, hy4_ker, shadowOpL_shadowY3 _ _
    (fun j ↦ hu (n + j)), shadowOpL_shadowY1 _ _ (fun j ↦ hu (n + j)),
    shadowOpL_shadowY2 _ _ (fun j ↦ hu (n + j))]; ring
/-- `shadowY4Analytic` has vanishing odd invariant `dualJ1 = 0`. -/
theorem dualJ1_shadowY4Analytic (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) (n : ℤ) :
    dualJ1 (sigmaAlpha L κ) (sigmaBeta L κ) 0 0 (analyticSomos5Seq L Aplus Aminus Bminus κ z₀)
      (shadowY4Analytic L Aplus Aminus Bminus κ z₀) n = 0 := by
  rw [dualJ1_eq_iff_shadowOpL (fun j ↦ (analyticSomos5Seq_ne_zero L hAp hAm hBm
      (notMem_lattice_of_two_mul_notMem h2κ) (hz (n + j))).isUnit),
    shadowOpL_shadowY4Analytic L hAp hAm hBm h2κ hz n, shadowRhsF_apply, dualJ1NumD_def]; ring

/-! ### 2. Analyticity of `℘` in Invariants & Holomorphic `J`-Family -/

/-- Weierstrass `\wp(z; g_2, g_3)` on `![z, g₂, g₃] : Fin 3 → ℂ`. -/
def weierstrassPInvariants (p : Fin 3 → ℂ) : ℂ :=
  if h : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 then ℘[(PeriodPair.exists_g₂_g₃_eq h).choose] (p 0) else 0
theorem weierstrassPInvariants_def (p : Fin 3 → ℂ) : weierstrassPInvariants p = if h : p 1 ^ 3 -
    27 * p 2 ^ 2 ≠ 0 then ℘[(PeriodPair.exists_g₂_g₃_eq h).choose] (p 0) else 0 := by rfl
/-- Evaluation of `weierstrassPInvariants` on any `PeriodPair` with matching `(g₂, g₃)`. -/
theorem weierstrassPInvariants_eq_of_g₂_g₃ (L : PeriodPair) {p : Fin 3 → ℂ}
    (hg₂ : L.g₂ = p 1) (hg₃ : L.g₃ = p 2) : weierstrassPInvariants p = ℘[L] (p 0) := by
  have hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 := hg₂ ▸ hg₃ ▸ periodPair_Δ_ne L
  rw [weierstrassPInvariants_def]; split_ifs
  obtain ⟨h₁, h₂⟩ := (PeriodPair.exists_g₂_g₃_eq hΔ).choose_spec
  exact congrFun (PeriodPair.weierstrassP_eq_of_lattice_eq
    (PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq.mpr ⟨h₁.trans hg₂.symm, h₂.trans hg₃.symm⟩)) (p 0)
@[simp, grind =] theorem weierstrassPInvariants_periodPair (L : PeriodPair) (z : ℂ) :
    weierstrassPInvariants ![z, L.g₂, L.g₃] = ℘[L] z := weierstrassPInvariants_eq_of_g₂_g₃ L rfl rfl
private lemma analyticAt_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f₀ f₁ f₂ : E → ℂ} {x : E} (h₀ : AnalyticAt ℂ f₀ x) (h₁ : AnalyticAt ℂ f₁ x)
    (h₂ : AnalyticAt ℂ f₂ x) : AnalyticAt ℂ (fun y ↦ ![f₀ y, f₁ y, f₂ y]) x := by
  rw [show (fun y ↦ ![f₀ y, f₁ y, f₂ y]) = fun y ↦ f₀ y • Pi.single 0 (1 : ℂ) +
    f₁ y • Pi.single 1 1 + f₂ y • Pi.single 2 1 by ext y i; fin_cases i <;> simp]
  exact ((h₀.fun_smul analyticAt_const).fun_add (h₁.fun_smul analyticAt_const)).fun_add
    (h₂.fun_smul analyticAt_const)
private lemma analyticAt_partialDeriv {f : (Fin 3 → ℂ) → ℂ} {p : Fin 3 → ℂ}
    (hf : AnalyticAt ℂ f p) (i : Fin 3) : AnalyticAt ℂ (TauCeti.partialDeriv i f) p := by
  rw [show TauCeti.partialDeriv i f = fun q ↦ ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))
    (fderiv ℂ f q) by ext q; rw [TauCeti.partialDeriv_apply]; rfl]
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).analyticAt _).comp hf.fderiv
private lemma eventually_discriminant_ne_zero {p : Fin 3 → ℂ} (hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0) :
    ∀ᶠ q in 𝓝 p, q 1 ^ 3 - 27 * q 2 ^ 2 ≠ 0 := (by fun_prop :
  Continuous fun q : Fin 3 → ℂ ↦ q 1 ^ 3 - 27 * q 2 ^ 2).continuousAt.eventually_ne hΔ
/-- Joint complex analyticity of `\zeta(z; g_2, g_3)` off `\Delta = 0` and `\sigma = 0`. -/
theorem analyticAt_weierstrassZetaInvariants {p : Fin 3 → ℂ}
    (hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0) (hσ : weierstrassSigmaInvariants p ≠ 0) :
    AnalyticAt ℂ weierstrassZetaInvariants p := by
  have hσ_a := analyticAt_weierstrassSigmaInvariants hΔ
  refine ((analyticAt_partialDeriv hσ_a 0).fun_div hσ_a hσ).congr ?_
  filter_upwards [eventually_discriminant_ne_zero hΔ, hσ_a.continuousAt.eventually_ne hσ] with
    q hΔq hσq
  rw [partialDeriv_zero_weierstrassSigmaInvariants hΔq hσq, mul_div_cancel_right₀ _ hσq]
/-- Joint complex analyticity of `\wp(z; g_2, g_3)` off `\Delta = 0` and `\sigma = 0`. -/
theorem analyticAt_weierstrassPInvariants {p : Fin 3 → ℂ}
    (hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0) (hσ : weierstrassSigmaInvariants p ≠ 0) :
    AnalyticAt ℂ weierstrassPInvariants p := by
  have hσ_a := analyticAt_weierstrassSigmaInvariants hΔ
  have hζ_a := analyticAt_weierstrassZetaInvariants hΔ hσ
  refine (analyticAt_partialDeriv hζ_a 0).fun_neg.congr ?_
  filter_upwards [eventually_discriminant_ne_zero hΔ, hσ_a.continuousAt.eventually_ne hσ,
    hζ_a.eventually_analyticAt] with q hΔq hσq hζq
  set Lq := (PeriodPair.exists_g₂_g₃_eq hΔq).choose
  obtain ⟨hg₂, hg₃⟩ := (PeriodPair.exists_g₂_g₃_eq hΔq).choose_spec
  have hq0 : q 0 ∉ Lq.lattice := mt (Lq.weierstrassSigma_eq_zero_iff _).mpr
    (weierstrassSigmaInvariants_eq_of_g₂_g₃ Lq hg₂ hg₃ ▸ hσq)
  rw [TauCeti.partialDeriv_eq_deriv_update hζq.differentiableAt 0, show (fun z ↦
      weierstrassZetaInvariants (Function.update q 0 z)) = Lq.weierstrassZeta from funext fun _ ↦
      weierstrassZetaInvariants_eq_of_g₂_g₃ Lq (by simpa using hg₂) (by simpa using hg₃),
    (Lq.hasDerivAt_weierstrassZeta hq0).deriv, neg_neg,
    weierstrassPInvariants_eq_of_g₂_g₃ Lq hg₂ hg₃]
/-- Partial derivative `\partial_z \wp(z; g_2, g_3) = \wp'_L(z)`. -/
theorem partialDeriv_zero_weierstrassPInvariants (L : PeriodPair) {p : Fin 3 → ℂ}
    (hg₂ : L.g₂ = p 1) (hg₃ : L.g₃ = p 2) (hp0 : p 0 ∉ L.lattice) :
    TauCeti.partialDeriv 0 weierstrassPInvariants p = ℘'[L] (p 0) := by
  have hΔ : p 1 ^ 3 - 27 * p 2 ^ 2 ≠ 0 := hg₂ ▸ hg₃ ▸ periodPair_Δ_ne L
  have hσ : weierstrassSigmaInvariants p ≠ 0 :=
    (weierstrassSigmaInvariants_eq_of_g₂_g₃ L hg₂ hg₃).symm ▸ sig_ne L hp0
  rw [TauCeti.partialDeriv_eq_deriv_update
      (analyticAt_weierstrassPInvariants hΔ hσ).differentiableAt 0,
    show (fun z ↦ weierstrassPInvariants (Function.update p 0 z)) = ℘[L] from funext fun _ ↦
      weierstrassPInvariants_eq_of_g₂_g₃ L (by simpa using hg₂) (by simpa using hg₃),
    (L.hasDerivAt_weierstrassP hp0).deriv]
/-- Explicit local holomorphic branch of `\tilde{\mu}(J)` around `J₀`. -/
def tmuBranch (α β J₀ tmu₀ J : ℂ) : ℂ :=
  tmu₀ * Complex.exp (Complex.log ((β + α * J) / (β + α * J₀)) / 4)
theorem tmuBranch_def (α β J₀ tmu₀ : ℂ) : tmuBranch α β J₀ tmu₀ = fun J ↦
    tmu₀ * Complex.exp (Complex.log ((β + α * J) / (β + α * J₀)) / 4) := by rfl
@[simp, grind =] theorem tmuBranch_apply (α β J₀ tmu₀ J : ℂ) : tmuBranch α β J₀ tmu₀ J =
    tmu₀ * Complex.exp (Complex.log ((β + α * J) / (β + α * J₀)) / 4) := by rfl
/-- Explicit local holomorphic branch of `\tilde{\lambda}(J)` around `J₀`. -/
def tlaBranch (α β J₀ tmu₀ J : ℂ) : ℂ := (J ^ 2 / 4 + α) / (3 * tmuBranch α β J₀ tmu₀ J ^ 2)
theorem tlaBranch_def (α β J₀ tmu₀ : ℂ) :
    tlaBranch α β J₀ tmu₀ = fun J ↦ (J ^ 2 / 4 + α) / (3 * tmuBranch α β J₀ tmu₀ J ^ 2) := by rfl
@[simp, grind =] theorem tlaBranch_apply (α β J₀ tmu₀ J : ℂ) :
    tlaBranch α β J₀ tmu₀ J = (J ^ 2 / 4 + α) / (3 * tmuBranch α β J₀ tmu₀ J ^ 2) := by rfl
/-- Explicit local holomorphic branch of `g_2(J)` around `J₀`. -/
def g₂Branch (α β J₀ tmu₀ J : ℂ) : ℂ := 12 * tlaBranch α β J₀ tmu₀ J ^ 2 - 2 * J
theorem g₂Branch_def (α β J₀ tmu₀ : ℂ) :
    g₂Branch α β J₀ tmu₀ = fun J ↦ 12 * tlaBranch α β J₀ tmu₀ J ^ 2 - 2 * J := by rfl
@[simp, grind =] theorem g₂Branch_apply (α β J₀ tmu₀ J : ℂ) :
    g₂Branch α β J₀ tmu₀ J = 12 * tlaBranch α β J₀ tmu₀ J ^ 2 - 2 * J := by rfl
/-- Explicit local holomorphic branch of `g_3(J)` around `J₀`. -/
def g₃Branch (α β J₀ tmu₀ J : ℂ) : ℂ := 4 * tlaBranch α β J₀ tmu₀ J ^ 3 -
  g₂Branch α β J₀ tmu₀ J * tlaBranch α β J₀ tmu₀ J - tmuBranch α β J₀ tmu₀ J ^ 2
theorem g₃Branch_def (α β J₀ tmu₀ : ℂ) : g₃Branch α β J₀ tmu₀ = fun J ↦
    4 * tlaBranch α β J₀ tmu₀ J ^ 3 - g₂Branch α β J₀ tmu₀ J * tlaBranch α β J₀ tmu₀ J -
      tmuBranch α β J₀ tmu₀ J ^ 2 := by rfl
@[simp, grind =] theorem g₃Branch_apply (α β J₀ tmu₀ J : ℂ) : g₃Branch α β J₀ tmu₀ J = 4 *
    tlaBranch α β J₀ tmu₀ J ^ 3 - g₂Branch α β J₀ tmu₀ J * tlaBranch α β J₀ tmu₀ J -
    tmuBranch α β J₀ tmu₀ J ^ 2 := by rfl
/-- Explicit derivative `d\tilde{\mu}/dJ` at `(L₀, κ₀)`. -/
def shadowY5TmuDeriv (L₀ : PeriodPair) (κ₀ : ℂ) : ℂ := sigmaAlpha L₀ κ₀ / (4 * (℘'[L₀] κ₀) ^ 3)
theorem shadowY5TmuDeriv_def (L₀ : PeriodPair) (κ₀ : ℂ) :
    shadowY5TmuDeriv L₀ κ₀ = sigmaAlpha L₀ κ₀ / (4 * (℘'[L₀] κ₀) ^ 3) := by rfl
/-- Explicit derivative `d\tilde{\lambda}/dJ` at `(L₀, κ₀)`. -/
def shadowY5TlaDeriv (L₀ : PeriodPair) (κ₀ : ℂ) : ℂ := ((6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) / 2 -
  6 * ℘[L₀] κ₀ * ℘'[L₀] κ₀ * shadowY5TmuDeriv L₀ κ₀) / (3 * (℘'[L₀] κ₀) ^ 2)
theorem shadowY5TlaDeriv_def (L₀ : PeriodPair) (κ₀ : ℂ) : shadowY5TlaDeriv L₀ κ₀ = ((6 *
    (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) / 2 - 6 * ℘[L₀] κ₀ * ℘'[L₀] κ₀ * shadowY5TmuDeriv L₀ κ₀) /
    (3 * (℘'[L₀] κ₀) ^ 2) := by rfl
/-- Explicit canonical derivative `dg_2 / dJ`. -/
def shadowY5G2Deriv (L₀ : PeriodPair) (κ₀ : ℂ) : ℂ := 24 * ℘[L₀] κ₀ * shadowY5TlaDeriv L₀ κ₀ - 2
theorem shadowY5G2Deriv_def (L₀ : PeriodPair) (κ₀ : ℂ) :
    shadowY5G2Deriv L₀ κ₀ = 24 * ℘[L₀] κ₀ * shadowY5TlaDeriv L₀ κ₀ - 2 := by rfl
/-- Explicit canonical derivative `dg_3 / dJ`. -/
def shadowY5G3Deriv (L₀ : PeriodPair) (κ₀ : ℂ) : ℂ := (12 * (℘[L₀] κ₀) ^ 2 - L₀.g₂) *
  shadowY5TlaDeriv L₀ κ₀ - ℘[L₀] κ₀ * shadowY5G2Deriv L₀ κ₀ - 2 * ℘'[L₀] κ₀ * shadowY5TmuDeriv L₀ κ₀
theorem shadowY5G3Deriv_def (L₀ : PeriodPair) (κ₀ : ℂ) : shadowY5G3Deriv L₀ κ₀ = (12 *
    (℘[L₀] κ₀) ^ 2 - L₀.g₂) * shadowY5TlaDeriv L₀ κ₀ - ℘[L₀] κ₀ * shadowY5G2Deriv L₀ κ₀ -
    2 * ℘'[L₀] κ₀ * shadowY5TmuDeriv L₀ κ₀ := by rfl
/-- Explicit canonical derivative `d\kappa / dJ`. -/
def shadowY5KappaDeriv (L₀ : PeriodPair) (κ₀ : ℂ) : ℂ := (shadowY5TlaDeriv L₀ κ₀ -
  TauCeti.partialDeriv 1 weierstrassPInvariants ![κ₀, L₀.g₂, L₀.g₃] * shadowY5G2Deriv L₀ κ₀ -
  TauCeti.partialDeriv 2 weierstrassPInvariants ![κ₀, L₀.g₂, L₀.g₃] * shadowY5G3Deriv L₀ κ₀) /
  ℘'[L₀] κ₀
theorem shadowY5KappaDeriv_def (L₀ : PeriodPair) (κ₀ : ℂ) : shadowY5KappaDeriv L₀ κ₀ =
    (shadowY5TlaDeriv L₀ κ₀ - TauCeti.partialDeriv 1 weierstrassPInvariants ![κ₀, L₀.g₂, L₀.g₃] *
      shadowY5G2Deriv L₀ κ₀ - TauCeti.partialDeriv 2 weierstrassPInvariants ![κ₀, L₀.g₂, L₀.g₃] *
      shadowY5G3Deriv L₀ κ₀) / ℘'[L₀] κ₀ := by rfl
private lemma base_denom_ne_zero (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    sigmaBeta L₀ κ₀ + sigmaAlpha L₀ κ₀ * (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) ≠ 0 := by
  have h := sigmaBeta_add_sigmaAlpha_mul_eq_pow_four L₀ h2κ₀; dsimp only at h
  rw [h]; exact pow_ne_zero 4 (weierstrassP_two_mul_and_deriv L₀ h2κ₀).1
theorem tmuBranch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    tmuBranch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = ℘'[L₀] κ₀ := by
  rw [tmuBranch_apply, div_self (base_denom_ne_zero L₀ h2κ₀), Complex.log_one, zero_div,
    Complex.exp_zero, mul_one]
theorem tlaBranch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    tlaBranch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = ℘[L₀] κ₀ := by
  rw [tlaBranch_apply, tmuBranch_at_J₀ L₀ h2κ₀]; exact (weierstrassP_eq_of_sigmaAlpha L₀ h2κ₀).symm
theorem g₂Branch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    g₂Branch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = L₀.g₂ := by
  rw [g₂Branch_apply, tlaBranch_at_J₀ L₀ h2κ₀]; exact (weierstrassG2_eq_of_invariant L₀ κ₀).symm
theorem g₃Branch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    g₃Branch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = L₀.g₃ := by
  rw [g₃Branch_apply, tlaBranch_at_J₀ L₀ h2κ₀, g₂Branch_at_J₀ L₀ h2κ₀, tmuBranch_at_J₀ L₀ h2κ₀]
  exact (weierstrassG3_eq_weierstrassP L₀ (notMem_lattice_of_two_mul_notMem h2κ₀)).symm
theorem analyticAt_tmuBranch (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    AnalyticAt ℂ (tmuBranch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀)
      (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) := by
  have hf : AnalyticAt ℂ (fun J ↦ (sigmaBeta L₀ κ₀ + sigmaAlpha L₀ κ₀ * J) / (sigmaBeta L₀ κ₀ +
      sigmaAlpha L₀ κ₀ * (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2))) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) := by
    fun_prop
  exact analyticAt_const.fun_mul ((hf.clog (by
    rw [div_self (base_denom_ne_zero L₀ h2κ₀)]; exact Complex.one_mem_slitPlane)).fun_div
    analyticAt_const (by norm_num)).cexp
theorem analyticAt_tlaBranch (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    AnalyticAt ℂ (tlaBranch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀)
      (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) :=
  (((analyticAt_id.fun_pow 2).fun_div analyticAt_const (by norm_num)).fun_add
    analyticAt_const).fun_div (analyticAt_const.fun_mul ((analyticAt_tmuBranch L₀ h2κ₀).fun_pow 2))
    (by rw [tmuBranch_at_J₀ L₀ h2κ₀]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (weierstrassP_two_mul_and_deriv L₀ h2κ₀).1))
theorem analyticAt_g₂Branch (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    AnalyticAt ℂ (g₂Branch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) :=
  (analyticAt_const.fun_mul ((analyticAt_tlaBranch L₀ h2κ₀).fun_pow 2)).fun_sub
    (analyticAt_const.fun_mul analyticAt_id)
theorem analyticAt_g₃Branch (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    AnalyticAt ℂ (g₃Branch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) :=
  ((analyticAt_const.fun_mul ((analyticAt_tlaBranch L₀ h2κ₀).fun_pow 3)).fun_sub
    ((analyticAt_g₂Branch L₀ h2κ₀).fun_mul (analyticAt_tlaBranch L₀ h2κ₀))).fun_sub
    ((analyticAt_tmuBranch L₀ h2κ₀).fun_pow 2)
private lemma hasDerivAt_branches (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    let α := sigmaAlpha L₀ κ₀; let β := sigmaBeta L₀ κ₀
    let J₀ := 6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2; let tmu₀ := ℘'[L₀] κ₀
    HasDerivAt (tmuBranch α β J₀ tmu₀) (shadowY5TmuDeriv L₀ κ₀) J₀ ∧
    HasDerivAt (tlaBranch α β J₀ tmu₀) (shadowY5TlaDeriv L₀ κ₀) J₀ ∧
    HasDerivAt (g₂Branch α β J₀ tmu₀) (shadowY5G2Deriv L₀ κ₀) J₀ ∧
    HasDerivAt (g₃Branch α β J₀ tmu₀) (shadowY5G3Deriv L₀ κ₀) J₀ := by
  intro α β J₀ tmu₀; obtain ⟨htmu₀, _, _⟩ := weierstrassP_two_mul_and_deriv L₀ h2κ₀
  have hden := base_denom_ne_zero L₀ h2κ₀
  have htmu : HasDerivAt (tmuBranch α β J₀ tmu₀) (shadowY5TmuDeriv L₀ κ₀) J₀ := by
    have hf : HasDerivAt (fun J : ℂ ↦ (β + α * J) / (β + α * J₀))
        (α / (β + α * J₀)) J₀ := by
      simpa using
        ((hasDerivAt_const J₀ β).add ((hasDerivAt_id J₀).const_mul α)).div_const (β + α * J₀)
    refine (((hf.clog (by rw [div_self hden]; exact Complex.one_mem_slitPlane)).div_const
      4).cexp.const_mul tmu₀).congr_deriv ?_
    rw [shadowY5TmuDeriv_def, div_self hden, Complex.log_one, zero_div, Complex.exp_zero, div_one,
      sigmaBeta_add_sigmaAlpha_mul_eq_pow_four L₀ h2κ₀]; dsimp only [α, tmu₀]; field_simp [htmu₀]
  have htmu0 := tmuBranch_at_J₀ L₀ h2κ₀; have htla0 := tlaBranch_at_J₀ L₀ h2κ₀
  have htla : HasDerivAt (tlaBranch α β J₀ tmu₀) (shadowY5TlaDeriv L₀ κ₀) J₀ := by
    have hsq := (htmu.pow 2).const_mul 3; simp only [Pi.pow_apply] at hsq; rw [htmu0] at hsq
    refine ((((hasDerivAt_pow 2 J₀).div_const 4).add_const α).div hsq
      (by rw [htmu0]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 htmu₀))).congr_deriv ?_
    rw [htmu0, shadowY5TlaDeriv_def]; dsimp only [α, tmu₀, J₀]
    rw [show (6 * ℘[L₀] κ₀ ^ 2 - L₀.g₂ / 2) ^ 2 / 4 + sigmaAlpha L₀ κ₀ =
      3 * ℘[L₀] κ₀ * ℘'[L₀] κ₀ ^ 2 by rw [sigmaAlpha_eq_weierstrassP L₀ h2κ₀]; ring]
    field_simp [htmu₀]; ring
  have hg₂ : HasDerivAt (g₂Branch α β J₀ tmu₀) (shadowY5G2Deriv L₀ κ₀) J₀ :=
    (((htla.pow 2).const_mul 12).sub ((hasDerivAt_id _).const_mul 2)).congr_deriv
      (by rw [htla0, shadowY5G2Deriv_def]; ring)
  exact ⟨htmu, htla, hg₂, ((((htla.pow 3).const_mul 4).sub (hg₂.mul htla)).sub
    (htmu.pow 2)).congr_deriv
    (by rw [htla0, g₂Branch_at_J₀ L₀ h2κ₀, htmu0, shadowY5G3Deriv_def]; ring)⟩
theorem deriv_tmuBranch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    deriv (tmuBranch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = shadowY5TmuDeriv L₀ κ₀ :=
  (hasDerivAt_branches L₀ h2κ₀).1.deriv
theorem deriv_tlaBranch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    deriv (tlaBranch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = shadowY5TlaDeriv L₀ κ₀ :=
  (hasDerivAt_branches L₀ h2κ₀).2.1.deriv
theorem deriv_g₂Branch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    deriv (g₂Branch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = shadowY5G2Deriv L₀ κ₀ :=
  (hasDerivAt_branches L₀ h2κ₀).2.2.1.deriv
theorem deriv_g₃Branch_at_J₀ (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    deriv (g₃Branch (sigmaAlpha L₀ κ₀) (sigmaBeta L₀ κ₀) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2)
      (℘'[L₀] κ₀)) (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = shadowY5G3Deriv L₀ κ₀ :=
  (hasDerivAt_branches L₀ h2κ₀).2.2.2.deriv
private lemma hasFDerivAt_comp_fin3_deriv {f : (Fin 3 → ℂ) → ℂ} {γ₀ γ₁ γ₂ : ℂ → ℂ}
    {x₀ d₀ d₁ d₂ : ℂ} (hf : DifferentiableAt ℂ f ![γ₀ x₀, γ₁ x₀, γ₂ x₀])
    (h₀ : HasDerivAt γ₀ d₀ x₀) (h₁ : HasDerivAt γ₁ d₁ x₀) (h₂ : HasDerivAt γ₂ d₂ x₀) :
    HasDerivAt (fun x ↦ f ![γ₀ x, γ₁ x, γ₂ x]) (d₀ * TauCeti.partialDeriv 0 f ![γ₀ x₀, γ₁ x₀,
      γ₂ x₀] + d₁ * TauCeti.partialDeriv 1 f ![γ₀ x₀, γ₁ x₀, γ₂ x₀] + d₂ * TauCeti.partialDeriv 2 f
      ![γ₀ x₀, γ₁ x₀, γ₂ x₀]) x₀ := by
  have hvec : HasDerivAt (fun x ↦ ![γ₀ x, γ₁ x, γ₂ x]) ![d₀, d₁, d₂] x₀ :=
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> [simpa using h₀; simpa using h₁; simpa using h₂]
  refine (hf.hasFDerivAt.comp_hasDerivAt x₀ hvec).congr_deriv ?_
  rw [show ![d₀, d₁, d₂] = d₀ • Pi.single 0 (1 : ℂ) + d₁ • Pi.single 1 1 + d₂ • Pi.single 2 1 by
    ext i; fin_cases i <;> simp]
  simp only [map_add, map_smul, smul_eq_mul, ← TauCeti.partialDeriv_apply]
/-- Canonical derivative `deriv κBranch J₀` solving `weierstrassPInvariants = tlaBranch`. -/
theorem deriv_kappaBranch_eq (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice)
    {κBranch : ℂ → ℂ} (hdκ : DifferentiableAt ℂ κBranch (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2))
    (hκ0 : κBranch (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = κ₀)
    (heq : ∀ᶠ J in 𝓝 (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2),
      let α := sigmaAlpha L₀ κ₀; let β := sigmaBeta L₀ κ₀
      let J₀ := 6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2; let tmu₀ := ℘'[L₀] κ₀
      weierstrassPInvariants ![κBranch J, g₂Branch α β J₀ tmu₀ J, g₃Branch α β J₀ tmu₀ J] =
        tlaBranch α β J₀ tmu₀ J) :
    deriv κBranch (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = shadowY5KappaDeriv L₀ κ₀ := by
  set α := sigmaAlpha L₀ κ₀; set β := sigmaBeta L₀ κ₀
  set J₀ := 6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2; set tmu₀ := ℘'[L₀] κ₀
  have hκ₀ := notMem_lattice_of_two_mul_notMem h2κ₀
  have heq' : (fun J ↦ weierstrassPInvariants ![κBranch J, g₂Branch α β J₀ tmu₀ J,
      g₃Branch α β J₀ tmu₀ J]) =ᶠ[𝓝 J₀] tlaBranch α β J₀ tmu₀ := heq
  have hd_eq := heq'.deriv_eq
  obtain ⟨_, _, hg₂d, hg₃d⟩ := hasDerivAt_branches L₀ h2κ₀
  rw [(hasFDerivAt_comp_fin3_deriv (by
      rw [hκ0, g₂Branch_at_J₀ L₀ h2κ₀, g₃Branch_at_J₀ L₀ h2κ₀]
      exact (analyticAt_weierstrassPInvariants (periodPair_Δ_ne L₀)
        (sigmaInv_ne L₀ hκ₀)).differentiableAt) hdκ.hasDerivAt hg₂d hg₃d).deriv,
    deriv_tlaBranch_at_J₀ L₀ h2κ₀, hκ0, g₂Branch_at_J₀ L₀ h2κ₀, g₃Branch_at_J₀ L₀ h2κ₀,
    partialDeriv_zero_weierstrassPInvariants L₀ rfl rfl hκ₀] at hd_eq
  simp only [Matrix.cons_val_zero] at hd_eq; rw [shadowY5KappaDeriv_def]
  field_simp [(weierstrassP_two_mul_and_deriv L₀ h2κ₀).1]; linear_combination hd_eq
/-- Existence of the holomorphic branch `\kappa(J)` near `J₀` with constant `(\alpha, \beta)`. -/
theorem exists_kappaBranch_analyticAt (L₀ : PeriodPair) {κ₀ : ℂ} (h2κ₀ : 2 * κ₀ ∉ L₀.lattice) :
    let α := sigmaAlpha L₀ κ₀; let β := sigmaBeta L₀ κ₀
    let J₀ := 6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2; let tmu₀ := ℘'[L₀] κ₀
    ∃ κBranch : ℂ → ℂ, AnalyticAt ℂ κBranch J₀ ∧ κBranch J₀ = κ₀ ∧
      deriv κBranch J₀ = shadowY5KappaDeriv L₀ κ₀ ∧ ∀ᶠ J in 𝓝 J₀,
        g₂Branch α β J₀ tmu₀ J ^ 3 - 27 * g₃Branch α β J₀ tmu₀ J ^ 2 ≠ 0 ∧
        ∀ L : PeriodPair, L.g₂ = g₂Branch α β J₀ tmu₀ J → L.g₃ = g₃Branch α β J₀ tmu₀ J →
          2 * κBranch J ∉ L.lattice ∧ ℘[L] (κBranch J) = tlaBranch α β J₀ tmu₀ J ∧
          ℘'[L] (κBranch J) = tmuBranch α β J₀ tmu₀ J ∧ sigmaAlpha L (κBranch J) = α ∧
          sigmaBeta L (κBranch J) = β ∧ 6 * (℘[L] (κBranch J)) ^ 2 - L.g₂ / 2 = J := by
  intro α β J₀ tmu₀; obtain ⟨htmu₀, _, _⟩ := weierstrassP_two_mul_and_deriv L₀ h2κ₀
  have hκ₀ := notMem_lattice_of_two_mul_notMem h2κ₀; have hden0 := base_denom_ne_zero L₀ h2κ₀
  have hp_ana := analyticAt_weierstrassPInvariants (periodPair_Δ_ne L₀) (sigmaInv_ne L₀ hκ₀)
  set tmu := tmuBranch α β J₀ tmu₀; set tla := tlaBranch α β J₀ tmu₀
  set g₂ := g₂Branch α β J₀ tmu₀; set g₃ := g₃Branch α β J₀ tmu₀
  have htmu₀' : tmu J₀ = tmu₀ := tmuBranch_at_J₀ L₀ h2κ₀
  have hg₂₀ : g₂ J₀ = L₀.g₂ := g₂Branch_at_J₀ L₀ h2κ₀
  have hg₃₀ : g₃ J₀ = L₀.g₃ := g₃Branch_at_J₀ L₀ h2κ₀
  have htmu_a := analyticAt_tmuBranch L₀ h2κ₀; have hg₂_a := analyticAt_g₂Branch L₀ h2κ₀
  have hg₃_a := analyticAt_g₃Branch L₀ h2κ₀
  let G : ℂ × ℂ → ℂ := fun q ↦ weierstrassPInvariants ![q.2, g₂ q.1, g₃ q.1] - tla q.1
  have hG_ana : AnalyticAt ℂ G (J₀, κ₀) := (hp_ana.fun_comp_of_eq (analyticAt_vec3 analyticAt_snd
    (hg₂_a.fun_comp_of_eq analyticAt_fst rfl) (hg₃_a.fun_comp_of_eq analyticAt_fst rfl))
    (by dsimp only [g₂, g₃]
        rw [g₂Branch_at_J₀ L₀ h2κ₀, g₃Branch_at_J₀ L₀ h2κ₀])).fun_sub
    ((analyticAt_tlaBranch L₀ h2κ₀).fun_comp_of_eq analyticAt_fst rfl)
  have hinv : (fderiv ℂ G (J₀, κ₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have hslice : (fun κ : ℂ ↦ G (J₀, κ)) =ᶠ[𝓝 κ₀] fun κ ↦ ℘[L₀] κ - tla J₀ := by
      filter_upwards [L₀.isClosed_lattice.isOpen_compl.mem_nhds hκ₀] with κ _
      dsimp [G]; rw [hg₂₀, hg₃₀, weierstrassPInvariants_periodPair]
    have heq := (hG_ana.differentiableAt.hasFDerivAt.comp κ₀ ((hasFDerivAt_const J₀ κ₀).prodMk
      (hasFDerivAt_id κ₀))).unique (((L₀.hasDerivAt_weierstrassP hκ₀).sub_const
      _).congr_of_eventuallyEq hslice).hasFDerivAt
    rw [show fderiv ℂ G (J₀, κ₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ = tmu₀ • .id ℂ ℂ by
      ext; simpa [tmu₀] using ContinuousLinearMap.ext_iff.mp heq 1]
    exact .of_inverse (g := tmu₀⁻¹ • .id ℂ ℂ)
      (by
        ext
        simp only [ContinuousLinearMap.comp_smulₛₗ, map_inv₀, RingHom.id_apply,
          ContinuousLinearMap.comp_id, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          mul_one]
        exact inv_mul_cancel₀ htmu₀)
      (by
        ext
        simp only [ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, ContinuousLinearMap.comp_id,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
        exact mul_inv_cancel₀ htmu₀)
  obtain ⟨ψ, hψ_ana, hψ_val, hψ_inv, _⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
      (hG_ana.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt) hinv
  rw [show G (J₀, κ₀) = 0 by
      dsimp [G, tla, g₂, g₃]
      rw [g₂Branch_at_J₀ L₀ h2κ₀, g₃Branch_at_J₀ L₀ h2κ₀, tlaBranch_at_J₀ L₀ h2κ₀,
        weierstrassPInvariants_periodPair, sub_self]] at hψ_ana hψ_val hψ_inv
  let κBranch : ℂ → ℂ := fun J ↦ ψ (J, 0)
  have hκ_ana : AnalyticAt ℂ κBranch J₀ := AnalyticAt.comp (g := ψ)
    (f := fun J : ℂ ↦ (J, (0 : ℂ))) hψ_ana.self_of_nhds
    (analyticAt_id.prod (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (0 : ℂ)) J₀))
  have hev_G : ∀ᶠ J in 𝓝 J₀, weierstrassPInvariants ![κBranch J, g₂ J, g₃ J] = tla J :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hψ_inv).mono
      fun _ h ↦ sub_eq_zero.mp h
  have hκ0 : κBranch J₀ = κ₀ := hψ_val
  have hγ_val : ![κBranch J₀, g₂ J₀, g₃ J₀] = ![κ₀, L₀.g₂, L₀.g₃] := by rw [hκ0, hg₂₀, hg₃₀]
  refine ⟨κBranch, hκ_ana, hκ0, deriv_kappaBranch_eq L₀ h2κ₀ hκ_ana.differentiableAt hκ0 hev_G, ?_⟩
  have hΔ_ana : AnalyticAt ℂ (fun J ↦ g₂ J ^ 3 - 27 * g₃ J ^ 2) J₀ :=
    (hg₂_a.fun_pow 3).fun_sub ((analyticAt_const : AnalyticAt ℂ (fun _ ↦ (27 : ℂ)) J₀).fun_mul
      (hg₃_a.fun_pow 2))
  have hσ2_ana : AnalyticAt ℂ (fun J ↦ weierstrassSigmaInvariants ![2 * κBranch J, g₂ J, g₃ J])
      J₀ :=
    (analyticAt_weierstrassSigmaInvariants (periodPair_Δ_ne L₀)).fun_comp_of_eq
      (analyticAt_vec3 ((analyticAt_const : AnalyticAt ℂ (fun _ ↦ (2 : ℂ)) J₀).fun_mul hκ_ana)
        hg₂_a hg₃_a)
      (by rw [hκ0, hg₂₀, hg₃₀])
  have hrat_ana : AnalyticAt ℂ (fun J ↦
      TauCeti.partialDeriv 0 weierstrassPInvariants ![κBranch J, g₂ J, g₃ J] / tmu J) J₀ :=
    ((analyticAt_partialDeriv hp_ana 0).fun_comp_of_eq (analyticAt_vec3 hκ_ana hg₂_a hg₃_a)
      hγ_val).fun_div htmu_a (htmu₀'.symm ▸ htmu₀)
  have hrat_ev : ∀ᶠ J in 𝓝 J₀,
      TauCeti.partialDeriv 0 weierstrassPInvariants ![κBranch J, g₂ J, g₃ J] / tmu J ≠ -1 :=
    hrat_ana.continuousAt.eventually_ne (by
      rw [hγ_val, partialDeriv_zero_weierstrassPInvariants L₀ rfl rfl hκ₀,
        Matrix.cons_val_zero, htmu₀', div_self htmu₀]
      norm_num)
  filter_upwards [hev_G, hΔ_ana.continuousAt.eventually_ne (hg₂₀ ▸ hg₃₀ ▸ periodPair_Δ_ne L₀),
    hσ2_ana.continuousAt.eventually_ne (by rw [hκ0, hg₂₀, hg₃₀]; exact sigmaInv_ne L₀ h2κ₀),
    hrat_ev,
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne hden0] with
    J hGJ hΔJ hσ2J hratJ hdenJ
  refine ⟨hΔJ, fun L hg₂ hg₃ ↦ ?_⟩
  have h2κJ : 2 * κBranch J ∉ L.lattice := mt (L.weierstrassSigma_eq_zero_iff _).mpr
    (weierstrassSigmaInvariants_eq_of_g₂_g₃ L (p := ![2 * κBranch J, g₂ J, g₃ J]) hg₂ hg₃ ▸ hσ2J)
  have hκJ := notMem_lattice_of_two_mul_notMem h2κJ
  have htmuJ_ne : tmu J ≠ 0 := mul_ne_zero htmu₀ (Complex.exp_ne_zero _)
  have hpJ : ℘[L] (κBranch J) = tla J :=
    (weierstrassPInvariants_eq_of_g₂_g₃ L (p := ![κBranch J, g₂ J, g₃ J]) hg₂ hg₃).symm.trans hGJ
  have hdpJ_sq : ℘'[L] (κBranch J) ^ 2 = tmu J ^ 2 := by
    have hc := weierstrassG3_eq_weierstrassP L hκJ; rw [hpJ, hg₂, hg₃] at hc
    dsimp only [g₃, g₂, tla, tmu] at hc ⊢; rw [g₃Branch_apply] at hc; linear_combination hc
  have hdpJ : ℘'[L] (κBranch J) = tmu J :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hdpJ_sq).resolve_right fun h2 ↦ hratJ (by
      rw [partialDeriv_zero_weierstrassPInvariants L hg₂ hg₃ hκJ, Matrix.cons_val_zero, h2,
        neg_div, div_self htmuJ_ne])
  have hJJ : 6 * (℘[L] (κBranch J)) ^ 2 - L.g₂ / 2 = J := by
    rw [hpJ, hg₂]; dsimp only [g₂, tla]; rw [g₂Branch_apply]; ring
  have hαJ : sigmaAlpha L (κBranch J) = α := by
    have ha := sigmaAlpha_eq_weierstrassP L h2κJ; dsimp only at ha; rw [hJJ, hpJ, hdpJ] at ha
    dsimp only [tla, tmu] at ha htmuJ_ne ⊢; rw [tlaBranch_apply] at ha; rw [ha]
    field_simp [htmuJ_ne]; ring
  have hβJ : sigmaBeta L (κBranch J) = β := by
    have hden' : β + α * J ≠ 0 := hdenJ
    have ht4 : tmu J ^ 4 = β + α * J := by
      dsimp only [tmu]; rw [tmuBranch_apply, mul_pow, ← Complex.exp_nat_mul, show (4 : ℕ) *
        (Complex.log ((β + α * J) / (β + α * J₀)) / 4) = Complex.log ((β + α * J) /
        (β + α * J₀)) by push_cast; ring, Complex.exp_log (div_ne_zero hden' hden0),
        ← sigmaBeta_add_sigmaAlpha_mul_eq_pow_four L₀ h2κ₀]; exact mul_div_cancel₀ _ hden0
    have hb := sigmaBeta_add_sigmaAlpha_mul_eq_pow_four L h2κJ; dsimp only at hb
    rw [hJJ, hαJ, hdpJ, ht4] at hb; linear_combination hb
  exact ⟨h2κJ, hpJ, hdpJ, hαJ, hβJ, hJJ⟩

/-! ### 3. Analytic Fifth Shadow `y^{(v)}` and Linear Independence -/

private lemma fiveProd_ne_zero {x : ℤ → ℂ} (hx : ∀ m : ℤ, x m ≠ 0) (n : ℤ) :
    fiveProd x n ≠ 0 := by
  rw [fiveProd_def]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hx n) (hx (n + 1)))
    (hx (n + 2))) (hx (n + 3))) (hx (n + 4))

/-- Analytic fifth Somos-5 shadow `y_n^{(v)} = x_n \partial_J \log x_n`. -/
def shadowY5Analytic (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ) (n : ℤ) : ℂ :=
  let x := fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀ p n; let p₀ := ![κ, L.g₂, L.g₃]
  shadowY5KappaDeriv L κ * TauCeti.partialDeriv 0 x p₀ + shadowY5G2Deriv L κ *
    TauCeti.partialDeriv 1 x p₀ + shadowY5G3Deriv L κ * TauCeti.partialDeriv 2 x p₀
theorem shadowY5Analytic_def (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ) :
    shadowY5Analytic L Aplus Aminus Bminus κ z₀ = fun n : ℤ ↦ shadowY5KappaDeriv L κ *
      TauCeti.partialDeriv 0 (fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀ p n)
        ![κ, L.g₂, L.g₃] + shadowY5G2Deriv L κ * TauCeti.partialDeriv 1 (fun p ↦
        analyticSomos5Invariants Aplus Aminus Bminus z₀ p n) ![κ, L.g₂, L.g₃] + shadowY5G3Deriv L κ
      * TauCeti.partialDeriv 2 (fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀ p n)
        ![κ, L.g₂, L.g₃] := by rfl
@[simp, grind =] theorem shadowY5Analytic_apply (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ)
    (n : ℤ) : shadowY5Analytic L Aplus Aminus Bminus κ z₀ n = shadowY5KappaDeriv L κ *
      TauCeti.partialDeriv 0 (fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀ p n)
        ![κ, L.g₂, L.g₃] + shadowY5G2Deriv L κ * TauCeti.partialDeriv 1 (fun p ↦
        analyticSomos5Invariants Aplus Aminus Bminus z₀ p n) ![κ, L.g₂, L.g₃] + shadowY5G3Deriv L κ
      * TauCeti.partialDeriv 2 (fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀ p n)
        ![κ, L.g₂, L.g₃] := by rfl

/-- Identification of `shadowY5Analytic` with `(dualAnalyticSomos5Seq ...).snd`. -/
theorem shadowY5Analytic_eq_dualAnalyticSomos5Seq_snd (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (hκ : κ ∉ L.lattice) {n : ℤ} (hzn : (n : ℂ) * κ + z₀ ∉ L.lattice) :
    (dualAnalyticSomos5Seq (inl Aplus) (inl Aminus) (inl Bminus) (inl z₀)
      (inl κ + inr (shadowY5KappaDeriv L κ)) (inl L.g₂ + inr (shadowY5G2Deriv L κ))
      (inl L.g₃ + inr (shadowY5G3Deriv L κ)) n).snd =
      shadowY5Analytic L Aplus Aminus Bminus κ z₀ n := by
  have hA : (if n % 2 = 0 then (inl Aplus : DualNumber ℂ) else inl Aminus).snd = 0 := by
    split_ifs <;> simp
  rw [@dualAnalyticSomos5Seq_snd_eq L (inl Aplus) (inl Aminus) (inl Bminus) (inl z₀)
    (inl κ + inr (shadowY5KappaDeriv L κ)) (inl L.g₂ + inr (shadowY5G2Deriv L κ))
    (inl L.g₃ + inr (shadowY5G3Deriv L κ)) (by simp) (by simp) (by simpa) (by simpa) (by simpa)
    (by simpa) n (by simpa), hA]
  simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add, zero_div,
    zero_mul, mul_zero, shadowY5Analytic_apply]
  exact mul_div_cancel₀ _ (analyticSomos5Seq_ne_zero L hAp hAm hBm hκ hzn)

private lemma analyticAt_analyticSomos5Invariants (L : PeriodPair) (Aplus Aminus Bminus z₀ : ℂ)
    (hBm : Bminus ≠ 0) {κ : ℂ} (hκ : κ ∉ L.lattice) (n : ℤ) :
    AnalyticAt ℂ (fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀ p n)
      ![κ, L.g₂, L.g₃] := by
  set p₀ : Fin 3 → ℂ := ![κ, L.g₂, L.g₃]; have hΔ := periodPair_Δ_ne L
  have hproj (i : Fin 3) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) i).analyticAt p₀
  have h1 : (![p₀ 0, p₀ 1, p₀ 2] : Fin 3 → ℂ) = p₀ := by ext i; fin_cases i <;> rfl
  have hσ1 := (analyticAt_weierstrassSigmaInvariants hΔ).fun_comp_of_eq
    (analyticAt_vec3 (hproj 0) (hproj 1) (hproj 2)) h1
  have hσ1_ne : weierstrassSigmaInvariants ![p₀ 0, p₀ 1, p₀ 2] ≠ 0 := h1 ▸ sigmaInv_ne L hκ
  have hσn := (analyticAt_weierstrassSigmaInvariants (p := ![(n : ℂ) * p₀ 0 + z₀, p₀ 1, p₀ 2])
    hΔ).fun_comp_of_eq (analyticAt_vec3 ((analyticAt_const.fun_mul (hproj 0)).fun_add
      analyticAt_const) (hproj 1) (hproj 2)) rfl
  have hμ : AnalyticAt ℂ
      (fun p ↦ (-(weierstrassSigmaInvariants ![p 0, p 1, p 2] ^ 4)⁻¹) ^ ((n / 2) ^ 2)) p₀ :=
    ((hσ1.fun_pow 4).fun_inv (pow_ne_zero 4 hσ1_ne)).fun_neg.fun_zpow
      (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 4 hσ1_ne)))
  simp only [analyticSomos5Invariants_def, analyticSomos5FixedBInvariants_def]
  by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte]
  · exact ((analyticAt_const.fun_mul (((hσ1.fun_pow 4).fun_mul analyticAt_const).fun_zpow
      (mul_ne_zero (pow_ne_zero 4 hσ1_ne) hBm))).fun_mul hμ).fun_mul hσn
  · exact ((analyticAt_const.fun_mul analyticAt_const).fun_mul hμ).fun_mul hσn

/-- `shadowY5Analytic` equals the derivative along any smooth modular branch `κBranch`. -/
theorem shadowY5Analytic_eq_deriv_kappaBranch (L₀ : PeriodPair)
    {Aplus Aminus Bminus κ₀ z₀ : ℂ} (hBm : Bminus ≠ 0) (h2κ₀ : 2 * κ₀ ∉ L₀.lattice)
    {κBranch : ℂ → ℂ} (hdκ : DifferentiableAt ℂ κBranch (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2))
    (hκ0 : κBranch (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = κ₀)
    (hdk : deriv κBranch (6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2) = shadowY5KappaDeriv L₀ κ₀) (n : ℤ) :
    let α := sigmaAlpha L₀ κ₀; let β := sigmaBeta L₀ κ₀
    let J₀ := 6 * (℘[L₀] κ₀) ^ 2 - L₀.g₂ / 2; let tmu₀ := ℘'[L₀] κ₀
    shadowY5Analytic L₀ Aplus Aminus Bminus κ₀ z₀ n =
      deriv (fun J ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀
        ![κBranch J, g₂Branch α β J₀ tmu₀ J, g₃Branch α β J₀ tmu₀ J] n) J₀ := by
  intro α β J₀ tmu₀; obtain ⟨_, _, hg₂d, hg₃d⟩ := hasDerivAt_branches L₀ h2κ₀
  have hx_diff : DifferentiableAt ℂ (fun p ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀ p n)
      ![κBranch J₀, g₂Branch α β J₀ tmu₀ J₀, g₃Branch α β J₀ tmu₀ J₀] := by
    rw [hκ0, g₂Branch_at_J₀ L₀ h2κ₀, g₃Branch_at_J₀ L₀ h2κ₀]
    exact (analyticAt_analyticSomos5Invariants L₀ Aplus Aminus Bminus z₀ hBm
      (notMem_lattice_of_two_mul_notMem h2κ₀) n).differentiableAt
  rw [(hasFDerivAt_comp_fin3_deriv hx_diff hdκ.hasDerivAt hg₂d hg₃d).deriv, hκ0,
    g₂Branch_at_J₀ L₀ h2κ₀, g₃Branch_at_J₀ L₀ h2κ₀, hdk, shadowY5Analytic_apply]

private lemma analyticSomos5Invariants_eq_of_g₂_g₃ (L : PeriodPair) (Aplus Aminus Bminus z₀ : ℂ)
    {p : Fin 3 → ℂ} (hg₂ : L.g₂ = p 1) (hg₃ : L.g₃ = p 2) (n : ℤ) :
    analyticSomos5Invariants Aplus Aminus Bminus z₀ p n =
      analyticSomos5Seq L Aplus Aminus Bminus (p 0) z₀ n := by
  have hp : p = ![p 0, L.g₂, L.g₃] := by ext i; fin_cases i <;> simp [hg₂, hg₃]
  conv_lhs => rw [hp, analyticSomos5Invariants_periodPair]

/-- `shadowY5Analytic` satisfies the homogeneous linearized Somos-5 recurrence. -/
theorem isLinearizedShadow_shadowY5Analytic (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hBm : Bminus ≠ 0) (h2κ : 2 * κ ∉ L.lattice) :
    IsLinearizedShadow (sigmaAlpha L κ) (sigmaBeta L κ)
      (analyticSomos5Seq L Aplus Aminus Bminus κ z₀)
      (shadowY5Analytic L Aplus Aminus Bminus κ z₀) := by
  set α := sigmaAlpha L κ; set β := sigmaBeta L κ; set J₀ := 6 * (℘[L] κ) ^ 2 - L.g₂ / 2
  set tmu₀ := ℘'[L] κ; have hκ := notMem_lattice_of_two_mul_notMem h2κ
  obtain ⟨κBranch, hκ_ana, hκ0, hdk, hev⟩ := exists_kappaBranch_analyticAt L h2κ
  let xB : ℤ → ℂ → ℂ := fun m J ↦ analyticSomos5Invariants Aplus Aminus Bminus z₀
    ![κBranch J, g₂Branch α β J₀ tmu₀ J, g₃Branch α β J₀ tmu₀ J] m
  have hx_val (m : ℤ) : xB m J₀ = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ m := by
    dsimp [xB]; rw [hκ0, g₂Branch_at_J₀ L h2κ, g₃Branch_at_J₀ L h2κ,
      analyticSomos5Invariants_periodPair]
  have hx_hd (m : ℤ) : HasDerivAt (xB m) (shadowY5Analytic L Aplus Aminus Bminus κ z₀ m) J₀ :=
    (((analyticAt_analyticSomos5Invariants L Aplus Aminus Bminus z₀ hBm hκ m).fun_comp_of_eq
      (analyticAt_vec3 hκ_ana (analyticAt_g₂Branch L h2κ) (analyticAt_g₃Branch L h2κ))
      (by rw [hκ0, g₂Branch_at_J₀ L h2κ, g₃Branch_at_J₀ L h2κ])).differentiableAt.hasDerivAt
      ).congr_deriv (shadowY5Analytic_eq_deriv_kappaBranch L hBm h2κ hκ_ana.differentiableAt hκ0
      hdk m).symm
  rw [isLinearizedShadow_iff]; intro n
  have hs_ev : (fun J ↦ xB n J * xB (n + 5) J - (α * (xB (n + 1) J * xB (n + 4) J) +
      β * (xB (n + 2) J * xB (n + 3) J))) =ᶠ[𝓝 J₀] 0 := by
    filter_upwards [hev] with J ⟨hΔJ, hLJ⟩
    set LJ := (PeriodPair.exists_g₂_g₃_eq hΔJ).choose
    obtain ⟨hg₂, hg₃⟩ := (PeriodPair.exists_g₂_g₃_eq hΔJ).choose_spec
    obtain ⟨h2κJ, _, _, hαJ, hβJ, _⟩ := hLJ LJ hg₂ hg₃
    have hs5 := isSomos5_iff.mp (isSomos5_analyticSomos5Seq LJ hBm h2κJ
      (Aplus := Aplus) (Aminus := Aminus) (z₀ := z₀)) n; rw [hαJ, hβJ] at hs5
    have hxJ (m : ℤ) : xB m J = analyticSomos5Seq LJ Aplus Aminus Bminus (κBranch J) z₀ m :=
      analyticSomos5Invariants_eq_of_g₂_g₃ LJ Aplus Aminus Bminus z₀ hg₂ hg₃ m
    simp only [Pi.zero_apply, hxJ]; linear_combination hs5
  have hd := (((hx_hd n).mul (hx_hd (n + 5))).sub ((((hx_hd (n + 1)).mul (hx_hd (n + 4))).const_mul
    α).add (((hx_hd (n + 2)).mul (hx_hd (n + 3))).const_mul β))).deriv
  have hd0 : deriv (xB n * xB (n + 5) - ((fun y ↦ α * (xB (n + 1) * xB (n + 4)) y) + fun y ↦
      β * (xB (n + 2) * xB (n + 3)) y)) J₀ = 0 := hs_ev.deriv_eq.trans (deriv_const J₀ 0)
  rw [hd0] at hd; simp only [hx_val] at hd; linear_combination -hd

private lemma jetAtZero_pow {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g 0) (k : ℕ) :
    jetAtZero (fun t ↦ g t ^ k) = jetAtZero g ^ k := by
  induction k with
  | zero => simp [show jetAtZero (fun _ ↦ (1 : ℂ)) = 1 by ext <;> simp]
  | succ k ih => simp only [pow_succ, ← ih]; exact jetAtZero_mul (hg.fun_pow k) hg
private lemma jetAtZero_ringInverse {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    Ring.inverse (jetAtZero g) = jetAtZero (fun t ↦ Ring.inverse (g t)) := by
  have hev : (fun t ↦ g t * (g t)⁻¹) =ᶠ[𝓝 0] 1 :=
    (hg.continuousAt.eventually_ne hg0).mono fun t ht ↦ mul_inv_cancel₀ ht
  have hmul : jetAtZero g * jetAtZero (fun t ↦ (g t)⁻¹) = 1 := by
    rw [← jetAtZero_mul hg (hg.fun_inv hg0)]
    ext <;> [simpa using hev.self_of_nhds; simpa using hev.deriv_eq]
  simp only [Ring.inverse_eq_inv]; exact (Ring.inverse_unit ⟨jetAtZero g,
    jetAtZero (fun t ↦ (g t)⁻¹), hmul, by rw [mul_comm]; exact hmul⟩).trans rfl
private lemma jetAtZero_somos5InvariantJ (α β : ℂ) {u : ℤ → ℂ → ℂ}
    (hu : ∀ j : Fin 5, DifferentiableAt ℂ (u (0 + j)) 0) (h50 : fiveProd (fun m ↦ u m 0) 0 ≠ 0) :
    somos5InvariantJ (inl α) (inl β) (fun m ↦ jetAtZero (u m)) 0 =
      jetAtZero (fun t ↦ somos5InvariantJ α β (fun m ↦ u m t) 0) := by
  have hc (c : ℂ) : jetAtZero (fun _ ↦ c) = inl c := by ext <;> simp
  have d0 := hu 0; have d1 := hu 1; have d2 := hu 2; have d3 := hu 3; have d4 := hu 4
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_add] at d0 d1 d2 d3 d4
  have hj5 : fiveProd (fun m ↦ jetAtZero (u m)) 0 =
      jetAtZero (fun t ↦ fiveProd (fun m ↦ u m t) 0) := by
    simp only [fiveProd_def, zero_add]; rw [jetAtZero_mul (by fun_prop) d4,
      jetAtZero_mul (by fun_prop) d3, jetAtZero_mul (by fun_prop) d2, jetAtZero_mul d0 d1]
  have hjNum : invariantJNum (inl α) (inl β) (fun m ↦ jetAtZero (u m)) 0 =
      jetAtZero (fun t ↦ invariantJNum α β (fun m ↦ u m t) 0) := by
    simp only [invariantJNum_def, zero_add, ← hc α, ← hc β, ← jetAtZero_pow d0 2,
      ← jetAtZero_pow d1 2, ← jetAtZero_pow d2 2, ← jetAtZero_pow d3 2, ← jetAtZero_pow d4 2,
      ← jetAtZero_pow d2 3]
    repeat (first | rw [← jetAtZero_mul (by fun_prop) (by fun_prop)] |
      rw [← jetAtZero_add (by fun_prop) (by fun_prop)])
  have h5d : DifferentiableAt ℂ (fun t ↦ fiveProd (fun m ↦ u m t) 0) 0 := by
    simp only [fiveProd_def, zero_add]; fun_prop
  simp only [somos5InvariantJ_def]; rw [hjNum, hj5, jetAtZero_ringInverse h5d h50]
  simp only [Ring.inverse_eq_inv]
  exact (jetAtZero_mul (by simp only [invariantJNum_def, zero_add]; fun_prop)
    (h5d.fun_inv h50)).symm

/-- Constant odd invariant `dualJ1 = 1` for `shadowY5Analytic`. -/
theorem dualJ1_shadowY5Analytic (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) (n : ℤ) :
    dualJ1 (sigmaAlpha L κ) (sigmaBeta L κ) 0 0 (analyticSomos5Seq L Aplus Aminus Bminus κ z₀)
      (shadowY5Analytic L Aplus Aminus Bminus κ z₀) n = 1 := by
  set α := sigmaAlpha L κ; set β := sigmaBeta L κ; set J₀ := 6 * (℘[L] κ) ^ 2 - L.g₂ / 2
  set tmu₀ := ℘'[L] κ; set x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
  set y5 := shadowY5Analytic L Aplus Aminus Bminus κ z₀
  have hκ := notMem_lattice_of_two_mul_notMem h2κ
  have hx_ne : ∀ m : ℤ, x m ≠ 0 := fun m ↦ analyticSomos5Seq_ne_zero L hAp hAm hBm hκ (hz m)
  rw [dualJ1_eq_of_isOddDualSomos5 (isSomos5_analyticSomos5Seq L hBm h2κ (Aplus := Aplus)
    (Aminus := Aminus) (z₀ := z₀)) hx_ne (isLinearizedShadow_shadowY5Analytic L hBm h2κ) n 0]
  obtain ⟨κBranch, hκ_ana, hκ0, hdk, hev⟩ := exists_kappaBranch_analyticAt L h2κ
  set g₂ := g₂Branch α β J₀ tmu₀; set g₃ := g₃Branch α β J₀ tmu₀
  have hg₂₀ : g₂ J₀ = L.g₂ := g₂Branch_at_J₀ L h2κ
  have hg₃₀ : g₃ J₀ = L.g₃ := g₃Branch_at_J₀ L h2κ
  let u : ℤ → ℂ → ℂ := fun m t ↦
    analyticSomos5Invariants Aplus Aminus Bminus z₀ ![κBranch (J₀ + t), g₂ (J₀ + t), g₃ (J₀ + t)] m
  let X : ℤ → DualNumber ℂ := fun m ↦ jetAtZero (u m)
  have hshift_ana : AnalyticAt ℂ (fun t : ℂ ↦ J₀ + t) 0 := analyticAt_const.fun_add analyticAt_id
  have hk_t := hκ_ana.fun_comp_of_eq hshift_ana (add_zero J₀)
  have hg₂_t : AnalyticAt ℂ (fun t ↦ g₂ (J₀ + t)) 0 :=
    (analyticAt_g₂Branch L h2κ).fun_comp_of_eq hshift_ana (add_zero J₀)
  have hg₃_t : AnalyticAt ℂ (fun t ↦ g₃ (J₀ + t)) 0 :=
    (analyticAt_g₃Branch L h2κ).fun_comp_of_eq hshift_ana (add_zero J₀)
  have hu_diff (m : ℤ) : DifferentiableAt ℂ (u m) 0 :=
    ((analyticAt_analyticSomos5Invariants L Aplus Aminus Bminus z₀ hBm hκ m).fun_comp_of_eq
      (analyticAt_vec3 hk_t hg₂_t hg₃_t) (by rw [add_zero, hκ0, hg₂₀, hg₃₀])).differentiableAt
  have hX_fst (m : ℤ) : (X m).fst = x m := by
    dsimp [X, u]; rw [jetAtZero_fst, add_zero, hκ0, hg₂₀, hg₃₀, analyticSomos5Invariants_periodPair]
  have hX_snd (m : ℤ) : (X m).snd = y5 m := by
    dsimp [X, u, y5]; rw [jetAtZero_snd, deriv_comp_const_add (fun J ↦ analyticSomos5Invariants
      Aplus Aminus Bminus z₀ ![κBranch J, g₂ J, g₃ J] m) J₀ 0, add_zero]
    exact (shadowY5Analytic_eq_deriv_kappaBranch L hBm h2κ hκ_ana.differentiableAt hκ0 hdk m).symm
  have hev_J : (fun t ↦ somos5InvariantJ α β (fun m ↦ u m t) 0) =ᶠ[𝓝 0] fun t ↦ J₀ + t := by
    have hσj (j : Fin 5) : ∀ᶠ t in 𝓝 (0 : ℂ), weierstrassSigmaInvariants ![((0 + (j : ℤ) : ℤ) : ℂ) *
        κBranch (J₀ + t) + z₀, g₂ (J₀ + t), g₃ (J₀ + t)] ≠ 0 := by
      have hv : ![((0 + (j : ℤ) : ℤ) : ℂ) * κBranch (J₀ + 0) + z₀, g₂ (J₀ + 0), g₃ (J₀ + 0)] =
          ![((0 + (j : ℤ) : ℤ) : ℂ) * κ + z₀, L.g₂, L.g₃] := by rw [add_zero, hκ0, hg₂₀, hg₃₀]
      exact ((analyticAt_weierstrassSigmaInvariants (periodPair_Δ_ne L)).fun_comp_of_eq
        (analyticAt_vec3 ((analyticAt_const.fun_mul hk_t).fun_add analyticAt_const) hg₂_t hg₃_t)
        hv).continuousAt.eventually_ne (hv ▸ sigmaInv_ne L (hz (0 + (j : ℤ))))
    filter_upwards [(show Tendsto (fun t : ℂ ↦ J₀ + t) (𝓝 0) (𝓝 J₀) by
      simpa using hshift_ana.continuousAt.tendsto).eventually hev, eventually_all.mpr hσj] with
      t ⟨hΔt, hLt⟩ hσt
    set Lt := (PeriodPair.exists_g₂_g₃_eq hΔt).choose
    obtain ⟨hg₂, hg₃⟩ := (PeriodPair.exists_g₂_g₃_eq hΔt).choose_spec
    obtain ⟨h2κt, _, _, hαt, hβt, hJt⟩ := hLt Lt hg₂ hg₃
    rw [show (fun m ↦ u m t) = analyticSomos5Seq Lt Aplus Aminus Bminus (κBranch (J₀ + t)) z₀ from
      funext fun m ↦ analyticSomos5Invariants_eq_of_g₂_g₃ Lt Aplus Aminus Bminus z₀ hg₂ hg₃ m]
    dsimp only [α, β]; rw [← hαt, ← hβt]
    have hσLt : ∀ j : Fin 5, ((0 + (j : ℤ) : ℤ) : ℂ) * κBranch (J₀ + t) + z₀ ∉ Lt.lattice :=
      fun j ↦ mt (Lt.weierstrassSigma_eq_zero_iff _).mpr (by
        have hs := hσt j; rw [weierstrassSigmaInvariants_eq_of_g₂_g₃ Lt hg₂ hg₃] at hs; exact hs)
    exact (somos5InvariantJ_analyticSomos5Seq Lt hAp hAm hBm h2κt 0 hσLt).trans hJt
  have hJ_snd := (somos5InvariantJ_dualNumber (inl α) (inl β) X 0
    (fun j ↦ (hX_fst (0 + j) ▸ hx_ne (0 + j)).isUnit)).2
  simp only [fst_inl, snd_inl, funext hX_fst, funext hX_snd] at hJ_snd
  rw [← hJ_snd, jetAtZero_somos5InvariantJ α β (fun j ↦ hu_diff (0 + j)) (by
    simpa [show ∀ m : ℤ, u m 0 = x m from fun m ↦ by simpa [X] using hX_fst m] using
      fiveProd_ne_zero hx_ne 0), jetAtZero_snd, hev_J.deriv_eq]; simp

/-- `shadowY5Analytic` satisfies `L_n(y_n^{(v)}) = -x_n x_{n+1} x_{n+2} x_{n+3} x_{n+4}`. -/
theorem shadowOpL_shadowY5Analytic (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) (n : ℤ) :
    shadowOpL (sigmaAlpha L κ) (sigmaBeta L κ) (analyticSomos5Seq L Aplus Aminus Bminus κ z₀)
      (shadowY5Analytic L Aplus Aminus Bminus κ z₀) n =
      -fiveProd (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) n := by
  rw [(dualJ1_eq_iff_shadowOpL (fun j ↦ (analyticSomos5Seq_ne_zero L hAp hAm hBm
      (notMem_lattice_of_two_mul_notMem h2κ) (hz (n + j))).isUnit)).mp
    (dualJ1_shadowY5Analytic L hAp hAm hBm h2κ hz n), shadowRhsF_apply, dualJ1NumD_def]; ring

private lemma derivWeierstrassP_eq_zero_of_volterraSub_eq (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) (k : ℤ)
    (heq : volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) (k + 2) =
      volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) (k + 1)) :
    ℘'[L] (((k + 2 : ℤ) : ℂ) * κ + z₀) = 0 := by
  set z := ((k + 2 : ℤ) : ℂ) * κ + z₀; have hκ := notMem_lattice_of_two_mul_notMem h2κ
  have hz0 : z ∉ L.lattice := hz (k + 2)
  have hzm1 : z - κ ∉ L.lattice :=
    (show ((k + 1 : ℤ) : ℂ) * κ + z₀ = z - κ by dsimp [z]; push_cast; ring) ▸ hz (k + 1)
  have hzp1 : z + κ ∉ L.lattice :=
    (show ((k + 3 : ℤ) : ℂ) * κ + z₀ = z + κ by dsimp [z]; push_cast; ring) ▸ hz (k + 3)
  have hp_ne : ℘[L] z ≠ ℘[L] κ := fun hp ↦ by
    have hsub := L.weierstrassP_sub_eq_weierstrassSigma hz0 hκ; rw [hp, sub_self] at hsub
    exact absurd ((div_eq_zero_iff.mp hsub.symm).resolve_right (mul_ne_zero
      (pow_ne_zero 2 (sig_ne L hz0)) (pow_ne_zero 2 (sig_ne L hκ))))
      (neg_ne_zero.mpr (mul_ne_zero (sig_ne L hzp1) (sig_ne L hzm1)))
  have harg (j : ℤ) : ((j : ℤ) : ℂ) * κ + z₀ = z + ((j - (k + 2) : ℤ) : ℂ) * κ := by
    dsimp [z]; push_cast; ring
  have hp0 := L.weierstrassP_sub_eq_weierstrassSigma hz0 hκ
  have hpp1 := L.weierstrassP_sub_eq_weierstrassSigma hzp1 hκ
  have hpm1 := L.weierstrassP_sub_eq_weierstrassSigma hzm1 hκ
  rw [show z + κ + κ = z + 2 * κ by ring, add_sub_cancel_right] at hpp1
  rw [show z - κ + κ = z by ring, show z - κ - κ = z - 2 * κ by ring] at hpm1
  have hw2 : volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) (k + 2) =
      (℘[L] (z + κ) - ℘[L] κ) * (℘[L] z - ℘[L] κ) := by
    rw [volterraSub_analyticSomos5Seq_eq_sigma L hAp hAm hBm h2κ (k + 2) hz0 (by
      rw [show k + 2 + 1 = k + 3 by ring]; exact hz (k + 3)), harg, harg, harg, harg]
    simp only [show k + 2 - 1 - (k + 2) = -1 by ring, show k + 2 + 2 - (k + 2) = 2 by ring,
      show k + 2 - (k + 2) = 0 by ring, show k + 2 + 1 - (k + 2) = 1 by ring, Int.cast_neg,
      Int.cast_one, Int.cast_zero, Int.cast_ofNat, neg_one_mul, ← sub_eq_add_neg, zero_mul,
      add_zero, one_mul, hp0, hpp1]; field_simp [sig_ne L hz0, sig_ne L hzp1, sig_ne L hκ]
  have hw1 : volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) (k + 1) =
      (℘[L] (z - κ) - ℘[L] κ) * (℘[L] z - ℘[L] κ) := by
    rw [volterraSub_analyticSomos5Seq_eq_sigma L hAp hAm hBm h2κ (k + 1) (hz (k + 1)) (by
      rw [show k + 1 + 1 = k + 2 by ring]; exact hz0), harg, harg, harg, harg]
    simp only [show k + 1 - 1 - (k + 2) = -2 by ring, show k + 1 + 2 - (k + 2) = 1 by ring,
      show k + 1 - (k + 2) = -1 by ring, show k + 1 + 1 - (k + 2) = 0 by ring, Int.cast_neg,
      Int.cast_one, Int.cast_zero, Int.cast_ofNat, neg_mul, ← sub_eq_add_neg, zero_mul, add_zero,
      one_mul, hp0, hpm1]; field_simp [sig_ne L hz0, sig_ne L hzm1, sig_ne L hκ]
  rw [hw2, hw1] at heq
  have hp_eq := sub_left_inj.mp (mul_right_cancel₀ (sub_ne_zero.mpr hp_ne) heq)
  have ha1 := L.weierstrassP_add hz0 hκ hp_ne
  have hnegκ : -κ ∉ L.lattice := fun h ↦ hκ (by simpa using L.lattice.neg_mem h)
  have ha2 := L.weierstrassP_add hz0 hnegκ (by rwa [L.weierstrassP_neg])
  rw [← sub_eq_add_neg, L.weierstrassP_neg, L.derivWeierstrassP_neg, sub_neg_eq_add] at ha2
  rw [ha1, ha2] at hp_eq
  have hprod : ℘'[L] z * ℘'[L] κ = 0 := by
    field_simp [sub_ne_zero.mpr hp_ne] at hp_eq; linear_combination -hp_eq / 4
  exact (mul_eq_zero.mp hprod).resolve_right (weierstrassP_two_mul_and_deriv L h2κ).1

/-- Along every generic `analyticSomos5Seq` orbit, `w_{n+1} ≠ w_{n-1}` at some index `n : ℤ`. -/
theorem exists_volterraSub_diff_ne_zero (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) :
    ∃ n : ℤ, volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) (n + 1) ≠
      volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) (n - 1) := by
  by_contra hall; push Not at hall
  set x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀; set w := volterraSub x
  set α := sigmaAlpha L κ; set β := sigmaBeta L κ; have hκ := notMem_lattice_of_two_mul_notMem h2κ
  have hx_s := isSomos5_analyticSomos5Seq L hBm h2κ (Aplus := Aplus) (Aminus := Aminus) (z₀ := z₀)
  have hu (m : ℤ) : IsUnit (x m) := (analyticSomos5Seq_ne_zero L hAp hAm hBm hκ (hz m)).isUnit
  have hw20 : w 2 = w 0 := hall 1; have hw31 : w 3 = w 1 := hall 2
  by_cases h01 : w 0 = w 1
  · have hlat (k : ℤ) (hk : ℘'[L] (((k + 2 : ℤ) : ℂ) * κ + z₀) = 0) :
        2 * (((k + 2 : ℤ) : ℂ) * κ + z₀) ∈ L.lattice := by
      rw [L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul (hz (k + 2)), div_eq_zero_iff] at hk
      exact (L.weierstrassSigma_eq_zero_iff _).mp
        (neg_eq_zero.mp (hk.resolve_right (pow_ne_zero 4 (sig_ne L (hz (k + 2))))))
    exact h2κ ((show 2 * (((1 + 2 : ℤ) : ℂ) * κ + z₀) - 2 * (((0 + 2 : ℤ) : ℂ) * κ + z₀) =
      2 * κ by push_cast; ring) ▸ L.lattice.sub_mem (hlat 1
      (derivWeierstrassP_eq_zero_of_volterraSub_eq L hAp hAm hBm h2κ hz 1
        (hw31.trans (h01.symm.trans hw20.symm)))) (hlat 0
      (derivWeierstrassP_eq_zero_of_volterraSub_eq L hAp hAm hBm h2κ hz 0 (hw20.trans h01))))
  · have hr1 := volterraSub_recurrence hx_s hu 1; have hr2 := volterraSub_recurrence hx_s hu 2
    change w 2 * w 1 * w 0 = α * w 1 + β at hr1; change w 3 * w 2 * w 1 = α * w 2 + β at hr2
    rw [hw20] at hr1; rw [hw31, hw20] at hr2
    have hw01_α : w 0 * w 1 = -α := add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp
      (by linear_combination hr1 - hr2 : (w 0 * w 1 + α) * (w 0 - w 1) = 0)).resolve_right
      (sub_ne_zero.mpr h01))
    have hJ_val : qrtInvariantJ α β (w 0, w 1) = 6 * (℘[L] κ) ^ 2 - L.g₂ / 2 := by
      have hJ1 := qrtInvariantJ_volterraSub_somos5 hx_s hu 1; rw [sub_self] at hJ1
      exact hJ1.trans (somos5InvariantJ_analyticSomos5Seq L hAp hAm hBm h2κ 0 (fun j ↦ hz (0 + j)))
    have hw0 : w 0 ≠ 0 := (isUnit_volterraSub hu 0).ne_zero
    have hw1 : w 1 ≠ 0 := (isUnit_volterraSub hu 1).ne_zero
    rw [qrtInvariantJ_apply, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
      Ring.inverse_eq_inv] at hJ_val
    dsimp only at hJ_val; dsimp only [α, β] at hJ_val hw01_α; field_simp [hw0, hw1] at hJ_val
    exact base_denom_ne_zero L h2κ (by linear_combination hJ_val / 2 +
      (-(w 0 + w 1) + (6 * (℘[L] κ) ^ 2 - L.g₂ / 2)) * hw01_α)

/-- Linear independence of the scaling shadows, `shadowY4Bar`, and `shadowY5Analytic`. -/
theorem linearIndependent_analyticShadowsBar (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) :
    let x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
    LinearIndependent ℂ ![shadowY1 x, shadowY2 x, shadowY3 x, shadowY4Bar x,
      shadowY5Analytic L Aplus Aminus Bminus κ z₀] := by
  intro x; set α := sigmaAlpha L κ; set β := sigmaBeta L κ
  set y5 := shadowY5Analytic L Aplus Aminus Bminus κ z₀
  have hκ := notMem_lattice_of_two_mul_notMem h2κ
  have hx_s := isSomos5_analyticSomos5Seq L hBm h2κ (Aplus := Aplus) (Aminus := Aminus) (z₀ := z₀)
  have hx_ne : ∀ m : ℤ, x m ≠ 0 := fun m ↦ analyticSomos5Seq_ne_zero L hAp hAm hBm hκ (hz m)
  have hu : ∀ m : ℤ, IsUnit (x m) := fun m ↦ (hx_ne m).isUnit
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_five] at hc
  let S : ℤ → ℂ := fun m ↦ c 0 * shadowY1 x m + c 1 * shadowY2 x m + c 2 * shadowY3 x m +
    c 3 * shadowY4Bar x m + c 4 * y5 m
  have hS : S = 0 := funext fun m ↦ by
    simpa [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc m
  have hc4 : c 4 = 0 := by
    have hL : shadowOpL α β x S 0 = 0 := by rw [hS, shadowOpL_apply]; simp
    dsimp only [S] at hL
    rw [shadowOpL_add, shadowOpL_add, shadowOpL_add, shadowOpL_add, shadowOpL_const_mul,
      shadowOpL_const_mul, shadowOpL_const_mul, shadowOpL_const_mul, shadowOpL_const_mul,
      shadowOpL_shadowY1 α β (fun j ↦ hu (0 + j)), shadowOpL_shadowY2 α β (fun j ↦ hu (0 + j)),
      shadowOpL_shadowY3 α β (fun j ↦ hu (0 + j)), shadowOpL_shadowY4Bar hx_s hu 0,
      shadowOpL_shadowY5Analytic L hAp hAm hBm h2κ hz 0] at hL
    exact (mul_eq_zero.mp (by linear_combination hL : c 4 * -fiveProd x 0 = 0)).resolve_right
      (neg_ne_zero.mpr (fiveProd_ne_zero hx_ne 0))
  obtain ⟨n, hwn⟩ := exists_volterraSub_diff_ne_zero L hAp hAm hBm h2κ hz
  have hc3 : c 3 = 0 := by
    have hV : dualShadowV x (fun m ↦ c 0 * shadowY1 x m + c 1 * shadowY2 x m + c 2 * shadowY3 x m +
        c 3 * shadowY4Bar x m) n = 0 := by
      rw [show (fun m ↦ c 0 * shadowY1 x m + c 1 * shadowY2 x m + c 2 * shadowY3 x m +
          c 3 * shadowY4Bar x m) = S from funext fun m ↦ by simp [S, hc4], hS]
      simp [dualShadowV_apply]
    rw [show ∀ y₁ y₂ : ℤ → ℂ, dualShadowV x (fun m ↦ y₁ m + y₂ m) n =
        dualShadowV x y₁ n + dualShadowV x y₂ n from
          fun y₁ y₂ ↦ by simp only [dualShadowV_apply]; ring,
      show ∀ c₀ : ℂ, ∀ y : ℤ → ℂ, dualShadowV x (fun m ↦ c₀ * y m) n = c₀ * dualShadowV x y n from
        fun c₀ y ↦ by simp only [dualShadowV_apply]; ring,
      dualShadowV_scaling_linear_comb (c 0) (c 1) (c 2) (hu n) (hu (n + 1)),
      dualShadowV_shadowY4Bar (hu n) (hu (n + 1)), zero_add] at hV
    exact (mul_eq_zero.mp hV).resolve_right (mul_ne_zero (isUnit_volterraSub hu n).ne_zero
      (sub_ne_zero.mpr hwn))
  have hc0 : c 0 = 0 := by
    have h0 := congrFun hS 0
    simp only [S, hc3, hc4, zero_mul, add_zero, mul_zero, shadowY1_apply, shadowY2_apply,
      shadowY3_apply, Int.zero_emod, ↓reduceIte, Int.cast_zero, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hx_ne 0)
  have hc2 : c 2 = 0 := by
    have h2 := congrFun hS 2; simp only [S, hc0, hc3, hc4, zero_mul, zero_add, add_zero,
      shadowY1_apply, shadowY2_apply, shadowY3_apply, show (2 : ℤ) % 2 = 0 by decide, ↓reduceIte,
      Int.cast_ofNat, Pi.zero_apply] at h2
    exact (mul_eq_zero.mp (by linear_combination h2 : c 2 * (2 * x 2) = 0)).resolve_right
      (mul_ne_zero two_ne_zero (hx_ne 2))
  have hc1 : c 1 = 0 := by
    have h1 := congrFun hS 1; simp only [S, hc0, hc2, hc3, hc4, zero_mul, zero_add, add_zero,
      shadowY1_apply, shadowY2_apply, shadowY3_apply, show (1 : ℤ) % 2 ≠ 0 by decide, ↓reduceIte,
      Pi.zero_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hx_ne 1)
  intro i; fin_cases i <;> assumption

/-- Lemma 4.1: linear independence of the five explicit analytic Somos-5
shadows `y^{(i)}, y^{(ii)}, y^{(iii)}, y^{(iv)}, y^{(v)}` along any generic orbit. -/
theorem linearIndependent_analyticShadows (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) :
    let x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
    LinearIndependent ℂ ![shadowY1 x, shadowY2 x, shadowY3 x,
      shadowY4Analytic L Aplus Aminus Bminus κ z₀,
      shadowY5Analytic L Aplus Aminus Bminus κ z₀] := by
  intro x; set C := L.weierstrassSigma (2 * κ) / L.weierstrassSigma κ ^ 4
  set ctilde := L.weierstrassZeta κ - L.weierstrassZeta (2 * κ)
  have hC : C ≠ 0 := div_ne_zero (sig_ne L h2κ)
    (pow_ne_zero 4 (sig_ne L (notMem_lattice_of_two_mul_notMem h2κ)))
  rw [Fintype.linearIndependent_iff]; intro c hc
  let d : Fin 5 → ℂ := ![c 0 + c 3 * L.weierstrassZeta z₀, c 1 + c 3 * L.weierstrassZeta z₀,
    c 2 - c 3 * ctilde, c 3 * C⁻¹, c 4]
  have hd0 := Fintype.linearIndependent_iff.mp
    (linearIndependent_analyticShadowsBar L hAp hAm hBm h2κ hz) d (by
    ext m; have hcm := congrFun hc m
    have hy4 := shadowY4Bar_analyticSomos5Seq_eq L hAp hAm hBm h2κ hz m; dsimp only at hy4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d] at hcm ⊢
    rw [hy4]; field_simp [hC]; linear_combination C * hcm)
  have h3 : c 3 = 0 := (mul_eq_zero.mp (hd0 3 : d 3 = 0)).resolve_right (inv_ne_zero hC)
  have h0 : c 0 = 0 := by simpa [d, h3] using hd0 0
  have h1 : c 1 = 0 := by simpa [d, h3] using hd0 1
  have h2 : c 2 = 0 := by simpa [d, h3] using hd0 2
  have h4 : c 4 = 0 := by simpa [d] using hd0 4
  intro i; fin_cases i <;> assumption

/-- Unconditional instantiation of all five analytic shadows and their linear independence on
`baseSomos5Seq` (OEIS A006721). -/
theorem exists_analyticShadows_baseSomos5Seq :
    let x : ℤ → ℂ := fun n ↦ (baseSomos5Seq n : ℂ)
    ∃ (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ),
      Aplus ≠ 0 ∧ Aminus ≠ 0 ∧ Bminus ≠ 0 ∧
      2 * κ ∉ L.lattice ∧ (∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) ∧
      sigmaAlpha L κ = 1 ∧ sigmaBeta L κ = 1 ∧
      (∀ n : ℤ, x n = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n) ∧
      IsLinearizedShadow (1 : ℂ) 1 x (shadowY4Analytic L Aplus Aminus Bminus κ z₀) ∧
      IsLinearizedShadow (1 : ℂ) 1 x (shadowY5Analytic L Aplus Aminus Bminus κ z₀) ∧
      (∀ n : ℤ, dualJ1 (1 : ℂ) 1 0 0 x (shadowY4Analytic L Aplus Aminus Bminus κ z₀) n = 0) ∧
      (∀ n : ℤ, dualJ1 (1 : ℂ) 1 0 0 x (shadowY5Analytic L Aplus Aminus Bminus κ z₀) n = 1) ∧
      LinearIndependent ℂ ![shadowY1 x, shadowY2 x, shadowY3 x,
        shadowY4Analytic L Aplus Aminus Bminus κ z₀,
        shadowY5Analytic L Aplus Aminus Bminus κ z₀] := by
  intro x; obtain ⟨L, Aplus, Aminus, Bminus, κ, z₀, _, _, hAp, hAm, hBm, h2κ, hz, hα, hβ, hall⟩ :=
    exists_analyticSomos5Seq_baseSomos5Seq
  have hxeq : x = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ := funext hall
  have hl4 := isLinearizedShadow_shadowY4Analytic L hAp hAm hBm h2κ hz
  have hl5 := isLinearizedShadow_shadowY5Analytic L hBm h2κ (Aplus := Aplus) (Aminus := Aminus)
    (z₀ := z₀)
  have hJ4 := dualJ1_shadowY4Analytic L hAp hAm hBm h2κ hz
  have hJ5 := dualJ1_shadowY5Analytic L hAp hAm hBm h2κ hz
  have hli := linearIndependent_analyticShadows L hAp hAm hBm h2κ hz
  rw [hα, hβ, ← hxeq] at hl4 hl5 hJ4 hJ5; rw [← hxeq] at hli
  exact ⟨L, Aplus, Aminus, Bminus, κ, z₀, hAp, hAm, hBm, h2κ, hz, hα, hβ, hall, hl4, hl5, hJ4,
    hJ5, hli⟩

/-- QRT tangent / transverse modular bridge. -/
theorem analyticShadows_qrt_tangent_transverse_bridge (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (hz : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) (n : ℤ) :
    let α := sigmaAlpha L κ; let β := sigmaBeta L κ
    let x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
    let y4 := shadowY4Analytic L Aplus Aminus Bminus κ z₀
    let y5 := shadowY5Analytic L Aplus Aminus Bminus κ z₀
    let q4 : Fin 4 → ℂ :=
      ![volterraSub x n, volterraSub x (n + 1), dualShadowV x y4 n, dualShadowV x y4 (n + 1)]
    let q5 : Fin 4 → ℂ :=
      ![volterraSub x n, volterraSub x (n + 1), dualShadowV x y5 n, dualShadowV x y5 (n + 1)]
    dualQRTInvariantJ1 α β 0 0 q4 = 0 ∧
      fderiv ℂ (dualQRTInvariantJ0_2D α β) ![q4 0, q4 1] ![q4 2, q4 3] = 0 ∧
      dualQRTInvariantJ1 α β 0 0 q5 = 1 ∧ dualQRTInvariantJ1 α β 0 0 q5 ≠ 0 ∧
      fderiv ℂ (dualQRTInvariantJ0_2D α β) ![q5 0, q5 1] ![q5 2, q5 3] = 1 := by
  intro α β x y4 y5 q4 q5; have hκ := notMem_lattice_of_two_mul_notMem h2κ
  have hx_ne : ∀ m : ℤ, x m ≠ 0 := fun m ↦ analyticSomos5Seq_ne_zero L hAp hAm hBm hκ (hz m)
  have hu : ∀ m : ℤ, IsUnit (x m) := fun m ↦ (hx_ne m).isUnit
  have hq0 := (isUnit_volterraSub hu n).ne_zero
  have hq1 := (isUnit_volterraSub hu (n + 1)).ne_zero
  have hX4 := (dualQRTInvariant_volterraSub_eq_dualJ α β 0 0 (fun m ↦ inl (x m) + inr (y4 m))
    (fun m ↦ by simpa using hx_ne m) (n + 1)).2
  have hX5 := (dualQRTInvariant_volterraSub_eq_dualJ α β 0 0 (fun m ↦ inl (x m) + inr (y5 m))
    (fun m ↦ by simpa using hx_ne m) (n + 1)).2
  simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
    add_sub_cancel_right] at hX4 hX5
  have hJ4 := hX4.trans (dualJ1_shadowY4Analytic L hAp hAm hBm h2κ hz (n + 1 - 2))
  have hJ5 := hX5.trans (dualJ1_shadowY5Analytic L hAp hAm hBm h2κ hz (n + 1 - 2))
  refine ⟨hJ4, ?_, hJ5, hJ5 ▸ one_ne_zero, ?_⟩
  · dsimp only [q4]; rw [fderiv_dualQRTInvariantJ0_2D_eq_tangent α β hq0 hq1]
    exact (dualQRTInvariantJ1_homogeneous_eq_zero_iff_tangent α β q4).mpr hJ4
  · dsimp only [q5]; rw [fderiv_dualQRTInvariantJ0_2D_eq_tangent α β hq0 hq1]
    have hj := dualQRTInvariantJ1_apply α β 0 0 q5; simp only [zero_mul, add_zero] at hj
    exact hj.symm.trans hJ5

end Papers.arxiv_2409_00406

end
