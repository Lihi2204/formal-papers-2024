module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2411_13508.BifurcationThree
public import Papers.arxiv_2411_13508.BifurcationTwo
public import Papers.arxiv_2411_13508.NonDegeneracy

/-!
# Kawahara Equation: Main Wilton Ripple Existence Theorems

Unified presentation of **Theorem 1** (`K = 2`, `K = 3`, `K ≥ 4`) and **Lemma 1** (`K ≥ 4`) from
Ryan P. Creedon, *Existence of All Wilton Ripples of the Kawahara Equation* (`arXiv:2411.13508v2`),
combining the real-analytic branches `uK2`/`cK2`, `uK3`/`cK3`, and `uKHigh`/`cKHigh` with the
$H^\infty_{\mathrm{per,even}}$ bootstrap (`urLift`), branch distinctness, non-constant bimodal
Fourier structure, classical traveling-wave ODE (`\eqref{kEqn_final}`), and unrescaled fifth-order
Kawahara PDE (`\eqref{kEqn1}`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_13508.ur_analytic_and_smooth`: real-analyticity, orthogonality, and
  $H^\infty_{\mathrm{per,even}}$ regularity of `ur K hK` on `auxOpen K hK`.
- `Papers.arxiv_2411_13508.k2_branches_distinct`, `Papers.arxiv_2411_13508.k2_wilton_ripples`:
  two distinct real-analytic Wilton ripple branches when `K = 2` (`\beta = 1/5`).
- `Papers.arxiv_2411_13508.k3_branches_distinct`, `Papers.arxiv_2411_13508.k3_wilton_ripples`:
  three distinct real-analytic Wilton ripple branches when `K = 3` (`\beta = 1/10`) with exact root
  ordering and interval enclosures.
- `Papers.arxiv_2411_13508.kHigh_wilton_ripples`: unique real-analytic Wilton ripple branch when
  `K ≥ 4` (`\beta = 1 / (1 + K^2)`) with `\tilde{b}(a) = \mathcal{O}(a^{K-3})` and
  `\tilde{b}(a) \not\equiv 0`.
- `Papers.arxiv_2411_13508.wilton_ripples_solve_kawaharaPDE`,
  `Papers.arxiv_2411_13508.wilton_ripples_nonconstant_kawaharaPDE`: smooth spatially non-constant
  `(2π / κ)`-periodic traveling-wave solutions of the unrescaled fifth-order Kawahara PDE.
- `Papers.arxiv_2411_13508.kawahara_wilton_ripples_exist`: unified existence theorem across all
  `K ≥ 2`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`):
- Section 1, Theorem 1 (lines 167--211) and `\eqref{kEqn1}`--`\eqref{kEqn_final}`:
  `Papers.arxiv_2411_13508.k2_wilton_ripples`, `Papers.arxiv_2411_13508.k3_wilton_ripples`,
  `Papers.arxiv_2411_13508.kHigh_wilton_ripples`,
  `Papers.arxiv_2411_13508.wilton_ripples_solve_kawaharaPDE`,
  `Papers.arxiv_2411_13508.wilton_ripples_nonconstant_kawaharaPDE`,
  `Papers.arxiv_2411_13508.kawahara_wilton_ripples_exist`.
- Section 2.2--2.3 regularity of `u_r`: `Papers.arxiv_2411_13508.ur_analytic_and_smooth`.
- Section 2.3.3, Lemma 1 (line 568): included in `Papers.arxiv_2411_13508.kHigh_wilton_ripples`
  and `Papers.arxiv_2411_13508.kawahara_wilton_ripples_exist`.

## Formalization Notes

None affecting Theorem 1 or Lemma 1; the three printed-formula discrepancies in Section 2.3.1--2.3.2
are documented with compiling counterexamples in `Papers/arxiv_2411_13508/BifurcationTwo.lean`,
`Papers/arxiv_2411_13508/BifurcationThree.lean`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff Real

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosMain : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourMain : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

private lemma toRealContinuousMap_wilton {K : ℕ} (hK : 2 ≤ K) (a b cr x : ℝ) :
    EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num)
      (a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
        ur K hK (a, b, cr)) x =
      a * Real.cos x + b * Real.cos ((K : ℝ) * x) +
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (ur K hK (a, b, cr)) x := by
  simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    EvenCircleSobolev.toRealContinuousMap_cosMode, Nat.cast_one, one_mul]

private lemma classicalODE_and_periodic_even_of_kawaharaOp_eq_zero (K : ℕ) (c : ℝ)
    {u : EvenCircleSobolev 4} (hkop : kawaharaOp K (c, u) = 0)
    (v : EvenCircleSobolev 6) (hv : EvenCircleSobolev.inclusion (by norm_num) v = u) :
    let U : ℝ → ℝ :=
      fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x
    (Function.Periodic U (2 * π)) ∧ (∀ x : ℝ, U (-x) = U x) ∧
      ∀ x : ℝ, c * U x + iteratedDeriv 2 U x + betaParam K * iteratedDeriv 4 U x + U x ^ 2 = 0 := by
  intro U
  have hU_eq : U =
      fun x : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) v x := by
    ext x; simp only [U, ← hv, EvenCircleSobolev.toRealContinuousMap_inclusion]
  have hv_kop : kawaharaOp K (c, EvenCircleSobolev.inclusion (by norm_num) v) = 0 := by
    rwa [hv]
  refine ⟨EvenCircleSobolev.periodic_toRealContinuousMap (2 * π) (by norm_num) u,
    fun x ↦ EvenCircleSobolev.toRealContinuousMap_neg_coe (2 * π) (by norm_num) u x, ?_⟩
  simpa only [hU_eq] using (classicalODE_iff_kawaharaOp K c v).mp hv_kop

private lemma exists_ne_of_cosCoeff_pos_ne_zero {k : ℕ} (hk : 1 ≤ k) {u : EvenCircleSobolev 4}
    (hc : EvenCircleSobolev.cosCoeffCLM 4 k u ≠ 0) :
    ∃ x₁ x₂ : ℝ,
      EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x₁ ≠
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x₂ := by
  by_contra hconst
  push Not at hconst
  let c₀ : ℝ := EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u (0 : ℝ)
  have hu_eq : u = c₀ • EvenCircleSobolev.cosMode 4 0 := by
    refine EvenCircleSobolev.toRealContinuousMap_injective (2 * π) (by norm_num) ?_
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      EvenCircleSobolev.toRealContinuousMap_cosMode, Nat.cast_zero, zero_mul, Real.cos_zero,
      mul_one]
    exact hconst x 0
  apply hc
  rw [hu_eq, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : k ≠ 0)), mul_zero]

/-- Auxiliary remainder `ur K hK` is real-analytic in `(a, b, c_r)` into `EvenCircleSobolev 4`
and every higher Sobolev space `EvenCircleSobolev (4 + 2 * n)` on the fixed open neighborhood
`auxOpen K hK`, lies in `nullCompl K`, admits $C^\infty$ $2\pi$-periodic even spatial
representatives, and satisfies `ur K hK =O[𝓝 0] (fun p ↦ ‖p‖ ^ 2)`. -/
theorem ur_analytic_and_smooth (K : ℕ) (hK : 2 ≤ K) :
    IsOpen (auxOpen K hK) ∧ ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ auxOpen K hK ∧
      AnalyticOnNhd ℝ (ur K hK) (auxOpen K hK) ∧
      (∀ p : ℝ × ℝ × ℝ, ur K hK p ∈ nullCompl K) ∧
      (∀ n : ℕ, AnalyticOnNhd ℝ (urLift K hK n) (auxOpen K hK) ∧
        ∀ p ∈ auxOpen K hK,
          EvenCircleSobolev.inclusion (by linarith : 4 ≤ 4 + 2 * (n : ℝ)) (urLift K hK n p) =
            ur K hK p) ∧
      (∀ p ∈ auxOpen K hK,
        ContDiff ℝ ∞ fun x : ℝ ↦
          EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (ur K hK p) x) ∧
      ur K hK =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 2) :=
  ⟨isOpen_auxOpen K hK, zero_mem_auxOpen K hK, analyticOnNhd_ur K hK,
    fun p ↦ (mem_nullCompl_iff_cosCoeff hK _).mpr
      ⟨cosCoeffCLM_ur_one K hK p, cosCoeffCLM_ur_K K hK p⟩,
    fun n ↦ ⟨analyticOnNhd_urLift K hK n, fun _ hp ↦ inclusion_urLift_eq_ur K hK n hp⟩,
    fun _ hp ↦ contDiff_toRealContinuousMap_ur K hK hp, isBigO_ur_sq K hK⟩

/-- For all sufficiently small `a ≠ 0`, the two `K = 2` Wilton ripple branches (`uK2 true` and
`uK2 false`, with speeds `cK2 true` and `cK2 false`) are distinct. -/
theorem k2_branches_distinct :
    ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), uK2 true a ≠ uK2 false a ∧ cK2 true a ≠ cK2 false a := by
  have ht_b : ContinuousAt (k2BranchB true) 0 := (k2Branch_analyticAt true).1.continuousAt
  have hf_b : ContinuousAt (k2BranchB false) 0 := (k2Branch_analyticAt false).1.continuousAt
  have ht_c : ContinuousAt (k2BranchCr true) 0 := (k2Branch_analyticAt true).2.continuousAt
  have hf_c : ContinuousAt (k2BranchCr false) 0 := (k2Branch_analyticAt false).2.continuousAt
  have hpos_b : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < k2BranchB true a :=
    ht_b.tendsto.eventually (isOpen_Ioi.mem_nhds (by simp [(k2Branch_zero true).1]))
  have hneg_b : ∀ᶠ a in 𝓝 (0 : ℝ), k2BranchB false a < 0 :=
    hf_b.tendsto.eventually (isOpen_Iio.mem_nhds (by simp [(k2Branch_zero false).1]))
  have hpos_c : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < k2BranchCr true a :=
    ht_c.tendsto.eventually (isOpen_Ioi.mem_nhds (by simp [(k2Branch_zero true).2]))
  have hneg_c : ∀ᶠ a in 𝓝 (0 : ℝ), k2BranchCr false a < 0 :=
    hf_c.tendsto.eventually (isOpen_Iio.mem_nhds (by simp [(k2Branch_zero false).2]))
  filter_upwards [self_mem_nhdsWithin, hpos_b.filter_mono nhdsWithin_le_nhds,
    hneg_b.filter_mono nhdsWithin_le_nhds, hpos_c.filter_mono nhdsWithin_le_nhds,
    hneg_c.filter_mono nhdsWithin_le_nhds] with a ha0 hpb hnb hpc hnc
  have hsqrt : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨fun hu ↦ ?_, fun hc ↦ ?_⟩
  · have hcoeff := congrArg (EvenCircleSobolev.cosCoeffCLM 4 2) hu
    have heq (plus : Bool) : EvenCircleSobolev.cosCoeffCLM 4 2 (uK2 plus a) =
        a / √2 * k2BranchB plus a := by
      rw [uK2_def]
      simp only [map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
        show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
        cosCoeffCLM_ur_K 2 (le_refl 2)]
    rw [heq true, heq false] at hcoeff
    have hbc := mul_left_cancel₀ (div_ne_zero ha0 hsqrt) hcoeff
    linarith
  · rw [cK2_def, cK2_def] at hc
    have hmul : a / √2 * k2BranchCr true a = a / √2 * k2BranchCr false a := by linarith
    have hcc := mul_left_cancel₀ (div_ne_zero ha0 hsqrt) hmul
    linarith

/-- Existence, local uniqueness, and regularity of the two distinct real-analytic $1 : 2$ Wilton
ripple branches `(cK2 true, uK2 true)` and `(cK2 false, uK2 false)` at $\beta = 1 / 5$. -/
theorem k2_wilton_ripples :
    betaParam 2 = 1 / 5 ∧
      (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), uK2 true a ≠ uK2 false a ∧ cK2 true a ≠ cK2 false a) ∧
      ∀ plus : Bool,
        AnalyticAt ℝ (k2BranchB plus) 0 ∧ AnalyticAt ℝ (k2BranchCr plus) 0 ∧
          k2BranchB plus 0 = (if plus then 1 else -1) ∧
          k2BranchCr plus 0 = (if plus then 1 else -1) ∧
          (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
            EvenCircleSobolev.cosCoeffCLM 4 1 (uK2 plus a) = a ∧
              EvenCircleSobolev.cosCoeffCLM 4 2 (uK2 plus a) ≠ 0) ∧
          (∀ a : ℝ, cK2 plus a = 4 / 5 - (a / √2) * k2BranchCr plus a) ∧
          (∀ a x : ℝ,
            EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK2 plus a) x =
              a * (Real.cos x + (1 / √2) * k2BranchB plus a * Real.cos (2 * x)) +
                EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num)
                  (ur 2 (le_refl 2)
                    (a, (a / √2) * k2BranchB plus a, -(a / √2) * k2BranchCr plus a)) x) ∧
          (∀ᶠ q : ℝ × ℝ × ℝ in
              𝓝 (0, if plus then (1 : ℝ) else -1, if plus then (1 : ℝ) else -1),
            tildeTildeBK2 q = 0 ↔ k2BranchB plus q.1 = q.2.1 ∧ k2BranchCr plus q.1 = q.2.2) ∧
          ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
            let U : ℝ → ℝ :=
              fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK2 plus a) x
            kawaharaOp 2 (cK2 plus a, uK2 plus a) = 0 ∧
              ContDiff ℝ ∞ U ∧ Function.Periodic U (2 * π) ∧ (∀ x : ℝ, U (-x) = U x) ∧
              (∀ x : ℝ,
                cK2 plus a * U x + iteratedDeriv 2 U x + (1 / 5 : ℝ) * iteratedDeriv 4 U x +
                  U x ^ 2 = 0) := by
  have hbeta : betaParam 2 = 1 / 5 := by rw [betaParam_def]; norm_num
  refine ⟨hbeta, k2_branches_distinct, fun plus ↦ ?_⟩
  refine ⟨(k2Branch_analyticAt plus).1, (k2Branch_analyticAt plus).2,
    (k2Branch_zero plus).1, (k2Branch_zero plus).2, k2Branch_cosCoeff_ne_zero plus, cK2_def plus,
    fun a x ↦ ?_, k2Branch_local_unique plus, ?_⟩
  · rw [uK2_def, toRealContinuousMap_wilton (le_refl 2)]
    norm_num; ring
  · filter_upwards [k2Branch_solves_kawaharaOp plus] with a ⟨hkop, hcd, v, hv⟩
    obtain ⟨hper, heven, hode⟩ :=
      classicalODE_and_periodic_even_of_kawaharaOp_eq_zero 2 (cK2 plus a) hkop v hv
    refine ⟨hkop, hcd, hper, heven, fun x ↦ ?_⟩
    simpa only [hbeta] using hode x

/-- For distinct branch indices `σ ≠ τ` and sufficiently small `a ≠ 0`, the three `K = 3` Wilton
ripple branches `uK3 σ a` and speeds `cK3 σ a` are pairwise distinct. -/
theorem k3_branches_distinct (σ τ : Fin 3) (hστ : σ ≠ τ) :
    ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), uK3 σ a ≠ uK3 τ a ∧ cK3 σ a ≠ cK3 τ a := by
  have hcr_anti : StrictAnti k3Cr0 := by
    have h01 : k3Cr0 1 < k3Cr0 0 := by
      have h0 := (k3Cr0_bounds 0).1; have h1 := (k3Cr0_bounds 1).2; linarith
    have h12 : k3Cr0 2 < k3Cr0 1 := by
      have h1 := (k3Cr0_bounds 1).1; have h2 := (k3Cr0_bounds 2).2; linarith
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; linarith
  have hne_b0 : k3Root σ ≠ k3Root τ := k3Root_strictMono.injective.ne hστ
  have hne_c0 : k3Cr0 σ ≠ k3Cr0 τ := hcr_anti.injective.ne hστ
  have hdiff_b : ContinuousAt (fun a ↦ k3BranchB σ a - k3BranchB τ a) 0 :=
    (k3Branch_analyticAt σ).1.continuousAt.sub (k3Branch_analyticAt τ).1.continuousAt
  have hdiff_c : ContinuousAt (fun a ↦ k3BranchCr σ a - k3BranchCr τ a) 0 :=
    (k3Branch_analyticAt σ).2.continuousAt.sub (k3Branch_analyticAt τ).2.continuousAt
  have hne_b : ∀ᶠ a in 𝓝 (0 : ℝ), k3BranchB σ a - k3BranchB τ a ≠ 0 :=
    hdiff_b.tendsto.eventually (isOpen_ne.mem_nhds (by
      rw [(k3Branch_zero σ).1, (k3Branch_zero τ).1]; exact sub_ne_zero.mpr hne_b0))
  have hne_c : ∀ᶠ a in 𝓝 (0 : ℝ), k3BranchCr σ a - k3BranchCr τ a ≠ 0 :=
    hdiff_c.tendsto.eventually (isOpen_ne.mem_nhds (by
      rw [(k3Branch_zero σ).2, (k3Branch_zero τ).2]; exact sub_ne_zero.mpr hne_c0))
  filter_upwards [self_mem_nhdsWithin, hne_b.filter_mono nhdsWithin_le_nhds,
    hne_c.filter_mono nhdsWithin_le_nhds] with a ha0 hba hca
  refine ⟨fun hu ↦ ?_, fun hc ↦ ?_⟩
  · have hcoeff := congrArg (EvenCircleSobolev.cosCoeffCLM 4 3) hu
    have heq (i : Fin 3) : EvenCircleSobolev.cosCoeffCLM 4 3 (uK3 i a) = a * k3BranchB i a := by
      rw [uK3_def]
      simp only [map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
        show (3 : ℕ) ≠ 1 by norm_num, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
        cosCoeffCLM_ur_K 3 (by norm_num)]
    rw [heq σ, heq τ] at hcoeff
    exact hba (sub_eq_zero.mpr (mul_left_cancel₀ ha0 hcoeff))
  · rw [cK3_def, cK3_def] at hc
    have hmul : a ^ 2 * k3BranchCr σ a = a ^ 2 * k3BranchCr τ a := by linarith
    exact hca (sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero 2 ha0) hmul))

/-- Existence, ordering, interval enclosures, local uniqueness, and regularity of the three
distinct real-analytic $1 : 3$ Wilton ripple branches `(cK3 σ, uK3 σ)` (`σ : Fin 3`) at
$\beta = 1 / 10$. -/
theorem k3_wilton_ripples :
    betaParam 3 = 1 / 10 ∧
      StrictMono k3Root ∧
      (∀ σ τ : Fin 3, σ ≠ τ →
        ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), uK3 σ a ≠ uK3 τ a ∧ cK3 σ a ≠ cK3 τ a) ∧
      ∀ σ : Fin 3,
        AnalyticAt ℝ (k3BranchB σ) 0 ∧ AnalyticAt ℝ (k3BranchCr σ) 0 ∧
          k3BranchB σ 0 = k3Root σ ∧ k3BranchCr σ 0 = k3Cr0 σ ∧
          trueK3Cubic (k3Root σ) = 0 ∧
          (match σ with
          | 0 => k3Root 0 ∈ Set.Ioo (-(178374 / 100000 : ℝ)) (-(178373 / 100000 : ℝ)) ∧
              k3Cr0 0 ∈ Set.Ioo (427860 / 100000 : ℝ) (427866 / 100000 : ℝ)
          | 1 => k3Root 1 ∈ Set.Ioo (-(54489 / 100000 : ℝ)) (-(54488 / 100000 : ℝ)) ∧
              k3Cr0 1 ∈ Set.Ioo (148287 / 100000 : ℝ) (148292 / 100000 : ℝ)
          | 2 => k3Root 2 ∈ Set.Ioo (59467 / 100000 : ℝ) (59468 / 100000 : ℝ) ∧
              k3Cr0 2 ∈ Set.Ioo (37393 / 100000 : ℝ) (37398 / 100000 : ℝ)) ∧
          (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
            EvenCircleSobolev.cosCoeffCLM 4 1 (uK3 σ a) = a ∧
              EvenCircleSobolev.cosCoeffCLM 4 3 (uK3 σ a) ≠ 0) ∧
          (∀ a : ℝ, cK3 σ a = 9 / 10 + a ^ 2 * k3BranchCr σ a) ∧
          (∀ a x : ℝ,
            EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK3 σ a) x =
              a * (Real.cos x + k3BranchB σ a * Real.cos (3 * x)) +
                EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num)
                  (ur 3 (by norm_num) (a, a * k3BranchB σ a, a ^ 2 * k3BranchCr σ a)) x) ∧
          (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, k3Root σ, k3Cr0 σ),
            tildeTildeBK3 q = 0 ↔ k3BranchB σ q.1 = q.2.1 ∧ k3BranchCr σ q.1 = q.2.2) ∧
          ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
            let U : ℝ → ℝ :=
              fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK3 σ a) x
            kawaharaOp 3 (cK3 σ a, uK3 σ a) = 0 ∧
              ContDiff ℝ ∞ U ∧ Function.Periodic U (2 * π) ∧ (∀ x : ℝ, U (-x) = U x) ∧
              (∀ x : ℝ,
                cK3 σ a * U x + iteratedDeriv 2 U x + (1 / 10 : ℝ) * iteratedDeriv 4 U x +
                  U x ^ 2 = 0) := by
  have hbeta : betaParam 3 = 1 / 10 := by rw [betaParam_def]; norm_num
  refine ⟨hbeta, k3Root_strictMono, k3_branches_distinct, fun σ ↦ ?_⟩
  refine ⟨(k3Branch_analyticAt σ).1, (k3Branch_analyticAt σ).2,
    (k3Branch_zero σ).1, (k3Branch_zero σ).2, trueK3Cubic_k3Root σ, ?_,
    k3Branch_cosCoeff_ne_zero σ, cK3_def σ, fun a x ↦ ?_, k3Branch_local_unique σ, ?_⟩
  · fin_cases σ
    · exact ⟨k3Root_bounds 0, k3Cr0_bounds 0⟩
    · exact ⟨k3Root_bounds 1, k3Cr0_bounds 1⟩
    · exact ⟨k3Root_bounds 2, k3Cr0_bounds 2⟩
  · rw [uK3_def, toRealContinuousMap_wilton (by norm_num)]
    norm_num; ring
  · filter_upwards [k3Branch_solves_kawaharaOp σ] with a ⟨hkop, hcd, v, hv⟩
    obtain ⟨hper, heven, hode⟩ :=
      classicalODE_and_periodic_even_of_kawaharaOp_eq_zero 3 (cK3 σ a) hkop v hv
    refine ⟨hkop, hcd, hper, heven, fun x ↦ ?_⟩
    simpa only [hbeta] using hode x

/-- Existence, local uniqueness, smoothness, and non-degeneracy of the unique real-analytic
$1 : K$ Wilton ripple branch `(cKHigh K hK, uKHigh K hK)` for `4 ≤ K` at
$\beta = 1 / (1 + K^2)$, satisfying $\tilde{b}(a) = \mathcal{O}(a^{K-3})$, nonzero $(K - 3)$-th
derivative at $0$, and nonvanishing $K$-th cosine Fourier mode on a punctured neighborhood of
$0$. -/
theorem kHigh_wilton_ripples {K : ℕ} (hK : 4 ≤ K) :
    betaParam K = 1 / (1 + (K : ℝ) ^ 2) ∧
      AnalyticAt ℝ (kHighBranchB K hK) 0 ∧ AnalyticAt ℝ (kHighBranchCr K hK) 0 ∧
      kHighBranchB K hK 0 = 0 ∧
      kHighBranchCr K hK 0 =
        ((K : ℝ) ^ 2 + 1) * (5 * (K : ℝ) ^ 2 - 24) /
          (6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4)) ∧
      kHighBranchB K hK =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ (K - 3)) ∧
      iteratedDeriv (K - 3) (kHighBranchB K hK) 0 ≠ 0 ∧
      (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), kHighBranchB K hK a ≠ 0) ∧
      (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
        EvenCircleSobolev.cosCoeffCLM 4 1 (uKHigh K hK a) = a ∧
          EvenCircleSobolev.cosCoeffCLM 4 K (uKHigh K hK a) ≠ 0) ∧
      (∀ a : ℝ, cKHigh K hK a =
        (K : ℝ) ^ 2 / ((K : ℝ) ^ 2 + 1) + a ^ 2 * kHighBranchCr K hK a) ∧
      (∀ a x : ℝ,
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uKHigh K hK a) x =
          a * (Real.cos x + kHighBranchB K hK a * Real.cos ((K : ℝ) * x)) +
            EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num)
              (ur K (by omega)
                (a, a * kHighBranchB K hK a, a ^ 2 * kHighBranchCr K hK a)) x) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, 0, -v300 K),
        tildeTildeBK K hK q = 0 ↔ kHighBranchB K hK q.1 = q.2.1 ∧ kHighBranchCr K hK q.1 = q.2.2) ∧
      ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
        let U : ℝ → ℝ :=
          fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uKHigh K hK a) x
        kawaharaOp K (cKHigh K hK a, uKHigh K hK a) = 0 ∧
          ContDiff ℝ ∞ U ∧ Function.Periodic U (2 * π) ∧ (∀ x : ℝ, U (-x) = U x) ∧
          (∀ x : ℝ,
            cKHigh K hK a * U x + iteratedDeriv 2 U x +
              betaParam K * iteratedDeriv 4 U x + U x ^ 2 = 0) := by
  have hc0 : kHighBranchCr K hK 0 =
      ((K : ℝ) ^ 2 + 1) * (5 * (K : ℝ) ^ 2 - 24) / (6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4)) := by
    rw [(kHighBranch_zero hK).2, neg_v300_eq]
  have hlem := kHighBranch_isBigO_and_ne_zero hK
  have hmodes : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
      EvenCircleSobolev.cosCoeffCLM 4 1 (uKHigh K hK a) = a ∧
        EvenCircleSobolev.cosCoeffCLM 4 K (uKHigh K hK a) ≠ 0 :=
    (kHighBranch_cosCoeff_K_ne_zero hK).mono fun a ha ↦ ⟨cosCoeffCLM_one_uKHigh hK a, ha⟩
  refine ⟨betaParam_def K, (kHighBranch_analyticAt hK).1, (kHighBranch_analyticAt hK).2,
    (kHighBranch_zero hK).1, hc0, hlem.1, hlem.2.1, hlem.2.2, hmodes,
    fun a ↦ ?_, fun a x ↦ ?_, kHighBranch_local_unique hK, ?_⟩
  · rw [cKHigh_def, baseSpeed_eq, add_comm 1]
  · rw [uKHigh_def, toRealContinuousMap_wilton (by omega)]
    ring
  · filter_upwards [kHighBranch_solves_kawaharaOp hK] with a ⟨hkop, hcd, v, hv⟩
    obtain ⟨hper, heven, hode⟩ :=
      classicalODE_and_periodic_even_of_kawaharaOp_eq_zero K (cKHigh K hK a) hkop v hv
    exact ⟨hkop, hcd, hper, heven, hode⟩

/-- Any `EvenCircleSobolev 4` solution `(c_wave, u)` of `kawaharaOp K (c_wave, u) = 0` yields a
`(2 * π / κ)`-periodic, $C^\infty$ traveling-wave solution
`W(x, t) = (α * κ ^ 2 / σ) * U(κ * (x - α * κ ^ 2 * c_wave * t))` of the unrescaled fifth-order
Kawahara PDE `W_t = α W_{xxx} + β W_{5x} + σ (W^2)_x` whenever `κ ^ 2 * β / α = betaParam K`. -/
theorem wilton_ripples_solve_kawaharaPDE {K : ℕ} {α β σ κ c_wave : ℝ}
    (hα : α ≠ 0) (hσ : σ ≠ 0) (hκ : κ ≠ 0) (hβ : κ ^ 2 * β / α = betaParam K)
    {u : EvenCircleSobolev 4} (hkop : kawaharaOp K (c_wave, u) = 0) :
    let U : ℝ → ℝ := fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x
    let W : ℝ → ℝ → ℝ := fun x t ↦ (α * κ ^ 2 / σ) * U (κ * (x - (α * κ ^ 2 * c_wave) * t))
    ContDiff ℝ ∞ U ∧
      (∀ x t : ℝ, W (x + 2 * π / κ) t = W x t) ∧
      (∀ x : ℝ, W (-x) 0 = W x 0) ∧
      ∀ x t : ℝ,
        deriv (fun s ↦ W x s) t =
          α * iteratedDeriv 3 (fun y ↦ W y t) x +
            β * iteratedDeriv 5 (fun y ↦ W y t) x +
            σ * deriv (fun y ↦ W y t ^ 2) x := by
  intro U W
  obtain ⟨v₀, hv₀⟩ := exists_evenCircleSobolev_of_kawaharaOp_eq_zero K hkop 1
  let v : EvenCircleSobolev 6 := EvenCircleSobolev.inclusion (by norm_num) v₀
  have hv : EvenCircleSobolev.inclusion (by norm_num : (4 : ℝ) ≤ 6) v = u :=
    EvenCircleSobolev.ext_realCoeff fun n ↦ by
      simpa [v] using congrArg (fun x : EvenCircleSobolev 4 ↦ x.realCoeff n) hv₀
  have hv_kop : kawaharaOp K (α * κ ^ 2 * c_wave / (α * κ ^ 2),
      EvenCircleSobolev.inclusion (by norm_num) v) = 0 := by
    have hc : α * κ ^ 2 * c_wave / (α * κ ^ 2) = c_wave := by field_simp [hα, hκ]
    rwa [hc, hv]
  have hpde := travelingWave_solves_kawaharaPDE hα hσ hκ hβ hv_kop
  dsimp only at hpde
  have hW_pt (x t : ℝ) : (α * κ ^ 2 / σ) *
      EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) v
        (κ * (x - (α * κ ^ 2 * c_wave) * t)) = W x t := by
    simp only [W, U, ← hv, EvenCircleSobolev.toRealContinuousMap_inclusion]
  refine ⟨contDiff_toRealContinuousMap_of_kawaharaOp_eq_zero K hkop, ?_⟩
  rcases hpde with ⟨h1, h2, h3⟩
  refine ⟨fun x t ↦ ?_, fun x ↦ ?_, fun x t ↦ ?_⟩
  · simpa only [hW_pt] using h1 x t
  · simpa only [hW_pt] using h2 x
  · have ht : (fun s : ℝ ↦ (α * κ ^ 2 / σ) *
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) v
          ((κ * (x - (α * κ ^ 2 * c_wave) * s) : ℝ) : AddCircle (2 * π))) =
        fun s : ℝ ↦ W x s :=
      funext fun s ↦ hW_pt x s
    have hx : (fun y : ℝ ↦ (α * κ ^ 2 / σ) *
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) v
          ((κ * (y - (α * κ ^ 2 * c_wave) * t) : ℝ) : AddCircle (2 * π))) =
        fun y : ℝ ↦ W y t :=
      funext fun y ↦ hW_pt y t
    have hx2 : (fun y : ℝ ↦ ((α * κ ^ 2 / σ) *
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) v
          ((κ * (y - (α * κ ^ 2 * c_wave) * t) : ℝ) : AddCircle (2 * π))) ^ 2) =
        fun y : ℝ ↦ W y t ^ 2 :=
      funext fun y ↦ by rw [hW_pt y t]
    simpa only [ht, hx, hx2] using h3 x t

private lemma nonconstant_pde_of_branch {K : ℕ} {α β σ κ c_wave : ℝ}
    (hα : α ≠ 0) (hσ : σ ≠ 0) (hκ : κ ≠ 0) (hβ : κ ^ 2 * β / α = betaParam K)
    {u : EvenCircleSobolev 4} (hkop : kawaharaOp K (c_wave, u) = 0)
    (hc1 : EvenCircleSobolev.cosCoeffCLM 4 1 u ≠ 0) :
    let U : ℝ → ℝ := fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x
    let W : ℝ → ℝ → ℝ := fun x t ↦ (α * κ ^ 2 / σ) * U (κ * (x - (α * κ ^ 2 * c_wave) * t))
    ContDiff ℝ ∞ U ∧
      (∀ x t : ℝ, W (x + 2 * π / κ) t = W x t) ∧
      (∀ x : ℝ, W (-x) 0 = W x 0) ∧
      (∀ t : ℝ, ∃ x₁ x₂ : ℝ, W x₁ t ≠ W x₂ t) ∧
      ∀ x t : ℝ,
        deriv (fun s ↦ W x s) t =
          α * iteratedDeriv 3 (fun y ↦ W y t) x +
            β * iteratedDeriv 5 (fun y ↦ W y t) x +
            σ * deriv (fun y ↦ W y t ^ 2) x := by
  intro U W
  obtain ⟨hcd, hper, heven, hpde⟩ := wilton_ripples_solve_kawaharaPDE hα hσ hκ hβ hkop
  refine ⟨hcd, hper, heven, fun t ↦ ?_, hpde⟩
  obtain ⟨y₁, y₂, hy⟩ := exists_ne_of_cosCoeff_pos_ne_zero (le_refl 1) hc1
  have hamp : α * κ ^ 2 / σ ≠ 0 := div_ne_zero (mul_ne_zero hα (pow_ne_zero 2 hκ)) hσ
  refine ⟨y₁ / κ + (α * κ ^ 2 * c_wave) * t, y₂ / κ + (α * κ ^ 2 * c_wave) * t, ?_⟩
  have hx₁ : κ * (y₁ / κ + (α * κ ^ 2 * c_wave) * t - (α * κ ^ 2 * c_wave) * t) = y₁ := by
    field_simp [hκ]; ring
  have hx₂ : κ * (y₂ / κ + (α * κ ^ 2 * c_wave) * t - (α * κ ^ 2 * c_wave) * t) = y₂ := by
    field_simp [hκ]; ring
  dsimp only [W, U]
  rw [hx₁, hx₂]
  exact fun hmul ↦ hy (mul_left_cancel₀ hamp hmul)

/-- For every `K ≥ 2` and nonzero physical parameters `α, β, σ, κ` satisfying the resonant
dispersion relation `κ ^ 2 * β / α = betaParam K` (equivalently `β = α / (κ ^ 2 * (1 + K ^ 2))`,
which automatically satisfies `β ≠ 0`), the constructed Wilton ripple branches produce smooth,
`(2 * π / κ)`-periodic, spatially non-constant traveling-wave solutions of the unrescaled
fifth-order Kawahara PDE `W_t = α W_{xxx} + β W_{5x} + σ (W^2)_x` with both resonant Fourier modes
`1` and `K` nonzero for all sufficiently small `a ≠ 0`. -/
theorem wilton_ripples_nonconstant_kawaharaPDE {K : ℕ} (hK : 2 ≤ K) {α β σ κ : ℝ}
    (hα : α ≠ 0) (hσ : σ ≠ 0) (hκ : κ ≠ 0) (hβ : κ ^ 2 * β / α = betaParam K) :
    β ≠ 0 ∧
      ∃ (c_fam : ℝ → ℝ) (u_fam : ℝ → EvenCircleSobolev 4),
        AnalyticAt ℝ c_fam 0 ∧
        ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
          EvenCircleSobolev.cosCoeffCLM 4 1 (u_fam a) = a ∧
          EvenCircleSobolev.cosCoeffCLM 4 K (u_fam a) ≠ 0 ∧
          let U : ℝ → ℝ :=
            fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (u_fam a) x
          let W : ℝ → ℝ → ℝ :=
            fun x t ↦ (α * κ ^ 2 / σ) * U (κ * (x - (α * κ ^ 2 * c_fam a) * t))
          ContDiff ℝ ∞ U ∧
            (∀ x t : ℝ, W (x + 2 * π / κ) t = W x t) ∧
            (∀ x : ℝ, W (-x) 0 = W x 0) ∧
            (∀ t : ℝ, ∃ x₁ x₂ : ℝ, W x₁ t ≠ W x₂ t) ∧
            ∀ x t : ℝ,
              deriv (fun s ↦ W x s) t =
                α * iteratedDeriv 3 (fun y ↦ W y t) x +
                  β * iteratedDeriv 5 (fun y ↦ W y t) x +
                  σ * deriv (fun y ↦ W y t ^ 2) x := by
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hpos : 0 < betaParam K := betaParam_pos K
    rw [← hβ, h0, mul_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hβ_ne, ?_⟩
  rcases eq_or_lt_of_le hK with rfl | hK3
  · refine ⟨cK2 true, uK2 true, ?_, ?_⟩
    · have han := (k2Branch_analyticAt true).2
      have hfun : cK2 true = fun a : ℝ ↦ (4 / 5 : ℝ) - (a / √2) * k2BranchCr true a :=
        funext (cK2_def true)
      rw [hfun]
      exact analyticAt_const.sub (analyticAt_id.div_const.mul han)
    · filter_upwards [self_mem_nhdsWithin, k2Branch_cosCoeff_ne_zero true,
        (k2Branch_solves_kawaharaOp true).filter_mono nhdsWithin_le_nhds]
        with a ha0 ⟨hc1, hc2⟩ ⟨hkop, _, _⟩
      exact ⟨hc1, hc2, nonconstant_pde_of_branch hα hσ hκ hβ hkop (hc1.symm ▸ ha0)⟩
  · rcases eq_or_lt_of_le (show 3 ≤ K by omega) with rfl | hK4
    · refine ⟨cK3 0, uK3 0, ?_, ?_⟩
      · have han := (k3Branch_analyticAt 0).2
        have hfun : cK3 0 = fun a : ℝ ↦ (9 / 10 : ℝ) + a ^ 2 * k3BranchCr 0 a :=
          funext (cK3_def 0)
        rw [hfun]
        exact analyticAt_const.add ((analyticAt_id.pow 2).mul han)
      · filter_upwards [self_mem_nhdsWithin, k3Branch_cosCoeff_ne_zero 0,
          (k3Branch_solves_kawaharaOp 0).filter_mono nhdsWithin_le_nhds]
          with a ha0 ⟨hc1, hc3⟩ ⟨hkop, _, _⟩
        exact ⟨hc1, hc3, nonconstant_pde_of_branch hα hσ hκ hβ hkop (hc1.symm ▸ ha0)⟩
    · have h4 : 4 ≤ K := by omega
      refine ⟨cKHigh K h4, uKHigh K h4, ?_, ?_⟩
      · have han := (kHighBranch_analyticAt h4).2
        have hfun : cKHigh K h4 = fun a : ℝ ↦ baseSpeed K + a ^ 2 * kHighBranchCr K h4 a :=
          funext (cKHigh_def K h4)
        rw [hfun]
        exact analyticAt_const.add ((analyticAt_id.pow 2).mul han)
      · filter_upwards [self_mem_nhdsWithin, kHighBranch_cosCoeff_K_ne_zero h4,
          (kHighBranch_solves_kawaharaOp h4).filter_mono nhdsWithin_le_nhds]
          with a ha0 hcK ⟨hkop, _, _⟩
        have hc1 : EvenCircleSobolev.cosCoeffCLM 4 1 (uKHigh K h4 a) = a :=
          cosCoeffCLM_one_uKHigh h4 a
        exact ⟨hc1, hcK, nonconstant_pde_of_branch hα hσ hκ hβ hkop (hc1.symm ▸ ha0)⟩

/-- Unified existence, decomposition, local uniqueness, and non-degeneracy of $1 : K$ Wilton
ripples of the Kawahara equation for every `K ≥ 2` (`K ∈ ℕ \ {0, 1}`) with
$\beta = 1 / (1 + K^2)$:
- `ur K hK` is real-analytic on the open neighborhood `auxOpen K hK` of `(0, 0, 0)` with values in
  every `EvenCircleSobolev (4 + 2 * n)` and $C^\infty$ $2\pi$-periodic even profiles;
- if `K = 2`, there are two distinct real-analytic branches `(cK2 true, uK2 true)` and
  `(cK2 false, uK2 false)`;
- if `K = 3`, there are three distinct real-analytic branches `(cK3 σ, uK3 σ)` (`σ : Fin 3`)
  ordered by `k3Root_strictMono` with verified numerical enclosures;
- if `4 ≤ K`, there is one real-analytic branch `(cKHigh K hK4, uKHigh K hK4)` satisfying
  $\tilde{b}(a) = \mathcal{O}(a^{K-3})$ and $\tilde{b}(a) \neq 0$ on a punctured neighborhood of
  `0`. -/
theorem kawahara_wilton_ripples_exist {K : ℕ} (hK : 2 ≤ K) :
    betaParam K = 1 / (1 + (K : ℝ) ^ 2) ∧
      (IsOpen (auxOpen K hK) ∧ ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ auxOpen K hK ∧
        AnalyticOnNhd ℝ (ur K hK) (auxOpen K hK) ∧
        (∀ p : ℝ × ℝ × ℝ, ur K hK p ∈ nullCompl K) ∧
        (∀ n : ℕ, AnalyticOnNhd ℝ (urLift K hK n) (auxOpen K hK)) ∧
        ∀ p ∈ auxOpen K hK, ContDiff ℝ ∞ fun x : ℝ ↦
          EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (ur K hK p) x) ∧
      (K = 2 →
        (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), uK2 true a ≠ uK2 false a ∧ cK2 true a ≠ cK2 false a) ∧
        ∀ plus : Bool,
          AnalyticAt ℝ (k2BranchB plus) 0 ∧ AnalyticAt ℝ (k2BranchCr plus) 0 ∧
            k2BranchB plus 0 = (if plus then 1 else -1) ∧
            k2BranchCr plus 0 = (if plus then 1 else -1) ∧
            (∀ a : ℝ, cK2 plus a = 4 / 5 - (a / √2) * k2BranchCr plus a) ∧
            (∀ a x : ℝ,
              EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK2 plus a) x =
                a * (Real.cos x + (1 / √2) * k2BranchB plus a * Real.cos (2 * x)) +
                  EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num)
                    (ur 2 (le_refl 2)
                      (a, (a / √2) * k2BranchB plus a, -(a / √2) * k2BranchCr plus a)) x) ∧
            (∀ᶠ q : ℝ × ℝ × ℝ in
                𝓝 (0, if plus then (1 : ℝ) else -1, if plus then (1 : ℝ) else -1),
              tildeTildeBK2 q = 0 ↔ k2BranchB plus q.1 = q.2.1 ∧ k2BranchCr plus q.1 = q.2.2) ∧
            ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
              let U : ℝ → ℝ :=
                fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK2 plus a) x
              kawaharaOp 2 (cK2 plus a, uK2 plus a) = 0 ∧
                ContDiff ℝ ∞ U ∧ Function.Periodic U (2 * π) ∧ (∀ x : ℝ, U (-x) = U x) ∧
                ∀ x : ℝ,
                  cK2 plus a * U x + iteratedDeriv 2 U x + (1 / 5 : ℝ) * iteratedDeriv 4 U x +
                    U x ^ 2 = 0) ∧
      (K = 3 →
        StrictMono k3Root ∧
        (∀ σ τ : Fin 3, σ ≠ τ →
          ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), uK3 σ a ≠ uK3 τ a ∧ cK3 σ a ≠ cK3 τ a) ∧
        ∀ σ : Fin 3,
          AnalyticAt ℝ (k3BranchB σ) 0 ∧ AnalyticAt ℝ (k3BranchCr σ) 0 ∧
            k3BranchB σ 0 = k3Root σ ∧ k3BranchCr σ 0 = k3Cr0 σ ∧
            trueK3Cubic (k3Root σ) = 0 ∧
            (match σ with
            | 0 => k3Root 0 ∈ Set.Ioo (-(178374 / 100000 : ℝ)) (-(178373 / 100000 : ℝ)) ∧
                k3Cr0 0 ∈ Set.Ioo (427860 / 100000 : ℝ) (427866 / 100000 : ℝ)
            | 1 => k3Root 1 ∈ Set.Ioo (-(54489 / 100000 : ℝ)) (-(54488 / 100000 : ℝ)) ∧
                k3Cr0 1 ∈ Set.Ioo (148287 / 100000 : ℝ) (148292 / 100000 : ℝ)
            | 2 => k3Root 2 ∈ Set.Ioo (59467 / 100000 : ℝ) (59468 / 100000 : ℝ) ∧
                k3Cr0 2 ∈ Set.Ioo (37393 / 100000 : ℝ) (37398 / 100000 : ℝ)) ∧
            (∀ a : ℝ, cK3 σ a = 9 / 10 + a ^ 2 * k3BranchCr σ a) ∧
            (∀ a x : ℝ,
              EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK3 σ a) x =
                a * (Real.cos x + k3BranchB σ a * Real.cos (3 * x)) +
                  EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num)
                    (ur 3 (by norm_num) (a, a * k3BranchB σ a, a ^ 2 * k3BranchCr σ a)) x) ∧
            (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, k3Root σ, k3Cr0 σ),
              tildeTildeBK3 q = 0 ↔ k3BranchB σ q.1 = q.2.1 ∧ k3BranchCr σ q.1 = q.2.2) ∧
            ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
              let U : ℝ → ℝ :=
                fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK3 σ a) x
              kawaharaOp 3 (cK3 σ a, uK3 σ a) = 0 ∧
                ContDiff ℝ ∞ U ∧ Function.Periodic U (2 * π) ∧ (∀ x : ℝ, U (-x) = U x) ∧
                ∀ x : ℝ,
                  cK3 σ a * U x + iteratedDeriv 2 U x + (1 / 10 : ℝ) * iteratedDeriv 4 U x +
                    U x ^ 2 = 0) ∧
      (∀ hK4 : 4 ≤ K,
        AnalyticAt ℝ (kHighBranchB K hK4) 0 ∧ AnalyticAt ℝ (kHighBranchCr K hK4) 0 ∧
          kHighBranchB K hK4 0 = 0 ∧
          kHighBranchCr K hK4 0 =
            ((K : ℝ) ^ 2 + 1) * (5 * (K : ℝ) ^ 2 - 24) /
              (6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4)) ∧
          kHighBranchB K hK4 =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ (K - 3)) ∧
          iteratedDeriv (K - 3) (kHighBranchB K hK4) 0 ≠ 0 ∧
          (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), kHighBranchB K hK4 a ≠ 0) ∧
          (∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
            EvenCircleSobolev.cosCoeffCLM 4 K (uKHigh K hK4 a) ≠ 0) ∧
          (∀ a : ℝ, cKHigh K hK4 a =
            (K : ℝ) ^ 2 / ((K : ℝ) ^ 2 + 1) + a ^ 2 * kHighBranchCr K hK4 a) ∧
          (∀ a x : ℝ,
            EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uKHigh K hK4 a) x =
              a * (Real.cos x + kHighBranchB K hK4 a * Real.cos ((K : ℝ) * x)) +
                EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num)
                  (ur K (by omega)
                    (a, a * kHighBranchB K hK4 a, a ^ 2 * kHighBranchCr K hK4 a)) x) ∧
          (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, 0, -v300 K),
            tildeTildeBK K hK4 q = 0 ↔
              kHighBranchB K hK4 q.1 = q.2.1 ∧ kHighBranchCr K hK4 q.1 = q.2.2) ∧
          ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
            let U : ℝ → ℝ := fun x ↦
              EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uKHigh K hK4 a) x
            kawaharaOp K (cKHigh K hK4 a, uKHigh K hK4 a) = 0 ∧
              ContDiff ℝ ∞ U ∧ Function.Periodic U (2 * π) ∧ (∀ x : ℝ, U (-x) = U x) ∧
              ∀ x : ℝ,
                cKHigh K hK4 a * U x + iteratedDeriv 2 U x +
                  betaParam K * iteratedDeriv 4 U x + U x ^ 2 = 0) := by
  have hur := ur_analytic_and_smooth K hK
  refine ⟨betaParam_def K,
    ⟨hur.1, hur.2.1, hur.2.2.1, hur.2.2.2.1, fun n ↦ (hur.2.2.2.2.1 n).1, hur.2.2.2.2.2.1⟩,
    ?_, ?_, ?_⟩
  · intro _
    have hk2 := k2_wilton_ripples
    refine ⟨hk2.2.1, fun plus ↦ ?_⟩
    have hp := hk2.2.2 plus
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
  · intro _
    have hk3 := k3_wilton_ripples
    refine ⟨hk3.2.1, hk3.2.2.1, fun σ ↦ ?_⟩
    have hs := hk3.2.2.2 σ
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2⟩
  · intro hK4
    have hkh := kHigh_wilton_ripples hK4
    exact ⟨hkh.2.1, hkh.2.2.1, hkh.2.2.2.1, hkh.2.2.2.2.1, hkh.2.2.2.2.2.1, hkh.2.2.2.2.2.2.1,
      hkh.2.2.2.2.2.2.2.1, (hkh.2.2.2.2.2.2.2.2.1).mono fun _ h ↦ h.2,
      hkh.2.2.2.2.2.2.2.2.2.1, hkh.2.2.2.2.2.2.2.2.2.2.1, hkh.2.2.2.2.2.2.2.2.2.2.2.1,
      hkh.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2411_13508

end
