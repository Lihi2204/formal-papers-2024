module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.ConstrainedEnergy

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Invariance of Linear Constraints, Energy Conservation, and Constrained Coercivity (Remarks 5 & 7)

Formalizes Remark 5 (`constraints-linear`, lines 350–357) and Remark 7 (lines 369–376) of Spencer
Locke and Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow
water waves* (`arXiv:2406.06722`):
- invariance of the linear constraints $\langle 1, \hat{\eta}\rangle$ and
  $\langle \eta'', \hat{\eta}\rangle$ along global mild solutions of `lin-model` and linear
  dependence modulo $\langle 1 - 2\eta'', \hat{\eta}\rangle = 0$;
- conservation of `slSobolevQuadForm` along `linWaveGroup` and mild solutions of `lin-model`;
- uniform $H^1_{\mathrm{per}}(\mathbb{T})$ coercivity of `slSobolevQuadForm` on real-valued
  perturbations $w \in H^1_{\mathrm{per}}(\mathbb{T}) \cap \mathcal{X}_c \cap \{\eta'\}^\perp$ via
  finite Fourier truncation and orthogonal projection.

## Main declarations
- `remark_5_linear_constraints_preserved`: preservation of both linear constraints under the
  linearized evolution and equivalence modulo $\langle 1 - 2\eta'', \hat{\eta}\rangle = 0$.
- `slSobolevQuadForm_linWaveGroup_eq`: energy conservation along `linWaveGroup`.
- `remark_7_energetic_stability`: conservation of `slSobolevQuadForm` along solutions of `lin-model`
  and constrained coercivity on real-valued $w \in \mathcal{X}_c \cap \{\eta'\}^\perp$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `constraints-linear` (eq. 338), Remark 5 (lines 350–357), Remark 7 (lines 369–376).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti TauCeti.Semigroups
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosEs : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Remark 5: Conservation of Linear Constraints -/

/-- **Remark 5** (`constraints-linear`, lines 350–357): any global mild solution
$\hat{\eta} \in C^0(\mathbb{R}, H^1_{\mathrm{per}}(\mathbb{T}))$ of `lin-model` preserves both
$\langle 1, \hat{\eta}(t)\rangle$ and $\langle \eta'', \hat{\eta}(t)\rangle$ for all
$t \in \mathbb{R}$, hence leaves `SobolevConstrainedSpace` invariant; moreover, under the linear
constraint $\langle 1 - 2\eta'', \hat{\eta}\rangle = 0$, the two conditions in
`SobolevConstrainedSpace` are equivalent. -/
theorem remark_5_linear_constraints_preserved {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (∀ (u₀ : CircleSobolev 1 ℂ) (u : ℝ → CircleSobolev 1 ℂ),
      IsLinearizedWaveSolution hc u₀ u →
      ∀ t : ℝ, (u t).coeff 0 = u₀.coeff 0 ∧
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t)) =
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₀)) ∧
    (∀ (u₀ : CircleSobolev 1 ℂ) (u : ℝ → CircleSobolev 1 ℂ),
      IsLinearizedWaveSolution hc u₀ u → SobolevConstrainedSpace hc u₀ →
      ∀ t : ℝ, SobolevConstrainedSpace hc (u t)) ∧
    (∀ v : CircleSobolev 1 ℂ,
      fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevConstOne - (2 : ℝ) • sobolevEtaDeriv2 hc))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) = 0 →
      (v.coeff 0 = 0 ↔
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) = 0)) := by
  have hpres : ∀ (u₀ : CircleSobolev 1 ℂ) (u : ℝ → CircleSobolev 1 ℂ),
      IsLinearizedWaveSolution hc u₀ u →
      ∀ t : ℝ, (u t).coeff 0 = u₀.coeff 0 ∧
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t)) =
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₀) := by
    intro u₀ u hu t
    obtain ⟨_, _, hint⟩ := (isLinearizedWaveSolution_iff hc u₀ u).mp hu
    obtain ⟨w, _, hw_eq⟩ := hint t
    have h2c : 2 * c ≠ 0 := by linarith [hc.1]
    have hc0 : (u t).coeff 0 = u₀.coeff 0 := by
      have h0 := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff 0) hw_eq
      rw [CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
        CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_neg, Pi.neg_apply,
        CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean] at h0
      simp only [↓reduceIte, zero_mul, neg_zero] at h0
      have hsub : (u t).coeff 0 - u₀.coeff 0 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr h2c)
      exact sub_eq_zero.mp hsub
    have hc2 : fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t)) =
        fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₀) := by
      have hdiff_zero :
          ((2 * c : ℝ) : ℂ) * fourierPairing
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t - u₀)) = 0 := by
        have hstep1 : ((2 * c : ℝ) : ℂ) * fourierPairing
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t - u₀)) =
          fourierPairing
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ((2 * c) • (u t - u₀))) := by
          rw [ContinuousLinearMap.map_smul_of_tower, fourierPairing_smul_right]
        rw [hstep1, hw_eq, map_neg, fourierPairing_def,
          show (fun n : ℤ ↦ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
              (sobolevEtaDeriv2 hc)).coeff n * starRingEnd ℂ
                ((-CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
                  (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
                    (invDerivZeroMean (slSobolevOp hc w)))).coeff n)) =
            fun n ↦ -((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
                (sobolevEtaDeriv2 hc)).coeff n * starRingEnd ℂ
              ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0 + 1)
                (invDerivZeroMean (slSobolevOp hc w))).coeff n)) from funext fun n ↦ by
            simp only [CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_inclusion,
              map_neg, mul_neg],
          tsum_neg, mul_neg, ← fourierPairing_def, ← invDerivZeroMean_fourierPairing_skew,
          fourierPairing_def]
        have hswap : (∑' n : ℤ,
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1)
              (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
                (sobolevEtaDeriv2 hc)))).coeff n *
              starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
                (slSobolevOp hc w)).coeff n)) =
            starRingEnd ℂ (∑' n : ℤ, (slSobolevOp hc w).coeff n *
              starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2)
                (sobolevEtaDeriv hc)).coeff n)) := by
          have hs_pair := summable_fourierPairing_zero (slSobolevOp hc w)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) (sobolevEtaDeriv hc))
          have hconj : starRingEnd ℂ (∑' n : ℤ, (slSobolevOp hc w).coeff n *
              starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2)
                (sobolevEtaDeriv hc)).coeff n)) =
            ∑' n : ℤ, starRingEnd ℂ ((slSobolevOp hc w).coeff n *
              starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2)
                (sobolevEtaDeriv hc)).coeff n)) :=
            (Complex.conjCLE.toContinuousLinearMap.hasSum hs_pair.hasSum).tsum_eq.symm
          rw [hconj]
          refine tsum_congr fun n ↦ ?_
          have hinv := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n)
            (invDerivZeroMean_sobolevEtaDeriv2 hc)
          simp only [CircleSobolev.coeff_inclusion] at hinv ⊢
          rw [hinv, map_mul, starRingEnd_self_apply, mul_comm]
        have hsymm := fourierPairing_slSobolevOp_symm hc w (sobolevEtaDeriv hc)
        rw [slSobolevOp_sobolevEtaDeriv hc, fourierPairing_zero_left, map_zero] at hsymm
        have hsymm' : starRingEnd ℂ (fourierPairing (slSobolevOp hc w)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) (sobolevEtaDeriv hc))) =
            0 := by
          rw [hsymm, map_zero]
        rw [fourierPairing_def, map_mul,
          show starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) from by
            rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
              Complex.conj_ofReal]] at hsymm'
        rw [hswap, hsymm']
      have hsub0 : fourierPairing
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t - u₀)) = 0 :=
        (mul_eq_zero.mp hdiff_zero).resolve_left (Complex.ofReal_ne_zero.mpr h2c)
      rw [map_sub, sub_eq_add_neg, fourierPairing_add_right,
        show -CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₀ =
          (-1 : ℂ) • CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₀ by
          rw [neg_one_smul],
        fourierPairing_csmul_right, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg,
        sub_eq_zero] at hsub0
      exact hsub0
    exact ⟨hc0, hc2⟩
  refine ⟨hpres, fun u₀ u hu hu₀ t ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨h0, h2⟩ := hpres u₀ u hu t
    have hu₀' := (sobolevConstrainedSpace_iff hc u₀).mp hu₀
    exact (sobolevConstrainedSpace_iff hc _).mpr ⟨h0.trans hu₀'.1, h2.trans hu₀'.2⟩
  · have hlin : fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevConstOne - (2 : ℝ) • sobolevEtaDeriv2 hc))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) =
      (2 * Real.pi : ℂ) * starRingEnd ℂ (v.coeff 0) -
        2 * fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) := by
      rw [map_sub, sub_eq_add_neg, fourierPairing_add_left, fourierPairing_neg_left,
        ContinuousLinearMap.map_smul_of_tower, fourierPairing_smul_left,
        fourierPairing_sobolevConstOne]
      push_cast; ring
    rw [hlin, sub_eq_zero] at hv
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    constructor
    · intro hv0
      have hv' : (2 : ℂ) * fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) = 0 := by
        rw [← hv, hv0, map_zero, mul_zero]
      exact (mul_eq_zero.mp hv').resolve_left two_ne_zero
    · intro hv2
      have hv' : (2 * Real.pi : ℂ) * starRingEnd ℂ (v.coeff 0) = 0 := by
        rw [hv, hv2, mul_zero]
      have hconj := (mul_eq_zero.mp hv').resolve_left hpi
      exact (map_eq_zero (starRingEnd ℂ)).mp hconj

/-! ### Remark 7: Energy Conservation and Constrained Coercivity -/

/-- Conservation of `slSobolevQuadForm` along `linWaveGroup`. -/
theorem slSobolevQuadForm_linWaveGroup_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₀ : CircleSobolev 1 ℂ) (t : ℝ) :
    slSobolevQuadForm hc (linWaveGroup hc t ⟨u₀⟩).toSobolev = slSobolevQuadForm hc u₀ := by
  have hdense : ∀ x ∈ (linDomain hc : Set (H1EnergySpace hc)),
      slSobolevQuadForm hc (linWaveGroup hc t x).toSobolev = slSobolevQuadForm hc x.toSobolev := by
    intro x hx
    have hderiv : ∀ s : ℝ, HasDerivAt
        (fun τ ↦ slQuadBilin hc (linWaveGroup hc τ x) (linWaveGroup hc τ x)) 0 s := fun s ↦ by
      have hd := linWaveGroup_hasDerivAt hc hx s
      have hbil := (slQuadBilin hc).hasDerivAt_of_bilinear (fun _ ↦ hd) (fun _ ↦ hd)
      have hzero : slQuadBilin hc (linWaveGroup hc s x)
          (linWaveGenerator hc ⟨linWaveGroup hc s x, linWaveGenerator_domain hc ▸
            linWaveGroup_mem_linDomain hc hx s⟩) = 0 := by
        have hs_mem := linWaveGroup_mem_linDomain hc hx s
        obtain ⟨w₂, hw₂⟩ := mem_linDomain_iff.mp hs_mem
        have hlin_eq := linWaveGenerator_apply hc
          ⟨linWaveGroup hc s x, linWaveGenerator_domain hc ▸ hs_mem⟩ w₂ hw₂
        have hdom_eq : slQuadBilin hc (linWaveGroup hc s x)
            (linWaveGenerator hc ⟨linWaveGroup hc s x, linWaveGenerator_domain hc ▸ hs_mem⟩) =
            slQuadBilin hc ⟨CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) w₂⟩
              ⟨(linWaveGenerator hc ⟨linWaveGroup hc s x, linWaveGenerator_domain hc ▸
                hs_mem⟩).toSobolev⟩ :=
          congrArg (fun a ↦ slQuadBilin hc a _) (H1EnergySpace.ext hw₂.symm)
        rw [hdom_eq, slQuadBilin_domain_eq hc w₂ _, hlin_eq,
          ContinuousLinearMap.map_smul_of_tower, fourierPairing_smul_right,
          Complex.re_ofReal_mul,
          show CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
                (invDerivZeroMean (slSobolevOp hc w₂))) =
            CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
              (invDerivZeroMean (slSobolevOp hc w₂)) from
            CircleSobolev.inclusion_inclusion _ _ _,
          re_fourierPairing_self_invDerivZeroMean_l2 (slSobolevOp hc w₂), mul_zero]
      rw [slQuadBilin_symm hc _ (linWaveGroup hc s x), hzero, add_zero] at hbil
      exact hbil
    have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hderiv s) (continuous_const.intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_zero, (linWaveGroup hc).map_zero_apply] at hconst
    change slQuadBilin hc (linWaveGroup hc t x) (linWaveGroup hc t x) = slQuadBilin hc x x
    linarith
  have hcont_lhs : Continuous fun x : H1EnergySpace hc ↦
      slSobolevQuadForm hc (linWaveGroup hc t x).toSobolev :=
    (continuous_slSobolevQuadForm hc).comp
      ((H1EnergySpace.toSobolevEquiv hc).continuous.comp (linWaveGroup hc t).continuous)
  have hcont_rhs : Continuous fun x : H1EnergySpace hc ↦ slSobolevQuadForm hc x.toSobolev :=
    (continuous_slSobolevQuadForm hc).comp (H1EnergySpace.toSobolevEquiv hc).continuous
  exact (closure_minimal (fun x hx ↦ hdense x hx) (isClosed_eq hcont_lhs hcont_rhs))
    (dense_linDomain hc ⟨u₀⟩)

/-- **Remark 7** (`constraints-linear`, lines 369–376): energetic stability of smooth periodic
waves. Along every global mild solution $\hat{\eta}$ of `lin-model`, the energy quadratic form
$\langle \mathcal{L}\hat{\eta}, \hat{\eta}\rangle$ is conserved in time, and on real-valued
perturbations $w \in H^1_{\mathrm{per}}(\mathbb{T}) \cap \mathcal{X}_c \cap \{\eta'\}^\perp$
the form $\mathcal{Q}(w)$ is uniformly coercive in $H^1_{\mathrm{per}}(\mathbb{T})$. -/
theorem remark_7_energetic_stability {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (∀ (u₀ : CircleSobolev 1 ℂ) (u : ℝ → CircleSobolev 1 ℂ),
      IsLinearizedWaveSolution hc u₀ u →
      ∀ t : ℝ, slSobolevQuadForm hc (u t) = slSobolevQuadForm hc u₀) ∧
    (∃ α > 0, ∀ w : CircleSobolev 1 ℂ, IsRealValued w → SobolevConstrainedSpace hc w →
      fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) w) = 0 →
      α * ‖w‖ ^ 2 ≤ slSobolevQuadForm hc w) := by
  refine ⟨fun u₀ u hu t ↦ ?_, ?_⟩
  · have huniq := existsUnique_linearizedWaveSolution hc u₀
    have hu_eq : u = fun s ↦ (linWaveGroup hc s ⟨u₀⟩).toSobolev :=
      huniq.unique hu (linWaveGroup_solution hc u₀)
    rw [hu_eq]
    exact slSobolevQuadForm_linWaveGroup_eq hc u₀ t
  · obtain ⟨α₀, hα₀, hcoerc⟩ := lemma_6_constrained_positivity_of_smooth hc
    refine ⟨α₀ * Real.pi, mul_pos hα₀ Real.pi_pos, fun w hw_real hw_con hw_od ↦ ?_⟩
    have hsmooth_bound : ∀ (v : ℝ → ℝ) (hv : Function.Periodic v (2 * Real.pi))
        (hsm : ContDiff ℝ (⊤ : ℕ∞) v),
        ConstrainedSpace (smoothWave c) v → l2InnerPer (deriv (smoothWave c)) v = 0 →
        (α₀ * Real.pi) * ‖sobolevOfSmoothPeriodic₁ v hv hsm‖ ^ 2 ≤
          slSobolevQuadForm hc (sobolevOfSmoothPeriodic₁ v hv hsm) := by
      intro v hv hsm hv_con hv_od
      set v₁ := sobolevOfSmoothPeriodic₁ v hv hsm
      set dv₁ := sobolevOfSmoothPeriodic₁ (deriv v) (periodic_deriv_two_pi hv)
        (contDiff_top_deriv hsm)
      set inc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
        CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
      have hv_norm : l2InnerPer v v = 2 * Real.pi * ‖inc v₁‖ ^ 2 := by
        have hvr : realProfile v₁ = v := (sobolevOfSmoothPeriodic₁_props v hv hsm).2.2.1
        rw [← hvr,
          ← re_fourierPairing_eq_l2InnerPer (sobolevOfSmoothPeriodic₁_props v hv hsm).2.2.2
            (sobolevOfSmoothPeriodic₁_props v hv hsm).2.2.2,
          fourierPairing_zero_eq_inner (inc v₁)
            (b' := inc v₁) fun n ↦ by dsimp [v₁, inc]; simp [CircleSobolev.coeff_inclusion],
          show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map]
        norm_cast
      have hdv_inc : d0 v₁ = inc dv₁ := by
        rw [derivative_sobolevOfSmoothPeriodic₁ v hv hsm,
          ← toContinuousMap_sobolevOfSmoothPeriodic₁ (deriv v) (periodic_deriv_two_pi hv)
            (contDiff_top_deriv hsm),
          CircleSobolev.ofContinuousMap_toContinuousMap (2 * Real.pi)
            (by norm_num : (1 : ℝ) / 2 < 1)]
      have hdv_norm : l2InnerPer (deriv v) (deriv v) = 2 * Real.pi * ‖d0 v₁‖ ^ 2 := by
        have hdvr : realProfile dv₁ = deriv v :=
          (sobolevOfSmoothPeriodic₁_props (deriv v) _ _).2.2.1
        rw [hdv_inc, ← hdvr,
          ← re_fourierPairing_eq_l2InnerPer
            (sobolevOfSmoothPeriodic₁_props (deriv v) _ _).2.2.2
            (sobolevOfSmoothPeriodic₁_props (deriv v) _ _).2.2.2,
          fourierPairing_zero_eq_inner (inc dv₁)
            (b' := inc dv₁) fun n ↦ by dsimp [dv₁, inc]; simp [CircleSobolev.coeff_inclusion],
          show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map]
        norm_cast
      have hh1_eq : h1PerNormSq v = 2 * Real.pi * (‖inc v₁‖ ^ 2 + ‖d0 v₁‖ ^ 2) := by
        rw [h1PerNormSq_def, intervalIntegral.integral_add
          (show IntervalIntegrable (fun u ↦ v u ^ 2) volume (-Real.pi) Real.pi from
            (hsm.continuous.pow 2).intervalIntegrable _ _)
          (show IntervalIntegrable (fun u ↦ deriv v u ^ 2) volume (-Real.pi) Real.pi from
            ((contDiff_top_deriv hsm).continuous.pow 2).intervalIntegrable _ _)]
        have hl1 : (∫ u in (-Real.pi)..Real.pi, v u ^ 2) = l2InnerPer v v := by
          rw [l2InnerPer_def]; refine integral_congr fun _ _ ↦ by ring
        have hl2 : (∫ u in (-Real.pi)..Real.pi, deriv v u ^ 2) =
            l2InnerPer (deriv v) (deriv v) := by
          rw [l2InnerPer_def]; refine integral_congr fun _ _ ↦ by ring
        rw [hl1, hl2, hv_norm, hdv_norm]; ring
      have hsobolev_le : ‖v₁‖ ^ 2 ≤ 2 * (‖inc v₁‖ ^ 2 + ‖d0 v₁‖ ^ 2) := by
        have h1 := CircleSobolev.norm_sq_le_of_derivative (T := 2 * Real.pi)
          (show (0 : ℝ) + 1 = 1 by norm_num) v₁
        rw [div_self Real.two_pi_pos.ne', one_pow, mul_one] at h1
        change ‖v₁‖ ^ 2 ≤ 2 * ‖inc v₁‖ ^ 2 + 2 * ‖d0 v₁‖ ^ 2 at h1
        linarith
      have hpi_le : Real.pi * ‖v₁‖ ^ 2 ≤ h1PerNormSq v := by
        rw [hh1_eq]; nlinarith [Real.pi_pos]
      have hc1 := hcoerc v hv (hsm.of_le (by norm_num)) hv_con hv_od
      rw [slSobolevQuadForm_eq_slQuadForm hc v hv hsm]
      calc (α₀ * Real.pi) * ‖v₁‖ ^ 2 = α₀ * (Real.pi * ‖v₁‖ ^ 2) := by ring
        _ ≤ α₀ * h1PerNormSq v := mul_le_mul_of_nonneg_left hpi_le hα₀.le
        _ ≤ slQuadForm (slCoeffP c (smoothWave c)) (slCoeffQ (smoothWave c)) v := hc1
    set φ₁ : ℝ → ℝ := fun _ ↦ 1
    set φ₂ : ℝ → ℝ := deriv (deriv (smoothWave c))
    set φ₃ : ℝ → ℝ := deriv (smoothWave c)
    have hd1_props := deriv_smoothWave_props hc
    have hφ₁_per : Function.Periodic φ₁ (2 * Real.pi) := fun _ ↦ rfl
    have hφ₁_sm : ContDiff ℝ (⊤ : ℕ∞) φ₁ := contDiff_const
    have hφ₂_per : Function.Periodic φ₂ (2 * Real.pi) := periodic_deriv_two_pi hd1_props.1
    have hφ₂_sm : ContDiff ℝ (⊤ : ℕ∞) φ₂ := contDiff_top_deriv hd1_props.2.2.1
    have hφ₃_per : Function.Periodic φ₃ (2 * Real.pi) := hd1_props.1
    have hφ₃_sm : ContDiff ℝ (⊤ : ℕ∞) φ₃ := hd1_props.2.2.1
    have hnorm1 : 0 < l2InnerPer φ₁ φ₁ := by
      dsimp [φ₁]; rw [l2InnerPer_def]; simp; linarith [Real.pi_pos]
    have hnorm2 : 0 < l2InnerPer φ₂ φ₂ := by
      obtain ⟨_, hd2_pi⟩ := smoothWave_d2_endpoints hc
      have hc_pos : 0 < c := by linarith [hc.1]
      have hden : 0 < c ^ 2 + 2 * Real.sqrt (2 * smoothWaveEnergy c) := by positivity
      have hnum : 0 < Real.sqrt (2 * smoothWaveEnergy c) :=
        Real.sqrt_pos.mpr (mul_pos two_pos (smoothWaveEnergy_spec hc).1.1)
      have hpi_ne : φ₂ Real.pi ≠ 0 := by nlinarith
      exact l2InnerPer_self_pos_of_ne_zero hφ₂_sm.continuous
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hpi_ne
    have hnorm3 : 0 < l2InnerPer φ₃ φ₃ := hd1_props.2.2.2.2.1
    have horth12 : l2InnerPer φ₁ φ₂ = 0 := by
      rw [l2InnerPer_def]
      have hder : ∀ x ∈ uIcc (-Real.pi) Real.pi, HasDerivAt φ₃ (φ₂ x) x := fun x _ ↦
        (hφ₃_sm.differentiable (by simp) x).hasDerivAt
      have heq : (fun u ↦ φ₁ u * φ₂ u) = φ₂ := funext fun u ↦ one_mul _
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hφ₂_sm.continuous.intervalIntegrable _ _)]
      have hper := hφ₃_per (-Real.pi)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
      linarith
    have horth13 : l2InnerPer φ₁ φ₃ = 0 :=
      (constrainedSpace_iff _ _).mp hd1_props.2.2.2.2.2 |>.1
    have horth23 : l2InnerPer φ₂ φ₃ = 0 :=
      (constrainedSpace_iff _ _).mp hd1_props.2.2.2.2.2 |>.2
    let S_N : ℕ → CircleSobolev 1 ℂ :=
      fun N ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), CircleSobolev.single n (w.coeff n)
    have hS_tend : Tendsto S_N atTop (𝓝 w) := by
      have hbox : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s ↦
          ⟨s.sup fun n ↦ n.natAbs, fun m hm n hn ↦ Finset.mem_Icc.mpr (by
            have hle : (n.natAbs : ℤ) ≤ m := Int.ofNat_le.mpr (le_trans (Finset.le_sup hn) hm)
            rcases Int.natAbs_eq n with h | h <;> constructor <;> linarith)⟩
      exact (CircleSobolev.hasSum_single w).comp hbox
    let f_N : ℕ → ℝ → ℝ := fun N u ↦
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        w.coeff n * fourier n (u : AddCircle (2 * Real.pi))).re
    have hf_per : ∀ N : ℕ, Function.Periodic (f_N N) (2 * Real.pi) := fun N u ↦ by
      dsimp only [f_N]
      rw [show ((u + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (u : AddCircle (2 * Real.pi)) from QuotientAddGroup.eq.mpr (by
          rw [show -(u + 2 * Real.pi) + u = -(2 * Real.pi) by ring]
          exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples (2 * Real.pi)))]
    have hf_sm : ∀ N : ℕ, ContDiff ℝ (⊤ : ℕ∞) (f_N N) := fun N ↦ by
      have hsum : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ ↦
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            w.coeff n * fourier n (u : AddCircle (2 * Real.pi)) := by
        refine ContDiff.sum fun n _ ↦ contDiff_const.mul ?_
        have heq : (fun u : ℝ ↦ fourier n (u : AddCircle (2 * Real.pi))) =
            fun u : ℝ ↦ Complex.exp
              ((2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) * (u : ℂ)) :=
          funext fun u ↦ by rw [fourier_coe_apply]; push_cast; ring_nf
        rw [heq]
        exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      exact Complex.reCLM.contDiff.comp hsum
    have hS_sob : ∀ N : ℕ,
        sobolevOfSmoothPeriodic₁ (f_N N) (hf_per N) (hf_sm N) = S_N N := fun N ↦ by
      apply CircleSobolev.toContinuousMap_injective (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
      ext x
      induction x using QuotientAddGroup.induction_on with
      | H u =>
        rw [toContinuousMap_sobolevOfSmoothPeriodic₁ (f_N N) (hf_per N) (hf_sm N),
          liftPeriodicContinuous_coe]
        dsimp only [S_N]
        rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
        have hsum_eq : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
              (CircleSobolev.single n (w.coeff n)) (u : AddCircle (2 * Real.pi))) =
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              w.coeff n * fourier n (u : AddCircle (2 * Real.pi)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [CircleSobolev.toContinuousMap_single]
          simp [smul_eq_mul, mul_comm]
        rw [hsum_eq]
        set Z := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          w.coeff n * fourier n (u : AddCircle (2 * Real.pi))
        have hconjZ : starRingEnd ℂ Z = Z := by
          dsimp only [Z]
          rw [map_sum]
          refine Finset.sum_bij (fun n _ ↦ -n)
            (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; constructor <;> linarith)
            (fun _ _ _ _ h ↦ neg_inj.mp h)
            (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; constructor <;> linarith, neg_neg m⟩)
            fun n _ ↦ by
              rw [map_mul, ← fourier_neg, ← (isRealValued_iff w).mp hw_real n]
        have himZ : Z.im = 0 := Complex.conj_eq_iff_im.mp hconjZ
        exact Complex.ext rfl himZ.symm
    let p₁ : CircleSobolev 1 ℂ → ℝ := fun a ↦
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) sobolevConstOne)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re / l2InnerPer φ₁ φ₁
    let p₂ : CircleSobolev 1 ℂ → ℝ := fun a ↦
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re / l2InnerPer φ₂ φ₂
    let p₃ : CircleSobolev 1 ℂ → ℝ := fun a ↦
      (fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re / l2InnerPer φ₃ φ₃
    have hp_cont : ∀ g : CircleSobolev 1 ℂ,
        Continuous fun a : CircleSobolev 1 ℂ ↦
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) g)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re := fun g ↦ by
      have heq : (fun a : CircleSobolev 1 ℂ ↦
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) g)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re) =
          fun a ↦ (2 * Real.pi) * (inner ℂ
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) g)).re :=
        funext fun a ↦ fourierPairing_re_eq_inner _ a
      rw [heq]
      exact continuous_const.mul (Complex.continuous_re.comp
        ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).continuous.inner continuous_const))
    have hw_con' := (sobolevConstrainedSpace_iff hc w).mp hw_con
    have hp1_w : p₁ w = 0 := by
      dsimp [p₁]
      rw [fourierPairing_sobolevConstOne, hw_con'.1, map_zero, mul_zero, Complex.zero_re, zero_div]
    have hp2_w : p₂ w = 0 := by
      dsimp [p₂]; rw [hw_con'.2, Complex.zero_re, zero_div]
    have hp3_w : p₃ w = 0 := by
      dsimp [p₃]; rw [hw_od, Complex.zero_re, zero_div]
    let v_N : ℕ → ℝ → ℝ := fun N u ↦
      f_N N u - p₁ (S_N N) * φ₁ u - p₂ (S_N N) * φ₂ u - p₃ (S_N N) * φ₃ u
    have hv_per : ∀ N : ℕ, Function.Periodic (v_N N) (2 * Real.pi) := fun N u ↦ by
      dsimp [v_N]; rw [hf_per N u, hφ₁_per u, hφ₂_per u, hφ₃_per u]
    have hv_sm : ∀ N : ℕ, ContDiff ℝ (⊤ : ℕ∞) (v_N N) := fun N ↦
      (((hf_sm N).sub (contDiff_const.mul hφ₁_sm)).sub (contDiff_const.mul hφ₂_sm)).sub
        (contDiff_const.mul hφ₃_sm)
    have hv_sob : ∀ N : ℕ,
        sobolevOfSmoothPeriodic₁ (v_N N) (hv_per N) (hv_sm N) =
          S_N N - p₁ (S_N N) • sobolevConstOne - p₂ (S_N N) • sobolevEtaDeriv2 hc -
            p₃ (S_N N) •
              CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc) :=
      fun N ↦ by
        have hsub : ∀ {a b : ℝ → ℝ} (ha : Function.Periodic a (2 * Real.pi))
            (hsa : ContDiff ℝ (⊤ : ℕ∞) a) (hb : Function.Periodic b (2 * Real.pi))
            (hsb : ContDiff ℝ (⊤ : ℕ∞) b)
            (hper_sub : Function.Periodic (fun x ↦ a x - b x) (2 * Real.pi))
            (hsm_sub : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ a x - b x)),
            sobolevOfSmoothPeriodic₁ (fun x ↦ a x - b x) hper_sub hsm_sub =
              sobolevOfSmoothPeriodic₁ a ha hsa - sobolevOfSmoothPeriodic₁ b hb hsb := by
          intro a ha hsa b hb hsb hper_sub hsm_sub
          apply CircleSobolev.toContinuousMap_injective (2 * Real.pi)
            (by norm_num : (1 : ℝ) / 2 < 1)
          rw [map_sub, toContinuousMap_sobolevOfSmoothPeriodic₁,
            toContinuousMap_sobolevOfSmoothPeriodic₁, toContinuousMap_sobolevOfSmoothPeriodic₁]
          ext x
          induction x using QuotientAddGroup.induction_on with
          | H u => simp
        have hp_c : ∀ (r : ℝ) {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) →
            Function.Periodic (fun u ↦ r * g u) (2 * Real.pi) := fun r _ hg u ↦ by
          dsimp only; rw [hg u]
        have hm1 : Function.Periodic (fun u ↦ f_N N u - p₁ (S_N N) * φ₁ u) (2 * Real.pi) :=
          fun u ↦ by dsimp only; rw [hf_per N u, hφ₁_per u]
        have hm2 : Function.Periodic
            (fun u ↦ (f_N N u - p₁ (S_N N) * φ₁ u) - p₂ (S_N N) * φ₂ u) (2 * Real.pi) :=
          fun u ↦ by dsimp only; rw [hf_per N u, hφ₁_per u, hφ₂_per u]
        dsimp only [v_N]
        rw [hsub hm2 (((hf_sm N).sub (contDiff_const.mul hφ₁_sm)).sub (contDiff_const.mul hφ₂_sm))
            (hp_c _ hφ₃_per) (contDiff_const.mul hφ₃_sm),
          hsub hm1 ((hf_sm N).sub (contDiff_const.mul hφ₁_sm))
            (hp_c _ hφ₂_per) (contDiff_const.mul hφ₂_sm),
          hsub (hf_per N) (hf_sm N) (hp_c _ hφ₁_per) (contDiff_const.mul hφ₁_sm),
          hS_sob N,
          sobolevOfSmoothPeriodic₁_real_smul (p₁ (S_N N)) hφ₁_per hφ₁_sm,
          sobolevOfSmoothPeriodic₁_real_smul (p₂ (S_N N)) hφ₂_per hφ₂_sm,
          sobolevOfSmoothPeriodic₁_real_smul (p₃ (S_N N)) hφ₃_per hφ₃_sm,
          sobolevOfSmoothPeriodic₁_const_one]
        congr 2
        rw [sobolevEtaDeriv_def]
        exact (sobolevOfSmoothPeriodic₂_props _ _ _).1.symm
    have hv_tend : Tendsto (fun N ↦ sobolevOfSmoothPeriodic₁ (v_N N) (hv_per N) (hv_sm N))
        atTop (𝓝 w) := by
      simp_rw [hv_sob]
      have ht1 : Tendsto (fun N ↦ p₁ (S_N N)) atTop (𝓝 0) := by
        rw [← hp1_w]
        exact ((hp_cont _).div_const _).continuousAt.tendsto.comp hS_tend
      have ht2 : Tendsto (fun N ↦ p₂ (S_N N)) atTop (𝓝 0) := by
        rw [← hp2_w]
        exact ((hp_cont _).div_const _).continuousAt.tendsto.comp hS_tend
      have ht3 : Tendsto (fun N ↦ p₃ (S_N N)) atTop (𝓝 0) := by
        rw [← hp3_w]
        exact ((hp_cont _).div_const _).continuousAt.tendsto.comp hS_tend
      simpa using (((hS_tend.sub (ht1.smul_const sobolevConstOne)).sub
        (ht2.smul_const (sobolevEtaDeriv2 hc))).sub
        (ht3.smul_const (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (sobolevEtaDeriv hc))))
    have hv_orth : ∀ N : ℕ,
        ConstrainedSpace (smoothWave c) (v_N N) ∧ l2InnerPer (deriv (smoothWave c)) (v_N N) = 0 :=
      fun N ↦ by
        have hf_eq : ∀ g : CircleSobolev 1 ℂ, IsRealValued g →
            (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) g)
              (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (S_N N))).re =
            l2InnerPer (realProfile g) (f_N N) := fun g hg ↦ by
          rw [← hS_sob N, re_fourierPairing_eq_l2InnerPer hg
              (sobolevOfSmoothPeriodic₁_props _ _ _).2.2.2,
            (sobolevOfSmoothPeriodic₁_props _ _ _).2.2.1]
        have he1 : l2InnerPer φ₁ (f_N N) = p₁ (S_N N) * l2InnerPer φ₁ φ₁ := by
          change l2InnerPer (fun _ ↦ 1) (f_N N) = p₁ (S_N N) * l2InnerPer φ₁ φ₁
          rw [← realProfile_sobolevConstOne, ← hf_eq sobolevConstOne isRealValued_sobolevConstOne]
          dsimp [p₁]; rw [div_mul_cancel₀ _ hnorm1.ne']
        have he2 : l2InnerPer φ₂ (f_N N) = p₂ (S_N N) * l2InnerPer φ₂ φ₂ := by
          change l2InnerPer (deriv (deriv (smoothWave c))) (f_N N) = p₂ (S_N N) * l2InnerPer φ₂ φ₂
          rw [← realProfile_sobolevEtaDeriv2 hc,
            ← hf_eq (sobolevEtaDeriv2 hc) (isRealValued_sobolevEtaDeriv2 hc)]
          dsimp [p₂]; rw [div_mul_cancel₀ _ hnorm2.ne']
        have he3 : l2InnerPer φ₃ (f_N N) = p₃ (S_N N) * l2InnerPer φ₃ φ₃ := by
          change l2InnerPer (deriv (smoothWave c)) (f_N N) = p₃ (S_N N) * l2InnerPer φ₃ φ₃
          rw [← realProfile_sobolevEtaDeriv hc,
            ← hf_eq _ (isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv hc))]
          dsimp [p₃]; rw [div_mul_cancel₀ _ hnorm3.ne']
        have hlin_int : ∀ (φ : ℝ → ℝ) (hφ : Continuous φ),
            l2InnerPer φ (v_N N) = l2InnerPer φ (f_N N) - p₁ (S_N N) * l2InnerPer φ φ₁ -
              p₂ (S_N N) * l2InnerPer φ φ₂ - p₃ (S_N N) * l2InnerPer φ φ₃ := fun φ hφ ↦ by
          rw [l2InnerPer_def, l2InnerPer_def, l2InnerPer_def, l2InnerPer_def, l2InnerPer_def]
          have hc0 : IntervalIntegrable (fun u ↦ φ u * f_N N u) volume (-Real.pi) Real.pi :=
            (hφ.mul (hf_sm N).continuous).intervalIntegrable _ _
          have hc1 : IntervalIntegrable (fun u ↦ p₁ (S_N N) * (φ u * φ₁ u)) volume
              (-Real.pi) Real.pi :=
            (continuous_const.mul (hφ.mul hφ₁_sm.continuous)).intervalIntegrable _ _
          have hc2 : IntervalIntegrable (fun u ↦ p₂ (S_N N) * (φ u * φ₂ u)) volume
              (-Real.pi) Real.pi :=
            (continuous_const.mul (hφ.mul hφ₂_sm.continuous)).intervalIntegrable _ _
          have hc3 : IntervalIntegrable (fun u ↦ p₃ (S_N N) * (φ u * φ₃ u)) volume
              (-Real.pi) Real.pi :=
            (continuous_const.mul (hφ.mul hφ₃_sm.continuous)).intervalIntegrable _ _
          calc ∫ u in (-Real.pi)..Real.pi, φ u * v_N N u
              = ∫ u in (-Real.pi)..Real.pi,
                  ((φ u * f_N N u - p₁ (S_N N) * (φ u * φ₁ u)) -
                    p₂ (S_N N) * (φ u * φ₂ u)) - p₃ (S_N N) * (φ u * φ₃ u) :=
                intervalIntegral.integral_congr fun u _ ↦ by dsimp [v_N]; ring
            _ = (∫ u in (-Real.pi)..Real.pi,
                  (φ u * f_N N u - p₁ (S_N N) * (φ u * φ₁ u)) -
                    p₂ (S_N N) * (φ u * φ₂ u)) -
                  ∫ u in (-Real.pi)..Real.pi, p₃ (S_N N) * (φ u * φ₃ u) :=
                intervalIntegral.integral_sub ((hc0.sub hc1).sub hc2) hc3
            _ = ((∫ u in (-Real.pi)..Real.pi, φ u * f_N N u - p₁ (S_N N) * (φ u * φ₁ u)) -
                  ∫ u in (-Real.pi)..Real.pi, p₂ (S_N N) * (φ u * φ₂ u)) -
                  ∫ u in (-Real.pi)..Real.pi, p₃ (S_N N) * (φ u * φ₃ u) := by
                rw [intervalIntegral.integral_sub (hc0.sub hc1) hc2]
            _ = ((∫ u in (-Real.pi)..Real.pi, φ u * f_N N u) -
                  p₁ (S_N N) * (∫ u in (-Real.pi)..Real.pi, φ u * φ₁ u)) -
                  p₂ (S_N N) * (∫ u in (-Real.pi)..Real.pi, φ u * φ₂ u) -
                  p₃ (S_N N) * (∫ u in (-Real.pi)..Real.pi, φ u * φ₃ u) := by
                rw [intervalIntegral.integral_sub hc0 hc1,
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_const_mul]
        have hsym_orth12 : l2InnerPer φ₂ φ₁ = 0 := by
          rw [l2InnerPer_def, show (fun u ↦ φ₂ u * φ₁ u) = fun u ↦ φ₁ u * φ₂ u from
            funext fun u ↦ mul_comm _ _, ← l2InnerPer_def, horth12]
        have hsym_orth13 : l2InnerPer φ₃ φ₁ = 0 := by
          rw [l2InnerPer_def, show (fun u ↦ φ₃ u * φ₁ u) = fun u ↦ φ₁ u * φ₃ u from
            funext fun u ↦ mul_comm _ _, ← l2InnerPer_def, horth13]
        have hsym_orth23 : l2InnerPer φ₃ φ₂ = 0 := by
          rw [l2InnerPer_def, show (fun u ↦ φ₃ u * φ₂ u) = fun u ↦ φ₂ u * φ₃ u from
            funext fun u ↦ mul_comm _ _, ← l2InnerPer_def, horth23]
        refine ⟨(constrainedSpace_iff _ _).mpr ⟨?_, ?_⟩, ?_⟩
        · rw [hlin_int φ₁ hφ₁_sm.continuous, he1, horth12, horth13]; ring
        · rw [hlin_int φ₂ hφ₂_sm.continuous, he2, hsym_orth12, horth23]; ring
        · rw [hlin_int φ₃ hφ₃_sm.continuous, he3, hsym_orth13, hsym_orth23]; ring
    have hnonneg : ∀ N : ℕ,
        0 ≤ slSobolevQuadForm hc (sobolevOfSmoothPeriodic₁ (v_N N) (hv_per N) (hv_sm N)) -
          (α₀ * Real.pi) *
            ‖sobolevOfSmoothPeriodic₁ (v_N N) (hv_per N) (hv_sm N)‖ ^ 2 :=
      fun N ↦
        sub_nonneg.mpr (hsmooth_bound (v_N N) (hv_per N) (hv_sm N) (hv_orth N).1 (hv_orth N).2)
    have hcont_diff : Continuous fun x : CircleSobolev 1 ℂ ↦
        slSobolevQuadForm hc x - (α₀ * Real.pi) * ‖x‖ ^ 2 :=
      (continuous_slSobolevQuadForm hc).sub (continuous_const.mul (continuous_norm.pow 2))
    have hlim := hcont_diff.continuousAt.tendsto.comp hv_tend
    exact sub_nonneg.mp (isClosed_Ici.mem_of_tendsto hlim (Eventually.of_forall hnonneg))

end Papers.arxiv_2406_06722
