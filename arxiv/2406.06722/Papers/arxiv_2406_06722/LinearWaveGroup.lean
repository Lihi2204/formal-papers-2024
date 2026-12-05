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

public import Papers.arxiv_2406_06722.EnergySpace
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Group.Basic
public import TauCeti.Analysis.Semigroups.Group.Generator

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.Analysis.Semigroups.Group.InverseSemigroups
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Linearized Evolution Semigroup and Group Well-Posedness (`lin-model`)

Constructs the linearized wave generator
$A_{\mathrm{lin}} = -(2c)^{-1}\Pi_0\partial_u^{-1}\Pi_0 \mathcal{L}$ on
$H^1_{\mathrm{per}}(\mathbb{T})$ with domain $H^2_{\mathrm{per}}(\mathbb{T})$, proves
m-dissipativity of $\pm J_\mu$ via Lax–Milgram and elliptic regularity of $\mathcal{L}_\mu$,
builds the strongly continuous one-parameter evolution group (`linWaveGroup`), proves global
existence and uniqueness of $C^0(\mathbb{R}, H^1_{\mathrm{per}}(\mathbb{T}))$ mild solutions to
`lin-model` (eq. 264), and shows invariance of the real-valued subspace `IsRealValued`.

## Main declarations
- `linDomain`, `linWavePrincipalOp`, `linWaveBoundedPert`, `linWaveGenerator`:
  domain $H^2_{\mathrm{per}}(\mathbb{T})$ and decomposition $A_{\mathrm{lin}} = J_\mu + B_\mu$.
- `isMDissipative_linWavePrincipalOp`, `isMDissipative_neg_linWavePrincipalOp`,
  `linWaveGroup`, `linWaveGroup_generator_eq`: Lumer–Phillips and bounded perturbation $C_0$-group
  construction for `lin-model`.
- `IsLinearizedWaveSolution`, `existsUnique_linearizedWaveSolution`, `linWaveGroup_solution`,
  `linWaveGroup_preserves_isRealValued`, `linWaveGroup_hasDerivAt`: global Cauchy well-posedness,
  real-valued invariance, and classical orbit differentiation.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lin-model` (eq. 264) and well-posedness in the proof of `theorem-2` (line 888).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti TauCeti.Semigroups
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosLwg : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Sobolev Embedding, Antiderivative, and Skew-Symmetry Helpers -/

private lemma inclusion_injective {s t : ℝ} (h : t ≤ s) :
    Function.Injective (CircleSobolev.inclusion (E := ℂ) h) := by
  intro a b hab
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simpa [CircleSobolev.coeff_inclusion] using congrArg (fun x : CircleSobolev t ℂ ↦ x.coeff n) hab

private lemma fourierPairing_zero_right {s : ℝ} (a : CircleSobolev s ℂ) :
    fourierPairing a (0 : CircleSobolev (-s) ℂ) = 0 := by
  rw [fourierPairing_def]; simp

private lemma invDerivZeroMean_derivative (a : CircleSobolev 1 ℂ) :
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean (CircleSobolev.derivative (2 * Real.pi)
        (show (0 : ℝ) + 1 ≤ 1 by norm_num) a)) = projZeroMean a := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean, CircleSobolev.coeff_derivative,
    coeff_projZeroMean, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hin : (Complex.I * (n : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    simp only [hn, ↓reduceIte]
    rw [← mul_assoc]
    have hfac : (Complex.I * (n : ℂ))⁻¹ *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      push_cast; field_simp [hpi, hin]
    rw [hfac, one_mul]

private lemma summable_fourierPairing_lwg (a : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    Summable fun n : ℤ ↦ a.coeff n * starRingEnd ℂ (b.coeff n) := by
  refine Summable.of_norm_bounded
    (((CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.add
      (CircleSobolev.hasSum_sq_weight_mul_norm_coeff b).summable).mul_left (1 / 2)) fun n ↦ ?_
  rw [norm_mul, starRingEnd_apply, norm_star]
  have hw := CircleSobolev.weight_mul_weight_neg 0 n
  set x := CircleSobolev.weight 0 n * ‖a.coeff n‖
  set y := CircleSobolev.weight (-0) n * ‖b.coeff n‖
  have hxy : ‖a.coeff n‖ * ‖b.coeff n‖ = x * y := by
    calc ‖a.coeff n‖ * ‖b.coeff n‖ = 1 * (‖a.coeff n‖ * ‖b.coeff n‖) := by ring
      _ = x * y := by rw [← hw]; dsimp [x, y]; ring
  rw [hxy]; nlinarith [sq_nonneg (x - y)]

private lemma fourierPairing_re_eq_tsum (a : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    (fourierPairing a b).re =
      (2 * Real.pi) * ∑' n : ℤ, (a.coeff n * starRingEnd ℂ (b.coeff n)).re := by
  rw [fourierPairing_def]
  have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum (summable_fourierPairing_lwg a b)]
  rfl

private lemma re_fourierPairing_derivative_self (u : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u)).re = 0 := by
  rw [fourierPairing_re_eq_tsum]
  have hterm : ∀ n : ℤ,
      ((CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u).coeff n *
        starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u).coeff n)).re =
      0 := fun n ↦ by
    simp only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, smul_eq_mul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hfac : 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) := by push_cast; field_simp [hpi]
    rw [hfac, mul_assoc (Complex.I * (n : ℂ)), Complex.mul_conj]
    have h1 : (n : ℂ) * (Complex.normSq (u.coeff n) : ℂ) =
        (((n : ℝ) * Complex.normSq (u.coeff n) : ℝ) : ℂ) := by push_cast; rfl
    rw [mul_assoc Complex.I (n : ℂ), h1, Complex.I_mul_re]
    simp
  simp_rw [hterm, tsum_zero, mul_zero]

private lemma re_fourierPairing_self_invDerivZeroMean (g : CircleSobolev 0 ℂ) :
    (fourierPairing g (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean g))).re = 0 := by
  rw [fourierPairing_re_eq_tsum]
  have hterm : ∀ n : ℤ,
      (g.coeff n * starRingEnd ℂ ((CircleSobolev.inclusion
        (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1) (invDerivZeroMean g)).coeff n)).re = 0 :=
    fun n ↦ by
      simp only [CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [hn, ↓reduceIte, map_mul, map_inv₀, Complex.conj_I, map_intCast]
        have hnorm : g.coeff n * starRingEnd ℂ (g.coeff n) = (Complex.normSq (g.coeff n) : ℂ) :=
          Complex.mul_conj _
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have h1 : g.coeff n * ((-Complex.I * (n : ℂ))⁻¹ * starRingEnd ℂ (g.coeff n)) =
            Complex.I * (((n : ℝ)⁻¹ * Complex.normSq (g.coeff n) : ℝ) : ℂ) := by
          calc g.coeff n * ((-Complex.I * (n : ℂ))⁻¹ * starRingEnd ℂ (g.coeff n))
              = (-Complex.I * (n : ℂ))⁻¹ * (g.coeff n * starRingEnd ℂ (g.coeff n)) := by ring
            _ = (-Complex.I * (n : ℂ))⁻¹ * (Complex.normSq (g.coeff n) : ℂ) := by rw [hnorm]
            _ = (Complex.I * (n : ℂ)⁻¹) * (Complex.normSq (g.coeff n) : ℂ) := by
                congr 1; field_simp [hnC]; simp
            _ = Complex.I * (((n : ℝ)⁻¹ * Complex.normSq (g.coeff n) : ℝ) : ℂ) := by
                push_cast; ring
        rw [h1, Complex.I_mul_re]; simp
  simp_rw [hterm, tsum_zero, mul_zero]

/-! ### Domain, Principal Operator, Bounded Perturbation, and Generator -/

/-- Domain $D(A_{\mathrm{lin}}) = H^2_{\mathrm{per}}(\mathbb{T}) \hookrightarrow
H^1_{\mathrm{per}}(\mathbb{T})$ of the linearized wave operator (`lin-model`, eq. 264). -/
@[expose] def linDomain {c : ℝ} (hc : c ∈ Ioo 1 cStar) : Submodule ℝ (H1EnergySpace hc) where
  carrier := { u | ∃ u₂ : CircleSobolev 2 ℂ,
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ = u.toSobolev }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ha hb ↦ by
    obtain ⟨u₂, hu⟩ := ha
    obtain ⟨v₂, hv⟩ := hb
    exact ⟨u₂ + v₂, by simp [hu, hv]⟩
  smul_mem' := fun r {a} ha ↦ by
    obtain ⟨u₂, hu⟩ := ha
    exact ⟨r • u₂, by simpa [H1EnergySpace.toSobolev_smul] using congrArg (r • ·) hu⟩

/-- Membership characterization for `linDomain`. -/
theorem mem_linDomain_iff {c : ℝ} {hc : c ∈ Ioo 1 cStar} {u : H1EnergySpace hc} :
    u ∈ linDomain hc ↔ ∃ u₂ : CircleSobolev 2 ℂ,
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ = u.toSobolev :=
  Iff.rfl

/-- Density of $H^2_{\mathrm{per}}(\mathbb{T})$ in `H1EnergySpace hc`. -/
theorem dense_linDomain {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    Dense (linDomain hc : Set (H1EnergySpace hc)) := by
  let S : Set (CircleSobolev 1 ℂ) := { a | (Function.support a.coeff).Finite }
  have hS : Dense S := CircleSobolev.dense_finite_support_coeff
  let E := H1EnergySpace.toSobolevEquiv hc
  have hsub : E.symm '' S ⊆ (linDomain hc : Set (H1EnergySpace hc)) := by
    rintro u ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, mem_linDomain_iff]
    refine ⟨∑ n ∈ ha.toFinset, CircleSobolev.single n (a.coeff n), ?_⟩
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have hcoeff_sum :
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (∑ m ∈ ha.toFinset, CircleSobolev.single m (a.coeff m))).coeff n =
        ∑ m ∈ ha.toFinset, (CircleSobolev.single (s := 2) m (a.coeff m)).coeff n := by
      simp [CircleSobolev.coeff_sum]
    rw [hcoeff_sum]
    have hEsymm : (E.symm a).toSobolev = a := by
      change E (E.symm a) = a
      exact E.apply_symm_apply a
    rw [hEsymm]
    by_cases hn : n ∈ ha.toFinset
    · rw [Finset.sum_eq_single n]
      · simp [CircleSobolev.coeff_single]
      · intro m _ hm; simp [CircleSobolev.coeff_single, hm.symm]
      · intro habs; exact absurd hn habs
    · have ha0 : a.coeff n = 0 := by
        simpa [S, Set.Finite.mem_toFinset, Function.mem_support] using hn
      rw [ha0]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [CircleSobolev.coeff_single, hmn.symm]
  exact Dense.mono hsub (E.symm.surjective.denseRange.dense_image E.symm.continuous hS)

/-- Principal skew-adjoint part
$J_\mu u = -(2c)^{-1}\Pi_0\partial_u^{-1}\Pi_0(\mathcal{L}_\mu u)$ on `linDomain hc`. -/
@[expose] noncomputable def linWavePrincipalOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    H1EnergySpace hc →ₗ.[ℝ] H1EnergySpace hc where
  domain := linDomain hc
  toFun :=
    { toFun := fun u ↦ ⟨-(2 * c)⁻¹ •
        CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (shiftedSlSobolevOp hc ((mem_linDomain_iff.mp u.2).choose)))⟩
      map_add' := fun u v ↦ by
        have hlift : (mem_linDomain_iff.mp (u + v).2).choose =
            (mem_linDomain_iff.mp u.2).choose + (mem_linDomain_iff.mp v.2).choose := by
          apply inclusion_injective (by norm_num : (1 : ℝ) ≤ 2)
          rw [map_add, (mem_linDomain_iff.mp u.2).choose_spec,
            (mem_linDomain_iff.mp v.2).choose_spec,
            (mem_linDomain_iff.mp (u + v).2).choose_spec]
          rfl
        apply H1EnergySpace.ext
        simp only [H1EnergySpace.toSobolev_add, hlift, map_add, smul_add]
      map_smul' := fun r u ↦ by
        have hlift : (mem_linDomain_iff.mp (r • u).2).choose =
            r • (mem_linDomain_iff.mp u.2).choose := by
          apply inclusion_injective (by norm_num : (1 : ℝ) ≤ 2)
          rw [ContinuousLinearMap.map_smul_of_tower, (mem_linDomain_iff.mp u.2).choose_spec,
            (mem_linDomain_iff.mp (r • u).2).choose_spec]
          rfl
        apply H1EnergySpace.ext
        simp only [H1EnergySpace.toSobolev_smul, hlift, ContinuousLinearMap.map_smul_of_tower,
          RingHom.id_apply]
        rw [smul_comm] }

/-- Domain of `linWavePrincipalOp hc` equals `linDomain hc`. -/
theorem linWavePrincipalOp_domain {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWavePrincipalOp hc).domain = linDomain hc := rfl

/-- Action of `linWavePrincipalOp hc` on $u_2 \in H^2_{\mathrm{per}}(\mathbb{T})$. -/
theorem linWavePrincipalOp_apply {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : (linWavePrincipalOp hc).domain) (u₂ : CircleSobolev 2 ℂ)
    (hu₂ : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ =
      (u : H1EnergySpace hc).toSobolev) :
    (linWavePrincipalOp hc u).toSobolev =
      -(2 * c)⁻¹ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (shiftedSlSobolevOp hc u₂)) := by
  have heq : (mem_linDomain_iff.mp u.2).choose = u₂ :=
    inclusion_injective (by norm_num : (1 : ℝ) ≤ 2)
      ((mem_linDomain_iff.mp u.2).choose_spec.trans hu₂.symm)
  change -(2 * c)⁻¹ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
    (invDerivZeroMean (shiftedSlSobolevOp hc (mem_linDomain_iff.mp u.2).choose)) = _
  rw [heq]

/-- Bounded perturbation $B_\mu u = \frac{\mu}{2c}\Pi_0\partial_u^{-1}\Pi_0 u$ on
`H1EnergySpace hc`. -/
@[expose] noncomputable def linWaveBoundedPert {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    H1EnergySpace hc →L[ℝ] H1EnergySpace hc :=
  let E := H1EnergySpace.toSobolevEquiv hc
  let inc01 : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev 0 ℂ :=
    (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)).restrictScalars ℝ
  let invD : CircleSobolev 0 ℂ →L[ℝ] CircleSobolev ((0 : ℝ) + 1) ℂ :=
    invDerivZeroMean.restrictScalars ℝ
  let inc1' : CircleSobolev ((0 : ℝ) + 1) ℂ →L[ℝ] CircleSobolev 1 ℂ :=
    (CircleSobolev.inclusion (E := ℂ) (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)).restrictScalars ℝ
  (slShiftMu hc / (2 * c)) • ((E.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc).comp
    (inc1'.comp (invD.comp (inc01.comp (E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)))))

/-- Action of `linWaveBoundedPert hc`. -/
theorem linWaveBoundedPert_apply {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : H1EnergySpace hc) :
    (linWaveBoundedPert hc u).toSobolev =
      (slShiftMu hc / (2 * c)) • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u.toSobolev)) := by
  change (H1EnergySpace.toSobolevEquiv hc) (linWaveBoundedPert hc u) = _
  dsimp only [linWaveBoundedPert]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rfl

/-- Linearized wave generator $A_{\mathrm{lin}} = J_\mu + B_\mu =
-(2c)^{-1}\Pi_0\partial_u^{-1}\Pi_0 \mathcal{L}$ on `H1EnergySpace hc`. -/
@[expose] noncomputable def linWaveGenerator {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    H1EnergySpace hc →ₗ.[ℝ] H1EnergySpace hc :=
  (linWaveBoundedPert hc : H1EnergySpace hc →ₗ[ℝ] H1EnergySpace hc) +ᵥ linWavePrincipalOp hc

/-- Domain of `linWaveGenerator hc` equals `linDomain hc`. -/
theorem linWaveGenerator_domain {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWaveGenerator hc).domain = linDomain hc := rfl

/-- Action of `linWaveGenerator hc` on $u_2 \in H^2_{\mathrm{per}}(\mathbb{T})$:
$A_{\mathrm{lin}} u = -(2c)^{-1}\Pi_0\partial_u^{-1}\Pi_0 \mathcal{L} u_2$. -/
theorem linWaveGenerator_apply {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : (linWaveGenerator hc).domain) (u₂ : CircleSobolev 2 ℂ)
    (hu₂ : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ =
      (u : H1EnergySpace hc).toSobolev) :
    (linWaveGenerator hc u).toSobolev =
      -(2 * c)⁻¹ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (slSobolevOp hc u₂)) := by
  change (((linWaveBoundedPert hc : H1EnergySpace hc →ₗ[ℝ] H1EnergySpace hc) +ᵥ
    linWavePrincipalOp hc) ⟨u.1, u.2⟩).toSobolev = _
  have hu_mem : (u : H1EnergySpace hc) ∈ (linWavePrincipalOp hc).domain := u.2
  rw [LinearPMap.vadd_apply]
  change (linWaveBoundedPert hc (u : H1EnergySpace hc) +
    linWavePrincipalOp hc ⟨(u : H1EnergySpace hc), hu_mem⟩).toSobolev = _
  rw [H1EnergySpace.toSobolev_add, linWaveBoundedPert_apply,
    linWavePrincipalOp_apply hc ⟨(u : H1EnergySpace hc), hu_mem⟩ u₂ hu₂]
  have h2c_ne : 2 * c ≠ 0 := by linarith [hc.1]
  have hu₂_0 :
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (u : H1EnergySpace hc).toSobolev =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂ := by
    rw [← hu₂, CircleSobolev.inclusion_inclusion]
  rw [hu₂_0, shiftedSlSobolevOp_def, map_add, ContinuousLinearMap.map_smul_of_tower,
    map_add, ContinuousLinearMap.map_smul_of_tower]
  set z := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
    (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂))
  rw [smul_add, smul_smul,
    show -(2 * c)⁻¹ * slShiftMu hc = -(slShiftMu hc / (2 * c)) by ring]
  rw [neg_smul (slShiftMu hc / (2 * c)) z]
  abel

/-! ### Skew-Symmetry, m-Dissipativity, and $C_0$-Group Construction -/

/-- Skew-symmetry $\langle J_\mu u, u \rangle_{H^1_\mu} = 0$ for all $u \in D(A_{\mathrm{lin}})$. -/
theorem inner_linWavePrincipalOp_self {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : (linWavePrincipalOp hc).domain) :
    ⟪linWavePrincipalOp hc u, (u : H1EnergySpace hc)⟫_ℝ = 0 := by
  obtain ⟨u₂, hu₂⟩ := mem_linDomain_iff.mp u.2
  rw [real_inner_comm, H1EnergySpace.inner_eq, ← hu₂, slEnergyPairing_inclusion]
  rw [linWavePrincipalOp_apply hc u u₂ hu₂, ContinuousLinearMap.map_smul_of_tower,
    fourierPairing_smul_right, Complex.re_ofReal_mul]
  have hre0 : (fourierPairing (shiftedSlSobolevOp hc u₂)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (shiftedSlSobolevOp hc u₂))))).re = 0 := by
    have hinc : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (shiftedSlSobolevOp hc u₂))) =
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (shiftedSlSobolevOp hc u₂)) :=
      CircleSobolev.inclusion_inclusion _ _ _
    rw [hinc]
    exact re_fourierPairing_self_invDerivZeroMean _
  rw [hre0, mul_zero]

private def ZeroMeanH1 {c : ℝ} (hc : c ∈ Ioo 1 cStar) : Submodule ℝ (H1EnergySpace hc) where
  carrier := { u | u.toSobolev.coeff 0 = 0 }
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change (a + b).toSobolev.coeff 0 = 0
    have ha0 : a.toSobolev.coeff 0 = 0 := ha
    have hb0 : b.toSobolev.coeff 0 = 0 := hb
    simp [ha0, hb0]
  smul_mem' := fun r {u} hu ↦ by
    change (r • u).toSobolev.coeff 0 = 0
    have hu0 : u.toSobolev.coeff 0 = 0 := hu
    simp [CircleSobolev.coeff_real_smul, hu0]

private lemma isClosed_zeroMeanH1 {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    IsClosed (ZeroMeanH1 hc : Set (H1EnergySpace hc)) := by
  let φ : H1EnergySpace hc →L[ℝ] ℂ :=
    ((CircleSobolev.coeffCLM (s := 1) (E := ℂ) 0).restrictScalars ℝ).comp
      (H1EnergySpace.toSobolevEquiv hc : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)
  have hpre : (ZeroMeanH1 hc : Set (H1EnergySpace hc)) = φ ⁻¹' {0} := by
    ext u
    change u.toSobolev.coeff 0 = 0 ↔ φ u = 0
    simp [φ, CircleSobolev.coeffCLM_apply]
    rfl
  rw [hpre]
  exact isClosed_singleton.preimage φ.continuous

private noncomputable instance instCompleteSpaceZeroMeanH1 {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    CompleteSpace (ZeroMeanH1 hc) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_zeroMeanH1 hc).isComplete

private lemma surj_sub_smul_linWavePrincipalOp {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ F : H1EnergySpace hc, ∃ u : (linWavePrincipalOp hc).domain,
      (u : H1EnergySpace hc) - σ • linWavePrincipalOp hc u = F := fun F ↦ by
  set z₀ : CircleSobolev 1 ℂ := CircleSobolev.single 0 (F.toSobolev.coeff 0)
  set F₀ : CircleSobolev 1 ℂ := projZeroMean F.toSobolev
  have hF_split : F.toSobolev = z₀ + F₀ := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    simp only [z₀, F₀, CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
      coeff_projZeroMean]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  have hF₀_coeff0 : F₀.coeff 0 = 0 := by simp [F₀]
  set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set inc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  set incNeg : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
    CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
  let E := H1EnergySpace.toSobolevEquiv hc
  let dPair : H1EnergySpace hc →ₗ[ℝ] H1EnergySpace hc →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (fourierPairing (d0 u.toSobolev) (incNeg v.toSobolev)).re
          map_add' := fun v₁ v₂ ↦ by
            simp only [H1EnergySpace.toSobolev_add, map_add, fourierPairing_add_right,
              Complex.add_re]
          map_smul' := fun r v ↦ by
            simp only [H1EnergySpace.toSobolev_smul, ContinuousLinearMap.map_smul_of_tower,
              fourierPairing_smul_right, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          H1EnergySpace.toSobolev_add, map_add, fourierPairing_add_left, Complex.add_re]
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          H1EnergySpace.toSobolev_smul, ContinuousLinearMap.map_smul_of_tower,
          fourierPairing_smul_left, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  have hdPair_bound : ∃ C ≥ 0, ∀ u v : H1EnergySpace hc, |dPair u v| ≤ C * ‖u‖ * ‖v‖ := by
    refine ⟨(2 * Real.pi) * ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ ^ 2, by positivity,
      fun u v ↦ ?_⟩
    change |(fourierPairing (d0 u.toSobolev) (incNeg v.toSobolev)).re| ≤ _
    have hnorm : |(fourierPairing (d0 u.toSobolev) (incNeg v.toSobolev)).re| ≤
        (2 * Real.pi) * ‖d0 u.toSobolev‖ * ‖inc v.toSobolev‖ := by
      have heq := fourierPairing_re_eq_inner (d0 u.toSobolev) v.toSobolev
      have hinc_eq : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v.toSobolev =
          incNeg v.toSobolev := rfl
      rw [hinc_eq] at heq
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (inc v.toSobolev) (d0 u.toSobolev)
      have hre_le : |(inner ℂ (inc v.toSobolev) (d0 u.toSobolev)).re| ≤
          ‖inner ℂ (inc v.toSobolev) (d0 u.toSobolev)‖ := Complex.abs_re_le_norm _
      rw [heq, abs_mul, abs_of_pos Real.two_pi_pos]
      calc (2 * Real.pi) * |(inner ℂ (inc v.toSobolev) (d0 u.toSobolev)).re|
          ≤ (2 * Real.pi) * (‖inc v.toSobolev‖ * ‖d0 u.toSobolev‖) := by
            gcongr; exact hre_le.trans hcs
        _ = (2 * Real.pi) * ‖d0 u.toSobolev‖ * ‖inc v.toSobolev‖ := by ring
    have hu1 : ‖d0 u.toSobolev‖ ≤ ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖u‖ := by
      have hu_d : ‖d0 u.toSobolev‖ ≤ ‖u.toSobolev‖ := by
        calc ‖d0 u.toSobolev‖ ≤ 2 * Real.pi / (2 * Real.pi) * ‖u.toSobolev‖ :=
              CircleSobolev.norm_derivative_le _ _ _
          _ = ‖u.toSobolev‖ := by rw [div_self Real.two_pi_pos.ne', one_mul]
      exact hu_d.trans ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).le_opNorm u)
    have hv1 : ‖inc v.toSobolev‖ ≤ ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖v‖ :=
      (CircleSobolev.norm_inclusion_le _ _).trans
        ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).le_opNorm v)
    calc |(fourierPairing (d0 u.toSobolev) (incNeg v.toSobolev)).re|
        ≤ (2 * Real.pi) * ‖d0 u.toSobolev‖ * ‖inc v.toSobolev‖ := hnorm
      _ ≤ (2 * Real.pi) * (‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖u‖) *
            (‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖v‖) := by gcongr
      _ = (2 * Real.pi) * ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ ^ 2 * ‖u‖ * ‖v‖ := by
          ring
  obtain ⟨Cd, hCd_nn, hd_le⟩ := hdPair_bound
  let B₀ : ZeroMeanH1 hc →ₗ[ℝ] ZeroMeanH1 hc →ₗ[ℝ] ℝ :=
    { toFun := fun u₀ ↦
        { toFun := fun v₀ ↦ ⟪(u₀ : H1EnergySpace hc), (v₀ : H1EnergySpace hc)⟫_ℝ +
            (σ * (2 * c)) * dPair u₀ v₀
          map_add' := fun v₁ v₂ ↦ by
            change ⟪(u₀ : H1EnergySpace hc),
                (v₁ : H1EnergySpace hc) + (v₂ : H1EnergySpace hc)⟫_ℝ +
              (σ * (2 * c)) * dPair u₀ ((v₁ : H1EnergySpace hc) + (v₂ : H1EnergySpace hc)) = _
            rw [inner_add_right, map_add]; ring
          map_smul' := fun r v ↦ by
            change ⟪(u₀ : H1EnergySpace hc), r • (v : H1EnergySpace hc)⟫_ℝ +
              (σ * (2 * c)) * dPair u₀ (r • (v : H1EnergySpace hc)) =
              r * (⟪(u₀ : H1EnergySpace hc), (v : H1EnergySpace hc)⟫_ℝ +
                (σ * (2 * c)) * dPair u₀ (v : H1EnergySpace hc))
            rw [inner_smul_right, map_smul, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v₀
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
          inner_add_left, map_add]
        ring
      map_smul' := fun r u₀ ↦ by
        ext v₀
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
          inner_smul_left, starRingEnd_apply, star_trivial, map_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let B : ZeroMeanH1 hc →L[ℝ] ZeroMeanH1 hc →L[ℝ] ℝ :=
    B₀.mkContinuous₂ (1 + |σ * (2 * c)| * Cd) fun u₀ v₀ ↦ by
      change |⟪(u₀ : H1EnergySpace hc), (v₀ : H1EnergySpace hc)⟫_ℝ +
          (σ * (2 * c)) * dPair u₀ v₀| ≤ _
      calc |⟪(u₀ : H1EnergySpace hc), (v₀ : H1EnergySpace hc)⟫_ℝ +
              (σ * (2 * c)) * dPair u₀ v₀|
          ≤ |⟪(u₀ : H1EnergySpace hc), (v₀ : H1EnergySpace hc)⟫_ℝ| +
              |(σ * (2 * c)) * dPair u₀ v₀| := abs_add_le _ _
        _ ≤ ‖u₀‖ * ‖v₀‖ + |σ * (2 * c)| * (Cd * ‖u₀‖ * ‖v₀‖) := by
            gcongr
            · exact abs_real_inner_le_norm (u₀ : H1EnergySpace hc) (v₀ : H1EnergySpace hc)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_le u₀ v₀) (abs_nonneg _)
        _ = (1 + |σ * (2 * c)| * Cd) * ‖u₀‖ * ‖v₀‖ := by ring
  have hB_coerc : IsCoercive B := ⟨1, one_pos, fun u₀ ↦ by
    rw [one_mul, LinearMap.mkContinuous₂_apply]
    have h0 : dPair u₀ u₀ = 0 := re_fourierPairing_derivative_self (u₀ : H1EnergySpace hc).toSobolev
    change ‖u₀‖ * ‖u₀‖ ≤ ⟪(u₀ : H1EnergySpace hc), (u₀ : H1EnergySpace hc)⟫_ℝ +
      (σ * (2 * c)) * dPair u₀ u₀
    rw [h0, mul_zero, add_zero, real_inner_self_eq_norm_sq, sq]
    rfl⟩
  let ℓ : StrongDual ℝ (ZeroMeanH1 hc) :=
    { toFun := fun v₀ ↦ (σ * (2 * c)) * dPair ⟨F₀⟩ v₀ - ⟪⟨z₀⟩, (v₀ : H1EnergySpace hc)⟫_ℝ
      map_add' := fun v₁ v₂ ↦ by
        change (σ * (2 * c)) * dPair ⟨F₀⟩ ((v₁ : H1EnergySpace hc) + (v₂ : H1EnergySpace hc)) -
          ⟪⟨z₀⟩, (v₁ : H1EnergySpace hc) + (v₂ : H1EnergySpace hc)⟫_ℝ = _
        rw [map_add, inner_add_right]; ring
      map_smul' := fun r v₀ ↦ by
        change (σ * (2 * c)) * dPair ⟨F₀⟩ (r • (v₀ : H1EnergySpace hc)) -
          ⟪⟨z₀⟩, r • (v₀ : H1EnergySpace hc)⟫_ℝ =
          r * ((σ * (2 * c)) * dPair ⟨F₀⟩ (v₀ : H1EnergySpace hc) -
            ⟪⟨z₀⟩, (v₀ : H1EnergySpace hc)⟫_ℝ)
        rw [map_smul, inner_smul_right, smul_eq_mul]; ring
      cont := by
        have hcont_d : Continuous fun v₀ : ZeroMeanH1 hc ↦ dPair ⟨F₀⟩ v₀ := by
          have h1 : (fun v₀ : ZeroMeanH1 hc ↦ dPair ⟨F₀⟩ v₀) =
              fun v₀ : ZeroMeanH1 hc ↦
                (2 * Real.pi) * (inner ℂ (inc (v₀ : H1EnergySpace hc).toSobolev) (d0 F₀)).re :=
            funext fun v₀ ↦ fourierPairing_re_eq_inner (d0 F₀) (v₀ : H1EnergySpace hc).toSobolev
          rw [h1]
          exact continuous_const.mul (Complex.continuous_re.comp
            (((inc.restrictScalars ℝ).continuous.comp ((E : H1EnergySpace hc →L[ℝ]
              CircleSobolev 1 ℂ).continuous.comp continuous_subtype_val)).inner continuous_const))
        exact (continuous_const.mul hcont_d).sub
          (continuous_const.inner continuous_subtype_val) }
  obtain ⟨u₀, hu₀_eq⟩ := hB_coerc.exists_forall_eq ℓ
  set u₁ : H1EnergySpace hc := ⟨z₀⟩ + (u₀ : H1EnergySpace hc)
  have hprops := smoothWave_sl_coeff_props hc
  set mq0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
  set α : ℂ := (mq0 (inc u₁.toSobolev) + slShiftMu hc • inc u₁.toSobolev).coeff 0
  set f : CircleSobolev 0 ℂ := (σ * (2 * c)) • d0 (F₀ - u₀.1.toSobolev) + CircleSobolev.single 0 α
  have hpair_u₁ : ∀ v : H1EnergySpace hc,
      ⟪u₁, v⟫_ℝ = (fourierPairing f (incNeg v.toSobolev)).re := fun v ↦ by
    set vz : H1EnergySpace hc := ⟨CircleSobolev.single 0 (v.toSobolev.coeff 0)⟩
    set v₀_raw : H1EnergySpace hc := ⟨projZeroMean v.toSobolev⟩
    have hv₀_mem : v₀_raw ∈ ZeroMeanH1 hc := by simp [ZeroMeanH1, v₀_raw]
    set v₀ : ZeroMeanH1 hc := ⟨v₀_raw, hv₀_mem⟩
    have hv_split : v = vz + (v₀ : H1EnergySpace hc) := by
      apply H1EnergySpace.ext
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      simp only [H1EnergySpace.toSobolev_add, vz, v₀, v₀_raw, CircleSobolev.coeff_add,
        Pi.add_apply, CircleSobolev.coeff_single, coeff_projZeroMean]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]
    have hf_vz : (fourierPairing f (incNeg vz.toSobolev)).re = (2 * Real.pi) *
        (α * starRingEnd ℂ (v.toSobolev.coeff 0)).re := by
      rw [fourierPairing_re_eq_tsum]
      congr 1
      have hterm0 : f.coeff 0 = α := by
        dsimp only [f, d0]
        simp [CircleSobolev.coeff_derivative, CircleSobolev.coeff_single]
      have hinc0 : (incNeg vz.toSobolev).coeff 0 = v.toSobolev.coeff 0 := by
        dsimp only [incNeg, vz]
        rw [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, Pi.single_eq_same]
      rw [tsum_eq_single 0]
      · rw [hterm0, hinc0]
      · intro n hn
        have hincn : (incNeg vz.toSobolev).coeff n = 0 := by
          dsimp only [incNeg, vz]
          rw [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, Pi.single_eq_of_ne hn]
        rw [hincn, map_zero, mul_zero, Complex.zero_re]
    have hu₁_vz : ⟪u₁, vz⟫_ℝ =
        (2 * Real.pi) * (α * starRingEnd ℂ (v.toSobolev.coeff 0)).re := by
      rw [H1EnergySpace.inner_eq, slEnergyPairing_def]
      have hd_vz : d0 vz.toSobolev = 0 := by
        refine CircleSobolev.ext (funext fun n ↦ ?_)
        dsimp only [d0, vz]
        rw [CircleSobolev.coeff_derivative, CircleSobolev.coeff_single, CircleSobolev.coeff_zero,
          Pi.zero_apply, smul_eq_mul]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [Pi.single_eq_of_ne hn]
      have hinc0_zero :
          CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (d0 vz.toSobolev) = 0 := by
        rw [hd_vz, map_zero]
      rw [hinc0_zero, fourierPairing_zero_right, zero_add, fourierPairing_re_eq_tsum]
      congr 1
      have hinc_eq : ∀ n, (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) vz.toSobolev)).coeff n =
          (incNeg vz.toSobolev).coeff n := fun n ↦ by
        simp [incNeg, CircleSobolev.coeff_inclusion]
      rw [tsum_eq_single 0]
      · rw [hinc_eq 0]
        have hinc0 : (incNeg vz.toSobolev).coeff 0 = v.toSobolev.coeff 0 := by
          dsimp only [incNeg, vz]
          rw [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, Pi.single_eq_same]
        rw [hinc0]
      · intro n hn
        rw [hinc_eq n]
        have hincn : (incNeg vz.toSobolev).coeff n = 0 := by
          dsimp only [incNeg, vz]
          rw [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, Pi.single_eq_of_ne hn]
        rw [hincn, map_zero, mul_zero, Complex.zero_re]
    have hf_v₀ : (fourierPairing f (incNeg (v₀ : H1EnergySpace hc).toSobolev)).re =
        (σ * (2 * c)) * (dPair ⟨F₀⟩ v₀ - dPair u₀ v₀) := by
      have hsing : (fourierPairing (CircleSobolev.single 0 α)
          (incNeg (v₀ : H1EnergySpace hc).toSobolev)).re = 0 := by
        rw [fourierPairing_re_eq_tsum]
        have hsum0 : (∑' n : ℤ, ((CircleSobolev.single (s := 0) 0 α).coeff n *
            starRingEnd ℂ ((incNeg (v₀ : H1EnergySpace hc).toSobolev).coeff n)).re) = 0 := by
          have hv0 : (incNeg (v₀ : H1EnergySpace hc).toSobolev).coeff 0 = 0 := by
            have h0 : (v₀ : H1EnergySpace hc).toSobolev.coeff 0 = 0 := v₀.2
            simp [incNeg, CircleSobolev.coeff_inclusion, h0]
          rw [tsum_eq_single 0]
          · rw [hv0, map_zero, mul_zero, Complex.zero_re]
          · intro n hn; simp [CircleSobolev.coeff_single, hn]
        rw [hsum0, mul_zero]
      have hderiv : (fourierPairing ((σ * (2 * c)) • d0 (F₀ - (u₀ : H1EnergySpace hc).toSobolev))
          (incNeg (v₀ : H1EnergySpace hc).toSobolev)).re =
          (σ * (2 * c)) * (dPair ⟨F₀⟩ v₀ - dPair u₀ v₀) := by
        rw [fourierPairing_smul_left, map_sub,
          show d0 F₀ - d0 (u₀ : H1EnergySpace hc).toSobolev =
            d0 F₀ + (-1 : ℝ) • d0 (u₀ : H1EnergySpace hc).toSobolev by
            rw [neg_one_smul, sub_eq_add_neg],
          fourierPairing_add_left, fourierPairing_smul_left, Complex.re_ofReal_mul,
          Complex.add_re, Complex.re_ofReal_mul]
        dsimp [dPair]
        ring
      dsimp [f]
      rw [fourierPairing_add_left, Complex.add_re, hsing, add_zero]
      exact hderiv
    have hu₁_v₀ : ⟪u₁, (v₀ : H1EnergySpace hc)⟫_ℝ =
        (σ * (2 * c)) * (dPair ⟨F₀⟩ v₀ - dPair u₀ v₀) := by
      have hB := hu₀_eq v₀
      change B₀ u₀ v₀ = ℓ v₀ at hB
      dsimp [B₀, ℓ] at hB
      have hsplit : ⟪u₁, (v₀ : H1EnergySpace hc)⟫_ℝ =
          ⟪⟨z₀⟩, (v₀ : H1EnergySpace hc)⟫_ℝ +
          ⟪(u₀ : H1EnergySpace hc), (v₀ : H1EnergySpace hc)⟫_ℝ := by
        dsimp [u₁]; exact inner_add_left _ _ _
      linarith
    conv_lhs => rw [hv_split, inner_add_right, hu₁_vz, hu₁_v₀]
    conv_rhs =>
      rw [hv_split, H1EnergySpace.toSobolev_add, map_add, fourierPairing_add_right, Complex.add_re,
        hf_vz, hf_v₀]
  obtain ⟨u₂, hu₂_inc, hu₂_eq⟩ := exists_shiftedSlSobolevOp_eq_of_pairing hc u₁ f hpair_u₁
  have hu₁_mem : u₁ ∈ (linWavePrincipalOp hc).domain := mem_linDomain_iff.mpr ⟨u₂, hu₂_inc⟩
  refine ⟨⟨u₁, hu₁_mem⟩, ?_⟩
  apply H1EnergySpace.ext
  rw [H1EnergySpace.toSobolev_sub, H1EnergySpace.toSobolev_smul,
    linWavePrincipalOp_apply hc ⟨u₁, hu₁_mem⟩ u₂ hu₂_inc, hu₂_eq]
  have hsingle0 : invDerivZeroMean (CircleSobolev.single (s := 0) 0 α) = 0 := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    simp only [coeff_invDerivZeroMean, CircleSobolev.coeff_single, CircleSobolev.coeff_zero,
      Pi.zero_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h2c_ne : 2 * c ≠ 0 := by linarith [hc.1]
  have hinv_f : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean f) =
      (σ * (2 * c)) • (F₀ - (u₀ : H1EnergySpace hc).toSobolev) := by
    dsimp [f]
    rw [map_add, hsingle0, add_zero, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower, invDerivZeroMean_derivative]
    congr 1
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    simp only [coeff_projZeroMean, CircleSobolev.coeff_sub, Pi.sub_apply]
    have hu₀0 : (u₀ : H1EnergySpace hc).toSobolev.coeff 0 = 0 := u₀.2
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hu₀0, hF₀_coeff0]
    · simp [hn]
  have hinv_f' : ∀ h : (1 : ℝ) ≤ (0 : ℝ) + 1,
      CircleSobolev.inclusion h (invDerivZeroMean f) =
      (σ * (2 * c)) • (F₀ - (u₀ : H1EnergySpace hc).toSobolev) := fun _ ↦ hinv_f
  change u₁.toSobolev - σ • (-(2 * c)⁻¹ •
    (CircleSobolev.inclusion _ (invDerivZeroMean f))) = F.toSobolev
  rw [hinv_f', smul_smul, smul_smul,
    show σ * -(2 * c)⁻¹ * (σ * (2 * c)) = -(σ ^ 2 * ((2 * c)⁻¹ * (2 * c))) by ring,
    hσ_sq, inv_mul_cancel₀ h2c_ne, mul_one, neg_one_smul, sub_neg_eq_add, hF_split]
  dsimp [u₁]
  abel

/-- `linWavePrincipalOp hc` is m-dissipative on `H1EnergySpace hc`. -/
theorem isMDissipative_linWavePrincipalOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    IsMDissipative (linWavePrincipalOp hc) := by
  have hdiss : IsDissipative (linWavePrincipalOp hc) :=
    (isDissipative_iff_real_inner_nonpos _).mpr fun x ↦
      (inner_linWavePrincipalOp_self hc x).le
  refine hdiss.isMDissipative one_pos fun F ↦ ?_
  obtain ⟨u, hu⟩ := surj_sub_smul_linWavePrincipalOp hc 1 (Or.inl rfl) F
  exact ⟨u, by simpa only [one_smul] using hu⟩

/-- `-linWavePrincipalOp hc` is m-dissipative on `H1EnergySpace hc`. -/
theorem isMDissipative_neg_linWavePrincipalOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    IsMDissipative (-linWavePrincipalOp hc) := by
  have hdiss : IsDissipative (-linWavePrincipalOp hc) :=
    (isDissipative_iff_real_inner_nonpos _).mpr fun x ↦ by
      rw [LinearPMap.neg_apply, inner_neg_left, inner_linWavePrincipalOp_self hc x, neg_zero]
  refine hdiss.isMDissipative one_pos fun F ↦ ?_
  obtain ⟨u, hu⟩ := surj_sub_smul_linWavePrincipalOp hc (-1) (Or.inr rfl) F
  refine ⟨u, ?_⟩
  simpa only [one_smul, LinearPMap.neg_apply, neg_one_smul, sub_neg_eq_add] using hu

private noncomputable def linWaveGroupData {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    { U : StronglyContinuousGroup (H1EnergySpace hc) // U.generator = linWaveGenerator hc } :=
  let hS_pos :=
    (isMDissipative_linWavePrincipalOp hc).exists_stronglyContinuousSemigroup_generator_eq_vadd
      (dense_linDomain hc) (linWaveBoundedPert hc)
  let hS_neg :=
    (isMDissipative_neg_linWavePrincipalOp hc).exists_stronglyContinuousSemigroup_generator_eq_vadd
      (dense_linDomain hc) (-linWaveBoundedPert hc)
  let S_pos := hS_pos.choose
  let S_neg := hS_neg.choose
  have hgen_neg : S_neg.generator = -S_pos.generator := by
    rw [hS_pos.choose_spec.1, hS_neg.choose_spec.1]
    refine LinearPMap.ext rfl fun x hx hy ↦ ?_
    simp only [LinearPMap.vadd_apply, LinearPMap.neg_apply, ContinuousLinearMap.toLinearMap_neg,
      LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
    abel
  let hST := fun t ↦ StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg hgen_neg t
  let hTS := fun t ↦ StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg' hgen_neg t
  let U := S_pos.toGroupOfInverse S_neg hST hTS
  ⟨U, by
    rw [StronglyContinuousGroup.generator_def,
      StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup, hS_pos.choose_spec.1]
    rfl⟩

/-- Strongly continuous one-parameter evolution group on `H1EnergySpace hc` generated by
`linWaveGenerator hc`. -/
noncomputable def linWaveGroup {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    StronglyContinuousGroup (H1EnergySpace hc) :=
  (linWaveGroupData hc).1

/-- The infinitesimal generator of `linWaveGroup hc` equals `linWaveGenerator hc`. -/
theorem linWaveGroup_generator_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWaveGroup hc).generator = linWaveGenerator hc :=
  (linWaveGroupData hc).2

/-! ### Global Well-Posedness, Real-Valued Invariance, and Classical Differentiation -/

/-- Mild $C^0(\mathbb{R}, H^1_{\mathrm{per}}(\mathbb{T}))$ solution predicate for the
linearized local water-wave equation `lin-model` (eq. 264):
$2c(\hat{\eta}(t) - \hat{\eta}_0) =
-\Pi_0\partial_u^{-1}\Pi_0 \mathcal{L}\!\left(\int_0^t \hat{\eta}(s)\,ds\right)$
for all $t \in \mathbb{R}$. -/
def IsLinearizedWaveSolution {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₀ : CircleSobolev 1 ℂ) (u : ℝ → CircleSobolev 1 ℂ) : Prop :=
  Continuous u ∧ u 0 = u₀ ∧
    ∀ t : ℝ, ∃ w : CircleSobolev 2 ℂ,
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) w = (∫ s in (0 : ℝ)..t, u s) ∧
      (2 * c) • (u t - u₀) =
        -(CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc w)))

/-- Characterization of `IsLinearizedWaveSolution`. -/
theorem isLinearizedWaveSolution_iff {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₀ : CircleSobolev 1 ℂ) (u : ℝ → CircleSobolev 1 ℂ) :
    IsLinearizedWaveSolution hc u₀ u ↔
      Continuous u ∧ u 0 = u₀ ∧
        ∀ t : ℝ, ∃ w : CircleSobolev 2 ℂ,
          CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) w = (∫ s in (0 : ℝ)..t, u s) ∧
          (2 * c) • (u t - u₀) =
            -(CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
              (invDerivZeroMean (slSobolevOp hc w))) :=
  Iff.rfl

private lemma isLinearizedWaveSolution_iff_mild {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₀ : CircleSobolev 1 ℂ) (u : ℝ → CircleSobolev 1 ℂ) :
    IsLinearizedWaveSolution hc u₀ u ↔
      IsMildSolution (linWaveGenerator hc) ⟨u₀⟩ (fun t ↦ ⟨u t⟩) ∧
      IsMildSolution (-(linWaveGenerator hc)) ⟨u₀⟩ (fun t ↦ ⟨u (-t)⟩) := by
  let E := H1EnergySpace.toSobolevEquiv hc
  have hEsymm : ∀ a : CircleSobolev 1 ℂ, E.symm a = ⟨a⟩ := fun a ↦
    E.injective (E.apply_symm_apply a)
  have h2c_ne : 2 * c ≠ 0 := by linarith [hc.1]
  have hcont_iff : Continuous u ↔ Continuous (fun t ↦ (⟨u t⟩ : H1EnergySpace hc)) := by
    have heq : (fun t ↦ (⟨u t⟩ : H1EnergySpace hc)) = fun t ↦ E.symm (u t) :=
      funext fun t ↦ (hEsymm (u t)).symm
    rw [heq]
    exact ⟨fun h ↦ E.symm.continuous.comp h, fun h ↦ by
      have hc1 : Continuous (fun t ↦ E (E.symm (u t))) := E.continuous.comp h
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hc1⟩
  have hcont_iff_all : Continuous u ↔
      ContinuousOn (fun t ↦ (⟨u t⟩ : H1EnergySpace hc)) (Set.Ici 0) ∧
      ContinuousOn (fun t ↦ (⟨u (-t)⟩ : H1EnergySpace hc)) (Set.Ici 0) := by
    rw [hcont_iff]
    refine ⟨fun h ↦ ⟨h.continuousOn, (h.comp continuous_neg).continuousOn⟩, fun ⟨hp, hn⟩ ↦ ?_⟩
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hca : ContinuousWithinAt (fun s ↦ (⟨u (-s)⟩ : H1EnergySpace hc)) (Set.Ici 0) (-t) :=
        hn (-t) (show (0 : ℝ) ≤ -t by linarith)
      have hnbhd : Set.Ici (0 : ℝ) ∈ 𝓝 (-t) := Ici_mem_nhds (by linarith)
      have hc1 := (hca.continuousAt hnbhd).comp continuous_neg.continuousAt
      exact hc1.congr (Eventually.of_forall fun s ↦ by simp)
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨?_, hp 0 (le_refl 0)⟩
      have hca : ContinuousWithinAt (fun s ↦ (⟨u (-s)⟩ : H1EnergySpace hc)) (Set.Ici 0) (-0) := by
        simpa only [neg_zero] using hn 0 (le_refl 0)
      have hc1 : ContinuousWithinAt
          (fun x ↦ (⟨u (- -x)⟩ : H1EnergySpace hc)) (Iic 0) 0 :=
        hca.comp (continuous_neg.continuousWithinAt)
          (fun x (hx : x ∈ Iic (0 : ℝ)) ↦ show (0 : ℝ) ≤ -x from neg_nonneg.mpr hx)
      simpa only [neg_neg] using hc1
    · exact (hp t ht.le).continuousAt (Ici_mem_nhds ht)
  constructor
  · rintro ⟨hu_c, hu_0, hu_int⟩
    have hconts := hcont_iff_all.mp hu_c
    rw [isMildSolution_iff, isMildSolution_iff]
    refine ⟨⟨inferInstance, hconts.1, by simp [hu_0], fun t ht ↦ ?_⟩,
      ⟨inferInstance, hconts.2, by simp [hu_0], fun t ht ↦ ?_⟩⟩
    · obtain ⟨w, hw_inc, hw_eq⟩ := hu_int t
      have hint_eq : (∫ s in Set.Ioc 0 t, (⟨u s⟩ : H1EnergySpace hc)).toSobolev =
          ∫ s in (0 : ℝ)..t, u s := by
        rw [← intervalIntegral.integral_of_le ht]
        exact ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).intervalIntegral_comp_comm
          ((hconts.1.mono
            (by rw [Set.uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)).symm
      have hmem : (∫ s in Set.Ioc 0 t, (⟨u s⟩ : H1EnergySpace hc)) ∈
          (linWaveGenerator hc).domain :=
        mem_linDomain_iff.mpr ⟨w, hw_inc.trans hint_eq.symm⟩
      refine ⟨hmem, ?_⟩
      apply H1EnergySpace.ext
      rw [linWaveGenerator_apply hc ⟨_, hmem⟩ w (hw_inc.trans hint_eq.symm),
        H1EnergySpace.toSobolev_sub]
      have hscaled := congrArg ((2 * c)⁻¹ • ·) hw_eq
      rw [smul_smul, inv_mul_cancel₀ h2c_ne, one_smul, smul_neg] at hscaled
      rw [hscaled, neg_smul]
    · obtain ⟨w, hw_inc, hw_eq⟩ := hu_int (-t)
      have hint_eq : (∫ s in Set.Ioc 0 t, (⟨u (-s)⟩ : H1EnergySpace hc)).toSobolev =
          -(∫ τ in (0 : ℝ)..(-t), u τ) := by
        rw [← intervalIntegral.integral_of_le ht]
        have hcomp : (∫ s in (0 : ℝ)..t, (⟨u (-s)⟩ : H1EnergySpace hc)).toSobolev =
            ∫ s in (0 : ℝ)..t, u (-s) :=
          ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).intervalIntegral_comp_comm
            ((hconts.2.mono
              (by rw [Set.uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)).symm
        rw [hcomp, show (fun s : ℝ ↦ u (-s)) = fun s ↦ u ((-1 : ℝ) * s) from by
            ext s; simp,
          intervalIntegral.integral_comp_mul_left u (by norm_num : (-1 : ℝ) ≠ 0)]
        simp
      have hmem : (∫ s in Set.Ioc 0 t, (⟨u (-s)⟩ : H1EnergySpace hc)) ∈
          (-(linWaveGenerator hc)).domain :=
        mem_linDomain_iff.mpr ⟨-w, by rw [map_neg, hw_inc, ← hint_eq]⟩
      refine ⟨hmem, ?_⟩
      apply H1EnergySpace.ext
      rw [LinearPMap.neg_apply, H1EnergySpace.toSobolev_neg,
        linWaveGenerator_apply hc ⟨_, hmem⟩ (-w) (by rw [map_neg, hw_inc, ← hint_eq]),
        map_neg, map_neg, map_neg, smul_neg, neg_neg, H1EnergySpace.toSobolev_sub]
      have hscaled := congrArg ((2 * c)⁻¹ • ·) hw_eq
      rw [smul_smul, inv_mul_cancel₀ h2c_ne, one_smul, smul_neg] at hscaled
      rw [hscaled, neg_smul]
  · rintro ⟨hm_pos, hm_neg⟩
    refine ⟨hcont_iff_all.mpr ⟨hm_pos.continuousOn, hm_neg.continuousOn⟩,
      congrArg H1EnergySpace.toSobolev hm_pos.apply_zero, fun t ↦ ?_⟩
    rcases le_total 0 t with ht | ht
    · obtain ⟨hmem, heq⟩ := (isMildSolution_iff.mp hm_pos).2.2.2 t ht
      obtain ⟨w, hw⟩ := mem_linDomain_iff.mp hmem
      have hint_eq : (∫ s in Set.Ioc 0 t, (⟨u s⟩ : H1EnergySpace hc)).toSobolev =
          ∫ s in (0 : ℝ)..t, u s := by
        rw [← intervalIntegral.integral_of_le ht]
        exact ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).intervalIntegral_comp_comm
          ((hm_pos.continuousOn.mono
            (by rw [Set.uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)).symm
      refine ⟨w, hw.trans hint_eq, ?_⟩
      have heq' := congrArg (fun x : H1EnergySpace hc ↦ (2 * c) • x.toSobolev) heq
      rw [linWaveGenerator_apply hc ⟨_, hmem⟩ w hw, H1EnergySpace.toSobolev_sub,
        smul_smul, mul_neg, mul_inv_cancel₀ h2c_ne, neg_one_smul] at heq'
      convert heq'.symm
    · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
      obtain ⟨hmem, heq⟩ := (isMildSolution_iff.mp hm_neg).2.2.2 (-t) hnt
      obtain ⟨w, hw⟩ := mem_linDomain_iff.mp hmem
      have hint_eq : (∫ s in Set.Ioc 0 (-t), (⟨u (-s)⟩ : H1EnergySpace hc)).toSobolev =
          -(∫ τ in (0 : ℝ)..t, u τ) := by
        rw [← intervalIntegral.integral_of_le hnt]
        have hcomp : (∫ s in (0 : ℝ)..(-t), (⟨u (-s)⟩ : H1EnergySpace hc)).toSobolev =
            ∫ s in (0 : ℝ)..(-t), u (-s) :=
          ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).intervalIntegral_comp_comm
            ((hm_neg.continuousOn.mono
              (by rw [Set.uIcc_of_le hnt]; exact Icc_subset_Ici_self)).intervalIntegrable)).symm
        rw [hcomp, show (fun s : ℝ ↦ u (-s)) = fun s ↦ u ((-1 : ℝ) * s) from by
            ext s; simp,
          intervalIntegral.integral_comp_mul_left u (by norm_num : (-1 : ℝ) ≠ 0)]
        simp
      refine ⟨-w, by rw [map_neg, hw, hint_eq, neg_neg], ?_⟩
      have heq' := congrArg (fun x : H1EnergySpace hc ↦ (2 * c) • x.toSobolev) heq
      rw [LinearPMap.neg_apply, H1EnergySpace.toSobolev_neg,
        linWaveGenerator_apply hc ⟨_, hmem⟩ w hw, neg_smul, neg_neg,
        H1EnergySpace.toSobolev_sub, smul_smul, mul_inv_cancel₀ h2c_ne, one_smul] at heq'
      simp only [neg_neg, map_neg] at heq' ⊢
      convert heq'.symm

/-- Global orbit `t ↦ (linWaveGroup hc t ⟨u₀⟩).toSobolev` solves `IsLinearizedWaveSolution`. -/
theorem linWaveGroup_solution {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u₀ : CircleSobolev 1 ℂ) :
    IsLinearizedWaveSolution hc u₀ (fun t ↦ (linWaveGroup hc t ⟨u₀⟩).toSobolev) := by
  refine (isLinearizedWaveSolution_iff_mild hc u₀ _).mpr ⟨?_, ?_⟩
  · have hpos := (linWaveGroup hc).toSemigroup.isMildSolution_realOperator ⟨u₀⟩
    rw [← StronglyContinuousGroup.generator_def, linWaveGroup_generator_eq hc] at hpos
    rw [isMildSolution_iff] at hpos ⊢
    refine ⟨inferInstance, hpos.2.1.congr fun t ht ↦ ?_,
      by simp, fun t ht ↦ ?_⟩
    · simp [(linWaveGroup hc).toSemigroup_realOperator_of_nonneg ht]
    · have heq : (∫ s in Set.Ioc 0 t, (⟨(linWaveGroup hc s ⟨u₀⟩).toSobolev⟩ : H1EnergySpace hc)) =
          ∫ s in Set.Ioc 0 t, (linWaveGroup hc).toSemigroup.realOperator s ⟨u₀⟩ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [(linWaveGroup hc).toSemigroup_realOperator_of_nonneg hs.1.le]
      obtain ⟨hut, hmap⟩ := hpos.2.2.2 t ht
      refine ⟨heq ▸ hut, ?_⟩
      convert hmap using 1
      · congr 1; apply Subtype.ext; exact heq
      · simp [(linWaveGroup hc).toSemigroup_realOperator_of_nonneg ht]
  · have hneg := (linWaveGroup hc).reflect.toSemigroup.isMildSolution_realOperator ⟨u₀⟩
    rw [← StronglyContinuousGroup.generator_def ((linWaveGroup hc).reflect),
      (linWaveGroup hc).reflect_generator, linWaveGroup_generator_eq hc] at hneg
    rw [isMildSolution_iff] at hneg ⊢
    refine ⟨inferInstance, hneg.2.1.congr fun t ht ↦ ?_,
      by simp, fun t ht ↦ ?_⟩
    · simp [(linWaveGroup hc).reflect_toSemigroup_realOperator_of_nonneg ht]
    · have heq : (∫ s in Set.Ioc 0 t,
          (⟨(linWaveGroup hc (-s) ⟨u₀⟩).toSobolev⟩ : H1EnergySpace hc)) =
          ∫ s in Set.Ioc 0 t, (linWaveGroup hc).reflect.toSemigroup.realOperator s ⟨u₀⟩ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [(linWaveGroup hc).reflect_toSemigroup_realOperator_of_nonneg hs.1.le]
      obtain ⟨hut, hmap⟩ := hneg.2.2.2 t ht
      refine ⟨heq ▸ hut, ?_⟩
      convert hmap using 1
      · congr 1; apply Subtype.ext; exact heq
      · simp [(linWaveGroup hc).reflect_toSemigroup_realOperator_of_nonneg ht]

/-- Global existence and uniqueness of $C^0(\mathbb{R}, H^1_{\mathrm{per}}(\mathbb{T}))$ mild
solutions to the linearized local water-wave model `lin-model` (eq. 264). -/
theorem existsUnique_linearizedWaveSolution {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₀ : CircleSobolev 1 ℂ) :
    ∃! u : ℝ → CircleSobolev 1 ℂ, IsLinearizedWaveSolution hc u₀ u := by
  refine ⟨fun t ↦ (linWaveGroup hc t ⟨u₀⟩).toSobolev, linWaveGroup_solution hc u₀, fun u hu ↦ ?_⟩
  obtain ⟨hm_pos, hm_neg⟩ := (isLinearizedWaveSolution_iff_mild hc u₀ u).mp hu
  obtain ⟨hgrp_pos, hgrp_neg⟩ :=
    (isLinearizedWaveSolution_iff_mild hc u₀ _).mp (linWaveGroup_solution hc u₀)
  have hgen_pos : linWaveGenerator hc = (linWaveGroup hc).toSemigroup.generator := by
    rw [← StronglyContinuousGroup.generator_def, linWaveGroup_generator_eq hc]
  have hgen_neg : -(linWaveGenerator hc) = (linWaveGroup hc).reflect.toSemigroup.generator := by
    rw [← StronglyContinuousGroup.generator_def ((linWaveGroup hc).reflect),
      (linWaveGroup hc).reflect_generator, linWaveGroup_generator_eq hc]
  rw [hgen_pos] at hm_pos hgrp_pos
  rw [hgen_neg] at hm_neg hgrp_neg
  funext t
  rcases le_total 0 t with ht | ht
  · exact congrArg H1EnergySpace.toSobolev (hm_pos.unique hgrp_pos ht)
  · have heq' := congrArg H1EnergySpace.toSobolev (hm_neg.unique hgrp_neg (neg_nonneg.mpr ht))
    simpa only [neg_neg] using heq'

private noncomputable def conjSobolev {s : ℝ} : CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨fun n ↦ starRingEnd ℂ (a.coeff (-n)), by
        exact CircleSobolev.memℓp_of_forall_le (a := CircleSobolev.reflect a) (t := s) (C := 1)
          (c := fun n ↦ starRingEnd ℂ (a.coeff (-n))) fun n ↦ by
            rw [one_mul, CircleSobolev.coeff_reflect, starRingEnd_apply, norm_star]⟩
      map_add' := fun a b ↦ CircleSobolev.ext (funext fun n ↦ by simp)
      map_smul' := fun r a ↦ CircleSobolev.ext (funext fun n ↦ by
        simp [CircleSobolev.coeff_real_smul, Complex.real_smul]) }
    1 fun a ↦ by
      calc ‖(⟨fun n ↦ starRingEnd ℂ (a.coeff (-n)), _⟩ : CircleSobolev s ℂ)‖
          ≤ 1 * ‖CircleSobolev.reflect a‖ :=
            CircleSobolev.norm_le_of_forall_le (t := s) fun n ↦ by
              rw [one_mul]
              refine le_of_eq ?_
              change CircleSobolev.weight s n * ‖starRingEnd ℂ (a.coeff (-n))‖ =
                CircleSobolev.weight s n * ‖(CircleSobolev.reflect a).coeff n‖
              rw [CircleSobolev.coeff_reflect, starRingEnd_apply, norm_star]
        _ = 1 * ‖a‖ := by rw [(CircleSobolev.reflect (s := s) (E := ℂ)).norm_map]

private lemma coeff_conjSobolev {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (conjSobolev a).coeff n = starRingEnd ℂ (a.coeff (-n)) := rfl

private lemma isRealValued_iff_conjSobolev {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealValued a ↔ conjSobolev a = a := by
  rw [isRealValued_iff]
  constructor
  · intro h
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rw [coeff_conjSobolev, h n, starRingEnd_self_apply]
  · intro h n
    have hn := congrArg (fun x : CircleSobolev s ℂ ↦ x.coeff (-n)) h
    rw [coeff_conjSobolev, neg_neg] at hn
    rw [← hn]

private lemma conjSobolev_smoothMulOp {s : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : CircleSobolev s ℂ) :
    conjSobolev (smoothMulOp f hf hsm.continuous a) =
      smoothMulOp f hf hsm.continuous (conjSobolev a) := by
  let g := liftPeriodicContinuous f hf hsm.continuous
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ g (x : AddCircle (2 * Real.pi)) := by
    simpa [g, Function.comp_def] using Complex.ofRealCLM.contDiff.comp hsm
  have hsum := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hg_sm |s|
  have hfc_conj : ∀ m : ℤ, starRingEnd ℂ (fourierCoeff g (-m)) = fourierCoeff g m := fun m ↦ by
    rw [fourierCoeff_eq_intervalIntegral g (-m) 0, fourierCoeff_eq_intervalIntegral g m 0,
      zero_add, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    congr 1
    rw [← intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change starRingEnd ℂ (fourier (-(-m)) (x : AddCircle (2 * Real.pi)) *
        g (x : AddCircle (2 * Real.pi))) =
      fourier (-m) (x : AddCircle (2 * Real.pi)) * g (x : AddCircle (2 * Real.pi))
    rw [neg_neg, map_mul, fourier_neg, show g (x : AddCircle (2 * Real.pi)) = (f x : ℂ) from
      liftPeriodicContinuous_coe f hf hsm.continuous x, Complex.conj_ofReal]
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  dsimp only [g] at hsum hfc_conj
  rw [coeff_conjSobolev, smoothMulOp_def,
    CircleSobolev.coeff_mulFourierSeries hsum a (-n),
    CircleSobolev.coeff_mulFourierSeries hsum (conjSobolev a) n]
  have hs_sum : Summable fun m : ℤ ↦
      fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) m • a.coeff (-n - m) := by
    have h := ((CircleSobolev.hasSum_mulFourierSeries_apply hsum a).mapL
      (CircleSobolev.coeffCLM (-n))).summable
    simpa [CircleSobolev.coeffCLM_apply, CircleSobolev.coeff_smul,
      CircleSobolev.coeff_shift] using h
  have hconj : starRingEnd ℂ
      (∑' m : ℤ, fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) m •
        a.coeff (-n - m)) =
      ∑' m : ℤ, starRingEnd ℂ
        (fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) m • a.coeff (-n - m)) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hs_sum.hasSum).tsum_eq.symm
  rw [hconj, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, coeff_conjSobolev, smul_eq_mul]
  rw [map_mul, hfc_conj m, show -n - -m = m - n by ring, neg_sub]

/-- The linearized evolution group `linWaveGroup hc` preserves real-valued Sobolev functions
(`IsRealValued`). -/
theorem linWaveGroup_preserves_isRealValued {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u₀ : H1EnergySpace hc} (hu₀ : IsRealValued u₀.toSobolev) (t : ℝ) :
    IsRealValued (linWaveGroup hc t u₀).toSobolev := by
  let E := H1EnergySpace.toSobolevEquiv hc
  let conjE : H1EnergySpace hc →L[ℝ] H1EnergySpace hc :=
    (E.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc).comp
      (conjSobolev.comp (E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ))
  have hconjE_apply : ∀ x : H1EnergySpace hc, (conjE x).toSobolev = conjSobolev x.toSobolev := by
    intro x
    change E (E.symm (conjSobolev (E x))) = _
    rw [E.apply_symm_apply]
    rfl
  have hconj_dom : ∀ u : H1EnergySpace hc, u ∈ linDomain hc → conjE u ∈ linDomain hc := by
    rintro u ⟨u₂, hu₂⟩
    refine ⟨conjSobolev u₂, CircleSobolev.ext (funext fun n ↦ ?_)⟩
    rw [hconjE_apply, CircleSobolev.coeff_inclusion, coeff_conjSobolev, coeff_conjSobolev, ← hu₂,
      CircleSobolev.coeff_inclusion]
  have hconj_comm_gen : ∀ u : (linWaveGenerator hc).domain,
      (hmem : conjE (u : H1EnergySpace hc) ∈ (linWaveGenerator hc).domain) →
      linWaveGenerator hc ⟨conjE (u : H1EnergySpace hc), hmem⟩ = conjE (linWaveGenerator hc u) := by
    intro u hmem
    obtain ⟨u₂, hu₂⟩ := mem_linDomain_iff.mp u.2
    have hcu₂ : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (conjSobolev u₂) =
        (conjE (u : H1EnergySpace hc)).toSobolev := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      rw [hconjE_apply, CircleSobolev.coeff_inclusion, coeff_conjSobolev, coeff_conjSobolev, ← hu₂,
        CircleSobolev.coeff_inclusion]
    apply H1EnergySpace.ext
    rw [linWaveGenerator_apply hc ⟨conjE (u : H1EnergySpace hc), hmem⟩ (conjSobolev u₂) hcu₂,
      hconjE_apply, linWaveGenerator_apply hc u u₂ hu₂]
    have hprops := smoothWave_sl_coeff_props hc
    have hL_comm : slSobolevOp hc (conjSobolev u₂) = conjSobolev (slSobolevOp hc u₂) := by
      have hL1 : CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
          (conjSobolev u₂) =
          conjSobolev (CircleSobolev.derivative (2 * Real.pi)
            (show (1 : ℝ) + 1 ≤ 2 by norm_num) u₂) := by
        refine CircleSobolev.ext (funext fun m ↦ ?_)
        simp only [CircleSobolev.coeff_derivative, coeff_conjSobolev, smul_eq_mul, map_mul,
          map_div₀, Complex.conj_I, map_intCast, Complex.conj_ofReal, map_ofNat]
        push_cast; ring
      have hL2 : smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
          hprops.2.2.2.2.2.1.continuous
          (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
            (conjSobolev u₂)) =
          conjSobolev (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
            hprops.2.2.2.2.2.1.continuous
            (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num) u₂)) := by
        rw [hL1, conjSobolev_smoothMulOp hprops.2.2.2.1 hprops.2.2.2.2.2.1]
      have hL3 : CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
          (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
            hprops.2.2.2.2.2.1.continuous
            (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
              (conjSobolev u₂))) =
          conjSobolev (CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
            (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
              hprops.2.2.2.2.2.1.continuous
              (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num) u₂))) := by
        rw [hL2]
        refine CircleSobolev.ext (funext fun m ↦ ?_)
        simp only [CircleSobolev.coeff_derivative, coeff_conjSobolev, smul_eq_mul, map_mul,
          map_div₀, Complex.conj_I, map_intCast, Complex.conj_ofReal, map_ofNat]
        push_cast; ring
      have hL4 : smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (conjSobolev u₂)) =
          conjSobolev (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
            hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂)) := by
        have hinc_c : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (conjSobolev u₂) =
            conjSobolev (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂) :=
          CircleSobolev.ext (funext fun m ↦ by
            simp [CircleSobolev.coeff_inclusion, coeff_conjSobolev])
        rw [hinc_c, conjSobolev_smoothMulOp hprops.2.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2.2.2.1]
      rw [slSobolevOp_def, slSobolevOp_def, map_add, map_neg, hL3, hL4]
    rw [hL_comm]
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    simp only [CircleSobolev.coeff_real_smul, CircleSobolev.coeff_inclusion, coeff_conjSobolev,
      Pi.smul_apply, Complex.real_smul, coeff_invDerivZeroMean]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, neg_eq_zero, ↓reduceIte, map_mul, map_inv₀, Complex.conj_I,
        map_intCast, Complex.conj_ofReal]
      push_cast; ring
  have hcomm_orbit : ∀ x : H1EnergySpace hc, ∀ s : ℝ,
      conjE (linWaveGroup hc s x) = linWaveGroup hc s (conjE x) := fun x s ↦ by
    let U := linWaveGroup hc
    have hgen_eq : U.toSemigroup.generator = linWaveGenerator hc := by
      rw [← StronglyContinuousGroup.generator_def, linWaveGroup_generator_eq hc]
    have hrefl_eq : U.reflect.toSemigroup.generator = -(linWaveGenerator hc) := by
      rw [← StronglyContinuousGroup.generator_def U.reflect, U.reflect_generator,
        linWaveGroup_generator_eq hc]
    rcases le_total 0 s with hs | hs
    · have hm1 : IsMildSolution U.toSemigroup.generator (conjE x)
          (fun r ↦ conjE (U.toSemigroup.realOperator r x)) := by
        have hm0 := U.toSemigroup.isMildSolution_realOperator x
        rw [isMildSolution_iff]
        refine ⟨inferInstance, conjE.continuous.comp_continuousOn hm0.continuousOn,
          by simp, fun r hr ↦ ?_⟩
        obtain ⟨hut, hmap⟩ := (isMildSolution_iff.mp hm0).2.2.2 r hr
        have hint : (∫ τ in Set.Ioc 0 r, conjE (U.toSemigroup.realOperator τ x)) =
            conjE (∫ τ in Set.Ioc 0 r, U.toSemigroup.realOperator τ x) :=
          conjE.integral_comp_comm ((hm0.continuousOn.mono
            (Set.uIcc_of_le hr ▸ Icc_subset_Ici_self)).intervalIntegrable.1)
        have hut' : (∫ τ in Set.Ioc 0 r, U.toSemigroup.realOperator τ x) ∈
            (linWaveGenerator hc).domain := hgen_eq ▸ hut
        have hdom_gen : (∫ τ in Set.Ioc 0 r, conjE (U.toSemigroup.realOperator τ x)) ∈
            (linWaveGenerator hc).domain := by
          rw [hint]; exact hconj_dom _ hut'
        have hdom : (∫ τ in Set.Ioc 0 r, conjE (U.toSemigroup.realOperator τ x)) ∈
            U.toSemigroup.generator.domain := hgen_eq.symm ▸ hdom_gen
        refine ⟨hdom, ?_⟩
        have h1 := hconj_comm_gen ⟨_, hut'⟩ (hconj_dom _ hut')
        have h2 : U.toSemigroup.generator ⟨_, hdom⟩ =
            linWaveGenerator hc ⟨conjE (∫ τ in Set.Ioc 0 r, U.toSemigroup.realOperator τ x),
              hconj_dom _ hut'⟩ :=
          (LinearPMap.congr_fun hgen_eq hdom hdom_gen).trans
            (by congr 1; exact Subtype.ext hint)
        have h3 : U.toSemigroup.generator ⟨_, hut⟩ = linWaveGenerator hc ⟨_, hut'⟩ :=
          LinearPMap.congr_fun hgen_eq hut hut'
        rw [h2, h1, ← h3, hmap, conjE.map_sub]
      have heq := hm1.unique (U.toSemigroup.isMildSolution_realOperator (conjE x)) hs
      simpa only [U.toSemigroup_realOperator_of_nonneg hs] using heq
    · have hns : 0 ≤ -s := neg_nonneg.mpr hs
      have hm1 : IsMildSolution U.reflect.toSemigroup.generator (conjE x)
          (fun r ↦ conjE (U.reflect.toSemigroup.realOperator r x)) := by
        have hm0 := U.reflect.toSemigroup.isMildSolution_realOperator x
        rw [isMildSolution_iff]
        refine ⟨inferInstance, conjE.continuous.comp_continuousOn hm0.continuousOn,
          by simp, fun r hr ↦ ?_⟩
        obtain ⟨hut, hmap⟩ := (isMildSolution_iff.mp hm0).2.2.2 r hr
        have hint : (∫ τ in Set.Ioc 0 r, conjE (U.reflect.toSemigroup.realOperator τ x)) =
            conjE (∫ τ in Set.Ioc 0 r, U.reflect.toSemigroup.realOperator τ x) :=
          conjE.integral_comp_comm ((hm0.continuousOn.mono
            (Set.uIcc_of_le hr ▸ Icc_subset_Ici_self)).intervalIntegrable.1)
        have hut' : (∫ τ in Set.Ioc 0 r, U.reflect.toSemigroup.realOperator τ x) ∈
            (linWaveGenerator hc).domain := by
          have := hrefl_eq ▸ hut
          rwa [LinearPMap.neg_domain] at this
        have hdom_neg : (∫ τ in Set.Ioc 0 r, conjE (U.reflect.toSemigroup.realOperator τ x)) ∈
            (-(linWaveGenerator hc)).domain := by
          rw [hint, LinearPMap.neg_domain]; exact hconj_dom _ hut'
        have hdom : (∫ τ in Set.Ioc 0 r, conjE (U.reflect.toSemigroup.realOperator τ x)) ∈
            U.reflect.toSemigroup.generator.domain := hrefl_eq.symm ▸ hdom_neg
        refine ⟨hdom, ?_⟩
        have h1 := hconj_comm_gen ⟨_, hut'⟩ (hconj_dom _ hut')
        have h2 : U.reflect.toSemigroup.generator ⟨_, hdom⟩ =
            (-(linWaveGenerator hc)) ⟨conjE (∫ τ in Set.Ioc 0 r,
              U.reflect.toSemigroup.realOperator τ x),
              by rw [LinearPMap.neg_domain]; exact hconj_dom _ hut'⟩ :=
          (LinearPMap.congr_fun hrefl_eq hdom hdom_neg).trans
            (by congr 1; exact Subtype.ext hint)
        have h3 : U.reflect.toSemigroup.generator ⟨_, hut⟩ =
            (-(linWaveGenerator hc)) ⟨_, by rw [LinearPMap.neg_domain]; exact hut'⟩ :=
          LinearPMap.congr_fun hrefl_eq hut (by rw [LinearPMap.neg_domain]; exact hut')
        calc U.reflect.toSemigroup.generator ⟨_, hdom⟩
            = (-(linWaveGenerator hc)) ⟨conjE (∫ τ in Set.Ioc 0 r,
                U.reflect.toSemigroup.realOperator τ x),
                by rw [LinearPMap.neg_domain]; exact hconj_dom _ hut'⟩ := h2
          _ = -linWaveGenerator hc ⟨conjE (∫ τ in Set.Ioc 0 r,
                U.reflect.toSemigroup.realOperator τ x), hconj_dom _ hut'⟩ :=
              LinearPMap.neg_apply _ _
          _ = -conjE (linWaveGenerator hc ⟨_, hut'⟩) := by rw [h1]
          _ = conjE (-linWaveGenerator hc ⟨_, hut'⟩) := (conjE.map_neg _).symm
          _ = conjE ((-(linWaveGenerator hc)) ⟨_, by rw [LinearPMap.neg_domain]; exact hut'⟩) := by
              rw [LinearPMap.neg_apply]
          _ = conjE (U.reflect.toSemigroup.generator ⟨_, hut⟩) := by rw [h3]
          _ = conjE (U.reflect.toSemigroup.realOperator r x - x) := by rw [hmap]
          _ = conjE (U.reflect.toSemigroup.realOperator r x) - conjE x := conjE.map_sub _ _
      have heq := hm1.unique (U.reflect.toSemigroup.isMildSolution_realOperator (conjE x)) hns
      simpa only [U.reflect_toSemigroup_realOperator_of_nonneg hns, neg_neg] using heq
  have hfix : conjE u₀ = u₀ := by
    apply H1EnergySpace.ext
    rw [hconjE_apply]
    exact (isRealValued_iff_conjSobolev u₀.toSobolev).mp hu₀
  refine (isRealValued_iff_conjSobolev _).mpr ?_
  have h1 := congrArg H1EnergySpace.toSobolev (hcomm_orbit u₀ t)
  rw [hconjE_apply, hfix] at h1
  exact h1

/-- Classical orbit invariance of `linDomain hc` under `linWaveGroup hc`. -/
theorem linWaveGroup_mem_linDomain {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u₀ : H1EnergySpace hc} (hu₀ : u₀ ∈ linDomain hc) (t : ℝ) :
    linWaveGroup hc t u₀ ∈ linDomain hc := by
  have hu₀' : u₀ ∈ (linWaveGroup hc).domain := by
    rw [← (linWaveGroup hc).generator_domain, linWaveGroup_generator_eq hc]
    exact hu₀
  have hm := (linWaveGroup hc).map_mem_domain ⟨u₀, hu₀'⟩ t
  change linWaveGroup hc t u₀ ∈ (linWaveGroup hc).domain at hm
  rwa [← (linWaveGroup hc).generator_domain, linWaveGroup_generator_eq hc] at hm

/-- Classical differentiability of `t ↦ linWaveGroup hc t u₀` for $u_0 \in D(A_{\mathrm{lin}})$. -/
theorem linWaveGroup_hasDerivAt {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u₀ : H1EnergySpace hc} (hu₀ : u₀ ∈ linDomain hc) (t : ℝ) :
    HasDerivAt (fun s ↦ linWaveGroup hc s u₀)
      (linWaveGenerator hc ⟨linWaveGroup hc t u₀, linWaveGenerator_domain hc ▸
        linWaveGroup_mem_linDomain hc hu₀ t⟩) t := by
  have hu₀' : u₀ ∈ (linWaveGroup hc).domain := by
    rw [← (linWaveGroup hc).generator_domain, linWaveGroup_generator_eq hc]
    exact hu₀
  have hd := (linWaveGroup hc).hasDerivAt ⟨u₀, hu₀'⟩ t
  have hgm := (linWaveGroup hc).generator_map ⟨u₀, hu₀'⟩ t
  rw [← hgm] at hd
  have hmem_gen : linWaveGroup hc t u₀ ∈ (linWaveGroup hc).generator.domain := by
    rw [(linWaveGroup hc).generator_domain]
    exact (linWaveGroup hc).map_mem_domain ⟨u₀, hu₀'⟩ t
  have hmem_lin : linWaveGroup hc t u₀ ∈ (linWaveGenerator hc).domain :=
    linWaveGenerator_domain hc ▸ linWaveGroup_mem_linDomain hc hu₀ t
  have hgen : (linWaveGroup hc).generator ⟨linWaveGroup hc t u₀, hmem_gen⟩ =
      linWaveGenerator hc ⟨linWaveGroup hc t u₀, hmem_lin⟩ :=
    LinearPMap.congr_fun (linWaveGroup_generator_eq hc) hmem_gen hmem_lin
  rwa [← hgen]

end Papers.arxiv_2406_06722
