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

public import Papers.arxiv_2406_06722.NonlocalModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Nonlocal Babenko Evolution Model, Conserved Quantities, and Action Variations

This module formalizes the Sobolev-space nonlocal Babenko evolution equation (`single-eq`), the
zero-mean constraint (`zero-mean-new`), the conserved momentum and mass (`momentum-new`,
`conserved-quantity`), and the first variation of the action functional $\Lambda_c$ (`action`,
`trav-Bab-eq`) from Section 1.1 of Spencer Locke and Dmitry E. Pelinovsky, *On smooth and peaked
traveling waves in a local model for shallow water waves* (`arXiv:2406.06722`).

## Main declarations

* `Papers.arxiv_2406_06722.nonlocalOpRHS`,
  `Papers.arxiv_2406_06722.SatisfiesNonlocalModel`: the nonlocal evolution model (`(1.1)`) in
  $H^1(\mathbb{T}; \mathbb{C})$ for $H^2$ solutions.
* `Papers.arxiv_2406_06722.IsNonlocalZeroMean`,
  `Papers.arxiv_2406_06722.nonlocalMomentum`, `Papers.arxiv_2406_06722.nonlocalMass`,
  `Papers.arxiv_2406_06722.nonlocalZeroMean_of_sol`,
  `Papers.arxiv_2406_06722.nonlocalMomentum_deriv_eq_zero`,
  `Papers.arxiv_2406_06722.nonlocalMass_deriv_eq_zero`: zero-mean invariant and conservation of
  momentum and mass along solutions.
* `Papers.arxiv_2406_06722.nonlocalAction`,
  `Papers.arxiv_2406_06722.hasDerivAt_nonlocalAction`,
  `Papers.arxiv_2406_06722.babenkoEq_of_first_variation`: directional derivative of the action
  functional $\Lambda_c$ and critical-point characterization of Babenko's traveling-wave equation.

## Source correspondence

* `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `\label{single-eq}`: `nonlocalOpRHS`, `SatisfiesNonlocalModel`.
  - `\label{zero-mean-new}`, `\label{conserved-quantity}`:
    `IsNonlocalZeroMean`, `nonlocalMomentum`, `nonlocalMass`, `nonlocalZeroMean_of_sol`,
    `nonlocalMomentum_deriv_eq_zero`, `nonlocalMass_deriv_eq_zero`.
  - `\label{action}`, `\label{trav-Bab-eq}`: `nonlocalAction`, `hasDerivAt_nonlocalAction`,
    `babenkoEq_of_first_variation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real TauCeti Topology

namespace Papers.arxiv_2406_06722

local instance instFactTwoPiPosNonlocalCons : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private def fpPairingReCLM {s : ℝ} :
    CircleSobolev s ℂ →L[ℝ] CircleSobolev (-s) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun a :=
        { toFun b := (fourierPairing a b).re
          map_add' b₁ b₂ := by
            simp only [fourierPairing_def, CircleSobolev.coeff_add, Pi.add_apply, map_add,
              mul_add, Summable.tsum_add (summable_coeff_mul_conj a b₁)
                (summable_coeff_mul_conj a b₂), Complex.add_re]
          map_smul' r b := by
            simp only [fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply,
              Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul]
            have hts : (∑' n : ℤ, a.coeff n * ((r : ℂ) * starRingEnd ℂ (b.coeff n))) =
                (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
              simp_rw [mul_left_comm (a.coeff _)]
              exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
            rw [hts, mul_left_comm, Complex.re_ofReal_mul] }
      map_add' a₁ a₂ := by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, fourierPairing_def,
          CircleSobolev.coeff_add, Pi.add_apply, add_mul,
          Summable.tsum_add (summable_coeff_mul_conj a₁ b) (summable_coeff_mul_conj a₂ b),
          mul_add, Complex.add_re]
      map_smul' r a := by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply,
          Complex.real_smul]
        have hts : (∑' n : ℤ, (r : ℂ) * a.coeff n * starRingEnd ℂ (b.coeff n)) =
            (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
          simp_rw [mul_assoc]
          exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
        rw [hts, mul_left_comm, Complex.re_ofReal_mul] }
    (2 * π) fun a b ↦ by
      change |(fourierPairing a b).re| ≤ (2 * π) * ‖a‖ * ‖b‖
      exact (Complex.abs_re_le_norm _).trans (norm_fourierPairing_le a b)

@[simp] private lemma fpPairingReCLM_apply {s : ℝ} (a : CircleSobolev s ℂ)
    (b : CircleSobolev (-s) ℂ) : fpPairingReCLM a b = (fourierPairing a b).re := rfl

private lemma hasDerivAt_fpPairingRe {s : ℝ} {f : ℝ → CircleSobolev s ℂ}
    {g : ℝ → CircleSobolev (-s) ℂ} {f' : CircleSobolev s ℂ} {g' : CircleSobolev (-s) ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ (fourierPairing (f τ) (g τ)).re)
      ((fourierPairing f' (g t)).re + (fourierPairing (f t) g').re) t :=
  (fpPairingReCLM.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

private lemma sobolevMul_single_zero {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) :
    sobolevMul hs a (CircleSobolev.single 0 1) = a := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [coeff_sobolevMul_apply, tsum_eq_single (0 : ℤ)]
  · simp [CircleSobolev.coeff_single]
  · intro m hm; simp [CircleSobolev.coeff_single, hm]

private lemma fourierPairing_add_right_nl {s : ℝ} (a : CircleSobolev s ℂ)
    (b₁ b₂ : CircleSobolev (-s) ℂ) :
    fourierPairing a (b₁ + b₂) = fourierPairing a b₁ + fourierPairing a b₂ := by
  simp only [fourierPairing_def, CircleSobolev.coeff_add, Pi.add_apply, map_add, mul_add,
    Summable.tsum_add (summable_coeff_mul_conj a b₁) (summable_coeff_mul_conj a b₂)]

private lemma fourierPairing_sub_right_nl {s : ℝ} (a : CircleSobolev s ℂ)
    (b₁ b₂ : CircleSobolev (-s) ℂ) :
    fourierPairing a (b₁ - b₂) = fourierPairing a b₁ - fourierPairing a b₂ := by
  simp only [fourierPairing_def, CircleSobolev.coeff_sub, Pi.sub_apply, map_sub, mul_sub,
    Summable.tsum_sub (summable_coeff_mul_conj a b₁) (summable_coeff_mul_conj a b₂)]

private lemma fourierPairing_rsmul_right_nl {s : ℝ} (r : ℝ) (a : CircleSobolev s ℂ)
    (b : CircleSobolev (-s) ℂ) :
    fourierPairing a (r • b) = (r : ℂ) * fourierPairing a b := by
  simp only [fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  have hts : (∑' n : ℤ, a.coeff n * ((r : ℂ) * starRingEnd ℂ (b.coeff n))) =
      (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
    simp_rw [mul_left_comm (a.coeff _)]
    exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
  rw [hts]; ring

private lemma fourierPairing_rsmul_left_nl {s : ℝ} (r : ℝ) (a : CircleSobolev s ℂ)
    (b : CircleSobolev (-s) ℂ) :
    fourierPairing (r • a) b = (r : ℂ) * fourierPairing a b := by
  simp only [fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul]
  have hts : (∑' n : ℤ, (r : ℂ) * a.coeff n * starRingEnd ℂ (b.coeff n)) =
      (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
    simp_rw [mul_assoc]
    exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
  rw [hts]; ring

private lemma fourierPairing_add_left_nl {s : ℝ} (a₁ a₂ : CircleSobolev s ℂ)
    (b : CircleSobolev (-s) ℂ) :
    fourierPairing (a₁ + a₂) b = fourierPairing a₁ b + fourierPairing a₂ b := by
  simp only [fourierPairing_def, CircleSobolev.coeff_add, Pi.add_apply, add_mul,
    Summable.tsum_add (summable_coeff_mul_conj a₁ b) (summable_coeff_mul_conj a₂ b), mul_add]

private lemma isRealValued_inclusion_nl {s t : ℝ} (h : t ≤ s) {a : CircleSobolev s ℂ}
    (ha : IsRealValued a) : IsRealValued (CircleSobolev.inclusion h a) := fun n ↦ by
  simpa [CircleSobolev.coeff_inclusion] using ha n

private lemma isRealValued_sub_nl {s : ℝ} {a b : CircleSobolev s ℂ} (ha : IsRealValued a)
    (hb : IsRealValued b) : IsRealValued (a - b) := fun n ↦ by
  simp only [CircleSobolev.coeff_sub, Pi.sub_apply, ha n, hb n, map_sub]

private lemma isRealValued_rsmul_nl (r : ℝ) {s : ℝ} {a : CircleSobolev s ℂ}
    (ha : IsRealValued a) : IsRealValued (r • a) := fun n ↦ by
  simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal, ha n]

/-- Right-hand side $(c^2 K_h - 1)\eta - \eta K_h \eta - \frac{1}{2} K_h(\eta^2)$ of the
nonlocal Babenko evolution model (`single-eq`, `trav-Bab-eq`) in $H^1(\mathbb{T})$. -/
@[expose] def nonlocalOpRHS (h c : ℝ) (η : CircleSobolev 2 ℂ) : CircleSobolev 1 ℂ :=
  c ^ 2 • opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η -
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η -
    sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
      (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η) -
    (1 / 2 : ℝ) •
      opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η)

theorem nonlocalOpRHS_def (h c : ℝ) (η : CircleSobolev 2 ℂ) :
    nonlocalOpRHS h c η =
      c ^ 2 • opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η -
        CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η -
        sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η) -
        (1 / 2 : ℝ) •
          opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η) := rfl

private lemma isRealValued_nonlocalOpRHS (h c : ℝ) {η : CircleSobolev 2 ℂ}
    (hη : IsRealValued η) : IsRealValued (nonlocalOpRHS h c η) := by
  dsimp [nonlocalOpRHS]
  refine isRealValued_sub_nl (isRealValued_sub_nl (isRealValued_sub_nl ?_ ?_) ?_) ?_
  · exact isRealValued_rsmul_nl _ (isRealValued_opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) hη)
  · exact isRealValued_inclusion_nl _ hη
  · exact isRealValued_sobolevMul _ (isRealValued_inclusion_nl _ hη)
      (isRealValued_opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) hη)
  · exact isRealValued_rsmul_nl _
      (isRealValued_opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (isRealValued_sobolevMul _ hη hη))

/-- The nonlocal Babenko evolution model (`single-eq`):
$2 c T_h^{-1} \partial_t \eta = (c^2 K_h - 1)\eta - \eta K_h \eta - \frac{1}{2} K_h(\eta^2)$
in $H^1(\mathbb{T})$. -/
def SatisfiesNonlocalModel (h c : ℝ) (η : ℝ → CircleSobolev 2 ℂ) : Prop :=
  ∀ t : ℝ, ∃ ηt : CircleSobolev 1 ℂ,
    HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      (2 * c) • opThInv h ηt = nonlocalOpRHS h c (η t)

/-- Characterization of `SatisfiesNonlocalModel`. -/
theorem satisfiesNonlocalModel_iff (h c : ℝ) (η : ℝ → CircleSobolev 2 ℂ) :
    SatisfiesNonlocalModel h c η ↔
      ∀ t : ℝ, ∃ ηt : CircleSobolev 1 ℂ,
        HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
          (2 * c) • opThInv h ηt = nonlocalOpRHS h c (η t) := Iff.rfl

/-- Zero-mean constraint $\langle \eta, 1 + K_h \eta \rangle_{L^2(\mathbb{T})} = 0$ for the
nonlocal evolution model (`zero-mean-new`). -/
def IsNonlocalZeroMean (h : ℝ) (η : CircleSobolev 2 ℂ) : Prop :=
  fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (CircleSobolev.single 0 1 + opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η)) = 0

/-- Conserved momentum $\mathrm{Re}\,\langle \eta, K_h \eta \rangle_{L^2(\mathbb{T})}$ of the
nonlocal evolution model (`momentum-new`, `conserved-quantity`). -/
def nonlocalMomentum (h : ℝ) (η : CircleSobolev 2 ℂ) : ℝ :=
  (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η))).re

/-- Conserved mass $\mathrm{Re}\,\langle \eta, 1 \rangle_{L^2(\mathbb{T})}$ of the nonlocal
evolution model (`conserved-quantity`). -/
def nonlocalMass (η : CircleSobolev 2 ℂ) : ℝ :=
  (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (CircleSobolev.single 0 1))).re

/-- Action functional $\Lambda_c(\eta) = \frac{1}{2}\mathrm{Re}\left[c^2\langle \eta, K_h\eta\rangle
- \langle \eta^2, 1 + K_h\eta\rangle\right]$ (`action`). -/
def nonlocalAction (h c : ℝ) (η : CircleSobolev 2 ℂ) : ℝ :=
  (1 / 2 : ℝ) * (c ^ 2 * (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η))).re -
    (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.single 0 1 + opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η))).re)

private lemma fourierPairing_eta_opKh_eq_coeff_zero (h : ℝ) {η : CircleSobolev 2 ℂ}
    (hη : IsRealValued η) :
    fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η)) =
      (2 * π : ℂ) * (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η)).coeff 0 := by
  rw [fourierPairing_def, coeff_sobolevMul_apply]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hK := isRealValued_opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) hη m
  simp only [Equiv.neg_apply, CircleSobolev.coeff_inclusion, zero_sub, hK, starRingEnd_self_apply]

/-- Taking the mean value of (`single-eq`) yields the zero-mean constraint `IsNonlocalZeroMean`
(`zero-mean-new`). -/
theorem nonlocalZeroMean_of_sol {h c : ℝ} {η : ℝ → CircleSobolev 2 ℂ}
    (h_real : ∀ t, IsRealValued (η t)) (h_sol : SatisfiesNonlocalModel h c η) (t : ℝ) :
    IsNonlocalZeroMean h (η t) := by
  obtain ⟨ηt, _, heq⟩ := h_sol t
  have h0 := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff 0) heq
  simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul, coeff_opThInv,
    ↓reduceIte, zero_mul, mul_zero, nonlocalOpRHS, CircleSobolev.coeff_sub, Pi.sub_apply,
    CircleSobolev.coeff_inclusion, coeff_opKh] at h0
  have h0' : (η t).coeff 0 + (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
      (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))).coeff 0 = 0 := by
    linear_combination h0
  have hs1 : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (η t))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1)) =
      (2 * π : ℂ) * (η t).coeff 0 := by
    rw [fourierPairing_def]; congr 1
    rw [tsum_eq_single (0 : ℤ)]
    · simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single]
    · intro m hm; simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, hm]
  have hs2 := fourierPairing_eta_opKh_eq_coeff_zero h (h_real t)
  have hinc_add : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (CircleSobolev.single 0 1 + opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) =
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1) +
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) := map_add _ _ _
  rw [IsNonlocalZeroMean, hinc_add, fourierPairing_add_right_nl, hs1, hs2, ← mul_add, h0',
    mul_zero]

/-- Conservation of momentum (`momentum-new`, `conserved-quantity`): along solutions of
(`single-eq`),
$c \frac{d}{dt} \mathrm{Re}\,\langle \eta, K_h \eta \rangle_{L^2(\mathbb{T})} = 0$. -/
theorem nonlocalMomentum_deriv_eq_zero {h c : ℝ} {η : ℝ → CircleSobolev 2 ℂ}
    (h_real : ∀ t, IsRealValued (η t)) (h_sol : SatisfiesNonlocalModel h c η) (t : ℝ) :
    c * deriv (fun s ↦ nonlocalMomentum h (η s)) t = 0 := by
  obtain ⟨ηt, hηt, heq⟩ := h_sol t
  let inc12R : CircleSobolev 2 ℂ →L[ℝ] CircleSobolev 1 ℂ :=
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).restrictScalars ℝ
  let inc01R : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev 0 ℂ :=
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).restrictScalars ℝ
  let opKhR : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev (-0) ℂ :=
    ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)).comp
      (opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1))).restrictScalars ℝ
  have h_fn : (fun s ↦ nonlocalMomentum h (η s)) =
      fun s ↦ (fourierPairing (inc01R (inc12R (η s))) (opKhR (inc12R (η s)))).re := by
    ext s; dsimp [nonlocalMomentum, inc01R, inc12R, opKhR]
    congr 1; simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opKh]
  have h_d1 : HasDerivAt (fun s ↦ inc01R (inc12R (η s))) (inc01R ηt) t :=
    inc01R.hasFDerivAt.comp_hasDerivAt t hηt
  have h_d2 : HasDerivAt (fun s ↦ opKhR (inc12R (η s))) (opKhR ηt) t :=
    opKhR.hasFDerivAt.comp_hasDerivAt t hηt
  have h_dm := hasDerivAt_fpPairingRe h_d1 h_d2
  have hsymm : (fourierPairing (inc01R (inc12R (η t))) (opKhR ηt)).re =
      (fourierPairing (inc01R ηt) (opKhR (inc12R (η t)))).re := by
    have hs := opKh_fourierPairing_symm (s := 0) h (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (by norm_num : -(0 : ℝ) + 1 ≤ 1) (inc12R (η t)) ηt
    have hs' : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (inc12R (η t)))
        (opKh h (by norm_num : -(0 : ℝ) + 1 ≤ 1) ηt) =
        fourierPairing (opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1) (inc12R (η t)))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηt) := hs.symm
    have hs_re : (fourierPairing (inc01R (inc12R (η t))) (opKhR ηt)).re =
        (fourierPairing (opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1) (inc12R (η t)))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηt)).re := by
      convert congrArg Complex.re hs' using 2
      simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, opKhR, inc01R, inc12R,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply, coeff_opKh]
    rw [hs_re]
    have hcomm := re_fourierPairing_symm
      (opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1) (inc12R (η t))) (inc01R ηt)
    convert hcomm using 2
    · simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, inc01R,
        ContinuousLinearMap.coe_restrictScalars']
    · simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, opKhR, inc01R, inc12R,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply, coeff_opKh]
  rw [← h_fn] at h_dm
  have hderiv : deriv (fun s ↦ nonlocalMomentum h (η s)) t =
      2 * (fourierPairing (inc01R ηt) (opKhR (inc12R (η t)))).re := by
    rw [h_dm.deriv, hsymm]; ring
  let ηu : CircleSobolev 1 ℂ :=
    CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
  have hop_eq : opKhR (inc12R (η t)) =
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have h1 := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n)
      (opKh_eq_opThInv_comp_derivative h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))
    simpa [opKhR, inc12R, ηu, CircleSobolev.coeff_inclusion, coeff_opThInv, coeff_opKh] using h1
  have hstep1 : c * deriv (fun s ↦ nonlocalMomentum h (η s)) t =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)))).re := by
    rw [hderiv, hop_eq]
    have hinc_sm : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt) =
        (2 * c) • inc01R ηt := ContinuousLinearMap.map_smul_of_tower _ _ _
    rw [hinc_sm, fourierPairing_rsmul_left_nl, Complex.re_ofReal_mul]; ring
  have hskew := opThInv_fourierPairing_skew h
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt))
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
  have hcomm_th : opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt)) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • opThInv h ηt) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    simp only [coeff_opThInv, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_real_smul,
      Pi.smul_apply, Complex.real_smul]
    ring
  have hskew_re :
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)))).re =
      -(fourierPairing (opThInv h
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re := by
    have h1 : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))) =
        -fourierPairing (opThInv h
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 * c) • ηt)))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)) := by
      have h0 := congrArg Neg.neg hskew.symm
      rw [neg_neg] at h0
      convert h0 using 2
    rw [h1, Complex.neg_re]
  rw [hskew_re, hcomm_th, heq] at hstep1
  rw [hstep1, neg_eq_zero]
  dsimp only [nonlocalOpRHS]
  have hsplit : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (c ^ 2 • opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) -
        CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t) -
        sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) -
        (1 / 2 : ℝ) • opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) =
      c ^ 2 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) -
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)) -
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))) -
        (1 / 2 : ℝ) • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) := by
    simp only [map_sub, ContinuousLinearMap.map_smul_of_tower]
  rw [hsplit]
  simp only [sub_eq_add_neg, fourierPairing_add_left_nl, Complex.add_re]
  have ht1 : (fourierPairing
      (c ^ 2 • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re = 0 := by
    rw [fourierPairing_rsmul_left_nl, Complex.re_ofReal_mul]
    have h0 : (fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re = 0 := by
      have hsym := re_fourierPairing_symm
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
      have hrec := re_fourierPairing_deriv_opKh_eq_zero h (η t)
      rw [hsym]
      convert hrec using 2;
        simp only [fourierPairing_def, CircleSobolev.coeff_inclusion,
          CircleSobolev.coeff_derivative, ηu]
    rw [h0, mul_zero]
  have ht2 : (fourierPairing
      (-CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re = 0 := by
    rw [← neg_one_smul ℝ, fourierPairing_rsmul_left_nl, Complex.re_ofReal_mul]
    have h0 : (fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re = 0 := by
      have hsym := re_fourierPairing_symm
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
      have hrec := re_fourierPairing_deriv_self
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
      rw [hsym]
      convert hrec using 2;
        simp only [fourierPairing_def, CircleSobolev.coeff_inclusion,
          CircleSobolev.coeff_derivative, ηu]
    rw [h0, mul_zero]
  have ht34 : (fourierPairing (-CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re +
      (fourierPairing (-((1 / 2 : ℝ) • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)))))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re = 0 := by
    let p₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
    let m₁ := sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁
      (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))
    have hprod_deriv : CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) =
        (2 : ℝ) • sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu := by
      have hder := derivative_sobolevMul (ht := (by norm_num : (1 / 2 : ℝ) < 1))
        (h := (by norm_num : (1 : ℝ) + 1 ≤ 2)) (η t) (η t)
      rw [hder, sobolevMul_comm _ ηu p₁, two_smul ℝ]
    have hop_q : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) =
        (2 : ℝ) • opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu)) := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      have h1 := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n)
        (opKh_eq_opThInv_comp_derivative h (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)))
      have h2 := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n) hprod_deriv
      simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_real_smul, Pi.smul_apply,
        Complex.real_smul, coeff_opKh, coeff_opThInv] at h1 h2 ⊢
      rw [h1, h2]
      push_cast; ring
    have h_t3 : (fourierPairing (-CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) m₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re =
        -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) m₁)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηu)).re := by
      rw [← neg_one_smul ℝ, fourierPairing_rsmul_left_nl, Complex.re_ofReal_mul]
      simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, neg_mul, one_mul]
    have h_t4 : (fourierPairing (-((1 / 2 : ℝ) • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)))))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re =
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))).re := by
      rw [← neg_one_smul ℝ, fourierPairing_rsmul_left_nl, fourierPairing_rsmul_left_nl,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, hop_q, fourierPairing_rsmul_left_nl,
        Complex.re_ofReal_mul]
      have hskew2 := opThInv_fourierPairing_skew h
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
      have hop_eta : opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu) =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) := by
        refine CircleSobolev.ext (funext fun n ↦ ?_)
        have h1 := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n)
          (opKh_eq_opThInv_comp_derivative h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))
        simpa [CircleSobolev.coeff_inclusion, coeff_opThInv, coeff_opKh, ηu] using h1.symm
      have hskew2_re : (fourierPairing
          (opThInv h (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu)))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu))).re =
          -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
              (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu))
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
              (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))).re := by
        have hs0 := congrArg Complex.re hskew2
        rw [Complex.neg_re] at hs0
        convert hs0 using 2
        rw [hop_eta]; simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
      rw [hskew2_re]
      ring
    have hmul_shift := fourierPairing_sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1) (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) p₁ ηu
      (isRealValued_inclusion_nl _ (h_real t))
    have hm1_comm : m₁ =
        sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) p₁ :=
      sobolevMul_comm _ p₁ (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))
    have hp1_comm : sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu =
        sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) ηu p₁ :=
      sobolevMul_comm _ p₁ ηu
    have hsym_mul : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) m₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηu)).re =
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))).re := by
      have hsym := re_fourierPairing_symm
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) m₁)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
      have h1 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) m₁))).re =
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) p₁ ηu))
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
              (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))).re := by
        rw [hm1_comm, hp1_comm]
        convert congrArg Complex.re hmul_shift using 2
        simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
      convert hsym.trans h1 using 2
      simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
    rw [h_t3, h_t4, hsym_mul, neg_add_cancel]
  rw [ht1, ht2, zero_add, zero_add, ht34]

/-- Conservation of mass (`conserved-quantity`): along solutions of (`single-eq`) with $c \ne 0$,
$\frac{d}{dt} \mathrm{Re}\,\langle \eta, 1 \rangle_{L^2(\mathbb{T})} = 0$. -/
theorem nonlocalMass_deriv_eq_zero {h c : ℝ} (hc : c ≠ 0) {η : ℝ → CircleSobolev 2 ℂ}
    (h_real : ∀ t, IsRealValued (η t)) (h_sol : SatisfiesNonlocalModel h c η) (t : ℝ) :
    deriv (fun s ↦ nonlocalMass (η s)) t = 0 := by
  have h_eq : (fun s ↦ nonlocalMass (η s)) = fun s ↦ -nonlocalMomentum h (η s) := by
    ext s
    have hzm := nonlocalZeroMean_of_sol h_real h_sol s
    dsimp [IsNonlocalZeroMean] at hzm
    have hinc_add : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.single 0 1 + opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η s)) =
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (CircleSobolev.single 0 1) +
          CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η s)) := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      simp [CircleSobolev.coeff_inclusion]
    rw [hinc_add, fourierPairing_add_right_nl] at hzm
    have hre := congrArg Complex.re hzm
    rw [Complex.add_re, Complex.zero_re] at hre
    dsimp [nonlocalMass, nonlocalMomentum]
    linarith
  have hmom : deriv (fun s ↦ nonlocalMomentum h (η s)) t = 0 :=
    mul_eq_zero.mp (nonlocalMomentum_deriv_eq_zero h_real h_sol t) |>.resolve_left hc
  rw [h_eq]; change deriv (-fun s ↦ nonlocalMomentum h (η s)) t = 0
  rw [deriv.neg, hmom, neg_zero]

/-- Directional variational derivative of the action $\Lambda_c$ (`action`) along
$\eta + \varepsilon \delta$:
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \Lambda_c(\eta + \varepsilon \delta) =
\mathrm{Re}\,\langle \delta, (c^2 K_h - 1)\eta - \eta K_h \eta - \frac{1}{2} K_h(\eta^2)
\rangle_{L^2(\mathbb{T})}$. -/
theorem hasDerivAt_nonlocalAction (h c : ℝ) {η : CircleSobolev 2 ℂ} (δ : CircleSobolev 2 ℂ)
    (hη : IsRealValued η) :
    HasDerivAt (fun ε : ℝ ↦ nonlocalAction h c (η + ε • δ))
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (nonlocalOpRHS h c η))).re 0 := by
  let inc02 : CircleSobolev 2 ℂ →L[ℝ] CircleSobolev 0 ℂ :=
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).restrictScalars ℝ
  let incNeg1 : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev (-0) ℂ :=
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)).restrictScalars ℝ
  let oneNeg : CircleSobolev (-0) ℂ := incNeg1 (CircleSobolev.single 0 1)
  let kOp : CircleSobolev 2 ℂ →L[ℝ] CircleSobolev (-0) ℂ :=
    incNeg1.comp ((opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)).restrictScalars ℝ)
  let m2 (a b : CircleSobolev 2 ℂ) : CircleSobolev 0 ℂ :=
    inc02 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) a b)
  let a₀ : ℝ := (1 / 2 : ℝ) * (c ^ 2 * fpPairingReCLM (inc02 η) (kOp η) -
    fpPairingReCLM (m2 η η) (oneNeg + kOp η))
  let a₁ : ℝ := (1 / 2 : ℝ) * (c ^ 2 * (fpPairingReCLM (inc02 η) (kOp δ) +
      fpPairingReCLM (inc02 δ) (kOp η)) -
    (2 * fpPairingReCLM (m2 η δ) (oneNeg + kOp η) + fpPairingReCLM (m2 η η) (kOp δ)))
  let a₂ : ℝ := (1 / 2 : ℝ) * (c ^ 2 * fpPairingReCLM (inc02 δ) (kOp δ) -
    (fpPairingReCLM (m2 δ δ) (oneNeg + kOp η) + 2 * fpPairingReCLM (m2 η δ) (kOp δ)))
  let a₃ : ℝ := -(1 / 2 : ℝ) * fpPairingReCLM (m2 δ δ) (kOp δ)
  have hm2_expand : ∀ ε : ℝ, m2 (η + ε • δ) (η + ε • δ) =
      m2 η η + (2 * ε) • m2 η δ + (ε ^ 2) • m2 δ δ := fun ε ↦ by
    dsimp [m2]
    have h2 : sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η + ε • δ) (η + ε • δ) =
        sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η +
          (2 * ε) • sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η δ +
          (ε ^ 2) • sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) δ δ := by
      simp only [map_add, add_apply, ContinuousLinearMap.map_smul_of_tower, smul_apply]
      rw [sobolevMul_comm _ δ η, two_mul, add_smul, sq, ← smul_smul]
      abel
    rw [h2]
    simp only [map_add, ContinuousLinearMap.map_smul_of_tower]
  have h_poly : (fun ε : ℝ ↦ nonlocalAction h c (η + ε • δ)) =
      fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ := by
    ext ε
    dsimp only [nonlocalAction]
    have h1 : fpPairingReCLM (inc02 (η + ε • δ)) (kOp (η + ε • δ)) =
        fpPairingReCLM (inc02 η) (kOp η) +
          ε * (fpPairingReCLM (inc02 η) (kOp δ) + fpPairingReCLM (inc02 δ) (kOp η)) +
          ε ^ 2 * fpPairingReCLM (inc02 δ) (kOp δ) := by
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      ring
    have h2 : fpPairingReCLM (m2 (η + ε • δ) (η + ε • δ)) (oneNeg + kOp (η + ε • δ)) =
        fpPairingReCLM (m2 η η) (oneNeg + kOp η) +
          ε * (2 * fpPairingReCLM (m2 η δ) (oneNeg + kOp η) + fpPairingReCLM (m2 η η) (kOp δ)) +
          ε ^ 2 * (fpPairingReCLM (m2 δ δ) (oneNeg + kOp η) +
            2 * fpPairingReCLM (m2 η δ) (kOp δ)) +
          ε ^ 3 * fpPairingReCLM (m2 δ δ) (kOp δ) := by
      rw [hm2_expand ε]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      ring
    have ha : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (η + ε • δ))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η + ε • δ)))).re =
        fpPairingReCLM (inc02 (η + ε • δ)) (kOp (η + ε • δ)) := rfl
    have hb : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η + ε • δ) (η + ε • δ)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.single 0 1 +
            opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η + ε • δ)))).re =
        fpPairingReCLM (m2 (η + ε • δ) (η + ε • δ)) (oneNeg + kOp (η + ε • δ)) := by
      change (fourierPairing (m2 (η + ε • δ) (η + ε • δ))
        (incNeg1 (CircleSobolev.single 0 1 +
          opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) (η + ε • δ)))).re = _
      rw [map_add]; rfl
    rw [ha, hb, h1, h2]
    dsimp only [a₀, a₁, a₂, a₃]; ring
  have hd_poly : HasDerivAt (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃) a₁ 0 := by
    convert (((hasDerivAt_const (0 : ℝ) a₀).add ((hasDerivAt_id (0 : ℝ)).mul_const a₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).mul_const a₃) using 1
    · ext ε; simp
    · simp
  rw [h_poly]
  have ha1_eq : a₁ = (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (nonlocalOpRHS h c η))).re := by
    have hK_symm : ∀ a b : CircleSobolev 2 ℂ,
        fpPairingReCLM (inc02 a) (kOp b) = fpPairingReCLM (inc02 b) (kOp a) := fun a b ↦ by
      have hs := opKh_fourierPairing_symm (s := 0) h (by norm_num : (0 : ℝ) + 1 ≤ 2)
        (by norm_num : -(0 : ℝ) + 1 ≤ 2) a b
      have hre : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) a))).re =
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
              (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) b))).re := by
        have hs0 := congrArg Complex.re hs
        have hsym := re_fourierPairing_symm
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) a))
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b)
        calc (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b)
              (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
                (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) a))).re
            = (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
                  (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) a))
                (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) b)).re := by
              convert hsym.symm using 2
              · simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
              · simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
          _ = (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
                (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
                  (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) b))).re := by
              convert hs0 using 2
              · simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opKh]
              · simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opKh]
      exact hre.symm
    have hmul_one : fpPairingReCLM (m2 η δ) oneNeg =
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η))).re := by
      have hm := fourierPairing_sobolevMul (by norm_num : (1 / 2 : ℝ) < 2)
        (by norm_num : (0 : ℝ) ≤ 2) (CircleSobolev.single 0 1) η δ hη
      rw [sobolevMul_comm _ (CircleSobolev.single 0 1) η, sobolevMul_single_zero,
        sobolevMul_comm _ δ η] at hm
      have hre := (congrArg Complex.re hm).symm
      have heq_fp : fpPairingReCLM (m2 η δ) oneNeg =
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
              (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η δ))
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2)
              (CircleSobolev.single 0 1))).re := by
        simp only [fpPairingReCLM_apply, m2, oneNeg, inc02, incNeg1,
          ContinuousLinearMap.coe_restrictScalars', fourierPairing_def,
          CircleSobolev.coeff_inclusion]
        congr 3; funext n; simp only [coeff_sobolevMul_apply, CircleSobolev.coeff_single]
      rw [heq_fp, hre]
      congr 1; simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
    have hmul_kh : fpPairingReCLM (m2 η δ) (kOp η) =
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
              (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η)))).re := by
      let δ₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) δ
      let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η
      have hm := fourierPairing_sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (0 : ℝ) ≤ 1) (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η) η₁ δ₁
        (isRealValued_inclusion_nl _ hη)
      have hre := (congrArg Complex.re hm).symm
      have heq1 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) δ₁ η₁) = m2 η δ := by
        refine CircleSobolev.ext (funext fun n ↦ ?_)
        simp only [m2, inc02, δ₁, η₁, ContinuousLinearMap.coe_restrictScalars',
          CircleSobolev.coeff_inclusion, coeff_sobolevMul_apply]
        rw [← (Equiv.subLeft n).tsum_eq]
        refine tsum_congr fun m ↦ ?_
        simp [Equiv.subLeft_apply, mul_comm]
      have heq2 : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η) η₁) =
          CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) η₁
              (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η)) := by
        rw [sobolevMul_comm]
      rw [heq1, heq2] at hre
      convert hre using 2
      · simp only [fpPairingReCLM_apply, kOp, incNeg1, fourierPairing_def,
          CircleSobolev.coeff_inclusion, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.comp_apply]
      · simp only [δ₁, η₁, fourierPairing_def, CircleSobolev.coeff_inclusion]
    have hmul_sq : fpPairingReCLM (m2 η η) (kOp δ) =
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
              (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η)))).re :=
      hK_symm (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η) δ
    dsimp only [a₁]
    rw [hK_symm η δ, show fpPairingReCLM (m2 η δ) (oneNeg + kOp η) =
      fpPairingReCLM (m2 η δ) oneNeg + fpPairingReCLM (m2 η δ) (kOp η) from map_add _ _ _,
      hmul_one, hmul_kh, hmul_sq]
    have hrhs : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (nonlocalOpRHS h c η))).re =
        c ^ 2 * fpPairingReCLM (inc02 δ) (kOp η) -
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η))).re -
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
              (sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
                (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η)
                (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η)))).re -
          (1 / 2 : ℝ) * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
              (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2)
                (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η)))).re := by
      dsimp only [nonlocalOpRHS]
      simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, fourierPairing_sub_right_nl,
        fourierPairing_rsmul_right_nl, Complex.sub_re, Complex.re_ofReal_mul]
      congr 3
    rw [hrhs]; ring
  rw [← ha1_eq]
  exact hd_poly

/-- Critical-point characterization of Babenko's equation (`trav-Bab-eq`): if $\eta \in
H^2(\mathbb{T})$ is real-valued and the first variation of $\Lambda_c$ vanishes in every
real-valued direction $\delta \in H^2(\mathbb{T})$, then
$(c^2 K_h - 1)\eta - \eta K_h \eta - \frac{1}{2} K_h(\eta^2) = 0$. -/
theorem babenkoEq_of_first_variation {h c : ℝ} {η : CircleSobolev 2 ℂ} (hη : IsRealValued η)
    (hcrit : ∀ δ : CircleSobolev 2 ℂ, IsRealValued δ →
      HasDerivAt (fun ε : ℝ ↦ nonlocalAction h c (η + ε • δ)) 0 0) :
    nonlocalOpRHS h c η = 0 := by
  set R : CircleSobolev 1 ℂ := nonlocalOpRHS h c η
  have hR_real : IsRealValued R := isRealValued_nonlocalOpRHS h c hη
  have hpair0 : ∀ δ : CircleSobolev 2 ℂ, IsRealValued δ →
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) δ)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) R)).re = 0 := fun δ hδ ↦
    (hasDerivAt_nonlocalAction h c δ hη).unique (hcrit δ hδ)
  have hsingle_pair : ∀ (k : ℤ) (z : ℂ),
      fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (CircleSobolev.single k z))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) R) =
        (2 * π : ℂ) * (z * starRingEnd ℂ (R.coeff k)) := fun k z ↦ by
    rw [fourierPairing_def]; congr 1
    rw [tsum_eq_single k]
    · simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single]
    · intro m hm; simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, hm]
  have hmode0 : R.coeff 0 = 0 := by
    have hδ0 : IsRealValued (CircleSobolev.single (s := 2) 0 (1 : ℂ)) := fun k ↦ by
      simp only [CircleSobolev.coeff_single, Pi.single_apply, neg_eq_zero]
      split_ifs <;> simp
    have hp := hpair0 _ hδ0
    rw [hsingle_pair 0 1, one_mul, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.conj_re] at hp
    have hre : (R.coeff 0).re = 0 := mul_eq_zero.mp hp |>.resolve_left Real.two_pi_pos.ne'
    have him : (R.coeff 0).im = 0 := by
      have h0 := hR_real 0
      rw [neg_zero] at h0
      exact Complex.conj_eq_iff_im.mp h0.symm
    exact Complex.ext hre him
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · exact hmode0
  · have hδ_pair_real : ∀ z : ℂ, IsRealValued (CircleSobolev.single (s := 2) n z +
        CircleSobolev.single (s := 2) (-n) (starRingEnd ℂ z)) := fun z k ↦ by
      simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
        Pi.single_apply]
      by_cases hkn : k = n
      · rw [hkn]
        have hne : -n ≠ n := by omega
        simp [hne, hne.symm]
      · by_cases hkneg : k = -n
        · rw [hkneg]
          have hne : -n ≠ n := by omega
          simp [hne, hne.symm]
        · have h1 : -k ≠ n := fun h ↦ hkneg (by omega)
          have h2 : -k ≠ -n := fun h ↦ hkn (by omega)
          simp [hkn, hkneg, h1, h2]
    have hfp1 := hpair0 _ (hδ_pair_real 1)
    have hfpI := hpair0 _ (hδ_pair_real I)
    simp only [map_add, fourierPairing_add_left_nl, hsingle_pair, map_one, Complex.conj_I,
      Complex.add_re] at hfp1 hfpI
    have hRn : R.coeff (-n) = starRingEnd ℂ (R.coeff n) := hR_real n
    have hre : (R.coeff n).re = 0 := by
      rw [hRn, starRingEnd_self_apply, one_mul, one_mul,
        show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re] at hfp1
      have hre2 : (2 * π) * (2 * (R.coeff n).re) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hre2).resolve_left Real.two_pi_pos.ne')).resolve_left
        two_ne_zero
    have him : (R.coeff n).im = 0 := by
      rw [hRn, starRingEnd_self_apply,
        show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hfpI
      simp only [Complex.I_mul_re, Complex.conj_im, neg_mul, Complex.neg_re, neg_neg] at hfpI
      have him2 : (2 * π) * (2 * (R.coeff n).im) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp him2).resolve_left Real.two_pi_pos.ne')).resolve_left
        two_ne_zero
    exact Complex.ext hre him

end Papers.arxiv_2406_06722
