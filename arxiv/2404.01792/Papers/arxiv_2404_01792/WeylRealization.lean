module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.HeisenbergAlgebra
public import PaperLib.RingTheory.WeylAlgebra.LieWeylRealization
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Weyl Realization of $\mathfrak{so}(1,5; g)$, Matrix Operator $\mathcal{C}$, and Plane Waves

Formalization of Section 3 (lines 338–375, 384–387) of Martinić-Bilać, Meljanac, and Mignemi,
"Realizations and star-product of doubly $\kappa$-deformed Yang models" (`arXiv:2404.01792v1`),
under standard Lean axioms.

## Main declarations

- `structConstTensor` and its four symmetries (`structConstTensor_swap_fst`, `_swap_snd`,
  `_swap_out`, `_swap_pairs`), plus `IsSo15gGenerators.bracket_eq_sum_structConstTensor`
  (eqs. 341, 346, 350).
- `weylCMat`, `weylCMat_eq_lowerFirstIndex`, `weylCMatSq`, `weylCMatSq_eq` (eqs. 360, 384–385).
- `invertibleDeformedMetric`, `so15DeformedBasis`, `structConst_so15DeformedBasis`,
  `yangXScaleEquiv`, `yangWeylOp`, `yangWeylM`, `yangWeylM_isSo15gGenerators`,
  `weylCMatPow`, `yangWeylOp_eq_duhamel_weylCMat`, `weylHeisXPoly`,
  `yangWeyl_exp_action_one_pow`, `yangWeyl_exp_action_one_powerSeries`,
  `polyDiffHeisK_exp_plane_wave_pow`, and `polyDiffHeisK_exp_plane_wave_powerSeries`
  (eqs. 358, 364, 368, 371–374).
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 0. General algebraic helpers for `Pair6` and invertible `2` -/

section Helpers

/-- Constructive invertibility of `2` in any commutative `ℚ`-algebra. -/
@[instance_reducible]
def invertibleTwoOfAlgebraRat (R : Type*) [CommRing R] [Algebra ℚ R] : Invertible (2 : R) where
  invOf := algebraMap ℚ R (1 / 2 : ℚ)
  invOf_mul_self := by rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  mul_invOf_self := by rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num

private theorem invOf_two_eq_algebraMap {R : Type*} [CommRing R] [Algebra ℚ R]
    [Invertible (2 : R)] :
    ⅟(2 : R) = algebraMap ℚ R (1 / 2 : ℚ) := by
  apply invOf_eq_right_inv; rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num

private theorem cancel_two_smul (R : Type*) {M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x : M} (hx : x = -x) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by rw [two_smul]; nth_rw 2 [hx]; exact add_neg_cancel _
  have h3 := congrArg (fun y => ⅟(2 : R) • y) h2
  rwa [smul_smul, invOf_mul_self, one_smul, smul_zero] at h3

private theorem assoc_mul_lie {A : Type*} [Ring A] (x y z : A) :
    ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

private def pair6FilterEquiv :
    { x : Fin 6 × Fin 6 // x ∈ Finset.univ.filter fun q : Fin 6 × Fin 6 => q.1 < q.2 } ≃ Pair6 where
  toFun x := ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  invFun p := ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_pair6_eq_filter {M : Type*} [AddCommMonoid M] (G : Fin 6 → Fin 6 → M) :
    (∑ α : Fin 6, ∑ β : Fin 6, if α < β then G α β else 0) = ∑ p : Pair6, G p.1.1 p.1.2 := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine (Finset.sum_coe_sort (Finset.univ.filter fun q : Fin 6 × Fin 6 => q.1 < q.2)
    (fun x : Fin 6 × Fin 6 => G x.1 x.2)).symm.trans ?_
  exact Fintype.sum_equiv pair6FilterEquiv
    (fun x => G x.1.1 x.1.2) (fun p => G p.1.1 p.1.2) fun _ => rfl

private theorem sum_fin6_eq_two_smul_pair6 {M : Type*} [AddCommMonoid M]
    (F : Fin 6 → Fin 6 → M) (hsym : ∀ α β : Fin 6, F α β = F β α)
    (hdiag : ∀ α : Fin 6, F α α = 0) :
    (∑ α : Fin 6, ∑ β : Fin 6, F α β) = 2 • ∑ p : Pair6, F p.1.1 p.1.2 := by
  have hsplit : (∑ α : Fin 6, ∑ β : Fin 6, F α β) = ∑ α : Fin 6, ∑ β : Fin 6,
      ((if α < β then F α β else 0) + (if β < α then F α β else 0)) :=
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
      rcases lt_trichotomy α β with h | rfl | h
      · simp [h, not_lt_of_gt h]
      · simp [hdiag α]
      · simp [h, not_lt_of_gt h]
  have hrev : (∑ α : Fin 6, ∑ β : Fin 6, if β < α then F α β else 0) =
      ∑ p : Pair6, F p.1.1 p.1.2 := by
    rw [Finset.sum_comm, ← sum_pair6_eq_filter F]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by
      by_cases h : β < α <;> simp [h, hsym α β]
  rw [hsplit]; simp_rw [Finset.sum_add_distrib]
  rw [sum_pair6_eq_filter, hrev, two_nsmul]

private theorem sum_fin6_skew_eq_two_smul_pair6 {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (c : Fin 6 → Fin 6 → R) (hc : ∀ α β, c α β = -c β α)
    (X : Fin 6 → Fin 6 → M) (hX_anti : ∀ α β, X α β = -X β α) (hX_diag : ∀ α, X α α = 0) :
    (∑ α : Fin 6, ∑ β : Fin 6, c α β • X α β) = 2 • ∑ p : Pair6, c p.1.1 p.1.2 • X p.1.1 p.1.2 :=
  sum_fin6_eq_two_smul_pair6 (fun α β => c α β • X α β)
    (fun α β => by rw [hc α β, hX_anti α β, smul_neg, neg_smul, neg_neg])
    (fun α => by rw [hX_diag α, smul_zero])

private theorem sum_fin6_skew_mul_eq_two_smul_pair6 {A : Type*} [Ring A]
    (X K : Fin 6 → Fin 6 → A) (hX_anti : ∀ α β, X α β = -X β α) (hX_diag : ∀ α, X α α = 0)
    (hK_anti : ∀ α β, K α β = -K β α) :
    (∑ α : Fin 6, ∑ β : Fin 6, X α β * K α β) = 2 • ∑ p : Pair6, X p.1.1 p.1.2 * K p.1.1 p.1.2 :=
  sum_fin6_eq_two_smul_pair6 (fun α β => X α β * K α β)
    (fun α β => by rw [hX_anti α β, hK_anti α β, neg_mul_neg])
    (fun α => by rw [hX_diag α, zero_mul])

end Helpers

/-! ### 1. Structure constant tensor $C_{\mu\nu,\rho\sigma}^{\ \alpha\beta}$ (eqs. 341, 346, 350) -/

section StructConstTensor

private def deltaPair {R : Type*} [Ring R] (μ ν α β : Fin 6) : R :=
  (if μ = α ∧ ν = β then 1 else 0) - (if μ = β ∧ ν = α then 1 else 0)

private theorem deltaPair_swap_left {R : Type*} [Ring R] (μ ν α β : Fin 6) :
    deltaPair (R := R) μ ν α β = -deltaPair ν μ α β := by simp only [deltaPair, and_comm, neg_sub]

private theorem deltaPair_swap_right {R : Type*} [Ring R] (μ ν α β : Fin 6) :
    deltaPair (R := R) μ ν α β = -deltaPair μ ν β α := by simp only [deltaPair, neg_sub]

private theorem deltaPair_comm_pairs {R : Type*} [Ring R] (μ ν α β : Fin 6) :
    deltaPair (R := R) μ ν α β = deltaPair α β μ ν := by
  simp only [deltaPair, eq_comm (a := μ), eq_comm (a := ν), and_comm (a := β = μ)]

private theorem deltaPair_contract_skew {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (M0 : Fin 6 → Fin 6 → M) (hanti : ∀ α β, M0 α β = -M0 β α) (μ ν : Fin 6) :
    (∑ α : Fin 6, ∑ β : Fin 6, deltaPair (R := R) μ ν α β • M0 α β) = (2 : R) • M0 μ ν := by
  simp only [deltaPair, sub_smul, Finset.sum_sub_distrib]
  have h1 : (∑ α : Fin 6, ∑ β : Fin 6,
      (if μ = α ∧ ν = β then (1 : R) else 0) • M0 α β) = M0 μ ν := by simp [ite_and, ite_smul]
  have h2 : (∑ α : Fin 6, ∑ β : Fin 6,
      (if μ = β ∧ ν = α then (1 : R) else 0) • M0 α β) = M0 ν μ := by simp [ite_and, ite_smul]
  rw [h1, h2, hanti ν μ, sub_neg_eq_add, two_smul R]

/-- Structure constant tensor $C_{\mu\nu,\,\rho\sigma}^{\quad\alpha\beta}$ (eq. 346). -/
def structConstTensor {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν ρ σ α β : Fin 6) : R :=
  ⅟(2 : R) * (-g ν ρ * deltaPair μ σ α β + g μ σ * deltaPair ρ ν α β -
    (-g μ ρ * deltaPair ν σ α β + g ν σ * deltaPair ρ μ α β))

theorem structConstTensor_def {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν ρ σ α β : Fin 6) :
    structConstTensor g μ ν ρ σ α β = ⅟(2 : R) * (
      -g ν ρ * ((if μ = α ∧ σ = β then 1 else 0) - (if μ = β ∧ σ = α then 1 else 0)) +
      g μ σ * ((if ρ = α ∧ ν = β then 1 else 0) - (if ρ = β ∧ ν = α then 1 else 0)) +
      g μ ρ * ((if ν = α ∧ σ = β then 1 else 0) - (if ν = β ∧ σ = α then 1 else 0)) -
      g ν σ * ((if ρ = α ∧ μ = β then 1 else 0) - (if ρ = β ∧ μ = α then 1 else 0))) := by
  rw [structConstTensor]; simp only [deltaPair]; ring

@[simp] theorem structConstTensor_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν ρ σ α β : Fin 6) :
    structConstTensor g μ ν ρ σ α β = ⅟(2 : R) * (
      -g ν ρ * ((if μ = α ∧ σ = β then 1 else 0) - (if μ = β ∧ σ = α then 1 else 0)) +
      g μ σ * ((if ρ = α ∧ ν = β then 1 else 0) - (if ρ = β ∧ ν = α then 1 else 0)) +
      g μ ρ * ((if ν = α ∧ σ = β then 1 else 0) - (if ν = β ∧ σ = α then 1 else 0)) -
      g ν σ * ((if ρ = α ∧ μ = β then 1 else 0) - (if ρ = β ∧ μ = α then 1 else 0))) :=
  structConstTensor_def g μ ν ρ σ α β

/-- Antisymmetry in the first pair (line 350). -/
theorem structConstTensor_swap_fst {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν ρ σ α β : Fin 6) :
    structConstTensor g μ ν ρ σ α β = -structConstTensor g ν μ ρ σ α β := by
  simp only [structConstTensor]; ring

/-- Antisymmetry in the second pair (line 350). -/
theorem structConstTensor_swap_snd {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν ρ σ α β : Fin 6) :
    structConstTensor g μ ν ρ σ α β = -structConstTensor g μ ν σ ρ α β := by
  simp only [structConstTensor]
  conv_lhs => rw [deltaPair_swap_left μ σ α β, deltaPair_swap_left ρ ν α β,
    deltaPair_swap_left ν σ α β, deltaPair_swap_left ρ μ α β]
  ring

/-- Antisymmetry in the upper pair (line 350). -/
theorem structConstTensor_swap_out {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν ρ σ α β : Fin 6) :
    structConstTensor g μ ν ρ σ α β = -structConstTensor g μ ν ρ σ β α := by
  simp only [structConstTensor]
  conv_lhs => rw [deltaPair_swap_right μ σ α β, deltaPair_swap_right ρ ν α β,
    deltaPair_swap_right ν σ α β, deltaPair_swap_right ρ μ α β]
  ring

/-- Pair-exchange antisymmetry for symmetric $g$ (line 350). -/
theorem structConstTensor_swap_pairs {R : Type*} [CommRing R] [Invertible (2 : R)]
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν ρ σ α β : Fin 6) :
    structConstTensor g μ ν ρ σ α β = -structConstTensor g ρ σ μ ν α β := by
  have hsym : ∀ x y : Fin 6, g x y = g y x := fun x y => congrFun (congrFun hg y) x
  simp only [structConstTensor]
  conv_lhs => rw [hsym ν ρ, hsym μ σ, hsym μ ρ, hsym ν σ,
    deltaPair_swap_left ν σ α β, deltaPair_swap_left ρ μ α β]
  ring

private theorem sum_structConstTensor_contract {R L : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup L] [Module R L] (g : Matrix (Fin 6) (Fin 6) R)
    {M : Fin 6 → Fin 6 → L} (hanti : ∀ α β, M α β = -M β α) (μ ν ρ σ : Fin 6) :
    (∑ α : Fin 6, ∑ β : Fin 6, structConstTensor g μ ν ρ σ α β • M α β) =
      g μ ρ • M ν σ - g μ σ • M ν ρ - g ν ρ • M μ σ + g ν σ • M μ ρ := by
  have hterm (c : R) (u v : Fin 6) :
      (∑ α : Fin 6, ∑ β : Fin 6, (⅟(2 : R) * (c * deltaPair (R := R) u v α β)) • M α β) =
        c • M u v := by
    simp_rw [← mul_assoc, mul_smul, ← Finset.smul_sum, deltaPair_contract_skew M hanti u v,
      smul_smul, mul_comm c 2, ← mul_assoc, invOf_mul_self, one_mul]
  have hsplit : (∑ α : Fin 6, ∑ β : Fin 6, structConstTensor g μ ν ρ σ α β • M α β) =
      (∑ α, ∑ β, (⅟(2 : R) * (-g ν ρ * deltaPair μ σ α β)) • M α β) +
      (∑ α, ∑ β, (⅟(2 : R) * (g μ σ * deltaPair ρ ν α β)) • M α β) +
      (∑ α, ∑ β, (⅟(2 : R) * (g μ ρ * deltaPair ν σ α β)) • M α β) +
      (∑ α, ∑ β, (⅟(2 : R) * (-g ν σ * deltaPair ρ μ α β)) • M α β) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [structConstTensor, ← add_smul]; congr 1; ring
  rw [hsplit, hterm (-g ν ρ) μ σ, hterm (g μ σ) ρ ν, hterm (g μ ρ) ν σ, hterm (-g ν σ) ρ μ,
    hanti ρ ν, hanti ρ μ]
  simp only [neg_smul, smul_neg, neg_neg]; module

/-- Bracket expansion in terms of `structConstTensor` (eq. 341). -/
theorem IsSo15gGenerators.bracket_eq_sum_structConstTensor {R L : Type*} [CommRing R]
    [Invertible (2 : R)] [LieRing L] [LieAlgebra R L] {i : R} {g : Matrix (Fin 6) (Fin 6) R}
    {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i g M) (μ ν ρ σ : Fin 6) :
    ⁅M μ ν, M ρ σ⁆ =
      i • ∑ α : Fin 6, ∑ β : Fin 6, structConstTensor g μ ν ρ σ α β • M α β := by
  rw [hM.bracket, sum_structConstTensor_contract g hM.antisymm]

end StructConstTensor

/-! ### 2. Matrix operators $\mathcal{C}$ and $\mathcal{C}^2$ (eqs. 360, 384–385) -/

section WeylCMat

/-- Adjoint matrix operator $\mathcal{C}_{\mu\nu}^{\quad\alpha\beta}$ (eq. 360). -/
def weylCMat {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) : A :=
  -⅟(2 : R) • ∑ ρ : Fin 6, ∑ σ : Fin 6, structConstTensor g μ ν ρ σ α β • K ρ σ

theorem weylCMat_def {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A]
    [Module R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    weylCMat g K = fun μ ν α β =>
      -⅟(2 : R) • ∑ ρ : Fin 6, ∑ σ : Fin 6, structConstTensor g μ ν ρ σ α β • K ρ σ := by
  funext μ ν α β; rw [weylCMat]

@[simp] theorem weylCMat_apply {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A]
    [Module R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMat g K μ ν α β =
      -⅟(2 : R) • ∑ ρ : Fin 6, ∑ σ : Fin 6, structConstTensor g μ ν ρ σ α β • K ρ σ := by
  rw [weylCMat]

theorem weylCMat_antisymm_fst {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A]
    [Module R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMat g K μ ν α β = -weylCMat g K ν μ α β := by
  simp only [weylCMat_apply, structConstTensor_swap_fst g μ ν, neg_smul, Finset.sum_neg_distrib,
    smul_neg, neg_neg]

theorem weylCMat_diag_fst {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A]
    [Module R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ α β : Fin 6) :
    weylCMat g K μ μ α β = 0 := cancel_two_smul R (weylCMat_antisymm_fst g K μ μ α β)

theorem weylCMat_antisymm_snd {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A]
    [Module R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMat g K μ ν α β = -weylCMat g K μ ν β α := by
  simp only [weylCMat_apply, structConstTensor_swap_out g μ ν _ _ α β, neg_smul,
    Finset.sum_neg_distrib, smul_neg, neg_neg]

theorem weylCMat_diag_snd {R A : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup A]
    [Module R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α : Fin 6) :
    weylCMat g K μ ν α α = 0 := cancel_two_smul R (weylCMat_antisymm_snd g K μ ν α α)

private theorem contract_delta_fst {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (gf : Fin 6 → Fin 6 → R) (K : Fin 6 → Fin 6 → A) (x y α β : Fin 6) :
    (∑ ρ : Fin 6, ∑ σ : Fin 6, (gf y ρ * deltaPair (R := R) x σ α β) • K ρ σ) =
      (if x = α then ∑ τ, gf y τ • K τ β else 0) -
        (if x = β then ∑ τ, gf y τ • K τ α else 0) := by
  have ht (s : Fin 6) :
      (∑ ρ : Fin 6, ∑ σ : Fin 6, (gf y ρ * (if x = α ∧ σ = s then (1 : R) else 0)) • K ρ σ) =
        if x = α then ∑ τ, gf y τ • K τ s else 0 := by
    by_cases hx : x = α <;> simp [hx, mul_ite, ite_smul]
  have ht' (s : Fin 6) :
      (∑ ρ : Fin 6, ∑ σ : Fin 6, (gf y ρ * (if x = s ∧ σ = α then (1 : R) else 0)) • K ρ σ) =
        if x = s then ∑ τ, gf y τ • K τ α else 0 := by
    by_cases hx : x = s <;> simp [hx, mul_ite, ite_smul]
  simp only [deltaPair, mul_sub, sub_smul, Finset.sum_sub_distrib]; rw [ht β, ht' β]

private theorem contract_delta_snd {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (gf : Fin 6 → Fin 6 → R) (hsym : ∀ u v, gf u v = gf v u) {K : Fin 6 → Fin 6 → A}
    (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (x y α β : Fin 6) :
    (∑ ρ : Fin 6, ∑ σ : Fin 6, (gf x σ * deltaPair (R := R) ρ y α β) • K ρ σ) =
      (if y = α then ∑ τ, gf x τ • K τ β else 0) -
        (if y = β then ∑ τ, gf x τ • K τ α else 0) := by
  have ht (s t : Fin 6) :
      (∑ ρ : Fin 6, ∑ σ : Fin 6, (gf x σ * (if ρ = s ∧ y = t then (1 : R) else 0)) • K ρ σ) =
        -(if y = t then ∑ τ, gf x τ • K τ s else 0) := by
    by_cases hy : y = t
    · subst hy; rw [Finset.sum_comm]
      simp only [and_true, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ => by rw [hsym x σ, hK s σ, smul_neg]
    · simp [hy]
  simp only [deltaPair, mul_sub, sub_smul, Finset.sum_sub_distrib]
  rw [ht α β, ht β α, neg_sub_neg]

/-- Explicit formula for $\mathcal{C}_{\mu\nu}^{\quad\alpha\beta}$ (eq. 384). -/
theorem weylCMat_eq_lowerFirstIndex {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup A] [Module R A] {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g)
    {K : Fin 6 → Fin 6 → A} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (μ ν α β : Fin 6) :
    weylCMat g K μ ν α β =
      ⅟(2 : R) • ((if μ = α then lowerFirstIndex g K ν β else 0) +
        (if ν = β then lowerFirstIndex g K μ α else 0) -
        (if μ = β then lowerFirstIndex g K ν α else 0) -
        (if ν = α then lowerFirstIndex g K μ β else 0)) := by
  have hsym : ∀ u v : Fin 6, g u v = g v u := fun u v => congrFun (congrFun hg v) u
  have hterm (ρ σ : Fin 6) : structConstTensor g μ ν ρ σ α β • K ρ σ = ⅟(2 : R) • (
      -((g ν ρ * deltaPair (R := R) μ σ α β) • K ρ σ) +
      ((g μ σ * deltaPair (R := R) ρ ν α β) • K ρ σ) +
      ((g μ ρ * deltaPair (R := R) ν σ α β) • K ρ σ) -
      ((g ν σ * deltaPair (R := R) ρ μ α β) • K ρ σ)) := by
    simp only [structConstTensor, mul_add, mul_sub, mul_neg, neg_mul, add_smul, sub_smul,
      neg_smul, smul_add, smul_sub, smul_neg, smul_smul]; module
  have hsplit : (∑ ρ : Fin 6, ∑ σ : Fin 6, structConstTensor g μ ν ρ σ α β • K ρ σ) =
      ⅟(2 : R) • (-(∑ ρ, ∑ σ, (g ν ρ * deltaPair (R := R) μ σ α β) • K ρ σ) +
        (∑ ρ, ∑ σ, (g μ σ * deltaPair (R := R) ρ ν α β) • K ρ σ) +
        (∑ ρ, ∑ σ, (g μ ρ * deltaPair (R := R) ν σ α β) • K ρ σ) -
        (∑ ρ, ∑ σ, (g ν σ * deltaPair (R := R) ρ μ α β) • K ρ σ)) := by
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.smul_sum]
  rw [weylCMat_apply, hsplit, contract_delta_fst g K μ ν α β,
    contract_delta_snd g hsym hK μ ν α β, contract_delta_fst g K ν μ α β,
    contract_delta_snd g hsym hK ν μ α β, smul_smul]
  simp only [← lowerFirstIndex_apply]
  have hcomb : -(
      (if μ = α then lowerFirstIndex g K ν β else 0) -
      (if μ = β then lowerFirstIndex g K ν α else 0)) +
      ((if ν = α then lowerFirstIndex g K μ β else 0) -
        (if ν = β then lowerFirstIndex g K μ α else 0)) +
      ((if ν = α then lowerFirstIndex g K μ β else 0) -
        (if ν = β then lowerFirstIndex g K μ α else 0)) -
      ((if μ = α then lowerFirstIndex g K ν β else 0) -
        (if μ = β then lowerFirstIndex g K ν α else 0)) =
      (-2 : R) • ((if μ = α then lowerFirstIndex g K ν β else 0) +
        (if ν = β then lowerFirstIndex g K μ α else 0) -
        (if μ = β then lowerFirstIndex g K ν α else 0) -
        (if ν = α then lowerFirstIndex g K μ β else 0)) := by module
  rw [hcomb, smul_smul, show (-⅟(2 : R) * ⅟(2 : R)) * (-2) = ⅟2 * (⅟2 * 2) by ring,
    invOf_mul_self, mul_one]

/-- Second power $(\mathcal{C}^2)_{\mu\nu}^{\quad\alpha\beta}$ (eq. 385). -/
def weylCMatSq {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) : A :=
  ∑ ρ : Fin 6, ∑ σ : Fin 6, weylCMat g K μ ν ρ σ * weylCMat g K ρ σ α β

theorem weylCMatSq_def {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    weylCMatSq g K = fun μ ν α β =>
      ∑ ρ : Fin 6, ∑ σ : Fin 6, weylCMat g K μ ν ρ σ * weylCMat g K ρ σ α β := by
  funext μ ν α β; rw [weylCMatSq]

@[simp] theorem weylCMatSq_apply {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMatSq g K μ ν α β =
      ∑ ρ : Fin 6, ∑ σ : Fin 6, weylCMat g K μ ν ρ σ * weylCMat g K ρ σ α β := by
  rw [weylCMatSq]

theorem weylCMatSq_antisymm_fst {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMatSq g K μ ν α β = -weylCMatSq g K ν μ α β := by
  simp only [weylCMatSq_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
    rw [weylCMat_antisymm_fst g K μ ν ρ σ, neg_mul]

theorem weylCMatSq_antisymm_snd {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMatSq g K μ ν α β = -weylCMatSq g K μ ν β α := by
  simp only [weylCMatSq_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
    rw [weylCMat_antisymm_snd g K ρ σ α β, mul_neg]

private theorem sum_lowerFirstIndex_mul_eq_lowerBothIndices_mul {R A : Type*} [CommRing R]
    [Ring A] [Algebra R A] {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g)
    (K : Fin 6 → Fin 6 → A) (μ α : Fin 6) :
    (∑ ρ : Fin 6, lowerFirstIndex g K μ ρ * lowerFirstIndex g K ρ α) =
      ∑ ρ : Fin 6, lowerBothIndices g K μ ρ * K ρ α := by
  have hsym : ∀ u v : Fin 6, g u v = g v u := fun u v => congrFun (congrFun hg v) u
  calc (∑ ρ : Fin 6, lowerFirstIndex g K μ ρ * lowerFirstIndex g K ρ α)
      = ∑ ρ, ∑ τ, ∑ γ, (g μ γ * g ρ τ) • (K γ ρ * K τ α) := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          simp only [lowerFirstIndex_apply, Finset.sum_mul, Finset.mul_sum,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Finset.smul_sum, smul_smul]
          exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun γ _ => by
            rw [mul_comm (g ρ τ) (g μ γ)]
    _ = ∑ ρ, ∑ τ, ∑ γ, (g μ γ * g τ ρ) • (K γ ρ * K τ α) :=
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ =>
            Finset.sum_congr rfl fun γ _ => by rw [hsym ρ τ]
    _ = ∑ τ, ∑ γ, ∑ ρ, (g μ γ * g τ ρ) • (K γ ρ * K τ α) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
    _ = ∑ τ, lowerBothIndices g K μ τ * K τ α := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [lowerBothIndices_apply, congruentGen_def, Finset.sum_mul,
            Algebra.smul_mul_assoc]

private theorem lowerFirstIndex_comm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) {K : Fin 6 → Fin 6 → A}
    (hK_comm : ∀ μ ν ρ σ : Fin 6, ⁅K μ ν, K ρ σ⁆ = 0) (μ ν ρ σ : Fin 6) :
    lowerFirstIndex g K μ ν * lowerFirstIndex g K ρ σ =
      lowerFirstIndex g K ρ σ * lowerFirstIndex g K μ ν := by
  have hmc (a b c d : Fin 6) : K a b * K c d = K c d * K a b :=
    sub_eq_zero.mp (by simpa [Ring.lie_def] using hK_comm a b c d)
  simp only [lowerFirstIndex_apply, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun l _ => by
    rw [hmc τ ν l σ, mul_comm (g ρ l) (g μ τ)]

/-- Exact expanded formula for $(\mathcal{C}^2)_{\mu\nu}^{\quad\alpha\beta}$ (eq. 385). -/
theorem weylCMatSq_eq {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) {K : Fin 6 → Fin 6 → A}
    (hK_anti : ∀ μ ν : Fin 6, K μ ν = -K ν μ)
    (hK_comm : ∀ μ ν ρ σ : Fin 6, ⁅K μ ν, K ρ σ⁆ = 0) (μ ν α β : Fin 6) :
    weylCMatSq g K μ ν α β = ⅟(2 : R) • (
      2 • (lowerFirstIndex g K μ α * lowerFirstIndex g K ν β) +
      (if ν = β then ∑ ρ : Fin 6, lowerBothIndices g K μ ρ * K ρ α else 0) +
      (if μ = α then ∑ ρ : Fin 6, lowerBothIndices g K ν ρ * K ρ β else 0) -
      (2 • (lowerFirstIndex g K μ β * lowerFirstIndex g K ν α) +
      (if ν = α then ∑ ρ : Fin 6, lowerBothIndices g K μ ρ * K ρ β else 0) +
      (if μ = β then ∑ ρ : Fin 6, lowerBothIndices g K ν ρ * K ρ α else 0))) := by
  let L := lowerFirstIndex g K; let C := weylCMat g K
  have hC1 : ∀ a b c d : Fin 6, C a b c d = ⅟(2 : R) •
      ((if a = c then L b d else 0) + (if b = d then L a c else 0) -
       (if a = d then L b c else 0) - (if b = c then L a d else 0)) :=
    weylCMat_eq_lowerFirstIndex hg hK_anti
  have hstep : weylCMatSq g K μ ν α β =
      ∑ σ : Fin 6, L ν σ * C μ σ α β - ∑ ρ : Fin 6, L μ ρ * C ν ρ α β := by
    have hsplit : weylCMatSq g K μ ν α β = ⅟(2 : R) • (
        (∑ ρ : Fin 6, ∑ σ : Fin 6, (if μ = ρ then L ν σ else 0) * C ρ σ α β) +
        (∑ ρ : Fin 6, ∑ σ : Fin 6, (if ν = σ then L μ ρ else 0) * C ρ σ α β) -
        (∑ ρ : Fin 6, ∑ σ : Fin 6, (if μ = σ then L ν ρ else 0) * C ρ σ α β) -
        (∑ ρ : Fin 6, ∑ σ : Fin 6, (if ν = ρ then L μ σ else 0) * C ρ σ α β)) := by
      rw [weylCMatSq_apply]
      have hin (ρ σ : Fin 6) : weylCMat g K μ ν ρ σ * weylCMat g K ρ σ α β = ⅟(2 : R) • (
          (if μ = ρ then L ν σ else 0) * C ρ σ α β +
          (if ν = σ then L μ ρ else 0) * C ρ σ α β -
          (if μ = σ then L ν ρ else 0) * C ρ σ α β -
          (if ν = ρ then L μ σ else 0) * C ρ σ α β) := by
        change C μ ν ρ σ * C ρ σ α β = _
        rw [hC1, Algebra.smul_mul_assoc]; simp only [add_mul, sub_mul]
      simp_rw [hin, ← Finset.smul_sum]; congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA (u v : Fin 6) :
        (∑ ρ : Fin 6, ∑ σ : Fin 6, (if u = ρ then L v σ else 0) * C ρ σ α β) =
          ∑ σ : Fin 6, L v σ * C u σ α β := by simp [ite_mul]
    have hB (u v : Fin 6) :
        (∑ ρ : Fin 6, ∑ σ : Fin 6, (if u = σ then L v ρ else 0) * C ρ σ α β) =
          -∑ ρ : Fin 6, L v ρ * C u ρ α β := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by
        rw [show C ρ u α β = -C u ρ α β from weylCMat_antisymm_fst g K ρ u α β, mul_neg]
    rw [hsplit, hA μ ν, hB ν μ, hB μ ν, hA ν μ]
    rw [show ⅟(2 : R) • ((∑ σ, L ν σ * C μ σ α β) + (-∑ ρ, L μ ρ * C ν ρ α β) -
          (-∑ ρ, L ν ρ * C μ ρ α β) - (∑ σ, L μ σ * C ν σ α β)) =
        ⅟(2 : R) • ((2 : R) • (∑ σ, L ν σ * C μ σ α β - ∑ ρ, L μ ρ * C ν ρ α β)) by
          congr 1; module,
      smul_smul, invOf_mul_self, one_smul]
  have hrow (x u : Fin 6) : (∑ σ : Fin 6, L x σ * C u σ α β) = ⅟(2 : R) • (
      (if u = α then ∑ σ : Fin 6, L x σ * L σ β else 0) + L x β * L u α -
      (if u = β then ∑ σ : Fin 6, L x σ * L σ α else 0) - L x α * L u β) := by
    have hsplit : (∑ σ : Fin 6, L x σ * C u σ α β) = ⅟(2 : R) • (
        (∑ σ : Fin 6, L x σ * (if u = α then L σ β else 0)) +
        (∑ σ : Fin 6, L x σ * (if σ = β then L u α else 0)) -
        (∑ σ : Fin 6, L x σ * (if u = β then L σ α else 0)) -
        (∑ σ : Fin 6, L x σ * (if σ = α then L u β else 0))) := by
      have hin (σ : Fin 6) : L x σ * C u σ α β = ⅟(2 : R) • (
          L x σ * (if u = α then L σ β else 0) + L x σ * (if σ = β then L u α else 0) -
          L x σ * (if u = β then L σ α else 0) - L x σ * (if σ = α then L u β else 0)) := by
        rw [hC1, Algebra.mul_smul_comm]; simp only [mul_add, mul_sub]
      simp_rw [hin, ← Finset.smul_sum]; congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit]; congr 1; simp [mul_ite]
  rw [hstep, hrow ν μ, hrow μ ν, ← smul_sub]; congr 1
  simp only [L, sum_lowerFirstIndex_mul_eq_lowerBothIndices_mul hg]
  rw [lowerFirstIndex_comm g hK_comm ν β μ α, lowerFirstIndex_comm g hK_comm ν α μ β]; module

end WeylCMat

/-! ### 3. `so15Deformed` basis, `yangWeylOp`, all-order Duhamel series, and plane waves -/

section AllOrderRealization

/-- Constructive invertibility of `eta6 R`. -/
@[instance_reducible]
def invertibleEta6 (R : Type*) [Ring R] : Invertible (eta6 R) :=
  ⟨eta6 R, eta6_mul_self R, eta6_mul_self R⟩

/-- Constructive invertibility of `deformedMetric A B s a b` when `s^2 + c^2 = 1`. -/
@[instance_reducible]
def invertibleDeformedMetric {R : Type*} [CommRing R] (A B s c : R)
    [Invertible A] [Invertible (B * c)] (hs : s ^ 2 + c ^ 2 = 1) (a b : Fin 4 → R) :
    Invertible (deformedMetric A B s a b) :=
  let S := lowerTriangularS A (B * s) (B * c) a b
  let _ := invertibleLowerTriangularS A (B * s) (B * c) a b
  let _ := invertibleLowerTriangularSTranspose A (B * s) (B * c) a b
  let _ := invertibleEta6 R
  ⟨⅟Sᵀ * ⅟(eta6 R) * ⅟S,
    by rw [← lowerTriangularS_mul_eta6_mul_transpose a b hs]
       calc (⅟Sᵀ * ⅟(eta6 R) * ⅟S) * (S * eta6 R * Sᵀ)
           = ⅟Sᵀ * (⅟(eta6 R) * ((⅟S * S) * (eta6 R * Sᵀ))) := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [invOf_mul_self, Matrix.one_mul, ← Matrix.mul_assoc (⅟(eta6 R)),
             invOf_mul_self, Matrix.one_mul, invOf_mul_self],
    by rw [← lowerTriangularS_mul_eta6_mul_transpose a b hs]
       calc (S * eta6 R * Sᵀ) * (⅟Sᵀ * ⅟(eta6 R) * ⅟S)
           = S * (eta6 R * ((Sᵀ * ⅟Sᵀ) * (⅟(eta6 R) * ⅟S))) := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [mul_invOf_self, Matrix.one_mul, ← Matrix.mul_assoc (eta6 R),
             mul_invOf_self, Matrix.one_mul, mul_invOf_self]⟩

private theorem invOf_transpose_eq {R : Type*} [CommRing R]
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) [Invertible g] : (⅟g)ᵀ = ⅟g := by
  refine (_root_.invOf_eq_right_inv ?_).symm
  have h := congrArg Matrix.transpose (invOf_mul_self g)
  rwa [Matrix.transpose_mul, hg, Matrix.transpose_one] at h

private theorem basisGen_mul_invOf {R : Type*} [CommRing R]
    (g : Matrix (Fin 6) (Fin 6) R) [Invertible g] (μ ν α γ : Fin 6) :
    (basisGen g μ ν * ⅟g) α γ = deltaPair (R := R) μ ν α γ := by
  have hmul (u : Fin 6) : ∑ β : Fin 6, g u β * (⅟g) β γ = if u = γ then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (mul_invOf_self g) u) γ
  have ht (u v : Fin 6) : (∑ x : Fin 6, (if u = α then g v x else 0) * (⅟g) x γ) =
      if u = α ∧ v = γ then 1 else 0 := by
    by_cases hu : u = α
    · subst hu; simp only [↓reduceIte, true_and, hmul v]
    · simp only [hu, ↓reduceIte, zero_mul, Finset.sum_const_zero, false_and]
  simp only [Matrix.mul_apply, basisGen_apply, sub_mul, Finset.sum_sub_distrib, deltaPair]
  rw [ht μ ν, ht ν μ]; simp [and_comm]

private noncomputable def so15DeformedEquivFun {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (hg : gᵀ = g) [Invertible g] :
    so15Deformed g ≃ₗ[R] (Pair6 → R) where
  toFun X p := -((X.1 * ⅟g) p.1.1 p.1.2)
  map_add' X Y := by ext p; simp [Matrix.add_mul]; ring
  map_smul' r X := by ext p; simp
  invFun c := ⟨∑ p : Pair6, c p • (-basisGen g p.1.1 p.1.2),
    (so15Deformed g).sum_mem fun p _ =>
      (so15Deformed g).smul_mem _ (neg_mem (basisGen_mem_skewAdjoint hg p.1.1 p.1.2))⟩
  left_inv X := by
    apply Subtype.ext; dsimp only
    let Yf : Fin 6 → Fin 6 → R := fun a b => (X.1 * ⅟g) a b
    have hX : X.1ᵀ * g + g * X.1 = 0 := (mem_so15Deformed_iff g X.1).mp X.2
    have hYT : (X.1 * ⅟g)ᵀ = -(X.1 * ⅟g) := by
      apply eq_neg_of_add_eq_zero_left
      calc (X.1 * ⅟g)ᵀ + X.1 * ⅟g = (⅟g)ᵀ * X.1ᵀ + X.1 * ⅟g := by simp [Matrix.transpose_mul]
        _ = ⅟g * (X.1ᵀ * g + g * X.1) * ⅟g := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            rw [invOf_transpose_eq hg, mul_invOf_self, Matrix.mul_one, ← Matrix.mul_assoc,
              invOf_mul_self, Matrix.one_mul]
        _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]
    have hYanti (α β : Fin 6) : Yf α β = -Yf β α := by
      simpa [Yf, Matrix.transpose_apply] using (congrArg Neg.neg (congrFun (congrFun hYT α) β)).symm
    have hYdiag (α : Fin 6) : Yf α α = 0 := cancel_two_smul R (hYanti α α)
    have hmul : (∑ p : Pair6, (-Yf p.1.1 p.1.2) • (-basisGen g p.1.1 p.1.2)) * ⅟g = X.1 * ⅟g := by
      ext α γ
      simp only [Finset.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.neg_apply, basisGen_mul_invOf, neg_mul, mul_neg, neg_neg]
      have h2 : (2 : R) * (∑ p : Pair6, Yf p.1.1 p.1.2 * deltaPair p.1.1 p.1.2 α γ) =
          (2 : R) * Yf α γ := by
        have hsum := sum_fin6_skew_mul_eq_two_smul_pair6 Yf (fun ρ σ => deltaPair (R := R) ρ σ α γ)
          hYanti hYdiag (fun ρ σ => deltaPair_swap_left ρ σ α γ)
        rw [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat, smul_eq_mul] at hsum
        rw [← hsum]; simp_rw [deltaPair_comm_pairs _ _ α γ, mul_comm (Yf _ _)]
        simpa [smul_eq_mul] using deltaPair_contract_skew (R := R) (M := R) Yf hYanti α γ
      have h3 := congrArg (⅟(2 : R) * ·) h2
      rwa [← mul_assoc, ← mul_assoc, invOf_mul_self, one_mul, one_mul] at h3
    have hmulg := congrArg (· * g) hmul
    rwa [Matrix.mul_assoc, invOf_mul_self, Matrix.mul_one, Matrix.mul_assoc, invOf_mul_self,
      Matrix.mul_one] at hmulg
  right_inv c := by
    ext q
    simp only [Finset.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_mul, Matrix.neg_apply, basisGen_mul_invOf, mul_neg]
    rw [Finset.sum_eq_single q]
    · simp [deltaPair, show ¬(q.1.1 = q.1.2 ∧ q.1.2 = q.1.1) from fun ⟨h, _⟩ => ne_of_lt q.2 h]
    · intro p _ hne
      have h1 : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨a, b⟩ => hne (Subtype.ext (Prod.ext a b))
      have h2 : ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨a, b⟩ => lt_asymm p.2 (b ▸ a ▸ q.2)
      simp [deltaPair, h1, h2]
    · intro hnot; exact absurd (Finset.mem_univ q) hnot

/-- Basis of $\mathfrak{so}(1,5; g)$ indexed by `Pair6` with $e_p = -E_{p_1 p_2}^{(g)}$. -/
noncomputable def so15DeformedBasis {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (hg : gᵀ = g) [Invertible g] :
    Module.Basis Pair6 R (so15Deformed g) :=
  Module.Basis.ofEquivFun (so15DeformedEquivFun g hg)

theorem so15DeformedBasis_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (hg : gᵀ = g) [Invertible g] (p : Pair6) :
    so15DeformedBasis g hg p =
      -⟨basisGen g p.1.1 p.1.2, basisGen_mem_skewAdjoint hg p.1.1 p.1.2⟩ := by
  apply Subtype.ext
  have h := congrArg (fun f => (f p : Matrix (Fin 6) (Fin 6) R))
    (Module.Basis.coe_ofEquivFun (so15DeformedEquivFun g hg))
  rw [so15DeformedBasis, h]; simp [so15DeformedEquivFun]

private noncomputable def basisGenPairRep {R : Type*} [CommRing R]
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) : so15Deformed g :=
  ⟨-basisGen g μ ν, neg_mem (basisGen_mem_skewAdjoint hg μ ν)⟩

private theorem repr_basisGenPairRep {R : Type*} [CommRing R] [Invertible (2 : R)]
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) [Invertible g] (μ ν : Fin 6) (r : Pair6) :
    (so15DeformedBasis g hg).repr (basisGenPairRep hg μ ν) r = deltaPair μ ν r.1.1 r.1.2 := by
  rw [so15DeformedBasis, Module.Basis.ofEquivFun_repr_apply]
  change -((((-basisGen g μ ν) * ⅟g)) r.1.1 r.1.2) = deltaPair μ ν r.1.1 r.1.2
  rw [Matrix.neg_mul, Matrix.neg_apply, neg_neg, basisGen_mul_invOf]

/-- Structure constants of `so15DeformedBasis g hg` equal `2 • structConstTensor g`. -/
theorem structConst_so15DeformedBasis {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (hg : gᵀ = g) [Invertible g] (p q r : Pair6) :
    LieAlgebra.structConst (so15DeformedBasis g hg) p q r =
      (2 : R) • structConstTensor g p.1.1 p.1.2 q.1.1 q.1.2 r.1.1 r.1.2 := by
  rw [LieAlgebra.structConst_def, so15DeformedBasis_apply, so15DeformedBasis_apply]
  have hbr :
      ⁅basisGenPairRep hg p.1.1 p.1.2, basisGenPairRep hg q.1.1 q.1.2⁆ =
        g p.1.1 q.1.1 • basisGenPairRep hg p.1.2 q.1.2 -
        g p.1.1 q.1.2 • basisGenPairRep hg p.1.2 q.1.1 -
        g p.1.2 q.1.1 • basisGenPairRep hg p.1.1 q.1.2 +
        g p.1.2 q.1.2 • basisGenPairRep hg p.1.1 q.1.1 := by
    apply Subtype.ext
    change -basisGen g p.1.1 p.1.2 * -basisGen g q.1.1 q.1.2 -
        -basisGen g q.1.1 q.1.2 * -basisGen g p.1.1 p.1.2 = _
    rw [neg_mul_neg, neg_mul_neg, ← Ring.lie_def, basisGen_bracket hg]
    simp [basisGenPairRep, smul_neg]; module
  change ((so15DeformedBasis g hg).repr
    ⁅basisGenPairRep hg p.1.1 p.1.2, basisGenPairRep hg q.1.1 q.1.2⁆) r = _
  rw [hbr, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, repr_basisGenPairRep, structConstTensor,
    deltaPair_swap_left q.1.1 p.1.2 r.1.1 r.1.2, deltaPair_swap_left q.1.1 p.1.1 r.1.1 r.1.2]
  rw [← mul_assoc, mul_invOf_self, one_mul]; ring

/-- Scaling $R$-algebra automorphism on `MvPolynomial Pair6 R` sending `X p ↦ i • X p`. -/
noncomputable def yangXScaleEquiv {R : Type*} [CommRing R] (i : R) (hi : i * i = -1) :
    MvPolynomial Pair6 R ≃ₐ[R] MvPolynomial Pair6 R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun p => i • MvPolynomial.X p)
    (MvPolynomial.aeval fun p => (-i) • MvPolynomial.X p)
    (MvPolynomial.algHom_ext fun p => by simp [MvPolynomial.aeval_X, smul_smul, hi])
    (MvPolynomial.algHom_ext fun p => by simp [MvPolynomial.aeval_X, smul_smul, hi])

@[simp] theorem yangXScaleEquiv_X {R : Type*} [CommRing R] {i : R} (hi : i * i = -1) (p : Pair6) :
    yangXScaleEquiv i hi (MvPolynomial.X p) = i • MvPolynomial.X p := by simp [yangXScaleEquiv]

@[simp] theorem yangXScaleEquiv_symm_X {R : Type*} [CommRing R] {i : R} (hi : i * i = -1)
    (p : Pair6) : (yangXScaleEquiv i hi).symm (MvPolynomial.X p) = (-i) • MvPolynomial.X p := by
  simp [yangXScaleEquiv]

private theorem totalDegree_yangXScaleEquiv_le {R : Type*} [CommRing R] {i : R} (hi : i * i = -1)
    (q : MvPolynomial Pair6 R) : (yangXScaleEquiv i hi q).totalDegree ≤ q.totalDegree := by
  have hmono (α : Pair6 →₀ ℕ) :
      yangXScaleEquiv i hi (MvPolynomial.monomial α 1) =
        (i ^ (α.sum fun _ d => d)) • MvPolynomial.monomial α 1 := by
    induction α using Finsupp.induction with
    | zero => simp
    | single_add p d α hp hd ih =>
      have hmul : MvPolynomial.monomial (Finsupp.single p d + α) (1 : R) =
          MvPolynomial.X p ^ d * MvPolynomial.monomial α 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul, map_mul, map_pow, yangXScaleEquiv_X, smul_pow, ih, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← hmul,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, pow_add]
  have hmap : yangXScaleEquiv i hi q =
      ∑ α ∈ q.support, (q.coeff α * i ^ (α.sum fun _ d => d)) • MvPolynomial.monomial α 1 := by
    conv_lhs => rw [← q.support_sum_monomial_coeff, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hq : MvPolynomial.monomial α (q.coeff α) =
        q.coeff α • MvPolynomial.monomial α (1 : R) := by
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
    rw [hq, map_smul, hmono, smul_smul]
  rw [hmap]
  exact MvPolynomial.totalDegree_finsetSum_le fun α hα =>
    (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_monomial_le α 1).trans (MvPolynomial.le_totalDegree hα))

private theorem pderiv_yangXScaleEquiv {R : Type*} [CommRing R] {i : R} (hi : i * i = -1)
    (r : Pair6) (q : MvPolynomial Pair6 R) :
    MvPolynomial.pderiv r (yangXScaleEquiv i hi q) =
      i • yangXScaleEquiv i hi (MvPolynomial.pderiv r q) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f p hf =>
    have hX : MvPolynomial.pderiv r (i • (MvPolynomial.X p : MvPolynomial Pair6 R)) =
        i • yangXScaleEquiv i hi (MvPolynomial.pderiv r (MvPolynomial.X p)) := by
      rw [Derivation.map_smul, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : p = r <;> simp [h]
    rw [map_mul, yangXScaleEquiv_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hf, map_add,
      map_mul, map_mul, yangXScaleEquiv_X, hX]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm]

/-- Conjugation by `yangXScaleEquiv i hi` on `Module.End R (MvPolynomial Pair6 R)`. -/
private noncomputable def yangScaleConj {R : Type*} [CommRing R] (i : R) (hi : i * i = -1) :
    Module.End R (MvPolynomial Pair6 R) →ₐ[R] Module.End R (MvPolynomial Pair6 R) where
  toFun T := (yangXScaleEquiv i hi).symm.toLinearMap ∘ₗ T ∘ₗ (yangXScaleEquiv i hi).toLinearMap
  map_one' := by apply LinearMap.ext; intro q; simp
  map_mul' T₁ T₂ := by apply LinearMap.ext; intro q; simp
  map_zero' := by apply LinearMap.ext; intro q; simp
  map_add' T₁ T₂ := by apply LinearMap.ext; intro q; simp
  commutes' r := by
    apply LinearMap.ext; intro q
    change (yangXScaleEquiv i hi).symm (r • yangXScaleEquiv i hi q) = r • q
    rw [map_smul, AlgEquiv.symm_apply_apply]

private theorem yangScaleConj_weylMulX {R : Type*} [CommRing R] {i : R} (hi : i * i = -1)
    (s : Pair6) :
    yangScaleConj i hi (MvPolynomial.weylMulX R s) = (-i) • MvPolynomial.weylMulX R s := by
  apply LinearMap.ext; intro q; simp [yangScaleConj, MvPolynomial.weylMulX_apply]

private theorem yangScaleConj_weylPderiv {R : Type*} [CommRing R] {i : R} (hi : i * i = -1)
    (r : Pair6) :
    yangScaleConj i hi (MvPolynomial.weylPderiv R r) = -polyDiffHeisK R i r.1.1 r.1.2 := by
  apply LinearMap.ext; intro q
  change (yangXScaleEquiv i hi).symm
    (MvPolynomial.pderiv r (yangXScaleEquiv i hi q)) = -polyDiffHeisK R i r.1.1 r.1.2 q
  rw [pderiv_yangXScaleEquiv, map_smul, AlgEquiv.symm_apply_apply,
    polyDiffHeisK_apply_lt R i r.2, neg_smul, neg_neg]

/-- All-order Yang–Weyl differential operator realization on `MvPolynomial Pair6 R`. -/
noncomputable def yangWeylOp {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) (p : Pair6) :
    Module.End R (MvPolynomial Pair6 R) :=
  i • yangScaleConj i hi (LieAlgebra.weylRealizationOp b p)

theorem yangWeylOp_def {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) (p : Pair6) :
    yangWeylOp b i hi p = i • ((yangXScaleEquiv i hi).symm.toLinearMap ∘ₗ
      LieAlgebra.weylRealizationOp b p ∘ₗ (yangXScaleEquiv i hi).toLinearMap) := by
  rw [yangWeylOp]; rfl

/-- Antisymmetric $6\times 6$ extension `yangWeylM b i hi μ ν` of `yangWeylOp b i hi`. -/
noncomputable def yangWeylM {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) (μ ν : Fin 6) :
    Module.End R (MvPolynomial Pair6 R) :=
  if h : μ < ν then yangWeylOp b i hi ⟨(μ, ν), h⟩
  else if h' : ν < μ then -yangWeylOp b i hi ⟨(ν, μ), h'⟩ else 0

theorem yangWeylM_def {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) :
    yangWeylM b i hi = fun μ ν =>
      if h : μ < ν then yangWeylOp b i hi ⟨(μ, ν), h⟩
      else if h' : ν < μ then -yangWeylOp b i hi ⟨(ν, μ), h'⟩ else 0 := by
  funext μ ν; rw [yangWeylM]

@[simp] theorem yangWeylM_apply {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) (μ ν : Fin 6) :
    yangWeylM b i hi μ ν =
      if h : μ < ν then yangWeylOp b i hi ⟨(μ, ν), h⟩
      else if h' : ν < μ then -yangWeylOp b i hi ⟨(ν, μ), h'⟩ else 0 := by
  rw [yangWeylM]

theorem yangWeylM_apply_lt {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) {μ ν : Fin 6} (h : μ < ν) :
    yangWeylM b i hi μ ν = yangWeylOp b i hi ⟨(μ, ν), h⟩ := by simp [h]

theorem yangWeylM_apply_gt {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) {μ ν : Fin 6} (h : ν < μ) :
    yangWeylM b i hi μ ν = -yangWeylOp b i hi ⟨(ν, μ), h⟩ := by simp [not_lt_of_gt h, h]

theorem yangWeylM_self {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) (μ : Fin 6) :
    yangWeylM b i hi μ μ = 0 := by simp

theorem yangWeylM_antisymm {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis Pair6 R L) (i : R) (hi : i * i = -1) (μ ν : Fin 6) :
    yangWeylM b i hi μ ν = -yangWeylM b i hi ν μ := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · rw [yangWeylM_apply_lt b i hi h, yangWeylM_apply_gt b i hi h, neg_neg]
  · simp
  · rw [yangWeylM_apply_gt b i hi h, yangWeylM_apply_lt b i hi h]

private theorem yangWeylOp_lie {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis Pair6 R L) {i : R} (_hi : i * i = -1) (p q : Pair6) :
    ⁅yangWeylOp b i _hi p, yangWeylOp b i _hi q⁆ =
      i • ∑ r : Pair6, LieAlgebra.structConst b p q r • yangWeylOp b i _hi r := by
  dsimp only [yangWeylOp]
  rw [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, ← smul_sub, ← smul_sub, ← map_mul, ← map_mul, ← map_sub,
    ← Ring.lie_def, LieAlgebra.weylRealizationOp_lie, map_sum, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul]; simp only [smul_smul]; congr 1; ring

/-- For `so15DeformedBasis g hg`, `yangWeylM` satisfies `IsSo15gGenerators i g` to all orders. -/
theorem yangWeylM_isSo15gGenerators {R : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    {i : R} (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) [Invertible g] :
    IsSo15gGenerators i g (yangWeylM (so15DeformedBasis g hg) i hi) where
  antisymm := yangWeylM_antisymm (so15DeformedBasis g hg) i hi
  diag_zero := yangWeylM_self (so15DeformedBasis g hg) i hi
  bracket μ ν ρ σ := by
    let b := so15DeformedBasis g hg
    have hpair (p q : Pair6) :
        ⁅yangWeylM b i hi p.1.1 p.1.2, yangWeylM b i hi q.1.1 q.1.2⁆ =
          i • (g p.1.1 q.1.1 • yangWeylM b i hi p.1.2 q.1.2 -
            g p.1.1 q.1.2 • yangWeylM b i hi p.1.2 q.1.1 -
            g p.1.2 q.1.1 • yangWeylM b i hi p.1.1 q.1.2 +
            g p.1.2 q.1.2 • yangWeylM b i hi p.1.1 q.1.1) := by
      rw [yangWeylM_apply_lt b i hi p.2, yangWeylM_apply_lt b i hi q.2, yangWeylOp_lie]; congr 1
      have hr (r : Pair6) : LieAlgebra.structConst b p q r • yangWeylOp b i hi r =
          (2 : ℕ) • (structConstTensor g p.1.1 p.1.2 q.1.1 q.1.2 r.1.1 r.1.2 •
            yangWeylM b i hi r.1.1 r.1.2) := by
        rw [structConst_so15DeformedBasis g hg, yangWeylM_apply_lt _ i hi r.2,
          smul_assoc, two_smul R, ← two_nsmul]
      have hsum : (∑ r : Pair6, LieAlgebra.structConst b p q r • yangWeylOp b i hi r) =
          2 • ∑ r : Pair6,
            structConstTensor g p.1.1 p.1.2 q.1.1 q.1.2 r.1.1 r.1.2 •
              yangWeylM b i hi r.1.1 r.1.2 := by
        rw [← Finset.sum_nsmul]; exact Finset.sum_congr rfl fun r _ => hr r
      rw [hsum, ← sum_fin6_skew_eq_two_smul_pair6 (structConstTensor g p.1.1 p.1.2 q.1.1 q.1.2)
        (structConstTensor_swap_out g _ _ _ _) (yangWeylM b i hi) (yangWeylM_antisymm b i hi)
        (yangWeylM_self b i hi)]
      exact sum_structConstTensor_contract g (yangWeylM_antisymm b i hi) _ _ _ _
    have hManti := yangWeylM_antisymm b i hi
    rcases lt_trichotomy μ ν with h1 | rfl | h1 <;>
      rcases lt_trichotomy ρ σ with h2 | rfl | h2
    · exact hpair ⟨(μ, ν), h1⟩ ⟨(ρ, σ), h2⟩
    · simp
    · rw [hManti ρ σ, lie_neg, hpair ⟨(μ, ν), h1⟩ ⟨(σ, ρ), h2⟩]; module
    · simp
    · simp
    · simp
    · rw [hManti μ ν, neg_lie, hpair ⟨(ν, μ), h1⟩ ⟨(ρ, σ), h2⟩]; module
    · simp
    · rw [hManti μ ν, hManti ρ σ, neg_lie, lie_neg, neg_neg,
        hpair ⟨(ν, μ), h1⟩ ⟨(σ, ρ), h2⟩]; module

/-- Iterated power $\mathcal{C}^m_{\mu\nu}{}^{\alpha\beta}$ on antisymmetric $2$-tensors. -/
def weylCMatPow {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    ℕ → Fin 6 → Fin 6 → Fin 6 → Fin 6 → A
  | 0 => fun μ ν α β => ⅟(2 : R) • (deltaPair (R := R) μ ν α β • (1 : A))
  | m + 1 => fun μ ν α β =>
      ∑ ρ : Fin 6, ∑ σ : Fin 6, weylCMatPow g K m μ ν ρ σ * weylCMat g K ρ σ α β

theorem weylCMatPow_zero {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMatPow g K 0 μ ν α β =
      ⅟(2 : R) • (((if μ = α ∧ ν = β then 1 else 0) -
        (if μ = β ∧ ν = α then 1 else 0)) : A) := by
  rw [weylCMatPow]; simp [deltaPair, sub_smul]

theorem weylCMatPow_antisymm_fst {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    ∀ (m : ℕ) (μ ν α β : Fin 6), weylCMatPow g K m μ ν α β = -weylCMatPow g K m ν μ α β
  | 0, μ, ν, α, β => by
    simp only [weylCMatPow]; rw [deltaPair_swap_left μ ν α β, neg_smul, smul_neg]
  | m + 1, μ, ν, α, β => by
    simp only [weylCMatPow, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
      rw [weylCMatPow_antisymm_fst g K m μ ν ρ σ, neg_mul]

theorem weylCMatPow_antisymm_snd {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    ∀ (m : ℕ) (μ ν α β : Fin 6), weylCMatPow g K m μ ν α β = -weylCMatPow g K m μ ν β α
  | 0, μ, ν, α, β => by
    simp only [weylCMatPow]; rw [deltaPair_swap_right μ ν α β, neg_smul, smul_neg]
  | m + 1, μ, ν, α, β => by
    simp only [weylCMatPow, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
      rw [weylCMat_antisymm_snd g K ρ σ α β, mul_neg]

theorem weylCMatPow_diag_fst {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A)
    (m : ℕ) (μ α β : Fin 6) : weylCMatPow g K m μ μ α β = 0 :=
  cancel_two_smul R (weylCMatPow_antisymm_fst g K m μ μ α β)

theorem weylCMatPow_diag_snd {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A)
    (m : ℕ) (μ ν α : Fin 6) : weylCMatPow g K m μ ν α α = 0 :=
  cancel_two_smul R (weylCMatPow_antisymm_snd g K m μ ν α α)

theorem weylCMatPow_one {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMatPow g K 1 μ ν α β = weylCMat g K μ ν α β := by
  have h1 (ρ σ : Fin 6) : weylCMatPow g K 0 μ ν ρ σ * weylCMat g K ρ σ α β =
      ⅟(2 : R) • (deltaPair (R := R) μ ν ρ σ • weylCMat g K ρ σ α β) := by
    rw [weylCMatPow, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul]
  rw [weylCMatPow]; simp_rw [h1, ← Finset.smul_sum]
  rw [deltaPair_contract_skew (fun ρ σ => weylCMat g K ρ σ α β)
    (fun ρ σ => weylCMat_antisymm_fst g K ρ σ α β) μ ν, smul_smul, invOf_mul_self, one_smul]

theorem weylCMatPow_two {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν α β : Fin 6) :
    weylCMatPow g K 2 μ ν α β = weylCMatSq g K μ ν α β := by
  rw [weylCMatPow, weylCMatSq_apply]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by rw [weylCMatPow_one]

theorem weylCMatPow_zero_contract {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (X K : Fin 6 → Fin 6 → A)
    (hX_anti : ∀ α β, X α β = -X β α) (μ ν : Fin 6) :
    (∑ α : Fin 6, ∑ β : Fin 6, X α β * weylCMatPow g K 0 μ ν α β) = X μ ν := by
  have h1 (α β : Fin 6) : X α β * weylCMatPow g K 0 μ ν α β =
      ⅟(2 : R) • (deltaPair (R := R) μ ν α β • X α β) := by
    rw [weylCMatPow, Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_one]
  simp_rw [h1, ← Finset.smul_sum]
  rw [deltaPair_contract_skew X hX_anti μ ν, smul_smul, invOf_mul_self, one_smul]

private theorem yangScaleConj_weylAdMat_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    [Invertible (2 : R)] {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) [Invertible g]
    {i : R} (hi : i * i = -1) :
    ∀ (m : ℕ) (p s : Pair6),
      yangScaleConj i hi ((LieAlgebra.weylAdMat (so15DeformedBasis g hg) ^ m) p s) =
        if m = 0 then (if p = s then 1 else 0)
        else (2 : R) • weylCMatPow g (polyDiffHeisK R i) m p.1.1 p.1.2 s.1.1 s.1.2
  | 0, p, s => by
    rw [pow_zero]; by_cases hps : p = s
    · subst hps; simp [Matrix.one_apply_eq]
    · simp [hps]
  | 1, p, s => by
    rw [pow_one, LieAlgebra.weylAdMat_apply, map_sum]
    have hK_anti := (polyDiffHeis_isHeisenbergPair (R := R) i).k_antisymm
    have hK_diag := (polyDiffHeis_isHeisenbergPair (R := R) i).k_diag
    have hterm (r : Pair6) :
        yangScaleConj i hi
            (LieAlgebra.structConst (so15DeformedBasis g hg) p r s • MvPolynomial.weylPderiv R r) =
          (2 : R) • ((-structConstTensor g p.1.1 p.1.2 r.1.1 r.1.2 s.1.1 s.1.2) •
            polyDiffHeisK R i r.1.1 r.1.2) := by
      rw [map_smul, yangScaleConj_weylPderiv, structConst_so15DeformedBasis g hg, smul_neg,
        smul_assoc, ← smul_neg, ← neg_smul]
    simp_rw [hterm, ← Finset.smul_sum]
    rw [ite_eq_right_iff.mpr (fun h => absurd h Nat.one_ne_zero)]
    conv_lhs => rw [two_smul R, ← two_nsmul]
    rw [← sum_fin6_skew_eq_two_smul_pair6
        (fun α β => -structConstTensor g p.1.1 p.1.2 α β s.1.1 s.1.2)
        (fun α β => by rw [structConstTensor_swap_snd]) (polyDiffHeisK R i) hK_anti hK_diag,
      weylCMatPow_one, weylCMat_apply, smul_smul, mul_neg, mul_invOf_self, neg_one_smul]
    simp only [neg_smul, Finset.sum_neg_distrib]
  | m + 2, p, s => by
    rw [pow_succ, Matrix.mul_apply, map_sum]
    have hstep (r : Pair6) :
        yangScaleConj i hi
            ((LieAlgebra.weylAdMat (so15DeformedBasis g hg) ^ (m + 1)) p r *
              LieAlgebra.weylAdMat (so15DeformedBasis g hg) r s) =
          (2 : R) • (2 : R) •
            (weylCMatPow g (polyDiffHeisK R i) (m + 1) p.1.1 p.1.2 r.1.1 r.1.2 *
              weylCMat g (polyDiffHeisK R i) r.1.1 r.1.2 s.1.1 s.1.2) := by
      rw [map_mul, yangScaleConj_weylAdMat_pow hg hi (m + 1) p r,
        ← pow_one (LieAlgebra.weylAdMat _), yangScaleConj_weylAdMat_pow hg hi 1 r s,
        ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m)),
        ite_eq_right_iff.mpr (fun h => absurd h Nat.one_ne_zero),
        weylCMatPow_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    simp_rw [hstep, ← Finset.smul_sum]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero (m + 1)))]
    congr 1
    have hsym := sum_fin6_skew_mul_eq_two_smul_pair6
      (weylCMatPow g (polyDiffHeisK R i) (m + 1) p.1.1 p.1.2)
      (fun α β => weylCMat g (polyDiffHeisK R i) α β s.1.1 s.1.2)
      (weylCMatPow_antisymm_snd g _ (m + 1) p.1.1 p.1.2)
      (weylCMatPow_diag_snd g _ (m + 1) p.1.1 p.1.2)
      (fun α β => weylCMat_antisymm_fst g _ α β s.1.1 s.1.2)
    change (2 : R) • ∑ r : Pair6, _ = weylCMatPow g (polyDiffHeisK R i) (m + 2) p.1.1 p.1.2 _ _
    rw [two_smul R, ← two_nsmul, ← hsym]; rfl

/-- All-order Duhamel–Bernoulli expansion of `yangWeylM` in terms of `weylCMatPow` (eq. 358). -/
theorem yangWeylOp_eq_duhamel_weylCMat {R : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    {i : R} (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) [Invertible g]
    (μ ν : Fin 6) (q : MvPolynomial Pair6 R) :
    yangWeylM (so15DeformedBasis g hg) i hi μ ν q =
      ∑ m ∈ Finset.range (q.totalDegree + 1),
        algebraMap ℚ R (bernoulli' m / (m.factorial : ℚ)) •
          ∑ α : Fin 6, ∑ β : Fin 6,
            (polyDiffHeisX R α β * weylCMatPow g (polyDiffHeisK R i) m μ ν α β) q := by
  let b := so15DeformedBasis g hg
  have hXanti := (polyDiffHeis_isHeisenbergPair (R := R) i).x_antisymm
  have hXdiag := (polyDiffHeis_isHeisenbergPair (R := R) i).x_diag
  have hterm (m : ℕ) (p : Pair6) :
      i • ∑ s : Pair6, yangScaleConj i hi
          (MvPolynomial.weylMulX R s * (LieAlgebra.weylAdMat b ^ m) p s) =
        ∑ α : Fin 6, ∑ β : Fin 6,
          polyDiffHeisX R α β * weylCMatPow g (polyDiffHeisK R i) m p.1.1 p.1.2 α β := by
    have hs (s : Pair6) :
        i • yangScaleConj i hi (MvPolynomial.weylMulX R s * (LieAlgebra.weylAdMat b ^ m) p s) =
          polyDiffHeisX R s.1.1 s.1.2 * yangScaleConj i hi ((LieAlgebra.weylAdMat b ^ m) p s) := by
      rw [map_mul, yangScaleConj_weylMulX, Algebra.smul_mul_assoc, smul_smul, mul_neg, hi, neg_neg,
        one_smul]
      congr 1; apply LinearMap.ext; intro f; simp [polyDiffHeisX_apply_lt R s.2]
    rw [Finset.smul_sum]; simp_rw [hs]
    cases m with
    | zero =>
      rw [Finset.sum_eq_single p]
      · rw [yangScaleConj_weylAdMat_pow hg hi 0 p p]; simp only [↓reduceIte, mul_one]
        exact (weylCMatPow_zero_contract g (polyDiffHeisX R) (polyDiffHeisK R i)
          hXanti p.1.1 p.1.2).symm
      · intro s _ hsp; rw [yangScaleConj_weylAdMat_pow hg hi 0 p s]; simp [hsp.symm]
      · intro hnot; exact absurd (Finset.mem_univ p) hnot
    | succ m =>
      have hstep (s : Pair6) :
          polyDiffHeisX R s.1.1 s.1.2 *
              yangScaleConj i hi ((LieAlgebra.weylAdMat b ^ (m + 1)) p s) =
            (2 : ℕ) • (polyDiffHeisX R s.1.1 s.1.2 *
              weylCMatPow g (polyDiffHeisK R i) (m + 1) p.1.1 p.1.2 s.1.1 s.1.2) := by
        rw [yangScaleConj_weylAdMat_pow hg hi (m + 1) p s,
          ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m)),
          Algebra.mul_smul_comm, two_smul R, ← two_nsmul]
      rw [Finset.sum_congr rfl fun s _ => hstep s, Finset.sum_nsmul]
      exact (sum_fin6_skew_mul_eq_two_smul_pair6 (polyDiffHeisX R)
        (weylCMatPow g (polyDiffHeisK R i) (m + 1) p.1.1 p.1.2) hXanti hXdiag
        (weylCMatPow_antisymm_snd g _ (m + 1) p.1.1 p.1.2)).symm
  have hpair (p : Pair6) : yangWeylOp b i hi p q =
      ∑ m ∈ Finset.range (q.totalDegree + 1),
        algebraMap ℚ R (bernoulli' m / (m.factorial : ℚ)) •
          ∑ α : Fin 6, ∑ β : Fin 6,
            (polyDiffHeisX R α β * weylCMatPow g (polyDiffHeisK R i) m p.1.1 p.1.2 α β) q := by
    have hdeg := totalDegree_yangXScaleEquiv_le hi q
    rw [yangWeylOp, LinearMap.smul_apply]
    change i • ((yangXScaleEquiv i hi).symm
      (LieAlgebra.weylRealizationOp b p (yangXScaleEquiv i hi q))) = _
    rw [← LieAlgebra.weylRealizationTrunc_apply_of_totalDegree_le b p hdeg,
      LieAlgebra.weylRealizationTrunc_def]
    change i • (yangScaleConj i hi (∑ m ∈ Finset.range (q.totalDegree + 1),
      algebraMap ℚ R (bernoulli' m / (m.factorial : ℚ)) •
        ∑ s : Pair6, MvPolynomial.weylMulX R s * (LieAlgebra.weylAdMat b ^ m) p s) q) = _
    rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_comm i, map_sum, ← LinearMap.smul_apply, hterm m p]
    simp [LinearMap.sum_apply]
  rcases lt_trichotomy μ ν with h | rfl | h
  · rw [yangWeylM_apply_lt b i hi h]; exact hpair ⟨(μ, ν), h⟩
  · simp only [yangWeylM_self, LinearMap.zero_apply]
    exact (Finset.sum_eq_zero fun m _ => by simp [weylCMatPow_diag_fst]).symm
  · rw [yangWeylM_apply_gt b i hi h, LinearMap.neg_apply, hpair ⟨(ν, μ), h⟩,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_; rw [← smul_neg]; congr 1
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [weylCMatPow_antisymm_fst g _ m ν μ α β]
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg]

/-- Coordinate polynomial $X_{\mu\nu} \triangleright 1$ (eq. 372). -/
noncomputable def weylHeisXPoly (R : Type*) [CommRing R] (μ ν : Fin 6) : MvPolynomial Pair6 R :=
  polyDiffHeisX R μ ν 1

theorem weylHeisXPoly_def (R : Type*) [CommRing R] (μ ν : Fin 6) :
    weylHeisXPoly R μ ν = polyDiffHeisX R μ ν 1 := by rw [weylHeisXPoly]

theorem polyDiffHeisX_one (R : Type*) [CommRing R] (μ ν : Fin 6) :
    polyDiffHeisX R μ ν 1 = weylHeisXPoly R μ ν := by rw [weylHeisXPoly]

theorem polyDiffHeisK_one (R : Type*) [CommRing R] (i : R) (μ ν : Fin 6) :
    polyDiffHeisK R i μ ν 1 = 0 := by
  have h := (polyDiffHeis_isHeisenbergPair (R := R) i).k_antisymm
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · simp [polyDiffHeisK_apply_lt R i hlt]
  · rw [(polyDiffHeis_isHeisenbergPair (R := R) i).k_diag μ]; simp
  · rw [h μ ν, LinearMap.neg_apply, polyDiffHeisK_apply_lt R i hgt]; simp

theorem polyDiffHeisX_action_eq_mulLeft {R : Type*} [CommRing R] (μ ν : Fin 6)
    (f : MvPolynomial Pair6 R) : polyDiffHeisX R μ ν f = weylHeisXPoly R μ ν * f := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp [weylHeisXPoly_def, polyDiffHeisX_apply_lt R h]
  · rw [(polyDiffHeis_isHeisenbergPair (R := R) (0 : R)).x_diag μ]; simp [weylHeisXPoly_def]
  · have ha := (polyDiffHeis_isHeisenbergPair (R := R) (0 : R)).x_antisymm μ ν
    rw [ha, LinearMap.neg_apply, polyDiffHeisX_apply_lt R h, weylHeisXPoly_def, ha,
      LinearMap.neg_apply, polyDiffHeisX_apply_lt R h, mul_one, neg_mul]

theorem polyDiffHeisK_comm_mulLeft {R : Type*} [CommRing R] (i : R) (μ ν : Fin 6)
    (f : MvPolynomial Pair6 R) :
    ⁅polyDiffHeisK R i μ ν, LinearMap.mulLeft R f⁆ =
      LinearMap.mulLeft R (polyDiffHeisK R i μ ν f) := by
  apply LinearMap.ext; intro g
  have hanti := (polyDiffHeis_isHeisenbergPair (R := R) i).k_antisymm μ ν
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
      polyDiffHeisK_apply_lt R i h, Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
    ring
  · rw [(polyDiffHeis_isHeisenbergPair (R := R) i).k_diag μ]; simp
  · simp only [Ring.lie_def, hanti, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.neg_apply, polyDiffHeisK_apply_lt R i h,
      Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
    ring

private theorem linear_weylHeisXPoly_eq {R : Type*} [CommRing R] [Algebra ℚ R] (c : R)
    (t : Fin 6 → Fin 6 → R) (ht_anti : ∀ μ ν, t μ ν = -t ν μ) :
    (c * algebraMap ℚ R (1 / 2 : ℚ)) • ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • weylHeisXPoly R μ ν =
      c • ∑ p : Pair6, t p.1.1 p.1.2 • MvPolynomial.X p := by
  let _ := invertibleTwoOfAlgebraRat R
  have hXanti : ∀ μ ν, weylHeisXPoly R μ ν = -weylHeisXPoly R ν μ := fun μ ν => by
    simp [weylHeisXPoly_def, (polyDiffHeis_isHeisenbergPair (R := R) (0 : R)).x_antisymm μ ν]
  have hXdiag : ∀ μ, weylHeisXPoly R μ μ = 0 := fun μ => by
    simp [weylHeisXPoly_def, (polyDiffHeis_isHeisenbergPair (R := R) (0 : R)).x_diag μ]
  rw [sum_fin6_skew_eq_two_smul_pair6 t ht_anti _ hXanti hXdiag, two_nsmul, ← two_smul R,
    smul_smul, ← invOf_two_eq_algebraMap, mul_assoc, invOf_mul_self, mul_one,
    Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp [weylHeisXPoly_def, polyDiffHeisX_apply_lt R p.2]

/-- Power identity for $e^{\frac{i}{2} t^{\mu\nu} \tilde{M}_{\mu\nu}} \triangleright 1$
(eq. 364). -/
theorem yangWeyl_exp_action_one_pow {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis Pair6 R L) {i : R} (hi : i * i = -1)
    {t : Fin 6 → Fin 6 → R} (ht_anti : ∀ μ ν, t μ ν = -t ν μ) (N : ℕ) :
    (((i * algebraMap ℚ R (1 / 2 : ℚ)) •
        ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • yangWeylM b i hi μ ν) ^ N) 1 =
      ((i * algebraMap ℚ R (1 / 2 : ℚ)) •
        ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • weylHeisXPoly R μ ν) ^ N := by
  let _ := invertibleTwoOfAlgebraRat R
  have hL : (i * algebraMap ℚ R (1 / 2 : ℚ)) •
      ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • yangWeylM b i hi μ ν =
      (-1 : R) • yangScaleConj i hi
        (∑ p : Pair6, t p.1.1 p.1.2 • LieAlgebra.weylRealizationOp b p) := by
    rw [sum_fin6_skew_eq_two_smul_pair6 t ht_anti _ (yangWeylM_antisymm b i hi)
      (yangWeylM_self b i hi), two_nsmul, ← two_smul R, smul_smul,
      ← invOf_two_eq_algebraMap, mul_assoc, invOf_mul_self, mul_one, map_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [yangWeylM_apply_lt b i hi p.2, yangWeylOp, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1; rw [mul_comm i (t p.1.1 p.1.2), mul_assoc, hi]; ring
  rw [hL, linear_weylHeisXPoly_eq i t ht_anti, smul_pow, LinearMap.smul_apply, ← map_pow]
  change ((-1 : R) ^ N) • ((yangXScaleEquiv i hi).symm
    (((∑ p : Pair6, t p.1.1 p.1.2 • LieAlgebra.weylRealizationOp b p) ^ N)
      (yangXScaleEquiv i hi 1))) = _
  rw [map_one, LieAlgebra.linear_pow_weylRealizationOp_one b (fun p => t p.1.1 p.1.2) N,
    map_pow, map_sum, ← smul_pow]
  congr 1; simp_rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_smul, yangXScaleEquiv_symm_X]; simp only [smul_smul]; congr 1; ring

/-- Formal `PowerSeries` form of eq. (364). -/
theorem yangWeyl_exp_action_one_powerSeries {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis Pair6 R L) {i : R} (hi : i * i = -1)
    {t : Fin 6 → Fin 6 → R} (ht_anti : ∀ μ ν, t μ ν = -t ν μ) :
    let U := (i * algebraMap ℚ R (1 / 2 : ℚ)) •
      ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • yangWeylM b i hi μ ν
    let u := (i * algebraMap ℚ R (1 / 2 : ℚ)) •
      ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • weylHeisXPoly R μ ν
    PowerSeries.mk (fun n => (algebraMap ℚ R (n.factorial : ℚ)⁻¹ • (U ^ n)) 1) =
      PowerSeries.rescale u (PowerSeries.exp (MvPolynomial Pair6 R)) := by
  intro U u; ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, LinearMap.smul_apply,
    yangWeyl_exp_action_one_pow b hi ht_anti n,
    show (1 : ℚ) / (n.factorial : ℚ) = (n.factorial : ℚ)⁻¹ from one_div _,
    IsScalarTower.algebraMap_apply ℚ R (MvPolynomial Pair6 R), Algebra.smul_def, mul_comm]

private theorem algebraMap_inv_factorial_mul_succ' {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * (((n + 1 : ℕ) : R)) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul]; congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [h1]

/-- Plane-wave differential identity $K^{\mu\nu} \triangleright \frac{u^{N+1}}{(N+1)!} =
t^{\mu\nu} \frac{u^N}{N!}$ (eq. 373). -/
theorem polyDiffHeisK_exp_plane_wave_pow {R : Type*} [CommRing R] [Algebra ℚ R] {i : R}
    (hi : i * i = -1) {t : Fin 6 → Fin 6 → R} (ht_anti : ∀ α β, t α β = -t β α)
    (ht_diag : ∀ α, t α α = 0) (μ ν : Fin 6) (N : ℕ) :
    let u := (i * algebraMap ℚ R (1 / 2 : ℚ)) •
      ∑ α : Fin 6, ∑ β : Fin 6, t α β • weylHeisXPoly R α β
    polyDiffHeisK R i μ ν (algebraMap ℚ R ((N + 1).factorial : ℚ)⁻¹ • u ^ (N + 1)) =
      t μ ν • (algebraMap ℚ R (N.factorial : ℚ)⁻¹ • u ^ N) := by
  intro u
  have hu : u = i • ∑ p : Pair6, t p.1.1 p.1.2 • MvPolynomial.X p :=
    linear_weylHeisXPoly_eq i t ht_anti
  have hKu : polyDiffHeisK R i μ ν u = MvPolynomial.C (t μ ν) := by
    have hK_step (r : Pair6) :
        polyDiffHeisK R i r.1.1 r.1.2 u = MvPolynomial.C (t r.1.1 r.1.2) := by
      rw [polyDiffHeisK_apply_lt R i r.2, hu, Derivation.map_smul, map_sum]
      simp_rw [Derivation.map_smul, MvPolynomial.pderiv_X, Pi.single_apply]
      rw [Finset.sum_eq_single r]
      · simp [smul_smul, neg_mul, ← mul_assoc, hi, MvPolynomial.C_eq_smul_one]
      · intro p _ hpr; simp [hpr]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    rcases lt_trichotomy μ ν with h | rfl | h
    · exact hK_step ⟨(μ, ν), h⟩
    · rw [(polyDiffHeis_isHeisenbergPair (R := R) i).k_diag μ, LinearMap.zero_apply, ht_diag μ,
        map_zero]
    · rw [(polyDiffHeis_isHeisenbergPair (R := R) i).k_antisymm μ ν, LinearMap.neg_apply,
        hK_step ⟨(ν, μ), h⟩, ht_anti μ ν, map_neg]
  have hder (f : MvPolynomial Pair6 R) :
      polyDiffHeisK R i μ ν (f ^ (N + 1)) =
        (((N + 1 : ℕ) : R) • (polyDiffHeisK R i μ ν f * f ^ N)) := by
    rcases lt_trichotomy μ ν with h | rfl | h
    · simp only [polyDiffHeisK_apply_lt R i h, Derivation.leibniz_pow, Nat.add_sub_cancel,
        smul_eq_mul, ← Nat.cast_smul_eq_nsmul R, Algebra.smul_mul_assoc, smul_comm (-i),
        mul_comm (f ^ N)]
    · rw [(polyDiffHeis_isHeisenbergPair (R := R) i).k_diag μ]; simp
    · simp only [(polyDiffHeis_isHeisenbergPair (R := R) i).k_antisymm μ ν, LinearMap.neg_apply,
        polyDiffHeisK_apply_lt R i h, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,
        ← Nat.cast_smul_eq_nsmul R, Algebra.smul_mul_assoc, smul_comm (-i), mul_comm (f ^ N),
        neg_mul, smul_neg]
  rw [LinearMap.map_smul, hder u, hKu, ← MvPolynomial.smul_eq_C_mul,
    smul_comm ((N + 1 : ℕ) : R) (t μ ν), smul_smul, smul_smul, mul_right_comm _ (t μ ν),
    algebraMap_inv_factorial_mul_succ', ← smul_smul, smul_comm]

/-- Formal `PowerSeries` form of eq. (373). -/
theorem polyDiffHeisK_exp_plane_wave_powerSeries {R : Type*} [CommRing R] [Algebra ℚ R] {i : R}
    (hi : i * i = -1) {t : Fin 6 → Fin 6 → R} (ht_anti : ∀ α β, t α β = -t β α)
    (ht_diag : ∀ α, t α α = 0) (μ ν : Fin 6) :
    let u := (i * algebraMap ℚ R (1 / 2 : ℚ)) •
      ∑ α : Fin 6, ∑ β : Fin 6, t α β • weylHeisXPoly R α β
    PowerSeries.mk (fun n => polyDiffHeisK R i μ ν
      (PowerSeries.coeff n (PowerSeries.rescale u (PowerSeries.exp (MvPolynomial Pair6 R))))) =
      PowerSeries.X * (PowerSeries.C (MvPolynomial.C (t μ ν)) *
        PowerSeries.rescale u (PowerSeries.exp (MvPolynomial Pair6 R))) := by
  intro u; ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one, polyDiffHeisK_one,
      PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp, one_div, one_div,
      IsScalarTower.algebraMap_apply ℚ R (MvPolynomial Pair6 R),
      IsScalarTower.algebraMap_apply ℚ R (MvPolynomial Pair6 R),
      mul_comm (u ^ (n + 1)), mul_comm (u ^ n), ← Algebra.smul_def, ← Algebra.smul_def,
      ← MvPolynomial.smul_eq_C_mul, polyDiffHeisK_exp_plane_wave_pow hi ht_anti ht_diag μ ν n]

end AllOrderRealization

end Papers.arxiv_2404_01792
