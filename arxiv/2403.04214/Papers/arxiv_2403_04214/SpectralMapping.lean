module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Wada, "Exponential decay property
   for eigenfunctions of quantum walks", arXiv:2403.04214 (v1),
   https://arxiv.org/abs/2403.04214. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04214.Setup
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky

import PaperLib.Analysis.Fredholm.CalkinAlgebra
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Abstract Segawa--Suzuki Spectral Mapping for Quantum Walks

This module formalizes the abstract spectral mapping principle of Segawa and Suzuki used in
Section 3 of Kazuyuki Wada, "Exponential decay property for eigenfunctions of quantum walks"
(`arXiv:2403.04214v1`). Given a self-adjoint involution `S : H →L[ℂ] H` (`S * S = 1`) and a
coisometry `d : H →L[ℂ] K` (`d.comp (adjoint d) = 1`), we define `coinReflection d`,
`walkUnitary S d`, and `reducedOp S d`, and establish unitarity/self-adjointness, the eigenspace
equivalence
`(walkUnitary S d - lam • 1).ker ≃ₗ[ℂ] (reducedOp S d - Complex.joukowsky lam • 1).ker`,
Calkin parametrix Fredholm transfer, and discrete/essential-spectrum mapping theorems (proved
under standard Lean axioms).

## Main declarations

* `Papers.«arxiv-2403.04214».coinReflection`, `Papers.«arxiv-2403.04214».walkUnitary`,
  `Papers.«arxiv-2403.04214».reducedOp` (using `Complex.joukowsky`)
* `Papers.«arxiv-2403.04214».ker_walkUnitary_equiv_ker_reducedOp`
* `Papers.«arxiv-2403.04214».isFredholm_walkUnitary_sub_of_isFredholm_reducedOp_sub`
* `Papers.«arxiv-2403.04214».mem_discreteSpectrum_walkUnitary_of_mem_realDiscreteSpectrum`
* Unit-circle Joukowsky lifts: `norm_ofReal_add_I_mul_sqrt`, `norm_ofReal_sub_I_mul_sqrt`,
  `ofReal_add_I_mul_sqrt_ne_zero`, `ofReal_sub_I_mul_sqrt_ne_zero`

## Source correspondence

Corresponds to the Segawa--Suzuki spectral mapping principle cited at
`ExpdecayQW2.tex` (`arXiv:2403.04214v1`, Section 3, line 417)
and used in `\label{Thm:FFS}`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter

namespace Papers.arxiv_2403_04214

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section Definitions

/-- Coin reflection operator `2 d^* d - 1` associated with `d : H →L[ℂ] K`. -/
def coinReflection (d : H →L[ℂ] K) : H →L[ℂ] H := (2 : ℂ) • ((adjoint d).comp d) - 1
/-- Definitional unfolding of `coinReflection`. -/
theorem coinReflection_def (d : H →L[ℂ] K) :
    coinReflection d = (2 : ℂ) • ((adjoint d).comp d) - 1 := (rfl)
/-- Pointwise action of `coinReflection`. -/
@[simp, grind =] theorem coinReflection_apply (d : H →L[ℂ] K) (x : H) :
    coinReflection d x = (2 : ℂ) • adjoint d (d x) - x := by
  rw [coinReflection_def, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, comp_apply]

/-- Abstract quantum walk unitary operator `S (2 d^* d - 1)`. -/
def walkUnitary (S : H →L[ℂ] H) (d : H →L[ℂ] K) : H →L[ℂ] H := S * coinReflection d
/-- Definitional unfolding of `walkUnitary`. -/
theorem walkUnitary_def (S : H →L[ℂ] H) (d : H →L[ℂ] K) :
    walkUnitary S d = S * coinReflection d := (rfl)
/-- Pointwise action of `walkUnitary`. -/
@[simp, grind =] theorem walkUnitary_apply (S : H →L[ℂ] H) (d : H →L[ℂ] K) (x : H) :
    walkUnitary S d x = S (coinReflection d x) := by rw [walkUnitary_def, mul_apply_eq_comp]

/-- Reduced operator `d S d^*` on the auxiliary Hilbert space `K`. -/
def reducedOp (S : H →L[ℂ] H) (d : H →L[ℂ] K) : K →L[ℂ] K := (d.comp S).comp (adjoint d)
/-- Definitional unfolding of `reducedOp`. -/
theorem reducedOp_def (S : H →L[ℂ] H) (d : H →L[ℂ] K) :
    reducedOp S d = (d.comp S).comp (adjoint d) := (rfl)
/-- Pointwise action of `reducedOp`. -/
@[simp, grind =] theorem reducedOp_apply (S : H →L[ℂ] H) (d : H →L[ℂ] K) (y : K) :
    reducedOp S d y = d (S (adjoint d y)) := by rw [reducedOp_def, comp_apply, comp_apply]

end Definitions

section BasicProperties

private lemma star_adjoint_comp_self (d : H →L[ℂ] K) :
    star ((adjoint d).comp d) = (adjoint d).comp d := by
  change adjoint ((adjoint d).comp d) = (adjoint d).comp d; rw [adjoint_comp, adjoint_adjoint]

/-- `coinReflection d` is always self-adjoint. -/
theorem coinReflection_isSelfAdjoint (d : H →L[ℂ] K) : IsSelfAdjoint (coinReflection d) := by
  rw [coinReflection_def, isSelfAdjoint_iff, star_sub, star_smul, star_one,
    star_adjoint_comp_self]; norm_num

/-- If `d` is a coisometry (`d.comp (adjoint d) = 1`), then `coinReflection d` squares to `1`. -/
theorem coinReflection_mul_self {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) :
    coinReflection d * coinReflection d = 1 := by
  have hP : (adjoint d).comp d * (adjoint d).comp d = (adjoint d).comp d := by
    change ((adjoint d).comp d).comp ((adjoint d).comp d) = (adjoint d).comp d
    rw [comp_assoc, ← comp_assoc d (adjoint d) d, hd_coiso, one_def, id_comp]
  rw [coinReflection_def]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP]; module

/-- If `d` is a coisometry (`d.comp (adjoint d) = 1`), then `coinReflection d` is unitary. -/
theorem coinReflection_mem_unitary {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) :
    coinReflection d ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, (coinReflection_isSelfAdjoint d).star_eq, coinReflection_mul_self hd_coiso]
  exact ⟨rfl, rfl⟩

/-- Under `IsSelfAdjoint S`, `S * S = 1`, and `d.comp (adjoint d) = 1`, `walkUnitary S d` is
unitary. -/
theorem walkUnitary_mem_unitary {S : H →L[ℂ] H} (hS_sa : IsSelfAdjoint S)
    (hS_sq : S * S = 1) {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) :
    walkUnitary S d ∈ unitary (H →L[ℂ] H) := by
  have hS_u : S ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, hS_sa.star_eq, hS_sq]; exact ⟨rfl, rfl⟩
  rw [walkUnitary_def]; exact Submonoid.mul_mem _ hS_u (coinReflection_mem_unitary hd_coiso)

/-- Under `IsSelfAdjoint S`, `reducedOp S d` is self-adjoint. -/
theorem reducedOp_isSelfAdjoint {S : H →L[ℂ] H} (hS_sa : IsSelfAdjoint S) (d : H →L[ℂ] K) :
    IsSelfAdjoint (reducedOp S d) := by
  rw [reducedOp_def, isSelfAdjoint_iff]
  change adjoint ((d.comp S).comp (adjoint d)) = (d.comp S).comp (adjoint d)
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, hS_sa.adjoint_eq, comp_assoc]

end BasicProperties

section KernelEquiv

private lemma comp_adjoint_d_apply {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    (w : K) : d (adjoint d w) = w := congrArg (fun M : K →L[ℂ] K ↦ M w) hd_coiso

omit [CompleteSpace H] in
private lemma S_comp_S_apply {S : H →L[ℂ] H} (hS_sq : S * S = 1) (x : H) : S (S x) = x :=
  congrArg (fun M : H →L[ℂ] H ↦ M x) hS_sq

private lemma ker_walkUnitary_eq {S : H →L[ℂ] H} (hS_sq : S * S = 1) (d : H →L[ℂ] K)
    {lam : ℂ} {u : H} (hu : u ∈ (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker) :
    (2 : ℂ) • adjoint d (d u) = u + lam • S u := by
  change (walkUnitary S d - lam • (1 : H →L[ℂ] H)) u = 0 at hu
  rw [_root_.sub_apply, walkUnitary_apply, coinReflection_apply, _root_.smul_apply,
    one_apply_eq_self, sub_eq_zero] at hu
  have h1 := congrArg S hu
  rw [S_comp_S_apply hS_sq, map_smul] at h1
  exact eq_add_of_sub_eq' h1

private lemma d_mem_ker_reducedOp {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) {lam : ℂ} (h0 : lam ≠ 0) {u : H}
    (hu : u ∈ (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker) :
    d u ∈ (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker := by
  have heq := ker_walkUnitary_eq hS_sq d hu
  have hd_eq : d u = lam • d (S u) := by
    have h2 := congrArg d heq
    rw [map_smul, comp_adjoint_d_apply hd_coiso, map_add, map_smul, two_smul] at h2
    exact add_left_cancel h2
  have hT_eq : (2 : ℂ) • reducedOp S d (d u) = d (S u) + lam • d u := by
    have h2 := congrArg (fun x : H ↦ d (S x)) heq
    simp only [map_smul, map_add, S_comp_S_apply hS_sq] at h2
    simpa only [reducedOp_apply] using h2
  have hscaled : ((2 : ℂ) * lam) • reducedOp S d (d u) = (1 + lam ^ 2) • d u := by
    rw [mul_comm, ← smul_smul, hT_eq, smul_add, smul_smul, ← hd_eq, sq]; module
  have hjou : (1 + lam ^ 2) / ((2 : ℂ) * lam) = Complex.joukowsky lam := by
    rw [Complex.joukowsky_def]; field_simp [h0]; ring
  change (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) (d u) = 0
  rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, sub_eq_zero]
  rw [← one_smul ℂ (reducedOp S d (d u)),
    ← inv_mul_cancel₀ (a := (2 : ℂ) * lam) (mul_ne_zero (by norm_num) h0),
    ← smul_smul, hscaled, smul_smul, ← hjou, div_eq_inv_mul]

private lemma inv_vec_apply_d {S : H →L[ℂ] H} {d : H →L[ℂ] K}
    (hd_coiso : d.comp (adjoint d) = 1) {lam : ℂ} (h0 : lam ≠ 0) {w : K}
    (hw : w ∈ (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker) :
    d ((1 - lam • S) (adjoint d w)) = ((1 - lam ^ 2) / 2) • w := by
  change (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) w = 0 at hw
  rw [_root_.sub_apply, reducedOp_apply, _root_.smul_apply, one_apply_eq_self, sub_eq_zero] at hw
  simp only [_root_.sub_apply, one_apply_eq_self, _root_.smul_apply, map_sub, map_smul,
    comp_adjoint_d_apply hd_coiso, hw, Complex.joukowsky_def, smul_smul]
  have hc : (1 : ℂ) - lam * ((lam + lam⁻¹) / 2) = (1 - lam ^ 2) / 2 := by
    field_simp [h0]; ring
  rw [← hc, sub_smul, one_smul]

private lemma inv_vec_mem_ker_walkUnitary {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) {lam : ℂ} (h0 : lam ≠ 0) {w : K}
    (hw : w ∈ (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker) :
    (2 / (1 - lam ^ 2)) • (1 - lam • S) (adjoint d w) ∈
      (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker := by
  let u₀ : H := (1 - lam • S) (adjoint d w)
  have hu₀_d : d u₀ = ((1 - lam ^ 2) / 2) • w := inv_vec_apply_d hd_coiso h0 hw
  have hu₀_ker : (walkUnitary S d - lam • (1 : H →L[ℂ] H)) u₀ = 0 := by
    have hC : coinReflection d u₀ = lam • (S (adjoint d w) - lam • adjoint d w) := by
      rw [coinReflection_apply, hu₀_d]
      simp only [u₀, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply, map_smul,
        smul_smul, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]; module
    rw [_root_.sub_apply, walkUnitary_apply, hC, _root_.smul_apply, one_apply_eq_self, map_smul,
      map_sub, S_comp_S_apply hS_sq, map_smul, sub_eq_zero]
    simp only [u₀, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply]
  change (walkUnitary S d - lam • (1 : H →L[ℂ] H)) ((2 / (1 - lam ^ 2)) • u₀) = 0
  rw [map_smul, hu₀_ker, smul_zero]

private lemma ker_walkUnitary_left_inv {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} {lam : ℂ} (hsq : lam ^ 2 ≠ 1)
    (u : (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker) :
    (2 / (1 - lam ^ 2)) • (1 - lam • S) (adjoint d (d u.1)) = u.1 := by
  have hne : 1 - lam ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  have heq := ker_walkUnitary_eq hS_sq d u.2
  have hleft : (1 - lam • S) ((1 + lam • S) u.1) = (1 - lam ^ 2) • u.1 := by
    simp only [_root_.sub_apply, _root_.add_apply, one_apply_eq_self, _root_.smul_apply, map_add,
      map_smul, S_comp_S_apply hS_sq]; module
  have hmul : (1 - lam ^ 2) • u.1 = (2 : ℂ) • (1 - lam • S) (adjoint d (d u.1)) := by
    rw [← hleft, show (1 + lam • S) u.1 = (2 : ℂ) • adjoint d (d u.1) by
      simp only [_root_.add_apply, one_apply_eq_self, _root_.smul_apply, heq], map_smul]
  rw [div_eq_inv_mul, ← smul_smul, ← hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma ker_walkUnitary_right_inv {S : H →L[ℂ] H} {d : H →L[ℂ] K}
    (hd_coiso : d.comp (adjoint d) = 1) {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1)
    (w : (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker) :
    d ((2 / (1 - lam ^ 2)) • (1 - lam • S) (adjoint d w.1)) = w.1 := by
  have hne : 1 - lam ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  rw [map_smul, inv_vec_apply_d hd_coiso h0 w.2, smul_smul,
    show (2 / (1 - lam ^ 2)) * ((1 - lam ^ 2) / 2) = 1 by field_simp [hne], one_smul]

private def kerWalkToReducedLM {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) {lam : ℂ} (h0 : lam ≠ 0) :
    (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker →ₗ[ℂ]
      (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker where
  toFun u := ⟨d u.1, d_mem_ker_reducedOp hS_sq hd_coiso h0 u.2⟩
  map_add' u v := Subtype.ext (map_add d u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul d c u.1)

private def kerReducedToWalkLM {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) {lam : ℂ} (h0 : lam ≠ 0) :
    (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker →ₗ[ℂ]
      (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker where
  toFun w := ⟨(2 / (1 - lam ^ 2)) • (1 - lam • S) (adjoint d w.1),
    inv_vec_mem_ker_walkUnitary hS_sq hd_coiso h0 w.2⟩
  map_add' w₁ w₂ := Subtype.ext (by simp only [Submodule.coe_add, map_add, smul_add])
  map_smul' c w := Subtype.ext (by
    simp only [SetLike.val_smul, map_smul, smul_comm (2 / (1 - lam ^ 2)) c, RingHom.id_apply])

/-- Segawa--Suzuki kernel equivalence: for `lam ≠ 0` and `lam ^ 2 ≠ 1`, the eigenspace
`(walkUnitary S d - lam • 1).ker` is linearly equivalent to
`(reducedOp S d - Complex.joukowsky lam • 1).ker` via `u ↦ d u`. -/
def ker_walkUnitary_equiv_ker_reducedOp {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1) :
    (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker ≃ₗ[ℂ]
      (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker :=
  LinearEquiv.ofLinearMap
    (kerWalkToReducedLM hS_sq hd_coiso h0) (kerReducedToWalkLM hS_sq hd_coiso h0)
    (LinearMap.ext fun w ↦ Subtype.ext (ker_walkUnitary_right_inv hd_coiso h0 hsq w))
    (LinearMap.ext fun u ↦ Subtype.ext (ker_walkUnitary_left_inv hS_sq hsq u))

/-- Forward action of `ker_walkUnitary_equiv_ker_reducedOp` on underlying vectors. -/
theorem ker_walkUnitary_equiv_ker_reducedOp_apply
    {S : H →L[ℂ] H} (hS_sq : S * S = 1) {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1)
    (u : (walkUnitary S d - lam • (1 : H →L[ℂ] H)).ker) :
    (ker_walkUnitary_equiv_ker_reducedOp hS_sq hd_coiso h0 hsq u : K) = d (u : H) := by
  rw [ker_walkUnitary_equiv_ker_reducedOp, LinearEquiv.coe_ofLinearMap]; rfl

/-- Inverse action of `ker_walkUnitary_equiv_ker_reducedOp` on underlying vectors. -/
theorem ker_walkUnitary_equiv_ker_reducedOp_symm_apply
    {S : H →L[ℂ] H} (hS_sq : S * S = 1) {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1)
    (w : (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).ker) :
    ((ker_walkUnitary_equiv_ker_reducedOp hS_sq hd_coiso h0 hsq).symm w : H) =
      (2 / (1 - lam ^ 2)) • (1 - lam • S) (adjoint d (w : K)) := by
  rw [ker_walkUnitary_equiv_ker_reducedOp, LinearEquiv.symm_ofLinearMap]; rfl

end KernelEquiv

section CalkinParametrix

private lemma comp_adjoint_mul_pullback {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    (R₀ : K →L[ℂ] K) :
    (adjoint d).comp d * (adjoint d).comp (R₀.comp d) = (adjoint d).comp (R₀.comp d) ∧
      (adjoint d).comp (R₀.comp d) * (adjoint d).comp d = (adjoint d).comp (R₀.comp d) := by
  refine ⟨?_, ?_⟩
  · change ((adjoint d).comp d).comp ((adjoint d).comp (R₀.comp d)) = (adjoint d).comp (R₀.comp d)
    rw [comp_assoc, ← comp_assoc d (adjoint d) (R₀.comp d), hd_coiso, one_def, id_comp]
  · change ((adjoint d).comp (R₀.comp d)).comp ((adjoint d).comp d) = (adjoint d).comp (R₀.comp d)
    rw [comp_assoc, comp_assoc, ← comp_assoc d (adjoint d) d, hd_coiso, one_def, id_comp]

private lemma walkUnitary_sub_smul_expand (S : H →L[ℂ] H) (d : H →L[ℂ] K) (lam : ℂ) :
    walkUnitary S d - lam • (1 : H →L[ℂ] H) =
      (2 : ℂ) • (S * (adjoint d).comp d) - S - lam • 1 := by
  rw [walkUnitary_def, coinReflection_def, mul_sub, mul_smul_comm, mul_one]

private lemma left_remainder_pullback (S : H →L[ℂ] H) (d : H →L[ℂ] K) (R₀ : K →L[ℂ] K)
    (lam : ℂ) :
    (adjoint d).comp
        ((R₀ * (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) - 1).comp d) =
      (adjoint d).comp (R₀.comp d) * S * (adjoint d).comp d -
        Complex.joukowsky lam • (adjoint d).comp (R₀.comp d) - (adjoint d).comp d := by
  rw [sub_comp, comp_sub,
    show R₀ * (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) =
      R₀.comp ((d.comp S).comp (adjoint d) - Complex.joukowsky lam • 1) by
        rw [reducedOp_def]; rfl]
  simp only [comp_sub, sub_comp, comp_smul, smul_comp, one_def, id_comp, comp_assoc]; rfl

private lemma right_remainder_pullback (S : H →L[ℂ] H) (d : H →L[ℂ] K) (R₀ : K →L[ℂ] K)
    (lam : ℂ) :
    (adjoint d).comp
        (((reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) * R₀ - 1).comp d) =
      (adjoint d).comp d * S * (adjoint d).comp (R₀.comp d) -
        Complex.joukowsky lam • (adjoint d).comp (R₀.comp d) - (adjoint d).comp d := by
  rw [sub_comp, comp_sub,
    show (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) * R₀ =
      ((d.comp S).comp (adjoint d) - Complex.joukowsky lam • 1).comp R₀ by
        rw [reducedOp_def]; rfl]
  simp only [comp_sub, sub_comp, comp_smul, smul_comp, one_def, id_comp, comp_assoc]; rfl

private lemma left_parametrix_identity {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) (R₀ : K →L[ℂ] K)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1) :
    let Rtilde : H →L[ℂ] H := (adjoint d).comp (R₀.comp d)
    let K_L : K →L[ℂ] K := R₀ * (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) - 1
    let Q_L : H →L[ℂ] H := (1 - lam ^ 2)⁻¹ •
      ((1 - lam • S) * (-(lam⁻¹) • (Rtilde * (S - lam • 1)) - S))
    Q_L * (walkUnitary S d - lam • (1 : H →L[ℂ] H)) =
      1 + (2 / (1 - lam ^ 2)) • ((1 - lam • S) * ((adjoint d).comp (K_L.comp d))) := by
  intro Rtilde K_L Q_L
  have hRP : Rtilde * (adjoint d).comp d = Rtilde := (comp_adjoint_mul_pullback hd_coiso R₀).2
  have hS_lam : (S - lam • (1 : H →L[ℂ] H)) * (walkUnitary S d - lam • (1 : H →L[ℂ] H)) =
      (2 : ℂ) • (adjoint d).comp d - ((2 : ℂ) * lam) • (S * (adjoint d).comp d) -
        (1 - lam ^ 2) • (1 : H →L[ℂ] H) := by
    rw [walkUnitary_sub_smul_expand]
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
      ← mul_assoc, hS_sq]; module
  have hR_prod : Rtilde * (S - lam • (1 : H →L[ℂ] H)) *
      (walkUnitary S d - lam • (1 : H →L[ℂ] H)) =
      (-(2 * lam)) • ((adjoint d).comp (K_L.comp d) + (adjoint d).comp d) := by
    rw [mul_assoc, hS_lam, left_remainder_pullback S d R₀ lam, sub_add_cancel]
    simp only [mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
    change (2 : ℂ) • (Rtilde * (adjoint d).comp d) -
      (2 * lam) • (Rtilde * S * (adjoint d).comp d) - (1 - lam ^ 2) • Rtilde = _
    have hc : (2 : ℂ) - (1 - lam ^ 2) = (2 * lam) * Complex.joukowsky lam := by
      rw [Complex.joukowsky_def]; field_simp [h0]; ring
    rw [hRP, smul_sub, smul_smul, neg_mul, ← hc]; module
  have hS_prod : S * (walkUnitary S d - lam • (1 : H →L[ℂ] H)) =
      (2 : ℂ) • (adjoint d).comp d - (1 + lam • S) := by
    rw [walkUnitary_sub_smul_expand]
    simp only [mul_sub, mul_smul_comm, mul_one, ← mul_assoc, hS_sq, one_mul]; module
  have hA : (-(lam⁻¹) • (Rtilde * (S - lam • (1 : H →L[ℂ] H))) - S) *
      (walkUnitary S d - lam • (1 : H →L[ℂ] H)) =
      (2 : ℂ) • ((adjoint d).comp (K_L.comp d)) + (1 + lam • S) := by
    rw [sub_mul, smul_mul_assoc, hR_prod, hS_prod, smul_smul,
      show -(lam⁻¹) * -(2 * lam) = 2 by field_simp [h0]]; module
  have hB : (1 - lam • S) * ((1 : H →L[ℂ] H) + lam • S) = (1 - lam ^ 2) • (1 : H →L[ℂ] H) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hS_sq]; module
  have hne : 1 - lam ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  dsimp only [Q_L]
  rw [smul_mul_assoc, mul_assoc, hA, mul_add, mul_smul_comm, hB, smul_add, smul_smul,
    smul_smul, inv_mul_cancel₀ hne, one_smul, div_eq_inv_mul, add_comm]

private lemma right_parametrix_identity {S : H →L[ℂ] H} (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1) (R₀ : K →L[ℂ] K)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1) :
    let Rtilde : H →L[ℂ] H := (adjoint d).comp (R₀.comp d)
    let K_R : K →L[ℂ] K := (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)) * R₀ - 1
    let Q_R : H →L[ℂ] H := (1 - lam ^ 2)⁻¹ • (((S - lam⁻¹ • 1) * Rtilde * S - S) * (1 - lam • S))
    (walkUnitary S d - lam • (1 : H →L[ℂ] H)) * Q_R =
      1 + (2 / (1 - lam ^ 2)) • (S * ((adjoint d).comp (K_R.comp d)) * S * (1 - lam • S)) := by
  intro Rtilde K_R Q_R
  have hPR : (adjoint d).comp d * Rtilde = Rtilde := (comp_adjoint_mul_pullback hd_coiso R₀).1
  have hU_S : (walkUnitary S d - lam • (1 : H →L[ℂ] H)) * (S - lam⁻¹ • (1 : H →L[ℂ] H)) =
      (2 : ℂ) • (S * (adjoint d).comp d * S) - (2 * lam⁻¹) • (S * (adjoint d).comp d) +
        (lam⁻¹ - lam) • S := by
    rw [walkUnitary_sub_smul_expand]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one,
      mul_assoc, hS_sq]
    simp only [smul_smul, inv_mul_cancel₀ h0, one_smul]; module
  have hU_R : (walkUnitary S d - lam • (1 : H →L[ℂ] H)) *
      ((S - lam⁻¹ • (1 : H →L[ℂ] H)) * Rtilde) =
      (2 : ℂ) • (S * ((adjoint d).comp (K_R.comp d) + (adjoint d).comp d)) := by
    rw [← mul_assoc, hU_S, right_remainder_pullback S d R₀ lam, sub_add_cancel]
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
    change (2 : ℂ) • (S * ((adjoint d).comp d * (S * Rtilde))) -
      (2 * lam⁻¹) • (S * ((adjoint d).comp d * Rtilde)) + (lam⁻¹ - lam) • (S * Rtilde) = _
    have hc : 2 * lam⁻¹ - (lam⁻¹ - lam) = 2 * Complex.joukowsky lam := by
      rw [Complex.joukowsky_def]; field_simp [h0]; ring
    rw [hPR, mul_sub, mul_smul_comm, smul_sub, smul_smul,
      ← mul_assoc ((adjoint d).comp d) S Rtilde, ← hc]; module
  have hU_mul_S : (walkUnitary S d - lam • (1 : H →L[ℂ] H)) * S =
      (2 : ℂ) • (S * (adjoint d).comp d * S) - (1 + lam • S) := by
    rw [walkUnitary_sub_smul_expand]
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc, hS_sq]; module
  have hA : (walkUnitary S d - lam • (1 : H →L[ℂ] H)) *
      ((S - lam⁻¹ • (1 : H →L[ℂ] H)) * Rtilde * S - S) =
      (2 : ℂ) • (S * ((adjoint d).comp (K_R.comp d)) * S) + (1 + lam • S) := by
    rw [mul_sub, ← mul_assoc _ _ S, hU_R, hU_mul_S]
    simp only [smul_mul_assoc, mul_add, add_mul, mul_assoc]; module
  have hB : ((1 : H →L[ℂ] H) + lam • S) * (1 - lam • S) = (1 - lam ^ 2) • (1 : H →L[ℂ] H) := by
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hS_sq]; module
  have hne : 1 - lam ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  dsimp only [Q_R]
  rw [mul_smul_comm, ← mul_assoc, hA, add_mul, smul_mul_assoc, hB, smul_add, smul_smul,
    smul_smul, inv_mul_cancel₀ hne, one_smul, div_eq_inv_mul, add_comm]

private lemma isCompactOperator_pullback {K_op : K →L[ℂ] K} (hK : IsCompactOperator K_op)
    (d : H →L[ℂ] K) : IsCompactOperator ((adjoint d).comp (K_op.comp d)) :=
  (hK.comp_clm d).clm_comp (adjoint d)

/-- Fredholm transfer across the Segawa--Suzuki spectral mapping: for `lam ≠ 0` and `lam ^ 2 ≠ 1`,
if `reducedOp S d - Complex.joukowsky lam • 1` is Fredholm, then `walkUnitary S d - lam • 1` is
Fredholm. -/
theorem isFredholm_walkUnitary_sub_of_isFredholm_reducedOp_sub
    {S : H →L[ℂ] H} (hS_sq : S * S = 1) {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1)
    (hF : (reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)).IsFredholm) :
    (walkUnitary S d - lam • (1 : H →L[ℂ] H)).IsFredholm := by
  obtain ⟨u, hu⟩ := (isUnit_calkinMk_iff_isFredholm (𝕜 := ℂ) (E := K)).mpr hF
  obtain ⟨R₀, hR₀⟩ := calkinMk_surjective (𝕜 := ℂ) (E := K) (u.inv : CalkinAlgebra ℂ K)
  let Tsub : K →L[ℂ] K := reducedOp S d - Complex.joukowsky lam • (1 : K →L[ℂ] K)
  let K_L : K →L[ℂ] K := R₀ * Tsub - 1
  let K_R : K →L[ℂ] K := Tsub * R₀ - 1
  have hK_L : IsCompactOperator K_L := by
    rw [← calkinMk_eq_iff (𝕜 := ℂ) (E := K), map_mul, hR₀,
      show calkinMk ℂ K Tsub = ↑u from hu.symm, u.inv_val, map_one]
  have hK_R : IsCompactOperator K_R := by
    rw [← calkinMk_eq_iff (𝕜 := ℂ) (E := K), map_mul, hR₀,
      show calkinMk ℂ K Tsub = ↑u from hu.symm, u.val_inv, map_one]
  let Rtilde : H →L[ℂ] H := (adjoint d).comp (R₀.comp d)
  let Q_L : H →L[ℂ] H := (1 - lam ^ 2)⁻¹ •
    ((1 - lam • S) * (-(lam⁻¹) • (Rtilde * (S - lam • 1)) - S))
  let Q_R : H →L[ℂ] H := (1 - lam ^ 2)⁻¹ • (((S - lam⁻¹ • 1) * Rtilde * S - S) * (1 - lam • S))
  have hcKL : calkinMk ℂ H ((adjoint d).comp (K_L.comp d)) = 0 :=
    calkinMk_eq_zero_iff.mpr (isCompactOperator_pullback hK_L d)
  have hcKR : calkinMk ℂ H ((adjoint d).comp (K_R.comp d)) = 0 :=
    calkinMk_eq_zero_iff.mpr (isCompactOperator_pullback hK_R d)
  have hcL : calkinMk ℂ H Q_L * calkinMk ℂ H (walkUnitary S d - lam • (1 : H →L[ℂ] H)) = 1 := by
    rw [← map_mul, left_parametrix_identity hS_sq hd_coiso R₀ h0 hsq, map_add, map_one,
      Algebra.smul_def, map_mul, map_mul, hcKL, mul_zero, mul_zero, add_zero]
  have hcR : calkinMk ℂ H (walkUnitary S d - lam • (1 : H →L[ℂ] H)) * calkinMk ℂ H Q_R = 1 := by
    rw [← map_mul, right_parametrix_identity hS_sq hd_coiso R₀ h0 hsq, map_add, map_one,
      Algebra.smul_def, map_mul, map_mul, map_mul, map_mul, hcKR, mul_zero, zero_mul,
      zero_mul, mul_zero, add_zero]
  have hLR : calkinMk ℂ H Q_L = calkinMk ℂ H Q_R := by
    rw [← mul_one (calkinMk ℂ H Q_L), ← hcR, ← mul_assoc, hcL, one_mul]
  exact (isUnit_calkinMk_iff_isFredholm (𝕜 := ℂ) (E := H)).mp
    ⟨⟨calkinMk ℂ H (walkUnitary S d - lam • (1 : H →L[ℂ] H)),
      calkinMk ℂ H Q_L, hLR ▸ hcR, hcL⟩, rfl⟩

end CalkinParametrix

section SpectralMapping

/-- Essential spectrum exclusion transfer across the Segawa--Suzuki mapping. -/
theorem notMem_essentialSpectrum_walkUnitary_of_notMem_essentialSpectrum
    {S : H →L[ℂ] H} (hS_sq : S * S = 1) {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1)
    (hess : Complex.joukowsky lam ∉ essentialSpectrum ℂ (reducedOp S d)) :
    lam ∉ essentialSpectrum ℂ (walkUnitary S d) := by
  rw [mem_essentialSpectrum_iff, not_not] at hess ⊢
  exact isFredholm_walkUnitary_sub_of_isFredholm_reducedOp_sub hS_sq hd_coiso h0 hsq hess

/-- Real essential spectrum exclusion transfer across the Segawa--Suzuki mapping. -/
theorem notMem_essentialSpectrum_walkUnitary_of_notMem_realEssentialSpectrum
    {S : H →L[ℂ] H} (hS_sq : S * S = 1) {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1) {μ : ℝ}
    (hjou : Complex.joukowsky lam = (μ : ℂ))
    (hess : μ ∉ realEssentialSpectrum (reducedOp S d)) :
    lam ∉ essentialSpectrum ℂ (walkUnitary S d) := by
  apply notMem_essentialSpectrum_walkUnitary_of_notMem_essentialSpectrum hS_sq hd_coiso h0 hsq
  rwa [hjou, ← mem_realEssentialSpectrum_iff]

private theorem mem_spectrum_of_nontrivial_ker {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : E →L[ℂ] E} {lam : ℂ}
    (hker : Nontrivial (A - lam • (1 : E →L[ℂ] E)).ker) : lam ∈ spectrum ℂ A := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, hne⟩ := hker
  have hsub : v - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)
  have hker_sub : (A - lam • (1 : E →L[ℂ] E)) (v - w) = 0 := Submodule.sub_mem _ hv hw
  rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self] at hker_sub
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rintro ⟨u, hu⟩
  have h' := congrArg (fun M : E →L[ℂ] E ↦ M (v - w)) u.inv_val
  rw [mul_apply_eq_comp, hu, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    ← neg_sub (A (v - w)), hker_sub, neg_zero, map_zero] at h'
  exact hsub h'.symm

/-- General discrete-spectrum transfer across the Segawa--Suzuki spectral mapping. -/
theorem mem_discreteSpectrum_walkUnitary_of_mem_discreteSpectrum
    {S : H →L[ℂ] H} (hS_sa : IsSelfAdjoint S) (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1)
    (hdisc : Complex.joukowsky lam ∈ discreteSpectrum ℂ (reducedOp S d)) :
    lam ∈ discreteSpectrum ℂ (walkUnitary S d) := by
  rw [mem_discreteSpectrum_iff] at hdisc ⊢
  obtain ⟨x, y, hxy⟩ := nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum
    (reducedOp_isSelfAdjoint hS_sa d) ⟨hdisc.1, hdisc.2⟩
  let e := (ker_walkUnitary_equiv_ker_reducedOp hS_sq hd_coiso h0 hsq).symm
  exact ⟨mem_spectrum_of_nontrivial_ker ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩,
    notMem_essentialSpectrum_walkUnitary_of_notMem_essentialSpectrum
      hS_sq hd_coiso h0 hsq hdisc.2⟩

private lemma ofReal_add_I_mul_sqrt_mul_sub {μ : ℝ} (hμ : |μ| < 1) :
    ((μ : ℂ) + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)) *
      ((μ : ℂ) - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)) = 1 := by
  have hsq : (Real.sqrt (1 - μ ^ 2) : ℂ) ^ 2 = ((1 - μ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by nlinarith [abs_lt.mp hμ])
  push_cast at hsq
  linear_combination -((Real.sqrt (1 - μ ^ 2) : ℂ) ^ 2) * Complex.I_sq + hsq

private lemma star_ofReal_add_I_mul_sqrt (μ : ℝ) :
    star ((μ : ℂ) + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)) =
      (μ : ℂ) - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) := by apply Complex.ext <;> simp

/-- For `|μ| < 1`, the upper unit-circle lift `μ + i √(1 - μ²)` has norm `1`. -/
theorem norm_ofReal_add_I_mul_sqrt {μ : ℝ} (hμ : |μ| < 1) :
    ‖(μ : ℂ) + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)‖ = 1 := by
  have hsum : μ ^ 2 + Real.sqrt (1 - μ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [abs_lt.mp hμ])]; ring
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [← sq, hsum]

/-- For `|μ| < 1`, the lower unit-circle lift `μ - i √(1 - μ²)` has norm `1`. -/
theorem norm_ofReal_sub_I_mul_sqrt {μ : ℝ} (hμ : |μ| < 1) :
    ‖(μ : ℂ) - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)‖ = 1 := by
  rw [← star_ofReal_add_I_mul_sqrt μ, norm_star]; exact norm_ofReal_add_I_mul_sqrt hμ

/-- For `|μ| < 1`, `μ + i √(1 - μ²) ≠ 0`. -/
theorem ofReal_add_I_mul_sqrt_ne_zero {μ : ℝ} (hμ : |μ| < 1) :
    (μ : ℂ) + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) ≠ 0 := fun h ↦ by
  have hn := norm_ofReal_add_I_mul_sqrt hμ; rw [h, norm_zero] at hn; norm_num at hn

/-- For `|μ| < 1`, `μ - i √(1 - μ²) ≠ 0`. -/
theorem ofReal_sub_I_mul_sqrt_ne_zero {μ : ℝ} (hμ : |μ| < 1) :
    (μ : ℂ) - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) ≠ 0 := by
  rw [← star_ofReal_add_I_mul_sqrt μ]; exact star_ne_zero.mpr (ofReal_add_I_mul_sqrt_ne_zero hμ)

/-- For `|μ| < 1`, `(μ + i √(1 - μ²)) ^ 2 ≠ 1`. -/
theorem ofReal_add_I_mul_sqrt_sq_ne_one {μ : ℝ} (hμ : |μ| < 1) :
    ((μ : ℂ) + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)) ^ 2 ≠ 1 := by
  have hrt : 0 < Real.sqrt (1 - μ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hμ])
  intro h; rcases sq_eq_one_iff.mp h with h1 | h1 <;>
    · have him := congrArg Complex.im h1; simp at him; linarith

/-- For `|μ| < 1`, `(μ - i √(1 - μ²)) ^ 2 ≠ 1`. -/
theorem ofReal_sub_I_mul_sqrt_sq_ne_one {μ : ℝ} (hμ : |μ| < 1) :
    ((μ : ℂ) - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)) ^ 2 ≠ 1 := by
  rw [← star_ofReal_add_I_mul_sqrt μ, ← star_pow]
  intro h; apply ofReal_add_I_mul_sqrt_sq_ne_one hμ; simpa using congrArg star h

/-- For `|μ| < 1`, `Complex.joukowsky (μ + i √(1 - μ²)) = μ`. -/
theorem joukowsky_ofReal_add_I_mul_sqrt {μ : ℝ} (hμ : |μ| < 1) :
    Complex.joukowsky ((μ : ℂ) + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)) = (μ : ℂ) := by
  rw [Complex.joukowsky_def, inv_eq_of_mul_eq_one_right (ofReal_add_I_mul_sqrt_mul_sub hμ)]; ring

/-- For `|μ| < 1`, `Complex.joukowsky (μ - i √(1 - μ²)) = μ`. -/
theorem joukowsky_ofReal_sub_I_mul_sqrt {μ : ℝ} (hμ : |μ| < 1) :
    Complex.joukowsky ((μ : ℂ) - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)) = (μ : ℂ) := by
  rw [Complex.joukowsky_def, inv_eq_of_mul_eq_one_left (ofReal_add_I_mul_sqrt_mul_sub hμ)]; ring

/-- Segawa--Suzuki discrete-spectrum mapping (upper unit-circle branch). -/
theorem mem_discreteSpectrum_walkUnitary_of_mem_realDiscreteSpectrum
    {S : H →L[ℂ] H} (hS_sa : IsSelfAdjoint S) (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {μ : ℝ} (hμ_lt : |μ| < 1) (hμ : μ ∈ realDiscreteSpectrum (reducedOp S d)) :
    (μ : ℂ) + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) ∈
      discreteSpectrum ℂ (walkUnitary S d) := by
  refine mem_discreteSpectrum_walkUnitary_of_mem_discreteSpectrum hS_sa hS_sq hd_coiso
    (ofReal_add_I_mul_sqrt_ne_zero hμ_lt) (ofReal_add_I_mul_sqrt_sq_ne_one hμ_lt) ?_
  rwa [joukowsky_ofReal_add_I_mul_sqrt hμ_lt, ← mem_realDiscreteSpectrum_iff]

/-- Conjugate branch of the Segawa--Suzuki discrete-spectrum mapping. -/
theorem mem_discreteSpectrum_walkUnitary_of_mem_realDiscreteSpectrum_conj
    {S : H →L[ℂ] H} (hS_sa : IsSelfAdjoint S) (hS_sq : S * S = 1)
    {d : H →L[ℂ] K} (hd_coiso : d.comp (adjoint d) = 1)
    {μ : ℝ} (hμ_lt : |μ| < 1) (hμ : μ ∈ realDiscreteSpectrum (reducedOp S d)) :
    (μ : ℂ) - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) ∈
      discreteSpectrum ℂ (walkUnitary S d) := by
  refine mem_discreteSpectrum_walkUnitary_of_mem_discreteSpectrum hS_sa hS_sq hd_coiso
    (ofReal_sub_I_mul_sqrt_ne_zero hμ_lt) (ofReal_sub_I_mul_sqrt_sq_ne_one hμ_lt) ?_
  rwa [joukowsky_ofReal_sub_I_mul_sqrt hμ_lt, ← mem_realDiscreteSpectrum_iff]

end SpectralMapping

end Papers.arxiv_2403_04214

end
