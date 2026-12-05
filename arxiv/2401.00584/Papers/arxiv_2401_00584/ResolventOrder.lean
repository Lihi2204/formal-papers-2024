/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.RepresentationOrder
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

/-!
# Resolvents of Semibounded Self-Adjoint Relations and Monotone Order Bridge

Constructs the bounded resolvents `(A + 1)⁻¹` and `(A - γ)⁻¹` (`γ < c`) for any semibounded
self-adjoint relation `A`, establishes the variational order equivalence `t₁ ≤ t₂ ↔ R₂ ≤ R₁`
between closed semibounded forms and their resolvents, constructs the self-adjoint relation
associated with a self-adjoint contraction `0 ≤ L ≤ 1`, and proves the equivalence between strong
resolvent convergence and strong graph convergence.

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.relResolventAddOne`, `relResolventSub`: bounded resolvents `(A + 1)⁻¹`
  and `(A - γ)⁻¹` for `γ < c`.
* `Papers.arxiv_2401_00584.formLe_iff_relResolventAddOne_le`,
  `formLe_iff_relResolventSub_le`: variational order equivalence with Loewner order on resolvents.
* `Papers.arxiv_2401_00584.relOfContraction`: self-adjoint nonnegative relation induced by any
  contraction `0 ≤ L ≤ 1`.
* `Papers.arxiv_2401_00584.TendstoStrongGraph`, `TendstoStrongResolvent`,
  `tendstoStrongResolvent_iff_tendstoStrongGraph`: strong resolvent vs. strong graph equivalence.

## Source correspondence

Supports the monotonicity and convergence theorems in Section 7 of
`arXiv:2401.00584` (`main.tex:2332-2529`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace Papers.arxiv_2401_00584

section ResolventOrder

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma re_inner_le_of_clm_le {A B : H →L[ℂ] H} (h : A ≤ B) (x : H) :
    (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re := by
  have hpos : 0 ≤ (⟪(B - A) x, x⟫_ℂ).re := by
    rw [← RCLike.re_to_complex]
    exact (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  simp only [sub_apply, inner_sub_left, Complex.sub_re] at hpos
  linarith

/-! ### Resolvents of nonnegative and semibounded self-adjoint relations -/

theorem existsUnique_add_one_of_isSelfAdjointRel [CompleteSpace H]
    {A : Submodule ℂ (H × H)} (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) (x : H) :
    ∃! u : H, (u, x - u) ∈ A := by
  have hγ : RelHasLowerBound A 0 := (relIsNonneg_def A).mp hnn
  let Q := relRepSqrt A hA hγ 0 le_rfl
  let tA := formOfRel A hA hγ 0 le_rfl
  have hrep : IsRepresentingMap tA 0 Q := isRepresentingMap_formOfRel A hA hγ 0 le_rfl
  have hcl : IsClosedForm tA := isClosedForm_formOfRel A hA hγ 0 le_rfl
  have hfried := friedrichs_rep_theorem.{u, u} tA hrep.isSemibounded hcl
  have hQ_cl : Q.IsClosed := (hfried.2.2.2.2.2 0 hrep).1
  have hA_eq : A = Q.graph.topologicalClosure.relComp Q.graph.adjoint := by
    rw [hQ_cl.submodule_topologicalClosure_eq, ← relShiftAdd_zero (Q.graph.relComp Q.graph.adjoint),
      ← (hfried.2.2.2.2.2 0 hrep).2, symFormRel_formOfRel]
  obtain ⟨u, hu⟩ := surjective_add_one_relComp_topologicalClosure_adjoint Q.graph x
  have huA : (u, x - u) ∈ A := by rw [hA_eq]; exact hu
  refine ⟨u, huA, fun v hv ↦ ?_⟩
  have hsub : (v - u, -(v - u)) ∈ A := by
    have h := A.sub_mem hv huA
    have heq : (v - u, -(v - u)) = (v, x - v) - (u, x - u) :=
      Prod.ext rfl (by simp only [Prod.snd_sub]; abel)
    rw [heq]
    exact h
  have hlb := ((relHasLowerBound_def A 0).mp hγ (v - u, -(v - u)) hsub).2
  have hre : (⟪v - u, v - u⟫_ℂ).re = ‖v - u‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (v - u)
  dsimp only at hlb
  rw [inner_neg_right, Complex.neg_re, hre, zero_mul] at hlb
  have hn : ‖v - u‖ = 0 := by nlinarith [norm_nonneg (v - u)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The bounded resolvent `(A + 1)⁻¹ : H →L[ℂ] H` of a nonnegative self-adjoint relation `A`. -/
def relResolventAddOne [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ Classical.choose (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)
      map_add' := fun x y ↦ by
        have hx := (Classical.choose_spec (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)).1
        have hy := (Classical.choose_spec (existsUnique_add_one_of_isSelfAdjointRel hA hnn y)).1
        let ux := Classical.choose (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)
        let uy := Classical.choose (existsUnique_add_one_of_isSelfAdjointRel hA hnn y)
        have hmem : (ux + uy, (x + y) - (ux + uy)) ∈ A := by
          have heq : (ux + uy, (x + y) - (ux + uy)) = (ux, x - ux) + (uy, y - uy) :=
            Prod.ext rfl (by simp only [Prod.snd_add]; abel)
          rw [heq]
          exact A.add_mem hx hy
        exact ((Classical.choose_spec
          (existsUnique_add_one_of_isSelfAdjointRel hA hnn (x + y))).2 _ hmem).symm
      map_smul' := fun c x ↦ by
        have hx := (Classical.choose_spec (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)).1
        let ux := Classical.choose (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)
        have hmem : (c • ux, c • x - c • ux) ∈ A := by
          have heq : (c • ux, c • x - c • ux) = c • (ux, x - ux) :=
            Prod.ext rfl (smul_sub c x ux).symm
          rw [heq]
          exact A.smul_mem c hx
        exact ((Classical.choose_spec
          (existsUnique_add_one_of_isSelfAdjointRel hA hnn (c • x))).2 _ hmem).symm }
    1 fun x ↦ by
      change ‖Classical.choose (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)‖ ≤ 1 * ‖x‖
      rw [one_mul]
      set u := Classical.choose (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)
      have hu : (u, x - u) ∈ A :=
        (Classical.choose_spec (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)).1
      have hlb := ((relHasLowerBound_def A 0).mp ((relIsNonneg_def A).mp hnn) _ hu).2
      have hre : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) u
      dsimp only at hlb
      rw [inner_sub_right, Complex.sub_re, hre, zero_mul] at hlb
      have hcs : (⟪u, x⟫_ℂ).re ≤ ‖u‖ * ‖x‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u x)
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0]; exact norm_nonneg x
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        nlinarith

theorem relResolventAddOne_mem [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) (x : H) :
    (relResolventAddOne A hA hnn x, x - relResolventAddOne A hA hnn x) ∈ A :=
  (Classical.choose_spec (existsUnique_add_one_of_isSelfAdjointRel hA hnn x)).1

theorem mem_iff_relResolventAddOne [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) {u v : H} :
    (u, v) ∈ A ↔ relResolventAddOne A hA hnn (u + v) = u := by
  constructor
  · intro huv
    have huv' : (u, (u + v) - u) ∈ A := by simpa only [add_sub_cancel_left] using huv
    exact ((Classical.choose_spec
      (existsUnique_add_one_of_isSelfAdjointRel hA hnn (u + v))).2 u huv').symm
  · intro h
    have hm := relResolventAddOne_mem A hA hnn (u + v)
    rw [h, add_sub_cancel_left] at hm
    exact hm

theorem isSelfAdjoint_relResolventAddOne [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) :
    IsSelfAdjoint (relResolventAddOne A hA hnn) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  let R := relResolventAddOne A hA hnn
  have hx := relResolventAddOne_mem A hA hnn x
  have hy : (R y, y - R y) ∈ A.adjoint :=
    ((isSelfAdjointRel_def A).mp hA).le (relResolventAddOne_mem A hA hnn y)
  have h0 := (Submodule.mem_adjoint_iff A _).mp hy (R x) (x - R x) hx
  dsimp only at h0
  simp only [inner_sub_left, inner_sub_right] at h0
  linear_combination -h0

theorem zero_le_relResolventAddOne [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) :
    0 ≤ relResolventAddOne A hA hnn := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_relResolventAddOne A hA hnn, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  let R := relResolventAddOne A hA hnn
  have hx := relResolventAddOne_mem A hA hnn x
  have hlb := ((relHasLowerBound_def A 0).mp ((relIsNonneg_def A).mp hnn) _ hx).2
  have hnorm_sq : (⟪R x, R x⟫_ℂ).re = ‖R x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (R x)
  dsimp only at hlb
  rw [inner_sub_right, Complex.sub_re, hnorm_sq, zero_mul] at hlb
  rw [RCLike.re_to_complex]
  change 0 ≤ (⟪R x, x⟫_ℂ).re
  linarith [sq_nonneg ‖R x‖]

theorem relResolventAddOne_le_one [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) :
    relResolventAddOne A hA hnn ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  have hsa1 : IsSelfAdjoint (1 : H →L[ℂ] H) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl
  refine ⟨hsa1.sub (isSelfAdjoint_relResolventAddOne A hA hnn), fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  let R := relResolventAddOne A hA hnn
  have hx := relResolventAddOne_mem A hA hnn x
  have hlb := ((relHasLowerBound_def A 0).mp ((relIsNonneg_def A).mp hnn) _ hx).2
  have hconj : (⟪x - R x, R x⟫_ℂ).re = (⟪R x, x - R x⟫_ℂ).re := by
    rw [← inner_conj_symm (𝕜 := ℂ) (x - R x) (R x), Complex.conj_re]
  have hsplit : ⟪(1 - R) x, x⟫_ℂ = ⟪x - R x, x - R x⟫_ℂ + ⟪x - R x, R x⟫_ℂ := by
    rw [sub_apply, one_apply_eq_self, ← inner_add_right, sub_add_cancel]
  have hnorm_sq : (⟪x - R x, x - R x⟫_ℂ).re = ‖x - R x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (x - R x)
  rw [RCLike.re_to_complex, hsplit, Complex.add_re, hnorm_sq, hconj]
  dsimp only at hlb
  linarith [sq_nonneg ‖x - R x‖]

theorem opNorm_relResolventAddOne_le_one [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (hnn : RelIsNonneg A) :
    ‖relResolventAddOne A hA hnn‖ ≤ 1 :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (zero_le_relResolventAddOne A hA hnn)).opNorm_le_of_re_inner_le zero_le_one fun y ↦ by
    rw [RCLike.re_to_complex]
    have h := re_inner_le_of_clm_le (relResolventAddOne_le_one A hA hnn) y
    have hnorm : (⟪(1 : H →L[ℂ] H) y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      simpa only [one_apply_eq_self, RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) y
    linarith

private def relScale (a : ℝ) (S : Submodule ℂ (H × H)) : Submodule ℂ (H × H) where
  carrier := {p : H × H | (p.1, (a : ℂ)⁻¹ • p.2) ∈ S}
  zero_mem' := show (0, (a : ℂ)⁻¹ • (0 : H)) ∈ S by rw [smul_zero]; exact S.zero_mem
  add_mem' := fun {p q} hp hq ↦ by
    change ((p + q).1, (a : ℂ)⁻¹ • (p + q).2) ∈ S
    rw [show (p + q).1 = p.1 + q.1 from rfl, show (p + q).2 = p.2 + q.2 from rfl, smul_add]
    exact S.add_mem hp hq
  smul_mem' := fun c {p} hp ↦ by
    change ((c • p).1, (a : ℂ)⁻¹ • (c • p).2) ∈ S
    rw [show (c • p).1 = c • p.1 from rfl, show (c • p).2 = c • p.2 from rfl,
      smul_comm (a : ℂ)⁻¹ c]
    exact S.smul_mem c hp

private lemma mem_relScale {a : ℝ} {S : Submodule ℂ (H × H)} {p : H × H} :
    p ∈ relScale a S ↔ (p.1, (a : ℂ)⁻¹ • p.2) ∈ S := Iff.rfl

private lemma relScale_one (S : Submodule ℂ (H × H)) : relScale 1 S = S := by
  ext p; simp [mem_relScale]

private lemma isSelfAdjointRel_relScale {a : ℝ} (ha : 0 < a) {S : Submodule ℂ (H × H)}
    (hS : IsSelfAdjointRel S) : IsSelfAdjointRel (relScale a S) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [isSelfAdjointRel_def] at hS ⊢
  ext ⟨u, v⟩
  rw [Submodule.mem_adjoint_iff]
  simp only [mem_relScale]
  constructor
  · intro huv x y hxy
    have hxy' : (x, (a : ℂ)⁻¹ • y) ∈ S := hxy
    have huv' : (u, (a : ℂ)⁻¹ • v) ∈ S.adjoint := hS.le huv
    have h0 := (Submodule.mem_adjoint_iff S _).mp huv' x _ hxy'
    dsimp only at h0
    rw [inner_smul_left, inner_smul_right, ← Complex.ofReal_inv, Complex.conj_ofReal] at h0
    have heq := congrArg ((a : ℂ) * ·) h0
    simp only [mul_zero, mul_sub, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ ha0,
      one_mul] at heq
    exact heq
  · intro h
    rw [hS, Submodule.mem_adjoint_iff]
    intro x y hxy
    have hxy' : (x, (a : ℂ) • y) ∈ relScale a S := by
      rw [mem_relScale, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      exact hxy
    have h0 := h x ((a : ℂ) • y) hxy'
    rw [inner_smul_left, Complex.conj_ofReal] at h0
    rw [inner_smul_right]
    have h0' := congrArg ((a : ℂ)⁻¹ * ·) h0
    simp only [mul_zero, mul_sub, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at h0'
    exact h0'

private lemma relIsNonneg_relScale {a : ℝ} (ha : 0 < a) {S : Submodule ℂ (H × H)}
    (hS : RelIsNonneg S) : RelIsNonneg (relScale a S) := by
  rw [relIsNonneg_def, relHasLowerBound_def]
  intro p hp
  have h1 := (relHasLowerBound_def S 0).mp ((relIsNonneg_def S).mp hS) _ hp
  dsimp only at h1
  rw [inner_smul_right, zero_mul] at h1
  have h1' : (a : ℂ)⁻¹.im = 0 := by rw [← Complex.ofReal_inv, Complex.ofReal_im]
  have h1r : (a : ℂ)⁻¹.re = a⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have him : (⟪p.1, p.2⟫_ℂ).im = 0 := by
    have h1im := h1.1
    rw [Complex.mul_im, h1r, h1', zero_mul, add_zero] at h1im
    exact (mul_eq_zero.mp h1im).resolve_left (inv_ne_zero ha.ne')
  have hre : 0 ≤ (⟪p.1, p.2⟫_ℂ).re := by
    have h1re := h1.2
    rw [Complex.mul_re, h1r, h1', zero_mul, sub_zero] at h1re
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr ha)).mp h1re
  exact ⟨him, by rw [zero_mul]; exact hre⟩

private lemma relScale_shiftSub_sa {A : Submodule ℂ (H × H)} (hA : IsSelfAdjointRel A)
    {c γ : ℝ} (hγ : γ < c) :
    IsSelfAdjointRel (relScale (c - γ)⁻¹ (relShiftSub A c)) :=
  isSelfAdjointRel_relScale (inv_pos.mpr (sub_pos.mpr hγ))
    ((isSelfAdjointRel_relShiftSub_iff A c).mpr hA)

private lemma relScale_shiftSub_nn {A : Submodule ℂ (H × H)} {c : ℝ} (hc : RelHasLowerBound A c)
    {γ : ℝ} (hγ : γ < c) :
    RelIsNonneg (relScale (c - γ)⁻¹ (relShiftSub A c)) :=
  relIsNonneg_relScale (inv_pos.mpr (sub_pos.mpr hγ))
    ((relIsNonneg_def _).mpr ((relHasLowerBound_relShiftSub_iff A c 0).mpr (by simpa using hc)))

/-- The bounded resolvent `(A - γ)⁻¹ : H →L[ℂ] H` for any self-adjoint relation `A` with
lower bound `c` and shift `γ < c` (`main.tex:2519`). -/
def relResolventSub [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A)
    {c : ℝ} (hc : RelHasLowerBound A c) {γ : ℝ} (hγ : γ < c) : H →L[ℂ] H :=
  relResolventAddOne (relScale (c - γ)⁻¹ (relShiftSub A c))
    (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ) ∘L
    ((((c - γ)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H))

private lemma relResolventSub_apply [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {c : ℝ} (hc : RelHasLowerBound A c) {γ : ℝ} (hγ : γ < c) (x : H) :
    relResolventSub A hA hc hγ x =
      relResolventAddOne (relScale (c - γ)⁻¹ (relShiftSub A c))
        (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ)
        ((((c - γ)⁻¹ : ℝ) : ℂ) • x) := by
  simp only [relResolventSub, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self]

theorem relResolventSub_mem [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A)
    {c : ℝ} (hc : RelHasLowerBound A c) {γ : ℝ} (hγ : γ < c) (x : H) :
    (relResolventSub A hA hc hγ x, x + (γ : ℂ) • relResolventSub A hA hc hγ x) ∈ A := by
  have hne : ((c - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hγ).ne'
  have hm := relResolventAddOne_mem (relScale (c - γ)⁻¹ (relShiftSub A c))
    (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ) ((((c - γ)⁻¹ : ℝ) : ℂ) • x)
  rw [← relResolventSub_apply A hA hc hγ x] at hm
  rw [mem_relScale, mem_relShiftSub, ← Complex.ofReal_inv, inv_inv] at hm
  have heq : ((c - γ : ℝ) : ℂ) • ((((c - γ)⁻¹ : ℝ) : ℂ) • x - relResolventSub A hA hc hγ x) +
      (c : ℂ) • relResolventSub A hA hc hγ x = x + (γ : ℂ) • relResolventSub A hA hc hγ x := by
    rw [smul_sub, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hne, one_smul]
    push_cast
    module
  simpa only [heq] using hm

theorem mem_iff_relResolventSub [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {c : ℝ} (hc : RelHasLowerBound A c) {γ : ℝ} (hγ : γ < c)
    {u v : H} :
    (u, v) ∈ A ↔ relResolventSub A hA hc hγ (v - (γ : ℂ) • u) = u := by
  have hne : ((c - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hγ).ne'
  constructor
  · intro huv
    have hmem : (u, ((((c - γ)⁻¹ : ℝ) : ℂ) • (v - (γ : ℂ) • u)) - u) ∈
        relScale (c - γ)⁻¹ (relShiftSub A c) := by
      rw [mem_relScale, mem_relShiftSub, ← Complex.ofReal_inv, inv_inv]
      have heq : ((c - γ : ℝ) : ℂ) • (((((c - γ)⁻¹ : ℝ) : ℂ) • (v - (γ : ℂ) • u)) - u) +
          (c : ℂ) • u = v := by
        rw [smul_sub, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hne, one_smul]
        push_cast
        module
      simpa only [heq] using huv
    have hm := (mem_iff_relResolventAddOne (relScale (c - γ)⁻¹ (relShiftSub A c))
      (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ)).mp hmem
    have hsum : u + (((((c - γ)⁻¹ : ℝ) : ℂ) • (v - (γ : ℂ) • u)) - u) =
        (((c - γ)⁻¹ : ℝ) : ℂ) • (v - (γ : ℂ) • u) := add_sub_cancel _ _
    rw [hsum, ← relResolventSub_apply A hA hc hγ] at hm
    exact hm
  · intro h
    have hm := relResolventSub_mem A hA hc hγ (v - (γ : ℂ) • u)
    rw [h, sub_add_cancel] at hm
    exact hm

theorem isSelfAdjoint_relResolventSub [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {c : ℝ} (hc : RelHasLowerBound A c) {γ : ℝ} (hγ : γ < c) :
    IsSelfAdjoint (relResolventSub A hA hc hγ) := by
  have hB_sa := isSelfAdjoint_relResolventAddOne (relScale (c - γ)⁻¹ (relShiftSub A c))
    (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, LinearMap.IsSymmetric] at hB_sa ⊢
  simp only [ContinuousLinearMap.coe_coe] at hB_sa ⊢
  intro x y
  rw [relResolventSub_apply A hA hc hγ x, relResolventSub_apply A hA hc hγ y,
    map_smul, map_smul, inner_smul_left, inner_smul_right, hB_sa x y, Complex.conj_ofReal]

theorem zero_le_relResolventSub [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {c : ℝ} (hc : RelHasLowerBound A c) {γ : ℝ} (hγ : γ < c) :
    0 ≤ relResolventSub A hA hc hγ := by
  have ha : 0 < (c - γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ)
  have hB0 := zero_le_relResolventAddOne (relScale (c - γ)⁻¹ (relShiftSub A c))
    (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_relResolventSub A hA hc hγ, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, relResolventSub_apply A hA hc hγ x,
    map_smul, inner_smul_left, Complex.conj_ofReal]
  have hre : 0 ≤ RCLike.re ⟪relResolventAddOne (relScale (c - γ)⁻¹ (relShiftSub A c))
      (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ) x, x⟫_ℂ := by
    simpa only [ContinuousLinearMap.reApplyInnerSelf_apply] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hB0).re_inner_nonneg_left x
  rw [RCLike.re_to_complex] at hre ⊢
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg ha.le hre

theorem opNorm_relResolventSub_le [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {c : ℝ} (hc : RelHasLowerBound A c) {γ : ℝ} (hγ : γ < c) :
    ‖relResolventSub A hA hc hγ‖ ≤ (c - γ)⁻¹ := by
  have ha : 0 < (c - γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ)
  let B := relResolventAddOne (relScale (c - γ)⁻¹ (relShiftSub A c))
    (relScale_shiftSub_sa hA hγ) (relScale_shiftSub_nn hc hγ)
  have hnorm1 : ‖B‖ ≤ 1 := opNorm_relResolventAddOne_le_one _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ ha.le fun x ↦ ?_
  rw [relResolventSub_apply A hA hc hγ x]
  calc ‖B ((((c - γ)⁻¹ : ℝ) : ℂ) • x)‖
      ≤ 1 * ‖((((c - γ)⁻¹ : ℝ) : ℂ) • x)‖ := B.le_of_opNorm_le hnorm1 _
    _ = ‖(((c - γ)⁻¹ : ℝ) : ℂ)‖ * ‖x‖ := by rw [one_mul, norm_smul]
    _ = (c - γ)⁻¹ * ‖x‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]

theorem relResolventSub_c_sub_one [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {c : ℝ} (hc : RelHasLowerBound A c) :
    relResolventSub A hA hc (by linarith : c - 1 < c) =
      relResolventAddOne (relShiftSub A c)
        ((isSelfAdjointRel_relShiftSub_iff A c).mpr hA)
        ((relIsNonneg_def _).mpr
          ((relHasLowerBound_relShiftSub_iff A c 0).mpr (by simpa using hc))) := by
  ext x
  have hm := relResolventSub_mem A hA hc (by linarith : c - 1 < c) x
  have hm' : (relResolventSub A hA hc (by linarith : c - 1 < c) x,
      x - relResolventSub A hA hc (by linarith : c - 1 < c) x) ∈ relShiftSub A c := by
    rw [mem_relShiftSub]
    convert hm using 2
    push_cast
    module
  have h1 := ((mem_iff_relResolventAddOne (relShiftSub A c)
    ((isSelfAdjointRel_relShiftSub_iff A c).mpr hA)
    ((relIsNonneg_def _).mpr
      ((relHasLowerBound_relShiftSub_iff A c 0).mpr (by simpa using hc)))
    (u := relResolventSub A hA hc (by linarith : c - 1 < c) x)
    (v := x - relResolventSub A hA hc (by linarith : c - 1 < c) x)).mp hm').symm
  simpa only [add_sub_cancel] using h1

/-! ### Variational order bridge between closed nonnegative forms and resolvents -/

private lemma symFormRel_pair_shiftAdd_one [CompleteSpace H] {t : SesquilinearForm H}
    (ht : t.IsNonnegative) (hcl : IsClosedForm t) (x : H) :
    let A := symFormRel t
    let hA := (friedrichs_rep_theorem.{u, u} t ht.isSemibounded hcl).1
    let hnn : RelIsNonneg A :=
      (relIsNonneg_def A).mpr
        (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t).mp ht))
    let u := relResolventAddOne A hA hnn x
    ∃ hu : u ∈ (t.shiftAdd 1).domain, ∀ ψ : (t.shiftAdd 1).domain,
      (t.shiftAdd 1).form ⟨u, hu⟩ ψ = ⟪(ψ : H), x⟫_ℂ := by
  intro A hA hnn u
  have hm := relResolventAddOne_mem A hA hnn x
  obtain ⟨hu, hpair⟩ := mem_symFormRel.mp hm
  refine ⟨hu, fun ψ ↦ ?_⟩
  rw [SesquilinearForm.shiftAdd_form t 1 ⟨u, hu⟩ ψ]
  change t.form ⟨u, hu⟩ ⟨ψ.1, ψ.2⟩ + ((1 : ℝ) : ℂ) * ⟪(ψ : H), u⟫_ℂ = ⟪(ψ : H), x⟫_ℂ
  have hp : t.form ⟨u, hu⟩ ⟨ψ.1, ψ.2⟩ = ⟪(ψ : H), x - u⟫_ℂ := hpair ⟨ψ.1, ψ.2⟩
  rw [hp, Complex.ofReal_one, one_mul, ← inner_add_right, sub_add_cancel]

theorem formLe_imp_relResolventAddOne_le [CompleteSpace H] {t₁ t₂ : SesquilinearForm H}
    (ht₁ : t₁.IsNonnegative) (hcl₁ : IsClosedForm t₁)
    (ht₂ : t₂.IsNonnegative) (hcl₂ : IsClosedForm t₂)
    (hle : FormLe t₁ t₂) :
    relResolventAddOne (symFormRel t₂) (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).1
        ((relIsNonneg_def _).mpr
          (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₂).mp ht₂))) ≤
      relResolventAddOne (symFormRel t₁) (friedrichs_rep_theorem.{u, u} t₁ ht₁.isSemibounded hcl₁).1
        ((relIsNonneg_def _).mpr
          (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₁).mp ht₁))) := by
  let A₁ := symFormRel t₁
  let A₂ := symFormRel t₂
  let hA₁ := (friedrichs_rep_theorem.{u, u} t₁ ht₁.isSemibounded hcl₁).1
  let hA₂ := (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).1
  let hnn₁ : RelIsNonneg A₁ :=
    (relIsNonneg_def A₁).mpr
      (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₁).mp ht₁))
  let hnn₂ : RelIsNonneg A₂ :=
    (relIsNonneg_def A₂).mpr
      (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₂).mp ht₂))
  let R₁ := relResolventAddOne A₁ hA₁ hnn₁
  let R₂ := relResolventAddOne A₂ hA₂ hnn₂
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_relResolventAddOne A₁ hA₁ hnn₁).sub
    (isSelfAdjoint_relResolventAddOne A₂ hA₂ hnn₂), fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  obtain ⟨hu₁, hp₁⟩ := symFormRel_pair_shiftAdd_one ht₁ hcl₁ x
  obtain ⟨hu₂, hp₂⟩ := symFormRel_pair_shiftAdd_one ht₂ hcl₂ x
  obtain ⟨hdom, hdiag_le⟩ := (formLe_def t₁ t₂).mp hle
  let u₁ : (t₁.shiftAdd 1).domain := ⟨R₁ x, hu₁⟩
  let u₂ : (t₂.shiftAdd 1).domain := ⟨R₂ x, hu₂⟩
  let u₂₁ : (t₁.shiftAdd 1).domain := ⟨R₂ x, hdom hu₂⟩
  let d : (t₁.shiftAdd 1).domain := u₁ - u₂₁
  have hs₁ : (t₁.shiftAdd 1).IsNonnegative :=
    (SesquilinearForm.isNonnegative_def _).mpr
      ((SesquilinearForm.hasLowerBound_shiftAdd_iff t₁ 1 0).mpr
        (by simpa using ((SesquilinearForm.isNonnegative_def t₁).mp ht₁).mono (by linarith)))
  have hdiag_nn : 0 ≤ ((t₁.shiftAdd 1).diag d).re :=
    ((SesquilinearForm.isNonnegative_iff _).mp hs₁ d).2
  have hform_exp : (t₁.shiftAdd 1).diag d =
      (t₁.shiftAdd 1).form u₁ u₁ - (t₁.shiftAdd 1).form u₁ u₂₁ -
        (t₁.shiftAdd 1).form u₂₁ u₁ + (t₁.shiftAdd 1).form u₂₁ u₂₁ := by
    rw [SesquilinearForm.diag_def]
    change (t₁.shiftAdd 1).form (u₁ - u₂₁) (u₁ - u₂₁) = _
    simp only [map_sub, LinearMap.sub_apply]
    ring
  have h11 : (t₁.shiftAdd 1).form u₁ u₁ = ⟪R₁ x, x⟫_ℂ := hp₁ u₁
  have h12 : (t₁.shiftAdd 1).form u₁ u₂₁ = ⟪R₂ x, x⟫_ℂ := hp₁ u₂₁
  have h21 : (t₁.shiftAdd 1).form u₂₁ u₁ = starRingEnd ℂ ⟪R₂ x, x⟫_ℂ := by
    have hsym := (SesquilinearForm.isSymmetric_def (t₁.shiftAdd 1)).mp
      ((SesquilinearForm.isSymmetric_shiftAdd_iff t₁ 1).mpr ht₁.isSymmetric) u₂₁ u₁
    rw [hsym, Complex.star_def, h12]
  have h22_le : ((t₁.shiftAdd 1).form u₂₁ u₂₁).re ≤ (⟪R₂ x, x⟫_ℂ).re := by
    have hle' := (formLe_def (t₁.shiftAdd 1) (t₂.shiftAdd 1)).mp
      ((formLe_shiftAdd_iff t₁ t₂ 1).mpr hle)
    have hd := (hle'.2 u₂).2.2
    dsimp only [u₂] at hd
    have hp₂' : (t₂.shiftAdd 1).diag ⟨R₂ x, hu₂⟩ = ⟪R₂ x, x⟫_ℂ := hp₂ ⟨R₂ x, hu₂⟩
    rw [hp₂'] at hd
    exact hd
  rw [hform_exp, h11, h12, h21, Complex.add_re, Complex.sub_re, Complex.sub_re,
    Complex.conj_re] at hdiag_nn
  have hdiff_re : (⟪(R₁ - R₂) x, x⟫_ℂ).re = (⟪R₁ x, x⟫_ℂ).re - (⟪R₂ x, x⟫_ℂ).re := by
    rw [sub_apply, inner_sub_left, Complex.sub_re]
  rw [RCLike.re_to_complex, hdiff_re]
  linarith

private lemma closed_form_tendsto_dom {t : SesquilinearForm H}
    (ht : t.IsNonnegative) (hcl : IsClosedForm t) {φn : ℕ → t.domain} {φ : H}
    (hlim : Tendsto (fun n ↦ (φn n : H)) atTop (𝓝 φ))
    (hcau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (t.diag (φn m - φn n)).re < ε) :
    ∃ hφ : φ ∈ t.domain,
      Tendsto (fun n ↦ (t.diag (φn n)).re) atTop (𝓝 (t.diag ⟨φ, hφ⟩).re) := by
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t
    ((SesquilinearForm.isNonnegative_def t).mp ht)
  have hQ_cl : Q.IsClosed := (isClosedForm_iff_isClosed hQ.isRepresentingMap).mp hcl
  have hQ_cau : CauchySeq (fun n ↦ Q ⟨(φn n).1,
      (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn n).2⟩) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcau (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    have hdiag_eq : ∀ ψ : t.domain,
        (t.diag ψ).re =
          ‖Q ⟨ψ.1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr ψ.2⟩‖ ^ 2 :=
      fun ψ ↦ by
        let ψQ : Q.domain :=
          ⟨ψ.1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr ψ.2⟩
        have hd := congrArg Complex.re (hQ.isRepresentingMap.diag_eq ψQ)
        rw [Complex.ofReal_re, zero_mul, zero_add] at hd
        have hsub : (⟨ψQ.1, hQ.isRepresentingMap.domain_eq ▸ ψQ.2⟩ : t.domain) = ψ :=
          Subtype.ext rfl
        change (t.diag ⟨ψQ.1, _⟩).re = ‖Q ψQ‖ ^ 2 at hd
        rwa [hsub] at hd
    have hre : (t.diag (φn m - φn n)).re =
        ‖Q ⟨(φn m).1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn m).2⟩ -
          Q ⟨(φn n).1,
            (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn n).2⟩‖ ^ 2 := by
      have hmem : ((φn m - φn n : t.domain) : H) ∈ Q.domain :=
        (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn m - φn n).2
      have hsub_eq : (⟨(φn m - φn n).1, hmem⟩ : Q.domain) =
          ⟨(φn m).1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn m).2⟩ -
          ⟨(φn n).1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn n).2⟩ :=
        Subtype.ext rfl
      rw [hdiag_eq (φn m - φn n), hsub_eq, Q.map_sub]
    rw [dist_eq_norm]
    rw [hre] at hlt
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hQ_cau
  have hmem_gr : (φ, g) ∈ Q.graph :=
    (hQ_cl : IsClosed (Q.graph : Set (H × K))).mem_of_tendsto (hlim.prodMk_nhds hg)
      (Filter.Eventually.of_forall fun n ↦ Q.mem_graph
        ⟨(φn n).1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn n).2⟩)
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hmem_gr
  dsimp only at hz1 hz2
  have hφ_Q : φ ∈ Q.domain := hz1 ▸ z.2
  have hφ : φ ∈ t.domain := (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mp hφ_Q
  refine ⟨hφ, ?_⟩
  have hQφ : Q ⟨φ, hφ_Q⟩ = g := by
    rw [← hz2]
    congr 1
    exact Subtype.ext hz1.symm
  have hnorm_lim : Tendsto (fun n ↦ ‖Q ⟨(φn n).1,
      (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn n).2⟩‖ ^ 2) atTop
      (𝓝 (‖Q ⟨φ, hφ_Q⟩‖ ^ 2)) := by
    rw [hQφ]
    exact ((continuous_norm.continuousAt.tendsto.comp hg).pow 2).congr fun _ ↦ rfl
  have hdiag_eq : ∀ ψ : t.domain,
      (t.diag ψ).re =
        ‖Q ⟨ψ.1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr ψ.2⟩‖ ^ 2 :=
    fun ψ ↦ by
      let ψQ : Q.domain :=
        ⟨ψ.1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr ψ.2⟩
      have hd := congrArg Complex.re (hQ.isRepresentingMap.diag_eq ψQ)
      rw [Complex.ofReal_re, zero_mul, zero_add] at hd
      have hsub : (⟨ψQ.1, hQ.isRepresentingMap.domain_eq ▸ ψQ.2⟩ : t.domain) = ψ :=
        Subtype.ext rfl
      change (t.diag ⟨ψQ.1, _⟩).re = ‖Q ψQ‖ ^ 2 at hd
      rwa [hsub] at hd
  have h1 : (fun n ↦ (t.diag (φn n)).re) = fun n ↦ ‖Q ⟨(φn n).1,
      (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φn n).2⟩‖ ^ 2 :=
    funext fun n ↦ hdiag_eq (φn n)
  have h2 : (t.diag ⟨φ, hφ⟩).re = ‖Q ⟨φ, hφ_Q⟩‖ ^ 2 := hdiag_eq ⟨φ, hφ⟩
  rw [h1, h2]
  exact hnorm_lim

theorem relResolventAddOne_le_imp_formLe [CompleteSpace H] {t₁ t₂ : SesquilinearForm H}
    (ht₁ : t₁.IsNonnegative) (hcl₁ : IsClosedForm t₁)
    (ht₂ : t₂.IsNonnegative) (hcl₂ : IsClosedForm t₂)
    (hle : relResolventAddOne (symFormRel t₂)
        (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).1
        ((relIsNonneg_def _).mpr
          (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₂).mp ht₂))) ≤
      relResolventAddOne (symFormRel t₁)
        (friedrichs_rep_theorem.{u, u} t₁ ht₁.isSemibounded hcl₁).1
        ((relIsNonneg_def _).mpr
          (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₁).mp ht₁)))) :
    FormLe t₁ t₂ := by
  let A₁ := symFormRel t₁
  let A₂ := symFormRel t₂
  let hA₁ := (friedrichs_rep_theorem.{u, u} t₁ ht₁.isSemibounded hcl₁).1
  let hA₂ := (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).1
  let hnn₁ : RelIsNonneg A₁ :=
    (relIsNonneg_def A₁).mpr
      (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₁).mp ht₁))
  let hnn₂ : RelIsNonneg A₂ :=
    (relIsNonneg_def A₂).mpr
      (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₂).mp ht₂))
  let R₁ := relResolventAddOne A₁ hA₁ hnn₁
  let R₂ := relResolventAddOne A₂ hA₂ hnn₂
  have hR₁_pos : 0 ≤ R₁ := zero_le_relResolventAddOne A₁ hA₁ hnn₁
  have hR₂_pos : 0 ≤ R₂ := zero_le_relResolventAddOne A₂ hA₂ hnn₂
  let Q₁ : H →ₗ.[ℂ] H :=
    { domain := ⊤
      toFun := R₂.posSqrt.toLinearMap.comp (Submodule.subtype (⊤ : Submodule ℂ H)) }
  let Q₂ : H →ₗ.[ℂ] H :=
    { domain := ⊤
      toFun := R₁.posSqrt.toLinearMap.comp (Submodule.subtype (⊤ : Submodule ℂ H)) }
  have hQ₁_apply : ∀ x : H, Q₁ ⟨x, trivial⟩ = R₂.posSqrt x := fun _ ↦ rfl
  have hQ₂_apply : ∀ x : H, Q₂ ⟨x, trivial⟩ = R₁.posSqrt x := fun _ ↦ rfl
  have hcd : IsContractivelyDominated Q₁ Q₂ := by
    rw [isContractivelyDominated_def]
    refine ⟨le_rfl, fun x ↦ ?_⟩
    change ‖R₂.posSqrt x.1‖ ≤ ‖R₁.posSqrt x.1‖
    have hsq : ‖R₂.posSqrt x.1‖ ^ 2 ≤ ‖R₁.posSqrt x.1‖ ^ 2 := by
      rw [R₂.norm_posSqrt_apply_sq hR₂_pos, R₁.norm_posSqrt_apply_sq hR₁_pos]
      exact re_inner_le_of_clm_le hle x.1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  obtain ⟨V, hVnorm, hVQ, hVker⟩ := exists_contraction_of_isContractivelyDominated hcd
  let W : H →L[ℂ] H := ContinuousLinearMap.adjoint V
  have hW_norm : ‖W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound W zero_le_one fun y ↦ by
    rw [one_mul]
    by_cases h0 : W y = 0
    · simp [h0]
    · have hpos : 0 < ‖W y‖ := norm_pos_iff.mpr h0
      have h1 : ‖W y‖ ^ 2 ≤ ‖y‖ * ‖W y‖ := by
        have hsq : (‖W y‖ ^ 2 : ℝ) = (⟪W y, W y⟫_ℂ).re := by
          simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (W y)).symm
        rw [hsq]
        calc (⟪W y, W y⟫_ℂ).re = (⟪y, V (W y)⟫_ℂ).re := by
              dsimp only [W]
              rw [ContinuousLinearMap.adjoint_inner_left]
          _ ≤ ‖⟪y, V (W y)⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖y‖ * ‖V (W y)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
          _ ≤ ‖y‖ * (1 * ‖W y‖) := by
              gcongr
              exact V.le_of_opNorm_le hVnorm (W y)
          _ = ‖y‖ * ‖W y‖ := by rw [one_mul]
      nlinarith
  have hW_factor : ∀ y : H, R₁.posSqrt (W y) = R₂.posSqrt y := fun y ↦ by
    apply ext_inner_left ℂ
    intro x
    calc ⟪x, R₁.posSqrt (W y)⟫_ℂ
        = ⟪R₁.posSqrt x, W y⟫_ℂ := by
          conv_lhs => rw [← R₁.adjoint_posSqrt]
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪V (R₁.posSqrt x), y⟫_ℂ := by
          dsimp only [W]
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪R₂.posSqrt x, y⟫_ℂ := by
          have h : V (R₁.posSqrt x) = R₂.posSqrt x := by
            simpa only [hQ₁_apply, hQ₂_apply] using hVQ ⟨x, trivial⟩
          rw [h]
      _ = ⟪x, R₂.posSqrt y⟫_ℂ := by
          conv_rhs => rw [← R₂.adjoint_posSqrt]
          rw [ContinuousLinearMap.adjoint_inner_right]
  have hW_mem : ∀ y : H, W y ∈ (LinearMap.range R₁.posSqrt.toLinearMap).topologicalClosure := by
    intro y
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro z hz
    have hz_ker : z ∈ (LinearMap.range Q₂.toFun)ᗮ := by
      intro w hw
      obtain ⟨⟨a, _⟩, rfl⟩ := hw
      exact hz (R₁.posSqrt a) ⟨a, rfl⟩
    have hVz : V z = 0 := hVker hz_ker
    change ⟪z, ContinuousLinearMap.adjoint V y⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, hVz, inner_zero_left]
  let s₁ := t₁.shiftAdd 1
  let s₂ := t₂.shiftAdd 1
  have hs₁_nn : s₁.IsNonnegative :=
    (SesquilinearForm.isNonnegative_def _).mpr
      ((SesquilinearForm.hasLowerBound_shiftAdd_iff t₁ 1 0).mpr
        (by simpa using ((SesquilinearForm.isNonnegative_def t₁).mp ht₁).mono (by linarith)))
  have hs₂_nn : s₂.IsNonnegative :=
    (SesquilinearForm.isNonnegative_def _).mpr
      ((SesquilinearForm.hasLowerBound_shiftAdd_iff t₂ 1 0).mpr
        (by simpa using ((SesquilinearForm.isNonnegative_def t₂).mp ht₂).mono (by linarith)))
  have hs₁_cl : IsClosedForm s₁ := (isClosedForm_shiftAdd_iff t₁ 1).mpr hcl₁
  have hs₂_cl : IsClosedForm s₂ := (isClosedForm_shiftAdd_iff t₂ 1).mpr hcl₂
  have hs₁_R : ∀ w : H, ∃ hw : R₁ w ∈ s₁.domain,
      ∀ ψ : s₁.domain, s₁.form ⟨R₁ w, hw⟩ ψ = ⟪(ψ : H), w⟫_ℂ := fun w ↦
    symFormRel_pair_shiftAdd_one ht₁ hcl₁ w
  have hs₂_R : ∀ w : H, ∃ hw : R₂ w ∈ s₂.domain,
      ∀ ψ : s₂.domain, s₂.form ⟨R₂ w, hw⟩ ψ = ⟪(ψ : H), w⟫_ℂ := fun w ↦
    symFormRel_pair_shiftAdd_one ht₂ hcl₂ w
  have hstep_dom : ∀ (u : H) (hu_dom : u ∈ A₂.relDom), ∃ hu : u ∈ s₁.domain,
      (s₁.diag ⟨u, hu⟩).re ≤ (s₂.diag ⟨u,
        (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).2.2.1
          hu_dom⟩).re := by
    intro u hu_dom
    obtain ⟨v, huv⟩ := Submodule.mem_relDom.mp hu_dom
    let x := u + v
    have hu_eq : u = R₂ x := ((mem_iff_relResolventAddOne A₂ hA₂ hnn₂).mp huv).symm
    let y := R₂.posSqrt x
    have hy_mem := hW_mem y
    obtain ⟨q, hq, hqlim⟩ := mem_closure_iff_seq_limit.mp
      (hy_mem : W y ∈ closure (LinearMap.range R₁.posSqrt.toLinearMap : Set H))
    choose w hw using fun n ↦ hq n
    have hw' : ∀ n, R₁.posSqrt (w n) = q n := fun n ↦ hw n
    let φn : ℕ → s₁.domain := fun n ↦ ⟨R₁ (w n), (hs₁_R (w n)).1⟩
    have hR₁_lim : Tendsto (fun n ↦ (φn n : H)) atTop (𝓝 u) := by
      have h1 : ∀ n, (φn n : H) = R₁.posSqrt (q n) := fun n ↦ by
        change R₁ (w n) = R₁.posSqrt (q n)
        rw [← hw' n, R₁.posSqrt_posSqrt_apply hR₁_pos]
      have h2 : u = R₁.posSqrt (W y) := by
        rw [hu_eq, hW_factor y]
        exact (R₂.posSqrt_posSqrt_apply hR₂_pos x).symm
      rw [funext h1, h2]
      exact R₁.posSqrt.continuous.continuousAt.tendsto.comp hqlim
    have hcau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (s₁.diag (φn m - φn n)).re < ε := by
      have hq_cau : CauchySeq q := hqlim.cauchySeq
      rw [Metric.cauchySeq_iff] at hq_cau
      intro ε hε
      obtain ⟨N, hN⟩ := hq_cau (√ε) (Real.sqrt_pos.mpr hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff_mem : (φn m - φn n : H) = R₁ (w m - w n) := by
        change R₁ (w m) - R₁ (w n) = R₁ (w m - w n)
        rw [map_sub]
      have hsub_diag : (s₁.diag (φn m - φn n)).re = ‖q m - q n‖ ^ 2 := by
        have hpair := (hs₁_R (w m - w n)).2 (φn m - φn n)
        have heq_sub : (⟨R₁ (w m - w n), (hs₁_R (w m - w n)).1⟩ : s₁.domain) = φn m - φn n :=
          Subtype.ext hdiff_mem.symm
        rw [heq_sub] at hpair
        have hd : s₁.diag (φn m - φn n) = ⟪R₁ (w m - w n), w m - w n⟫_ℂ := by
          rw [SesquilinearForm.diag_def, hpair, Submodule.coe_sub, hdiff_mem]
        have hsq : ‖R₁.posSqrt (w m - w n)‖ ^ 2 = (⟪R₁ (w m - w n), w m - w n⟫_ℂ).re := by
          rw [R₁.norm_posSqrt_apply_sq hR₁_pos, RCLike.re_to_complex]
        rw [hd, ← hsq, map_sub, hw' m, hw' n]
      rw [hsub_diag]
      have hlt := hN m hm n hn
      rw [dist_eq_norm] at hlt
      exact (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero).trans_le
        (by rw [Real.sq_sqrt hε.le])
    obtain ⟨hu, hdiag_lim⟩ := closed_form_tendsto_dom hs₁_nn hs₁_cl hR₁_lim hcau
    have hdiag_lim2 : Tendsto (fun n ↦ (s₁.diag (φn n)).re) atTop (𝓝 (‖W y‖ ^ 2)) := by
      have heq_n : ∀ n, (s₁.diag (φn n)).re = ‖q n‖ ^ 2 := fun n ↦ by
        have hp := (hs₁_R (w n)).2 (φn n)
        change s₁.form (φn n) (φn n) = ⟪R₁ (w n), w n⟫_ℂ at hp
        have hsq : ‖R₁.posSqrt (w n)‖ ^ 2 = (⟪R₁ (w n), w n⟫_ℂ).re := by
          rw [R₁.norm_posSqrt_apply_sq hR₁_pos, RCLike.re_to_complex]
        rw [SesquilinearForm.diag_def, hp, ← hsq, hw' n]
      simp_rw [heq_n]
      exact (continuous_norm.continuousAt.tendsto.comp hqlim).pow 2
    have hs₁_val : (s₁.diag ⟨u, hu⟩).re = ‖W y‖ ^ 2 :=
      tendsto_nhds_unique hdiag_lim hdiag_lim2
    have hs₂_val : (s₂.diag ⟨u, (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).2.2.1
        hu_dom⟩).re = ‖y‖ ^ 2 := by
      have hp := (hs₂_R x).2 ⟨u, (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).2.2.1
        hu_dom⟩
      have heq_sub : (⟨R₂ x, (hs₂_R x).1⟩ : s₂.domain) =
          ⟨u, (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).2.2.1 hu_dom⟩ :=
        Subtype.ext hu_eq.symm
      rw [heq_sub] at hp
      change s₂.form _ _ = ⟪u, x⟫_ℂ at hp
      have hsq : (⟪R₂ x, x⟫_ℂ).re = ‖y‖ ^ 2 := by
        dsimp only [y]
        rw [R₂.norm_posSqrt_apply_sq hR₂_pos x, RCLike.re_to_complex]
      rw [SesquilinearForm.diag_def, hp, hu_eq, hsq]
    refine ⟨hu, ?_⟩
    rw [hs₁_val, hs₂_val]
    have hnormW : ‖W y‖ ≤ ‖y‖ :=
      (W.le_of_opNorm_le hW_norm y).trans_eq (one_mul _)
    exact pow_le_pow_left₀ (norm_nonneg _) hnormW 2
  have hcore₂ := isFormCore_relDom_of_isClosedForm ht₂.isSemibounded hcl₂
  have hcore_s₂ : IsFormCore s₂ hs₂_nn.isSemibounded hs₂_cl A₂.relDom := by
    have h := (isFormCore_def t₂ ht₂.isSemibounded hcl₂ A₂.relDom).mp hcore₂
    rw [isFormCore_def]
    refine ⟨h.1, fun hsemD htD ↦ ?_⟩
    have hrest_eq : s₂.restrict A₂.relDom = (t₂.restrict A₂.relDom).shiftAdd 1 := by
      refine SesquilinearForm.ext rfl (heq_of_eq ?_)
      ext a b
      rfl
    have heq1 := h.2 (ht₂.isSemibounded.restrict A₂.relDom)
      (isClosableForm_restrict_of_isClosedForm ht₂.isSemibounded hcl₂ A₂.relDom)
    have hcl_sh := formClosure_shiftAdd (t₂.restrict A₂.relDom)
      (ht₂.isSemibounded.restrict A₂.relDom)
      (isClosableForm_restrict_of_isClosedForm ht₂.isSemibounded hcl₂ A₂.relDom) 1
    rw [heq1] at hcl_sh
    have hcongr : ∀ {u₁ u₂ : SesquilinearForm H} (_hu : u₁ = u₂)
        {hs₁ : u₁.IsSemibounded} {hc₁ : IsClosableForm u₁}
        {hs₂ : u₂.IsSemibounded} {hc₂ : IsClosableForm u₂},
        formClosure u₁ hs₁ hc₁ = formClosure u₂ hs₂ hc₂ := by
      rintro u₁ u₂ rfl _ _ _ _; rfl
    exact (hcongr hrest_eq).trans hcl_sh
  rw [← formLe_shiftAdd_iff t₁ t₂ 1]
  rw [formLe_def]
  have hfull : ∀ φ : s₂.domain, ∃ hφ₁ : (φ : H) ∈ s₁.domain,
      (s₁.diag ⟨φ.1, hφ₁⟩).re ≤ (s₂.diag φ).re := fun φ ↦ by
    have hsemD : (s₂.restrict A₂.relDom).IsSemibounded := hs₂_nn.isSemibounded.restrict A₂.relDom
    have htD : IsClosableForm (s₂.restrict A₂.relDom) :=
      isClosableForm_restrict_of_isClosedForm hs₂_nn.isSemibounded hs₂_cl A₂.relDom
    have hcl_eq := (isFormCore_def s₂ hs₂_nn.isSemibounded hs₂_cl A₂.relDom).mp hcore_s₂ |>.2
      hsemD htD
    have hφ_cl : (φ : H) ∈ (formClosure (s₂.restrict A₂.relDom) hsemD htD).domain := by
      rw [hcl_eq]; exact φ.2
    obtain ⟨ξ, hξ⟩ := (mem_domain_formClosure_iff hsemD htD (φ : H)).mp hφ_cl
    have hξ_lim : Tendsto (fun n ↦ (ξ n : H)) atTop (𝓝 (φ : H)) :=
      (tendstoInForm_def _ _ _).mp hξ |>.1
    have hξ_cau2 := (tendstoInForm_def _ _ _).mp hξ |>.2
    have hξ_cau1 : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        (s₁.diag (⟨(ξ m).1, (hstep_dom _ (ξ m).2.2).1⟩ -
          ⟨(ξ n).1, (hstep_dom _ (ξ n).2.2).1⟩)).re < ε := by
      rw [Metric.tendsto_atTop] at hξ_cau2
      intro ε hε
      obtain ⟨⟨N₁, N₂⟩, hN⟩ := hξ_cau2 ε hε
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hlt := hN (m, n) ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩
      rw [dist_zero_right] at hlt
      have hm_dom : ((ξ m - ξ n : (s₂.restrict A₂.relDom).domain) : H) ∈ A₂.relDom :=
        (ξ m - ξ n).2.2
      have hstep := (hstep_dom _ hm_dom).2
      have hnn_diag : 0 ≤ ((s₂.restrict A₂.relDom).diag (ξ m - ξ n)).re :=
        ((SesquilinearForm.isNonnegative_iff _).mp (hs₂_nn.restrict _) _).2
      have him_diag : ((s₂.restrict A₂.relDom).diag (ξ m - ξ n)).im = 0 :=
        ((SesquilinearForm.isNonnegative_iff _).mp (hs₂_nn.restrict _) _).1
      have hsub1 : (⟨(ξ m).1, (hstep_dom _ (ξ m).2.2).1⟩ -
          ⟨(ξ n).1, (hstep_dom _ (ξ n).2.2).1⟩ : s₁.domain) =
          ⟨(ξ m - ξ n : _).1, (hstep_dom _ hm_dom).1⟩ := Subtype.ext rfl
      rw [hsub1]
      have hlt' : ((s₂.restrict A₂.relDom).diag (ξ m - ξ n)).re < ε := by
        have hnorm_eq : ‖(s₂.restrict A₂.relDom).diag (ξ m - ξ n)‖ =
            ((s₂.restrict A₂.relDom).diag (ξ m - ξ n)).re := by
          have hc : (s₂.restrict A₂.relDom).diag (ξ m - ξ n) =
              (((s₂.restrict A₂.relDom).diag (ξ m - ξ n)).re : ℂ) :=
            Complex.ext rfl him_diag
          conv_lhs => rw [hc]
          rw [Complex.norm_real, Real.norm_of_nonneg hnn_diag]
        linarith
      exact hstep.trans_lt hlt'
    obtain ⟨hφ₁, hs₁_lim⟩ := closed_form_tendsto_dom hs₁_nn hs₁_cl hξ_lim hξ_cau1
    have hs₂_lim : Tendsto (fun n ↦ ((s₂.restrict A₂.relDom).diag (ξ n)).re) atTop
        (𝓝 (s₂.diag φ).re) := by
      have hlim_c := tendsto_form_formClosure hsemD htD hξ hξ
      have hre_c := Complex.continuous_re.continuousAt.tendsto.comp hlim_c
      have hdiag_cl : ((formClosure (s₂.restrict A₂.relDom) hsemD htD).form
          ⟨φ.1, hφ_cl⟩ ⟨φ.1, hφ_cl⟩).re = (s₂.diag φ).re := by
        have hdiag_aux : ∀ {u : SesquilinearForm H} (hu : u = s₂)
            (hxu : (φ : H) ∈ u.domain), (u.form ⟨φ.1, hxu⟩ ⟨φ.1, hxu⟩).re = (s₂.diag φ).re := by
          rintro _ rfl _; rfl
        exact hdiag_aux hcl_eq hφ_cl
      rwa [hdiag_cl] at hre_c
    refine ⟨hφ₁, le_of_tendsto_of_tendsto hs₁_lim hs₂_lim (Filter.Eventually.of_forall fun n ↦ ?_)⟩
    exact (hstep_dom _ (ξ n).2.2).2
  refine ⟨fun x hx ↦ (hfull ⟨x, hx⟩).1, fun φ ↦ ?_⟩
  have h1 := ((SesquilinearForm.isSymmetric_iff_forall_im_eq_zero s₁).mp hs₁_nn.isSymmetric)
    ⟨φ.1, (hfull φ).1⟩
  have h2 := ((SesquilinearForm.isSymmetric_iff_forall_im_eq_zero s₂).mp hs₂_nn.isSymmetric) φ
  exact ⟨h1, h2, (hfull φ).2⟩

theorem formLe_iff_relResolventAddOne_le [CompleteSpace H] {t₁ t₂ : SesquilinearForm H}
    (ht₁ : t₁.IsNonnegative) (hcl₁ : IsClosedForm t₁)
    (ht₂ : t₂.IsNonnegative) (hcl₂ : IsClosedForm t₂) :
    FormLe t₁ t₂ ↔
      relResolventAddOne (symFormRel t₂)
          (friedrichs_rep_theorem.{u, u} t₂ ht₂.isSemibounded hcl₂).1
          ((relIsNonneg_def _).mpr
            (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₂).mp ht₂))) ≤
        relResolventAddOne (symFormRel t₁)
          (friedrichs_rep_theorem.{u, u} t₁ ht₁.isSemibounded hcl₁).1
          ((relIsNonneg_def _).mpr
            (relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def t₁).mp ht₁))) :=
  ⟨formLe_imp_relResolventAddOne_le ht₁ hcl₁ ht₂ hcl₂,
    relResolventAddOne_le_imp_formLe ht₁ hcl₁ ht₂ hcl₂⟩

private lemma relResolventAddOne_congr [CompleteSpace H]
    {A B : Submodule ℂ (H × H)} (hab : A = B)
    (hA : IsSelfAdjointRel A) (hnnA : RelIsNonneg A)
    (hB : IsSelfAdjointRel B) (hnnB : RelIsNonneg B) :
    relResolventAddOne A hA hnnA = relResolventAddOne B hB hnnB := by
  subst hab; rfl

theorem formLe_iff_relResolventSub_le [CompleteSpace H] {t₁ t₂ : SesquilinearForm H}
    (ht₁ : t₁.IsSemibounded) (hcl₁ : IsClosedForm t₁)
    (ht₂ : t₂.IsSemibounded) (hcl₂ : IsClosedForm t₂)
    {c : ℝ} (hc₁ : t₁.HasLowerBound c) (hc₂ : t₂.HasLowerBound c) :
    FormLe t₁ t₂ ↔
      relResolventSub (symFormRel t₂) (friedrichs_rep_theorem.{u, u} t₂ ht₂ hcl₂).1
          (relHasLowerBound_symFormRel hc₂) (by linarith : c - 1 < c) ≤
        relResolventSub (symFormRel t₁) (friedrichs_rep_theorem.{u, u} t₁ ht₁ hcl₁).1
          (relHasLowerBound_symFormRel hc₁) (by linarith : c - 1 < c) := by
  rw [relResolventSub_c_sub_one, relResolventSub_c_sub_one, ← formLe_shiftSub_iff t₁ t₂ c]
  have h1 := formLe_iff_relResolventAddOne_le
    (SesquilinearForm.IsNonnegative.shiftSub hc₁) ((isClosedForm_shiftSub_iff t₁ c).mpr hcl₁)
    (SesquilinearForm.IsNonnegative.shiftSub hc₂) ((isClosedForm_shiftSub_iff t₂ c).mpr hcl₂)
  rw [relResolventAddOne_congr (symFormRel_shiftSub t₂ c) _ _ _ _,
    relResolventAddOne_congr (symFormRel_shiftSub t₁ c) _ _ _ _] at h1
  exact h1

/-! ### Nonnegative self-adjoint relation induced by a contraction `0 ≤ L ≤ 1` -/

/-- The nonnegative self-adjoint relation `{(L x, x - L x) | x ∈ H}` associated with a
self-adjoint contraction `0 ≤ L ≤ 1`. -/
def relOfContraction (L : H →L[ℂ] H) : Submodule ℂ (H × H) :=
  LinearMap.range (L.toLinearMap.prod (1 - L).toLinearMap)

theorem mem_relOfContraction {L : H →L[ℂ] H} {p : H × H} :
    p ∈ relOfContraction L ↔ ∃ x : H, L x = p.1 ∧ x - L x = p.2 := by
  simp only [relOfContraction, LinearMap.mem_range, LinearMap.prod_apply,
    ContinuousLinearMap.coe_coe, Prod.ext_iff]
  rfl

theorem relIsNonneg_relOfContraction [CompleteSpace H] {L : H →L[ℂ] H}
    (h0 : 0 ≤ L) (h1 : L ≤ 1) : RelIsNonneg (relOfContraction L) := by
  rw [relIsNonneg_def, relHasLowerBound_def]
  rintro ⟨u, v⟩ hmem
  obtain ⟨x, rfl, rfl⟩ := mem_relOfContraction.mp hmem
  have hLpos := ContinuousLinearMap.nonneg_iff_isPositive.mp h0
  have hLsa : IsSelfAdjoint L := hLpos.isSelfAdjoint
  have hnorm_sq : ‖L x‖ ^ 2 ≤ (⟪L x, x⟫_ℂ).re := by
    have hC : ∀ y, RCLike.re ⟪L y, y⟫_ℂ ≤ 1 * ‖y‖ ^ 2 := fun y ↦ by
      rw [RCLike.re_to_complex, one_mul]
      have h := re_inner_le_of_clm_le h1 y
      have hnorm : (⟪(1 : H →L[ℂ] H) y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
        simpa only [one_apply_eq_self, RCLike.re_to_complex] using
          inner_self_eq_norm_sq (𝕜 := ℂ) y
      linarith
    simpa [one_mul, RCLike.re_to_complex] using hLpos.norm_apply_sq_le_mul_re_inner hC x
  have him_Lx : (⟪L x, x⟫_ℂ).im = 0 := by
    have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hLsa) x x
    have hc := congrArg Complex.im h
    simp only [ContinuousLinearMap.coe_coe] at hc
    rw [← inner_conj_symm (𝕜 := ℂ) (L x) x, Complex.conj_im] at hc ⊢
    linarith
  have hnorm_Lx : (⟪L x, L x⟫_ℂ).re = ‖L x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (L x)
  have him_Lx2 : (⟪L x, L x⟫_ℂ).im = 0 := by
    simpa only [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) (L x)
  dsimp only
  rw [inner_sub_right, Complex.sub_im, him_Lx, him_Lx2, sub_zero,
    Complex.sub_re, hnorm_Lx, zero_mul]
  exact ⟨rfl, sub_nonneg.mpr hnorm_sq⟩

theorem isSelfAdjointRel_relOfContraction [CompleteSpace H] {L : H →L[ℂ] H}
    (h0 : 0 ≤ L) (h1 : L ≤ 1) : IsSelfAdjointRel (relOfContraction L) := by
  refine isSelfAdjointRel_of_isSymmRel_of_surjective_add_one
    (RelHasLowerBound.isSymmRel ((relIsNonneg_def _).mp (relIsNonneg_relOfContraction h0 h1)))
    fun x ↦ ?_
  exact ⟨L x, mem_relOfContraction.mpr ⟨x, rfl, rfl⟩⟩

theorem relResolventAddOne_relOfContraction [CompleteSpace H] {L : H →L[ℂ] H}
    (h0 : 0 ≤ L) (h1 : L ≤ 1) :
    relResolventAddOne (relOfContraction L)
        (isSelfAdjointRel_relOfContraction h0 h1) (relIsNonneg_relOfContraction h0 h1) = L := by
  ext x
  have hmem := (mem_iff_relResolventAddOne (relOfContraction L)
    (isSelfAdjointRel_relOfContraction h0 h1) (relIsNonneg_relOfContraction h0 h1)
    (u := L x) (v := x - L x)).mp (mem_relOfContraction.mpr ⟨x, rfl, rfl⟩)
  simpa only [add_sub_cancel] using hmem

/-! ### Strong resolvent and strong graph convergence (`main.tex:2393-2395`, `2490-2493`) -/

/-- Strong graph convergence `A_n → A` in `H`: every pair `(u, v) ∈ A` is the limit of a sequence
`(u_n, v_n) ∈ A_n`. -/
def TendstoStrongGraph (A_n : ℕ → Submodule ℂ (H × H)) (A : Submodule ℂ (H × H)) : Prop :=
  ∀ p ∈ A, ∃ pn : ℕ → H × H, (∀ n, pn n ∈ A_n n) ∧ Tendsto pn atTop (𝓝 p)

theorem tendstoStrongGraph_def (A_n : ℕ → Submodule ℂ (H × H)) (A : Submodule ℂ (H × H)) :
    TendstoStrongGraph A_n A ↔
      ∀ p ∈ A, ∃ pn : ℕ → H × H, (∀ n, pn n ∈ A_n n) ∧ Tendsto pn atTop (𝓝 p) :=
  Iff.rfl

/-- Strong resolvent convergence `A_n → A` in `H` for relations bounded below by `c`: for every
`γ < c` and `x ∈ H`, `(A_n - γ)⁻¹ x → (A - γ)⁻¹ x`. -/
def TendstoStrongResolvent [CompleteSpace H] (A_n : ℕ → Submodule ℂ (H × H))
    (A : Submodule ℂ (H × H)) (hA_n : ∀ n, IsSelfAdjointRel (A_n n)) (hA : IsSelfAdjointRel A)
    (c : ℝ) (hc_n : ∀ n, RelHasLowerBound (A_n n) c) (hc : RelHasLowerBound A c) : Prop :=
  ∀ (γ : ℝ) (hγ : γ < c) (x : H),
    Tendsto (fun n ↦ relResolventSub (A_n n) (hA_n n) (hc_n n) hγ x) atTop
      (𝓝 (relResolventSub A hA hc hγ x))

theorem tendstoStrongResolvent_def [CompleteSpace H] (A_n : ℕ → Submodule ℂ (H × H))
    (A : Submodule ℂ (H × H)) (hA_n : ∀ n, IsSelfAdjointRel (A_n n)) (hA : IsSelfAdjointRel A)
    (c : ℝ) (hc_n : ∀ n, RelHasLowerBound (A_n n) c) (hc : RelHasLowerBound A c) :
    TendstoStrongResolvent A_n A hA_n hA c hc_n hc ↔
      ∀ (γ : ℝ) (hγ : γ < c) (x : H),
        Tendsto (fun n ↦ relResolventSub (A_n n) (hA_n n) (hc_n n) hγ x) atTop
          (𝓝 (relResolventSub A hA hc hγ x)) :=
  Iff.rfl

private lemma tendstoStrongResolvent_of_tendstoStrongGraph [CompleteSpace H]
    {A_n : ℕ → Submodule ℂ (H × H)} {A : Submodule ℂ (H × H)}
    (hA_n : ∀ n, IsSelfAdjointRel (A_n n)) (hA : IsSelfAdjointRel A)
    {c : ℝ} (hc_n : ∀ n, RelHasLowerBound (A_n n) c) (hc : RelHasLowerBound A c)
    (hsg : TendstoStrongGraph A_n A) :
    TendstoStrongResolvent A_n A hA_n hA c hc_n hc := by
  intro γ hγ x
  let u := relResolventSub A hA hc hγ x
  let v := x + (γ : ℂ) • u
  have huv : (u, v) ∈ A := relResolventSub_mem A hA hc hγ x
  obtain ⟨pn, hpn_mem, hpn_lim⟩ := hsg (u, v) huv
  let xn := fun n ↦ (pn n).2 - (γ : ℂ) • (pn n).1
  have hR_xn : ∀ n, relResolventSub (A_n n) (hA_n n) (hc_n n) hγ (xn n) = (pn n).1 := fun n ↦
    (mem_iff_relResolventSub (A_n n) (hA_n n) (hc_n n) hγ).mp (hpn_mem n)
  have hxn_lim : Tendsto xn atTop (𝓝 x) := by
    have hx_eq : v - (γ : ℂ) • u = x := by simp [v]
    simpa only [Function.comp_def, hx_eq] using
      (continuous_snd.continuousAt.tendsto.comp hpn_lim).sub
        ((tendsto_const_nhds (x := (γ : ℂ))).smul
          (continuous_fst.continuousAt.tendsto.comp hpn_lim))
  have hun_lim : Tendsto (fun n ↦ (pn n).1) atTop (𝓝 u) :=
    continuous_fst.continuousAt.tendsto.comp hpn_lim
  have hdiff_lim : Tendsto (fun n ↦ relResolventSub (A_n n) (hA_n n) (hc_n n) hγ x - (pn n).1)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ n, ‖relResolventSub (A_n n) (hA_n n) (hc_n n) hγ x - (pn n).1‖ ≤
        (c - γ)⁻¹ * ‖x - xn n‖ := fun n ↦ by
      rw [← hR_xn n, ← map_sub]
      exact (relResolventSub (A_n n) (hA_n n) (hc_n n) hγ).le_of_opNorm_le
        (opNorm_relResolventSub_le (A_n n) (hA_n n) (hc_n n) hγ) _
    have hlim_rhs : Tendsto (fun n ↦ (c - γ)⁻¹ * ‖x - xn n‖) atTop (𝓝 0) := by
      have hdx : Tendsto (fun n ↦ x - xn n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := x)).sub hxn_lim
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := (c - γ)⁻¹)).mul hdx.norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim_rhs
  have hrec : (fun n ↦ relResolventSub (A_n n) (hA_n n) (hc_n n) hγ x) =
      fun n ↦ (relResolventSub (A_n n) (hA_n n) (hc_n n) hγ x - (pn n).1) + (pn n).1 :=
    funext fun n ↦ by abel
  rw [hrec]
  simpa only [zero_add] using hdiff_lim.add hun_lim

theorem tendstoStrongResolvent_of_tendsto_pointwise_sub_one [CompleteSpace H]
    {A_n : ℕ → Submodule ℂ (H × H)} {A : Submodule ℂ (H × H)}
    (hA_n : ∀ n, IsSelfAdjointRel (A_n n)) (hA : IsSelfAdjointRel A)
    {c : ℝ} (hc_n : ∀ n, RelHasLowerBound (A_n n) c) (hc : RelHasLowerBound A c)
    (hlim : ∀ x : H,
      Tendsto (fun n ↦ relResolventSub (A_n n) (hA_n n) (hc_n n) (by linarith : c - 1 < c) x)
        atTop (𝓝 (relResolventSub A hA hc (by linarith : c - 1 < c) x))) :
    TendstoStrongGraph A_n A ∧ TendstoStrongResolvent A_n A hA_n hA c hc_n hc := by
  have hsg : TendstoStrongGraph A_n A := by
    intro ⟨u, v⟩ huv
    let x := v - ((c - 1 : ℝ) : ℂ) • u
    have hRu : relResolventSub A hA hc (by linarith : c - 1 < c) x = u :=
      (mem_iff_relResolventSub A hA hc (by linarith : c - 1 < c)).mp huv
    let un := fun n ↦ relResolventSub (A_n n) (hA_n n) (hc_n n) (by linarith : c - 1 < c) x
    let vn := fun n ↦ x + ((c - 1 : ℝ) : ℂ) • un n
    refine ⟨fun n ↦ (un n, vn n), fun n ↦ relResolventSub_mem (A_n n) (hA_n n) (hc_n n) _ x, ?_⟩
    have hun_lim : Tendsto un atTop (𝓝 u) := by
      simpa only [hRu] using hlim x
    have hvn_lim : Tendsto vn atTop (𝓝 v) := by
      have hv_eq : x + ((c - 1 : ℝ) : ℂ) • u = v := by simp [x]
      simpa only [hv_eq] using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := ((c - 1 : ℝ) : ℂ))).smul hun_lim)
    exact hun_lim.prodMk_nhds hvn_lim
  exact ⟨hsg, tendstoStrongResolvent_of_tendstoStrongGraph hA_n hA hc_n hc hsg⟩

theorem tendstoStrongResolvent_iff_tendstoStrongGraph [CompleteSpace H]
    {A_n : ℕ → Submodule ℂ (H × H)} {A : Submodule ℂ (H × H)}
    (hA_n : ∀ n, IsSelfAdjointRel (A_n n)) (hA : IsSelfAdjointRel A)
    {c : ℝ} (hc_n : ∀ n, RelHasLowerBound (A_n n) c) (hc : RelHasLowerBound A c) :
    TendstoStrongResolvent A_n A hA_n hA c hc_n hc ↔ TendstoStrongGraph A_n A := by
  refine ⟨fun h ↦ ?_, tendstoStrongResolvent_of_tendstoStrongGraph hA_n hA hc_n hc⟩
  have hlim : ∀ y : H,
      Tendsto (fun n ↦ relResolventSub (A_n n) (hA_n n) (hc_n n) (by linarith : c - 1 < c) y)
        atTop (𝓝 (relResolventSub A hA hc (by linarith : c - 1 < c) y)) :=
    fun y ↦ h (c - 1) (by linarith) y
  exact (tendstoStrongResolvent_of_tendsto_pointwise_sub_one hA_n hA hc_n hc hlim).1

end ResolventOrder

end Papers.arxiv_2401_00584
