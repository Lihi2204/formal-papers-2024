/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
public import PaperLib.RingTheory.HilbertBurch.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Graded Jacobian Syzygies, Free Plane Curves, and Hilbert–Burch Helpers

This module develops the graded Jacobian syzygy foundation for homogeneous ternary polynomials
`f ∈ K[X₀, X₁, X₂]_d` (`d ≥ 1`):

1. Homogeneous Jacobian syzygy pieces `jacobianSyzygyPiece`, the minimal syzygy
   degree `mdr`, finite-dimensionality of graded syzygy pieces over a field, and
   relative primality of minimal-degree syzygies.
2. The homogeneous Jacobian ideal `jacobianHomogeneousIdeal`, plane-curve freeness
   `IsFreePlaneCurve` (characterized via irrelevant saturation), and exponents
   `planeCurveExponents`.
3. Mathlib's ternary cross product `crossProduct` (`Matrix.crossProduct`), relative primality of
   partial derivatives for reduced forms in characteristic `0`, Koszul saturation, and
   Hilbert–Burch sufficiency for freeness and minimal syzygy degree.

## Main declarations

- `jacobianSyzygyPiece`, `jacobianSyzygyPiece_def`,
  `mem_jacobianSyzygyPiece_iff`,
  `homogeneousComponent_mem_jacobianSyzygyPiece`,
  `koszulJacobianSyzygy_mem_piece`, `exists_jacobianSyzygyPiece_ne_bot`,
  `mdr`, `mdr_def`, `mdr_le_of_ne_bot`,
  `mdr_le_of_ne_zero`, `mdr_spec`, `mdr_le_pred`,
  `exists_ne_zero_mem_jacobianSyzygyPiece_mdr`,
  `eq_zero_of_mem_jacobianSyzygyPiece_of_lt_mdr`,
  `instModuleFiniteJacobianSyzygyPiece`, `dvd_of_forall_dvd_mul_relPrime`,
  `isRelPrime_of_mem_jacobianSyzygyPiece_mdr`.
- `range_jacobianLinearMap`, `isHomogeneous_jacobianIdeal`,
  `jacobianHomogeneousIdeal`, `jacobianHomogeneousIdeal_def`,
  `toIdeal_jacobianHomogeneousIdeal`, `IsFreePlaneCurve`,
  `isFreePlaneCurve_def`, `isFreePlaneCurve_iff_irrelevantSaturation`,
  `planeCurveExponents`, `planeCurveExponents_def`,
  `planeCurveExponents_fst`, `planeCurveExponents_snd`.
- `crossProduct_eq_signedMaximalMinor`.
- `isRelPrime_pderiv_of_squarefree`, `mem_range_of_pow_X_mul_mem_range`,
  `exact_mulVecLin_jacobianLinearMap_of_crossProduct`,
  `isFreePlaneCurve_of_crossProduct_eq`, `mdr_eq_of_crossProduct_eq`,
  `planeCurveExponents_eq_of_crossProduct_eq`.

## Source correspondence
Corresponds to Section 2 Jacobian syzygies `AR(f)`, minimal syzygy degree `mdr(f)`,
freeness via `J_f` saturation, and exponents `(d_1, d_2)` (`\cite{KS1}`) of
`arXiv:2412.08436` (`source.tex`, lines 174--186).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open scoped BigOperators
open Matrix MvPolynomial

/-! ### 1. Graded Jacobian syzygies and minimal syzygy degree `mdr` -/

section GradedSyzygy

variable {K : Type*} [CommRing K]

/-- The degree-`r` homogeneous piece of the ternary Jacobian syzygy module `AR(f)`:
triples `g : Fin 3 → MvPolynomial (Fin 3) K` whose entries are homogeneous of degree `r`
and satisfy `∑ i, g i * pderiv i f = 0`. -/
noncomputable def jacobianSyzygyPiece (f : MvPolynomial (Fin 3) K) (r : ℕ) :
    Submodule K (Fin 3 → MvPolynomial (Fin 3) K) :=
  (Submodule.pi Set.univ fun _ : Fin 3 ↦ homogeneousSubmodule (Fin 3) K r) ⊓
    (jacobianSyzygySubmodule f).restrictScalars K

/-- Definitional expansion of `jacobianSyzygyPiece`. -/
theorem jacobianSyzygyPiece_def (f : MvPolynomial (Fin 3) K) (r : ℕ) :
    jacobianSyzygyPiece f r =
      (Submodule.pi Set.univ fun _ : Fin 3 ↦ homogeneousSubmodule (Fin 3) K r) ⊓
        (jacobianSyzygySubmodule f).restrictScalars K := rfl

@[simp, grind =]
theorem mem_jacobianSyzygyPiece_iff {f : MvPolynomial (Fin 3) K} {r : ℕ}
    {g : Fin 3 → MvPolynomial (Fin 3) K} :
    g ∈ jacobianSyzygyPiece f r ↔
      (∀ i : Fin 3, (g i).IsHomogeneous r) ∧ g ∈ jacobianSyzygySubmodule f := by
  simp only [jacobianSyzygyPiece_def, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, mem_homogeneousSubmodule, Submodule.restrictScalars_mem]

/-- Every homogeneous component of a Jacobian syzygy of a homogeneous form `f` is again a
homogeneous Jacobian syzygy. -/
theorem homogeneousComponent_mem_jacobianSyzygyPiece {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) {g : Fin 3 → MvPolynomial (Fin 3) K}
    (hg : g ∈ jacobianSyzygySubmodule f) (r : ℕ) :
    (fun i : Fin 3 ↦ homogeneousComponent r (g i)) ∈ jacobianSyzygyPiece f r := by
  rw [mem_jacobianSyzygyPiece_iff, mem_jacobianSyzygySubmodule_iff]
  refine ⟨fun i ↦ homogeneousComponent_isHomogeneous r (g i), ?_⟩
  have hsum : homogeneousComponent (r + (d - 1)) (∑ i : Fin 3, g i * pderiv i f) = 0 := by
    rw [mem_jacobianSyzygySubmodule_iff.mp hg, map_zero]
  rw [map_sum] at hsum
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hsum
  rw [hf.pderiv.homogeneousComponent_mul_right,
    ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left _ _)).elim), Nat.add_sub_cancel]

/-- Each Koszul syzygy of a homogeneous degree-`d` ternary polynomial lies in degree `d - 1`. -/
theorem koszulJacobianSyzygy_mem_piece {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (j : Fin 3) :
    koszulJacobianSyzygy f j ∈ jacobianSyzygyPiece f (d - 1) := by
  rw [mem_jacobianSyzygyPiece_iff]
  refine ⟨fun i ↦ ?_, koszulJacobianSyzygy_mem f j⟩
  fin_cases j <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      koszulJacobianSyzygy_zero, koszulJacobianSyzygy_one, koszulJacobianSyzygy_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals first | exact isHomogeneous_zero _ _ _ | exact hf.pderiv | exact hf.pderiv.neg

/-- Every nonzero homogeneous ternary polynomial of degree `d` admits a nonzero homogeneous
Jacobian syzygy of degree at most `d - 1`. -/
theorem exists_jacobianSyzygyPiece_ne_bot {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    ∃ r ≤ d - 1, jacobianSyzygyPiece f r ≠ ⊥ := by
  have : Nontrivial K := by
    rw [nontrivial_iff]; by_contra h; push Not at h
    have : Subsingleton K := ⟨h⟩; exact hf0 (Subsingleton.elim f 0)
  by_cases hall : ∀ i : Fin 3, pderiv i f = 0
  · refine ⟨0, Nat.zero_le _, fun hbot ↦ ?_⟩
    have hmem : (![1, 0, 0] : Fin 3 → MvPolynomial (Fin 3) K) ∈ jacobianSyzygyPiece f 0 := by
      rw [mem_jacobianSyzygyPiece_iff, mem_jacobianSyzygySubmodule_iff]
      refine ⟨fun i ↦ ?_, by simp [hall]⟩
      fin_cases i
      · exact isHomogeneous_one _ _
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_zero _ _ _
    exact one_ne_zero (congrFun ((Submodule.eq_bot_iff _).mp hbot _ hmem) 0)
  · push Not at hall; obtain ⟨i, hi⟩ := hall
    refine ⟨d - 1, le_rfl, fun hbot ↦ ?_⟩
    fin_cases i
    · have h0 := congrFun
        ((Submodule.eq_bot_iff _).mp hbot _ (koszulJacobianSyzygy_mem_piece hf 1)) 2
      exact hi (by simpa using h0)
    · have h0 := congrFun
        ((Submodule.eq_bot_iff _).mp hbot _ (koszulJacobianSyzygy_mem_piece hf 2)) 0
      exact hi (by simpa using h0)
    · have h0 := congrFun
        ((Submodule.eq_bot_iff _).mp hbot _ (koszulJacobianSyzygy_mem_piece hf 0)) 1
      exact hi (by simpa using h0)

/-- The minimal degree `mdr(f)` of a nonzero homogeneous Jacobian syzygy of `f`. -/
noncomputable def mdr (f : MvPolynomial (Fin 3) K) : ℕ :=
  sInf {r : ℕ | jacobianSyzygyPiece f r ≠ ⊥}

/-- Definitional expansion of `mdr`. -/
theorem mdr_def (f : MvPolynomial (Fin 3) K) :
    mdr f = sInf {r : ℕ | jacobianSyzygyPiece f r ≠ ⊥} := rfl

/-- If the degree-`r` homogeneous Jacobian syzygy piece of `f` is nonzero, then `mdr f ≤ r`. -/
theorem mdr_le_of_ne_bot {f : MvPolynomial (Fin 3) K} {r : ℕ}
    (hr : jacobianSyzygyPiece f r ≠ ⊥) : mdr f ≤ r := Nat.sInf_le hr

/-- Any nonzero degree-`r` homogeneous Jacobian syzygy of `f` certifies `mdr f ≤ r`. -/
theorem mdr_le_of_ne_zero {f : MvPolynomial (Fin 3) K} {r : ℕ}
    {g : Fin 3 → MvPolynomial (Fin 3) K} (hg : g ∈ jacobianSyzygyPiece f r) (hg0 : g ≠ 0) :
    mdr f ≤ r :=
  mdr_le_of_ne_bot fun hbot ↦ hg0 ((Submodule.eq_bot_iff _).mp hbot _ hg)

/-- Whenever `f` admits a nonzero homogeneous Jacobian syzygy in some degree, its minimal-degree
piece `jacobianSyzygyPiece f (mdr f)` is nonzero. -/
theorem mdr_spec {f : MvPolynomial (Fin 3) K} (h : ∃ r : ℕ, jacobianSyzygyPiece f r ≠ ⊥) :
    jacobianSyzygyPiece f (mdr f) ≠ ⊥ := by
  obtain ⟨r, hr⟩ := h; exact Nat.sInf_mem (s := {r : ℕ | jacobianSyzygyPiece f r ≠ ⊥}) ⟨r, hr⟩

/-- Every nonzero homogeneous ternary polynomial of degree `d` satisfies `mdr f ≤ d - 1`. -/
theorem mdr_le_pred {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    mdr f ≤ d - 1 := by
  obtain ⟨r, hrle, hrne⟩ := exists_jacobianSyzygyPiece_ne_bot hf hf0
  exact (mdr_le_of_ne_bot hrne).trans hrle

/-- Every nonzero homogeneous ternary polynomial admits a nonzero Jacobian syzygy of minimal degree
`mdr f`. -/
theorem exists_ne_zero_mem_jacobianSyzygyPiece_mdr {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    ∃ g ∈ jacobianSyzygyPiece f (mdr f), g ≠ 0 := by
  obtain ⟨r, _, hrne⟩ := exists_jacobianSyzygyPiece_ne_bot hf hf0
  have hne : jacobianSyzygyPiece f (mdr f) ≠ ⊥ := mdr_spec ⟨r, hrne⟩
  by_contra hall; push Not at hall; exact hne ((Submodule.eq_bot_iff _).mpr hall)

/-- Every homogeneous Jacobian syzygy of `f` of degree strictly below `mdr f` vanishes. -/
theorem eq_zero_of_mem_jacobianSyzygyPiece_of_lt_mdr {f : MvPolynomial (Fin 3) K} {r : ℕ}
    {g : Fin 3 → MvPolynomial (Fin 3) K} (hg : g ∈ jacobianSyzygyPiece f r) (hr : r < mdr f) :
    g = 0 := by
  by_contra hg0; exact not_le_of_gt hr (mdr_le_of_ne_zero hg hg0)

end GradedSyzygy

section FieldMinimalSyzygy

variable {K : Type*} [Field K]

/-- Over a field, every homogeneous Jacobian syzygy piece `jacobianSyzygyPiece f r` is
finite-dimensional. -/
instance instModuleFiniteJacobianSyzygyPiece (f : MvPolynomial (Fin 3) K) (r : ℕ) :
    Module.Finite K (jacobianSyzygyPiece f r) := by
  let S : Submodule K (Fin 3 → MvPolynomial (Fin 3) K) :=
    Submodule.pi Set.univ fun _ : Fin 3 ↦ homogeneousSubmodule (Fin 3) K r
  have hfinS : Module.Finite K S :=
    Module.Finite.equiv
      { toFun := fun v : Fin 3 → homogeneousSubmodule (Fin 3) K r ↦
          ⟨fun i ↦ (v i).1, fun i _ ↦ (v i).2⟩
        invFun := fun v i ↦ ⟨v.1 i, v.2 i (Set.mem_univ i)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Submodule.finiteDimensional_of_le (inf_le_left : jacobianSyzygyPiece f r ≤ S)

private lemma isUnit_of_totalDegree_eq_zero {p : MvPolynomial (Fin 3) K} (hp0 : p ≠ 0)
    (hdeg : p.totalDegree = 0) : IsUnit p := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by simpa [h] using hC)
  rw [hC]; exact IsUnit.map C (isUnit_iff_ne_zero.mpr hc0)

/-- Over a field, if a triple `u : Fin 3 → MvPolynomial (Fin 3) K` has no nonunit common divisor
and a nonzero polynomial `d` divides `x * u j` for all `j : Fin 3`, then `d ∣ x`. -/
theorem dvd_of_forall_dvd_mul_relPrime {u : Fin 3 → MvPolynomial (Fin 3) K}
    (hrel : ∀ g : MvPolynomial (Fin 3) K, (∀ i : Fin 3, g ∣ u i) → IsUnit g)
    {d : MvPolynomial (Fin 3) K} (hd : d ≠ 0) {x : MvPolynomial (Fin 3) K}
    (hx : ∀ j : Fin 3, d ∣ x * u j) : d ∣ x := by
  induction d using WfDvdMonoid.induction_on_irreducible generalizing x with
  | zero => exact absurd rfl hd
  | unit _ hu => exact hu.dvd
  | mul d p hne' hp_irr ih =>
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hj_ex : ∃ j : Fin 3, ¬ p ∣ u j := by
      by_contra! hall; exact hp_irr.not_isUnit (hrel p hall)
    obtain ⟨j, hj⟩ := hj_ex
    obtain ⟨x', rfl⟩ :=
      (hp_prime.dvd_or_dvd ((dvd_mul_right p d).trans (hx j))).resolve_right hj
    refine mul_dvd_mul_left p (ih hne' fun k ↦ ?_)
    have hk := hx k; rw [mul_assoc p x' (u k)] at hk
    exact (mul_dvd_mul_iff_left hp_irr.ne_zero).mp hk

/-- Over a field, the three entries of any nonzero minimal-degree Jacobian syzygy have no nonunit
common divisor. -/
theorem isRelPrime_of_mem_jacobianSyzygyPiece_mdr {f : MvPolynomial (Fin 3) K}
    {ρ : Fin 3 → MvPolynomial (Fin 3) K} (hρ : ρ ∈ jacobianSyzygyPiece f (mdr f)) (hρ0 : ρ ≠ 0) :
    ∀ g : MvPolynomial (Fin 3) K, (∀ i : Fin 3, g ∣ ρ i) → IsUnit g := by
  intro g hg
  obtain ⟨hρ_hom, hρ_syz⟩ := mem_jacobianSyzygyPiece_iff.mp hρ
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, ρ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hρ0 (funext h)
  choose q hq using hg
  have hg0 : g ≠ 0 := fun h ↦ hi₀ (by simpa [h] using hq i₀)
  have hqi₀ : q i₀ ≠ 0 := fun h ↦ hi₀ (by simpa [h] using hq i₀)
  have hg_le : g.totalDegree ≤ mdr f := by
    have hdeg := congrArg totalDegree (hq i₀).symm
    rw [totalDegree_mul_of_isDomain hg0 hqi₀, (hρ_hom i₀).totalDegree hi₀] at hdeg; omega
  have hq_mem : q ∈ jacobianSyzygyPiece f (mdr f - g.totalDegree) := by
    rw [mem_jacobianSyzygyPiece_iff, mem_jacobianSyzygySubmodule_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hqi : q i = 0
      · rw [hqi]; exact isHomogeneous_zero _ _ _
      · have hρi : ρ i ≠ 0 := by rw [hq i]; exact mul_ne_zero hg0 hqi
        have hqhom := (hq i ▸ hρ_hom i).of_mul_right hg0
        have hdeg := congrArg totalDegree (hq i).symm
        rw [totalDegree_mul_of_isDomain hg0 hqi, (hρ_hom i).totalDegree hρi] at hdeg
        rwa [show (q i).totalDegree = mdr f - g.totalDegree by omega] at hqhom
    · have hmul : g * ∑ i : Fin 3, q i * pderiv i f = 0 := by
        rw [Finset.mul_sum]
        have hsum : ∑ i : Fin 3, g * (q i * pderiv i f) = ∑ i : Fin 3, ρ i * pderiv i f :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← hq i]
        rw [hsum]; exact mem_jacobianSyzygySubmodule_iff.mp hρ_syz
      exact (mul_eq_zero.mp hmul).resolve_left hg0
  have hle : mdr f ≤ mdr f - g.totalDegree :=
    mdr_le_of_ne_zero hq_mem (fun h ↦ hqi₀ (congrFun h i₀))
  exact isUnit_of_totalDegree_eq_zero hg0 (by omega)

end FieldMinimalSyzygy

/-! ### 2. Homogeneous Jacobian ideal, irrelevant saturation, freeness, and exponents -/

section FreenessDefs

variable {K : Type*} [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The range of `MvPolynomial.jacobianLinearMap f` equals `MvPolynomial.jacobianIdeal f`. -/
theorem range_jacobianLinearMap (f : MvPolynomial (Fin 3) K) :
    LinearMap.range (jacobianLinearMap f) = jacobianIdeal f := by
  change LinearMap.range (jacobianLinearMap f) =
    RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := K)) f
  rw [RingTheory.jacobianIdeal_def]
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    rw [jacobianLinearMap_apply]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩; classical
    exact ⟨Pi.single i 1, by simp [jacobianLinearMap_apply, Pi.single_apply]⟩

/-- The Jacobian ideal of a degree-`d` homogeneous ternary polynomial is homogeneous. -/
theorem isHomogeneous_jacobianIdeal {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    (jacobianIdeal f).IsHomogeneous (homogeneousSubmodule (Fin 3) K) := by
  change (RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := K)) f).IsHomogeneous
    (homogeneousSubmodule (Fin 3) K)
  rw [RingTheory.jacobianIdeal_def]
  exact Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨d - 1, hf.pderiv⟩)

/-- Bundled homogeneous Jacobian ideal of a degree-`d` homogeneous ternary polynomial. -/
noncomputable def jacobianHomogeneousIdeal {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) : HomogeneousIdeal (homogeneousSubmodule (Fin 3) K) :=
  ⟨jacobianIdeal f, isHomogeneous_jacobianIdeal hf⟩

/-- Definitional expansion of `jacobianHomogeneousIdeal`. -/
theorem jacobianHomogeneousIdeal_def {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    jacobianHomogeneousIdeal hf = ⟨jacobianIdeal f, isHomogeneous_jacobianIdeal hf⟩ := rfl

@[simp, grind =]
theorem toIdeal_jacobianHomogeneousIdeal {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) : (jacobianHomogeneousIdeal hf).toIdeal = jacobianIdeal f := rfl

/-- A reduced homogeneous ternary polynomial `f` of degree `d ≥ 1` defines a **free plane curve**
iff its Jacobian ideal is saturated with respect to the irrelevant ideal `(X₀, X₁, X₂)`. -/
def IsFreePlaneCurve (d : ℕ) (f : MvPolynomial (Fin 3) K) : Prop :=
  f.IsHomogeneous d ∧ 1 ≤ d ∧ Squarefree f ∧
    ∀ p : MvPolynomial (Fin 3) K,
      (∃ N : ℕ, Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K)) ^ N *
        Ideal.span {p} ≤ jacobianIdeal f) →
      p ∈ jacobianIdeal f

/-- Definitional expansion of `IsFreePlaneCurve`. -/
theorem isFreePlaneCurve_def (d : ℕ) (f : MvPolynomial (Fin 3) K) :
    IsFreePlaneCurve d f ↔
      f.IsHomogeneous d ∧ 1 ≤ d ∧ Squarefree f ∧
        ∀ p : MvPolynomial (Fin 3) K,
          (∃ N : ℕ, Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K)) ^ N *
            Ideal.span {p} ≤ jacobianIdeal f) →
          p ∈ jacobianIdeal f := Iff.rfl

private lemma toIdeal_irrelevant_homogeneousSubmodule :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 3) K)).toIdeal =
      Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨a, ha⟩ ↦
    ha ▸ HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X K a))
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi p hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hp1 : p ∈ homogeneousSubmodule (Fin 3) K 1 ^ (k + 1) := by
    rw [homogeneousSubmodule_one_pow]; exact hp
  rw [_root_.pow_succ] at hp1
  refine Submodule.mul_induction_on hp1 (fun u _ v hv ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
  rw [homogeneousSubmodule_one_eq_span_X] at hv
  refine Ideal.mul_mem_left _ u ?_
  induction hv using Submodule.span_induction with
  | mem _ hx => exact Ideal.subset_span hx
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul r _ _ ha => rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha

private lemma mul_span_singleton_le_iff_mem_colon {I J : Ideal (MvPolynomial (Fin 3) K)}
    {p : MvPolynomial (Fin 3) K} :
    I * Ideal.span {p} ≤ J ↔ p ∈ J.colon (I : Set (MvPolynomial (Fin 3) K)) := by
  rw [Ideal.mul_le, Ideal.mem_colon_set_iff]
  refine ⟨fun h y hy ↦ mul_comm y p ▸ h y hy p (Ideal.mem_span_singleton_self p),
    fun h y hy z hz ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [show y * (p * q) = q * (p * y) by ring]; exact J.mul_mem_left q (h y hy)

/-- Characterization of `IsFreePlaneCurve` via equality of
`jacobianHomogeneousIdeal` with its irrelevant saturation. -/
theorem isFreePlaneCurve_iff_irrelevantSaturation {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f) :
    IsFreePlaneCurve d f ↔
      (jacobianHomogeneousIdeal hf).irrelevantSaturation = jacobianHomogeneousIdeal hf := by
  have hirr := toIdeal_irrelevant_homogeneousSubmodule (K := K)
  rw [isFreePlaneCurve_def]; simp only [hf, hd, hsq, true_and]; rw [le_antisymm_iff]
  refine ⟨fun hsat ↦ ⟨fun p hp ↦ ?_, (jacobianHomogeneousIdeal hf).le_irrelevantSaturation⟩,
    fun ⟨hle, _⟩ p ⟨N, hN⟩ ↦ ?_⟩
  · change p ∈ (jacobianHomogeneousIdeal hf).irrelevantSaturation.toIdeal at hp
    rw [HomogeneousIdeal.toIdeal_irrelevantSaturation, toIdeal_jacobianHomogeneousIdeal, hirr,
      Ideal.mem_idealSaturation_iff] at hp
    obtain ⟨N, hN⟩ := hp; exact hsat p ⟨N, mul_span_singleton_le_iff_mem_colon.mpr hN⟩
  · refine hle ?_
    change p ∈ (jacobianHomogeneousIdeal hf).irrelevantSaturation.toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevantSaturation, toIdeal_jacobianHomogeneousIdeal, hirr,
      Ideal.mem_idealSaturation_iff]
    exact ⟨N, mul_span_singleton_le_iff_mem_colon.mp hN⟩

/-- The exponent pair `(mdr f, d - 1 - mdr f)` attached to a degree-`d` plane curve `f`. -/
noncomputable def planeCurveExponents (d : ℕ) (f : MvPolynomial (Fin 3) K) : ℕ × ℕ :=
  (mdr f, d - 1 - mdr f)

/-- Definitional expansion of `planeCurveExponents`. -/
theorem planeCurveExponents_def (d : ℕ) (f : MvPolynomial (Fin 3) K) :
    planeCurveExponents d f = (mdr f, d - 1 - mdr f) := rfl

@[simp, grind =]
theorem planeCurveExponents_fst (d : ℕ) (f : MvPolynomial (Fin 3) K) :
    (planeCurveExponents d f).1 = mdr f := rfl

@[simp, grind =]
theorem planeCurveExponents_snd (d : ℕ) (f : MvPolynomial (Fin 3) K) :
    (planeCurveExponents d f).2 = d - 1 - mdr f := rfl

end FreenessDefs

/-! ### 3. Ternary cross product, coprime partials, and Koszul saturation -/

section CrossProd

variable {R : Type*} [CommRing R]

/-- Mathlib's ternary cross product `crossProduct u v` agrees with the signed maximal minors of
the `3 × 2` matrix with columns `u` and `v`. -/
theorem crossProduct_eq_signedMaximalMinor (u v : Fin 3 → R) :
    crossProduct u v = (Matrix.of fun i : Fin 3 ↦ ![u i, v i]).signedMaximalMinor := by
  ext k; fin_cases k <;>
    simp [cross_apply, Matrix.signedMaximalMinor_def, Matrix.det_fin_two,
      Fin.succAbove] <;> ring

end CrossProd

section CoprimePartialsAndKoszul

variable {K : Type*} [Field K]

/-- In characteristic `0`, the partial derivatives of a reduced homogeneous ternary form of degree
`d ≥ 1` have no nonunit common divisor. -/
theorem isRelPrime_pderiv_of_squarefree [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f) :
    ∀ g : MvPolynomial (Fin 3) K, (∀ i : Fin 3, g ∣ pderiv i f) → IsUnit g := by
  intro g hg
  have hf0 : f ≠ 0 := hsq.ne_zero
  have hgdvd_f : g ∣ f := by
    have heuler : ∑ i : Fin 3, X i * pderiv i f = C (d : K) * f := by
      simpa [nsmul_eq_mul, C_eq_natCast] using hf.sum_X_mul_pderiv
    have hdiv : g ∣ C (d : K) * f :=
      heuler ▸ Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hg i) (X i)
    exact (IsUnit.map C (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))).dvd_mul_left.mp
      hdiv
  by_contra hnu
  have hg0 : g ≠ 0 := fun h ↦ hf0 (zero_dvd_iff.mp (h ▸ hgdvd_f))
  obtain ⟨p, hp_irr, hp_g⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  obtain ⟨q, hfq⟩ := hp_g.trans hgdvd_f
  have hnot_q : ¬ p ∣ q := fun h ↦ hp_irr.not_isUnit (hsq p (hfq ▸ mul_dvd_mul_left p h))
  have hp_pderiv : ∀ i : Fin 3, p ∣ pderiv i p := fun i ↦ by
    have hdi : p ∣ pderiv i f := hp_g.trans (hg i)
    rw [hfq, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hdi
    have hsub : p ∣ q * pderiv i p := by
      have h' := dvd_sub hdi (dvd_mul_right p (pderiv i q))
      simpa [mul_comm] using h'
    exact (hp_prime.dvd_or_dvd hsub).resolve_left hnot_q
  have hp_hom : p.IsHomogeneous p.totalDegree :=
    (hfq ▸ hf).of_mul_left (right_ne_zero_of_mul (hfq ▸ hf0))
  have hp_deg_pos : 1 ≤ p.totalDegree := by
    by_contra h0; exact hp_irr.not_isUnit (isUnit_of_totalDegree_eq_zero hp_irr.ne_zero (by omega))
  have hp_dp_zero : ∀ i : Fin 3, pderiv i p = 0 := fun i ↦ by
    by_contra hne; obtain ⟨r, hr⟩ := hp_pderiv i
    have hr0 : r ≠ 0 := fun h ↦ hne (by simpa [h] using hr)
    have hdeg := congrArg totalDegree hr
    rw [totalDegree_mul_of_isDomain hp_irr.ne_zero hr0, hp_hom.pderiv.totalDegree hne] at hdeg
    omega
  have heuler_p : (p.totalDegree : MvPolynomial (Fin 3) K) * p = 0 := by
    simpa [hp_dp_zero, nsmul_eq_mul] using hp_hom.sum_X_mul_pderiv.symm
  have hdeg0 : (p.totalDegree : MvPolynomial (Fin 3) K) ≠ 0 := by
    rw [← C_eq_natCast]; intro h
    exact (Nat.cast_ne_zero.mpr (by omega : p.totalDegree ≠ 0))
      (C_injective (Fin 3) K (by simpa using h))
  exact hp_irr.ne_zero ((mul_eq_zero.mp heuler_p).resolve_left hdeg0)

private lemma dvd_X_pow_of_mul_X_pow_eq {N : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {a b : MvPolynomial (Fin 3) K} (h : X i ^ N * a = X j ^ N * b) : X j ^ N ∣ a := by
  classical
  have hcoeff : ∀ m ∈ a.support, N ≤ m j := fun m hm ↦ by
    by_contra hlt; push Not at hlt
    have hm_ne : (X i ^ N * a).coeff (m + Finsupp.single i N) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul',
        ite_eq_left_iff.mpr (fun h' ↦ (h' le_add_self).elim), one_mul, add_tsub_cancel_right]
      exact mem_support_iff.mp hm
    rw [h, X_pow_eq_monomial, coeff_monomial_mul'] at hm_ne
    have hnotle : ¬ Finsupp.single j N ≤ m + Finsupp.single i N := fun hle ↦ by
      have hj := hle j; simp [hij] at hj; omega
    exact hm_ne (ite_eq_right_iff.mpr (fun h' ↦ (hnotle h').elim))
  refine ⟨∑ m ∈ a.support, monomial (m - Finsupp.single j N) (a.coeff m), ?_⟩
  rw [Finset.mul_sum]; conv_lhs => rw [a.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : Finsupp.single j N ≤ m := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simpa using hcoeff m hm
    · simp [Ne.symm hkj]
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le hle]

private lemma koszul_exact_X_pow (N : ℕ) {a₀ a₁ a₂ : MvPolynomial (Fin 3) K}
    (h : X 0 ^ N * a₀ + X 1 ^ N * a₁ + X 2 ^ N * a₂ = 0) :
    ∃ b₀ b₁ b₂ : MvPolynomial (Fin 3) K,
      a₀ = X 1 ^ N * b₂ - X 2 ^ N * b₁ ∧ a₁ = X 2 ^ N * b₀ - X 0 ^ N * b₂ ∧
      a₂ = X 0 ^ N * b₁ - X 1 ^ N * b₀ := by
  classical
  have ha₀_supp : ∀ m ∈ a₀.support, N ≤ m 1 ∨ N ≤ m 2 := fun m hm ↦ by
    by_contra hlt; push Not at hlt; obtain ⟨h1, h2⟩ := hlt
    have heq := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m + Finsupp.single 0 N)) h
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      coeff_monomial_mul', coeff_monomial_mul', coeff_monomial_mul'] at heq
    have h0 : Finsupp.single (0 : Fin 3) N ≤ m + Finsupp.single 0 N := le_add_self
    have h1' : ¬ Finsupp.single (1 : Fin 3) N ≤ m + Finsupp.single 0 N := fun hle ↦ by
      have := hle 1; simp at this; omega
    have h2' : ¬ Finsupp.single (2 : Fin 3) N ≤ m + Finsupp.single 0 N := fun hle ↦ by
      have := hle 2; simp at this; omega
    rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h0).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (h1' hc).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (h2' hc).elim),
      one_mul, add_zero, add_zero, add_tsub_cancel_right] at heq
    exact mem_support_iff.mp hm heq
  let b₂ : MvPolynomial (Fin 3) K :=
    ∑ m ∈ a₀.support.filter (fun m ↦ N ≤ m 1), monomial (m - Finsupp.single 1 N) (a₀.coeff m)
  let b₁ : MvPolynomial (Fin 3) K :=
    -(∑ m ∈ a₀.support.filter (fun m ↦ ¬ N ≤ m 1), monomial (m - Finsupp.single 2 N) (a₀.coeff m))
  have ha₀_eq : a₀ = X 1 ^ N * b₂ - X 2 ^ N * b₁ := by
    have h1 : X 1 ^ N * b₂ =
        ∑ m ∈ a₀.support.filter (fun m ↦ N ≤ m 1), monomial m (a₀.coeff m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : N ≤ m 1 := (Finset.mem_filter.mp hm).2
      have hle : Finsupp.single (1 : Fin 3) N ≤ m := fun k ↦ by fin_cases k <;> simp [hm1]
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le hle]
    have h2 : -(X 2 ^ N * b₁) =
        ∑ m ∈ a₀.support.filter (fun m ↦ ¬ N ≤ m 1), monomial m (a₀.coeff m) := by
      simp only [b₁, mul_neg, neg_neg, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm2 : N ≤ m 2 := (ha₀_supp m (Finset.mem_filter.mp hm).1).resolve_left
        (Finset.mem_filter.mp hm).2
      have hle : Finsupp.single (2 : Fin 3) N ≤ m := fun k ↦ by fin_cases k <;> simp [hm2]
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le hle]
    rw [sub_eq_add_neg, h1, h2, Finset.sum_filter_add_sum_filter_not, ← a₀.as_sum]
  have h12 : X 1 ^ N * (a₁ + X 0 ^ N * b₂) = X 2 ^ N * (-(a₂ - X 0 ^ N * b₁)) := by
    linear_combination h - X 0 ^ N * ha₀_eq
  obtain ⟨b₀, hb₀⟩ := dvd_X_pow_of_mul_X_pow_eq (by decide : (1 : Fin 3) ≠ 2) h12
  refine ⟨b₀, b₁, b₂, ha₀_eq, by linear_combination hb₀, ?_⟩
  have h2eq : X 2 ^ N * (a₂ - X 0 ^ N * b₁ + X 1 ^ N * b₀) = 0 := by
    linear_combination h - X 0 ^ N * ha₀_eq - X 1 ^ N * hb₀
  linear_combination (mul_eq_zero.mp h2eq).resolve_left (pow_ne_zero N (X_ne_zero 2))

/-- **Koszul saturation criterion**: if `0 → S^k →[α] M →[ψ] S` is exact for an `X₀`-saturated
submodule `M ≤ S³` over `S = K[X₀, X₁, X₂]`, then any `p ∈ S` satisfying `X_i^N * p ∈ range ψ`
for all `i : Fin 3` already lies in `range ψ`. -/
theorem mem_range_of_pow_X_mul_mem_range {k : ℕ}
    (M : Submodule (MvPolynomial (Fin 3) K) (Fin 3 → MvPolynomial (Fin 3) K))
    (hMsat : ∀ (N : ℕ) (v : Fin 3 → MvPolynomial (Fin 3) K),
      (X 0 ^ N : MvPolynomial (Fin 3) K) • v ∈ M → v ∈ M)
    (α : (Fin k → MvPolynomial (Fin 3) K) →ₗ[MvPolynomial (Fin 3) K] M)
    (hα : Function.Injective α)
    (ψ : M →ₗ[MvPolynomial (Fin 3) K] MvPolynomial (Fin 3) K) (hex : Function.Exact α ψ)
    {p : MvPolynomial (Fin 3) K} {N : ℕ}
    (hX : ∀ i : Fin 3, (X i ^ N : MvPolynomial (Fin 3) K) * p ∈ LinearMap.range ψ) :
    p ∈ LinearMap.range ψ := by
  let S := MvPolynomial (Fin 3) K
  let xN : Fin 3 → S := fun i ↦ X i ^ N
  choose u hu using hX
  have hker (i j : Fin 3) : xN i • u j - xN j • u i ∈ LinearMap.ker ψ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, hu j, hu i, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨w₀, hw₀⟩ := (LinearMap.exact_iff.mp hex).le (hker 1 2)
  obtain ⟨w₁, hw₁⟩ := (LinearMap.exact_iff.mp hex).le (hker 2 0)
  obtain ⟨w₂, hw₂⟩ := (LinearMap.exact_iff.mp hex).le (hker 0 1)
  have hw_sum : xN 0 • w₀ + xN 1 • w₁ + xN 2 • w₂ = 0 := hα <| by
    rw [map_add, map_add, map_smul, map_smul, map_smul, hw₀, hw₁, hw₂, map_zero]
    simp only [smul_sub, smul_smul]; module
  choose z₀ z₁ z₂ hz using fun j : Fin k ↦ koszul_exact_X_pow N
    (by simpa [xN, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw_sum j)
  have hz₂ : w₂ = xN 0 • z₁ - xN 1 • z₀ := funext fun j ↦ by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using (hz j).2.2
  let u₀' : M := u 0 - α z₀; let u₁' : M := u 1 - α z₁
  have hu₀'_ψ : ψ u₀' = xN 0 * p := by
    have h0 : ψ (α z₀) = 0 := LinearMap.mem_ker.mp ((LinearMap.exact_iff.mp hex).symm.le ⟨z₀, rfl⟩)
    simp [u₀', hu 0, h0, xN]
  have hrel01 : xN 0 • u₁' = xN 1 • u₀' := sub_eq_zero.mp <| by
    calc xN 0 • u₁' - xN 1 • u₀'
        = (xN 0 • u 1 - xN 1 • u 0) - α (xN 0 • z₁ - xN 1 • z₀) := by
          simp only [u₀', u₁', smul_sub, map_sub, map_smul]; abel
      _ = (xN 0 • u 1 - xN 1 • u 0) - α w₂ := by rw [hz₂]
      _ = 0 := by rw [hw₂, sub_self]
  choose v hv using fun i : Fin 3 ↦ dvd_X_pow_of_mul_X_pow_eq (by decide : (1 : Fin 3) ≠ 0)
    (show X 1 ^ N * u₀'.1 i = X 0 ^ N * u₁'.1 i by
      simpa [xN, Pi.smul_apply, smul_eq_mul] using (congrFun (congrArg Subtype.val hrel01) i).symm)
  have hv_eq : xN 0 • v = u₀'.1 := funext fun i ↦ by
    simpa [xN, Pi.smul_apply, smul_eq_mul] using (hv i).symm
  have hv_mem : v ∈ M := hMsat N v (hv_eq ▸ u₀'.2)
  refine ⟨⟨v, hv_mem⟩, mul_left_cancel₀ (pow_ne_zero N (X_ne_zero 0)) ?_⟩
  rw [← smul_eq_mul, ← map_smul, show xN 0 • (⟨v, hv_mem⟩ : M) = u₀' from Subtype.ext hv_eq,
    hu₀'_ψ]

/-- If `f` is a reduced homogeneous ternary form of degree `d ≥ 1` in characteristic `0` and
`crossProduct ρ₁ ρ₂ = C c • ∇f` with `c ≠ 0`, then the `3 × 2` matrix `A = [ρ₁ | ρ₂]` yields an
exact sequence `0 → S² →[A] S³ →[jacobianLinearMap f] S`. -/
theorem exact_mulVecLin_jacobianLinearMap_of_crossProduct [CharZero K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ ρ₂ : Fin 3 → MvPolynomial (Fin 3) K} {c : K} (hc : c ≠ 0)
    (hcross : crossProduct ρ₁ ρ₂ =
      (C c : MvPolynomial (Fin 3) K) • fun i : Fin 3 ↦ pderiv i f) :
    let A : Matrix (Fin 3) (Fin 2) (MvPolynomial (Fin 3) K) := Matrix.of fun i ↦ ![ρ₁ i, ρ₂ i]
    Function.Injective A.mulVecLin ∧ Function.Exact A.mulVecLin (jacobianLinearMap f) := by
  let S := MvPolynomial (Fin 3) K
  let A : Matrix (Fin 3) (Fin 2) S := Matrix.of fun i ↦ ![ρ₁ i, ρ₂ i]
  have hrel_A : ∀ g : S, (∀ k : Fin 3, g ∣ A.signedMaximalMinor k) → IsUnit g := fun g hg ↦
    isRelPrime_pderiv_of_squarefree hf hd hsq g fun i ↦ by
      have hi := hg i
      rw [← crossProduct_eq_signedMaximalMinor, hcross, Pi.smul_apply, smul_eq_mul] at hi
      exact (IsUnit.map C (isUnit_iff_ne_zero.mpr hc)).dvd_mul_left.mp hi
  have hker_eq : LinearMap.ker A.hilbertBurchMinorLin = LinearMap.ker (jacobianLinearMap f) := by
    ext v; simp only [LinearMap.mem_ker, Matrix.hilbertBurchMinorLin_apply]
    have hsum : ∑ k : Fin 3, A.signedMaximalMinor k * v k =
        C c * ∑ k : Fin 3, v k * pderiv k f := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← crossProduct_eq_signedMaximalMinor, hcross, Pi.smul_apply, smul_eq_mul]; ring
    have hc0 : (C c : S) ≠ 0 := fun h ↦ hc (C_injective (Fin 3) K (by simpa using h))
    rw [hsum, mul_eq_zero, or_iff_right hc0]; rfl
  refine ⟨A.mulVecLin_injective_of_isRelPrime_signedMaximalMinor hrel_A, ?_⟩
  rw [LinearMap.exact_iff, ← hker_eq]
  exact LinearMap.exact_iff.mp (A.exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime hrel_A)

/-- **Hilbert–Burch sufficiency for freeness**: a reduced homogeneous ternary form `f` of degree
`d ≥ 1` over a field of characteristic `0` admitting triples `ρ₁, ρ₂` with
`crossProduct ρ₁ ρ₂ = C c • ∇f` (`c ≠ 0`) is a free plane curve. -/
theorem isFreePlaneCurve_of_crossProduct_eq [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ ρ₂ : Fin 3 → MvPolynomial (Fin 3) K} {c : K} (hc : c ≠ 0)
    (hcross : crossProduct ρ₁ ρ₂ =
      (C c : MvPolynomial (Fin 3) K) • fun i : Fin 3 ↦ pderiv i f) :
    IsFreePlaneCurve d f := by
  let S := MvPolynomial (Fin 3) K
  let A : Matrix (Fin 3) (Fin 2) S := Matrix.of fun i ↦ ![ρ₁ i, ρ₂ i]
  obtain ⟨hinj, hex_jac⟩ := exact_mulVecLin_jacobianLinearMap_of_crossProduct hf hd hsq hc hcross
  have hrange_jac := range_jacobianLinearMap f
  refine ⟨hf, hd, hsq, fun p ⟨N, hN⟩ ↦ ?_⟩
  rw [← hrange_jac]
  let α : (Fin 2 → S) →ₗ[S] (⊤ : Submodule S (Fin 3 → S)) :=
    A.mulVecLin.codRestrict ⊤ fun _ ↦ Submodule.mem_top
  let ψ : (⊤ : Submodule S (Fin 3 → S)) →ₗ[S] S :=
    (jacobianLinearMap f).comp (⊤ : Submodule S (Fin 3 → S)).subtype
  have hrange_ψ : LinearMap.range ψ = LinearMap.range (jacobianLinearMap f) := by
    ext y; exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.1, hv⟩, fun ⟨v, hv⟩ ↦ ⟨⟨v, Submodule.mem_top⟩, hv⟩⟩
  rw [← hrange_ψ]
  refine mem_range_of_pow_X_mul_mem_range ⊤ (fun _ _ _ ↦ Submodule.mem_top) α
    (fun u v huv ↦ hinj (congrArg Subtype.val huv)) ψ (N := N) ?_ fun i ↦ ?_
  · rw [LinearMap.exact_iff]; ext ⟨v, _⟩
    have hv := SetLike.ext_iff.mp (LinearMap.exact_iff.mp hex_jac) v
    simp only [LinearMap.mem_ker, LinearMap.mem_range] at hv
    simpa [α, ψ, Subtype.ext_iff] using hv
  · rw [hrange_ψ, hrange_jac]
    have hXi : (X i : S) ∈ Ideal.span (Set.range (X : Fin 3 → S)) := Ideal.subset_span ⟨i, rfl⟩
    exact hN (Ideal.mul_mem_mul (Ideal.pow_mem_pow hXi N) (Ideal.mem_span_singleton_self p))

/-- Under a Hilbert–Burch pair `(ρ₁, ρ₂)` of degrees `d₁ ≤ d₂` with
`crossProduct ρ₁ ρ₂ = C c • ∇f` (`c ≠ 0`), `mdr f = d₁`. -/
theorem mdr_eq_of_crossProduct_eq [CharZero K] {d d₁ d₂ : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ ρ₂ : Fin 3 → MvPolynomial (Fin 3) K}
    (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f d₁) (hρ₂ : ρ₂ ∈ jacobianSyzygyPiece f d₂)
    (hle : d₁ ≤ d₂) {c : K} (hc : c ≠ 0)
    (hcross : crossProduct ρ₁ ρ₂ =
      (C c : MvPolynomial (Fin 3) K) • fun i : Fin 3 ↦ pderiv i f) :
    mdr f = d₁ := by
  let S := MvPolynomial (Fin 3) K
  let A : Matrix (Fin 3) (Fin 2) S := Matrix.of fun i ↦ ![ρ₁ i, ρ₂ i]
  obtain ⟨_, hex_jac⟩ := exact_mulVecLin_jacobianLinearMap_of_crossProduct hf hd hsq hc hcross
  have hρ₁_ne : ρ₁ ≠ 0 := fun h0 ↦ by
    have hcr0 : crossProduct ρ₁ ρ₂ = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
    have hpd0 : ∀ i : Fin 3, pderiv i f = 0 := fun i ↦ by
      have hi := congrFun (hcr0.symm.trans hcross) i
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left
        (fun h ↦ hc (C_injective (Fin 3) K (by simpa using h)))
    exact not_isUnit_zero (isRelPrime_pderiv_of_squarefree hf hd hsq 0 fun i ↦ by rw [hpd0 i])
  refine le_antisymm (mdr_le_of_ne_zero hρ₁ hρ₁_ne) ?_
  obtain ⟨g, hg, hg0⟩ := exists_ne_zero_mem_jacobianSyzygyPiece_mdr hf hsq.ne_zero
  obtain ⟨hg_hom, hg_syz⟩ := mem_jacobianSyzygyPiece_iff.mp hg
  obtain ⟨w, hw⟩ := (LinearMap.exact_iff.mp hex_jac).le hg_syz
  by_contra hlt; push Not at hlt
  have hcomp : ∀ i : Fin 3, g i = w 0 * ρ₁ i + w 1 * ρ₂ i := fun i ↦ by
    simpa [A, mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using (congrFun hw i).symm
  apply hg0; ext i
  rw [← homogeneousComponent_eq_self (hg_hom i), hcomp i, map_add,
    ((mem_jacobianSyzygyPiece_iff.mp hρ₁).1 i).homogeneousComponent_mul_right,
    ((mem_jacobianSyzygyPiece_iff.mp hρ₂).1 i).homogeneousComponent_mul_right,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt)),
    ite_eq_right_iff.mpr (fun h ↦ absurd (hle.trans h) (not_le_of_gt hlt)), add_zero]; rfl

/-- Under a Hilbert–Burch pair `(ρ₁, ρ₂)` of degrees `d₁ ≤ d₂` with `d₁ + d₂ = d - 1` and
`crossProduct ρ₁ ρ₂ = C c • ∇f` (`c ≠ 0`), `planeCurveExponents d f = (d₁, d₂)`. -/
theorem planeCurveExponents_eq_of_crossProduct_eq [CharZero K] {d d₁ d₂ : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ ρ₂ : Fin 3 → MvPolynomial (Fin 3) K}
    (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f d₁) (hρ₂ : ρ₂ ∈ jacobianSyzygyPiece f d₂)
    (hle : d₁ ≤ d₂) (hd12 : d₁ + d₂ = d - 1) {c : K} (hc : c ≠ 0)
    (hcross : crossProduct ρ₁ ρ₂ =
      (C c : MvPolynomial (Fin 3) K) • fun i : Fin 3 ↦ pderiv i f) :
    planeCurveExponents d f = (d₁, d₂) := by
  rw [planeCurveExponents_def, mdr_eq_of_crossProduct_eq hf hd hsq hρ₁ hρ₂ hle hc hcross]
  ext <;> dsimp only; omega

end CoprimePartialsAndKoszul

end Papers.arxiv_2412_08436
