module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Hofer-Szabó, Szilárd Szalay,
   "Noncommuting common causes revisited", arXiv:2411.05468 (v1),
   https://arxiv.org/abs/2411.05468v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05468.Defs

import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating

/-!
# General Theory of Noncommuting Common Cause Systems

This module establishes the general star-ordered $C^*$-algebra and von Neumann algebra theorems of
Gábor Hofer-Szabó and Szilárd Szalay, *Noncommuting common causes revisited*
(`arXiv:2411.05468v1`), including:
* the universal correlation bounds `-1/4 ≤ Δ_φ(A, B) ≤ 1/4`;
* automatic pairwise orthogonality of projection families summing to `1`
  (`isPartition_of_sum_eq_one`);
* conditional quantum states (`condQuantumState`) and balanced conditional correlation /
  screening-off equivalences;
* the joint-atom characterization of deterministic CCSs;
* vanishing of `φ(D X)` and `φ(X D)` on the zero-probability projection `D` of a weakly commuting
  partition, both over star-ordered $C^*$-algebras and explicitly over any
  concrete `VonNeumannAlgebra H`;
* weak triviality of `{A, A^\perp}`, `{B, B^\perp}`, and
  `{AB, AB^\perp, A^\perp B, A^\perp B^\perp}`;
* equivalence of the weighted-sum and Lüders-expectation formulations of the law of total
  probability;
* characterizations of maximal correlation, maximal anticorrelation, and perfect correlation.

## Main declarations

* `Papers.arxiv_2411_05468.corrDelta_bounds`,
  `Papers.arxiv_2411_05468.isPartition_of_sum_eq_one`,
  `Papers.arxiv_2411_05468.condQuantumState`,
  `Papers.arxiv_2411_05468.condCorrDelta_eq_balanced`,
  `Papers.arxiv_2411_05468.isCCS_iff_balanced`,
  `Papers.arxiv_2411_05468.isDeterministicCCS_iff_jointAtom`.
* `Papers.arxiv_2411_05468.weaklyCommuting_zero_sum_mul_eq_zero`,
  `Papers.arxiv_2411_05468.weaklyCommuting_zero_sum_mul_eq_zero_vna`.
* `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_binary_left`,
  `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_binary_right`,
  `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_jointAtom`.
* `Papers.arxiv_2411_05468.obeysLTP_iff_condExpect`,
  `Papers.arxiv_2411_05468.isMaximallyCorrelated_iff_atoms`,
  `Papers.arxiv_2411_05468.isMaximallyAnticorrelated_iff_atoms`,
  `Papers.arxiv_2411_05468.isPerfectlyCorrelated_iff_sum_diag_eq_one`,
  `Papers.arxiv_2411_05468.IsMaximallyCorrelated.isPerfectlyCorrelated`.

## Source correspondence

* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{sec:prob.gen}`, `\label{eq:perfcorr}`.

## Formalization Notes

None in this module.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2411_05468

section StarOrderedTheory

variable {N : Type*} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

/-- Every self-adjoint projection in a star-ordered $C^*$-algebra is nonnegative (`0 ≤ P`). -/
theorem proj_nonneg {P : N} (hP : IsStarProjection P) : 0 ≤ P := by
  have h : star P * P = P := by rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  rw [← h]
  exact star_mul_self_nonneg P

/-- Any positive linear functional `φ` assigns nonnegative complex (real) values to projections. -/
theorem state_proj_nonneg (φ : N →ₚ[ℂ] ℂ) {P : N} (hP : IsStarProjection P) :
    0 ≤ φ P :=
  map_nonneg φ (proj_nonneg hP)

/-- The imaginary part of `φ P` vanishes on any projection `P`. -/
theorem state_proj_im_eq_zero (φ : N →ₚ[ℂ] ℂ) {P : N} (hP : IsStarProjection P) :
    (φ P).im = 0 :=
  (Complex.nonneg_iff.mp (state_proj_nonneg φ hP)).2.symm

/-- The real part of `φ P` is nonnegative on any projection `P`. -/
theorem state_proj_re_nonneg (φ : N →ₚ[ℂ] ℂ) {P : N} (hP : IsStarProjection P) :
    0 ≤ (φ P).re :=
  (Complex.nonneg_iff.mp (state_proj_nonneg φ hP)).1

/-- On any projection `P`, `φ P` coincides with the coercion of its real part `((φ P).re : ℂ)`. -/
theorem state_proj_eq_re (φ : N →ₚ[ℂ] ℂ) {P : N} (hP : IsStarProjection P) :
    φ P = ((φ P).re : ℂ) := by
  apply Complex.ext
  · simp
  · exact state_proj_im_eq_zero φ hP

/-- Universal correlation bounds `\label{eq:Deltabound}`: for commuting projections `A, B` and a
state `φ`, `-1/4 ≤ Δ_φ(A, B) ≤ 1/4`. -/
theorem corrDelta_bounds {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ) {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) :
    -(1 / 4 : ℂ) ≤ corrDelta φ A B ∧ corrDelta φ A B ≤ (1 / 4 : ℂ) := by
  have hp00 : φ (A * B) = ((φ (A * B)).re : ℂ) := state_proj_eq_re φ (hA.mul hB hAB)
  have hp01 : φ (A * (1 - B)) = ((φ (A * (1 - B))).re : ℂ) :=
    state_proj_eq_re φ (hA.mul hB.one_sub ((Commute.one_right A).sub_right hAB))
  have hp10 : φ ((1 - A) * B) = ((φ ((1 - A) * B)).re : ℂ) :=
    state_proj_eq_re φ (hA.one_sub.mul hB ((Commute.one_left B).sub_left hAB))
  have hp11 : φ ((1 - A) * (1 - B)) = ((φ ((1 - A) * (1 - B))).re : ℂ) :=
    state_proj_eq_re φ (hA.one_sub.mul hB.one_sub
      ((Commute.one_right (1 - A)).sub_right ((Commute.one_left B).sub_left hAB)))
  have hr00 := state_proj_re_nonneg φ (hA.mul hB hAB)
  have hr01 := state_proj_re_nonneg φ (hA.mul hB.one_sub ((Commute.one_right A).sub_right hAB))
  have hr10 := state_proj_re_nonneg φ (hA.one_sub.mul hB ((Commute.one_left B).sub_left hAB))
  have hr11 := state_proj_re_nonneg φ (hA.one_sub.mul hB.one_sub
    ((Commute.one_right (1 - A)).sub_right ((Commute.one_left B).sub_left hAB)))
  have hcross : 0 ≤ ((φ (A * B)).re + (φ ((1 - A) * (1 - B))).re) *
      ((φ (A * (1 - B))).re + (φ ((1 - A) * B)).re) :=
    mul_nonneg (add_nonneg hr00 hr11) (add_nonneg hr01 hr10)
  have hsum := sum_re_jointAtom hφ A B
  rw [corrDelta_eq_balanced hφ, hp00, hp01, hp10, hp11]
  constructor
  · rw [Complex.le_def]
    refine ⟨?_, by norm_num⟩
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    have hlow : -1 / 4 ≤ (φ (A * B)).re * (φ ((1 - A) * (1 - B))).re -
        (φ (A * (1 - B))).re * (φ ((1 - A) * B)).re := by
      nlinarith [sq_nonneg ((φ (A * (1 - B))).re - (φ ((1 - A) * B)).re),
        mul_nonneg hr00 hr11, hcross]
    norm_num at hlow ⊢
    linarith
  · rw [Complex.le_def]
    refine ⟨?_, by norm_num⟩
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    have hhigh : (φ (A * B)).re * (φ ((1 - A) * (1 - B))).re -
        (φ (A * (1 - B))).re * (φ ((1 - A) * B)).re ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((φ (A * B)).re - (φ ((1 - A) * (1 - B))).re),
        mul_nonneg hr01 hr10, hcross]
    norm_num at hhigh ⊢
    linarith

/-- In a star-ordered $C^*$-algebra, any family of projections summing to `1` is automatically
pairwise orthogonal and hence forms a partition of unity. -/
theorem isPartition_of_sum_eq_one {K : Type*} [Fintype K] {C : K → N}
    (hproj : ∀ k, IsStarProjection (C k)) (hsum : ∑ k, C k = 1) : IsPartition C := by
  classical
  rw [isPartition_iff]
  refine ⟨hproj, fun j k hjk ↦ ?_, hsum⟩
  change C j * C k = 0
  have h1 : C j * (∑ i, C i) * C j = C j := by
    rw [hsum, mul_one, (hproj j).isIdempotentElem.eq]
  rw [Finset.mul_sum, Finset.sum_mul,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ C j * C i * C j) (Finset.mem_univ j)] at h1
  have hjj : C j * C j * C j = C j := by
    rw [(hproj j).isIdempotentElem.eq, (hproj j).isIdempotentElem.eq]
  have hrest : ∑ x ∈ Finset.univ.erase j, C j * C x * C j = 0 := by
    have hsub := sub_eq_zero.mpr h1
    rwa [hjj, add_sub_cancel_left] at hsub
  have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  have hle : C j * C k * C j ≤ ∑ x ∈ Finset.univ.erase j, C j * C x * C j := by
    refine Finset.single_le_sum (f := fun x ↦ C j * C x * C j) (fun x _ ↦ ?_) hmem
    exact (hproj j).isSelfAdjoint.conjugate_nonneg (proj_nonneg (hproj x))
  rw [hrest] at hle
  have hge : 0 ≤ C j * C k * C j :=
    (hproj j).isSelfAdjoint.conjugate_nonneg (proj_nonneg (hproj k))
  have hzero : star (C k * C j) * (C k * C j) = 0 := by
    calc star (C k * C j) * (C k * C j)
        = C j * (C k * C k) * C j := by
            rw [star_mul, (hproj j).isSelfAdjoint.star_eq, (hproj k).isSelfAdjoint.star_eq]
            noncomm_ring
      _ = C j * C k * C j := by rw [(hproj k).isIdempotentElem.eq]
      _ = 0 := le_antisymm hle hge
  have hkj : C k * C j = 0 := star_mul_self_eq_zero.mp hzero
  calc C j * C k = star (C k * C j) := by
        rw [star_mul, (hproj j).isSelfAdjoint.star_eq, (hproj k).isSelfAdjoint.star_eq]
    _ = 0 := by rw [hkj, star_zero]

/-- When `c` is a projection, the conditional functional `X ↦ φ(X | c)` defines a positive linear
functional `N →ₚ[ℂ] ℂ` (normalized whenever `φ c ≠ 0`). -/
noncomputable def condQuantumState (φ : N →ₚ[ℂ] ℂ) {c : N} (hc : IsStarProjection c) :
    N →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun X ↦ condProb φ c X
      map_add' := fun X Y ↦ by simp [condProb_apply, mul_add, add_mul, add_div]
      map_smul' := fun α X ↦ by simp [condProb_apply, mul_div_assoc] }
    (fun X hX ↦ by
      dsimp
      have hnum : 0 ≤ φ (c * X * c) :=
        map_nonneg φ (hc.isSelfAdjoint.conjugate_nonneg hX)
      have hden_ge : 0 ≤ φ c := state_proj_nonneg φ hc
      rw [condProb_apply, state_proj_eq_re φ hc]
      have hnum_eq : φ (c * X * c) = ((φ (c * X * c)).re : ℂ) := by
        apply Complex.ext
        · simp
        · exact (Complex.nonneg_iff.mp hnum).2.symm
      rw [hnum_eq, ← Complex.ofReal_div]
      exact Complex.nonneg_iff.mpr
        ⟨by simpa using div_nonneg (Complex.nonneg_iff.mp hnum).1 (Complex.nonneg_iff.mp hden_ge).1,
          by simp⟩)

@[simp]
lemma condQuantumState_apply (φ : N →ₚ[ℂ] ℂ) {c : N} (hc : IsStarProjection c) (X : N) :
    condQuantumState φ hc X = condProb φ c X := by rfl

/-- Normalization `φ(1 | c) = 1` of `condQuantumState` whenever `φ c ≠ 0`. -/
theorem isQuantumState_condQuantumState (φ : N →ₚ[ℂ] ℂ) {c : N} (hc : IsStarProjection c)
    (hφc : φ c ≠ 0) : IsQuantumState (condQuantumState φ hc) := by
  rw [isQuantumState_iff, condQuantumState_apply, condProb_apply, mul_one,
    hc.isIdempotentElem.eq, div_self hφc]

/-- Balanced expression `\label{eq:condDelta.balanced}` of conditional correlation when `c` is a
projection of nonzero probability `φ c ≠ 0`. -/
theorem condCorrDelta_eq_balanced (φ : N →ₚ[ℂ] ℂ) {c : N} (hc : IsStarProjection c)
    (hφc : φ c ≠ 0) (A B : N) :
    condCorrDelta φ A B c =
      condProb φ c (A * B) * condProb φ c ((1 - A) * (1 - B)) -
        condProb φ c (A * (1 - B)) * condProb φ c ((1 - A) * B) := by
  simpa [condCorrDelta_apply] using
    corrDelta_eq_balanced (isQuantumState_condQuantumState φ hc hφc) A B

/-- Equivalence of original and balanced screening-off conditions for a common cause system. -/
theorem isCCS_iff_balanced {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ} {A B : N} {C : K → N} :
    IsCCS φ A B C ↔
      IsPartition C ∧
        ∀ k, φ (C k) ≠ 0 →
          condProb φ (C k) (A * B) * condProb φ (C k) ((1 - A) * (1 - B)) =
            condProb φ (C k) (A * (1 - B)) * condProb φ (C k) ((1 - A) * B) := by
  rw [isCCS_iff]
  refine and_congr_right fun hC ↦ forall_congr' fun k ↦ imp_congr_right fun hφk ↦ ?_
  have hc := (isPartition_iff.mp hC).1 k
  rw [← sub_eq_zero, ← condCorrDelta_apply, condCorrDelta_eq_balanced φ hc hφk, sub_eq_zero]

/-- Equivalence of `\label{eq:determCCS.AB}` and `\label{eq:determCCS.X}`: for commuting events `A`
and `B` and any partition `C`, determinism for `A, B` holds iff `φ(X | C_k) ∈ {0, 1}` for all
`X ∈ {AB, AB^\perp, A^\perp B, A^\perp B^\perp}`. -/
theorem isDeterministicCCS_iff_jointAtom {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ} {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) {C : K → N}
    (hC : IsPartition C) :
    IsDeterministicCCS φ A B C ↔
      ∀ k, φ (C k) ≠ 0 → ∀ X ∈ jointAtomSet A B,
        condProb φ (C k) X = 0 ∨ condProb φ (C k) X = 1 := by
  rw [isDeterministicCCS_iff]
  refine forall_congr' fun k ↦ imp_congr_right fun hφk ↦ ?_
  have hc := (isPartition_iff.mp hC).1 k
  let ψ := condQuantumState φ hc
  have hψ : IsQuantumState ψ := isQuantumState_condQuantumState φ hc hφk
  have hp00 : ψ (A * B) = ((ψ (A * B)).re : ℂ) := state_proj_eq_re ψ (hA.mul hB hAB)
  have hp01 : ψ (A * (1 - B)) = ((ψ (A * (1 - B))).re : ℂ) :=
    state_proj_eq_re ψ (hA.mul hB.one_sub ((Commute.one_right A).sub_right hAB))
  have hp10 : ψ ((1 - A) * B) = ((ψ ((1 - A) * B)).re : ℂ) :=
    state_proj_eq_re ψ (hA.one_sub.mul hB ((Commute.one_left B).sub_left hAB))
  have hp11 : ψ ((1 - A) * (1 - B)) = ((ψ ((1 - A) * (1 - B))).re : ℂ) :=
    state_proj_eq_re ψ (hA.one_sub.mul hB.one_sub
      ((Commute.one_right (1 - A)).sub_right ((Commute.one_left B).sub_left hAB)))
  have hr00 := state_proj_re_nonneg ψ (hA.mul hB hAB)
  have hr01 := state_proj_re_nonneg ψ (hA.mul hB.one_sub ((Commute.one_right A).sub_right hAB))
  have hr10 := state_proj_re_nonneg ψ (hA.one_sub.mul hB ((Commute.one_left B).sub_left hAB))
  have hr11 := state_proj_re_nonneg ψ (hA.one_sub.mul hB.one_sub
    ((Commute.one_right (1 - A)).sub_right ((Commute.one_left B).sub_left hAB)))
  have hsum := sum_re_jointAtom hψ A B
  have hψA : ψ A = ψ (A * B) + ψ (A * (1 - B)) := by
    rw [← map_add, ← mul_add, add_sub_cancel, mul_one]
  have hψB : ψ B = ψ (A * B) + ψ ((1 - A) * B) := by
    rw [← map_add, ← add_mul, add_sub_cancel, one_mul]
  change ((ψ A = 0 ∨ ψ A = 1) ∧ (ψ B = 0 ∨ ψ B = 1)) ↔
    ∀ X ∈ jointAtomSet A B, ψ X = 0 ∨ ψ X = 1
  simp only [mem_jointAtomSet_iff, forall_eq_or_imp, forall_eq]
  rw [hψA, hψB, hp00, hp01, hp10, hp11]
  norm_cast
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨.inl (by linarith), .inl (by linarith), .inl (by linarith), .inr (by linarith)⟩
    · exact ⟨.inl (by linarith), .inl (by linarith), .inr (by linarith), .inl (by linarith)⟩
    · exact ⟨.inl (by linarith), .inr (by linarith), .inl (by linarith), .inl (by linarith)⟩
    · exact ⟨.inr (by linarith), .inl (by linarith), .inl (by linarith), .inl (by linarith)⟩
  · have hpair {u v : ℝ} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (huv : u + v ≤ 1) :
        u + v = 0 ∨ u + v = 1 := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact .inl (by norm_num)
      · exact .inr (by norm_num)
      · exact .inr (by norm_num)
      · exfalso; linarith
    rintro ⟨h00, h01, h10, -⟩
    exact ⟨hpair h00 h01 (by linarith), hpair h00 h10 (by linarith)⟩

/-- Vanishing on the zero-probability projection: for a weakly commuting
partition `C`, decomposing `1 = C_+ + D` into `C_+ = ∑_{φ(C_k) ≠ 0} C_k` and
`D = ∑_{φ(C_k) = 0} C_k`, one has `φ(D X) = 0` and `φ(X D) = 0` for all
`X ∈ {AB, AB^\perp, A^\perp B, A^\perp B^\perp}`. -/
theorem weaklyCommuting_zero_sum_mul_eq_zero {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ} {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B)
    {C : K → N} (hpart : IsPartition C) (hwcomm : IsWeaklyCommuting φ A B C) :
    let D := ∑ k with φ (C k) = 0, C k
    ∀ X ∈ jointAtomSet A B, φ (D * X) = 0 ∧ φ (X * D) = 0 := by
  classical
  rcases isPartition_iff.mp hpart with ⟨hproj, horth, hsum⟩
  intro D X hX
  let Cpos := ∑ k with φ (C k) ≠ 0, C k
  have hCD_sum : Cpos + D = 1 := by
    dsimp [Cpos, D]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ φ (C k) = 0)]
    exact hsum
  have hDC : D * Cpos = 0 := by
    dsimp [Cpos, D]
    rw [Finset.sum_mul, Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mul_sum, Finset.sum_eq_zero]
    intro k hk
    have hjk : j ≠ k := by
      intro hEq
      subst hEq
      exact (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2
    exact horth hjk
  have hCD : Cpos * D = 0 := by
    dsimp [Cpos, D]
    rw [Finset.sum_mul, Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mul_sum, Finset.sum_eq_zero]
    intro j hj
    have hkj : k ≠ j := by
      intro hEq
      subst hEq
      exact (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2
    exact horth hkj
  have hD_proj : IsStarProjection D := by
    dsimp [D]
    have hind : ∀ s : Finset K, IsStarProjection (∑ k ∈ s, C k) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.sum_cons]
        refine (hproj a).add ih ?_
        rw [Finset.mul_sum, Finset.sum_eq_zero]
        intro b hb
        exact horth (ne_of_mem_of_not_mem hb has).symm
    exact hind _
  have hφD : φ D = 0 := by
    dsimp [D]
    rw [map_sum, Finset.sum_eq_zero]
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  have hCX : Commute Cpos X := by
    dsimp [Cpos]
    refine Commute.sum_left _ _ _ fun k hk ↦ ?_
    exact (isWeaklyCommuting_iff_jointAtom.mp hwcomm k (Finset.mem_filter.mp hk).2 X hX).symm
  have hX_proj : IsStarProjection X := isStarProjection_of_mem_jointAtomSet hA hB hAB hX
  have hDXD : φ (D * X * D) = 0 := by
    have hsplit : D * X * D + D * (1 - X) * D = D := by
      calc D * X * D + D * (1 - X) * D
          = D * (X + (1 - X)) * D := by noncomm_ring
        _ = D * 1 * D := by rw [add_sub_cancel]
        _ = D := by rw [mul_one, hD_proj.isIdempotentElem.eq]
    have h0 : φ (D * X * D) + φ (D * (1 - X) * D) = 0 := by
      rw [← map_add, hsplit, hφD]
    have hge1 : 0 ≤ φ (D * X * D) :=
      map_nonneg φ (hD_proj.isSelfAdjoint.conjugate_nonneg (proj_nonneg hX_proj))
    have hge2 : 0 ≤ φ (D * (1 - X) * D) :=
      map_nonneg φ (hD_proj.isSelfAdjoint.conjugate_nonneg (proj_nonneg hX_proj.one_sub))
    exact le_antisymm (by
      calc φ (D * X * D) ≤ φ (D * X * D) + φ (D * (1 - X) * D) := le_add_of_nonneg_right hge2
        _ = 0 := h0) hge1
  constructor
  · calc φ (D * X)
        = φ ((D * X) * (Cpos + D)) := by rw [hCD_sum, mul_one]
      _ = φ (D * (X * Cpos)) + φ (D * X * D) := by rw [mul_add, map_add, mul_assoc]
      _ = φ ((D * Cpos) * X) + φ (D * X * D) := by rw [← hCX.eq, ← mul_assoc]
      _ = 0 := by simp [hDC, hDXD]
  · calc φ (X * D)
        = φ ((Cpos + D) * (X * D)) := by rw [hCD_sum, one_mul]
      _ = φ ((Cpos * X) * D) + φ (D * X * D) := by rw [add_mul, map_add, ← mul_assoc, ← mul_assoc]
      _ = φ (X * (Cpos * D)) + φ (D * X * D) := by rw [hCX.eq, mul_assoc]
      _ = 0 := by simp [hCD, hDXD]

/-- For any commuting projections `A, B`, `{A, A^\perp}` is a weakly trivial CCS. -/
theorem isWeaklyTrivialCCS_binary_left {A B : N} (hA : IsStarProjection A) :
    IsWeaklyTrivialCCS A B (binaryEventPartition A) := by
  have hpart : IsPartition (binaryEventPartition A) := by
    refine isPartition_of_sum_eq_one ?_ ?_
    · intro k; fin_cases k <;> simp [hA, hA.one_sub]
    · simp [Fin.sum_univ_two]
  rw [isWeaklyTrivialCCS_iff]
  refine ⟨hpart, fun φ _ ↦ isCCS_iff_balanced.mpr ⟨hpart, fun k _ ↦ ?_⟩⟩
  fin_cases k
  · have h1 : A * ((1 - A) * (1 - B)) * A = 0 := by
      rw [← mul_assoc, hA.mul_one_sub_self, zero_mul, zero_mul]
    have h2 : A * ((1 - A) * B) * A = 0 := by
      rw [← mul_assoc, hA.mul_one_sub_self, zero_mul, zero_mul]
    simp [condProb_apply, h1, h2]
  · have h1 : (1 - A) * (A * B) * (1 - A) = 0 := by
      rw [← mul_assoc, hA.one_sub_mul_self, zero_mul, zero_mul]
    have h2 : (1 - A) * (A * (1 - B)) * (1 - A) = 0 := by
      rw [← mul_assoc, hA.one_sub_mul_self, zero_mul, zero_mul]
    simp [condProb_apply, h1, h2]

/-- For any commuting projections `A, B`, `{B, B^\perp}` is a weakly trivial CCS. -/
theorem isWeaklyTrivialCCS_binary_right {A B : N} (hB : IsStarProjection B) :
    IsWeaklyTrivialCCS A B (binaryEventPartition B) := by
  have hpart : IsPartition (binaryEventPartition B) := by
    refine isPartition_of_sum_eq_one ?_ ?_
    · intro k; fin_cases k <;> simp [hB, hB.one_sub]
    · simp [Fin.sum_univ_two]
  rw [isWeaklyTrivialCCS_iff]
  refine ⟨hpart, fun φ _ ↦ isCCS_iff_balanced.mpr ⟨hpart, fun k _ ↦ ?_⟩⟩
  fin_cases k
  · have h1 : B * ((1 - A) * (1 - B)) * B = 0 := by
      calc B * ((1 - A) * (1 - B)) * B = B * (1 - A) * ((1 - B) * B) := by noncomm_ring
        _ = 0 := by rw [hB.one_sub_mul_self, mul_zero]
    have h2 : B * (A * (1 - B)) * B = 0 := by
      calc B * (A * (1 - B)) * B = B * A * ((1 - B) * B) := by noncomm_ring
        _ = 0 := by rw [hB.one_sub_mul_self, mul_zero]
    simp [condProb_apply, h1, h2]
  · have h1 : (1 - B) * (A * B) * (1 - B) = 0 := by
      calc (1 - B) * (A * B) * (1 - B) = (1 - B) * A * (B * (1 - B)) := by noncomm_ring
        _ = 0 := by rw [hB.mul_one_sub_self, mul_zero]
    have h2 : (1 - B) * ((1 - A) * B) * (1 - B) = 0 := by
      calc (1 - B) * ((1 - A) * B) * (1 - B)
          = (1 - B) * (1 - A) * (B * (1 - B)) := by noncomm_ring
        _ = 0 := by rw [hB.mul_one_sub_self, mul_zero]
    simp [condProb_apply, h1, h2]

/-- For commuting projections `A, B`, the four-atom partition `{AB, AB^\perp, A^\perp B,
A^\perp B^\perp}` is a weakly trivial CCS. -/
theorem isWeaklyTrivialCCS_jointAtom {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) : IsWeaklyTrivialCCS A B (jointAtom A B) := by
  have hpart : IsPartition (jointAtom A B) :=
    isPartition_of_sum_eq_one (isStarProjection_jointAtom hA hB hAB) (sum_jointAtom A B)
  rw [isWeaklyTrivialCCS_iff]
  refine ⟨hpart, fun φ _ ↦ isCCS_iff_balanced.mpr ⟨hpart, fun k _ ↦ ?_⟩⟩
  rcases isPartition_iff.mp hpart with ⟨_, horth, -⟩
  have hzero (ij : Fin 2 × Fin 2) (hij : k ≠ ij) :
      jointAtom A B k * jointAtom A B ij * jointAtom A B k = 0 := by
    rw [horth hij, zero_mul]
  rcases k with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · have h11 := hzero (1, 1) (by decide)
    have h01 := hzero (0, 1) (by decide)
    simp only [Fin.zero_eta, jointAtom_00, jointAtom_11, jointAtom_01] at h11 h01 ⊢
    simp [condProb_apply, h11, h01]
  · have h00 := hzero (0, 0) (by decide)
    have h10 := hzero (1, 0) (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, jointAtom_01, jointAtom_00, jointAtom_10] at h00 h10 ⊢
    simp [condProb_apply, h00, h10]
  · have h00 := hzero (0, 0) (by decide)
    have h01 := hzero (0, 1) (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, jointAtom_10, jointAtom_00, jointAtom_01] at h00 h01 ⊢
    simp [condProb_apply, h00, h01]
  · have h00 := hzero (0, 0) (by decide)
    have h01 := hzero (0, 1) (by decide)
    simp only [Fin.mk_one, jointAtom_11, jointAtom_00, jointAtom_01] at h00 h01 ⊢
    simp [condProb_apply, h00, h01]

/-- Equivalence of `\label{eq:LTP.gen}` and `\label{eq:LTP.simple}`: for commuting projections
`A, B` and any partition `C`, the law of total probability holds iff `φ(E(X)) = φ(X)` for all
`X ∈ {AB, AB^\perp, A^\perp B, A^\perp B^\perp}`. -/
theorem obeysLTP_iff_condExpect {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ} {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B)
    {C : K → N} (hC : IsPartition C) :
    ObeysLTP φ A B C ↔ ∀ X ∈ jointAtomSet A B, φ (condExpect C X) = φ X := by
  classical
  rw [obeysLTP_iff]
  rcases isPartition_iff.mp hC with ⟨hproj, -, -⟩
  refine forall_congr' fun X ↦ imp_congr_right fun hX ↦ ?_
  have hX_proj : IsStarProjection X := isStarProjection_of_mem_jointAtomSet hA hB hAB hX
  have hLHS : (∑ k with φ (C k) ≠ 0, φ (C k) * condProb φ (C k) X) = φ (condExpect C X) := by
    rw [condExpect_apply, map_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ φ (C k) ≠ 0)]
    have hzero : ∑ k with ¬φ (C k) ≠ 0, φ (C k * X * C k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hφk : φ (C k) = 0 := not_not.mp (Finset.mem_filter.mp hk).2
      have hsplit : C k * X * C k + C k * (1 - X) * C k = C k := by
        calc C k * X * C k + C k * (1 - X) * C k
            = C k * (X + (1 - X)) * C k := by noncomm_ring
          _ = C k := by rw [add_sub_cancel, mul_one, (hproj k).isIdempotentElem.eq]
      have h0 : φ (C k * X * C k) + φ (C k * (1 - X) * C k) = 0 := by
        rw [← map_add, hsplit, hφk]
      have hge1 : 0 ≤ φ (C k * X * C k) :=
        map_nonneg φ ((hproj k).isSelfAdjoint.conjugate_nonneg (proj_nonneg hX_proj))
      have hge2 : 0 ≤ φ (C k * (1 - X) * C k) :=
        map_nonneg φ ((hproj k).isSelfAdjoint.conjugate_nonneg (proj_nonneg hX_proj.one_sub))
      exact le_antisymm (by
        calc φ (C k * X * C k) ≤ φ (C k * X * C k) + φ (C k * (1 - X) * C k) :=
              le_add_of_nonneg_right hge2
          _ = 0 := h0) hge1
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [condProb_apply]
    exact mul_div_cancel₀ _ (Finset.mem_filter.mp hk).2
  rw [hLHS]

/-- Characterization of maximal correlation: `Δ_φ(A, B) = 1/4` iff
`φ(AB) = 1/2` and `φ(A^\perp B^\perp) = 1/2`. -/
theorem isMaximallyCorrelated_iff_atoms {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ) {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) :
    IsMaximallyCorrelated φ A B ↔
      φ (A * B) = (1 / 2 : ℂ) ∧ φ ((1 - A) * (1 - B)) = (1 / 2 : ℂ) := by
  have hp00 : φ (A * B) = ((φ (A * B)).re : ℂ) := state_proj_eq_re φ (hA.mul hB hAB)
  have hp01 : φ (A * (1 - B)) = ((φ (A * (1 - B))).re : ℂ) :=
    state_proj_eq_re φ (hA.mul hB.one_sub ((Commute.one_right A).sub_right hAB))
  have hp10 : φ ((1 - A) * B) = ((φ ((1 - A) * B)).re : ℂ) :=
    state_proj_eq_re φ (hA.one_sub.mul hB ((Commute.one_left B).sub_left hAB))
  have hp11 : φ ((1 - A) * (1 - B)) = ((φ ((1 - A) * (1 - B))).re : ℂ) :=
    state_proj_eq_re φ (hA.one_sub.mul hB.one_sub
      ((Commute.one_right (1 - A)).sub_right ((Commute.one_left B).sub_left hAB)))
  have hr00 := state_proj_re_nonneg φ (hA.mul hB hAB)
  have hr01 := state_proj_re_nonneg φ (hA.mul hB.one_sub ((Commute.one_right A).sub_right hAB))
  have hr10 := state_proj_re_nonneg φ (hA.one_sub.mul hB ((Commute.one_left B).sub_left hAB))
  have hr11 := state_proj_re_nonneg φ (hA.one_sub.mul hB.one_sub
    ((Commute.one_right (1 - A)).sub_right ((Commute.one_left B).sub_left hAB)))
  have hsum := sum_re_jointAtom hφ A B
  rw [isMaximallyCorrelated_iff, corrDelta_eq_balanced hφ, hp00, hp01, hp10, hp11]
  constructor
  · intro hEq
    have hre : (φ (A * B)).re * (φ ((1 - A) * (1 - B))).re -
        (φ (A * (1 - B))).re * (φ ((1 - A) * B)).re = 1 / 4 := by
      have := congrArg Complex.re hEq
      norm_num at this
      linarith
    have hcross : 0 ≤ ((φ (A * B)).re + (φ ((1 - A) * (1 - B))).re) *
        ((φ (A * (1 - B))).re + (φ ((1 - A) * B)).re) :=
      mul_nonneg (add_nonneg hr00 hr11) (add_nonneg hr01 hr10)
    have h1 : (φ (A * B)).re = 1 / 2 := by
      nlinarith [sq_nonneg ((φ (A * B)).re - (φ ((1 - A) * (1 - B))).re),
        sq_nonneg ((φ (A * (1 - B))).re + (φ ((1 - A) * B)).re), mul_nonneg hr01 hr10, hcross]
    have h2 : (φ ((1 - A) * (1 - B))).re = 1 / 2 := by
      nlinarith [sq_nonneg ((φ (A * B)).re - (φ ((1 - A) * (1 - B))).re),
        sq_nonneg ((φ (A * (1 - B))).re + (φ ((1 - A) * B)).re), mul_nonneg hr01 hr10, hcross]
    exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩
  · rintro ⟨h1, h2⟩
    have hr1 : (φ (A * B)).re = 1 / 2 := by
      have := congrArg Complex.re h1; norm_num at this; exact this
    have hr2 : (φ ((1 - A) * (1 - B))).re = 1 / 2 := by
      have := congrArg Complex.re h2; norm_num at this; exact this
    have hr01' : (φ (A * (1 - B))).re = 0 := by linarith
    have hr10' : (φ ((1 - A) * B)).re = 0 := by linarith
    rw [hr1, hr2, hr01', hr10']
    norm_num

/-- Characterization of maximal anticorrelation: `Δ_φ(A, B) = -1/4` iff
`φ(AB^\perp) = 1/2` and `φ(A^\perp B) = 1/2`. -/
theorem isMaximallyAnticorrelated_iff_atoms {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ) {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) :
    IsMaximallyAnticorrelated φ A B ↔
      φ (A * (1 - B)) = (1 / 2 : ℂ) ∧ φ ((1 - A) * B) = (1 / 2 : ℂ) := by
  have h := isMaximallyCorrelated_iff_atoms hφ hA hB.one_sub ((Commute.one_right A).sub_right hAB)
  rw [sub_sub_cancel] at h
  have hneg : corrDelta φ A (1 - B) = -corrDelta φ A B := by
    rw [corrDelta_apply, corrDelta_apply, mul_sub, mul_one, map_sub, map_sub,
      isQuantumState_iff.mp hφ]
    ring
  have hequiv : IsMaximallyAnticorrelated φ A B ↔ IsMaximallyCorrelated φ A (1 - B) := by
    rw [isMaximallyAnticorrelated_iff, isMaximallyCorrelated_iff, hneg]
    exact ⟨fun h1 ↦ by linear_combination -h1, fun h1 ↦ by linear_combination -h1⟩
  exact hequiv.trans h

/-- Equivalent diagonal-projection characterization of perfect correlation:
`φ(AB) = φ(A) = φ(B)` iff `φ(AB + A^\perp B^\perp) = 1`. -/
theorem isPerfectlyCorrelated_iff_sum_diag_eq_one {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ)
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) :
    IsPerfectlyCorrelated φ A B ↔ φ (A * B + (1 - A) * (1 - B)) = 1 := by
  rw [isPerfectlyCorrelated_iff_offDiag_eq_zero]
  have hφ1 : φ 1 = 1 := isQuantumState_iff.mp hφ
  have h1 : φ (A * B + (1 - A) * (1 - B)) + φ (A * (1 - B)) + φ ((1 - A) * B) = 1 := by
    have hsum := congrArg φ (sum_jointAtom A B)
    rw [map_sum, Fintype.sum_prod_type, hφ1] at hsum
    simp only [Fin.sum_univ_two, jointAtom_00, jointAtom_01, jointAtom_10, jointAtom_11] at hsum
    rw [map_add]
    linear_combination hsum
  have hge1 := state_proj_nonneg φ (hA.mul hB.one_sub ((Commute.one_right A).sub_right hAB))
  have hge2 := state_proj_nonneg φ (hA.one_sub.mul hB ((Commute.one_left B).sub_left hAB))
  constructor
  · rintro ⟨hz1, hz2⟩
    linear_combination h1 - hz1 - hz2
  · intro hdiag
    have h0 : φ (A * (1 - B)) + φ ((1 - A) * B) = 0 := by linear_combination h1 - hdiag
    refine ⟨le_antisymm ?_ hge1, le_antisymm ?_ hge2⟩
    · calc φ (A * (1 - B)) ≤ φ (A * (1 - B)) + φ ((1 - A) * B) := le_add_of_nonneg_right hge2
        _ = 0 := h0
    · calc φ ((1 - A) * B) ≤ φ (A * (1 - B)) + φ ((1 - A) * B) := le_add_of_nonneg_left hge1
        _ = 0 := h0

/-- Maximally correlated events are perfectly correlated. -/
theorem IsMaximallyCorrelated.isPerfectlyCorrelated {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ)
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B)
    (hmax : IsMaximallyCorrelated φ A B) : IsPerfectlyCorrelated φ A B := by
  rcases (isMaximallyCorrelated_iff_atoms hφ hA hB hAB).mp hmax with ⟨h00, h11⟩
  rw [isPerfectlyCorrelated_iff_sum_diag_eq_one hφ hA hB hAB, map_add, h00, h11]
  norm_num

end StarOrderedTheory

section VonNeumannSpecialization

/-- Every concrete von Neumann algebra `M : VonNeumannAlgebra H` inherits a `StarOrderedRing`
structure from the Loewner order on `H →L[ℂ] H`. -/
scoped instance instStarOrderedRingVonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    StarOrderedRing M where
  le_iff x y := by
    constructor
    · intro h
      have hd_mem : (y : H →L[ℂ] H) - (x : H →L[ℂ] H) ∈ M := sub_mem y.2 x.2
      have hd_nonneg : (0 : H →L[ℂ] H) ≤ (y : H →L[ℂ] H) - (x : H →L[ℂ] H) := sub_nonneg.mpr h
      have hd_sa : IsSelfAdjoint ((y : H →L[ℂ] H) - (x : H →L[ℂ] H)) :=
        IsSelfAdjoint.of_nonneg hd_nonneg
      let s₀ : H →L[ℂ] H := cfc Real.sqrt ((y : H →L[ℂ] H) - (x : H →L[ℂ] H))
      have hs₀_mem : s₀ ∈ M := VonNeumannAlgebra.cfc_mem Real.sqrt hd_mem
      have hs₀_sa : IsSelfAdjoint s₀ := cfc_predicate Real.sqrt _
      have hs₀_sq : s₀ * s₀ = (y : H →L[ℂ] H) - (x : H →L[ℂ] H) := by
        dsimp [s₀]
        rw [← cfc_mul Real.sqrt Real.sqrt _ Real.continuous_sqrt.continuousOn
          Real.continuous_sqrt.continuousOn]
        have hcongr : Set.EqOn (fun r : ℝ ↦ Real.sqrt r * Real.sqrt r) id
            (spectrum ℝ ((y : H →L[ℂ] H) - (x : H →L[ℂ] H))) :=
          fun r hr ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hd_nonneg hr)
        rw [cfc_congr hcongr, cfc_id ℝ _]
      let s : M := ⟨s₀, hs₀_mem⟩
      refine ⟨star s * s, AddSubmonoid.subset_closure ⟨s, rfl⟩, Subtype.ext ?_⟩
      change (y : H →L[ℂ] H) = (x : H →L[ℂ] H) + star s₀ * s₀
      rw [hs₀_sa.star_eq, hs₀_sq, add_sub_cancel]
    · rintro ⟨p, hp, rfl⟩
      change (x : H →L[ℂ] H) ≤ (x : H →L[ℂ] H) + (p : H →L[ℂ] H)
      rw [le_add_iff_nonneg_right]
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hs =>
        rcases hs with ⟨s, rfl⟩
        exact star_mul_self_nonneg (s : H →L[ℂ] H)
      | zero => exact le_rfl
      | add _ _ _ _ ha hb => exact add_nonneg ha hb

/-- Explicit specialization of `\label{lem:wcomm}` to any concrete von Neumann algebra
`M : VonNeumannAlgebra H`. -/
theorem weaklyCommuting_zero_sum_mul_eq_zero_vna {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) {K : Type*} [Fintype K]
    {φ : M →ₚ[ℂ] ℂ} {A B : M} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) {C : K → M} (hpart : IsPartition C)
    (hwcomm : IsWeaklyCommuting φ A B C) :
    let D := ∑ k with φ (C k) = 0, C k
    ∀ X ∈ jointAtomSet A B, φ (D * X) = 0 ∧ φ (X * D) = 0 :=
  weaklyCommuting_zero_sum_mul_eq_zero hA hB hAB hpart hwcomm

end VonNeumannSpecialization

end Papers.arxiv_2411_05468
