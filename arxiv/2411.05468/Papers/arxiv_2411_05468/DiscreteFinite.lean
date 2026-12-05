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

public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import Papers.arxiv_2411_05468.GeneralTheory

/-!
# Discrete Finite Common Cause Systems

This module formalizes Section 2.2 of Gábor Hofer-Szabó and Szilárd
Szalay, *Noncommuting common causes revisited* (`arXiv:2411.05468v1`):
* minimal projections and atomic partitions (`IsAtomicPartition`), rank-one vector projections
  `projVec γ = |γ⟩⟨γ|`, and their equivalence with minimal projections on `H →L[ℂ] H`;
* density operators (`IsDensityOperator`), trace states (`densityState`), pure states (`pureState`),
  and the trace specializations `\label{eq:dxdDelta}`, and
  `\label{eq:dxdscreen}`;
* commutativity of rank-one projections with events (`commute_projVec_iff`), the sharp repair of
  Proposition 2, and Corollary 3;
* Lemma 4, Lemma 5, and Corollary 6.

## Main declarations

* `Papers.arxiv_2411_05468.IsAtomicPartition`,
  `Papers.arxiv_2411_05468.isCCS_of_weaklyCommuting_isAtomicPartition`,
  `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_of_commuting_isAtomicPartition`,
  `Papers.arxiv_2411_05468.isStronglyTrivialCCS_of_comm_isAtomicPartition`.
* `Papers.arxiv_2411_05468.projVec`, `Papers.arxiv_2411_05468.IsDensityOperator`,
  `Papers.arxiv_2411_05468.densityState`, `Papers.arxiv_2411_05468.pureState`.
* `Papers.arxiv_2411_05468.commute_projVec_iff`,
  `Papers.arxiv_2411_05468.isCCS_of_weaklyCommuting_projVec`,
  `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_of_commuting_projVec`.
* `Papers.arxiv_2411_05468.condProb_pureState`,
  `Papers.arxiv_2411_05468.condProb_atomic_densityState`,
  `Papers.arxiv_2411_05468.isCCS_pureState_iff_original`,
  `Papers.arxiv_2411_05468.isCCS_pureState_iff_balanced`,
  `Papers.arxiv_2411_05468.isCCS_atomic_densityState_iff_original`,
  `Papers.arxiv_2411_05468.isCCS_atomic_densityState_iff_balanced`,
  `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_projVec_iff`,
  `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_projVec_iff_balanced`,
  `Papers.arxiv_2411_05468.orthonormal_of_isAtomicPartition_projVec`,
  `Papers.arxiv_2411_05468.isCCS_and_not_isWeaklyTrivialCCS_of_zero_prob_failure`,
  `Papers.arxiv_2411_05468.diagBasisStarAlgHom`,
  `Papers.arxiv_2411_05468.diagBasisVonNeumannAlgebra`,
  `Papers.arxiv_2411_05468.isMulCommutative_diagBasisVonNeumannAlgebra`,
  `Papers.arxiv_2411_05468.diagBasisAtomicPartition`,
  `Papers.arxiv_2411_05468.isAtomicPartition_diagBasisAtomicPartition`,
  `Papers.arxiv_2411_05468.isStronglyTrivialCCS_diagBasisAtomicPartition`.

## Source correspondence

* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{sec:prob.dxd}`.

## Formalization notes

* `\label{prop:commatomicCCSwtriv}` (Proposition 2, p. 5, lines 446–452) and its parenthetical
  recall in `\label{cor:atomicCCSwtriv}` (line 589) state that any *weakly commuting*
  (`\eqref{eq:wcommutCCS}`, state-dependent) atomic partition `{C_k = |γ_k⟩⟨γ_k|}_k` is a *weakly
  trivial* (state-independent) atomic CCS. Weak commutativity wrt a fixed state `ρ` implies that
  `{C_k}_k` is an atomic (and deterministic) CCS in state `ρ`
  (`isCCS_of_weaklyCommuting_projVec`), whereas state-independent weak triviality holds under
  full commutativity `\eqref{eq:commutCCS}` (`isWeaklyTrivialCCS_of_commuting_projVec`); the
  two-qubit counterexample is proved in `TrivialityExamples.lean`.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2411_05468

section AbstractAtomicPartitions

variable {N : Type*} [CStarAlgebra N]

/-- A finite partition `C : K → N` is *atomic* if each `C k` is a minimal projection in `N`
(`StarProjection.IsMinimalProjection (C k)`). -/
def IsAtomicPartition {K : Type*} [Fintype K] (C : K → N) : Prop :=
  IsPartition C ∧ ∀ k, StarProjection.IsMinimalProjection (C k)

lemma isAtomicPartition_def {K : Type*} [Fintype K] (C : K → N) :
    IsAtomicPartition C = (IsPartition C ∧ ∀ k, StarProjection.IsMinimalProjection (C k)) := by rfl

@[simp, grind =]
lemma isAtomicPartition_iff {K : Type*} [Fintype K] {C : K → N} :
    IsAtomicPartition C ↔ IsPartition C ∧ ∀ k, StarProjection.IsMinimalProjection (C k) := by rfl

/-- If a minimal projection `c` commutes with a projection `A`, then `c * A * c` equals `0` or
`c`. -/
theorem minimalProjection_corner_eq_zero_or_self {A c : N} (hA : IsStarProjection A)
    (hc : StarProjection.IsMinimalProjection c) (hAc : Commute A c) :
    c * A * c = 0 ∨ c * A * c = c := by
  have hproj : IsStarProjection (c * A * c) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      calc (c * A * c) * (c * A * c)
          = c * A * ((c * c) * (A * c)) := by simp only [mul_assoc]
        _ = c * A * (c * (A * c)) := by rw [hc.isStarProjection.isIdempotentElem.eq]
        _ = c * ((A * c) * (A * c)) := by simp only [mul_assoc]
        _ = c * ((c * A) * (A * c)) := by rw [hAc.eq]
        _ = (c * c) * ((A * A) * c) := by simp only [mul_assoc]
        _ = c * A * c := by
            rw [hc.isStarProjection.isIdempotentElem.eq, hA.isIdempotentElem.eq, mul_assoc]
    · rw [IsSelfAdjoint, star_mul, star_mul, hc.isStarProjection.isSelfAdjoint.star_eq,
        hA.isSelfAdjoint.star_eq, mul_assoc]
  exact hc.corner_eq_zero_or_eq_of_isStarProjection hproj

end AbstractAtomicPartitions

section OrderedAtomicPartitions

variable {N : Type*} [CStarAlgebra N] [PartialOrder N]

/-- Repaired Proposition 2(a): any atomic partition `C` weakly
commuting with projections `A, B` wrt `φ` is both a CCS and a deterministic CCS in `φ`. -/
theorem isCCS_of_weaklyCommuting_isAtomicPartition {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ}
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) {C : K → N}
    (hatom : IsAtomicPartition C) (hwcomm : IsWeaklyCommuting φ A B C) :
    IsCCS φ A B C ∧ IsDeterministicCCS φ A B C := by
  rcases isAtomicPartition_iff.mp hatom with ⟨hpart, hmin⟩
  have hdet_and_scr : ∀ k, φ (C k) ≠ 0 →
      (condProb φ (C k) (A * B) = condProb φ (C k) A * condProb φ (C k) B) ∧
        ((condProb φ (C k) A = 0 ∨ condProb φ (C k) A = 1) ∧
          (condProb φ (C k) B = 0 ∨ condProb φ (C k) B = 1)) := by
    intro k hφk
    rcases isWeaklyCommuting_iff.mp hwcomm k hφk with ⟨hAc, hBc⟩
    have hcA := minimalProjection_corner_eq_zero_or_self hA (hmin k) hAc
    have hcB := minimalProjection_corner_eq_zero_or_self hB (hmin k) hBc
    have hc_idem : C k * C k = C k := (hmin k).isStarProjection.isIdempotentElem.eq
    have hcAB : C k * (A * B) * C k = (C k * A * C k) * (C k * B * C k) := by
      symm
      calc (C k * A * C k) * (C k * B * C k)
          = C k * A * (C k * C k) * B * C k := by simp only [mul_assoc]
        _ = C k * (A * C k) * B * C k := by rw [hc_idem, mul_assoc (C k) A (C k)]
        _ = C k * (C k * A) * B * C k := by rw [hAc.eq]
        _ = (C k * C k) * (A * B) * C k := by simp only [mul_assoc]
        _ = C k * (A * B) * C k := by rw [hc_idem]
    rcases hcA with hA0 | hA1 <;> rcases hcB with hB0 | hB1
    · simp [condProb_apply, hcAB, hA0, hB0]
    · simp [condProb_apply, hcAB, hA0, hB1, div_self hφk]
    · simp [condProb_apply, hcAB, hA1, hB0, div_self hφk]
    · have hcAB1 : C k * (A * B) * C k = C k := by rw [hcAB, hA1, hB1, hc_idem]
      simp [condProb_apply, hcAB1, hA1, hB1, div_self hφk]
  exact ⟨isCCS_iff.mpr ⟨hpart, fun k hk ↦ (hdet_and_scr k hk).1⟩,
    isDeterministicCCS_iff.mpr fun k hk ↦ (hdet_and_scr k hk).2⟩

/-- Repaired Proposition 2(b): any atomic partition `C`
commuting with projections `A, B` is a weakly trivial CCS of `A` and
`B`. -/
theorem isWeaklyTrivialCCS_of_commuting_isAtomicPartition {K : Type*} [Fintype K] {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) {C : K → N}
    (hatom : IsAtomicPartition C) (hcomm : IsCommutingPartition A B C) :
    IsWeaklyTrivialCCS A B C := by
  rw [isWeaklyTrivialCCS_iff]
  refine ⟨(isAtomicPartition_iff.mp hatom).1, fun φ _ ↦ ?_⟩
  exact (isCCS_of_weaklyCommuting_isAtomicPartition hA hB hatom (hcomm.isWeaklyCommuting φ)).1

/-- Corollary 3: in any commutative $C^*$-algebra (or
commutative concrete von Neumann algebra `M : VonNeumannAlgebra H` with `[IsMulCommutative M]`),
every atomic partition is a strongly trivial CCS. -/
theorem isStronglyTrivialCCS_of_comm_isAtomicPartition [IsMulCommutative N] {K : Type*} [Fintype K]
    {C : K → N} (hatom : IsAtomicPartition C) : IsStronglyTrivialCCS C := by
  rw [isStronglyTrivialCCS_iff]
  refine ⟨(isAtomicPartition_iff.mp hatom).1, fun A B hA hB _ φ _ ↦ ?_⟩
  have hcomm : IsCommutingPartition A B C :=
    isCommutingPartition_iff.mpr fun k ↦
      ⟨show Commute A (C k) from mul_comm' A (C k), show Commute B (C k) from mul_comm' B (C k)⟩
  exact (isCCS_of_weaklyCommuting_isAtomicPartition hA hB hatom (hcomm.isWeaklyCommuting φ)).1

end OrderedAtomicPartitions

section RankOneProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-one operator `|γ⟩⟨γ| = InnerProductSpace.rankOne ℂ γ γ` associated with `γ : H`. -/
noncomputable def projVec (γ : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ γ γ

lemma projVec_def (γ : H) : projVec γ = InnerProductSpace.rankOne ℂ γ γ := by rfl

@[simp, grind =]
lemma projVec_apply (γ x : H) : projVec γ x = ⟪γ, x⟫_ℂ • γ := by
  rw [projVec_def, InnerProductSpace.rankOne_apply]

/-- Product rule `|γ₁⟩⟨γ₁| |γ₂⟩⟨γ₂| = ⟨γ₁ | γ₂⟩ |γ₁⟩⟨γ₂|`. -/
theorem projVec_mul_projVec (γ₁ γ₂ : H) :
    projVec γ₁ * projVec γ₂ = ⟪γ₁, γ₂⟫_ℂ • InnerProductSpace.rankOne ℂ γ₁ γ₂ :=
  InnerProductSpace.rankOne_comp_rankOne γ₁ γ₁ γ₂ γ₂

/-- Corner identity `|γ⟩⟨γ| X |γ⟩⟨γ| = ⟨γ | X γ⟩ |γ⟩⟨γ|`. -/
theorem projVec_mul_mul_projVec (γ : H) (X : H →L[ℂ] H) :
    projVec γ * X * projVec γ = ⟪γ, X γ⟫_ℂ • projVec γ := by
  ext z
  change projVec γ (X (projVec γ z)) = (⟪γ, X γ⟫_ℂ • projVec γ) z
  nth_rw 2 [projVec_apply]
  rw [map_smul, projVec_apply, inner_smul_right, smul_apply, projVec_apply, mul_smul, smul_comm]

/-- Positivity `0 ≤ projVec γ` in the Loewner order. -/
theorem projVec_nonneg (γ : H) : 0 ≤ projVec γ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self γ)

/-- `projVec γ ≠ 0` iff `γ ≠ 0`. -/
@[simp]
theorem projVec_ne_zero_iff {γ : H} : projVec γ ≠ 0 ↔ γ ≠ 0 := by
  rw [projVec_def, ne_eq, InnerProductSpace.rankOne_eq_zero, or_self]

/-- An operator `ρ : H →L[ℂ] H` is a *density operator* (`\label{eq:dxdphi}`, L397–398) if `0 ≤ ρ`
and `Tr(ρ) = 1`. -/
def IsDensityOperator (ρ : H →L[ℂ] H) : Prop :=
  0 ≤ ρ ∧ ρ.toLinearMap.trace ℂ H = 1

lemma isDensityOperator_def (ρ : H →L[ℂ] H) :
    IsDensityOperator ρ = (0 ≤ ρ ∧ ρ.toLinearMap.trace ℂ H = 1) := by rfl

@[simp, grind =]
lemma isDensityOperator_iff {ρ : H →L[ℂ] H} :
    IsDensityOperator ρ ↔ 0 ≤ ρ ∧ ρ.toLinearMap.trace ℂ H = 1 := by rfl

/-- Positivity `0 ≤ ρ` of a density operator `ρ`. -/
theorem IsDensityOperator.nonneg {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) : 0 ≤ ρ :=
  (isDensityOperator_iff.mp hρ).1

/-- Trace normalization `Tr(ρ) = 1` of a density operator `ρ`. -/
theorem IsDensityOperator.trace_eq_one {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    ρ.toLinearMap.trace ℂ H = 1 :=
  (isDensityOperator_iff.mp hρ).2

end RankOneProjections

section CompleteRankOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Self-adjointness of `projVec γ`. -/
theorem isSelfAdjoint_projVec (γ : H) : IsSelfAdjoint (projVec γ) :=
  (InnerProductSpace.isPositive_rankOne_self γ).isSelfAdjoint

/-- For any unit vector `‖γ‖ = 1`, `projVec γ` is a self-adjoint projection. -/
theorem isStarProjection_projVec {γ : H} (hγ : ‖γ‖ = 1) :
    IsStarProjection (projVec γ) :=
  ⟨InnerProductSpace.isIdempotentElem_rankOne_self hγ, isSelfAdjoint_projVec γ⟩

/-- Every rank-one projection `projVec γ` (`‖γ‖ = 1`) is a minimal projection on `H →L[ℂ] H`. -/
theorem isMinimalProjection_projVec {γ : H} (hγ : ‖γ‖ = 1) :
    StarProjection.IsMinimalProjection (projVec γ) := by
  have hne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  rw [StarProjection.isMinimalProjection_iff]
  refine ⟨projVec_ne_zero_iff.mpr hne, isStarProjection_projVec hγ, fun q hq hqp ↦ ?_⟩
  have hqp' : q * projVec γ = q := StarProjection.projLe_iff.mp hqp
  have hqp'' : projVec γ * q = q :=
    (StarProjection.projLe_iff_mul_eq_right hq (isStarProjection_projVec hγ)).mp hqp
  have hcorner : q = ⟪γ, q γ⟫_ℂ • projVec γ := by
    calc q = projVec γ * q * projVec γ := by rw [hqp'', hqp']
      _ = ⟪γ, q γ⟫_ℂ • projVec γ := projVec_mul_mul_projVec γ q
  have hidem : (⟪γ, q γ⟫_ℂ * ⟪γ, q γ⟫_ℂ) • projVec γ = ⟪γ, q γ⟫_ℂ • projVec γ := by
    calc (⟪γ, q γ⟫_ℂ * ⟪γ, q γ⟫_ℂ) • projVec γ
        = (⟪γ, q γ⟫_ℂ • projVec γ) * (⟪γ, q γ⟫_ℂ • projVec γ) := by
            rw [smul_mul_smul_comm, (isStarProjection_projVec hγ).isIdempotentElem.eq]
      _ = q * q := by rw [← hcorner]
      _ = q := hq.isIdempotentElem.eq
      _ = ⟪γ, q γ⟫_ℂ • projVec γ := hcorner
  have hsc : ⟪γ, q γ⟫_ℂ * ⟪γ, q γ⟫_ℂ = ⟪γ, q γ⟫_ℂ :=
    smul_left_injective ℂ (projVec_ne_zero_iff.mpr hne) hidem
  have hsub : ⟪γ, q γ⟫_ℂ * (⟪γ, q γ⟫_ℂ - 1) = 0 := by linear_combination hsc
  rcases mul_eq_zero.mp hsub with hz | h1
  · exact .inl (by rw [hcorner, hz, zero_smul])
  · exact .inr (by rw [hcorner, sub_eq_zero.mp h1, one_smul])

/-- Conversely, every minimal projection on `H →L[ℂ] H` has the form `projVec γ` for a unit vector
`γ : H`. -/
theorem isMinimalProjection_iff_exists_projVec {P : H →L[ℂ] H} :
    StarProjection.IsMinimalProjection P ↔ ∃ γ : H, ‖γ‖ = 1 ∧ P = projVec γ := by
  constructor
  · intro hP
    have hex : ∃ x : H, P x ≠ 0 := by
      by_contra! hall
      exact hP.ne_zero (ContinuousLinearMap.ext hall)
    rcases hex with ⟨x, hx⟩
    let γ : H := (‖P x‖⁻¹ : ℂ) • P x
    have hnorm : ‖γ‖ = 1 := by
      simp [γ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hPγ : P γ = γ := by
      dsimp [γ]
      rw [map_smul]
      congr 1
      exact ContinuousLinearMap.ext_iff.mp hP.isStarProjection.isIdempotentElem.eq x
    have hle : StarProjection.ProjLe (projVec γ) P := by
      rw [StarProjection.projLe_iff]
      ext z
      have hPz : ⟪γ, P z⟫_ℂ = ⟪γ, z⟫_ℂ := by
        calc ⟪γ, P z⟫_ℂ = ⟪P.adjoint γ, z⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left P z γ).symm
          _ = ⟪P γ, z⟫_ℂ := by
                rw [← ContinuousLinearMap.star_eq_adjoint,
                  hP.isStarProjection.isSelfAdjoint.star_eq]
          _ = ⟪γ, z⟫_ℂ := by rw [hPγ]
      change projVec γ (P z) = projVec γ z
      rw [projVec_apply, projVec_apply, hPz]
    have hne : projVec γ ≠ 0 := projVec_ne_zero_iff.mpr (fun h0 ↦ by simp [h0] at hnorm)
    rcases hP.eq_zero_or_eq_of_projLe (isStarProjection_projVec hnorm) hle with h0 | heq
    · exact absurd h0 hne
    · exact ⟨γ, hnorm, heq.symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact isMinimalProjection_projVec hγ

/-- Commutativity characterization (`\label{prop:commatomicCCSwtriv}`, proof L454–461): for a
projection `A` and unit vector `γ`, `[A, |γ⟩⟨γ|] = 0` iff `A γ = γ` or `A γ = 0`. -/
theorem commute_projVec_iff {A : H →L[ℂ] H} (hA : IsStarProjection A) {γ : H} (hγ : ‖γ‖ = 1) :
    Commute A (projVec γ) ↔ A γ = γ ∨ A γ = 0 := by
  have hinner_self : ⟪γ, γ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hγ]
    norm_num
  constructor
  · intro hcomm
    have hAγ : A γ = ⟪γ, A γ⟫_ℂ • γ := by
      have happ : A (projVec γ γ) = projVec γ (A γ) :=
        ContinuousLinearMap.ext_iff.mp hcomm.eq γ
      rwa [projVec_apply, hinner_self, one_smul, projVec_apply] at happ
    have hA2 : A (A γ) = A γ :=
      ContinuousLinearMap.ext_iff.mp hA.isIdempotentElem.eq γ
    have hsq : (⟪γ, A γ⟫_ℂ * ⟪γ, A γ⟫_ℂ) • γ = ⟪γ, A γ⟫_ℂ • γ := by
      calc (⟪γ, A γ⟫_ℂ * ⟪γ, A γ⟫_ℂ) • γ
          = ⟪γ, A γ⟫_ℂ • (⟪γ, A γ⟫_ℂ • γ) := mul_smul _ _ _
        _ = ⟪γ, A γ⟫_ℂ • A γ := by rw [← hAγ]
        _ = A (⟪γ, A γ⟫_ℂ • γ) := (map_smul A _ _).symm
        _ = A (A γ) := by rw [← hAγ]
        _ = ⟪γ, A γ⟫_ℂ • γ := hA2.trans hAγ
    have hne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
    have hsc : ⟪γ, A γ⟫_ℂ * ⟪γ, A γ⟫_ℂ = ⟪γ, A γ⟫_ℂ := smul_left_injective ℂ hne hsq
    have hsub : ⟪γ, A γ⟫_ℂ * (⟪γ, A γ⟫_ℂ - 1) = 0 := by linear_combination hsc
    rcases mul_eq_zero.mp hsub with hz | h1
    · exact .inr (by rw [hAγ, hz, zero_smul])
    · exact .inl (by rw [hAγ, sub_eq_zero.mp h1, one_smul])
  · rintro (h1 | h0)
    · rw [commute_iff_eq]
      ext z
      have hAz : ⟪γ, A z⟫_ℂ = ⟪γ, z⟫_ℂ := by
        calc ⟪γ, A z⟫_ℂ = ⟪A.adjoint γ, z⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left A z γ).symm
          _ = ⟪A γ, z⟫_ℂ := by
                rw [← ContinuousLinearMap.star_eq_adjoint, hA.isSelfAdjoint.star_eq]
          _ = ⟪γ, z⟫_ℂ := by rw [h1]
      change A (projVec γ z) = projVec γ (A z)
      rw [projVec_apply, map_smul, h1, projVec_apply, hAz]
    · rw [commute_iff_eq]
      ext z
      have hAz : ⟪γ, A z⟫_ℂ = 0 := by
        calc ⟪γ, A z⟫_ℂ = ⟪A.adjoint γ, z⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left A z γ).symm
          _ = ⟪A γ, z⟫_ℂ := by
                rw [← ContinuousLinearMap.star_eq_adjoint, hA.isSelfAdjoint.star_eq]
          _ = 0 := by simp [h0]
      change A (projVec γ z) = projVec γ (A z)
      rw [projVec_apply, map_smul, h0, smul_zero, projVec_apply, hAz, zero_smul]

/-- Conditional probability on any rank-one projection `projVec γ` equals `⟨γ | X | γ⟩` in *every*
functional `φ` assigning nonzero probability `φ (projVec γ) ≠ 0`. -/
theorem condProb_projVec (φ : (H →L[ℂ] H) →ₚ[ℂ] ℂ) (γ : H) (X : H →L[ℂ] H)
    (hφ : φ (projVec γ) ≠ 0) : condProb φ (projVec γ) X = ⟪γ, X γ⟫_ℂ := by
  rw [condProb_apply, projVec_mul_mul_projVec, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hφ]

/-- Any orthonormal basis `b : OrthonormalBasis K ℂ H` defines an atomic partition
`fun k ↦ projVec (b k)`. -/
theorem isAtomicPartition_orthonormalBasis {K : Type*} [Fintype K] (b : OrthonormalBasis K ℂ H) :
    IsAtomicPartition (fun k ↦ projVec (b k)) := by
  have hsum : ∑ k, projVec (b k) = 1 := by
    ext x
    simp [projVec_apply, OrthonormalBasis.sum_repr' b x]
  refine isAtomicPartition_iff.mpr ⟨?_, fun k ↦ isMinimalProjection_projVec (b.orthonormal.1 k)⟩
  exact isPartition_of_sum_eq_one (fun k ↦ isStarProjection_projVec (b.orthonormal.1 k)) hsum

/-- Any family of unit vectors `γ : K → H` whose rank-one projections sum to `1` defines an atomic
partition `fun k ↦ projVec (γ k)`. -/
theorem isAtomicPartition_projVec_of_sum_eq_one {K : Type*} [Fintype K] {γ : K → H}
    (hnorm : ∀ k, ‖γ k‖ = 1) (hsum : ∑ k, projVec (γ k) = 1) :
    IsAtomicPartition (fun k ↦ projVec (γ k)) :=
  isAtomicPartition_iff.mpr
    ⟨isPartition_of_sum_eq_one (fun k ↦ isStarProjection_projVec (hnorm k)) hsum,
      fun k ↦ isMinimalProjection_projVec (hnorm k)⟩

/-- Conversely, any family of unit vectors `γ : K → H` whose rank-one projections form a
partition of unity (`L384–385`) is orthonormal. -/
theorem orthonormal_of_isAtomicPartition_projVec {K : Type*} [Fintype K] {γ : K → H}
    (hnorm : ∀ k, ‖γ k‖ = 1) (hpart : IsPartition (fun k ↦ projVec (γ k))) :
    Orthonormal ℂ γ := by
  refine ⟨hnorm, fun j k hjk ↦ ?_⟩
  have hmul : projVec (γ j) * projVec (γ k) = 0 := (isPartition_iff.mp hpart).2.1 hjk
  rw [projVec_mul_projVec] at hmul
  have hne : InnerProductSpace.rankOne ℂ (γ j) (γ k) ≠ 0 := by
    rw [ne_eq, InnerProductSpace.rankOne_eq_zero]
    rintro (hj | hk)
    · have h := hnorm j; simp [hj] at h
    · have h := hnorm k; simp [hk] at h
  exact (smul_eq_zero.mp hmul).resolve_right hne

/-- Unital `⋆`-algebra homomorphism embedding `K → ℂ` as the algebra of operators diagonal in
an orthonormal basis `b : OrthonormalBasis K ℂ H` (`L386–390`). -/
noncomputable def diagBasisStarAlgHom {K : Type*} [Fintype K]
    (b : OrthonormalBasis K ℂ H) : (K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun d := ∑ k, d k • projVec (b k)
  map_one' := by
    ext x
    simp [projVec_apply, OrthonormalBasis.sum_repr' b x]
  map_mul' d₁ d₂ := by
    simp only [Pi.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [smul_mul_smul_comm,
        (isStarProjection_projVec (b.orthonormal.1 j)).isIdempotentElem.eq]
    · intro k _ hkj
      rw [smul_mul_smul_comm, projVec_mul_projVec, b.inner_eq_zero hkj.symm, zero_smul, smul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  map_zero' := by simp
  map_add' d₁ d₂ := by simp [add_smul, Finset.sum_add_distrib]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← Finset.smul_sum]
    congr 1
    ext x
    simp [projVec_apply, OrthonormalBasis.sum_repr' b x]
  map_star' d := by
    simp only [Pi.star_apply, star_sum, star_smul, (isSelfAdjoint_projVec (b _)).star_eq]

@[simp]
lemma diagBasisStarAlgHom_apply {K : Type*} [Fintype K] (b : OrthonormalBasis K ℂ H)
    (d : K → ℂ) : diagBasisStarAlgHom b d = ∑ k, d k • projVec (b k) := by rfl

/-- Repaired Proposition 2(b) on discrete finite systems: an
atomic partition `fun k ↦ projVec (γ k)` commuting with `A` and `B` is a
weakly trivial CCS of `A` and `B`. -/
theorem isWeaklyTrivialCCS_of_commuting_projVec {K : Type*} [Fintype K] {A B : H →L[ℂ] H}
    (hA : IsStarProjection A) (hB : IsStarProjection B) {γ : K → H}
    (hatom : IsAtomicPartition (fun k ↦ projVec (γ k)))
    (hcomm : IsCommutingPartition A B (fun k ↦ projVec (γ k))) :
    IsWeaklyTrivialCCS A B (fun k ↦ projVec (γ k)) :=
  isWeaklyTrivialCCS_of_commuting_isAtomicPartition hA hB hatom hcomm

end CompleteRankOne

section FiniteDimensionalTraces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Trace of `T * |α⟩⟨β|` equals `⟨β | T α⟩`. -/
theorem trace_mul_rankOne (T : H →L[ℂ] H) (α β : H) :
    (T * InnerProductSpace.rankOne ℂ α β).toLinearMap.trace ℂ H = ⟪β, T α⟫_ℂ := by
  change (T ∘L InnerProductSpace.rankOne ℂ α β).toLinearMap.trace ℂ H = ⟪β, T α⟫_ℂ
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.trace_rankOne]

/-- Trace of `projVec γ * T` equals `⟨γ | T γ⟩`. -/
theorem trace_projVec_mul (γ : H) (T : H →L[ℂ] H) :
    (projVec γ * T).toLinearMap.trace ℂ H = ⟪γ, T γ⟫_ℂ := by
  rw [show (projVec γ * T).toLinearMap = (projVec γ).toLinearMap * T.toLinearMap from rfl,
    LinearMap.trace_mul_comm]
  exact trace_mul_rankOne T γ γ

/-- Trace of `T * projVec γ` equals `⟨γ | T γ⟩`. -/
theorem trace_mul_projVec (T : H →L[ℂ] H) (γ : H) :
    (T * projVec γ).toLinearMap.trace ℂ H = ⟪γ, T γ⟫_ℂ :=
  trace_mul_rankOne T γ γ

private theorem trace_mul_nonneg {ρ X : H →L[ℂ] H} (hρ : 0 ≤ ρ) (hX : 0 ≤ X) :
    0 ≤ (ρ * X).toLinearMap.trace ℂ H := by
  have hρ_pos : ρ.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hρ
  have hX_pos : X.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hX
  rcases ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hρ_pos with ⟨m, u, rfl⟩
  have hlin : ((∑ i : Fin m, InnerProductSpace.rankOne ℂ (u i) (u i)) * X).toLinearMap =
      ∑ i : Fin m, (projVec (u i) * X).toLinearMap := by
    rw [Finset.sum_mul]
    ext z
    simp [projVec_def]
  rw [hlin, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [trace_projVec_mul]
  exact hX_pos.toLinearMap.inner_nonneg_right (u i)

/-- Positive linear functional `X ↦ Tr(ρ X)` induced by a positive operator
`0 ≤ ρ`. -/
noncomputable def densityState (ρ : H →L[ℂ] H) (hρ : 0 ≤ ρ) : (H →L[ℂ] H) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun X ↦ (ρ * X).toLinearMap.trace ℂ H
      map_add' := fun X Y ↦ by
        rw [mul_add]
        exact map_add (LinearMap.trace ℂ H) (ρ * X).toLinearMap (ρ * Y).toLinearMap
      map_smul' := fun c X ↦ by
        rw [mul_smul_comm]
        exact map_smul (LinearMap.trace ℂ H) c (ρ * X).toLinearMap }
    (fun _ hX ↦ trace_mul_nonneg hρ hX)

lemma densityState_def (ρ : H →L[ℂ] H) (hρ : 0 ≤ ρ) (X : H →L[ℂ] H) :
    densityState ρ hρ X = (ρ * X).toLinearMap.trace ℂ H := by rfl

@[simp, grind =]
lemma densityState_apply (ρ : H →L[ℂ] H) (hρ : 0 ≤ ρ) (X : H →L[ℂ] H) :
    densityState ρ hρ X = (ρ * X).toLinearMap.trace ℂ H := by rfl

/-- Evaluation of `densityState ρ` on a rank-one projection `projVec γ` equals `⟨γ | ρ γ⟩`. -/
theorem densityState_projVec (ρ : H →L[ℂ] H) (hρ : 0 ≤ ρ) (γ : H) :
    densityState ρ hρ (projVec γ) = ⟪γ, ρ γ⟫_ℂ := by
  rw [densityState_apply, trace_mul_projVec]

/-- Pure-state functional `X ↦ Tr(|ψ⟩⟨ψ| X) = ⟨ψ | X ψ⟩` associated with `ψ : H`. -/
noncomputable def pureState (ψ : H) : (H →L[ℂ] H) →ₚ[ℂ] ℂ :=
  densityState (projVec ψ) (projVec_nonneg ψ)

lemma pureState_def (ψ : H) : pureState ψ = densityState (projVec ψ) (projVec_nonneg ψ) := by rfl

@[simp, grind =]
theorem pureState_apply (ψ : H) (X : H →L[ℂ] H) : pureState ψ X = ⟪ψ, X ψ⟫_ℂ := by
  rw [pureState_def, densityState_apply, trace_projVec_mul]

/-- For a unit vector `‖ψ‖ = 1`, `projVec ψ` is a density operator. -/
theorem isDensityOperator_projVec {ψ : H} (hψ : ‖ψ‖ = 1) : IsDensityOperator (projVec ψ) := by
  rw [isDensityOperator_iff, projVec_def, InnerProductSpace.trace_rankOne,
    inner_self_eq_norm_sq_to_K, hψ]
  exact ⟨projVec_nonneg ψ, by norm_num⟩

/-- Trace of `|α⟩⟨β| * T` equals `⟨β | T α⟩`. -/
theorem trace_rankOne_mul (α β : H) (T : H →L[ℂ] H) :
    (InnerProductSpace.rankOne ℂ α β * T).toLinearMap.trace ℂ H = ⟪β, T α⟫_ℂ := by
  rw [show (InnerProductSpace.rankOne ℂ α β * T).toLinearMap =
      (InnerProductSpace.rankOne ℂ α β).toLinearMap * T.toLinearMap from rfl,
    LinearMap.trace_mul_comm]
  exact trace_mul_rankOne T α β

end FiniteDimensionalTraces

section FiniteDimensionalStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Every density operator induces a normalized quantum state (`IsQuantumState`). -/
theorem isQuantumState_densityState {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    IsQuantumState (densityState ρ hρ.nonneg) := by
  rw [isQuantumState_iff, densityState_apply, mul_one, hρ.trace_eq_one]

/-- For a unit vector `‖ψ‖ = 1`, `pureState ψ` is a normalized quantum state. -/
theorem isQuantumState_pureState {ψ : H} (hψ : ‖ψ‖ = 1) : IsQuantumState (pureState ψ) :=
  isQuantumState_densityState (isDensityOperator_projVec hψ)

/-- Repaired Proposition 2(a) on discrete finite systems: an
atomic partition `fun k ↦ projVec (γ k)` weakly commuting wrt `densityState ρ hρ` is an atomic
(and deterministic) CCS of `A` and `B` in state `ρ`. -/
theorem isCCS_of_weaklyCommuting_projVec {K : Type*} [Fintype K] {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ)
    (hA : IsStarProjection A) (hB : IsStarProjection B) {γ : K → H}
    (hatom : IsAtomicPartition (fun k ↦ projVec (γ k)))
    (hwcomm : IsWeaklyCommuting (densityState ρ hρ) A B (fun k ↦ projVec (γ k))) :
    IsCCS (densityState ρ hρ) A B (fun k ↦ projVec (γ k)) ∧
      IsDeterministicCCS (densityState ρ hρ) A B (fun k ↦ projVec (γ k)) :=
  isCCS_of_weaklyCommuting_isAtomicPartition hA hB hatom hwcomm

/-- Identity `‖C_k ψ‖² = ⟨ψ | C_k ψ⟩` (`L515–516`) for any projection `C_k` and vector `ψ`. -/
theorem pureState_proj_eq_norm_sq {c : H →L[ℂ] H} (hc : IsStarProjection c) (ψ : H) :
    pureState ψ c = (‖c ψ‖ ^ 2 : ℂ) := by
  rw [pureState_apply]
  have hidem : c (c ψ) = c ψ := ContinuousLinearMap.ext_iff.mp hc.isIdempotentElem.eq ψ
  calc ⟪ψ, c ψ⟫_ℂ = ⟪ψ, c (c ψ)⟫_ℂ := by nth_rw 1 [← hidem]
    _ = ⟪c.adjoint ψ, c ψ⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left c (c ψ) ψ).symm
    _ = ⟪c ψ, c ψ⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hc.isSelfAdjoint.star_eq]
    _ = (‖c ψ‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K (c ψ)

/-- Lemma 4, part 1: for a partition `C`
and pure state `ρ = |ψ⟩⟨ψ|`, with `ψ_k = C_k ψ`, one has
`φ(X | C_k) = ⟨ψ_k | X | ψ_k⟩ / ‖ψ_k‖²` for every operator `X`. -/
theorem condProb_pureState {K : Type*} [Fintype K] {C : K → H →L[ℂ] H} (hC : IsPartition C)
    (ψ : H) (k : K) (X : H →L[ℂ] H) :
    condProb (pureState ψ) (C k) X = ⟪C k ψ, X (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ) := by
  have hc : IsStarProjection (C k) := (isPartition_iff.mp hC).1 k
  rw [condProb_apply, pureState_proj_eq_norm_sq hc ψ, pureState_apply]
  congr 1
  calc ⟪ψ, (C k * X * C k) ψ⟫_ℂ
      = ⟪ψ, C k (X (C k ψ))⟫_ℂ := by rfl
    _ = ⟪(C k).adjoint ψ, X (C k ψ)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left (C k) (X (C k ψ)) ψ).symm
    _ = ⟪C k ψ, X (C k ψ)⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hc.isSelfAdjoint.star_eq]

/-- Lemma 4, part 2: for an atomic
partition `{C_k = |γ_k⟩⟨γ_k|}_k` and general density operator `0 ≤ ρ`, whenever
`⟨γ_k | ρ | γ_k⟩ ≠ 0` one has `φ(X | C_k) = ⟨γ_k | X | γ_k⟩` for every `X`. -/
theorem condProb_atomic_densityState {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) (γ : H) (X : H →L[ℂ] H)
    (hγ : ⟪γ, ρ γ⟫_ℂ ≠ 0) :
    condProb (densityState ρ hρ) (projVec γ) X = ⟪γ, X γ⟫_ℂ := by
  refine condProb_projVec (densityState ρ hρ) γ X ?_
  rwa [densityState_projVec]

/-- Lemma 5, pure original form. -/
theorem isCCS_pureState_iff_original {K : Type*} [Fintype K] {ψ : H} {A B : H →L[ℂ] H}
    {C : K → H →L[ℂ] H} :
    IsCCS (pureState ψ) A B C ↔
      IsPartition C ∧
        ∀ k, ‖C k ψ‖ ^ 2 ≠ 0 →
          ⟪C k ψ, (A * B) (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ) =
            (⟪C k ψ, A (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ)) *
              (⟪C k ψ, B (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ)) := by
  rw [isCCS_iff]
  refine and_congr_right fun hC ↦ forall_congr' fun k ↦ ?_
  have hc : IsStarProjection (C k) := (isPartition_iff.mp hC).1 k
  have hnez : pureState ψ (C k) ≠ 0 ↔ ‖C k ψ‖ ^ 2 ≠ 0 := by
    rw [pureState_proj_eq_norm_sq hc ψ]
    norm_cast
  rw [hnez, condProb_pureState hC ψ k (A * B), condProb_pureState hC ψ k A,
    condProb_pureState hC ψ k B]

/-- Lemma 5, pure balanced form. -/
theorem isCCS_pureState_iff_balanced {K : Type*} [Fintype K] {ψ : H} {A B : H →L[ℂ] H}
    {C : K → H →L[ℂ] H} :
    IsCCS (pureState ψ) A B C ↔
      IsPartition C ∧
        ∀ k, ‖C k ψ‖ ^ 2 ≠ 0 →
          (⟪C k ψ, (A * B) (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ)) *
              (⟪C k ψ, ((1 - A) * (1 - B)) (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ)) =
            (⟪C k ψ, (A * (1 - B)) (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ)) *
              (⟪C k ψ, ((1 - A) * B) (C k ψ)⟫_ℂ / (‖C k ψ‖ ^ 2 : ℂ)) := by
  rw [isCCS_iff_balanced]
  refine and_congr_right fun hC ↦ forall_congr' fun k ↦ ?_
  have hc : IsStarProjection (C k) := (isPartition_iff.mp hC).1 k
  have hnez : pureState ψ (C k) ≠ 0 ↔ ‖C k ψ‖ ^ 2 ≠ 0 := by
    rw [pureState_proj_eq_norm_sq hc ψ]
    norm_cast
  rw [hnez, condProb_pureState hC ψ k (A * B), condProb_pureState hC ψ k ((1 - A) * (1 - B)),
    condProb_pureState hC ψ k (A * (1 - B)), condProb_pureState hC ψ k ((1 - A) * B)]

/-- Lemma 5, atomic original form. -/
theorem isCCS_atomic_densityState_iff_original {K : Type*} [Fintype K] {ρ A B : H →L[ℂ] H}
    (hρ : 0 ≤ ρ) {γ : K → H} :
    IsCCS (densityState ρ hρ) A B (fun k ↦ projVec (γ k)) ↔
      IsPartition (fun k ↦ projVec (γ k)) ∧
        ∀ k, ⟪γ k, ρ (γ k)⟫_ℂ ≠ 0 →
          ⟪γ k, (A * B) (γ k)⟫_ℂ = ⟪γ k, A (γ k)⟫_ℂ * ⟪γ k, B (γ k)⟫_ℂ := by
  rw [isCCS_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [densityState_projVec]
  refine imp_congr_right fun hγk ↦ ?_
  rw [condProb_atomic_densityState hρ (γ k) (A * B) hγk,
    condProb_atomic_densityState hρ (γ k) A hγk, condProb_atomic_densityState hρ (γ k) B hγk]

/-- Lemma 5, atomic balanced form. -/
theorem isCCS_atomic_densityState_iff_balanced {K : Type*} [Fintype K] {ρ A B : H →L[ℂ] H}
    (hρ : 0 ≤ ρ) {γ : K → H} :
    IsCCS (densityState ρ hρ) A B (fun k ↦ projVec (γ k)) ↔
      IsPartition (fun k ↦ projVec (γ k)) ∧
        ∀ k, ⟪γ k, ρ (γ k)⟫_ℂ ≠ 0 →
          ⟪γ k, (A * B) (γ k)⟫_ℂ * ⟪γ k, ((1 - A) * (1 - B)) (γ k)⟫_ℂ =
            ⟪γ k, (A * (1 - B)) (γ k)⟫_ℂ * ⟪γ k, ((1 - A) * B) (γ k)⟫_ℂ := by
  rw [isCCS_iff_balanced]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [densityState_projVec]
  refine imp_congr_right fun hγk ↦ ?_
  rw [condProb_atomic_densityState hρ (γ k) (A * B) hγk,
    condProb_atomic_densityState hρ (γ k) ((1 - A) * (1 - B)) hγk,
    condProb_atomic_densityState hρ (γ k) (A * (1 - B)) hγk,
    condProb_atomic_densityState hρ (γ k) ((1 - A) * B) hγk]

/-- Corollary 6: an atomic partition `{C_k = |γ_k⟩⟨γ_k|}_k`
(`∀ k, ‖γ_k‖ = 1`) is a weakly trivial CCS of `A` and `B` iff the screening-off identity
`⟨γ_k | AB | γ_k⟩ = ⟨γ_k | A | γ_k⟩ ⟨γ_k | B | γ_k⟩` holds for *all* `k`. -/
theorem isWeaklyTrivialCCS_projVec_iff {K : Type*} [Fintype K] {A B : H →L[ℂ] H} {γ : K → H}
    (hnorm : ∀ k, ‖γ k‖ = 1) (hpart : IsPartition (fun k ↦ projVec (γ k))) :
    IsWeaklyTrivialCCS A B (fun k ↦ projVec (γ k)) ↔
      ∀ k, ⟪γ k, (A * B) (γ k)⟫_ℂ = ⟪γ k, A (γ k)⟫_ℂ * ⟪γ k, B (γ k)⟫_ℂ := by
  rw [isWeaklyTrivialCCS_iff]
  constructor
  · intro ⟨_, hall⟩ k
    have hψ : IsQuantumState (pureState (γ k)) := isQuantumState_pureState (hnorm k)
    have hccs := (isCCS_iff.mp (hall (pureState (γ k)) hψ)).2 k
    have hprob : pureState (γ k) (projVec (γ k)) = 1 := by
      rw [pureState_apply, projVec_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm k]
      norm_num
    have hne : pureState (γ k) (projVec (γ k)) ≠ 0 := by rw [hprob]; exact one_ne_zero
    have h := hccs hne
    rwa [condProb_projVec _ _ _ hne, condProb_projVec _ _ _ hne, condProb_projVec _ _ _ hne] at h
  · intro hall
    refine ⟨hpart, fun φ _ ↦ isCCS_iff.mpr ⟨hpart, fun k hφk ↦ ?_⟩⟩
    rw [condProb_projVec φ (γ k) (A * B) hφk, condProb_projVec φ (γ k) A hφk,
      condProb_projVec φ (γ k) B hφk]
    exact hall k

/-- Balanced version of Corollary 6: `{C_k = |γ_k⟩⟨γ_k|}_k` is
weakly trivial iff the balanced identity `\label{eq:dxdscreenatomic.balanced}` holds for all `k`. -/
theorem isWeaklyTrivialCCS_projVec_iff_balanced {K : Type*} [Fintype K] {A B : H →L[ℂ] H}
    {γ : K → H} (hnorm : ∀ k, ‖γ k‖ = 1) (hpart : IsPartition (fun k ↦ projVec (γ k))) :
    IsWeaklyTrivialCCS A B (fun k ↦ projVec (γ k)) ↔
      ∀ k, ⟪γ k, (A * B) (γ k)⟫_ℂ * ⟪γ k, ((1 - A) * (1 - B)) (γ k)⟫_ℂ =
        ⟪γ k, (A * (1 - B)) (γ k)⟫_ℂ * ⟪γ k, ((1 - A) * B) (γ k)⟫_ℂ := by
  rw [isWeaklyTrivialCCS_projVec_iff hnorm hpart]
  refine forall_congr' fun k ↦ ?_
  have hbal := corrDelta_eq_balanced (isQuantumState_pureState (hnorm k)) A B
  simp only [corrDelta_apply, pureState_apply] at hbal
  rw [← sub_eq_zero, hbal, sub_eq_zero]

/-- Second part of Corollary 6 (`\label{cor:atomicCCSwtriv}`, `L585–586`): if the atomic
screening-off condition holds for all nonzero-probability outcomes in state `ρ` yet fails for at
least one outcome `k₀` (necessarily of zero probability), then `{|γ_k⟩⟨γ_k|}_k` is an atomic CCS
in state `ρ` that is not weakly trivial. -/
theorem isCCS_and_not_isWeaklyTrivialCCS_of_zero_prob_failure {K : Type*} [Fintype K]
    {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ) {γ : K → H} (hnorm : ∀ k, ‖γ k‖ = 1)
    (hpart : IsPartition (fun k ↦ projVec (γ k)))
    (hzero : ∀ k, ⟪γ k, ρ (γ k)⟫_ℂ ≠ 0 →
      ⟪γ k, (A * B) (γ k)⟫_ℂ = ⟪γ k, A (γ k)⟫_ℂ * ⟪γ k, B (γ k)⟫_ℂ)
    (hfail : ∃ k₀, ⟪γ k₀, (A * B) (γ k₀)⟫_ℂ ≠ ⟪γ k₀, A (γ k₀)⟫_ℂ * ⟪γ k₀, B (γ k₀)⟫_ℂ) :
    IsCCS (densityState ρ hρ) A B (fun k ↦ projVec (γ k)) ∧
      ¬ IsWeaklyTrivialCCS A B (fun k ↦ projVec (γ k)) := by
  refine ⟨(isCCS_atomic_densityState_iff_original hρ).mpr ⟨hpart, hzero⟩, fun hw ↦ ?_⟩
  rcases hfail with ⟨k₀, hk₀⟩
  exact hk₀ ((isWeaklyTrivialCCS_projVec_iff hnorm hpart).mp hw k₀)

/-- Trace form of correlation `\label{eq:dxdDelta.original}` (`L415`). -/
theorem corrDelta_densityState_eq_trace {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ) :
    corrDelta (densityState ρ hρ) A B =
      (ρ * (A * B)).toLinearMap.trace ℂ H -
        (ρ * A).toLinearMap.trace ℂ H * (ρ * B).toLinearMap.trace ℂ H := by
  rw [corrDelta_apply, densityState_apply, densityState_apply, densityState_apply]

/-- Balanced trace form of correlation `\label{eq:dxdDelta.balanced}` (`L418`). -/
theorem corrDelta_densityState_eq_trace_balanced {ρ A B : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    corrDelta (densityState ρ hρ.nonneg) A B =
      (ρ * (A * B)).toLinearMap.trace ℂ H *
          (ρ * ((1 - A) * (1 - B))).toLinearMap.trace ℂ H -
        (ρ * (A * (1 - B))).toLinearMap.trace ℂ H *
          (ρ * ((1 - A) * B)).toLinearMap.trace ℂ H := by
  rw [corrDelta_eq_balanced (isQuantumState_densityState hρ)]
  simp only [densityState_apply]

/-- Trace form of conditional probability `\label{eq:dxdcondphi}` (`L425`). -/
theorem condProb_densityState_eq_trace {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) (C A : H →L[ℂ] H) :
    condProb (densityState ρ hρ) C A =
      (ρ * (C * A * C)).toLinearMap.trace ℂ H / (ρ * C).toLinearMap.trace ℂ H := by
  rw [condProb_apply, densityState_apply, densityState_apply]

/-- Original trace screening-off characterization `\label{eq:dxdscreen.original}` (`L435`). -/
theorem isCCS_densityState_iff_trace_original {K : Type*} [Fintype K] {ρ A B : H →L[ℂ] H}
    (hρ : 0 ≤ ρ) {C : K → H →L[ℂ] H} :
    IsCCS (densityState ρ hρ) A B C ↔
      IsPartition C ∧
        ∀ k, (ρ * C k).toLinearMap.trace ℂ H ≠ 0 →
          (ρ * (C k * (A * B) * C k)).toLinearMap.trace ℂ H /
              (ρ * C k).toLinearMap.trace ℂ H =
            ((ρ * (C k * A * C k)).toLinearMap.trace ℂ H / (ρ * C k).toLinearMap.trace ℂ H) *
              ((ρ * (C k * B * C k)).toLinearMap.trace ℂ H / (ρ * C k).toLinearMap.trace ℂ H) := by
  rw [isCCS_iff]
  simp only [densityState_apply, condProb_densityState_eq_trace]

/-- Balanced trace screening-off characterization `\label{eq:dxdscreen.balanced}` (`L440`). -/
theorem isCCS_densityState_iff_trace_balanced {K : Type*} [Fintype K] {ρ A B : H →L[ℂ] H}
    (hρ : 0 ≤ ρ) {C : K → H →L[ℂ] H} :
    IsCCS (densityState ρ hρ) A B C ↔
      IsPartition C ∧
        ∀ k, (ρ * C k).toLinearMap.trace ℂ H ≠ 0 →
          ((ρ * (C k * (A * B) * C k)).toLinearMap.trace ℂ H / (ρ * C k).toLinearMap.trace ℂ H) *
              ((ρ * (C k * ((1 - A) * (1 - B)) * C k)).toLinearMap.trace ℂ H /
                (ρ * C k).toLinearMap.trace ℂ H) =
            ((ρ * (C k * (A * (1 - B)) * C k)).toLinearMap.trace ℂ H /
                (ρ * C k).toLinearMap.trace ℂ H) *
              ((ρ * (C k * ((1 - A) * B) * C k)).toLinearMap.trace ℂ H /
                (ρ * C k).toLinearMap.trace ℂ H) := by
  rw [isCCS_iff_balanced]
  simp only [densityState_apply, condProb_densityState_eq_trace]

end FiniteDimensionalStates

section ClassicalDiagonalAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Concrete commutative von Neumann algebra of operators diagonal in an orthonormal basis
`b : OrthonormalBasis K ℂ H` (`L386–390`). -/
noncomputable def diagBasisVonNeumannAlgebra {K : Type*} [Fintype K]
    (b : OrthonormalBasis K ℂ H) : VonNeumannAlgebra H :=
  have : FiniteDimensional ℂ (diagBasisStarAlgHom b).range :=
    FiniteDimensional.of_injective
      (diagBasisStarAlgHom b).range.toSubalgebra.toSubmodule.subtype Subtype.val_injective
  (diagBasisStarAlgHom b).range.toVonNeumannAlgebraOfFiniteDimensional

/-- The diagonal von Neumann algebra `diagBasisVonNeumannAlgebra b` is commutative (`L386`). -/
theorem isMulCommutative_diagBasisVonNeumannAlgebra {K : Type*} [Fintype K]
    (b : OrthonormalBasis K ℂ H) : IsMulCommutative (diagBasisVonNeumannAlgebra b) :=
  ⟨⟨fun x y ↦ Subtype.ext <| by
    rcases x.2 with ⟨d₁, hd₁⟩
    rcases y.2 with ⟨d₂, hd₂⟩
    change (x : H →L[ℂ] H) * (y : H →L[ℂ] H) = (y : H →L[ℂ] H) * (x : H →L[ℂ] H)
    rw [← hd₁, ← hd₂, ← map_mul, ← map_mul, mul_comm]⟩⟩

/-- Canonical atomic partition `{|b_k⟩⟨b_k|}_k` inside `diagBasisVonNeumannAlgebra b`. -/
noncomputable def diagBasisAtomicPartition {K : Type*} [Fintype K] [DecidableEq K]
    (b : OrthonormalBasis K ℂ H) : K → diagBasisVonNeumannAlgebra b :=
  fun k ↦ ⟨projVec (b k), ⟨Pi.single k 1, by
    simp [diagBasisStarAlgHom_apply, Pi.single_apply]⟩⟩

@[simp]
lemma diagBasisAtomicPartition_coe {K : Type*} [Fintype K] [DecidableEq K]
    (b : OrthonormalBasis K ℂ H) (k : K) :
    ((diagBasisAtomicPartition b k : diagBasisVonNeumannAlgebra b) : H →L[ℂ] H) =
      projVec (b k) := by rfl

/-- `diagBasisAtomicPartition b` is an atomic partition in `diagBasisVonNeumannAlgebra b`. -/
theorem isAtomicPartition_diagBasisAtomicPartition {K : Type*} [Fintype K] [DecidableEq K]
    (b : OrthonormalBasis K ℂ H) : IsAtomicPartition (diagBasisAtomicPartition b) := by
  rcases isPartition_iff.mp (isAtomicPartition_orthonormalBasis b).1 with ⟨hproj, horth, hsum⟩
  refine isAtomicPartition_iff.mpr ⟨isPartition_iff.mpr ⟨fun k ↦ ?_, fun j k hjk ↦ ?_, ?_⟩,
    fun k ↦ ?_⟩
  · exact ⟨Subtype.ext (hproj k).isIdempotentElem.eq, Subtype.ext (hproj k).isSelfAdjoint.star_eq⟩
  · exact Subtype.ext (horth hjk)
  · exact Subtype.ext (by simpa using hsum)
  · have hmin := isMinimalProjection_projVec (b.orthonormal.1 k)
    refine (VonNeumannAlgebra.isMinimalProj_iff_starProjection_isMinimalProjection
      (diagBasisAtomicPartition b k).2).mp ?_
    rw [VonNeumannAlgebra.isMinimalProj_iff]
    refine ⟨(diagBasisAtomicPartition b k).2, hmin.isStarProjection, hmin.ne_zero,
      fun q _ hq hqp ↦ ?_⟩
    exact hmin.eq_zero_or_eq_of_projLe hq (StarProjection.projLe_iff.mpr hqp)

/-- Corollary 3 (`\label{cor:classatomicCCSstriv}`, `L386–390`, `L468–474`): in the classical
diagonal von Neumann algebra `diagBasisVonNeumannAlgebra b`, the atomic partition
`diagBasisAtomicPartition b` is a strongly trivial CCS. -/
theorem isStronglyTrivialCCS_diagBasisAtomicPartition {K : Type*} [Fintype K] [DecidableEq K]
    (b : OrthonormalBasis K ℂ H) : IsStronglyTrivialCCS (diagBasisAtomicPartition b) :=
  have := isMulCommutative_diagBasisVonNeumannAlgebra b
  isStronglyTrivialCCS_of_comm_isAtomicPartition (isAtomicPartition_diagBasisAtomicPartition b)

end ClassicalDiagonalAlgebra

end Papers.arxiv_2411_05468
