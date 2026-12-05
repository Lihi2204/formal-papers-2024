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

public import Papers.arxiv_2411_05468.PerfectCorrelations

/-!
# Limitations of Atomic Common Cause Systems (Section 6)

Formalizes Section 6.1 (`\label{sec:limitations.theory}`: Propositions 15, 16, and 17
`\label{prop:CCSLTPPCdeterm}`) and
Section 6.2 (`\label{sec:limitations.examples}`: `\label{eq:CCSntratC}` completeness and
`\label{eq:CCS22ntratC}` nonatomic counterexample, plus Table 1 row 14 counterexample) of
Gábor Hofer-Szabó and Szilárd Szalay, *Noncommuting common causes revisited* (`arXiv:2411.05468v1`).

## Source correspondence
* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{sec:limitations.theory}`, `\label{sec:limitations.examples}`.

## Formalization notes
* `\label{eq:CCSntratC}` (lines 1984–1987, 2002) writes `|⟨γ_k|ρ|γ_k⟩|² = (1 ± r₃)/2`; for a
  density operator `ρ`, the probability is `⟨γ_k|ρ|γ_k⟩ = (1 ± r₃)/2` (`densityState_ccsNtratCVec`),
  whereas `|⟨γ_k|ρ|γ_k⟩|² = ((1 ± r₃)/2)²` (`norm_sq_inner_ccsNtratCVec_ne`).
* `\label{eq:CCSntratC}` completeness (lines 1973–1992) needs `-1 < r₃ < 1` (nonzero correlation);
  at `r₃ = ±1` one of `|00⟩`, `|11⟩` lies in `ker ρ`, admitting atomic LTP-obeying CCSs outside
  `\label{eq:CCSntratC}` (`not_complete_ccsNtratCVec_at_r3_eq_one`,
  `not_complete_ccsNtratCVec_at_r3_eq_neg_one`).
* Table 1, row 14 (`\label{tab:examples}`, line 2148) marks `\eqref{eq:CCS22ntratC}` as `"weakly"`
  commuting, contradicting lines 2020–2023 and 2042–2043 (`not_isWeaklyCommuting_ccs22NtratC`).
-/

public section

open scoped ComplexOrder InnerProductSpace TensorProduct

namespace Papers.arxiv_2411_05468

section LimitationsOfAtomicCCS

/-- Conditional joint-atom dichotomy (`\label{eq:CCSLTPPCcases}`, L1849–1852). -/
theorem condProb_jointAtom_of_isPerfectlyCorrelated_of_obeysLTP {N : Type*} [CStarAlgebra N]
    [PartialOrder N] [StarOrderedRing N] {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ} {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) {C : K → N}
    (hperf : IsPerfectlyCorrelated φ A B) (hccs : IsCCS φ A B C) (hltp : ObeysLTP φ A B C) {k : K}
    (hk : φ (C k) ≠ 0) :
    condProb φ (C k) (A * (1 - B)) = 0 ∧ condProb φ (C k) ((1 - A) * B) = 0 ∧
      ((condProb φ (C k) (A * B) = 1 ∧ condProb φ (C k) ((1 - A) * (1 - B)) = 0) ∨
        (condProb φ (C k) (A * B) = 0 ∧ condProb φ (C k) ((1 - A) * (1 - B)) = 1)) := by
  classical
  rcases isCCS_iff_balanced.mp hccs with ⟨hpart, hbal⟩
  have hproj := (isPartition_iff.mp hpart).1
  rcases isPerfectlyCorrelated_iff_offDiag_eq_zero.mp hperf with ⟨h01, h10⟩
  have hoff {X : N} (hXset : X ∈ jointAtomSet A B) (hφX : φ X = 0) : condProb φ (C k) X = 0 := by
    have hsum' : ∑ j with φ (C j) ≠ 0, φ (C j * X * C j) = 0 :=
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [condProb_apply, mul_div_cancel₀ _ (Finset.mem_filter.mp hj).2]).trans
        ((obeysLTP_iff.mp hltp X hXset).trans hφX)
    have hck0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ map_nonneg φ
      ((hproj j).isSelfAdjoint.conjugate_nonneg
        (proj_nonneg (isStarProjection_of_mem_jointAtomSet hA hB hAB hXset)))).mp
      hsum' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    rw [condProb_apply, hck0, zero_div]
  have hk01 := hoff (mem_jointAtomSet_iff.mpr (.inr (.inl rfl))) h01
  have hk10 := hoff (mem_jointAtomSet_iff.mpr (.inr (.inr (.inl rfl)))) h10
  have hprod : condProb φ (C k) (A * B) * condProb φ (C k) ((1 - A) * (1 - B)) = 0 := by
    rw [hbal k hk, hk01, zero_mul]
  have hsum1 : condProb φ (C k) (A * B) + condProb φ (C k) ((1 - A) * (1 - B)) = 1 := by
    have h1 := congrArg (condQuantumState φ (hproj k)) (sum_jointAtom A B)
    rw [map_sum, Fintype.sum_prod_type,
      isQuantumState_iff.mp (isQuantumState_condQuantumState φ (hproj k) hk)] at h1
    simp only [Fin.sum_univ_two, jointAtom_00, jointAtom_01, jointAtom_10, jointAtom_11,
      condQuantumState_apply, hk01, hk10, add_zero, zero_add] at h1; exact h1
  exact ⟨hk01, hk10, (mul_eq_zero.mp hprod).elim
    (fun hz ↦ .inr ⟨hz, by linear_combination hsum1 - hz⟩)
    (fun hz ↦ .inl ⟨by linear_combination hsum1 - hz, hz⟩)⟩

/-- Proposition 15: every CCS of perfectly correlated events
`A, B` obeying the law of total probability is deterministic. -/
theorem isDeterministicCCS_of_isPerfectlyCorrelated_of_obeysLTP {N : Type*} [CStarAlgebra N]
    [PartialOrder N] [StarOrderedRing N] {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ} {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) {C : K → N}
    (hperf : IsPerfectlyCorrelated φ A B) (hccs : IsCCS φ A B C) (hltp : ObeysLTP φ A B C) :
    IsDeterministicCCS φ A B C := by
  rw [isDeterministicCCS_iff_jointAtom hA hB hAB (isCCS_iff.mp hccs).1]; intro k hk X hX
  rcases condProb_jointAtom_of_isPerfectlyCorrelated_of_obeysLTP hA hB hAB hperf hccs hltp hk with
    ⟨h01, h10, ⟨h00, h11⟩ | ⟨h00, h11⟩⟩ <;>
    rcases mem_jointAtomSet_iff.mp hX with rfl | rfl | rfl | rfl
  exacts [.inr h00, .inl h01, .inl h10, .inl h11, .inl h00, .inl h01, .inl h10, .inr h11]

private lemma projLe_of_corner_eq_self {N : Type*} [CStarAlgebra N] {P c : N}
    (hP : IsStarProjection P) (hc : IsStarProjection c) (hcorner : c * P * c = c) :
    StarProjection.ProjLe c P := by
  have h0 : star ((1 - P) * c) * ((1 - P) * c) = 0 := by
    calc star ((1 - P) * c) * ((1 - P) * c) = c * ((1 - P) * (1 - P)) * c := by
            rw [star_mul, hc.isSelfAdjoint.star_eq, hP.one_sub.isSelfAdjoint.star_eq]; noncomm_ring
      _ = c * c - c * P * c := by rw [hP.one_sub.isIdempotentElem.eq]; noncomm_ring
      _ = 0 := by rw [hc.isIdempotentElem.eq, hcorner, sub_self]
  have hPc : P * c = c := (sub_eq_zero.mp
    (by have h1 := star_mul_self_eq_zero.mp h0; rwa [sub_mul, one_mul] at h1)).symm
  refine StarProjection.projLe_iff.mpr ?_
  rw [← hc.isSelfAdjoint.star_eq, ← hP.isSelfAdjoint.star_eq, ← star_mul, hPc,
    hc.isSelfAdjoint.star_eq]

/-- Range-inclusion step (`L1900–1901`) in Proposition 16: `C_k ≤ AB` or `C_k ≤ A^\perp B^\perp`. -/
theorem projLe_of_isPerfectlyCorrelated_of_obeysLTP_atomic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : Type*} [Fintype K]
    {φ : (H →L[ℂ] H) →ₚ[ℂ] ℂ} {A B : H →L[ℂ] H} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) {C : K → H →L[ℂ] H} (hatom : IsAtomicPartition C)
    (hperf : IsPerfectlyCorrelated φ A B) (hccs : IsCCS φ A B C) (hltp : ObeysLTP φ A B C) {k : K}
    (hk : φ (C k) ≠ 0) :
    StarProjection.ProjLe (C k) (A * B) ∨ StarProjection.ProjLe (C k) ((1 - A) * (1 - B)) := by
  rcases isMinimalProjection_iff_exists_projVec.mp ((isAtomicPartition_iff.mp hatom).2 k) with
    ⟨γ, hγ, hCk⟩
  have hc_proj : IsStarProjection (C k) := hCk ▸ isStarProjection_projVec hγ
  have hcorner (X : H →L[ℂ] H) : C k * X * C k = condProb φ (C k) X • C k := by
    rw [hCk, condProb_projVec φ γ X (hCk ▸ hk), projVec_mul_mul_projVec]
  rcases condProb_jointAtom_of_isPerfectlyCorrelated_of_obeysLTP hA hB hAB hperf hccs hltp hk with
    ⟨-, -, ⟨h00, -⟩ | ⟨-, h11⟩⟩
  · have hc := hcorner (A * B); rw [h00, one_smul] at hc
    exact .inl (projLe_of_corner_eq_self (hA.mul hB hAB) hc_proj hc)
  · have hc := hcorner ((1 - A) * (1 - B)); rw [h11, one_smul] at hc
    exact .inr (projLe_of_corner_eq_self
      (jointAtom_11 A B ▸ isStarProjection_jointAtom hA hB hAB (1, 1)) hc_proj hc)

/-- Proposition 16: every atomic CCS of perfectly correlated events
`A, B` obeying the law of total probability is weakly commuting. -/
theorem isWeaklyCommuting_of_isPerfectlyCorrelated_of_obeysLTP_atomic {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : Type*} [Fintype K]
    {φ : (H →L[ℂ] H) →ₚ[ℂ] ℂ} {A B : H →L[ℂ] H} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) {C : K → H →L[ℂ] H} (hatom : IsAtomicPartition C)
    (hperf : IsPerfectlyCorrelated φ A B) (hccs : IsCCS φ A B C) (hltp : ObeysLTP φ A B C) :
    IsWeaklyCommuting φ A B C := by
  rcases isPartition_iff.mp
    (isPartition_of_sum_eq_one (isStarProjection_jointAtom hA hB hAB) (sum_jointAtom A B)) with
    ⟨hJproj, hJorth, -⟩
  rw [isWeaklyCommuting_iff_jointAtom]; intro k hk X hX
  have hCk_proj := (isPartition_iff.mp (isAtomicPartition_iff.mp hatom).1).1 k
  have hX' : ∃ kl : Fin 2 × Fin 2, X = jointAtom A B kl := by
    rcases mem_jointAtomSet_iff.mp hX with rfl | rfl | rfl | rfl
    exacts [⟨(0, 0), (jointAtom_00 A B).symm⟩, ⟨(0, 1), (jointAtom_01 A B).symm⟩,
      ⟨(1, 0), (jointAtom_10 A B).symm⟩, ⟨(1, 1), (jointAtom_11 A B).symm⟩]
  rcases hX' with ⟨kl, rfl⟩
  have hcomm_of_le (ij : Fin 2 × Fin 2) (hle : StarProjection.ProjLe (C k) (jointAtom A B ij)) :
      Commute (jointAtom A B kl) (C k) := by
    have hcP := StarProjection.projLe_iff.mp hle
    have hPc := (StarProjection.projLe_iff_mul_eq_right hCk_proj (hJproj ij)).mp hle
    change jointAtom A B kl * C k = C k * jointAtom A B kl
    by_cases hkl : kl = ij
    · subst hkl; exact hPc.trans hcP.symm
    · have hL : jointAtom A B kl * C k = 0 := by
        rw [← hPc, ← mul_assoc, @hJorth kl ij hkl, zero_mul]
      have hR : C k * jointAtom A B kl = 0 := by
        rw [← hcP, mul_assoc, @hJorth ij kl (Ne.symm hkl), mul_zero]
      exact hL.trans hR.symm
  exact (projLe_of_isPerfectlyCorrelated_of_obeysLTP_atomic hA hB hAB hatom hperf hccs hltp hk).elim
    (fun h ↦ hcomm_of_le (0, 0) (jointAtom_00 A B ▸ h))
    (fun h ↦ hcomm_of_le (1, 1) (jointAtom_11 A B ▸ h))

/-- Bra-ket eigenvector dichotomy (`L1949`) in Proposition 17. -/
theorem ket_eq_of_isPerfectlyCorrelated_of_obeysLTP_projVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] {K : Type*} [Fintype K]
    {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ) (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) {γ : K → H} (hnorm : ∀ k, ‖γ k‖ = 1)
    (hperf : IsPerfectlyCorrelated (densityState ρ hρ) A B)
    (hccs : IsCCS (densityState ρ hρ) A B (fun k ↦ projVec (γ k)))
    (hltp : ObeysLTP (densityState ρ hρ) A B (fun k ↦ projVec (γ k))) {k : K}
    (hqk : ⟪γ k, ρ (γ k)⟫_ℂ ≠ 0) :
    (A * B) (γ k) = γ k ∨ ((1 - A) * (1 - B)) (γ k) = γ k := by
  classical
  let φ := densityState ρ hρ
  rcases isPerfectlyCorrelated_iff_offDiag_eq_zero.mp hperf with ⟨h01, h10⟩
  have hltp_ij {X : H →L[ℂ] H} (hXset : X ∈ jointAtomSet A B) (hφX : φ X = 0) :
      ⟪γ k, X (γ k)⟫_ℂ = 0 := by
    have hXproj := isStarProjection_of_mem_jointAtomSet hA hB hAB hXset
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ by
      have hj_ne := (Finset.mem_filter.mp hj).2; rw [densityState_projVec] at hj_ne
      rw [condProb_atomic_densityState hρ (γ j) X hj_ne, ← pureState_apply,
        pureState_proj_eq_norm_sq hXproj]
      exact mul_nonneg (map_nonneg φ (projVec_nonneg (γ j)))
        (Complex.nonneg_iff.mpr ⟨by rw [← Complex.ofReal_pow]; exact sq_nonneg _,
          by rw [← Complex.ofReal_pow]; rfl⟩)).mp
      ((obeysLTP_iff.mp hltp X hXset).trans hφX) k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rwa [densityState_projVec]⟩)
    rw [condProb_atomic_densityState hρ (γ k) X hqk, densityState_projVec] at h0
    exact (mul_eq_zero.mp h0).resolve_left hqk
  have hk01 := hltp_ij (mem_jointAtomSet_iff.mpr (.inr (.inl rfl))) h01
  have hk10 := hltp_ij (mem_jointAtomSet_iff.mpr (.inr (.inr (.inl rfl)))) h10
  have hbal := (isCCS_atomic_densityState_iff_balanced hρ).mp hccs |>.2 k hqk
  rw [hk01, zero_mul] at hbal
  have hsum1 : ⟪γ k, (A * B) (γ k)⟫_ℂ + ⟪γ k, ((1 - A) * (1 - B)) (γ k)⟫_ℂ = 1 := by
    have h1 := congrArg (pureState (γ k)) (sum_jointAtom A B)
    rw [map_sum, Fintype.sum_prod_type,
      isQuantumState_iff.mp (isQuantumState_pureState (hnorm k))] at h1
    simp only [Fin.sum_univ_two, jointAtom_00, jointAtom_01, jointAtom_10, jointAtom_11,
      pureState_apply, hk01, hk10, add_zero, zero_add] at h1; exact h1
  have hket {P : H →L[ℂ] H} (hP : IsStarProjection P)
      (hp : ⟪γ k, P (γ k)⟫_ℂ = 1) : P (γ k) = γ k := by
    have h1P : (‖(1 - P) (γ k)‖ ^ 2 : ℂ) = 0 := by
      rw [← pureState_proj_eq_norm_sq hP.one_sub, pureState_apply, sub_apply, one_apply_eq_self,
        inner_sub_right, hp, inner_self_eq_norm_sq_to_K, hnorm k]; norm_num
    norm_cast at h1P
    exact (sub_eq_zero.mp (by simpa [sub_apply] using norm_eq_zero.mp (sq_eq_zero_iff.mp h1P))).symm
  exact (mul_eq_zero.mp hbal).elim
    (fun hz ↦ .inr (hket (jointAtom_11 A B ▸ isStarProjection_jointAtom hA hB hAB (1, 1))
      (by linear_combination hsum1 - hz)))
    (fun hz ↦ .inl (hket (hA.mul hB hAB) (by linear_combination hsum1 - hz)))

/-- Proposition 17: bra-ket proof that atomic rank-one CCSs
`{|γ_k⟩⟨γ_k|}_k` obeying LTP in `densityState ρ` under perfect correlation are weakly commuting. -/
theorem isWeaklyCommuting_of_isPerfectlyCorrelated_of_obeysLTP_projVec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {K : Type*} [Fintype K] {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ) (hA : IsStarProjection A)
    (hB : IsStarProjection B) (hAB : Commute A B) {γ : K → H} (hnorm : ∀ k, ‖γ k‖ = 1)
    (hperf : IsPerfectlyCorrelated (densityState ρ hρ) A B)
    (hccs : IsCCS (densityState ρ hρ) A B (fun k ↦ projVec (γ k)))
    (hltp : ObeysLTP (densityState ρ hρ) A B (fun k ↦ projVec (γ k))) :
    IsWeaklyCommuting (densityState ρ hρ) A B (fun k ↦ projVec (γ k)) := by
  rw [isWeaklyCommuting_iff]; intro k hk; rw [densityState_projVec] at hk
  rw [commute_projVec_iff hA (hnorm k), commute_projVec_iff hB (hnorm k)]
  rcases ket_eq_of_isPerfectlyCorrelated_of_obeysLTP_projVec hρ hA hB hAB hnorm hperf hccs hltp hk
    with hABk | h1ABk
  · exact ⟨.inl (by
        nth_rw 1 [← hABk]; change ((A * A) * B) (γ k) = γ k
        rw [hA.isIdempotentElem.eq, hABk]),
      .inl (by
        nth_rw 1 [← hABk]; change ((B * A) * B) (γ k) = γ k
        rw [hAB.symm.eq, mul_assoc, hB.isIdempotentElem.eq, hABk])⟩
  · exact ⟨.inr (by
        rw [← h1ABk]; change ((A * (1 - A)) * (1 - B)) (γ k) = 0
        rw [hA.mul_one_sub_self, zero_mul, zero_apply]),
      .inr (by
        rw [← h1ABk]; change ((B * (1 - A)) * (1 - B)) (γ k) = 0
        rw [((Commute.one_right B).sub_right hAB.symm).eq, mul_assoc, hB.mul_one_sub_self,
          mul_zero, zero_apply])⟩

end LimitationsOfAtomicCCS

section PerfectCorrelationExamples

/-- Complex-parametrized nontrivial atomic vector family `\label{eq:CCSntratC}` (`L1982–1990`). -/
noncomputable def ccsNtratCVec (c s : ℂ) : Fin 4 → TwoQubitSpace
  | 0 => mkTwoQubitVec 1 0 0 0
  | 1 => mkTwoQubitVec 0 c s 0
  | 2 => mkTwoQubitVec 0 (-star s) (star c) 0
  | 3 => mkTwoQubitVec 0 0 0 1

@[simp] lemma ccsNtratCVec_0 (c s : ℂ) : ccsNtratCVec c s 0 = mkTwoQubitVec 1 0 0 0 := by rfl
@[simp] lemma ccsNtratCVec_1 (c s : ℂ) : ccsNtratCVec c s 1 = mkTwoQubitVec 0 c s 0 := by rfl
@[simp] lemma ccsNtratCVec_2 (c s : ℂ) :
    ccsNtratCVec c s 2 = mkTwoQubitVec 0 (-star s) (star c) 0 := by rfl
@[simp] lemma ccsNtratCVec_3 (c s : ℂ) : ccsNtratCVec c s 3 = mkTwoQubitVec 0 0 0 1 := by rfl

/-- Specialization `ccsNtratCVec 1 0 = ccsClassVec` (`L1991`). -/
theorem ccsNtratCVec_one_zero : ccsNtratCVec 1 0 = ccsClassVec := by ext k; fin_cases k <;> simp

/-- Real-angle specialization `ccsNtratCVec (cos(θ/2)) (sin(θ/2)) = ccsNtratVec θ` (`L1992`). -/
theorem ccsNtratCVec_cos_sin (θ : ℝ) :
    ccsNtratCVec (Real.cos (θ / 2)) (Real.sin (θ / 2)) = ccsNtratVec θ := by
  ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsNtratCVec_0,
    ccsNtratCVec_1, ccsNtratCVec_2, ccsNtratCVec_3, ccsNtratVec_0, ccsNtratVec_1, ccsNtratVec_2,
    ccsNtratVec_3, RCLike.star_def, Complex.conj_ofReal]

/-- Whenever `‖c‖² + ‖s‖² = 1`, `ccsNtratCVec c s` is orthonormal (`L1993`). -/
theorem orthonormal_ccsNtratCVec {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    Orthonormal ℂ (ccsNtratCVec c s) := by
  refine orthonormal_fin4_of_upper
    (fun k ↦ by fin_cases k <;> simp [norm_sq_twoQubitVec, hcs, add_comm])
    (by simp [inner_twoQubitVec]) (by simp [inner_twoQubitVec]) (by simp [inner_twoQubitVec]) ?_
    (by simp [inner_twoQubitVec]) (by simp [inner_twoQubitVec])
  simp only [ccsNtratCVec_1, ccsNtratCVec_2, mkTwoQubitVec_def, inner_twoQubitVec, mul_zero,
    add_zero, zero_add]; ring

/-- Whenever `‖c‖² + ‖s‖² = 1`, `ccsNtratCVec c s` defines an atomic partition (`L1993`). -/
theorem isAtomicPartition_ccsNtratCVec {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    IsAtomicPartition (fun k ↦ projVec (ccsNtratCVec c s k)) :=
  isAtomicPartition_of_orthonormal_fin4 (orthonormal_ccsNtratCVec hcs)

/-- Amplitude determinants `det ⟨ij | γ_1⟩ = -cs` and `det ⟨ij | γ_2⟩ = c̄ s̄` (`L1995`). -/
theorem ampDet_ccsNtratCVec (c s : ℂ) :
    ampDet stdQubitBasis stdQubitBasis (ccsNtratCVec c s 1) = -(c * s) ∧
      ampDet stdQubitBasis stdQubitBasis (ccsNtratCVec c s 2) = star (c * s) := by
  simp [ampDet_twoQubitVec, mul_comm]

/-- Product, bipartite strongly trivial, weakly trivial, and commuting characterizations (`L1994`,
`L1996`, `L2004–2006`) of `ccsNtratCVec c s`: all four hold iff `c = 0 ∨ s = 0`. -/
theorem ccsNtratCVec_triviality_and_commuting_iff {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    (IsProductAtomicPartition (ccsNtratCVec c s) ↔ c = 0 ∨ s = 0) ∧
      (IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsNtratCVec c s k)) ↔ c = 0 ∨ s = 0) ∧
      (IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsNtratCVec c s k)) ↔
        c = 0 ∨ s = 0) ∧
      (IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsNtratCVec c s k)) ↔
        c = 0 ∨ s = 0) := by
  have hon := orthonormal_ccsNtratCVec hcs
  have hpart := (isAtomicPartition_iff.mp (isAtomicPartition_ccsNtratCVec hcs)).1
  have hprod : IsProductAtomicPartition (ccsNtratCVec c s) ↔ c = 0 ∨ s = 0 := by
    rw [isProductAtomicPartition_iff]
    refine ⟨fun ⟨_, _, hd⟩ ↦ ?_, fun h0 ↦ ⟨hon.1, hpart, fun k ↦ ?_⟩⟩
    · have h1 := (isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis _).mp (hd 1)
      rwa [(ampDet_ccsNtratCVec c s).1, neg_eq_zero, mul_eq_zero] at h1
    · rw [isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis]
      rcases h0 with rfl | rfl <;> (fin_cases k <;> simp [ampDet_twoQubitVec])
  have hwtriv : IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsNtratCVec c s k)) ↔
      c = 0 ∨ s = 0 := by
    rw [stdEventA_def, stdEventB_def,
      isWeaklyTrivialCCS_twoQubit_projVec_iff stdQubitBasis stdQubitBasis hon.1 hpart]
    refine ⟨fun hall ↦ by simpa [probDet_twoQubitVec, sq_eq_zero_iff] using hall 1, fun h0 k ↦ ?_⟩
    rcases h0 with rfl | rfl <;> (fin_cases k <;> simp [probDet_twoQubitVec])
  have hbstriv : IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsNtratCVec c s k)) ↔
      c = 0 ∨ s = 0 :=
    ⟨fun hb ↦ hwtriv.mp (by
      rw [stdEventA_def, stdEventB_def, twoQubitLeftEvent_def, twoQubitRightEvent_def]
      exact (isBipartiteStronglyTrivialCCS_iff.mp hb).2
        (isStarProjection_projVec (stdQubitBasis.norm_eq_one 0))
        (isStarProjection_projVec (stdQubitBasis.norm_eq_one 0))),
      fun h0 ↦ isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition (hprod.mpr h0)⟩
  have hcomm : IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsNtratCVec c s k)) ↔
      c = 0 ∨ s = 0 := by
    refine ⟨fun hc ↦ hwtriv.mp (isWeaklyTrivialCCS_of_commuting_projVec isStarProjection_stdEventA
      isStarProjection_stdEventB (isAtomicPartition_ccsNtratCVec hcs) hc), fun h0 ↦ ?_⟩
    rw [isCommutingPartition_iff]; intro k
    rw [stdEventA_def, stdEventB_def, commute_twoQubitEvents_projVec_iff]; intro ij kl hne
    rcases h0 with rfl | rfl <;> (fin_cases k <;> rcases ij with ⟨i, j⟩ <;> rcases kl with ⟨p, q⟩
      <;> fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q
      <;> first | exact absurd rfl hne | simp)
  exact ⟨hprod, hbstriv, hwtriv, hcomm⟩

/-- Kernel property `ρ |γ₁⟩ = 0` and `ρ |γ₂⟩ = 0` (`L2011`, `L2038`). -/
theorem perfCorrBlochDensity_ccsNtratCVec_zero (r₁ r₂ r₃ : ℝ) (c s : ℂ) :
    perfCorrBlochDensity r₁ r₂ r₃ (ccsNtratCVec c s 1) = 0 ∧
      perfCorrBlochDensity r₁ r₂ r₃ (ccsNtratCVec c s 2) = 0 := by
  rw [ccsNtratCVec_1, ccsNtratCVec_2, perfCorrBlochDensity_mkTwoQubitVec,
    perfCorrBlochDensity_mkTwoQubitVec]; simp [mkTwoQubitVec_def, twoQubitVec_def]

/-- Born probabilities (`\label{eq:CCSntratC}` sharp repair, L1984–1988) of `ccsNtratCVec c s`. -/
theorem densityState_ccsNtratCVec {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) (c s : ℂ) :
    let φ := densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg
    φ (projVec (ccsNtratCVec c s 0)) = (((1 + r₃) / 2 : ℝ) : ℂ) ∧
      φ (projVec (ccsNtratCVec c s 1)) = 0 ∧ φ (projVec (ccsNtratCVec c s 2)) = 0 ∧
      φ (projVec (ccsNtratCVec c s 3)) = (((1 - r₃) / 2 : ℝ) : ℂ) := by
  intro φ; dsimp [φ]
  simp only [densityState_projVec, (perfCorrBlochDensity_ccsNtratCVec_zero r₁ r₂ r₃ c s).1,
    (perfCorrBlochDensity_ccsNtratCVec_zero r₁ r₂ r₃ c s).2, inner_zero_right, ccsNtratCVec_0,
    ccsNtratCVec_3, ← stdBasis_eq_mkTwoQubitVec.1, ← stdBasis_eq_mkTwoQubitVec.2.2.2]
  exact ⟨(perfCorrBlochDensity_entries r₁ r₂ r₃).1, trivial, trivial,
    (perfCorrBlochDensity_entries r₁ r₂ r₃).2.1⟩

/-- Witness for the squared-modulus typo in `\label{eq:CCSntratC}` (lines 1984, 1987). -/
theorem norm_sq_inner_ccsNtratCVec_ne (r₁ r₂ r₃ : ℝ) (hr₃ : -1 < r₃ ∧ r₃ < 1) (c s : ℂ) :
    let ρ := perfCorrBlochDensity r₁ r₂ r₃
    ‖⟪ccsNtratCVec c s 0, ρ (ccsNtratCVec c s 0)⟫_ℂ‖ ^ 2 ≠ (1 + r₃) / 2 ∧
      ‖⟪ccsNtratCVec c s 3, ρ (ccsNtratCVec c s 3)⟫_ℂ‖ ^ 2 ≠ (1 - r₃) / 2 := by
  intro ρ; dsimp [ρ]
  rw [ccsNtratCVec_0, ccsNtratCVec_3, ← stdBasis_eq_mkTwoQubitVec.1,
    ← stdBasis_eq_mkTwoQubitVec.2.2.2, (perfCorrBlochDensity_entries r₁ r₂ r₃).1,
    (perfCorrBlochDensity_entries r₁ r₂ r₃).2.1, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- In `perfCorrBlochDensity r₁ r₂ r₃`, `ccsNtratCVec c s` (`‖c‖² + ‖s‖² = 1`) is weakly
commuting, a CCS, obeys LTP, and is deterministic (`L1997–2013`). -/
theorem ccsNtratCVec_properties {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) {c s : ℂ}
    (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    let φ := densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg
    let C := fun k ↦ projVec (ccsNtratCVec c s k)
    IsWeaklyCommuting φ stdEventA stdEventB C ∧ IsCCS φ stdEventA stdEventB C ∧
      ObeysLTP φ stdEventA stdEventB C ∧ IsDeterministicCCS φ stdEventA stdEventB C := by
  classical
  intro φ C; rcases densityState_ccsNtratCVec hr c s with ⟨_, hq1, hq2, _⟩
  have h10_comm := (ccsNtratCVec_triviality_and_commuting_iff (c := 1) (s := 0) (by simp)).2.2.2.mpr
    (.inr rfl)
  have hwcomm : IsWeaklyCommuting φ stdEventA stdEventB C := by
    rw [isWeaklyCommuting_iff]; intro k hk; fin_cases k
    exacts [isCommutingPartition_iff.mp h10_comm 0, absurd hq1 hk, absurd hq2 hk,
      isCommutingPartition_iff.mp h10_comm 3]
  rcases isCCS_of_weaklyCommuting_isAtomicPartition isStarProjection_stdEventA
    isStarProjection_stdEventB (isAtomicPartition_ccsNtratCVec hcs) hwcomm with ⟨hccs, hdet⟩
  refine ⟨hwcomm, hccs, obeysLTP_iff.mpr fun X hX ↦ (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (sum_pos_corners_of_isWeaklyCommuting isStarProjection_stdEventA isStarProjection_stdEventB
      commute_stdEvents (isCCS_iff.mp hccs).1 hwcomm hX), hdet⟩
  rw [condProb_apply, mul_div_cancel₀ _ (Finset.mem_filter.mp hk).2]

private lemma projVec_smul_of_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : ℂ} (hu : ‖u‖ = 1) (v : H) : projVec (u • v) = projVec v := by
  have hu1 : (starRingEnd ℂ) u * u = 1 := by rw [RCLike.conj_mul, hu]; norm_num
  ext z; rw [projVec_apply, projVec_apply, inner_smul_left, smul_smul]
  congr 1; linear_combination ⟪v, z⟫_ℂ * hu1

/-- Completeness of `\label{eq:CCSntratC}` (`L1973–1992`) holds under the sharp condition
`-1 < r₃ ∧ r₃ < 1` (equivalently `IsCorrelated`); see `not_complete_ccsNtratCVec_at_r3_eq_one` and
`not_complete_ccsNtratCVec_at_r3_eq_neg_one` for the boundary points `r₃ = ±1`. -/
theorem exists_ccsNtratCVec_of_atomic_ccs_obeysLTP {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) (hr₃ : -1 < r₃ ∧ r₃ < 1) {γ : Fin 4 → TwoQubitSpace}
    (hon : Orthonormal ℂ γ)
    (hccs : IsCCS (densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg)
      stdEventA stdEventB (fun k ↦ projVec (γ k)))
    (hltp : ObeysLTP (densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg)
      stdEventA stdEventB (fun k ↦ projVec (γ k))) :
    ∃ (c s : ℂ) (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ),
      ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 ∧ (∀ k, ‖u k‖ = 1) ∧
        (∀ k, γ (σ k) = u k • ccsNtratCVec c s k) ∧
        (∀ k, projVec (γ (σ k)) = projVec (ccsNtratCVec c s k)) := by
  classical
  let ρ := perfCorrBlochDensity r₁ r₂ r₃
  let φ := densityState ρ (isDensityOperator_perfCorrBlochDensity hr).nonneg
  have hperf := isPerfectlyCorrelated_perfCorrBlochDensity hr
  have hket := fun {k} hqk ↦ ket_eq_of_isPerfectlyCorrelated_of_obeysLTP_projVec
    (isDensityOperator_perfCorrBlochDensity hr).nonneg isStarProjection_stdEventA
    isStarProjection_stdEventB commute_stdEvents hon.1 hperf hccs hltp (k := k) hqk
  have he00_p : stdEventA * stdEventB = projVec (stdTwoQubitBasis (0, 0)) := by
    rw [← jointAtom_00, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def]
  have he11_p : (1 - stdEventA) * (1 - stdEventB) = projVec (stdTwoQubitBasis (1, 1)) := by
    rw [← jointAtom_11, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def]
  have horth01 : (stdEventA * stdEventB) * ((1 - stdEventA) * (1 - stdEventB)) = 0 ∧
      ((1 - stdEventA) * (1 - stdEventB)) * (stdEventA * stdEventB) = 0 := by
    rw [he00_p, he11_p, projVec_mul_projVec, projVec_mul_projVec,
      stdTwoQubitBasis.inner_eq_zero (by decide), stdTwoQubitBasis.inner_eq_zero (by decide)]
    exact ⟨zero_smul _ _, zero_smul _ _⟩
  have hex_eig {P Q : TwoQubitSpace →L[ℂ] TwoQubitSpace}
      (hP_mem : P ∈ jointAtomSet stdEventA stdEventB) (hφP : φ P ≠ 0)
      (hQ_sa : IsSelfAdjoint Q) (hQP : Q * P = 0)
      (hdich : ∀ {k}, ⟪γ k, ρ (γ k)⟫_ℂ ≠ 0 → P (γ k) = γ k ∨ Q (γ k) = γ k) :
      ∃ k : Fin 4, P (γ k) = γ k := by
    obtain ⟨k, hk_m, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((obeysLTP_iff.mp hltp P hP_mem).trans_ne hφP)
    have hqk : ⟪γ k, ρ (γ k)⟫_ℂ ≠ 0 := by
      have := (Finset.mem_filter.mp hk_m).2; rwa [densityState_projVec] at this
    refine (hdich hqk).elim (fun h ↦ ⟨k, h⟩) (fun hQ ↦ False.elim (hk_ne ?_))
    rw [condProb_projVec φ (γ k) P (Finset.mem_filter.mp hk_m).2]
    nth_rw 2 [← hQ]
    rw [show ⟪Q (γ k), P (γ k)⟫_ℂ = ⟪γ k, (Q * P) (γ k)⟫_ℂ by
      calc ⟪Q (γ k), P (γ k)⟫_ℂ
          = ⟪(ContinuousLinearMap.adjoint Q) (γ k), P (γ k)⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, hQ_sa.star_eq]
        _ = ⟪γ k, Q (P (γ k))⟫_ℂ := ContinuousLinearMap.adjoint_inner_left Q (P (γ k)) (γ k)
        _ = ⟪γ k, (Q * P) (γ k)⟫_ℂ := rfl,
      hQP, zero_apply, inner_zero_right, mul_zero]
  have h11_val : φ ((1 - stdEventA) * (1 - stdEventB)) = (((1 - r₃) / 2 : ℝ) : ℂ) := by
    rw [(phi_eq_of_isPerfectlyCorrelated (isQuantumState_densityState
      (isDensityOperator_perfCorrBlochDensity hr)) hperf).2.2.2.2.1,
      (densityState_perfCorrBlochDensity_atoms hr).1]; push_cast; ring
  have h00_sa : IsSelfAdjoint (stdEventA * stdEventB) := by
    rw [← jointAtom_00]
    exact (isStarProjection_jointAtom isStarProjection_stdEventA isStarProjection_stdEventB
      commute_stdEvents (0, 0)).isSelfAdjoint
  have h11_sa : IsSelfAdjoint ((1 - stdEventA) * (1 - stdEventB)) := by
    rw [← jointAtom_11]
    exact (isStarProjection_jointAtom isStarProjection_stdEventA isStarProjection_stdEventB
      commute_stdEvents (1, 1)).isSelfAdjoint
  obtain ⟨k₀, hk₀⟩ := hex_eig (mem_jointAtomSet_iff.mpr (.inl rfl))
    (by rw [(densityState_perfCorrBlochDensity_atoms hr).1];
        exact Complex.ofReal_ne_zero.mpr (by linarith)) h11_sa horth01.2 hket
  obtain ⟨k₃, hk₃⟩ := hex_eig (mem_jointAtomSet_iff.mpr (.inr (.inr (.inr rfl))))
    (by rw [h11_val]; exact Complex.ofReal_ne_zero.mpr (by linarith)) h00_sa horth01.1
    (fun hqk ↦ (hket hqk).symm)
  rw [he00_p, projVec_apply] at hk₀; rw [he11_p, projVec_apply] at hk₃
  let u₀ := ⟪stdTwoQubitBasis (0, 0), γ k₀⟫_ℂ; let u₃ := ⟪stdTwoQubitBasis (1, 1), γ k₃⟫_ℂ
  have hu₀_norm : ‖u₀‖ = 1 := by
    have := hon.1 k₀; rwa [← hk₀, norm_smul, stdTwoQubitBasis.norm_eq_one, mul_one] at this
  have hu₃_norm : ‖u₃‖ = 1 := by
    have := hon.1 k₃; rwa [← hk₃, norm_smul, stdTwoQubitBasis.norm_eq_one, mul_one] at this
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  have hu₃_ne : u₃ ≠ 0 := fun h0 ↦ by simp [h0] at hu₃_norm
  have hk03_ne : k₀ ≠ k₃ := fun hEq ↦ by
    subst hEq
    have h1 : ⟪γ k₀, γ k₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hon.1 k₀]; norm_num
    nth_rw 1 [← hk₀] at h1; nth_rw 2 [← hk₃] at h1
    rw [inner_smul_left, inner_smul_right, stdTwoQubitBasis.inner_eq_zero (by decide)] at h1
    norm_num at h1
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 k₀
  have hτ1_ne : τ₁ k₃ ≠ 0 := fun h ↦
    hk03_ne (by have h' := congrArg τ₁ h; simpa [τ₁] using h'.symm)
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 3 (τ₁ k₃)).trans τ₁
  have hσ0 : σ 0 = k₀ := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hτ1_ne.symm,
      Equiv.swap_apply_left]
  have hσ3 : σ 3 = k₃ := by rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  have hmid {m : Fin 4} (hm0 : m ≠ 0) (hm3 : m ≠ 3) :
      γ (σ m) = mkTwoQubitVec 0 ⟪stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 1, γ (σ m)⟫_ℂ
        ⟪stdQubitBasis 1 ⊗ₜ[ℂ] stdQubitBasis 0, γ (σ m)⟫_ℂ 0 := by
    have ho0 : ⟪γ (σ 0), γ (σ m)⟫_ℂ = 0 := hon.2 (σ.injective.ne hm0.symm)
    have ho3 : ⟪γ (σ 3), γ (σ m)⟫_ℂ = 0 := hon.2 (σ.injective.ne hm3.symm)
    rw [hσ0, ← hk₀, inner_smul_left] at ho0; rw [hσ3, ← hk₃, inner_smul_left] at ho3
    have hz0 := (mul_eq_zero.mp ho0).resolve_left (star_ne_zero.mpr hu₀_ne)
    have hz3 := (mul_eq_zero.mp ho3).resolve_left (star_ne_zero.mpr hu₃_ne)
    rw [stdTwoQubitBasis_apply] at hz0 hz3
    have h := eq_twoQubitVec stdQubitBasis stdQubitBasis (γ (σ m))
    rwa [hz0, hz3, ← mkTwoQubitVec_def] at h
  let c := ⟪stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 1, γ (σ 1)⟫_ℂ
  let s := ⟪stdQubitBasis 1 ⊗ₜ[ℂ] stdQubitBasis 0, γ (σ 1)⟫_ℂ
  let a := ⟪stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 1, γ (σ 2)⟫_ℂ
  let b := ⟪stdQubitBasis 1 ⊗ₜ[ℂ] stdQubitBasis 0, γ (σ 2)⟫_ℂ
  have hγ1 : γ (σ 1) = mkTwoQubitVec 0 c s 0 := hmid (by decide) (by decide)
  have hγ2 : γ (σ 2) = mkTwoQubitVec 0 a b 0 := hmid (by decide) (by decide)
  have hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) (hon.1 (σ 1))
    rw [hγ1, mkTwoQubitVec_def, norm_sq_twoQubitVec] at h; simpa using h
  have h12_orth : (starRingEnd ℂ) c * a + (starRingEnd ℂ) s * b = 0 := by
    have ho : ⟪γ (σ 1), γ (σ 2)⟫_ℂ = 0 := hon.2 (σ.injective.ne (by decide))
    rw [hγ1, hγ2, mkTwoQubitVec_def, mkTwoQubitVec_def, inner_twoQubitVec] at ho
    simpa [RCLike.star_def] using ho
  have hcs_alg : c * (starRingEnd ℂ) c + s * (starRingEnd ℂ) s = 1 := by
    rw [mul_comm c, mul_comm s, Complex.conj_mul', Complex.conj_mul']
    exact_mod_cast hcs
  let u₂ : ℂ := -s * a + c * b
  have hγ2_eq : γ (σ 2) = u₂ • ccsNtratCVec c s 2 := by
    rw [hγ2, ccsNtratCVec_2, smul_mkTwoQubitVec]; simp only [RCLike.star_def]
    have ha : a = u₂ * -(starRingEnd ℂ) s := by
      dsimp [u₂]; linear_combination -hcs_alg * a + c * h12_orth
    have hb : b = u₂ * (starRingEnd ℂ) c := by
      dsimp [u₂]; linear_combination -hcs_alg * b + s * h12_orth
    rw [mul_zero, ← ha, ← hb]
  have hu₂_norm : ‖u₂‖ = 1 := by
    have h := hon.1 (σ 2); rwa [hγ2_eq, norm_smul, (orthonormal_ccsNtratCVec hcs).1 2, mul_one] at h
  let u : Fin 4 → ℂ := fun | 0 => u₀ | 1 => 1 | 2 => u₂ | 3 => u₃
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by
    fin_cases k <;> simp [u, hu₀_norm, hu₂_norm, hu₃_norm]
  have hvec : ∀ k, γ (σ k) = u k • ccsNtratCVec c s k := fun k ↦ by
    fin_cases k
    · change γ (σ 0) = u₀ • ccsNtratCVec c s 0
      rw [hσ0, ← hk₀, ccsNtratCVec_0, ← stdBasis_eq_mkTwoQubitVec.1]
    · simp [u, hγ1]
    · exact hγ2_eq
    · change γ (σ 3) = u₃ • ccsNtratCVec c s 3
      rw [hσ3, ← hk₃, ccsNtratCVec_3, ← stdBasis_eq_mkTwoQubitVec.2.2.2]
  exact ⟨c, s, σ, u, hcs, hu_norm, hvec,
    fun k ↦ by rw [hvec k, projVec_smul_of_norm_eq_one (hu_norm k)]⟩

/-- Boundary counterexample at `r₃ = 1` (`L1973–1992`): `perfCorrBlochDensity 0 0 1` admits a
weakly commuting atomic CCS obeying LTP outside the family `ccsNtratCVec c s`. -/
theorem not_complete_ccsNtratCVec_at_r3_eq_one :
    let hball : (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 ≤ 1 := by norm_num
    let φ := densityState (perfCorrBlochDensity 0 0 1)
      (isDensityOperator_perfCorrBlochDensity hball).nonneg
    ∃ γ : Fin 4 → TwoQubitSpace,
      Orthonormal ℂ γ ∧
      IsAtomicPartition (fun k ↦ projVec (γ k)) ∧
      IsWeaklyCommuting φ stdEventA stdEventB (fun k ↦ projVec (γ k)) ∧
      IsCCS φ stdEventA stdEventB (fun k ↦ projVec (γ k)) ∧
      ObeysLTP φ stdEventA stdEventB (fun k ↦ projVec (γ k)) ∧
      ¬ ∃ (c s : ℂ) (σ : Equiv.Perm (Fin 4)), ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 ∧
        ∀ k, projVec (γ (σ k)) = projVec (ccsNtratCVec c s k) := by
  intro hball φ
  let t : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let γ : Fin 4 → TwoQubitSpace :=
    fun | 0 => mkTwoQubitVec 1 0 0 0 | 1 => mkTwoQubitVec 0 t 0 t
        | 2 => mkTwoQubitVec 0 t 0 (-t) | 3 => mkTwoQubitVec 0 0 1 0
  have hon : Orthonormal ℂ γ := by
    refine orthonormal_fin4_of_upper (fun k ↦ ?_)
      (by simp [γ, inner_twoQubitVec]) (by simp [γ, inner_twoQubitVec])
      (by simp [γ, inner_twoQubitVec]) (by simp [γ, inner_twoQubitVec])
      (by simp [γ, inner_twoQubitVec]) (by simp [γ, inner_twoQubitVec])
    fin_cases k <;> simp [γ, t, norm_sq_twoQubitVec, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      norm_num
  have hatom : IsAtomicPartition (fun k ↦ projVec (γ k)) :=
    isAtomicPartition_of_orthonormal_fin4 hon
  have h10_comm := (ccsNtratCVec_triviality_and_commuting_iff (c := 1) (s := 0) (by simp)).2.2.2.mpr
    (.inr rfl)
  have hwcomm : IsWeaklyCommuting φ stdEventA stdEventB (fun k ↦ projVec (γ k)) := by
    rw [isWeaklyCommuting_iff]; intro k hk
    have h0' (m : Fin 4) (hm : ⟪γ m, perfCorrBlochDensity 0 0 1 (γ m)⟫_ℂ = 0)
        (hkm : φ (projVec (γ m)) ≠ 0) : False :=
      hkm (by dsimp [φ]; rw [densityState_projVec, hm])
    fin_cases k
    · exact isCommutingPartition_iff.mp h10_comm 0
    · exact False.elim (h0' 1 (by
        dsimp [γ]; rw [perfCorrBlochDensity_mkTwoQubitVec]
        simp [mkTwoQubitVec_def, twoQubitVec_def]) hk)
    · exact False.elim (h0' 2 (by
        dsimp [γ]; rw [perfCorrBlochDensity_mkTwoQubitVec]
        simp [mkTwoQubitVec_def, twoQubitVec_def]) hk)
    · exact False.elim (h0' 3 (by
        dsimp [γ]; rw [perfCorrBlochDensity_mkTwoQubitVec]
        simp [mkTwoQubitVec_def, twoQubitVec_def]) hk)
  have hccs := (isCCS_of_weaklyCommuting_isAtomicPartition isStarProjection_stdEventA
    isStarProjection_stdEventB hatom hwcomm).1
  have hltp : ObeysLTP φ stdEventA stdEventB (fun k ↦ projVec (γ k)) :=
    obeysLTP_iff.mpr fun X hX ↦ (Finset.sum_congr rfl fun k hk ↦ by
      rw [condProb_apply, mul_div_cancel₀ _ (Finset.mem_filter.mp hk).2]).trans
      (sum_pos_corners_of_isWeaklyCommuting isStarProjection_stdEventA isStarProjection_stdEventB
        commute_stdEvents (isCCS_iff.mp hccs).1 hwcomm hX)
  refine ⟨γ, hon, hatom, hwcomm, hccs, hltp, ?_⟩
  rintro ⟨c, s, σ, -, hall⟩
  have h3 := congrArg (fun T : TwoQubitSpace →L[ℂ] TwoQubitSpace ↦
    ⟪mkTwoQubitVec 0 0 0 1, T (mkTwoQubitVec 0 0 0 1)⟫_ℂ) (hall 3)
  simp only [ccsNtratCVec_3, projVec_apply, inner_smul_right, mkTwoQubitVec_def,
    inner_twoQubitVec] at h3
  have ht2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, hs, one_div]
  generalize hj : σ 3 = j at h3
  fin_cases j <;>
    simp [γ, t, mkTwoQubitVec_def, inner_twoQubitVec, RCLike.star_def, Complex.conj_ofReal,
      ht2] at h3

/-- Boundary counterexample at `r₃ = -1` (`L1973–1992`): `perfCorrBlochDensity 0 0 (-1)` admits a
weakly commuting atomic CCS obeying LTP outside the family `ccsNtratCVec c s`. -/
theorem not_complete_ccsNtratCVec_at_r3_eq_neg_one :
    let hball : (0 : ℝ) ^ 2 + 0 ^ 2 + (-1) ^ 2 ≤ 1 := by norm_num
    let φ := densityState (perfCorrBlochDensity 0 0 (-1))
      (isDensityOperator_perfCorrBlochDensity hball).nonneg
    ∃ γ : Fin 4 → TwoQubitSpace,
      Orthonormal ℂ γ ∧
      IsAtomicPartition (fun k ↦ projVec (γ k)) ∧
      IsWeaklyCommuting φ stdEventA stdEventB (fun k ↦ projVec (γ k)) ∧
      IsCCS φ stdEventA stdEventB (fun k ↦ projVec (γ k)) ∧
      ObeysLTP φ stdEventA stdEventB (fun k ↦ projVec (γ k)) ∧
      ¬ ∃ (c s : ℂ) (σ : Equiv.Perm (Fin 4)), ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 ∧
        ∀ k, projVec (γ (σ k)) = projVec (ccsNtratCVec c s k) := by
  intro hball φ
  let t : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let γ : Fin 4 → TwoQubitSpace :=
    fun | 0 => mkTwoQubitVec t t 0 0 | 1 => mkTwoQubitVec t (-t) 0 0
        | 2 => mkTwoQubitVec 0 0 1 0 | 3 => mkTwoQubitVec 0 0 0 1
  have hon : Orthonormal ℂ γ := by
    refine orthonormal_fin4_of_upper (fun k ↦ ?_)
      (by simp [γ, inner_twoQubitVec]) (by simp [γ, inner_twoQubitVec])
      (by simp [γ, inner_twoQubitVec]) (by simp [γ, inner_twoQubitVec])
      (by simp [γ, inner_twoQubitVec]) (by simp [γ, inner_twoQubitVec])
    fin_cases k <;> simp [γ, t, norm_sq_twoQubitVec, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      norm_num
  have hatom : IsAtomicPartition (fun k ↦ projVec (γ k)) :=
    isAtomicPartition_of_orthonormal_fin4 hon
  have h10_comm := (ccsNtratCVec_triviality_and_commuting_iff (c := 1) (s := 0) (by simp)).2.2.2.mpr
    (.inr rfl)
  have hwcomm : IsWeaklyCommuting φ stdEventA stdEventB (fun k ↦ projVec (γ k)) := by
    rw [isWeaklyCommuting_iff]; intro k hk
    have h0' (m : Fin 4) (hm : ⟪γ m, perfCorrBlochDensity 0 0 (-1) (γ m)⟫_ℂ = 0)
        (hkm : φ (projVec (γ m)) ≠ 0) : False :=
      hkm (by dsimp [φ]; rw [densityState_projVec, hm])
    fin_cases k
    · exact False.elim (h0' 0 (by
        dsimp [γ]; rw [perfCorrBlochDensity_mkTwoQubitVec]
        simp [mkTwoQubitVec_def, twoQubitVec_def]) hk)
    · exact False.elim (h0' 1 (by
        dsimp [γ]; rw [perfCorrBlochDensity_mkTwoQubitVec]
        simp [mkTwoQubitVec_def, twoQubitVec_def]) hk)
    · exact False.elim (h0' 2 (by
        dsimp [γ]; rw [perfCorrBlochDensity_mkTwoQubitVec]
        simp [mkTwoQubitVec_def, twoQubitVec_def]) hk)
    · exact isCommutingPartition_iff.mp h10_comm 3
  have hccs := (isCCS_of_weaklyCommuting_isAtomicPartition isStarProjection_stdEventA
    isStarProjection_stdEventB hatom hwcomm).1
  have hltp : ObeysLTP φ stdEventA stdEventB (fun k ↦ projVec (γ k)) :=
    obeysLTP_iff.mpr fun X hX ↦ (Finset.sum_congr rfl fun k hk ↦ by
      rw [condProb_apply, mul_div_cancel₀ _ (Finset.mem_filter.mp hk).2]).trans
      (sum_pos_corners_of_isWeaklyCommuting isStarProjection_stdEventA isStarProjection_stdEventB
        commute_stdEvents (isCCS_iff.mp hccs).1 hwcomm hX)
  refine ⟨γ, hon, hatom, hwcomm, hccs, hltp, ?_⟩
  rintro ⟨c, s, σ, -, hall⟩
  have h0 := congrArg (fun T : TwoQubitSpace →L[ℂ] TwoQubitSpace ↦
    ⟪mkTwoQubitVec 1 0 0 0, T (mkTwoQubitVec 1 0 0 0)⟫_ℂ) (hall 0)
  simp only [ccsNtratCVec_0, projVec_apply, inner_smul_right, mkTwoQubitVec_def,
    inner_twoQubitVec] at h0
  have ht2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, hs, one_div]
  generalize hj : σ 0 = j at h0
  fin_cases j <;>
    simp [γ, t, mkTwoQubitVec_def, inner_twoQubitVec, RCLike.star_def, Complex.conj_ofReal,
      ht2] at h0

private lemma add_eq_zero_iff_of_nonneg_cpx {x y : ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y = 0 ↔ x = 0 ∧ y = 0 :=
  ⟨fun hxy ↦ ⟨le_antisymm ((le_add_of_nonneg_right hy).trans_eq hxy) hx,
    le_antisymm ((le_add_of_nonneg_left hx).trans_eq hxy) hy⟩,
   fun ⟨hx0, hy0⟩ ↦ by rw [hx0, hy0, add_zero]⟩

private lemma ccsNtratCVec_mid_projVec_eq_zero_iff
    (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ)
    {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    (φ (projVec (ccsNtratCVec c s 1)) = 0 ∧ φ (projVec (ccsNtratCVec c s 2)) = 0) ↔
      IsPerfectlyCorrelated φ stdEventA stdEventB := by
  have he00 : projVec (ccsNtratCVec c s 0) = stdEventA * stdEventB := by
    rw [← jointAtom_00, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def, stdBasis_eq_mkTwoQubitVec.1, ccsNtratCVec_0]
  have he11 : projVec (ccsNtratCVec c s 3) = (1 - stdEventA) * (1 - stdEventB) := by
    rw [← jointAtom_11, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def, stdBasis_eq_mkTwoQubitVec.2.2.2, ccsNtratCVec_3]
  have hpart := (isPartition_iff.mp (isAtomicPartition_iff.mp
    (isAtomicPartition_ccsNtratCVec hcs)).1).2.2
  rw [Fin.sum_univ_four, he00, he11] at hpart
  have hatom := sum_jointAtom stdEventA stdEventB
  rw [Fintype.sum_prod_type] at hatom
  simp only [Fin.sum_univ_two, jointAtom_00, jointAtom_01, jointAtom_10, jointAtom_11] at hatom
  have hφ1 := congrArg φ hpart
  have hφ2 := congrArg φ hatom
  simp only [map_add] at hφ1 hφ2
  have hsum_eq : φ (projVec (ccsNtratCVec c s 1)) + φ (projVec (ccsNtratCVec c s 2)) =
      φ (stdEventA * (1 - stdEventB)) + φ ((1 - stdEventA) * stdEventB) := by
    linear_combination hφ1 - hφ2
  have hq1 : 0 ≤ φ (projVec (ccsNtratCVec c s 1)) := map_nonneg φ (projVec_nonneg _)
  have hq2 : 0 ≤ φ (projVec (ccsNtratCVec c s 2)) := map_nonneg φ (projVec_nonneg _)
  have h01 : 0 ≤ φ (stdEventA * (1 - stdEventB)) := state_proj_nonneg φ
    (jointAtom_01 stdEventA stdEventB ▸ isStarProjection_jointAtom isStarProjection_stdEventA
      isStarProjection_stdEventB commute_stdEvents (0, 1))
  have h10 : 0 ≤ φ ((1 - stdEventA) * stdEventB) := state_proj_nonneg φ
    (jointAtom_10 stdEventA stdEventB ▸ isStarProjection_jointAtom isStarProjection_stdEventA
      isStarProjection_stdEventB commute_stdEvents (1, 0))
  rw [isPerfectlyCorrelated_iff_offDiag_eq_zero, ← add_eq_zero_iff_of_nonneg_cpx hq1 hq2,
    ← add_eq_zero_iff_of_nonneg_cpx h01 h10, hsum_eq]

/-- State-necessity characterization (`L2004–2005`) for `\label{eq:CCSntratC}`: when `c ≠ 0` and
`s ≠ 0` (`‖c‖² + ‖s‖² = 1`), `ccsNtratCVec c s` is a CCS of `stdEventA` and `stdEventB` in `φ`
iff `stdEventA` and `stdEventB` are perfectly correlated in `φ`. -/
theorem isCCS_ccsNtratCVec_iff_isPerfectlyCorrelated
    (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ)
    {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) (hc : c ≠ 0) (hs : s ≠ 0) :
    IsCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsNtratCVec c s k)) ↔
      IsPerfectlyCorrelated φ stdEventA stdEventB := by
  have hon := orthonormal_ccsNtratCVec hcs
  have hpart := (isAtomicPartition_iff.mp (isAtomicPartition_ccsNtratCVec hcs)).1
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hs2 : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  have hccs_iff : IsCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsNtratCVec c s k)) ↔
      φ (projVec (ccsNtratCVec c s 1)) = 0 ∧ φ (projVec (ccsNtratCVec c s 2)) = 0 := by
    rw [stdEventA_def, stdEventB_def,
      isCCS_twoQubit_atomic_iff_probDet stdQubitBasis stdQubitBasis hon.1,
      and_iff_right hpart]
    refine ⟨fun h ↦ ⟨by simpa [probDet_twoQubitVec, hc2, hs2] using h 1,
      by simpa [probDet_twoQubitVec, hc2, hs2] using h 2⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
    fin_cases k
    · simp [probDet_twoQubitVec]
    · exact fun hk ↦ absurd h1 hk
    · exact fun hk ↦ absurd h2 hk
    · simp [probDet_twoQubitVec]
  exact hccs_iff.trans (ccsNtratCVec_mid_projVec_eq_zero_iff φ hcs)

/-- Complex-parametrized rank-two nonatomic partition `\label{eq:CCS22ntratC}` (`L2026–2031`). -/
noncomputable def ccs22NtratC (c s : ℂ) : Fin 2 → (TwoQubitSpace →L[ℂ] TwoQubitSpace)
  | 0 => projVec (ccsNtratCVec c s 0) + projVec (ccsNtratCVec c s 1)
  | 1 => projVec (ccsNtratCVec c s 2) + projVec (ccsNtratCVec c s 3)

@[simp] lemma ccs22NtratC_0 (c s : ℂ) :
    ccs22NtratC c s 0 = projVec (ccsNtratCVec c s 0) + projVec (ccsNtratCVec c s 1) := by rfl
@[simp] lemma ccs22NtratC_1 (c s : ℂ) :
    ccs22NtratC c s 1 = projVec (ccsNtratCVec c s 2) + projVec (ccsNtratCVec c s 3) := by rfl

/-- Real-angle specialization `ccs22NtratC (cos(θ/2)) (sin(θ/2)) = ccs22Ntrat θ` (`L2033`). -/
theorem ccs22NtratC_cos_sin (θ : ℝ) :
    ccs22NtratC (Real.cos (θ / 2)) (Real.sin (θ / 2)) = ccs22Ntrat θ := by
  ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, ccs22NtratC_0, ccs22NtratC_1,
    ccs22Ntrat_0, ccs22Ntrat_1, ccsNtratCVec_cos_sin]

/-- Whenever `‖c‖² + ‖s‖² = 1`, `ccs22NtratC c s` is a non-atomic partition (`L2035`). -/
theorem isPartition_and_not_atomic_ccs22NtratC {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    IsPartition (ccs22NtratC c s) ∧ ¬ IsAtomicPartition (ccs22NtratC c s) := by
  have hatom4 := isAtomicPartition_ccsNtratCVec hcs
  have hpart : IsPartition (ccs22NtratC c s) := by
    convert isPartition_pair_of_fin4 (isAtomicPartition_iff.mp hatom4).1 using 1
    ext k; fin_cases k <;> rfl
  refine ⟨hpart, fun hatom ↦ ?_⟩
  rcases isPartition_iff.mp (isAtomicPartition_iff.mp hatom4).1 with ⟨hproj, horth, -⟩
  have hle : StarProjection.ProjLe (projVec (ccsNtratCVec c s 0)) (ccs22NtratC c s 0) := by
    rw [StarProjection.projLe_iff, ccs22NtratC_0, mul_add, (hproj 0).isIdempotentElem.eq,
      horth (by decide), add_zero]
  rcases ((isAtomicPartition_iff.mp hatom).2 0).eq_zero_or_eq_of_projLe (hproj 0) hle with h0 | heq
  · exact (isAtomicPartition_iff.mp hatom4).2 0 |>.ne_zero h0
  · rw [ccs22NtratC_0] at heq
    exact (isAtomicPartition_iff.mp hatom4).2 1 |>.ne_zero (add_eq_left.mp heq.symm)

private lemma densityState_corner_of_apply_zero {ρ : TwoQubitSpace →L[ℂ] TwoQubitSpace}
    (hρ : 0 ≤ ρ) {v w : TwoQubitSpace} (hw : ρ w = 0) (X : TwoQubitSpace →L[ℂ] TwoQubitSpace) :
    densityState ρ hρ ((projVec v + projVec w) * X * (projVec v + projVec w)) =
      densityState ρ hρ (projVec v * X * projVec v) := by
  have hρQ : ρ * projVec w = 0 := by
    ext z; change ρ (projVec w z) = 0; rw [projVec_apply, map_smul, hw, smul_zero]
  have hQρ : projVec w * ρ = 0 := by
    calc projVec w * ρ = star (ρ * projVec w) := by
          rw [star_mul, (isSelfAdjoint_projVec w).star_eq, (IsSelfAdjoint.of_nonneg hρ).star_eq]
      _ = 0 := by rw [hρQ, star_zero]
  have htr_r (Y : TwoQubitSpace →L[ℂ] TwoQubitSpace) : densityState ρ hρ (Y * projVec w) = 0 := by
    rw [densityState_apply, show (ρ * (Y * projVec w)).toLinearMap =
      (ρ * Y).toLinearMap * (projVec w).toLinearMap from rfl, LinearMap.trace_mul_comm,
      show (projVec w).toLinearMap * (ρ * Y).toLinearMap = ((projVec w * ρ) * Y).toLinearMap
        from rfl, hQρ, zero_mul]; simp
  have htr_l : densityState ρ hρ (projVec w * X * projVec v) = 0 := by
    rw [densityState_apply, ← mul_assoc, ← mul_assoc, hρQ, zero_mul, zero_mul]; simp
  rw [add_mul, add_mul, mul_add, mul_add, map_add, map_add, map_add, htr_r, htr_r, htr_l,
    add_zero, add_zero, add_zero]

/-- Probabilities, `IsCCS`, `ObeysLTP`, and `IsDeterministicCCS` for `ccs22NtratC c s` in
`perfCorrBlochDensity r₁ r₂ r₃` (`L2029`, `L2035–2047`). -/
theorem ccs22NtratC_properties {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) {c s : ℂ}
    (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    let φ := densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg
    φ (ccs22NtratC c s 0) = (((1 + r₃) / 2 : ℝ) : ℂ) ∧
      φ (ccs22NtratC c s 1) = (((1 - r₃) / 2 : ℝ) : ℂ) ∧
      IsCCS φ stdEventA stdEventB (ccs22NtratC c s) ∧
      ObeysLTP φ stdEventA stdEventB (ccs22NtratC c s) ∧
      IsDeterministicCCS φ stdEventA stdEventB (ccs22NtratC c s) := by
  intro φ; have hρ := (isDensityOperator_perfCorrBlochDensity hr).nonneg
  rcases densityState_ccsNtratCVec hr c s with ⟨hq0, hq1, hq2, hq3⟩
  have hp0 : φ (ccs22NtratC c s 0) = (((1 + r₃) / 2 : ℝ) : ℂ) := by
    rw [ccs22NtratC_0, map_add, hq0, hq1, add_zero]
  have hp1 : φ (ccs22NtratC c s 1) = (((1 - r₃) / 2 : ℝ) : ℂ) := by
    rw [ccs22NtratC_1, map_add, hq2, hq3, zero_add]
  have hpart := (isPartition_and_not_atomic_ccs22NtratC hcs).1
  have hc0 (X) : φ (ccs22NtratC c s 0 * X * ccs22NtratC c s 0) =
      φ (projVec (ccsNtratCVec c s 0) * X * projVec (ccsNtratCVec c s 0)) :=
    densityState_corner_of_apply_zero hρ (perfCorrBlochDensity_ccsNtratCVec_zero r₁ r₂ r₃ c s).1 X
  have hc1 (X) : φ (ccs22NtratC c s 1 * X * ccs22NtratC c s 1) =
      φ (projVec (ccsNtratCVec c s 3) * X * projVec (ccsNtratCVec c s 3)) := by
    rw [ccs22NtratC_1, add_comm]
    exact densityState_corner_of_apply_zero hρ
      (perfCorrBlochDensity_ccsNtratCVec_zero r₁ r₂ r₃ c s).2 X
  rcases ccsNtratCVec_properties hr hcs with ⟨-, hccs4, hltp4, -⟩
  have hccs : IsCCS φ stdEventA stdEventB (ccs22NtratC c s) := by
    rw [isCCS_iff]; refine ⟨hpart, fun k hk ↦ ?_⟩; fin_cases k
    · simpa only [Fin.zero_eta, condProb_apply, hc0, hp0, ← hq0] using
        (isCCS_iff.mp hccs4).2 0 (by rwa [hq0, ← hp0])
    · simpa only [Fin.mk_one, condProb_apply, hc1, hp1, ← hq3] using
        (isCCS_iff.mp hccs4).2 3 (by rwa [hq3, ← hp1])
  have hltp : ObeysLTP φ stdEventA stdEventB (ccs22NtratC c s) := by
    rw [obeysLTP_iff_condExpect isStarProjection_stdEventA isStarProjection_stdEventB
      commute_stdEvents hpart]; intro X hX
    have h4 := (obeysLTP_iff_condExpect isStarProjection_stdEventA isStarProjection_stdEventB
      commute_stdEvents (isCCS_iff.mp hccs4).1).mp hltp4 X hX
    rw [condExpect_apply, map_sum, Fin.sum_univ_two, hc0, hc1]
    rw [condExpect_apply, map_sum, Fin.sum_univ_four] at h4
    have hz (i : Fin 4) (hi : perfCorrBlochDensity r₁ r₂ r₃ (ccsNtratCVec c s i) = 0) :
        φ (projVec (ccsNtratCVec c s i) * X * projVec (ccsNtratCVec c s i)) = 0 := by
      rw [projVec_mul_mul_projVec, map_smul, show φ (projVec _) = 0 by
        dsimp [φ]; rw [densityState_projVec, hi, inner_zero_right], smul_zero]
    rwa [hz 1 (perfCorrBlochDensity_ccsNtratCVec_zero r₁ r₂ r₃ c s).1,
      hz 2 (perfCorrBlochDensity_ccsNtratCVec_zero r₁ r₂ r₃ c s).2, add_zero, add_zero] at h4
  exact ⟨hp0, hp1, hccs, hltp,
    isDeterministicCCS_of_isPerfectlyCorrelated_of_obeysLTP isStarProjection_stdEventA
      isStarProjection_stdEventB commute_stdEvents (isPerfectlyCorrelated_perfCorrBlochDensity hr)
      hccs hltp⟩

private lemma stdEventA_mk (a b c d : ℂ) :
    stdEventA (mkTwoQubitVec a b c d) = mkTwoQubitVec a b 0 0 := by
  rw [stdEventA_def, twoQubitLeftEvent_eq_sum, add_apply, projVec_apply, projVec_apply,
    mkTwoQubitVec_def a, inner_basis_twoQubitVec_00, inner_basis_twoQubitVec_01]
  simp [mkTwoQubitVec_def, twoQubitVec_def]

private lemma not_commute_stdEventA_ccs22NtratC {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1)
    (hc : c ≠ 0) (hs : s ≠ 0) (k : Fin 2) : ¬ Commute stdEventA (ccs22NtratC c s k) := by
  have hnot0 : ¬ Commute stdEventA (ccs22NtratC c s 0) := fun hcomm ↦ by
    have happ := congrArg (fun T : TwoQubitSpace →L[ℂ] TwoQubitSpace ↦
      ⟪stdQubitBasis 1 ⊗ₜ[ℂ] stdQubitBasis 0, T (mkTwoQubitVec 0 1 0 0)⟫_ℂ) hcomm.eq
    have hC0e01 : ccs22NtratC c s 0 (mkTwoQubitVec 0 1 0 0) =
        mkTwoQubitVec 0 (star c * c) (star c * s) 0 := by
      rw [ccs22NtratC_0, add_apply, projVec_apply, projVec_apply, ccsNtratCVec_0, ccsNtratCVec_1,
        mkTwoQubitVec_def 1, mkTwoQubitVec_def 0 c, mkTwoQubitVec_def 0 1, inner_twoQubitVec,
        inner_twoQubitVec, ← mkTwoQubitVec_def, ← mkTwoQubitVec_def, smul_mkTwoQubitVec,
        smul_mkTwoQubitVec, add_mkTwoQubitVec]; simp
    change ⟪_, stdEventA (ccs22NtratC c s 0 _)⟫_ℂ = ⟪_, ccs22NtratC c s 0 (stdEventA _)⟫_ℂ at happ
    rw [hC0e01, stdEventA_mk, stdEventA_mk, hC0e01, mkTwoQubitVec_def, mkTwoQubitVec_def,
      inner_basis_twoQubitVec_10, inner_basis_twoQubitVec_10] at happ
    exact mul_ne_zero (star_ne_zero.mpr hc) hs happ.symm
  fin_cases k
  · exact hnot0
  · intro hcomm1
    have hsum := (isPartition_iff.mp (isPartition_and_not_atomic_ccs22NtratC hcs).1).2.2
    rw [Fin.sum_univ_two] at hsum
    exact hnot0 ((eq_sub_of_add_eq hsum) ▸ (Commute.one_right stdEventA).sub_right hcomm1)

/-- Commutativity, weak triviality, and weak-commutativity characterizations (`L2034`, `L2040–2043`)
for `ccs22NtratC c s`: all three hold iff `c = 0 ∨ s = 0`. -/
theorem ccs22NtratC_commuting_and_triviality_iff {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    let φ := densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg
    (IsCommutingPartition stdEventA stdEventB (ccs22NtratC c s) ↔ c = 0 ∨ s = 0) ∧
      (IsWeaklyTrivialCCS stdEventA stdEventB (ccs22NtratC c s) ↔ c = 0 ∨ s = 0) ∧
      (IsWeaklyCommuting φ stdEventA stdEventB (ccs22NtratC c s) ↔ c = 0 ∨ s = 0) := by
  intro φ
  have hbin_eq : (c = 0 → ccs22NtratC c s = binaryEventPartition stdEventB) ∧
      (s = 0 → ccs22NtratC c s = binaryEventPartition stdEventA) := by
    have hpart := (isPartition_iff.mp (isPartition_and_not_atomic_ccs22NtratC hcs).1).2.2
    rw [Fin.sum_univ_two] at hpart
    have h1_sub : ccs22NtratC c s 1 = 1 - ccs22NtratC c s 0 :=
      eq_sub_of_add_eq ((add_comm (ccs22NtratC c s 1) (ccs22NtratC c s 0)).trans hpart)
    refine ⟨fun hc0 ↦ ?_, fun hs0 ↦ ?_⟩
    · subst hc0; simp only [norm_zero, zero_pow two_ne_zero, zero_add] at hcs
      have h0 : ccs22NtratC 0 s 0 = stdEventB := by
        rw [ccs22NtratC_0, ccsNtratCVec_0, ccsNtratCVec_1, stdEventB_def, twoQubitRightEvent_eq_sum,
          show mkTwoQubitVec 0 0 s 0 = s • (stdQubitBasis 1 ⊗ₜ[ℂ] stdQubitBasis 0) by
            simp [mkTwoQubitVec_def, twoQubitVec_def],
          projVec_smul_of_norm_eq_one (by nlinarith [norm_nonneg s]),
          ← stdTwoQubitBasis_apply (0, 0), stdBasis_eq_mkTwoQubitVec.1]
      ext k; fin_cases k <;> simp [h1_sub, h0]
    · subst hs0; simp only [norm_zero, zero_pow two_ne_zero, add_zero] at hcs
      have h0 : ccs22NtratC c 0 0 = stdEventA := by
        rw [ccs22NtratC_0, ccsNtratCVec_0, ccsNtratCVec_1, stdEventA_def, twoQubitLeftEvent_eq_sum,
          show mkTwoQubitVec 0 c 0 0 = c • (stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 1) by
            simp [mkTwoQubitVec_def, twoQubitVec_def],
          projVec_smul_of_norm_eq_one (by nlinarith [norm_nonneg c]),
          ← stdTwoQubitBasis_apply (0, 0), stdBasis_eq_mkTwoQubitVec.1]
      ext k; fin_cases k <;> simp [h1_sub, h0]
  have hcomm_of_or (h0 : c = 0 ∨ s = 0) :
      IsCommutingPartition stdEventA stdEventB (ccs22NtratC c s) := by
    rw [isCommutingPartition_iff]; rcases h0 with hc0 | hs0
    · rw [hbin_eq.1 hc0]; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, binaryEventPartition_zero, binaryEventPartition_one]
      exacts [⟨commute_stdEvents, Commute.refl _⟩,
        ⟨(Commute.one_right stdEventA).sub_right commute_stdEvents,
          (Commute.one_right stdEventB).sub_right (Commute.refl _)⟩]
    · rw [hbin_eq.2 hs0]; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, binaryEventPartition_zero, binaryEventPartition_one]
      exacts [⟨Commute.refl _, commute_stdEvents.symm⟩,
        ⟨(Commute.one_right stdEventA).sub_right (Commute.refl _),
          (Commute.one_right stdEventB).sub_right commute_stdEvents.symm⟩]
  have hwcomm_imp (hw : IsWeaklyCommuting φ stdEventA stdEventB (ccs22NtratC c s)) :
      c = 0 ∨ s = 0 := by
    by_contra! hne; rcases ccs22NtratC_properties hr hcs with ⟨hp0, hp1, -⟩
    have hsum1 : φ (ccs22NtratC c s 0) + φ (ccs22NtratC c s 1) = 1 := by
      rw [hp0, hp1]; push_cast; ring
    by_cases hz0 : φ (ccs22NtratC c s 0) = 0
    · have hz1 : φ (ccs22NtratC c s 1) ≠ 0 := by
        rw [hz0, zero_add] at hsum1; exact hsum1 ▸ one_ne_zero
      exact not_commute_stdEventA_ccs22NtratC hcs hne.1 hne.2 1
        (isWeaklyCommuting_iff.mp hw 1 hz1).1
    · exact not_commute_stdEventA_ccs22NtratC hcs hne.1 hne.2 0
        (isWeaklyCommuting_iff.mp hw 0 hz0).1
  have hwtriv_iff : IsWeaklyTrivialCCS stdEventA stdEventB (ccs22NtratC c s) ↔ c = 0 ∨ s = 0 := by
    refine ⟨fun hwt ↦ ?_, fun h0 ↦ h0.elim
      (fun hc0 ↦ hbin_eq.1 hc0 ▸ isWeaklyTrivialCCS_binary_right isStarProjection_stdEventB)
      (fun hs0 ↦ hbin_eq.2 hs0 ▸ isWeaklyTrivialCCS_binary_left isStarProjection_stdEventA)⟩
    let ψ := ccsNtratCVec c s 1; have hψ : ‖ψ‖ = 1 := (orthonormal_ccsNtratCVec hcs).1 1
    have hψ1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
    have hC0ψ : ccs22NtratC c s 0 ψ = ψ := by
      rw [ccs22NtratC_0, add_apply, projVec_apply, projVec_apply,
        (orthonormal_ccsNtratCVec hcs).2 (by decide : (0 : Fin 4) ≠ 1), zero_smul, zero_add,
        hψ1, one_smul]
    have hscr := (isCCS_pureState_iff_original.mp
      ((isWeaklyTrivialCCS_iff.mp hwt).2 (pureState ψ) (isQuantumState_pureState hψ))).2 0
      (by rw [hC0ψ, hψ]; norm_num)
    rw [hC0ψ, hψ] at hscr; simp only [one_pow, Complex.ofReal_one, div_one] at hscr
    rw [show ⟪ψ, (stdEventA * stdEventB) ψ⟫_ℂ = 0 by
          rw [← jointAtom_00, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
            inner_projVec_twoQubitBasis]; simp [ψ],
        show ⟪ψ, stdEventA ψ⟫_ℂ = (‖c‖ ^ 2 : ℂ) by
          rw [stdEventA_def, inner_twoQubitLeftEvent]; simp [ψ],
        show ⟪ψ, stdEventB ψ⟫_ℂ = (‖s‖ ^ 2 : ℂ) by
          rw [stdEventB_def, inner_twoQubitRightEvent]; simp [ψ]] at hscr
    have h0' : ‖c‖ ^ 2 * ‖s‖ ^ 2 = 0 := by exact_mod_cast hscr.symm
    simpa [sq_eq_zero_iff] using h0'
  exact ⟨⟨fun hc ↦ hwcomm_imp (hc.isWeaklyCommuting φ), hcomm_of_or⟩, hwtriv_iff,
    ⟨hwcomm_imp, fun h0 ↦ (hcomm_of_or h0).isWeaklyCommuting φ⟩⟩

/-- Refutation of Table 1, row 14 (`\label{tab:examples}`, line 2148) and concrete nonatomic
counterexample to Proposition 16 (`L2020–2023`). -/
theorem not_isWeaklyCommuting_ccs22NtratC {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1)
    {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) (hc : c ≠ 0) (hs : s ≠ 0) :
    ¬ IsWeaklyCommuting (densityState (perfCorrBlochDensity r₁ r₂ r₃)
        (isDensityOperator_perfCorrBlochDensity hr).nonneg) stdEventA stdEventB
        (ccs22NtratC c s) := by
  rw [(ccs22NtratC_commuting_and_triviality_iff hr hcs).2.2]
  rintro (rfl | rfl); exacts [hc rfl, hs rfl]

private lemma projVec_add_corner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v e : H} (hu : ⟪e, u⟫_ℂ = 0) (hv : ⟪e, v⟫_ℂ = 0) :
    (projVec u + projVec v) * projVec e * (projVec u + projVec v) = 0 := by
  have hue : projVec u * projVec e = 0 := by
    rw [projVec_mul_projVec, inner_eq_zero_symm.mpr hu, zero_smul]
  have hve : projVec v * projVec e = 0 := by
    rw [projVec_mul_projVec, inner_eq_zero_symm.mpr hv, zero_smul]
  rw [add_mul, hue, hve, add_zero, zero_mul]

private lemma projVec_add_corner_eq_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v e : H} (hu : ⟪e, u⟫_ℂ = 0) :
    (projVec u + projVec v) * projVec e * (projVec u + projVec v) =
      ⟪v, projVec e v⟫_ℂ • projVec v := by
  have hue : projVec u * projVec e = 0 := by
    rw [projVec_mul_projVec, inner_eq_zero_symm.mpr hu, zero_smul]
  have heu : projVec e * projVec u = 0 := by
    rw [projVec_mul_projVec, hu, zero_smul]
  calc (projVec u + projVec v) * projVec e * (projVec u + projVec v)
      = (projVec u * projVec e + projVec v * projVec e) * (projVec u + projVec v) := by
          rw [add_mul]
    _ = (projVec v * projVec e) * projVec u + projVec v * projVec e * projVec v := by
          rw [hue, zero_add, mul_add]
    _ = projVec v * (projVec e * projVec u) + projVec v * projVec e * projVec v := by
          rw [mul_assoc]
    _ = ⟪v, projVec e v⟫_ℂ • projVec v := by
          rw [heu, mul_zero, zero_add, projVec_mul_mul_projVec]

private lemma ccs_balanced_sum_proj_iff
    (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ)
    {P Q R : TwoQubitSpace →L[ℂ] TwoQubitSpace}
    (E₀₀ E₁₁ : TwoQubitSpace →L[ℂ] TwoQubitSpace)
    {E₀₁ E₁₀ : TwoQubitSpace →L[ℂ] TwoQubitSpace}
    (hP : P = Q + R) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hdiag : P * E₀₀ * P = 0 ∨ P * E₁₁ * P = 0)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h01 : P * E₀₁ * P = a • Q) (h10 : P * E₁₀ * P = b • Q) :
    (φ P ≠ 0 →
        condProb φ P E₀₀ * condProb φ P E₁₁ = condProb φ P E₀₁ * condProb φ P E₁₀) ↔
      φ Q = 0 := by
  have hne_iff (hPne : φ P ≠ 0) :
      (condProb φ P E₀₀ * condProb φ P E₁₁ = condProb φ P E₀₁ * condProb φ P E₁₀) ↔
        φ Q = 0 := by
    have hL : condProb φ P E₀₀ * condProb φ P E₁₁ = 0 := by
      rcases hdiag with h0 | h1
      · rw [condProb_apply, h0, map_zero, zero_div, zero_mul]
      · rw [condProb_apply (X := E₁₁), h1, map_zero, zero_div, mul_zero]
    have hR' : condProb φ P E₀₁ * condProb φ P E₁₀ = (a * b) * (φ Q / φ P) ^ 2 := by
      rw [condProb_apply, condProb_apply, h01, h10, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hL, hR', eq_comm, mul_eq_zero, sq_eq_zero_iff, div_eq_zero_iff]
    simp [ha, hb, hPne]
  refine ⟨fun himp ↦ ?_, fun hQ0 hPne ↦ (hne_iff hPne).mpr hQ0⟩
  by_cases hP0 : φ P = 0
  · have hsum : φ Q + φ R = 0 := by rw [← map_add, ← hP, hP0]
    exact (add_eq_zero_iff_of_nonneg_cpx (map_nonneg φ hQ) (map_nonneg φ hR)).mp hsum |>.1
  · exact (hne_iff hP0).mp (himp hP0)

/-- State-necessity characterization (`L2040–2041`) for `\label{eq:CCS22ntratC}`: when `c ≠ 0` and
`s ≠ 0` (`‖c‖² + ‖s‖² = 1`), `ccs22NtratC c s` is a CCS of `stdEventA` and `stdEventB` in `φ`
iff `stdEventA` and `stdEventB` are perfectly correlated in `φ`. -/
theorem isCCS_ccs22NtratC_iff_isPerfectlyCorrelated
    (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ)
    {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) (hc : c ≠ 0) (hs : s ≠ 0) :
    IsCCS φ stdEventA stdEventB (ccs22NtratC c s) ↔
      IsPerfectlyCorrelated φ stdEventA stdEventB := by
  have he00 : stdEventA * stdEventB = projVec (stdTwoQubitBasis (0, 0)) := by
    rw [← jointAtom_00, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def]
  have he01 : stdEventA * (1 - stdEventB) = projVec (stdTwoQubitBasis (0, 1)) := by
    rw [← jointAtom_01, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def]
  have he10 : (1 - stdEventA) * stdEventB = projVec (stdTwoQubitBasis (1, 0)) := by
    rw [← jointAtom_10, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def]
  have he11 : (1 - stdEventA) * (1 - stdEventB) = projVec (stdTwoQubitBasis (1, 1)) := by
    rw [← jointAtom_11, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def]
  have hc2 : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  have hs2 : ((‖s‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs))
  have h0_11 : ccs22NtratC c s 0 * ((1 - stdEventA) * (1 - stdEventB)) * ccs22NtratC c s 0 = 0 := by
    rw [ccs22NtratC_0, he11]
    exact projVec_add_corner_eq_zero
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_0, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_11])
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_1, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_11])
  have h0_01 : ccs22NtratC c s 0 * (stdEventA * (1 - stdEventB)) * ccs22NtratC c s 0 =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • projVec (ccsNtratCVec c s 1) := by
    rw [ccs22NtratC_0, he01, projVec_add_corner_eq_right
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_0, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_01]),
      stdTwoQubitBasis_def, inner_projVec_twoQubitBasis, ccsNtratCVec_1, mkTwoQubitVec_def,
      inner_basis_twoQubitVec_01]; push_cast; rfl
  have h0_10 : ccs22NtratC c s 0 * ((1 - stdEventA) * stdEventB) * ccs22NtratC c s 0 =
      ((‖s‖ ^ 2 : ℝ) : ℂ) • projVec (ccsNtratCVec c s 1) := by
    rw [ccs22NtratC_0, he10, projVec_add_corner_eq_right
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_0, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_10]),
      stdTwoQubitBasis_def, inner_projVec_twoQubitBasis, ccsNtratCVec_1, mkTwoQubitVec_def,
      inner_basis_twoQubitVec_10]; push_cast; rfl
  have h1_00 : ccs22NtratC c s 1 * (stdEventA * stdEventB) * ccs22NtratC c s 1 = 0 := by
    rw [ccs22NtratC_1, he00]
    exact projVec_add_corner_eq_zero
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_2, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_00])
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_3, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_00])
  have h1_01 : ccs22NtratC c s 1 * (stdEventA * (1 - stdEventB)) * ccs22NtratC c s 1 =
      ((‖s‖ ^ 2 : ℝ) : ℂ) • projVec (ccsNtratCVec c s 2) := by
    rw [ccs22NtratC_1, add_comm, he01, projVec_add_corner_eq_right
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_3, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_01]),
      stdTwoQubitBasis_def, inner_projVec_twoQubitBasis, ccsNtratCVec_2, mkTwoQubitVec_def,
      inner_basis_twoQubitVec_01, norm_neg, norm_star]; push_cast; rfl
  have h1_10 : ccs22NtratC c s 1 * ((1 - stdEventA) * stdEventB) * ccs22NtratC c s 1 =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • projVec (ccsNtratCVec c s 2) := by
    rw [ccs22NtratC_1, add_comm, he10, projVec_add_corner_eq_right
      (by rw [stdTwoQubitBasis_apply, ccsNtratCVec_3, mkTwoQubitVec_def,
        inner_basis_twoQubitVec_10]),
      stdTwoQubitBasis_def, inner_projVec_twoQubitBasis, ccsNtratCVec_2, mkTwoQubitVec_def,
      inner_basis_twoQubitVec_10, norm_star]; push_cast; rfl
  have hk0 := ccs_balanced_sum_proj_iff φ (stdEventA * stdEventB)
    ((1 - stdEventA) * (1 - stdEventB)) (by rw [ccs22NtratC_0, add_comm])
    (projVec_nonneg _) (projVec_nonneg _) (.inr h0_11) hc2 hs2 h0_01 h0_10
  have hk1 := ccs_balanced_sum_proj_iff φ (stdEventA * stdEventB)
    ((1 - stdEventA) * (1 - stdEventB)) (ccs22NtratC_1 c s)
    (projVec_nonneg _) (projVec_nonneg _) (.inl h1_00) hs2 hc2 h1_01 h1_10
  rw [isCCS_iff_balanced, and_iff_right (isPartition_and_not_atomic_ccs22NtratC hcs).1,
    Fin.forall_fin_two, hk0, hk1]
  exact ccsNtratCVec_mid_projVec_eq_zero_iff φ hcs

end PerfectCorrelationExamples
end Papers.arxiv_2411_05468
