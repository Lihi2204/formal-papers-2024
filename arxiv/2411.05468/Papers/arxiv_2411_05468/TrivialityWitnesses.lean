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

public import Papers.arxiv_2411_05468.TwoQubitFamilies

/-!
# Section 3.2 Atomic Common-Cause Families (Examples 1–6) and Classical Witnesses

Formalizes Corollary 3's classical diagonal witness (`diagAtomicPartition`), Table 1 row 1
(`binary_stdEventA_properties`), Bell state entanglement & correlation bounds (`bell0Vec`),
non-strong-triviality (`not_isStronglyTrivialCCS_triv_partitions`), and Section 3.2 Examples 1–6
(`ccsClassVec`, `ccsGaborVec`, `ccsClassUVec`, `ccsTwistVec`, `ccsBellVec`, `ccsHyperVec`,
`ccsNtratVec`, `ccsNtratUVec`) of Gábor Hofer-Szabó and Szilárd Szalay,
*Noncommuting common causes revisited* (`arXiv:2411.05468v1`).

## Source correspondence
* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{cor:classatomicCCSstriv}`,
  `L895–1125`.

## Formalization Notes
* Prop. 2: `ccsNtratVec (π / 2)` weakly commutes wrt
  `pureState bell0Vec`, yet fails screening-off in `pureState (ccsNtratVec (π / 2) 1)`.
* Sec. 3.2, Ex. 6 (`L1113`): `probDet ... (ccsNtratUVec θ 1/2) = ± cos(θ/2) sin(θ/2) / 2`.
-/

public section
open scoped ComplexOrder InnerProductSpace TensorProduct
namespace Papers.arxiv_2411_05468
open TensorProduct VonNeumannAlgebra

private lemma and_of_pair {A B : Prop} (ha : A) (hb : A → B) : A ∧ B := ⟨ha, hb ha⟩

private lemma inv_sqrt2_sq_eq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hs, one_div]

private lemma cs_zero_iff_pi {θ : ℝ} :
    Real.cos (θ / 2) * Real.sin (θ / 2) = 0 ↔ ∃ m : ℤ, θ = m * Real.pi := by
  have h2 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
  rw [← (Real.sin_eq_zero_iff.trans (exists_congr fun _ ↦ eq_comm)), h2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every quantum state assigns nonzero probability to at least one element of a partition. -/
lemma exists_ne_zero_in_state {K : Type*} [Fintype K] {N : Type*} [CStarAlgebra N] [PartialOrder N]
    {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ) {C : K → N} (hC : IsPartition C) :
    ∃ k, φ (C k) ≠ 0 := by
  by_contra! hall
  have h1 : φ (∑ k, C k) = 1 := by rw [(isPartition_iff.mp hC).2.2, isQuantumState_iff.mp hφ]
  rw [map_sum, Finset.sum_eq_zero fun k _ ↦ hall k] at h1; exact zero_ne_one h1

/-- A 2-element partition `C` with `C 0 = E` coincides with `binaryEventPartition E`. -/
lemma eq_binaryEventPartition {N : Type*} [CStarAlgebra N] {C : Fin 2 → N}
    (hC : IsPartition C) {E : N} (h0 : C 0 = E) : C = binaryEventPartition E := by
  have hsum := (isPartition_iff.mp hC).2.2; rw [Fin.sum_univ_two, h0] at hsum; funext k
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, binaryEventPartition_zero,
    binaryEventPartition_one, h0, eq_sub_of_add_eq' hsum]

/-- Coordinatewise equality criterion for `mkTwoQubitVec`. -/
lemma mkTwoQubitVec_eq_iff {a0 a1 a2 a3 b0 b1 b2 b3 : ℂ} :
    mkTwoQubitVec a0 a1 a2 a3 = mkTwoQubitVec b0 b1 b2 b3 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩
  have hc (i j : Fin 2) := congrArg (fun v ↦ ⟪stdQubitBasis i ⊗ₜ[ℂ] stdQubitBasis j, v⟫_ℂ) h
  exact ⟨by simpa only [mkTwoQubitVec_def, inner_basis_twoQubitVec_00] using hc 0 0,
    by simpa only [mkTwoQubitVec_def, inner_basis_twoQubitVec_01] using hc 0 1,
    by simpa only [mkTwoQubitVec_def, inner_basis_twoQubitVec_10] using hc 1 0,
    by simpa only [mkTwoQubitVec_def, inner_basis_twoQubitVec_11] using hc 1 1⟩

/-- The zero two-qubit vector expressed via `mkTwoQubitVec`. -/
lemma mkTwoQubitVec_zero : mkTwoQubitVec 0 0 0 0 = 0 := by
  simp only [mkTwoQubitVec_def, twoQubitVec_def, zero_smul, add_zero]

private lemma qubit_lin_tmul (a0 a1 b0 b1 : ℂ) :
    (a0 • qubitKet0 + a1 • qubitKet1) ⊗ₜ[ℂ] (b0 • qubitKet0 + b1 • qubitKet1) =
      mkTwoQubitVec (a0 * b0) (a0 * b1) (a1 * b0) (a1 * b1) := by
  rw [eq_twoQubitVec stdQubitBasis stdQubitBasis (_ ⊗ₜ[ℂ] _), mkTwoQubitVec_def]
  congr 1 <;> simp only [qubitKet0_def, qubitKet1_def, inner_tmul, inner_add_right,
    inner_smul_right, stdQubitBasis.inner_eq_one,
    stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_one, add_zero,
    zero_add]

/-- Action of `stdEventA` on `mkTwoQubitVec a b c d`. -/
lemma stdEventA_mkTwoQubitVec (a b c d : ℂ) :
    stdEventA (mkTwoQubitVec a b c d) = mkTwoQubitVec a b 0 0 := by
  rw [stdEventA_def, twoQubitLeftEvent_eq_sum, add_apply, projVec_apply, projVec_apply,
    mkTwoQubitVec_def, inner_basis_twoQubitVec_00, inner_basis_twoQubitVec_01]
  simp only [mkTwoQubitVec_def, twoQubitVec_def, zero_smul, add_zero]

/-- Action of `stdEventB` on `mkTwoQubitVec a b c d`. -/
lemma stdEventB_mkTwoQubitVec (a b c d : ℂ) :
    stdEventB (mkTwoQubitVec a b c d) = mkTwoQubitVec a 0 c 0 := by
  rw [stdEventB_def, twoQubitRightEvent_eq_sum, add_apply, projVec_apply, projVec_apply,
    mkTwoQubitVec_def, inner_basis_twoQubitVec_00, inner_basis_twoQubitVec_10]
  simp only [mkTwoQubitVec_def, twoQubitVec_def, zero_smul, add_zero]

/-- Inner product of `mkTwoQubitVec a b c d` with the Bell state `bell0Vec`. -/
lemma inner_mk_bell0Vec (a b c d : ℂ) :
    ⟪mkTwoQubitVec a b c d, bell0Vec⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ * (star a + star d) := by
  simp only [bell0Vec_def, mkTwoQubitVec_def, inner_twoQubitVec]; ring

/-- Born probability of `projVec (mkTwoQubitVec a b c d)` in `pureState bell0Vec`. -/
lemma pureState_bell0_proj_mkTwoQubitVec (a b c d : ℂ) :
    pureState bell0Vec (projVec (mkTwoQubitVec a b c d)) = (star a + star d) * (a + d) / 2 := by
  have hb : ⟪bell0Vec, mkTwoQubitVec a b c d⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ * (a + d) := by
    simp only [bell0Vec_def, mkTwoQubitVec_def, inner_twoQubitVec, RCLike.star_def, map_inv₀,
      Complex.conj_ofReal, map_zero]
    ring
  rw [pureState_apply, projVec_apply, inner_smul_right, inner_mk_bell0Vec, hb]
  linear_combination (star a + star d) * (a + d) * inv_sqrt2_sq_eq

/-- Coordinate criterion for `Commute stdEventA (projVec (mkTwoQubitVec a b c d))`. -/
lemma commute_stdEventA_mk_iff {a b c d : ℂ} (h : ‖mkTwoQubitVec a b c d‖ = 1) :
    Commute stdEventA (projVec (mkTwoQubitVec a b c d)) ↔ (c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 0) := by
  rw [commute_projVec_iff isStarProjection_stdEventA h, stdEventA_mkTwoQubitVec,
    ← mkTwoQubitVec_zero, mkTwoQubitVec_eq_iff, mkTwoQubitVec_eq_iff]; tauto

/-- Coordinate criterion for `Commute stdEventB (projVec (mkTwoQubitVec a b c d))`. -/
lemma commute_stdEventB_mk_iff {a b c d : ℂ} (h : ‖mkTwoQubitVec a b c d‖ = 1) :
    Commute stdEventB (projVec (mkTwoQubitVec a b c d)) ↔ (b = 0 ∧ d = 0) ∨ (a = 0 ∧ c = 0) := by
  rw [commute_projVec_iff isStarProjection_stdEventB h, stdEventB_mkTwoQubitVec,
    ← mkTwoQubitVec_zero, mkTwoQubitVec_eq_iff, mkTwoQubitVec_eq_iff]; tauto

/-- Combined coordinate criterion for commutativity of `projVec (mkTwoQubitVec a b c d)` with
`stdEventA` and `stdEventB`. -/
lemma commute_stdEvents_mk_iff {a b c d : ℂ} (h : ‖mkTwoQubitVec a b c d‖ = 1) :
    (Commute stdEventA (projVec (mkTwoQubitVec a b c d)) ∧
      Commute stdEventB (projVec (mkTwoQubitVec a b c d))) ↔
      ((c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 0)) ∧ ((b = 0 ∧ d = 0) ∨ (a = 0 ∧ c = 0)) :=
  and_congr (commute_stdEventA_mk_iff h) (commute_stdEventB_mk_iff h)

/-- Expectations of `stdEventA` and `stdEventB` in `mkTwoQubitVec a b c d`. -/
lemma inner_mkTwoQubitVec_stdEvents (a b c d : ℂ) :
    ⟪mkTwoQubitVec a b c d, stdEventA (mkTwoQubitVec a b c d)⟫_ℂ = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) ∧
      ⟪mkTwoQubitVec a b c d, stdEventB (mkTwoQubitVec a b c d)⟫_ℂ =
        ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) :=
  ⟨by rw [stdEventA_def, mkTwoQubitVec_def, inner_twoQubitLeftEvent, inner_basis_twoQubitVec_00,
        inner_basis_twoQubitVec_01]; push_cast; rfl,
   by rw [stdEventB_def, mkTwoQubitVec_def, inner_twoQubitRightEvent, inner_basis_twoQubitVec_00,
        inner_basis_twoQubitVec_10]; push_cast; rfl⟩

/-- Conditional probabilities of `stdEventA` and `stdEventB` given `projVec (mkTwoQubitVec ...)`. -/
lemma condProb_mkTwoQubitVec_stdEvents (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ)
    {a b c d : ℂ} (hφ : φ (projVec (mkTwoQubitVec a b c d)) ≠ 0) :
    condProb φ (projVec (mkTwoQubitVec a b c d)) stdEventA = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) ∧
      condProb φ (projVec (mkTwoQubitVec a b c d)) stdEventB = ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) :=
  ⟨(condProb_projVec φ _ _ hφ).trans (inner_mkTwoQubitVec_stdEvents a b c d).1,
   (condProb_projVec φ _ _ hφ).trans (inner_mkTwoQubitVec_stdEvents a b c d).2⟩

/-- Weak triviality of a 4-vector orthonormal two-qubit partition iff every `probDet` vanishes. -/
lemma wtriv_proj_iff {γ : Fin 4 → TwoQubitSpace} (hon : Orthonormal ℂ γ) :
    IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (γ k)) ↔
      ∀ k, probDet stdQubitBasis stdQubitBasis (γ k) = 0 := by
  rw [stdEventA_def, stdEventB_def]; exact isWeaklyTrivialCCS_twoQubit_projVec_iff stdQubitBasis
    stdQubitBasis hon.1 (isAtomicPartition_iff.mp (isAtomicPartition_of_orthonormal_fin4 hon)).1

/-- Scaling a two-qubit vector by a real sign `r` (`r² = 1`) preserves its rank-one projection. -/
lemma projVec_real_smul_eq {u : TwoQubitSpace} {r : ℝ} (hr : r ^ 2 = 1) :
    projVec ((r : ℂ) • u) = projVec u := by
  have hrc : (r : ℂ) ^ 2 = 1 := by exact_mod_cast hr
  ext z; rw [projVec_apply, projVec_apply, inner_smul_left, smul_smul, Complex.conj_ofReal]
  congr 1; linear_combination ⟪u, z⟫_ℂ * hrc

private lemma isProduct_of_tmul4 {γ : Fin 4 → TwoQubitSpace} (hon : Orthonormal ℂ γ)
    {a0 a1 b0 b1 : Qubit} (h0 : γ 0 = a0 ⊗ₜ[ℂ] b0) (h1 : γ 1 = a0 ⊗ₜ[ℂ] b1)
    (h2 : γ 2 = a1 ⊗ₜ[ℂ] b0) (h3 : γ 3 = a1 ⊗ₜ[ℂ] b1) : IsProductAtomicPartition γ :=
  isProductAtomicPartition_iff.mpr ⟨hon.1,
    (isAtomicPartition_iff.mp (isAtomicPartition_of_orthonormal_fin4 hon)).1, fun k ↦ by
      fin_cases k <;> rw [isDecomposable_iff] <;> [exact ⟨_, _, h0.symm⟩; exact ⟨_, _, h1.symm⟩;
        exact ⟨_, _, h2.symm⟩; exact ⟨_, _, h3.symm⟩]⟩

/-- Criterion reducing `IsProductAtomicPartition γ` on `Fin 4` to vanishing of `ampDet`. -/
lemma isProduct_fin4_iff {γ : Fin 4 → TwoQubitSpace} {P : Prop} (hon : Orthonormal ℂ γ)
    (h0 : ampDet stdQubitBasis stdQubitBasis (γ 0) = 0)
    (h1 : ampDet stdQubitBasis stdQubitBasis (γ 1) = 0 ↔ P)
    (h2 : P → ampDet stdQubitBasis stdQubitBasis (γ 2) = 0)
    (h3 : ampDet stdQubitBasis stdQubitBasis (γ 3) = 0) : IsProductAtomicPartition γ ↔ P := by
  rw [isProductAtomicPartition_iff]
  refine ⟨fun ⟨_, _, hd⟩ ↦ h1.mp ((isDecomposable_iff_ampDet_eq_zero _ _ _).mp (hd 1)),
    fun hp ↦ ⟨hon.1, (isAtomicPartition_iff.mp (isAtomicPartition_of_orthonormal_fin4 hon)).1,
      fun k ↦ (isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis (γ k)).mpr ?_⟩⟩
  fin_cases k <;> [exact h0; exact h1.mpr hp; exact h2 hp; exact h3]

/-- Criterion characterizing `IsBipartiteStronglyTrivialCCS` for real-amplitude 4-vector partitions
via local `Y`-eigenbasis screening-off (`L997–998`, `L1020`, `L1039`). -/
lemma bstriv_real_iff {γ : Fin 4 → TwoQubitSpace} {P : Prop} (hon : Orthonormal ℂ γ)
    (k₀ : Fin 4)
    (hreal : ∀ i j, star ⟪stdQubitBasis i ⊗ₜ[ℂ] stdQubitBasis j, γ k₀⟫_ℂ =
      ⟪stdQubitBasis i ⊗ₜ[ℂ] stdQubitBasis j, γ k₀⟫_ℂ)
    (hdec1 : IsDecomposable ℂ (γ k₀) → P) (hdec2 : P → ∀ k, IsDecomposable ℂ (γ k)) :
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (γ k)) ↔ P := by
  have hpart := (isAtomicPartition_iff.mp (isAtomicPartition_of_orthonormal_fin4 hon)).1
  refine ⟨fun hstr ↦ hdec1 ?_, fun hp ↦
    isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition
      (isProductAtomicPartition_iff.mpr ⟨hon.1, hpart, hdec2 hp⟩)⟩
  let qI : Qubit :=
    ((Real.sqrt 2 : ℂ)⁻¹) • qubitKet0 + (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • qubitKet1
  have hqI : ⟪qI, qI⟫_ℂ = 1 := by
    dsimp [qI]; simp only [qubitKet0_def, qubitKet1_def, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, stdQubitBasis.inner_eq_one,
      stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
      stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), map_mul, map_inv₀,
      Complex.conj_ofReal, Complex.conj_I]
    linear_combination 2 * inv_sqrt2_sq_eq - ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * Complex.I_sq
  have hnI : ‖qI‖ = 1 := by
    rw [inner_self_eq_norm_sq_to_K] at hqI
    nlinarith [norm_nonneg qI,
      Complex.ofReal_injective (by simpa using hqI : ((‖qI‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ))]
  have h1 : ContinuousLinearMap.id ℂ Qubit = projVec qubitKet0 + projVec qubitKet1 := by
    rw [← ContinuousLinearMap.one_def, qubitKet0_def, qubitKet1_def,
      ← qubit_one_sub_projVec_zero stdQubitBasis, add_sub_cancel]
  have hL : bipartiteLeftEvent (H₂ := Qubit) (projVec qI) =
      projVec (qI ⊗ₜ[ℂ] qubitKet0) + projVec (qI ⊗ₜ[ℂ] qubitKet1) := by
    rw [bipartiteLeftEvent_def, ContinuousLinearMap.rTensor_eq_mapL, projVec_tmul, projVec_tmul,
      ← mapL_add_right, ← h1]
  have hR : bipartiteRightEvent (H₁ := Qubit) (projVec qI) =
      projVec (qubitKet0 ⊗ₜ[ℂ] qI) + projVec (qubitKet1 ⊗ₜ[ℂ] qI) := by
    rw [bipartiteRightEvent_def, ContinuousLinearMap.lTensor_eq_mapL, projVec_tmul, projVec_tmul,
      ← mapL_add_left, ← h1]
  have hII : qI ⊗ₜ[ℂ] qI = mkTwoQubitVec (1 / 2) (Complex.I / 2) (Complex.I / 2) (-1 / 2) := by
    dsimp [qI]; rw [qubit_lin_tmul]; congr 1
    · linear_combination inv_sqrt2_sq_eq
    · linear_combination Complex.I * inv_sqrt2_sq_eq
    · linear_combination Complex.I * inv_sqrt2_sq_eq
    · calc (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹)
          = (Complex.I ^ 2) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = -1 / 2 := by rw [Complex.I_sq, inv_sqrt2_sq_eq]; ring
  have hI0 : qI ⊗ₜ[ℂ] qubitKet0 =
      mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹) 0 (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) 0 := by
    have he : qubitKet0 = (1 : ℂ) • qubitKet0 + (0 : ℂ) • qubitKet1 := by simp
    nth_rw 1 [he]; dsimp [qI]; rw [qubit_lin_tmul]; congr 1 <;> ring
  have hI1 : qI ⊗ₜ[ℂ] qubitKet1 =
      mkTwoQubitVec 0 ((Real.sqrt 2 : ℂ)⁻¹) 0 (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) := by
    have he : qubitKet1 = (0 : ℂ) • qubitKet0 + (1 : ℂ) • qubitKet1 := by simp
    nth_rw 1 [he]; dsimp [qI]; rw [qubit_lin_tmul]; congr 1 <;> ring
  have h0I : qubitKet0 ⊗ₜ[ℂ] qI =
      mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹) (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) 0 0 := by
    have he : qubitKet0 = (1 : ℂ) • qubitKet0 + (0 : ℂ) • qubitKet1 := by simp
    nth_rw 1 [he]; dsimp [qI]; rw [qubit_lin_tmul]; congr 1 <;> ring
  have h1I : qubitKet1 ⊗ₜ[ℂ] qI =
      mkTwoQubitVec 0 0 ((Real.sqrt 2 : ℂ)⁻¹) (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) := by
    have he : qubitKet1 = (0 : ℂ) • qubitKet0 + (1 : ℂ) • qubitKet1 := by simp
    nth_rw 1 [he]; dsimp [qI]; rw [qubit_lin_tmul]; congr 1 <;> ring
  let c00 := ⟪stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 0, γ k₀⟫_ℂ
  let c01 := ⟪stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 1, γ k₀⟫_ℂ
  let c10 := ⟪stdQubitBasis 1 ⊗ₜ[ℂ] stdQubitBasis 0, γ k₀⟫_ℂ
  let c11 := ⟪stdQubitBasis 1 ⊗ₜ[ℂ] stdQubitBasis 1, γ k₀⟫_ℂ
  have hc00 : star c00 = c00 := hreal 0 0; have hc01 : star c01 = c01 := hreal 0 1
  have hc10 : star c10 = c10 := hreal 1 0; have hc11 : star c11 = c11 := hreal 1 1
  have hγk : γ k₀ = mkTwoQubitVec c00 c01 c10 c11 := by
    rw [mkTwoQubitVec_def]; exact eq_twoQubitVec stdQubitBasis stdQubitBasis (γ k₀)
  have hn : c00 * c00 + c01 * c01 + c10 * c10 + c11 * c11 = 1 := by
    have h1' : ⟪γ k₀, γ k₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hon.1 k₀]; norm_num
    rwa [hγk, mkTwoQubitVec_def, inner_twoQubitVec, hc00, hc01, hc10, hc11] at h1'
  have hP := isStarProjection_projVec hnI
  have hscr := (isWeaklyTrivialCCS_projVec_iff hon.1 hpart).mp
    ((isBipartiteStronglyTrivialCCS_iff.mp hstr).2 hP hP) k₀
  have hpv (u v : TwoQubitSpace) : ⟪v, projVec u v⟫_ℂ = ⟪u, v⟫_ℂ * (starRingEnd ℂ) ⟪u, v⟫_ℂ := by
    rw [projVec_apply, inner_smul_right, inner_conj_symm v u, mul_comm]
  have hs_real : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hc00' : (starRingEnd ℂ) c00 = c00 := hc00
  have hc01' : (starRingEnd ℂ) c01 = c01 := hc01
  have hc10' : (starRingEnd ℂ) c10 = c10 := hc10
  have hc11' : (starRingEnd ℂ) c11 = c11 := hc11
  have hLval : ⟪γ k₀, (bipartiteLeftEvent (projVec qI)) (γ k₀)⟫_ℂ =
      (c00 ^ 2 + c01 ^ 2 + c10 ^ 2 + c11 ^ 2) / 2 := by
    rw [hL, add_apply, inner_add_right, hpv, hpv, hγk, hI0, hI1]
    simp only [mkTwoQubitVec_def, inner_twoQubitVec, RCLike.star_def, map_add, map_mul, map_neg,
      hs_real, Complex.conj_I, map_zero]
    rw [hc00', hc01', hc10', hc11']
    rw [show ((Real.sqrt 2 : ℂ)⁻¹ * c00 + 0 * c01 + -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c10 +
          0 * c11) * ((Real.sqrt 2 : ℂ)⁻¹ * c00 + 0 * c01 +
            - -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c10 + 0 * c11) +
        (0 * c00 + (Real.sqrt 2 : ℂ)⁻¹ * c01 + 0 * c10 + -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c11) *
          (0 * c00 + (Real.sqrt 2 : ℂ)⁻¹ * c01 + 0 * c10 +
            - -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c11) =
        ((c00 ^ 2 + c01 ^ 2) - Complex.I ^ 2 * (c10 ^ 2 + c11 ^ 2)) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) by ring]
    rw [Complex.I_sq, inv_sqrt2_sq_eq]; ring
  have hRval : ⟪γ k₀, (bipartiteRightEvent (projVec qI)) (γ k₀)⟫_ℂ =
      (c00 ^ 2 + c01 ^ 2 + c10 ^ 2 + c11 ^ 2) / 2 := by
    rw [hR, add_apply, inner_add_right, hpv, hpv, hγk, h0I, h1I]
    simp only [mkTwoQubitVec_def, inner_twoQubitVec, RCLike.star_def, map_add, map_mul, map_neg,
      hs_real, Complex.conj_I, map_zero]
    rw [hc00', hc01', hc10', hc11']
    rw [show ((Real.sqrt 2 : ℂ)⁻¹ * c00 + -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c01 + 0 * c10 +
          0 * c11) * ((Real.sqrt 2 : ℂ)⁻¹ * c00 + - -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c01 +
            0 * c10 + 0 * c11) +
        (0 * c00 + 0 * c01 + (Real.sqrt 2 : ℂ)⁻¹ * c10 + -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c11) *
          (0 * c00 + 0 * c01 + (Real.sqrt 2 : ℂ)⁻¹ * c10 +
            - -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * c11) =
        ((c00 ^ 2 + c10 ^ 2) - Complex.I ^ 2 * (c01 ^ 2 + c11 ^ 2)) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) by ring]
    rw [Complex.I_sq, inv_sqrt2_sq_eq]; ring
  have hLRval : ⟪γ k₀, ((bipartiteLeftEvent (H₂ := Qubit) (projVec qI) *
      bipartiteRightEvent (H₁ := Qubit) (projVec qI)) :
        TwoQubitSpace →L[ℂ] TwoQubitSpace) (γ k₀)⟫_ℂ =
      (c00 ^ 2 + c01 ^ 2 + c10 ^ 2 + c11 ^ 2 - 2 * (c00 * c11 - c01 * c10)) / 4 := by
    rw [bipartiteLeftEvent_mul_bipartiteRightEvent, ← projVec_tmul, hpv, hγk, hII]
    simp only [mkTwoQubitVec_def, inner_twoQubitVec, RCLike.star_def, map_add, map_mul, map_div₀,
      map_neg, map_one, map_ofNat, Complex.conj_I]
    rw [hc00', hc01', hc10', hc11']
    rw [show (1 / 2 * c00 + -Complex.I / 2 * c01 + -Complex.I / 2 * c10 + -1 / 2 * c11) *
          (1 / 2 * c00 + - -Complex.I / 2 * c01 + - -Complex.I / 2 * c10 + -1 / 2 * c11) =
        ((c00 ^ 2 + c11 ^ 2 - 2 * c00 * c11) -
          Complex.I ^ 2 * (c01 ^ 2 + c10 ^ 2 + 2 * c01 * c10)) / 4 by ring]
    rw [Complex.I_sq]; ring
  rw [hLRval, hLval, hRval] at hscr
  have hn' : c00 ^ 2 + c01 ^ 2 + c10 ^ 2 + c11 ^ 2 = 1 := by linear_combination hn
  rw [hn'] at hscr
  rw [isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis, hγk, mkTwoQubitVec_def,
    ampDet_twoQubitVec]
  linear_combination -2 * hscr

/-- The sum of two orthogonal rank-one projections is not a minimal projection. -/
lemma not_minProj_add {u v : TwoQubitSpace} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0) : ¬ StarProjection.IsMinimalProjection (projVec u + projVec v) :=
  fun hmin ↦ by
    have hle : StarProjection.ProjLe (projVec u) (projVec u + projVec v) := by
      rw [StarProjection.projLe_iff, mul_add, (isStarProjection_projVec hu).isIdempotentElem.eq,
        projVec_mul_projVec, huv, zero_smul, add_zero]
    rcases hmin.eq_zero_or_eq_of_projLe (isStarProjection_projVec hu) hle with h0 | heq
    · exact projVec_ne_zero_iff.mpr (fun h ↦ by simp [h] at hu) h0
    · exact projVec_ne_zero_iff.mpr (fun h ↦ by simp [h] at hv) (add_eq_left.mp heq.symm)

/-- Conditional probability factorizes when `c` commutes with `Y` and compresses `X` to `a • c`. -/
lemma condProb_sandwich {c X Y : TwoQubitSpace →L[ℂ] TwoQubitSpace} (a : ℂ)
    (hc : c * c = c) (hcY : Commute c Y) (hcX : c * X * c = a • c)
    {φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ} (hφ : φ c ≠ 0) :
    condProb φ c (X * Y) = condProb φ c X * condProb φ c Y := by
  have hcYc : c * Y * c = c * Y := by rw [mul_assoc, hcY.symm.eq, ← mul_assoc, hc]
  have hcXY : c * (X * Y) * c = a • (c * Y) := by
    rw [← mul_assoc c X Y, mul_assoc (c * X), hcY.symm.eq, ← mul_assoc (c * X) c Y, hcX,
      smul_mul_assoc]
  rw [condProb_apply, condProb_apply, condProb_apply, hcXY, hcX, hcYc, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_div_cancel_right₀ _ hφ, mul_div_assoc]

/-- Conditional probability in `pureState bell0Vec` for a cause sending `bell0Vec` to `u / √2`. -/
lemma bell0_condProb {C : Fin 2 → TwoQubitSpace →L[ℂ] TwoQubitSpace} (hC : IsPartition C)
    {k : Fin 2} {u : TwoQubitSpace} (hu : ‖u‖ = 1)
    (happly : C k bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • u) :
    pureState bell0Vec (C k) = (1 / 2 : ℂ) ∧
      ∀ X, condProb (pureState bell0Vec) (C k) X = ⟪u, X u⟫_ℂ := by
  have hnr : ‖C k bell0Vec‖ ^ 2 = 1 / 2 := by
    rw [happly, norm_smul, hu, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hn : (‖C k bell0Vec‖ : ℂ) ^ 2 = (1 / 2 : ℂ) := by rw [← Complex.ofReal_pow, hnr]; norm_num
  refine ⟨(pureState_proj_eq_norm_sq ((isPartition_iff.mp hC).1 k) bell0Vec).trans hn, fun X ↦ ?_⟩
  rw [condProb_pureState hC, hn, happly, map_smul, inner_smul_left, inner_smul_right]
  simp only [map_inv₀, Complex.conj_ofReal]; linear_combination 2 * ⟪u, X u⟫_ℂ * inv_sqrt2_sq_eq

/-- Two-element partition screening-off criterion in `pureState bell0Vec`. -/
lemma isCCS_bell0_pair {C : Fin 2 → TwoQubitSpace →L[ℂ] TwoQubitSpace} (hC : IsPartition C)
    {u0 u1 : TwoQubitSpace} (hu0 : ‖u0‖ = 1) (hu1 : ‖u1‖ = 1)
    (h0 : C 0 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • u0)
    (h1 : C 1 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • u1)
    (hs0 : ⟪u0, (stdEventA * stdEventB) u0⟫_ℂ = ⟪u0, stdEventA u0⟫_ℂ * ⟪u0, stdEventB u0⟫_ℂ)
    (hs1 : ⟪u1, (stdEventA * stdEventB) u1⟫_ℂ = ⟪u1, stdEventA u1⟫_ℂ * ⟪u1, stdEventB u1⟫_ℂ) :
    IsCCS (pureState bell0Vec) stdEventA stdEventB C := by
  have c0 := (bell0_condProb hC hu0 h0).2; have c1 := (bell0_condProb hC hu1 h1).2
  refine isCCS_iff.mpr ⟨hC, fun k _ ↦ ?_⟩
  fin_cases k <;> [simpa only [Fin.zero_eta, c0] using hs0; simpa only [Fin.mk_one, c1] using hs1]

/-- A partition fixing a unit vector with nonzero `probDet` fails to be a CCS in its pure state. -/
lemma not_isCCS_self {K : Type*} [Fintype K] {C : K → TwoQubitSpace →L[ℂ] TwoQubitSpace}
    {k : K} {ψ : TwoQubitSpace} (hψ : ‖ψ‖ = 1) (hCψ : C k ψ = ψ)
    (hpdet : probDet stdQubitBasis stdQubitBasis ψ ≠ 0) :
    ¬ IsCCS (pureState ψ) stdEventA stdEventB C := fun hccs ↦ by
  rcases isCCS_iff.mp hccs with ⟨hC, hall⟩
  have hscr := hall k (by rw [pureState_apply, hCψ, inner_self_eq_norm_sq_to_K, hψ]; norm_num)
  have hcond (X) : condProb (pureState ψ) (C k) X = pureState ψ X := by
    rw [condProb_pureState hC, hCψ, hψ, pureState_apply]; simp
  rw [hcond, hcond, hcond, ← sub_eq_zero, ← corrDelta_apply, stdEventA_def, stdEventB_def,
    corrDelta_twoQubit_pureState stdQubitBasis stdQubitBasis hψ] at hscr
  exact hpdet (by exact_mod_cast hscr)

/-- A two-element partition whose first cause contains a basis vector with nonzero `probDet` is
not weakly trivial. -/
lemma not_wtriv_of_add {C : Fin 2 → TwoQubitSpace →L[ℂ] TwoQubitSpace}
    {γ : Fin 4 → TwoQubitSpace} (hon : Orthonormal ℂ γ)
    (h0 : C 0 = projVec (γ 0) + projVec (γ 1))
    (hp : probDet stdQubitBasis stdQubitBasis (γ 1) ≠ 0) :
    ¬ IsWeaklyTrivialCCS stdEventA stdEventB C := fun hw ↦
  not_isCCS_self (k := 0) (hon.1 1) (by
    rw [h0, add_apply, projVec_apply, projVec_apply, hon.2 (by decide),
      inner_self_eq_norm_sq_to_K, hon.1 1]; simp) hp
    ((isWeaklyTrivialCCS_iff.mp hw).2 _ (isQuantumState_pureState (hon.1 1)))

/-! ### Classical Witness, Binary Partition, and Bell State -/

/-- `VonNeumannAlgebra.diagVonNeumannAlgebra` is commutative. -/
theorem isMulCommutative_diagVonNeumannAlgebra : IsMulCommutative diagVonNeumannAlgebra :=
  ⟨⟨fun x y ↦ Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2)⟩⟩

/-- Canonical atomic partition `(diag(1, 0), diag(0, 1))` of `diagVonNeumannAlgebra`. -/
noncomputable def diagAtomicPartition : Fin 2 → diagVonNeumannAlgebra :=
  fun k ↦ ⟨diagTwoStarAlgHom (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩

lemma diagAtomicPartition_def (k : Fin 2) :
    diagAtomicPartition k = ⟨diagTwoStarAlgHom (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩ := by rfl

/-- `diagAtomicPartition` is an atomic partition in `VonNeumannAlgebra.diagVonNeumannAlgebra`. -/
theorem isAtomicPartition_diagAtomicPartition : IsAtomicPartition diagAtomicPartition := by
  let e : Fin 2 → Fin 2 → ℂ := fun k ↦ Pi.single k 1
  let ev (i : Fin 2) (x : diagVonNeumannAlgebra) : ℂ :=
    (x : Qubit →L[ℂ] Qubit) (PiLp.single 2 i 1) i
  have hproj (k : Fin 2) : IsStarProjection (diagAtomicPartition k) :=
    ⟨Subtype.ext <| by dsimp [diagAtomicPartition]; rw [← map_mul]; congr 1; funext i
                       fin_cases k <;> fin_cases i <;> simp,
     Subtype.ext <| by dsimp [diagAtomicPartition]; rw [← map_star]; congr 1; funext i
                       fin_cases k <;> fin_cases i <;> simp⟩
  have hsum : ∑ k : Fin 2, diagAtomicPartition k = 1 := Subtype.ext <| by
    rw [Fin.sum_univ_two]; dsimp [diagAtomicPartition]
    rw [← map_add, show e 0 + e 1 = 1 from funext fun i ↦ by fin_cases i <;> simp [e], map_one]
  refine isAtomicPartition_iff.mpr ⟨isPartition_of_sum_eq_one hproj hsum, fun k ↦ ?_⟩
  rw [StarProjection.isMinimalProjection_iff]
  refine ⟨fun h0 ↦ by simpa [ev, diagAtomicPartition_def] using congrArg (ev k) h0, hproj k,
    fun ⟨_, d, rfl⟩ hq hle ↦ ?_⟩
  have hd_idem : d k * d k = d k := by
    simpa [ev, ← map_mul] using congrArg (ev k) hq.isIdempotentElem.eq
  have hd_ne {i : Fin 2} (hik : i ≠ k) : d i = 0 := by
    simpa [ev, diagAtomicPartition_def, ← map_mul, Pi.single_eq_of_ne hik] using
      (congrArg (ev i) (StarProjection.projLe_iff.mp hle)).symm
  rcases (mul_eq_zero.mp (show d k * (d k - 1) = 0 by linear_combination hd_idem)).imp id
    sub_eq_zero.mp with h0 | h1
  · have hd0 : d = 0 := funext fun i ↦ if hik : i = k then hik ▸ h0 else hd_ne hik
    exact .inl (Subtype.ext (by change diagTwoStarAlgHom d = 0; simp [hd0]))
  · have hde : d = e k := funext fun i ↦
      if hik : i = k then by subst hik; simp [e, h1] else by simp [e, hik, hd_ne hik]
    exact .inr (Subtype.ext (congrArg diagTwoStarAlgHom hde))

/-- Non-vacuity witness for Corollary 3. -/
theorem isStronglyTrivialCCS_diagAtomicPartition : IsStronglyTrivialCCS diagAtomicPartition :=
  have := isMulCommutative_diagVonNeumannAlgebra
  isStronglyTrivialCCS_of_comm_isAtomicPartition isAtomicPartition_diagAtomicPartition

/-- Table 1 row 1: `binaryEventPartition stdEventA` properties. -/
theorem binary_stdEventA_properties : ¬ IsAtomicPartition (binaryEventPartition stdEventA) ∧
    IsCommutingPartition stdEventA stdEventB (binaryEventPartition stdEventA) ∧
    IsWeaklyTrivialCCS stdEventA stdEventB (binaryEventPartition stdEventA) := by
  refine ⟨fun hatom ↦ ?_, isCommutingPartition_iff.mpr fun k ↦ ?_,
    isWeaklyTrivialCCS_binary_left isStarProjection_stdEventA⟩
  · have hmin := (isAtomicPartition_iff.mp hatom).2 0
    rw [binaryEventPartition_zero, stdEventA_def, twoQubitLeftEvent_eq_sum,
      show stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 0 = ccsClassVec 0 by
        simp [ccsClassVec_0, twoQubitVec_def],
      show stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 1 = ccsClassVec 1 by
        simp [ccsClassVec_1, twoQubitVec_def]] at hmin
    exact not_minProj_add (orthonormal_ccsClassVec.1 0) (orthonormal_ccsClassVec.1 1)
      (orthonormal_ccsClassVec.2 (by decide)) hmin
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, binaryEventPartition_zero,
      binaryEventPartition_one]
    · exact ⟨Commute.refl _, commute_stdEvents.symm⟩
    · exact ⟨(Commute.one_right _).sub_right (Commute.refl _),
        (Commute.one_right _).sub_right commute_stdEvents.symm⟩

/-- `binaryEventPartition A` is deterministic for perfectly correlated commuting `A, B`. -/
theorem isDeterministicCCS_binary_of_isPerfectlyCorrelated {N : Type*} [CStarAlgebra N]
    [PartialOrder N] {φ : N →ₚ[ℂ] ℂ} {A B : N} (hA : IsStarProjection A) (hAB : Commute A B)
    (hperf : IsPerfectlyCorrelated φ A B) : IsDeterministicCCS φ A B (binaryEventPartition A) := by
  rcases isPerfectlyCorrelated_iff_offDiag_eq_zero.mp hperf with ⟨_, h10⟩
  have hAB1 := (isPerfectlyCorrelated_iff.mp hperf).1
  rw [isDeterministicCCS_iff]; intro k hφk; fin_cases k
  · simp only [Fin.zero_eta, binaryEventPartition_zero] at hφk ⊢
    exact ⟨.inr (by rw [condProb_apply, hA.isIdempotentElem.eq, hA.isIdempotentElem.eq,
      div_self hφk]), .inr (by rw [condProb_apply, mul_assoc, ← hAB.eq, ← mul_assoc,
      hA.isIdempotentElem.eq, hAB1, div_self hφk])⟩
  · simp only [Fin.mk_one, binaryEventPartition_one] at hφk ⊢
    exact ⟨.inl (by rw [condProb_apply, hA.one_sub_mul_self, zero_mul, map_zero, zero_div]),
      .inl (by rw [condProb_apply, mul_assoc, ((Commute.one_right B).sub_right hAB.symm).eq,
        ← mul_assoc, hA.one_sub.isIdempotentElem.eq, h10, zero_div])⟩

/-- Entanglement of `bell0Vec` (`\label{eq:Bell0}`, `L1052–1053`: `ampDet = 1/2 ≠ 0`). -/
theorem not_isSeparablePureState_bell0Vec : ¬ IsSeparablePureState bell0Vec := by
  have hdet : ampDet stdQubitBasis stdQubitBasis bell0Vec = (1 / 2 : ℂ) := by
    rw [bell0Vec_def, mkTwoQubitVec_def, ampDet_twoQubitVec]; linear_combination inv_sqrt2_sq_eq
  rw [isSeparablePureState_iff, isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis, hdet]
  norm_num

/-- Correlation `Δ(A, B) = 1 / 4` in `pureState bell0Vec` (`\label{eq:Bell0}`, `L1735`). -/
theorem corrDelta_bell0Vec : corrDelta (pureState bell0Vec) stdEventA stdEventB = (1 / 4 : ℂ) := by
  have hp : probDet stdQubitBasis stdQubitBasis bell0Vec = 1 / 4 := by
    simp [bell0Vec_def, probDet_twoQubitVec, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [stdEventA_def, stdEventB_def,
    corrDelta_twoQubit_pureState stdQubitBasis stdQubitBasis norm_bell0Vec, hp]; norm_num

/-- `stdEventA` and `stdEventB` are maximally correlated in `pureState bell0Vec`. -/
theorem isMaximallyCorrelated_bell0Vec :
    IsMaximallyCorrelated (pureState bell0Vec) stdEventA stdEventB :=
  isMaximallyCorrelated_iff.mpr corrDelta_bell0Vec

/-- Realization of the lower correlation extremum `-1/4` (`\label{eq:Deltabound}`, `L225`):
`stdEventA` and `1 - stdEventB` are maximally anticorrelated in `pureState bell0Vec`. -/
theorem isMaximallyAnticorrelated_bell0Vec :
    corrDelta (pureState bell0Vec) stdEventA (1 - stdEventB) = -(1 / 4 : ℂ) ∧
      IsMaximallyAnticorrelated (pureState bell0Vec) stdEventA (1 - stdEventB) := by
  have hcd : corrDelta (pureState bell0Vec) stdEventA (1 - stdEventB) = -(1 / 4 : ℂ) := by
    have hcb := corrDelta_bell0Vec
    rw [corrDelta_apply] at hcb ⊢
    rw [mul_sub, mul_one, map_sub, map_sub,
      isQuantumState_iff.mp (isQuantumState_pureState norm_bell0Vec)]
    linear_combination -hcb
  exact ⟨hcd, isMaximallyAnticorrelated_iff.mpr hcd⟩

/-- Explicit non-strong-triviality (`L369–370`) on `TwoQubitSpace →L[ℂ] TwoQubitSpace`: none of
`{A, A^\perp}`, `{B, B^\perp}`, `ccsClassVec`, or `{AB, AB^\perp, A^\perp B, A^\perp B^\perp}` is a
strongly trivial CCS across all commuting projections `(A', B')`. -/
theorem not_isStronglyTrivialCCS_triv_partitions :
    ¬ IsStronglyTrivialCCS (binaryEventPartition stdEventA) ∧
      ¬ IsStronglyTrivialCCS (binaryEventPartition stdEventB) ∧
      ¬ IsStronglyTrivialCCS (fun k ↦ projVec (ccsClassVec k)) ∧
      ¬ IsStronglyTrivialCCS (fun ij : Fin 2 × Fin 2 ↦ jointAtom stdEventA stdEventB ij) := by
  let A' : TwoQubitSpace →L[ℂ] TwoQubitSpace := projVec bell0Vec
  let B' : TwoQubitSpace →L[ℂ] TwoQubitSpace :=
    projVec bell0Vec + projVec (stdTwoQubitBasis (0, 1))
  let ψ : TwoQubitSpace := stdTwoQubitBasis (0, 0)
  have hψ : ‖ψ‖ = 1 := stdTwoQubitBasis.norm_eq_one (0, 0)
  have hA' : IsStarProjection A' := isStarProjection_projVec norm_bell0Vec
  have h_orth : ⟪bell0Vec, stdTwoQubitBasis (0, 1)⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm, bell0Vec_def, mkTwoQubitVec_def, stdTwoQubitBasis_apply]
    simp [inner_basis_twoQubitVec_01]
  have h_mul1 : A' * projVec (stdTwoQubitBasis (0, 1)) = 0 := by
    dsimp [A']; rw [projVec_mul_projVec, h_orth, zero_smul]
  have h_mul2 : projVec (stdTwoQubitBasis (0, 1)) * A' = 0 := by
    dsimp [A']; rw [projVec_mul_projVec, inner_eq_zero_symm.mp h_orth, zero_smul]
  have hB' : IsStarProjection B' :=
    hA'.add (isStarProjection_projVec (stdTwoQubitBasis.norm_eq_one (0, 1))) h_mul1
  have hA'B' : Commute A' B' := by
    rw [commute_iff_eq]; dsimp [B']; rw [mul_add, add_mul, h_mul1, h_mul2]
  have hA'B'_eq : A' * B' = A' := by
    dsimp [B']; rw [mul_add, hA'.isIdempotentElem.eq, h_mul1, add_zero]
  have h_not_str {K : Type} [Fintype K] {C : K → TwoQubitSpace →L[ℂ] TwoQubitSpace}
      (k₀ : K) (hCk₀ : C k₀ ψ = ψ) (hstr : IsStronglyTrivialCCS C) : False := by
    have hCk₀_sa : IsSelfAdjoint (C k₀) :=
      ((isPartition_iff.mp (isStronglyTrivialCCS_iff.mp hstr).1).1 k₀).isSelfAdjoint
    have hccs := (isStronglyTrivialCCS_iff.mp hstr).2 hA' hB' hA'B'
      (pureState ψ) (isQuantumState_pureState hψ)
    have hprob : pureState ψ (C k₀) = 1 := by
      rw [pureState_apply, hCk₀, inner_self_eq_norm_sq_to_K, hψ]; norm_num
    have hscr := (isCCS_iff.mp hccs).2 k₀ (by rw [hprob]; exact one_ne_zero)
    have hcond (X : TwoQubitSpace →L[ℂ] TwoQubitSpace) :
        condProb (pureState ψ) (C k₀) X = ⟪ψ, X ψ⟫_ℂ := by
      rw [condProb_apply, hprob, div_one, pureState_apply]
      calc ⟪ψ, (C k₀ * X * C k₀) ψ⟫_ℂ = ⟪ψ, C k₀ (X (C k₀ ψ))⟫_ℂ := rfl
        _ = ⟪(C k₀).adjoint ψ, X ψ⟫_ℂ := by
            rw [hCk₀]; exact (ContinuousLinearMap.adjoint_inner_left (C k₀) (X ψ) ψ).symm
        _ = ⟪ψ, X ψ⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, hCk₀_sa.star_eq, hCk₀]
    rw [hcond, hcond, hcond, hA'B'_eq] at hscr
    have h00_bell : ⟪ψ, bell0Vec⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [ψ, stdTwoQubitBasis_apply, bell0Vec_def, mkTwoQubitVec_def, inner_basis_twoQubitVec_00]
    have h00_bell' : ⟪bell0Vec, ψ⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [← inner_conj_symm bell0Vec ψ, h00_bell, map_inv₀, Complex.conj_ofReal]
    have hA'ψ : ⟪ψ, A' ψ⟫_ℂ = (1 / 2 : ℂ) := by
      dsimp [A']; rw [projVec_apply, inner_smul_right, h00_bell, h00_bell']
      linear_combination inv_sqrt2_sq_eq
    have hB'ψ : ⟪ψ, B' ψ⟫_ℂ = (1 / 2 : ℂ) := by
      dsimp [B']; rw [add_apply, inner_add_right, projVec_apply, projVec_apply,
        inner_smul_right, inner_smul_right, h00_bell, h00_bell']
      rw [show ⟪ψ, stdTwoQubitBasis (0, 1)⟫_ℂ = 0 from
        stdTwoQubitBasis.inner_eq_zero (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1)),
        mul_zero, add_zero]
      linear_combination inv_sqrt2_sq_eq
    rw [hA'ψ, hB'ψ] at hscr; norm_num at hscr
  have hψ_mk : ψ = mkTwoQubitVec 1 0 0 0 := by
    simp [ψ, mkTwoQubitVec_def, twoQubitVec_def]
  have hψ0 : stdEventA ψ = ψ ∧ stdEventB ψ = ψ := by
    rw [hψ_mk, stdEventA_mkTwoQubitVec, stdEventB_mkTwoQubitVec]; exact ⟨rfl, rfl⟩
  refine ⟨fun h ↦ h_not_str (0 : Fin 2) (by rw [binaryEventPartition_zero, hψ0.1]) h,
    fun h ↦ h_not_str (0 : Fin 2) (by rw [binaryEventPartition_zero, hψ0.2]) h,
    fun h ↦ h_not_str (0 : Fin 4) (by
      rw [ccsClassVec_0, ← hψ_mk, projVec_apply, inner_self_eq_norm_sq_to_K, hψ]; simp) h,
    fun h ↦ h_not_str ((0 : Fin 2), (0 : Fin 2)) (by
      rw [jointAtom_00, mul_apply_eq_comp, hψ0.2, hψ0.1]) h⟩

/-! ### Section 3.2 Product Atomic Families (`ccsClassVec`, `ccsGaborVec`, `ccsClassUVec`) -/

/-- `ccsClassVec` coincides with `stdTwoQubitBasis`. -/
theorem ccsClassVec_eq_stdTwoQubitBasis :
    ccsClassVec 0 = stdTwoQubitBasis (0, 0) ∧ ccsClassVec 1 = stdTwoQubitBasis (0, 1) ∧
      ccsClassVec 2 = stdTwoQubitBasis (1, 0) ∧ ccsClassVec 3 = stdTwoQubitBasis (1, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [twoQubitVec_def]

/-- `ccsClassVec` is a commuting product atomic and bipartite strongly trivial CCS (`L918–921`). -/
theorem ccsClassVec_properties : IsProductAtomicPartition ccsClassVec ∧
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsClassVec k)) ∧
    IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsClassVec k)) := by
  rcases ccsClassVec_eq_stdTwoQubitBasis with ⟨h0, h1, h2, h3⟩
  refine and_of_pair (isProduct_of_tmul4 orthonormal_ccsClassVec (by simpa using h0)
    (by simpa using h1) (by simpa using h2) (by simpa using h3)) fun hprod ↦
    ⟨isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition hprod,
      isCommutingPartition_iff.mpr fun k ↦ ?_⟩
  have hn := orthonormal_ccsClassVec.1 k
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsClassVec_0,
    ccsClassVec_1, ccsClassVec_2, ccsClassVec_3] at hn ⊢ <;>
    exact (commute_stdEvents_mk_iff hn).mpr (by simp)

/-- Product factorizations `\label{eq:CCSGabor.prod}` (`L933–938`) of `ccsGaborVec`. -/
theorem ccsGaborVec_eq_tmul : ccsGaborVec 0 = qubitKetPlus ⊗ₜ[ℂ] qubitKetPlus ∧
    ccsGaborVec 1 = qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus ∧
    ccsGaborVec 2 = qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus ∧
    ccsGaborVec 3 = qubitKetMinus ⊗ₜ[ℂ] qubitKetMinus :=
  ⟨ccsGaborVec_0.trans qubitKetPlus_tmul_qubitKetPlus.symm,
   ccsGaborVec_1.trans qubitKetPlus_tmul_qubitKetMinus.symm,
   ccsGaborVec_2.trans qubitKetMinus_tmul_qubitKetPlus.symm,
   ccsGaborVec_3.trans qubitKetMinus_tmul_qubitKetMinus.symm⟩

/-- `ccsGaborVec` is product atomic, bipartite strongly trivial, and nowhere commuting (`L944`). -/
theorem ccsGaborVec_properties : IsProductAtomicPartition ccsGaborVec ∧
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsGaborVec k)) ∧
    (∀ k, ¬ Commute stdEventA (projVec (ccsGaborVec k))) ∧
    ¬ IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsGaborVec k)) := by
  rcases ccsGaborVec_eq_tmul with ⟨h0, h1, h2, h3⟩
  refine and_of_pair (isProduct_of_tmul4 orthonormal_ccsGaborVec h0 h1 h2 h3) fun hprod ↦
    ⟨isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition hprod,
      and_of_pair (fun k ↦ ?_) fun hnc h ↦ hnc 0 (isCommutingPartition_iff.mp h 0).1⟩
  have hn := orthonormal_ccsGaborVec.1 k
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsGaborVec_0,
    ccsGaborVec_1, ccsGaborVec_2, ccsGaborVec_3] at hn ⊢ <;>
    rw [commute_stdEventA_mk_iff hn] <;> norm_num

/-- Rotated single-qubit ket `U_θ |0⟩` (`L947–959`). -/
noncomputable def rotQubitKet0 (θ : ℝ) : Qubit :=
  (Real.cos (θ / 2) : ℂ) • qubitKet0 + (Real.sin (θ / 2) : ℂ) • qubitKet1

lemma rotQubitKet0_def (θ : ℝ) : rotQubitKet0 θ =
    (Real.cos (θ / 2) : ℂ) • qubitKet0 + (Real.sin (θ / 2) : ℂ) • qubitKet1 := by rfl

/-- Rotated single-qubit ket `U_θ |1⟩` (`L947–959`). -/
noncomputable def rotQubitKet1 (θ : ℝ) : Qubit :=
  (-(Real.sin (θ / 2) : ℂ)) • qubitKet0 + (Real.cos (θ / 2) : ℂ) • qubitKet1

lemma rotQubitKet1_def (θ : ℝ) : rotQubitKet1 θ =
    (-(Real.sin (θ / 2) : ℂ)) • qubitKet0 + (Real.cos (θ / 2) : ℂ) • qubitKet1 := by rfl

/-- Tensor-product factorizations `\label{eq:CCSclassU}` (`L952–959`). -/
theorem ccsClassUVec_eq_tmul (θ : ℝ) :
    ccsClassUVec θ 0 = rotQubitKet0 θ ⊗ₜ[ℂ] rotQubitKet0 θ ∧
      ccsClassUVec θ 1 = rotQubitKet0 θ ⊗ₜ[ℂ] rotQubitKet1 θ ∧
      ccsClassUVec θ 2 = rotQubitKet1 θ ⊗ₜ[ℂ] rotQubitKet0 θ ∧
      ccsClassUVec θ 3 = rotQubitKet1 θ ⊗ₜ[ℂ] rotQubitKet1 θ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ccsClassUVec_0, ccsClassUVec_1, ccsClassUVec_2,
    ccsClassUVec_3, rotQubitKet0_def, rotQubitKet1_def, qubit_lin_tmul] <;> congr 1 <;> ring

/-- `ccsClassUVec θ`: product atomic, bipartite strongly trivial, commuting iff `θ ∈ πℤ` (`L963`).
-/
theorem ccsClassUVec_properties (θ : ℝ) : IsProductAtomicPartition (ccsClassUVec θ) ∧
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsClassUVec θ k)) ∧
    (IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) ↔
      ∃ m : ℤ, θ = m * Real.pi) := by
  rcases ccsClassUVec_eq_tmul θ with ⟨h0, h1, h2, h3⟩
  refine and_of_pair (isProduct_of_tmul4 (orthonormal_ccsClassUVec θ) h0 h1 h2 h3) fun hprod ↦
    ⟨isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition hprod, ?_⟩
  rw [← cs_zero_iff_pi, isCommutingPartition_iff]; refine ⟨fun hall ↦ ?_, fun hcs k ↦ ?_⟩
  · have h0c := (hall 0).1; rw [ccsClassUVec_0] at h0c
    rcases (commute_stdEventA_mk_iff (ccsClassUVec_0 θ ▸ (orthonormal_ccsClassUVec θ).1 0)).mp
      h0c with ⟨h10, _⟩ | ⟨_, h01⟩
    · exact mul_comm (Real.cos (θ / 2)) _ ▸ (by exact_mod_cast h10)
    · exact_mod_cast h01
  · have hn := (orthonormal_ccsClassUVec θ).1 k
    rcases mul_eq_zero.mp hcs with hc | hs <;> (fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsClassUVec_0, ccsClassUVec_1,
        ccsClassUVec_2, ccsClassUVec_3] at hn ⊢ <;>
      rw [commute_stdEvents_mk_iff hn] <;> simp [*])

end Papers.arxiv_2411_05468
