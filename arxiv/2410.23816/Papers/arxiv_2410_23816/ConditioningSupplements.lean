module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A theoretical analysis of mass scaling techniques", arXiv:2410.23816 (v2),
   https://arxiv.org/abs/2410.23816. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23816.Defs
public import Papers.arxiv_2410_23816.LocalPreliminaries
public import Papers.arxiv_2410_23816.LocalDeflation
public import Papers.arxiv_2410_23816.HexahedralScaling

/-!
# Conditioning Supplements for Local Mass Scaling and Olovsson Asymptotics

Supplemental condition number bounds and asymptotic conditioning identities for Voet, Sande,
and Buffa, *A theoretical analysis of mass scaling techniques* (`arXiv:2410.23816v2`). All
results in this module are proved under standard Lean axioms: CMS and local deflation condition
number bounds (Section 3.2), exact connectivity sum identities (`v2` Section 3.1), and the
Olovsson gamma-form, asymptotic condition number bound, and witness (Section 3.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_23816

open Matrix

/-! ### Section 3.2: Condition Number Bounds for CMS and Local Deflation -/

section ConditioningBounds

/-- Condition number ratio bound for conventional mass scaling with scaling factor `α ≥ 1`:
`κ(M̄) / κ(M) ≤ α`. -/
theorem cms_cond_bound {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {de : E → ιₑ → ℝ} (hde : ∀ e j, 0 < de e j)
    (Se : E → ιₑ → Prop) [∀ e, DecidablePred (Se e)] {α : ℝ} (hα : 1 ≤ α) :
    condNum (assembleMatrix_posDef φ
        (fun e ↦ cmsScaledElem_posDef (hde e) (Se e) (lt_of_lt_of_le zero_lt_one hα)) hcov) /
      condNum (assembleMatrix_posDef φ (fun e ↦ Matrix.PosDef.diagonal (hde e)) hcov) ≤ α := by
  simpa using local_cond_ratio_bound φ hcov (fun e ↦ Matrix.PosDef.diagonal (hde e))
    (fun e ↦ cmsScaledElem_posDef (hde e) (Se e) (lt_of_lt_of_le zero_lt_one hα)) zero_lt_one
    (fun e ↦ cms_elem_min_ge_one (hde e) (Se e) hα)
    (fun e ↦ cms_elem_max_le_alpha (hde e) (Se e) hα)

/-- Specialization of `cms_cond_bound` to scaling the first `r` diagonal entries of each
element lumped mass matrix by `α ≥ 1`. -/
theorem cms_first_cond_bound {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} [NeZero m]
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {de : E → Fin m → ℝ} (hde : ∀ e j, 0 < de e j) (r : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    condNum (assembleMatrix_posDef φ
        (fun e ↦ cmsScaledElemFirst_posDef (hde e) r (lt_of_lt_of_le zero_lt_one hα)) hcov) /
      condNum (assembleMatrix_posDef φ (fun e ↦ Matrix.PosDef.diagonal (hde e)) hcov) ≤ α := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have heq : assembleMatrix φ (fun e ↦ cmsScaledElemFirst (de e) r α) =
      assembleMatrix φ (fun e ↦ cmsScaledElem (de e) (fun j : Fin m ↦ j.1 < r) α) :=
    congrArg (assembleMatrix φ) (funext fun e ↦ cmsScaledElemFirst_eq_cmsScaledElem (de e) r α)
  have hc := Matrix.IsHermitian.eigenvaluesInc_congr heq
    (assembleMatrix_posDef φ (fun e ↦ cmsScaledElemFirst_posDef (hde e) r hα_pos)
      hcov).isHermitian
    (assembleMatrix_posDef φ
      (fun e ↦ cmsScaledElem_posDef (hde e) (fun j : Fin m ↦ j.1 < r) hα_pos) hcov).isHermitian
  have hmax := congrFun hc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have h0 := congrFun hc ⟨0, Fintype.card_pos⟩
  rw [condNum_def, hmax, h0, ← condNum_def]
  exact cms_cond_bound φ hcov hde (fun _ j ↦ j.1 < r) hα

/-- Condition number ratio bound for local deflation Strategy 1 (`α ≥ 0`, `r ≤ m`):
`κ(M̄) / κ(M) ≤ 1 + α`. -/
theorem local_deflation_st1_cond_bound {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} [NeZero m]
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Me Ue : E → Matrix (Fin m) (Fin m) ℝ} (de : E → Fin m → ℝ)
    (hMe : ∀ e, (Me e).PosDef) (hUe_M : ∀ e, (Ue e)ᵀ * Me e * Ue e = 1)
    (r : ℕ) (hr : r ≤ m) {α : ℝ} (hα : 0 ≤ α) :
    condNum (assembleMatrix_posDef φ
        (fun e ↦ localDeflationSt1Mass_posDef (hMe e).isHermitian (de e) (hUe_M e) hr hα) hcov) /
      condNum (assembleMatrix_posDef φ hMe hcov) ≤ 1 + α := by
  set hMbare := fun e ↦
    localDeflationSt1Mass_posDef (hMe e).isHermitian (de e) (hUe_M e) hr hα
  have hlo : ∀ e, (1 : ℝ) ≤ genEigenvalues (hMbare e).isHermitian (hMe e)
      ⟨0, Fintype.card_pos⟩ := fun e ↦ by
    rw [localDeflationSt1_elem_eigs (hMe e) (de e) (hUe_M e) hr hα]
    split_ifs <;> linarith
  have hhi : ∀ e, genEigenvalues (hMbare e).isHermitian (hMe e)
      ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 1 + α := fun e ↦ by
    rw [localDeflationSt1_elem_eigs (hMe e) (de e) (hUe_M e) hr hα]
    split_ifs <;> linarith
  simpa using local_cond_ratio_bound φ hcov hMe hMbare zero_lt_one hlo hhi

/-- Condition number ratio bound for local deflation Strategy 2 (`r < m`):
`κ(M̄) / κ(M) ≤ max_e (λ_m(K_e, M_e) / λ_{m-r}(K_e, M_e))`. -/
theorem local_deflation_st2_cond_bound {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m r : ℕ} [NeZero m] (hr : r < m)
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Ke Me Ue : E → Matrix (Fin m) (Fin m) ℝ} {de : E → Fin m → ℝ}
    (hKe : ∀ e, (Ke e).PosSemidef) (hMe : ∀ e, (Me e).PosDef)
    (hde : ∀ e, Monotone (de e)) (hcut_pos : ∀ e, 0 < de e ⟨m - r - 1, by omega⟩)
    (hUe_K : ∀ e, (Ue e)ᵀ * Ke e * Ue e = diagonal (de e))
    (hUe_M : ∀ e, (Ue e)ᵀ * Me e * Ue e = 1) :
    condNum (assembleMatrix_posDef φ
        (fun e ↦ localDeflationSt2Mass_posDef hr (hMe e).isHermitian
          (hde e) (hcut_pos e) (hUe_M e)) hcov) /
      condNum (assembleMatrix_posDef φ hMe hcov) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun e ↦
        genEigenvalues (hKe e).isHermitian (hMe e)
            ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
          genEigenvalues (hKe e).isHermitian (hMe e)
            ⟨m - r - 1, by rw [Fintype.card_fin]; omega⟩) := by
  set kmax : Fin (Fintype.card (Fin m)) :=
    ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set kcut : Fin (Fintype.card (Fin m)) := ⟨m - r - 1, by rw [Fintype.card_fin]; omega⟩
  set hMbare := fun e ↦
    localDeflationSt2Mass_posDef hr (hMe e).isHermitian (hde e) (hcut_pos e) (hUe_M e)
  have hlo : ∀ e, (1 : ℝ) ≤ genEigenvalues (hMbare e).isHermitian (hMe e)
      ⟨0, Fintype.card_pos⟩ := fun e ↦ by
    rw [localDeflationSt2_elem_eigs hr (hMe e) (hde e) (hcut_pos e) (hUe_M e)]
    have h0lt : (0 : ℕ) < m - r := by omega
    simp [h0lt]
  have hhi : ∀ e, genEigenvalues (hMbare e).isHermitian (hMe e) kmax ≤
      Finset.univ.sup' Finset.univ_nonempty (fun e ↦
        genEigenvalues (hKe e).isHermitian (hMe e) kmax /
          genEigenvalues (hKe e).isHermitian (hMe e) kcut) := fun e ↦ by
    have hcast_max : Fin.cast (Fintype.card_fin m) kmax = ⟨m - 1, by omega⟩ := by
      ext; simp [kmax]
    have hcast_cut : Fin.cast (Fintype.card_fin m) kcut = ⟨m - r - 1, by omega⟩ := by
      ext; simp [kcut]
    have heig_max : genEigenvalues (hKe e).isHermitian (hMe e) kmax = de e ⟨m - 1, by omega⟩ := by
      rw [genEigenvalues_of_simultaneous_diag_mono (hKe e).isHermitian (hMe e) (Ue e)
        (Fintype.card_fin m) (hde e) (hUe_K e) (hUe_M e) kmax, hcast_max]
    have heig_cut : genEigenvalues (hKe e).isHermitian (hMe e) kcut =
        de e ⟨m - r - 1, by omega⟩ := by
      rw [genEigenvalues_of_simultaneous_diag_mono (hKe e).isHermitian (hMe e) (Ue e)
        (Fintype.card_fin m) (hde e) (hUe_K e) (hUe_M e) kcut, hcast_cut]
    have hval : genEigenvalues (hMbare e).isHermitian (hMe e) kmax =
        de e ⟨m - 1, by omega⟩ / de e ⟨m - r - 1, by omega⟩ := by
      rw [localDeflationSt2_elem_eigs hr (hMe e) (hde e) (hcut_pos e) (hUe_M e) kmax, hcast_max]
      by_cases hr0 : r = 0
      · subst hr0
        have hlt : kmax.1 < m - 0 := by simp only [kmax, Fintype.card_fin]; omega
        simp only [hlt, ↓reduceIte]
        exact (div_self (ne_of_gt (hcut_pos e))).symm
      · have hnlt : ¬ kmax.1 < m - r := by simp only [kmax, Fintype.card_fin]; omega
        simp only [hnlt, ↓reduceIte]
    rw [hval, ← heig_max, ← heig_cut]
    exact Finset.le_sup' (fun e ↦ genEigenvalues (hKe e).isHermitian (hMe e) kmax /
      genEigenvalues (hKe e).isHermitian (hMe e) kcut) (Finset.mem_univ e)
  simpa using local_cond_ratio_bound φ hcov hMe hMbare zero_lt_one hlo hhi

end ConditioningBounds

/-! ### Section 3.1: Connectivity Sum Identities -/

section ConnectivityIdentities

/-- Sum of node multiplicities equals the total number of element-local DOFs:
`∑ i, p_i = N * m`. -/
theorem sum_nodeMultiplicity_eq {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [Fintype ι]
    [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) :
    ∑ i : ι, nodeMultiplicity φ i = Fintype.card E * Fintype.card ιₑ := by
  have hrow : ∀ (i : ι) (e : E),
      (if ∃ k : ιₑ, φ e k = i then 1 else 0) = ∑ k : ιₑ, (if φ e k = i then 1 else 0) := by
    intro i e
    by_cases h : ∃ k : ιₑ, φ e k = i
    · rcases h with ⟨k₀, hk₀⟩
      have hex : ∃ k : ιₑ, φ e k = i := ⟨k₀, hk₀⟩
      simp only [hex, ↓reduceIte]
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hk; rw [← hk₀]; simp [(φ e).injective.eq_iff, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [not_exists.mp h]
  have hcol : ∀ (e : E) (k : ιₑ), ∑ i : ι, (if φ e k = i then 1 else 0) = 1 := by
    intro e k
    rw [Finset.sum_eq_single (φ e k)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc ∑ i : ι, nodeMultiplicity φ i
      = ∑ i : ι, ∑ e : E, ∑ k : ιₑ, (if φ e k = i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [nodeMultiplicity_def, Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_congr rfl fun e _ ↦ hrow i e
    _ = ∑ e : E, ∑ i : ι, ∑ k : ιₑ, (if φ e k = i then 1 else 0) := Finset.sum_comm
    _ = ∑ e : E, ∑ k : ιₑ, ∑ i : ι, (if φ e k = i then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = Fintype.card E * Fintype.card ιₑ := by simp [hcol]

/-- Average-connectivity identity for the normalized constant vector `x₁ = (1 / √n) 1`:
`‖L x₁‖₂² = (1 / n) ∑ i, p_i = (m N) / n`. -/
theorem globalExtract_norm_sq_const_eq_avg_multiplicity {E ιₑ ι : Type*}
    [Fintype E] [Fintype ιₑ] [Fintype ι] [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) :
    let x₁ : ι → ℝ := fun _ ↦ 1 / Real.sqrt (Fintype.card ι)
    (globalExtract φ *ᵥ x₁) ⬝ᵥ (globalExtract φ *ᵥ x₁) =
        (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (nodeMultiplicity φ i : ℝ) ∧
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (nodeMultiplicity φ i : ℝ) =
        (Fintype.card ιₑ * Fintype.card E : ℝ) / (Fintype.card ι : ℝ) := by
  intro x₁
  have hsq : (1 / Real.sqrt (Fintype.card ι)) ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨?_, ?_⟩
  · rw [dotProduct_globalExtract_self]
    simp only [x₁, hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · have hnat : ((∑ i : ι, nodeMultiplicity φ i : ℕ) : ℝ) =
        ((Fintype.card E * Fintype.card ιₑ : ℕ) : ℝ) :=
      congrArg Nat.cast (sum_nodeMultiplicity_eq φ)
    push_cast at hnat
    rw [show (∑ i : ι, (nodeMultiplicity φ i : ℝ)) = (Fintype.card ιₑ * Fintype.card E : ℝ) by
      linarith, one_div_mul_eq_div]

end ConnectivityIdentities

/-! ### Section 3.1: Olovsson Gamma-Form and Asymptotic Conditioning Bound -/

section OlovssonAsymptotics

/-- Gamma-parameterized form of the 8-node Olovsson scaled element mass matrix with
`m_e = 56 γ_e`: `M̄_e = γ_e ((7 + 8 β) I_8 - β e eᵀ) = γ_e (7 I_8 + β (8 I_8 - e eᵀ))`. -/
theorem olovssonScaledMass8_eq_gamma_form (γₑ β : ℝ) :
    olovssonScaledMass8 β (56 * γₑ) =
        γₑ • ((7 + 8 * β) • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
          β • Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ))) ∧
      olovssonScaledMass8 β (56 * γₑ) =
        γₑ • ((7 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
          β • ((8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
            Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [olovssonScaledMass8_def, Matrix.add_apply, olovssonMass8_apply, olovssonScaling8_entry]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    split_ifs <;> ring
  · ext i j
    rw [olovssonScaledMass8_def, Matrix.add_apply, olovssonMass8_apply, olovssonScaling8_entry]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    split_ifs <;> ring

private theorem eigenvaluesInc_eq_mul_genEigenvalues_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (k : Fin (Fintype.card ι)) :
    hA.isHermitian.eigenvaluesInc k =
      c * genEigenvalues hA.isHermitian (Matrix.PosDef.one.smul hc) k := by
  have hray : ∀ x : ι → ℝ, x ≠ 0 →
      genRayleighQuotient (1 : Matrix ι ι ℝ) (c • (1 : Matrix ι ι ℝ)) x = c⁻¹ := by
    intro x hx
    rw [genRayleighQuotient_def, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hxpos : 0 < x ⬝ᵥ x := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
    field_simp [ne_of_gt hxpos, ne_of_gt hc]
  have h1lo : c⁻¹ ≤ genEigenvalues Matrix.isHermitian_one (Matrix.PosDef.one.smul hc)
      ⟨0, Fintype.card_pos⟩ :=
    le_genEigenvalues_zero_of_forall_le Matrix.isHermitian_one (Matrix.PosDef.one.smul hc)
      fun x hx ↦ le_of_eq (hray x hx).symm
  have h1hi : genEigenvalues Matrix.isHermitian_one (Matrix.PosDef.one.smul hc)
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c⁻¹ :=
    genEigenvalues_last_le_of_forall_le Matrix.isHermitian_one (Matrix.PosDef.one.smul hc)
      fun x hx ↦ le_of_eq (hray x hx)
  obtain ⟨hlo, hhi⟩ := eig_bounds_first hA (Matrix.PosDef.one.smul hc) Matrix.PosDef.one k
  rw [genEigenvalues_one_right] at hlo hhi
  have hnn : 0 ≤ hA.isHermitian.eigenvaluesInc k := hA.eigenvaluesInc_nonneg k
  have heq : genEigenvalues hA.isHermitian (Matrix.PosDef.one.smul hc) k =
      hA.isHermitian.eigenvaluesInc k * c⁻¹ :=
    le_antisymm (le_trans hhi (mul_le_mul_of_nonneg_left h1hi hnn))
      (le_trans (mul_le_mul_of_nonneg_left h1lo hnn) hlo)
  rw [heq]; field_simp [ne_of_gt hc]

private theorem olovsson_elem24_std_eig_eq {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ)
    (k : Fin (Fintype.card (Fin 3 × Fin 8))) :
    (olovssonScaledMassElem_posDef hβ hm).isHermitian.eigenvaluesInc k =
      (mₑ / 8) * genEigenvalues (olovssonScaledMassElem_posDef hβ hm).isHermitian
        (olovssonMassElem_posDef hm) k := by
  have hc : 0 < mₑ / 8 := div_pos hm (by norm_num)
  rw [eigenvaluesInc_eq_mul_genEigenvalues_smul_one
    (olovssonScaledMassElem_posDef hβ hm).posSemidef hc]
  have hcongr := congrFun (genEigenvalues_congr rfl (olovssonMassElem_eq_smul_one mₑ).symm
    (olovssonScaledMassElem_posDef hβ hm).isHermitian (Matrix.PosDef.one.smul hc)
    (olovssonScaledMassElem_posDef hβ hm).isHermitian (olovssonMassElem_posDef hm)) k
  rw [hcongr]

/-- Asymptotic condition number inequality for the method of Olovsson et al.: for any unit
vector `x₁` attaining `λ₁(M̄)`,
`κ(M̄) / p_max ≤ (1 + (8 / 7) β) (max_e m_e / min_e m_e) / ‖L x₁‖₂²`. -/
theorem olovsson_min_eig_eigenvector_cond_ratio_bound {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β)
    {x₁ : ι → ℝ} (hx₁_norm : x₁ ⬝ᵥ x₁ = 1)
    (hx₁_eig :
      (assembleMatrix_posDef φ
          (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov).isHermitian.eigenvaluesInc
          ⟨0, Fintype.card_pos⟩ =
        x₁ ⬝ᵥ assembleMatrix φ (fun e ↦ olovssonScaledMassElem β (me e)) *ᵥ x₁) :
    condNum (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) /
        (maxNodeMultiplicity φ : ℝ) ≤
      (1 + (8 / 7 : ℝ) * β) *
        (Finset.univ.sup' Finset.univ_nonempty me / Finset.univ.inf' Finset.univ_nonempty me) /
        ((globalExtract φ *ᵥ x₁) ⬝ᵥ (globalExtract φ *ᵥ x₁)) := by
  set hMbar := assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov
  set mMax := Finset.univ.sup' Finset.univ_nonempty me
  set mMin := Finset.univ.inf' Finset.univ_nonempty me
  set Lx1 := (globalExtract φ *ᵥ x₁) ⬝ᵥ (globalExtract φ *ᵥ x₁)
  set pMax := (maxNodeMultiplicity φ : ℝ)
  have hLx1_pos : 0 < Lx1 := lt_of_lt_of_le zero_lt_one <| by
    dsimp only [Lx1]; rw [← hx₁_norm, dotProduct_globalExtract_self, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (1 : ℝ) ≤ (nodeMultiplicity φ i : ℝ) := by
      exact_mod_cast one_le_nodeMultiplicity φ hcov i
    rw [sq]; simpa using mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (x₁ i))
  have hpMax_pos : 0 < pMax := lt_of_lt_of_le zero_lt_one
    (by dsimp only [pMax]; exact_mod_cast one_le_maxNodeMultiplicity φ hcov)
  have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun e _ ↦ hme e
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hmMax_nonneg : 0 ≤ mMax :=
    le_trans (le_of_lt (hme e₀)) (Finset.le_sup' me (Finset.mem_univ e₀))
  have hβ_fac : 0 ≤ 1 + (8 / 7 : ℝ) * β := by linarith
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun e ↦
      (olovssonScaledMassElem_posDef hβ (hme e)).isHermitian.eigenvaluesInc
        ⟨Fintype.card (Fin 3 × Fin 8) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤
      (mMax / 8) * (1 + (8 / 7 : ℝ) * β) := by
    rw [Finset.sup'_le_iff]; intro e _
    rw [olovsson_elem24_std_eig_eq hβ (hme e), olovsson_elem24_max_eig hβ (hme e)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Finset.le_sup' me (Finset.mem_univ e)) (by norm_num)) hβ_fac
  have hlam_max := le_trans (conditioning_FEM_matrices_le_pmax_mul φ
      (fun e ↦ (olovssonScaledMassElem_posDef hβ (hme e)).posSemidef))
    (mul_le_mul_of_nonneg_left hsup_le (le_of_lt hpMax_pos))
  have hq := (assembleMatrix_quadForm_bounds φ
    (fun e ↦ (olovssonScaledMassElem_posDef hβ (hme e)).isHermitian) x₁).1
  rw [← hx₁_eig] at hq
  have hinf_ge : mMin / 8 ≤ Finset.univ.inf' Finset.univ_nonempty (fun e ↦
      (olovssonScaledMassElem_posDef hβ (hme e)).isHermitian.eigenvaluesInc
        ⟨0, Fintype.card_pos⟩) := by
    rw [Finset.le_inf'_iff]; intro e _
    rw [olovsson_elem24_std_eig_eq hβ (hme e), olovsson_elem24_min_eig hβ (hme e), mul_one]
    exact div_le_div_of_nonneg_right (Finset.inf'_le me (Finset.mem_univ e)) (by norm_num)
  have hlam_min := le_trans (mul_le_mul_of_nonneg_right hinf_ge (le_of_lt hLx1_pos)) hq
  have hcond_le : condNum hMbar ≤
      (pMax * ((mMax / 8) * (1 + (8 / 7 : ℝ) * β))) / ((mMin / 8) * Lx1) := by
    rw [condNum_def]
    exact div_le_div₀ (mul_nonneg (le_of_lt hpMax_pos)
        (mul_nonneg (div_nonneg hmMax_nonneg (by norm_num)) hβ_fac))
      hlam_max (mul_pos (div_pos hmMin_pos (by norm_num)) hLx1_pos) hlam_min
  refine le_trans (div_le_div_of_nonneg_right hcond_le (le_of_lt hpMax_pos)) (le_of_eq ?_)
  field_simp [ne_of_gt hpMax_pos, ne_of_gt hmMin_pos, ne_of_gt hLx1_pos]

private def asympTwoHexNodeMap (e : Fin 2) : Fin 8 ↪ Fin 12 where
  toFun j := if e.1 = 0 then ⟨j.1, by omega⟩ else ⟨j.1 + 4, by omega⟩
  inj' a b h := by
    by_cases he : e.1 = 0 <;> simp only [he, ↓reduceIte, Fin.mk.injEq] at h <;> ext <;> omega

private def asympTwoHexOlovssonMap (e : Fin 2) : (Fin 3 × Fin 8) ↪ (Fin 3 × Fin 12) where
  toFun p := (p.1, asympTwoHexNodeMap e p.2)
  inj' p q h := by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 ((asympTwoHexNodeMap e).injective h.2)

private theorem asympTwoHexOlovsson_cov (i : Fin 3 × Fin 12) :
    ∃ e k, asympTwoHexOlovssonMap e k = i := by
  rcases i with ⟨d, n⟩
  by_cases hn : n.1 < 8
  · exact ⟨0, (d, ⟨n.1, hn⟩), by simp [asympTwoHexOlovssonMap, asympTwoHexNodeMap]⟩
  · refine ⟨1, (d, ⟨n.1 - 4, by omega⟩), ?_⟩
    simp only [asympTwoHexOlovssonMap, Function.Embedding.coeFn_mk, asympTwoHexNodeMap,
      Fin.val_one, one_ne_zero, ↓reduceIte, Prod.mk.injEq, true_and]
    exact Fin.ext (by dsimp only; omega)

private def asympTwoHexMass : Fin 2 → ℝ := fun e ↦ if e.1 = 0 then 8 else 16

private theorem asympTwoHexMass_pos (e : Fin 2) : 0 < asympTwoHexMass e := by
  fin_cases e <;> norm_num [asympTwoHexMass]

/-- Non-vacuity witness for `olovsson_min_eig_eigenvector_cond_ratio_bound` on a concrete
two-element hexahedral mesh (`m₀ = 8`, `m₁ = 16`, `β = 1`, `p_max = 2`), constructing a unit
eigenvector `x₁` of `M̄` for `λ₁(M̄)` via `exists_isGenEigenpair_genEigenvalues`. -/
theorem olovsson_asymptotic_cond_witness :
    ∃ (φ : Fin 2 → ((Fin 3 × Fin 8) ↪ (Fin 3 × Fin 12)))
      (hcov : ∀ i, ∃ e k, φ e k = i)
      (me : Fin 2 → ℝ) (hme : ∀ e, 0 < me e) (β : ℝ) (hβ : 0 ≤ β)
      (x₁ : (Fin 3 × Fin 12) → ℝ),
      me 0 = 8 ∧ me 0 ≠ me 1 ∧ maxNodeMultiplicity φ = 2 ∧ x₁ ⬝ᵥ x₁ = 1 ∧
      assembleMatrix φ (fun e ↦ olovssonScaledMassElem β (me e)) *ᵥ x₁ =
        (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e))
          hcov).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ • x₁ ∧
      (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e))
          hcov).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
        x₁ ⬝ᵥ assembleMatrix φ (fun e ↦ olovssonScaledMassElem β (me e)) *ᵥ x₁ ∧
      condNum (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) /
          (maxNodeMultiplicity φ : ℝ) ≤
        (1 + (8 / 7 : ℝ) * β) *
          (Finset.univ.sup' Finset.univ_nonempty me / Finset.univ.inf' Finset.univ_nonempty me) /
          ((globalExtract φ *ᵥ x₁) ⬝ᵥ (globalExtract φ *ᵥ x₁)) := by
  set hMbar := assembleMatrix_posDef asympTwoHexOlovssonMap
    (fun e ↦ olovssonScaledMassElem_posDef zero_le_one (asympTwoHexMass_pos e))
    asympTwoHexOlovsson_cov
  obtain ⟨u, hu⟩ := exists_isGenEigenpair_genEigenvalues
    hMbar.isHermitian Matrix.PosDef.one ⟨0, Fintype.card_pos⟩
  obtain ⟨hu0, hueq⟩ := (isGenEigenpair_iff _ _ _ _).mp hu
  rw [genEigenvalues_one_right, one_mulVec] at hueq
  have hu_dot_pos : 0 < u ⬝ᵥ u := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hu0
  let x₁ : (Fin 3 × Fin 12) → ℝ := (1 / Real.sqrt (u ⬝ᵥ u)) • u
  have hx₁_norm : x₁ ⬝ᵥ x₁ = 1 := by
    simp only [x₁, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hu_dot_pos),
      one_div_mul_cancel (ne_of_gt hu_dot_pos)]
  have hx₁_vec : assembleMatrix asympTwoHexOlovssonMap
      (fun e ↦ olovssonScaledMassElem 1 (asympTwoHexMass e)) *ᵥ x₁ =
      hMbar.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ • x₁ := by
    dsimp only [x₁]; rw [Matrix.mulVec_smul, hueq, smul_comm]
  have hx₁_eig : hMbar.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      x₁ ⬝ᵥ assembleMatrix asympTwoHexOlovssonMap
        (fun e ↦ olovssonScaledMassElem 1 (asympTwoHexMass e)) *ᵥ x₁ := by
    rw [hx₁_vec, dotProduct_smul, hx₁_norm, smul_eq_mul, mul_one]
  refine ⟨asympTwoHexOlovssonMap, asympTwoHexOlovsson_cov, asympTwoHexMass, asympTwoHexMass_pos,
    1, zero_le_one, x₁, by norm_num [asympTwoHexMass], by norm_num [asympTwoHexMass], ?_,
    hx₁_norm, hx₁_vec, hx₁_eig,
    olovsson_min_eig_eigenvector_cond_ratio_bound asympTwoHexOlovssonMap asympTwoHexOlovsson_cov
      asympTwoHexMass_pos zero_le_one hx₁_norm hx₁_eig⟩
  rw [maxNodeMultiplicity_def]; apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro i _
    rw [nodeMultiplicity_def]; exact le_trans (Finset.card_filter_le _ _) (by simp)
  · have hfilt : Finset.univ.filter
        (fun e : Fin 2 ↦ ∃ k : Fin 3 × Fin 8, asympTwoHexOlovssonMap e k = (0, 4)) =
        Finset.univ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases e
      · exact ⟨(0, 4), by simp [asympTwoHexOlovssonMap, asympTwoHexNodeMap]⟩
      · exact ⟨(0, 0), by simp [asympTwoHexOlovssonMap, asympTwoHexNodeMap]⟩
    have h2 : nodeMultiplicity asympTwoHexOlovssonMap (0, 4) = 2 := by
      rw [nodeMultiplicity_def, hfilt]; simp
    exact le_trans (le_of_eq h2.symm)
      (Finset.le_sup' (nodeMultiplicity asympTwoHexOlovssonMap) (Finset.mem_univ _))

end OlovssonAsymptotics

end Papers.arxiv_2410_23816

end
