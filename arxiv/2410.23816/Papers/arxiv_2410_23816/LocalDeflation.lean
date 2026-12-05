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
public import Papers.arxiv_2410_23816.GlobalMassScaling
public import Papers.arxiv_2410_23816.LocalPreliminaries

/-!
# Conventional Mass Scaling, Local Deflation, and Eigenvalue Stabilization

Formalization of Sections 2.2.2, 2.2.3, and the local deflation element spectral formula in
Section 3.2 of Voet, Sande, and Buffa, *A theoretical analysis of mass scaling techniques*
(`arXiv:2410.23816v2`). All results in this module are proved under standard Lean axioms.

## Main declarations

* `cmsScaledElem`, `cmsScaledElemFirst`, `cmsScaledElem_posDef`, `cms_elem_min_ge_one`,
  `cms_elem_max_le_alpha`, `cms_elem_min_eq_one`, `cms_elem_max_eq_alpha`,
  `cms_eigenfreq_bounds`, `cms_first_eigenfreq_bounds`: conventional mass scaling element
  matrices, extreme element eigenvalues, and global eigenfrequency ratio bounds (`cor: CMS`).
* `localDeflationSt1Mass`, `localDeflationSt1Mass_posDef`, `localDeflationSt1_elem_eigs`,
  `local_deflation_st1_bounds`, `local_deflation_st1_eig_gap_iff`,
  `local_deflation_st1_elem_max_eig`: local deflation Strategy 1 (`cor: local_deflation_st1`),
  eigenvalue-ordering violation threshold (`eq: eig_gap`), and exact scaled element largest
  eigenvalue formula.
* `localDeflationSt2Mass`, `localDeflationSt2Mass_posDef`, `localDeflationSt2_elem_eigs`,
  `local_deflation_st2_bounds`, `local_deflation_st2_criticalTimeStep_bounds`: local deflation
  Strategy 2 (`cor: local_deflation_st2`) and the central-difference critical time step ratio
  bound.
* `stabilized_mass_cond_bound`: condition number upper bound for eigenvalue-stabilized cut
  element mass matrices.
* `local_deflation_witness`: concrete non-degenerate 2-element witness jointly inhabiting the
  hypotheses of the CMS and local deflation bounds.

## Source correspondence

Corresponds to Section 2.2.2 (`cor: CMS`), Section 2.2.3 (`cor: local_deflation_st1`,
`cor: local_deflation_st2`, critical time step remark, and cut-element eigenvalue stabilization
condition number bound), and Section 3.2 (`eq: eig_gap` and exact Strategy 1 element largest
eigenvalue formula) of `arXiv:2410.23816v2` (`main.tex`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2410_23816

/-! ### Section 2.2.2: Conventional Mass Scaling -/

section ConventionalMassScaling

/-- Element lumped mass matrix under conventional mass scaling: diagonal entries indexed by `S`
are scaled by `α`, while the remaining diagonal entries are left unchanged. -/
def cmsScaledElem {ιₑ : Type*} [DecidableEq ιₑ] (d : ιₑ → ℝ) (S : ιₑ → Prop)
    [DecidablePred S] (α : ℝ) : Matrix ιₑ ιₑ ℝ :=
  diagonal (fun j ↦ if S j then α * d j else d j)

theorem cmsScaledElem_def {ιₑ : Type*} [DecidableEq ιₑ] (d : ιₑ → ℝ) (S : ιₑ → Prop)
    [DecidablePred S] (α : ℝ) :
    cmsScaledElem d S α = diagonal (fun j ↦ if S j then α * d j else d j) := by
  rfl

@[simp]
theorem cmsScaledElem_apply {ιₑ : Type*} [DecidableEq ιₑ] (d : ιₑ → ℝ) (S : ιₑ → Prop)
    [DecidablePred S] (α : ℝ) (i j : ιₑ) :
    cmsScaledElem d S α i j = if i = j then (if S i then α * d i else d i) else 0 := by
  simp [cmsScaledElem_def, Matrix.diagonal_apply]

/-- Conventional mass scaling on `Fin m` scaling the first `r` diagonal entries by `α`. -/
def cmsScaledElemFirst {m : ℕ} (d : Fin m → ℝ) (r : ℕ) (α : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  cmsScaledElem d (fun j : Fin m ↦ j.1 < r) α

theorem cmsScaledElemFirst_def {m : ℕ} (d : Fin m → ℝ) (r : ℕ) (α : ℝ) :
    cmsScaledElemFirst d r α = diagonal (fun j : Fin m ↦ if j.1 < r then α * d j else d j) := by
  rfl

theorem cmsScaledElemFirst_eq_cmsScaledElem {m : ℕ} (d : Fin m → ℝ) (r : ℕ) (α : ℝ) :
    cmsScaledElemFirst d r α = cmsScaledElem d (fun j : Fin m ↦ j.1 < r) α := by
  rfl

/-- Conventional mass scaling preserves positive definiteness for positive diagonal entries `d`
and `α > 0`. -/
theorem cmsScaledElem_posDef {ιₑ : Type*} [DecidableEq ιₑ] {d : ιₑ → ℝ}
    (hd : ∀ j, 0 < d j) (S : ιₑ → Prop) [DecidablePred S] {α : ℝ} (hα : 0 < α) :
    (cmsScaledElem d S α).PosDef := by
  rw [cmsScaledElem_def]
  apply Matrix.PosDef.diagonal
  intro j
  split_ifs
  · exact mul_pos hα (hd j)
  · exact hd j

/-- Prefix conventional mass scaling preserves positive definiteness for positive `d` and
`α > 0`. -/
theorem cmsScaledElemFirst_posDef {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) (r : ℕ) {α : ℝ}
    (hα : 0 < α) : (cmsScaledElemFirst d r α).PosDef :=
  cmsScaledElem_posDef hd (fun j : Fin m ↦ j.1 < r) hα

private theorem cms_elem_quad_bounds {ιₑ : Type*} [Fintype ιₑ] [DecidableEq ιₑ] {d : ιₑ → ℝ}
    (hd : ∀ j, 0 < d j) (S : ιₑ → Prop) [DecidablePred S] {α : ℝ} (hα : 1 ≤ α) (x : ιₑ → ℝ) :
    x ⬝ᵥ diagonal d *ᵥ x ≤ x ⬝ᵥ cmsScaledElem d S α *ᵥ x ∧
      x ⬝ᵥ cmsScaledElem d S α *ᵥ x ≤ α * (x ⬝ᵥ diagonal d *ᵥ x) := by
  rw [cmsScaledElem_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnonneg : 0 ≤ x j * x j := mul_self_nonneg (x j)
    have hcoeff : d j ≤ if S j then α * d j else d j := by
      split_ifs
      · nlinarith [hd j]
      · exact le_rfl
    have hmul := mul_le_mul_of_nonneg_right hcoeff hnonneg
    linarith
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnonneg : 0 ≤ x j * x j := mul_self_nonneg (x j)
    have hcoeff : (if S j then α * d j else d j) ≤ α * d j := by
      split_ifs
      · exact le_rfl
      · nlinarith [hd j]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hnonneg
    linarith

/-- Lower bound `1 ≤ λ₁(M̄_e, M_e)` for conventional mass scaling with `α ≥ 1`. -/
theorem cms_elem_min_ge_one {ιₑ : Type*} [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ]
    {d : ιₑ → ℝ} (hd : ∀ j, 0 < d j) (S : ιₑ → Prop) [DecidablePred S]
    {α : ℝ} (hα : 1 ≤ α) :
    1 ≤ genEigenvalues
      (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
      (Matrix.PosDef.diagonal hd) ⟨0, Fintype.card_pos⟩ := by
  refine le_genEigenvalues_zero_of_forall_le
    (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
    (Matrix.PosDef.diagonal hd) fun x hx ↦ ?_
  rw [genRayleighQuotient_def]
  have hden : 0 < x ⬝ᵥ diagonal d *ᵥ x := by
    simpa using (Matrix.PosDef.diagonal hd).dotProduct_mulVec_pos hx
  rw [le_div_iff₀ hden, one_mul]
  exact (cms_elem_quad_bounds hd S hα x).1

/-- Upper bound `λ_m(M̄_e, M_e) ≤ α` for conventional mass scaling with `α ≥ 1`. -/
theorem cms_elem_max_le_alpha {ιₑ : Type*} [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ]
    {d : ιₑ → ℝ} (hd : ∀ j, 0 < d j) (S : ιₑ → Prop) [DecidablePred S]
    {α : ℝ} (hα : 1 ≤ α) :
    genEigenvalues
      (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
      (Matrix.PosDef.diagonal hd)
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ α := by
  refine genEigenvalues_last_le_of_forall_le
    (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
    (Matrix.PosDef.diagonal hd) fun x hx ↦ ?_
  rw [genRayleighQuotient_def]
  have hden : 0 < x ⬝ᵥ diagonal d *ᵥ x := by
    simpa using (Matrix.PosDef.diagonal hd).dotProduct_mulVec_pos hx
  rw [div_le_iff₀ hden]
  exact (cms_elem_quad_bounds hd S hα x).2

private theorem cms_rayleigh_single {ιₑ : Type*} [Fintype ιₑ] [DecidableEq ιₑ] {d : ιₑ → ℝ}
    (hd : ∀ j, 0 < d j) (S : ιₑ → Prop) [DecidablePred S] (α : ℝ) (j₀ : ιₑ) :
    genRayleighQuotient (cmsScaledElem d S α) (diagonal d) (Pi.single j₀ 1) =
      if S j₀ then α else 1 := by
  rw [genRayleighQuotient_def, cmsScaledElem_def]
  have hnum : Pi.single j₀ (1 : ℝ) ⬝ᵥ
      diagonal (fun j ↦ if S j then α * d j else d j) *ᵥ Pi.single j₀ (1 : ℝ) =
      if S j₀ then α * d j₀ else d j₀ := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hden : Pi.single j₀ (1 : ℝ) ⬝ᵥ diagonal d *ᵥ Pi.single j₀ (1 : ℝ) = d j₀ := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnum, hden]
  have hdj : d j₀ ≠ 0 := ne_of_gt (hd j₀)
  split_ifs
  · exact mul_div_cancel_right₀ α hdj
  · exact div_self hdj

/-- Exact minimum generalized eigenvalue `λ₁(M̄_e, M_e) = 1` when at least one diagonal entry is
unscaled. -/
theorem cms_elem_min_eq_one {ιₑ : Type*} [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ]
    {d : ιₑ → ℝ} (hd : ∀ j, 0 < d j) (S : ιₑ → Prop) [DecidablePred S]
    {α : ℝ} (hα : 1 ≤ α) (hunscaled : ∃ j, ¬ S j) :
    genEigenvalues
      (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
      (Matrix.PosDef.diagonal hd) ⟨0, Fintype.card_pos⟩ = 1 := by
  rcases hunscaled with ⟨j₀, hj₀⟩
  apply le_antisymm _ (cms_elem_min_ge_one hd S hα)
  have hx0 : (Pi.single j₀ (1 : ℝ) : ιₑ → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 j₀
    simp at this
  have hle := genEigenvalues_zero_le_genRayleighQuotient
    (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
    (Matrix.PosDef.diagonal hd) hx0
  rw [cms_rayleigh_single hd S α j₀] at hle
  simpa [hj₀] using hle

/-- Exact maximum generalized eigenvalue `λ_m(M̄_e, M_e) = α` when at least one diagonal entry is
scaled. -/
theorem cms_elem_max_eq_alpha {ιₑ : Type*} [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ]
    {d : ιₑ → ℝ} (hd : ∀ j, 0 < d j) (S : ιₑ → Prop) [DecidablePred S]
    {α : ℝ} (hα : 1 ≤ α) (hscaled : ∃ j, S j) :
    genEigenvalues
      (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
      (Matrix.PosDef.diagonal hd)
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = α := by
  rcases hscaled with ⟨j₀, hj₀⟩
  apply le_antisymm (cms_elem_max_le_alpha hd S hα)
  have hx0 : (Pi.single j₀ (1 : ℝ) : ιₑ → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 j₀
    simp at this
  have hle := genRayleighQuotient_le_genEigenvalues_last
    (cmsScaledElem_posDef hd S (lt_of_lt_of_le zero_lt_one hα)).isHermitian
    (Matrix.PosDef.diagonal hd) hx0
  rw [cms_rayleigh_single hd S α j₀] at hle
  simpa [hj₀] using hle

/-- Global eigenfrequency ratio bounds for conventional mass scaling with uniform scaling factor
`α > 1`: `1 ≤ ω_i / ω̄_i ≤ √α` (`cor: CMS`). -/
theorem cms_eigenfreq_bounds {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {de : E → ιₑ → ℝ} (hde : ∀ e j, 0 < de e j)
    (Se : E → ιₑ → Prop) [∀ e, DecidablePred (Se e)]
    {α : ℝ} (hα : 1 < α) (i : Fin (Fintype.card ι)) :
    let hM := assembleMatrix_posDef φ (fun e ↦ Matrix.PosDef.diagonal (hde e)) hcov
    let hMbar := assembleMatrix_posDef φ
      (fun e ↦ cmsScaledElem_posDef (hde e) (Se e) (lt_trans zero_lt_one hα)) hcov
    1 ≤ eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ∧
      eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ≤ Real.sqrt α := by
  have h := local_eigenfreq_ratio_bounds φ hcov hK
    (fun e ↦ Matrix.PosDef.diagonal (hde e))
    (fun e ↦ cmsScaledElem_posDef (hde e) (Se e) (lt_trans zero_lt_one hα))
    (fun e ↦ cms_elem_min_ge_one (hde e) (Se e) (le_of_lt hα))
    (fun e ↦ cms_elem_max_le_alpha (hde e) (Se e) (le_of_lt hα)) i
  simpa only [Real.sqrt_one] using h

/-- Specialization of `cor: CMS` to scaling the first `r` diagonal entries of each element lumped
mass matrix by `α > 1`. -/
theorem cms_first_eigenfreq_bounds {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} [NeZero m]
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {de : E → Fin m → ℝ} (hde : ∀ e j, 0 < de e j)
    (r : ℕ) {α : ℝ} (hα : 1 < α) (i : Fin (Fintype.card ι)) :
    let hM := assembleMatrix_posDef φ (fun e ↦ Matrix.PosDef.diagonal (hde e)) hcov
    let hMbar := assembleMatrix_posDef φ
      (fun e ↦ cmsScaledElemFirst_posDef (hde e) r (lt_trans zero_lt_one hα)) hcov
    1 ≤ eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ∧
      eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ≤ Real.sqrt α :=
  cms_eigenfreq_bounds φ hcov hK hde (fun _ j ↦ j.1 < r) hα i

end ConventionalMassScaling

/-! ### Section 2.2.3 & Section 3.2: Local Deflation — Strategy 1 -/

section LocalDeflationStrategy1

/-- Element scaled mass matrix under local deflation Strategy 1 (`f(λ) = 0`, `g(λ) = α`). -/
def localDeflationSt1Mass {m : ℕ} (Me Ue : Matrix (Fin m) (Fin m) ℝ) (de : Fin m → ℝ)
    (r : ℕ) (hr : r ≤ m) (α : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  deflatedB Me Ue de r hr (fun _ ↦ α)

theorem localDeflationSt1Mass_def {m : ℕ} (Me Ue : Matrix (Fin m) (Fin m) ℝ) (de : Fin m → ℝ)
    (r : ℕ) (hr : r ≤ m) (α : ℝ) :
    localDeflationSt1Mass Me Ue de r hr α = deflatedB Me Ue de r hr (fun _ ↦ α) := by
  rfl

/-- Positive definiteness of the Strategy 1 locally deflated element mass matrix for `α ≥ 0`. -/
theorem localDeflationSt1Mass_posDef {m r : ℕ} {Me Ue : Matrix (Fin m) (Fin m) ℝ}
    (hMe : Me.IsHermitian) (de : Fin m → ℝ) (hUe_M : Ueᵀ * Me * Ue = 1)
    (hr : r ≤ m) {α : ℝ} (hα : 0 ≤ α) :
    (localDeflationSt1Mass Me Ue de r hr α).PosDef := by
  rw [localDeflationSt1Mass_def]
  exact deflatedB_posDef hMe hUe_M hr (fun _ ↦ α) fun _ ↦ by linarith

/-- Exact generalized eigenvalues of `(M̄_e, M_e)` under local deflation Strategy 1: the first
`m - r` eigenvalues equal `1` and the last `r` eigenvalues equal `1 + α`. -/
theorem localDeflationSt1_elem_eigs {m r : ℕ} {Me Ue : Matrix (Fin m) (Fin m) ℝ}
    (hMe : Me.PosDef) (de : Fin m → ℝ) (hUe_M : Ueᵀ * Me * Ue = 1)
    (hr : r ≤ m) {α : ℝ} (hα : 0 ≤ α) (k : Fin (Fintype.card (Fin m))) :
    genEigenvalues (localDeflationSt1Mass_posDef hMe.isHermitian de hUe_M hr hα).isHermitian
        hMe k =
      if k.1 < m - r then 1 else 1 + α := by
  have hcong : Ueᵀ * localDeflationSt1Mass Me Ue de r hr α * Ue =
      diagonal (fun j : Fin m ↦ if j.1 < m - r then 1 else 1 + α) := by
    rw [localDeflationSt1Mass_def]
    exact deflated_congruence_B hMe.isHermitian de hUe_M hr (fun _ ↦ α)
  have hmono : Monotone (fun j : Fin m ↦ if j.1 < m - r then (1 : ℝ) else 1 + α) := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    by_cases ha : a.1 < m - r <;> by_cases hb : b.1 < m - r
    · simp [ha, hb]
    · simp [ha, hb, hα]
    · omega
    · simp [ha, hb]
  simpa using genEigenvalues_of_simultaneous_diag_mono
    (localDeflationSt1Mass_posDef hMe.isHermitian de hUe_M hr hα).isHermitian hMe
    Ue (Fintype.card_fin m) hmono hcong hUe_M k

/-- Global eigenfrequency ratio bounds for local deflation Strategy 1:
`1 ≤ ω_i / ω̄_i ≤ √(1 + α)` (`cor: local_deflation_st1`). -/
theorem local_deflation_st1_bounds {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} [NeZero m]
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {Me Ue : E → Matrix (Fin m) (Fin m) ℝ} (de : E → Fin m → ℝ)
    (hMe : ∀ e, (Me e).PosDef) (hUe_M : ∀ e, (Ue e)ᵀ * Me e * Ue e = 1)
    (r : ℕ) (hr : r ≤ m) {α : ℝ} (hα : 0 ≤ α) (i : Fin (Fintype.card ι)) :
    let hM := assembleMatrix_posDef φ hMe hcov
    let hMbar := assembleMatrix_posDef φ
      (fun e ↦ localDeflationSt1Mass_posDef (hMe e).isHermitian (de e) (hUe_M e) hr hα) hcov
    1 ≤ eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ∧
      eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ≤ Real.sqrt (1 + α) := by
  have hlo : ∀ e, (1 : ℝ) ≤ genEigenvalues
      (localDeflationSt1Mass_posDef (hMe e).isHermitian (de e) (hUe_M e) hr hα).isHermitian
      (hMe e) ⟨0, Fintype.card_pos⟩ := by
    intro e
    rw [localDeflationSt1_elem_eigs (hMe e) (de e) (hUe_M e) hr hα]
    split_ifs <;> linarith
  have hhi : ∀ e, genEigenvalues
      (localDeflationSt1Mass_posDef (hMe e).isHermitian (de e) (hUe_M e) hr hα).isHermitian
      (hMe e) ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 1 + α := by
    intro e
    rw [localDeflationSt1_elem_eigs (hMe e) (de e) (hUe_M e) hr hα]
    split_ifs <;> linarith
  have h := local_eigenfreq_ratio_bounds φ hcov hK hMe
    (fun e ↦ localDeflationSt1Mass_posDef (hMe e).isHermitian (de e) (hUe_M e) hr hα) hlo hhi i
  simpa only [Real.sqrt_one] using h

/-- Eigenvalue-ordering violation threshold for local deflation Strategy 1 (`eq: eig_gap`):
`λ_{m-r+1} / (1 + α) < λ_{m-r}` holds if and only if `α > λ_{m-r+1} / λ_{m-r} - 1`. -/
theorem local_deflation_st1_eig_gap_iff {m r : ℕ} (hr0 : 0 < r) (hrm : r < m)
    {de : Fin m → ℝ} (hpos : 0 < de ⟨m - r - 1, by omega⟩) {α : ℝ} (hα : 0 < 1 + α) :
    de ⟨m - r, by omega⟩ / (1 + α) < de ⟨m - r - 1, by omega⟩ ↔
      de ⟨m - r, by omega⟩ / de ⟨m - r - 1, by omega⟩ - 1 < α := by
  rw [div_lt_iff₀ hα, sub_lt_iff_lt_add', div_lt_iff₀ hpos, mul_comm (de ⟨m - r - 1, by omega⟩)]

/-- Exact largest generalized eigenvalue of the locally deflated element pair `(K_e, M̄_e)` under
Strategy 1: `λ_m(K_e, M̄_e) = max (λ_{m-r}(K_e, M_e)) (λ_m(K_e, M_e) / (1 + α))`. -/
theorem local_deflation_st1_elem_max_eig {m r : ℕ} (hr0 : 0 < r) (hrm : r < m)
    {Ke Me Ue : Matrix (Fin m) (Fin m) ℝ} {de : Fin m → ℝ}
    (hKe : Ke.PosSemidef) (hMe : Me.PosDef) (hde : Monotone de)
    (hUe_K : Ueᵀ * Ke * Ue = diagonal de) (hUe_M : Ueᵀ * Me * Ue = 1)
    {α : ℝ} (hα : 0 < α) :
    genEigenvalues hKe.isHermitian
        (localDeflationSt1Mass_posDef hMe.isHermitian de hUe_M (le_of_lt hrm) (le_of_lt hα))
        ⟨Fintype.card (Fin m) - 1, by rw [Fintype.card_fin]; omega⟩ =
      max (de ⟨m - r - 1, by omega⟩) (de ⟨m - 1, by omega⟩ / (1 + α)) := by
  have hg : ∀ j : Fin r, 0 < 1 + (fun _ : ℝ ↦ α) (de ⟨m - r + j.1, by omega⟩) := fun _ ↦ by
    linarith
  have hKbar : deflatedA Ke Me Ue de r (le_of_lt hrm) (fun _ ↦ 0) = Ke := by
    rw [deflatedA_def]; simp
  rcases low_rank_pert_AB_eigenvalues hKe.isHermitian hMe.isHermitian hUe_K hUe_M
    (le_of_lt hrm) (fun _ ↦ 0) (fun _ ↦ α) hg with ⟨σ, hσ⟩
  set hMbar := localDeflationSt1Mass_posDef hMe.isHermitian de hUe_M (le_of_lt hrm) (le_of_lt hα)
  have hσ' : ∀ k : Fin m,
      genEigenvalues hKe.isHermitian hMbar (Fin.cast (Fintype.card_fin m).symm (σ k)) =
        if k.1 < m - r then de k else de k / (1 + α) := by
    intro k
    have hcongr := congrFun (genEigenvalues_congr hKbar
      (localDeflationSt1Mass_def Me Ue de r (le_of_lt hrm) α).symm
      (deflatedA_isHermitian hKe.isHermitian Me Ue de r (le_of_lt hrm) (fun _ ↦ 0))
      (deflatedB_posDef hMe.isHermitian hUe_M (le_of_lt hrm) (fun _ ↦ α) hg)
      hKe.isHermitian hMbar) (Fin.cast (Fintype.card_fin m).symm (σ k))
    have hk := hσ k
    rw [hcongr] at hk
    simpa only [add_zero] using hk
  set kmax : Fin (Fintype.card (Fin m)) :=
    ⟨Fintype.card (Fin m) - 1, by rw [Fintype.card_fin]; omega⟩
  apply le_antisymm
  · set k₀ : Fin m := σ.symm (Fin.cast (Fintype.card_fin m) kmax)
    have hidx : Fin.cast (Fintype.card_fin m).symm (σ k₀) = kmax := by
      ext; simp [k₀]
    rw [← hidx, hσ' k₀]
    by_cases hk₀ : k₀.1 < m - r
    · simp only [hk₀, ↓reduceIte]
      have hle : de k₀ ≤ de ⟨m - r - 1, by omega⟩ :=
        hde (show k₀ ≤ ⟨m - r - 1, by omega⟩ by simp only [Fin.le_def]; omega)
      exact le_trans hle (le_max_left _ _)
    · simp only [hk₀, ↓reduceIte]
      have hle : de k₀ ≤ de ⟨m - 1, by omega⟩ :=
        hde (show k₀ ≤ ⟨m - 1, by omega⟩ by simp only [Fin.le_def]; omega)
      have hdiv : de k₀ / (1 + α) ≤ de ⟨m - 1, by omega⟩ / (1 + α) :=
        div_le_div_of_nonneg_right hle (by linarith)
      exact le_trans hdiv (le_max_right _ _)
  · refine max_le ?_ ?_
    · have hk₁ := hσ' ⟨m - r - 1, by omega⟩
      have hlt : (⟨m - r - 1, by omega⟩ : Fin m).1 < m - r := by dsimp; omega
      simp only [hlt, ↓reduceIte] at hk₁
      rw [← hk₁]
      exact genEigenvalues_mono hKe.isHermitian hMbar
        (show Fin.cast (Fintype.card_fin m).symm (σ ⟨m - r - 1, by omega⟩) ≤ kmax by
          simp only [Fin.le_def, kmax, Fin.val_cast, Fintype.card_fin]; omega)
    · have hk₂ := hσ' ⟨m - 1, by omega⟩
      have hnlt : ¬ (⟨m - 1, by omega⟩ : Fin m).1 < m - r := by dsimp; omega
      simp only [hnlt, ↓reduceIte] at hk₂
      rw [← hk₂]
      exact genEigenvalues_mono hKe.isHermitian hMbar
        (show Fin.cast (Fintype.card_fin m).symm (σ ⟨m - 1, by omega⟩) ≤ kmax by
          simp only [Fin.le_def, kmax, Fin.val_cast, Fintype.card_fin]; omega)

end LocalDeflationStrategy1

/-! ### Section 2.2.3: Local Deflation — Strategy 2 -/

section LocalDeflationStrategy2

/-- Element scaled mass matrix under local deflation Strategy 2 (`eq: mass_scaling`):
`f(λ) = 0` and `g_e(λ) = λ / λ_{m-r}(K_e, M_e) - 1`. -/
def localDeflationSt2Mass {m : ℕ} (Me Ue : Matrix (Fin m) (Fin m) ℝ) (de : Fin m → ℝ)
    (r : ℕ) (hr : r < m) : Matrix (Fin m) (Fin m) ℝ :=
  deflatedB Me Ue de r (le_of_lt hr) (fun lam ↦ lam / de ⟨m - r - 1, by omega⟩ - 1)

theorem localDeflationSt2Mass_def {m : ℕ} (Me Ue : Matrix (Fin m) (Fin m) ℝ) (de : Fin m → ℝ)
    (r : ℕ) (hr : r < m) :
    localDeflationSt2Mass Me Ue de r hr =
      deflatedB Me Ue de r (le_of_lt hr) (fun lam ↦ lam / de ⟨m - r - 1, by omega⟩ - 1) := by
  rfl

/-- Positive definiteness of the Strategy 2 locally deflated element mass matrix when `de` is
monotone and the cutoff eigenvalue `λ_{m-r}` is strictly positive. -/
theorem localDeflationSt2Mass_posDef {m r : ℕ} (hr : r < m)
    {Me Ue : Matrix (Fin m) (Fin m) ℝ} (hMe : Me.IsHermitian)
    {de : Fin m → ℝ} (hde : Monotone de) (hcut_pos : 0 < de ⟨m - r - 1, by omega⟩)
    (hUe_M : Ueᵀ * Me * Ue = 1) :
    (localDeflationSt2Mass Me Ue de r hr).PosDef := by
  rw [localDeflationSt2Mass_def]
  refine deflatedB_posDef hMe hUe_M (le_of_lt hr) _ fun j ↦ ?_
  have hle : de ⟨m - r - 1, by omega⟩ ≤ de ⟨m - r + j.1, by omega⟩ :=
    hde (show (⟨m - r - 1, by omega⟩ : Fin m) ≤ ⟨m - r + j.1, by omega⟩ by
      simp only [Fin.le_def]; omega)
  have hpos : 0 < de ⟨m - r + j.1, by omega⟩ := lt_of_lt_of_le hcut_pos hle
  linarith [div_pos hpos hcut_pos]

/-- Exact generalized eigenvalues of `(M̄_e, M_e)` under local deflation Strategy 2: `1` for
`k < m - r` and `de k / de (m - r - 1)` for `k ≥ m - r`. -/
theorem localDeflationSt2_elem_eigs {m r : ℕ} (hr : r < m)
    {Me Ue : Matrix (Fin m) (Fin m) ℝ} (hMe : Me.PosDef)
    {de : Fin m → ℝ} (hde : Monotone de) (hcut_pos : 0 < de ⟨m - r - 1, by omega⟩)
    (hUe_M : Ueᵀ * Me * Ue = 1) (k : Fin (Fintype.card (Fin m))) :
    genEigenvalues
        (localDeflationSt2Mass_posDef hr hMe.isHermitian hde hcut_pos hUe_M).isHermitian hMe k =
      if k.1 < m - r then 1
      else de (Fin.cast (Fintype.card_fin m) k) / de ⟨m - r - 1, by omega⟩ := by
  have hcong : Ueᵀ * localDeflationSt2Mass Me Ue de r hr * Ue =
      diagonal (fun j : Fin m ↦
        if j.1 < m - r then 1 else de j / de ⟨m - r - 1, by omega⟩) := by
    rw [localDeflationSt2Mass_def,
      deflated_congruence_B hMe.isHermitian de hUe_M (le_of_lt hr)]
    congr 1
    ext j
    split_ifs <;> ring
  have hmono : Monotone (fun j : Fin m ↦
      if j.1 < m - r then (1 : ℝ) else de j / de ⟨m - r - 1, by omega⟩) := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    by_cases ha : a.1 < m - r <;> by_cases hb : b.1 < m - r
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte]
      have hle : de ⟨m - r - 1, by omega⟩ ≤ de b :=
        hde (show (⟨m - r - 1, by omega⟩ : Fin m) ≤ b by simp only [Fin.le_def]; omega)
      exact (one_le_div hcut_pos).mpr hle
    · omega
    · simp only [ha, hb, ↓reduceIte]
      exact div_le_div_of_nonneg_right (hde hab) (le_of_lt hcut_pos)
  simpa using genEigenvalues_of_simultaneous_diag_mono
    (localDeflationSt2Mass_posDef hr hMe.isHermitian hde hcut_pos hUe_M).isHermitian hMe
    Ue (Fintype.card_fin m) hmono hcong hUe_M k

/-- Global eigenfrequency ratio bounds for local deflation Strategy 2:
`1 ≤ ω_i / ω̄_i ≤ max_e (ω_{m,e} / ω_{m-r,e})` (`cor: local_deflation_st2`). -/
theorem local_deflation_st2_bounds {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m r : ℕ} [NeZero m] (hr : r < m)
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {Ke Me Ue : E → Matrix (Fin m) (Fin m) ℝ} {de : E → Fin m → ℝ}
    (hKe : ∀ e, (Ke e).PosSemidef) (hMe : ∀ e, (Me e).PosDef)
    (hde : ∀ e, Monotone (de e)) (hcut_pos : ∀ e, 0 < de e ⟨m - r - 1, by omega⟩)
    (hUe_K : ∀ e, (Ue e)ᵀ * Ke e * Ue e = diagonal (de e))
    (hUe_M : ∀ e, (Ue e)ᵀ * Me e * Ue e = 1)
    (i : Fin (Fintype.card ι)) :
    let hM := assembleMatrix_posDef φ hMe hcov
    let hMbar := assembleMatrix_posDef φ
      (fun e ↦ localDeflationSt2Mass_posDef hr (hMe e).isHermitian (hde e) (hcut_pos e) (hUe_M e))
      hcov
    1 ≤ eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ∧
      eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i ≤
        Finset.univ.sup' Finset.univ_nonempty (fun e ↦
          eigenfreq (hKe e).isHermitian (hMe e)
              ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
            eigenfreq (hKe e).isHermitian (hMe e)
              ⟨m - r - 1, by rw [Fintype.card_fin]; omega⟩) := by
  set kmax : Fin (Fintype.card (Fin m)) :=
    ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set kcut : Fin (Fintype.card (Fin m)) := ⟨m - r - 1, by rw [Fintype.card_fin]; omega⟩
  set S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun e ↦
    eigenfreq (hKe e).isHermitian (hMe e) kmax / eigenfreq (hKe e).isHermitian (hMe e) kcut)
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact le_trans
      (div_nonneg (eigenfreq_nonneg (hKe e₀).isHermitian (hMe e₀) kmax)
        (eigenfreq_nonneg (hKe e₀).isHermitian (hMe e₀) kcut))
      (Finset.le_sup' (fun e ↦ eigenfreq (hKe e).isHermitian (hMe e) kmax /
        eigenfreq (hKe e).isHermitian (hMe e) kcut) (Finset.mem_univ e₀))
  have hlo : ∀ e, (1 : ℝ) ≤ genEigenvalues
      (localDeflationSt2Mass_posDef hr (hMe e).isHermitian (hde e) (hcut_pos e)
        (hUe_M e)).isHermitian (hMe e) ⟨0, Fintype.card_pos⟩ := by
    intro e
    rw [localDeflationSt2_elem_eigs hr (hMe e) (hde e) (hcut_pos e) (hUe_M e)]
    have h0lt : (0 : ℕ) < m - r := by omega
    simp [h0lt]
  have hhi : ∀ e, genEigenvalues
      (localDeflationSt2Mass_posDef hr (hMe e).isHermitian (hde e) (hcut_pos e)
        (hUe_M e)).isHermitian (hMe e) kmax ≤ S ^ 2 := by
    intro e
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
    have hratio_sq : (eigenfreq (hKe e).isHermitian (hMe e) kmax /
        eigenfreq (hKe e).isHermitian (hMe e) kcut) ^ 2 =
        de e ⟨m - 1, by omega⟩ / de e ⟨m - r - 1, by omega⟩ := by
      rw [div_pow, eigenfreq_sq (hKe e) (hMe e) kmax, eigenfreq_sq (hKe e) (hMe e) kcut,
        heig_max, heig_cut]
    have hval : genEigenvalues
        (localDeflationSt2Mass_posDef hr (hMe e).isHermitian (hde e) (hcut_pos e)
          (hUe_M e)).isHermitian (hMe e) kmax =
        de e ⟨m - 1, by omega⟩ / de e ⟨m - r - 1, by omega⟩ := by
      rw [localDeflationSt2_elem_eigs hr (hMe e) (hde e) (hcut_pos e) (hUe_M e) kmax, hcast_max]
      by_cases hr0 : r = 0
      · subst hr0
        have hlt : kmax.1 < m - 0 := by simp only [kmax, Fintype.card_fin]; omega
        simp only [hlt, ↓reduceIte]
        exact (div_self (ne_of_gt (hcut_pos e))).symm
      · have hnlt : ¬ kmax.1 < m - r := by simp only [kmax, Fintype.card_fin]; omega
        simp only [hnlt, ↓reduceIte]
    rw [hval, ← hratio_sq]
    have hle_S : eigenfreq (hKe e).isHermitian (hMe e) kmax /
        eigenfreq (hKe e).isHermitian (hMe e) kcut ≤ S :=
      Finset.le_sup' (fun e ↦ eigenfreq (hKe e).isHermitian (hMe e) kmax /
        eigenfreq (hKe e).isHermitian (hMe e) kcut) (Finset.mem_univ e)
    have hnonneg : 0 ≤ eigenfreq (hKe e).isHermitian (hMe e) kmax /
        eigenfreq (hKe e).isHermitian (hMe e) kcut :=
      div_nonneg (eigenfreq_nonneg (hKe e).isHermitian (hMe e) kmax)
        (eigenfreq_nonneg (hKe e).isHermitian (hMe e) kcut)
    exact pow_le_pow_left₀ hnonneg hle_S 2
  have h := local_eigenfreq_ratio_bounds φ hcov hK hMe
    (fun e ↦ localDeflationSt2Mass_posDef hr (hMe e).isHermitian (hde e) (hcut_pos e) (hUe_M e))
    hlo hhi i
  simpa only [Real.sqrt_one, Real.sqrt_sq hS_nonneg] using h

/-- Central-difference critical time step ratio bounds for local deflation Strategy 2:
`1 ≤ Δt̄_c / Δt_c ≤ max_e (Δt̄_{c,e} / Δt_{c,e})` (Remark following `cor: local_deflation_st2`). -/
theorem local_deflation_st2_criticalTimeStep_bounds {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m r : ℕ} [NeZero m] (hr : r < m)
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {Ke Me Ue : E → Matrix (Fin m) (Fin m) ℝ} {de : E → Fin m → ℝ}
    (hKe : ∀ e, (Ke e).PosSemidef) (hMe : ∀ e, (Me e).PosDef)
    (hde : ∀ e, Monotone (de e)) (hcut_pos : ∀ e, 0 < de e ⟨m - r - 1, by omega⟩)
    (hUe_K : ∀ e, (Ue e)ᵀ * Ke e * Ue e = diagonal (de e))
    (hUe_M : ∀ e, (Ue e)ᵀ * Me e * Ue e = 1) :
    let hM := assembleMatrix_posDef φ hMe hcov
    let hMbare := fun e ↦
      localDeflationSt2Mass_posDef hr (hMe e).isHermitian (hde e) (hcut_pos e) (hUe_M e)
    let hMbar := assembleMatrix_posDef φ hMbare hcov
    1 ≤ criticalTimeStep hK.isHermitian hMbar / criticalTimeStep hK.isHermitian hM ∧
      criticalTimeStep hK.isHermitian hMbar / criticalTimeStep hK.isHermitian hM ≤
        Finset.univ.sup' Finset.univ_nonempty (fun e ↦
          criticalTimeStep (hKe e).isHermitian (hMbare e) /
            criticalTimeStep (hKe e).isHermitian (hMe e)) := by
  intro hM hMbare hMbar
  set kmaxG : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set kmax : Fin (Fintype.card (Fin m)) :=
    ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set kcut : Fin (Fintype.card (Fin m)) := ⟨m - r - 1, by rw [Fintype.card_fin]; omega⟩
  have hbound := local_deflation_st2_bounds hr φ hcov hK hKe hMe hde hcut_pos hUe_K hUe_M kmaxG
  rw [criticalTimeStep_ratio hK hM hMbar]
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun e ↦
        criticalTimeStep (hKe e).isHermitian (hMbare e) /
          criticalTimeStep (hKe e).isHermitian (hMe e)) =
      Finset.univ.sup' Finset.univ_nonempty (fun e ↦
        eigenfreq (hKe e).isHermitian (hMe e) kmax /
          eigenfreq (hKe e).isHermitian (hMe e) kcut) := by
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun e _ ↦ ?_
    have hcast_max : Fin.cast (Fintype.card_fin m) kmax = ⟨m - 1, by omega⟩ := by
      ext; simp [kmax]
    have hcast_cut : Fin.cast (Fintype.card_fin m) kcut = ⟨m - r - 1, by omega⟩ := by
      ext; simp [kcut]
    have heig_max : genEigenvalues (hKe e).isHermitian (hMe e) kmax =
        de e ⟨m - 1, by omega⟩ := by
      rw [genEigenvalues_of_simultaneous_diag_mono (hKe e).isHermitian (hMe e) (Ue e)
        (Fintype.card_fin m) (hde e) (hUe_K e) (hUe_M e) kmax, hcast_max]
    have heig_cut : genEigenvalues (hKe e).isHermitian (hMe e) kcut =
        de e ⟨m - r - 1, by omega⟩ := by
      rw [genEigenvalues_of_simultaneous_diag_mono (hKe e).isHermitian (hMe e) (Ue e)
        (Fintype.card_fin m) (hde e) (hUe_K e) (hUe_M e) kcut, hcast_cut]
    have heig_bar : genEigenvalues (hKe e).isHermitian (hMbare e) kmax =
        de e ⟨m - r - 1, by omega⟩ := by
      have hg := global_deflation_mass_scaling_eigenvalues hr (hKe e).isHermitian
        (hMe e).isHermitian (hde e) (hUe_K e) (hUe_M e) (hcut_pos e) kmax
      dsimp only at hg
      have hg_pos : ∀ j : Fin r,
          0 < 1 + (fun lam ↦ lam / de e ⟨m - r - 1, by omega⟩ - 1)
            (de e ⟨m - r + j.1, by omega⟩) := by
        intro j
        have hle : de e ⟨m - r - 1, by omega⟩ ≤ de e ⟨m - r + j.1, by omega⟩ :=
          hde e (show (⟨m - r - 1, by omega⟩ : Fin m) ≤ ⟨m - r + j.1, by omega⟩ by
            simp only [Fin.le_def]; omega)
        linarith [div_pos (lt_of_lt_of_le (hcut_pos e) hle) (hcut_pos e)]
      have hcongr := congrFun (genEigenvalues_congr rfl
        (localDeflationSt2Mass_def (Me e) (Ue e) (de e) r hr).symm
        (hKe e).isHermitian (deflatedB_posDef (hMe e).isHermitian (hUe_M e) (le_of_lt hr) _ hg_pos)
        (hKe e).isHermitian (hMbare e)) kmax
      rw [← hcongr, hg, hcast_max]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hnlt : ¬ m - 1 < m - r := by omega
        simp [hnlt]
    have htop_pos : 0 < de e ⟨m - 1, by omega⟩ :=
      lt_of_lt_of_le (hcut_pos e)
        (hde e (show (⟨m - r - 1, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by
          simp only [Fin.le_def]; omega))
    have hω_max_ne : eigenfreq (hKe e).isHermitian (hMe e) kmax ≠ 0 := by
      rw [eigenfreq_def, heig_max]
      exact ne_of_gt (Real.sqrt_pos.mpr htop_pos)
    have hω_cut_ne : eigenfreq (hKe e).isHermitian (hMe e) kcut ≠ 0 := by
      rw [eigenfreq_def, heig_cut]
      exact ne_of_gt (Real.sqrt_pos.mpr (hcut_pos e))
    have hω_bar_eq : eigenfreq (hKe e).isHermitian (hMbare e) kmax =
        eigenfreq (hKe e).isHermitian (hMe e) kcut := by
      rw [eigenfreq_def, eigenfreq_def, heig_bar, heig_cut]
    rw [criticalTimeStep_def, criticalTimeStep_def]
    change (2 / eigenfreq (hKe e).isHermitian (hMbare e) kmax) /
        (2 / eigenfreq (hKe e).isHermitian (hMe e) kmax) = _
    rw [hω_bar_eq]
    field_simp [hω_max_ne, hω_cut_ne]
  rw [hsup_eq]
  exact hbound

end LocalDeflationStrategy2

/-! ### Section 2.2.3: Cut-Element Eigenvalue Stabilization Condition Number Bound -/

section EigenvalueStabilization

/-- Condition number upper bound for eigenvalue-stabilized element mass matrices: if every
stabilized element mass matrix satisfies `ε ≤ λ₁(M̄_e)` and `λ_m(M̄_e) ≤ λ_m(M_e)`, then
`κ(M̄) ≤ (p_max / ε) * max_e λ_m(M_e)`. -/
theorem stabilized_mass_cond_bound {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Me Mbare : E → Matrix ιₑ ιₑ ℝ}
    (hMe : ∀ e, (Me e).PosDef) (hMbare : ∀ e, (Mbare e).PosDef)
    {ε : ℝ} (hε : 0 < ε)
    (hlo : ∀ e, ε ≤ (hMbare e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
    (hhi : ∀ e, (hMbare e).isHermitian.eigenvaluesInc
        ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (hMe e).isHermitian.eigenvaluesInc
        ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    condNum (assembleMatrix_posDef φ hMbare hcov) ≤
      (maxNodeMultiplicity φ : ℝ) / ε *
        Finset.univ.sup' Finset.univ_nonempty
          (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
            ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  have hcond := (upper_cond_M φ hcov hMbare).2
  set lamMaxBar := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ (hMbare e).isHermitian.eigenvaluesInc
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  set lamMinBar := Finset.univ.inf' Finset.univ_nonempty
    (fun e ↦ (hMbare e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
  set lamMax := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  have hmin_ge : ε ≤ lamMinBar :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun e _ ↦ hlo e
  have hmax_le : lamMaxBar ≤ lamMax :=
    (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun e _ ↦
      le_trans (hhi e) (Finset.le_sup' (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
        ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) (Finset.mem_univ e))
  have hlamMax_nonneg : 0 ≤ lamMax := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact le_trans ((hMe e₀).posSemidef.eigenvaluesInc_nonneg _)
      (Finset.le_sup' (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
        ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) (Finset.mem_univ e₀))
  have hdiv : lamMaxBar / lamMinBar ≤ lamMax / ε :=
    div_le_div₀ hlamMax_nonneg hmax_le hε hmin_ge
  calc condNum (assembleMatrix_posDef φ hMbare hcov)
      ≤ (maxNodeMultiplicity φ : ℝ) * (lamMaxBar / lamMinBar) := hcond
    _ ≤ (maxNodeMultiplicity φ : ℝ) * (lamMax / ε) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = (maxNodeMultiplicity φ : ℝ) / ε * lamMax := by ring

end EigenvalueStabilization

/-! ### Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-degenerate 2-element witness (`m = 3`, `r = 1`, `n = 4` sharing 2 interior nodes,
positive diagonal element mass matrices, distinct positive generalized eigenvalues, `α = 2`)
jointly inhabiting the hypotheses of `cms_eigenfreq_bounds`, `local_deflation_st1_bounds`,
`local_deflation_st2_bounds`, and `local_deflation_st2_criticalTimeStep_bounds`. -/
theorem local_deflation_witness :
    ∃ (φ : Fin 2 → (Fin 3 ↪ Fin 4))
      (K : Matrix (Fin 4) (Fin 4) ℝ)
      (Ke Me Ue : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (dm de : Fin 2 → Fin 3 → ℝ)
      (α : ℝ),
      (∀ i : Fin 4, ∃ e k, φ e k = i) ∧
      K.PosDef ∧
      (∀ e, Me e = diagonal (dm e)) ∧
      (∀ e j, 0 < dm e j) ∧
      (∀ e, (Ke e).PosSemidef) ∧
      (∀ e, (Me e).PosDef) ∧
      (∀ e, Monotone (de e)) ∧
      (∀ e, 0 < de e ⟨3 - 1 - 1, by omega⟩) ∧
      (∀ e, (Ue e)ᵀ * Ke e * Ue e = diagonal (de e)) ∧
      (∀ e, (Ue e)ᵀ * Me e * Ue e = 1) ∧
      1 < α ∧ 0 < α ∧ 0 ≤ α := by
  let φ0 : Fin 3 ↪ Fin 4 :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let φ1 : Fin 3 ↪ Fin 4 :=
    ⟨fun k ↦ ⟨k.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  let φ : Fin 2 → (Fin 3 ↪ Fin 4) := fun e ↦ if e = 0 then φ0 else φ1
  let dm : Fin 2 → Fin 3 → ℝ :=
    fun e k ↦ if e = 0 then (k.1 : ℝ) + 1 else (k.1 : ℝ) + 2
  let de : Fin 2 → Fin 3 → ℝ :=
    fun e k ↦ if e = 0 then (k.1 : ℝ) + 1 else 2 * (k.1 : ℝ) + 1
  let Me : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun e ↦ diagonal (dm e)
  let Ke : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun e ↦ diagonal (fun k ↦ dm e k * de e k)
  let Ue : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun e ↦ diagonal (fun k ↦ (Real.sqrt (dm e k))⁻¹)
  have hcov : ∀ i : Fin 4, ∃ e k, φ e k = i := by
    intro i
    fin_cases i
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨1, 2, rfl⟩
  have hdm : ∀ e j, 0 < dm e j := by
    intro e j
    fin_cases e <;> fin_cases j <;> norm_num [dm]
  have hde_pos : ∀ e j, 0 < de e j := by
    intro e j
    fin_cases e <;> fin_cases j <;> norm_num [de]
  have hKe_pd : ∀ e, (Ke e).PosDef := fun e ↦
    Matrix.PosDef.diagonal fun k ↦ mul_pos (hdm e k) (hde_pos e k)
  have hMe_pd : ∀ e, (Me e).PosDef := fun e ↦ Matrix.PosDef.diagonal (hdm e)
  refine ⟨φ, assembleMatrix φ Ke, Ke, Me, Ue, dm, de, 2,
    hcov, assembleMatrix_posDef φ hKe_pd hcov, fun _ ↦ rfl, hdm,
    fun e ↦ (hKe_pd e).posSemidef, hMe_pd, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro e a b hab
    have hab' : (a.1 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_le.mpr hab
    by_cases he : e = 0 <;> simp only [de, he, ↓reduceIte] <;> linarith
  · intro e
    exact hde_pos e ⟨3 - 1 - 1, by omega⟩
  · intro e
    ext a b
    simp only [Ue, Ke, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < dm e a := hdm e a
      have hsq : (Real.sqrt (dm e a))⁻¹ * dm e a * (Real.sqrt (dm e a))⁻¹ = 1 := by
        rw [mul_assoc, mul_comm (dm e a), ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      simp only [↓reduceIte]
      calc (Real.sqrt (dm e a))⁻¹ * (dm e a * de e a) * (Real.sqrt (dm e a))⁻¹
          = ((Real.sqrt (dm e a))⁻¹ * dm e a * (Real.sqrt (dm e a))⁻¹) * de e a := by ring
        _ = de e a := by rw [hsq, one_mul]
    · simp [hab]
  · intro e
    ext a b
    simp only [Ue, Me, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < dm e a := hdm e a
      simp only [↓reduceIte]
      rw [mul_assoc, mul_comm (dm e a), ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    · simp [hab]

end NonVacuityWitness

end Papers.arxiv_2410_23816

end
