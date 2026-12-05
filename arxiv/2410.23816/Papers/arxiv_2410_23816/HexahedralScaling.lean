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

/-!
# Hexahedral Local Mass Scaling (Olovsson et al. and Hoffmann et al.)

Formalization of the ad hoc local selective mass scaling methods for linear hexahedral finite
elements due to Olovsson et al. (2005) and Hoffmann et al. (2023), following Sections 2.2.4 and
2.2.5 of Voet, Sande, and Buffa, *A theoretical analysis of mass scaling techniques*
(`arXiv:2410.23816v2`). All results in this module are proved under standard Lean axioms.

## Main declarations

* `olovssonMass8`, `olovssonScaling8`, `olovssonScaledMass8`, `olovssonMassElem`,
  `olovssonScalingElem`, `olovssonScaledMassElem`: 8-node scalar and 24-DOF 3D hexahedral element
  lumped mass, scaling, and scaled mass matrices for the method of Olovsson et al.
* `olovssonScaling8_entry`, `olovssonScaling8_eq_projector`, `olovssonScaling8_mulVec_ones`,
  `olovsson_element_eig`, `olovsson_elem24_min_eig`, `olovsson_elem24_max_eig`: projector form,
  linear-momentum conservation, and exact element generalized spectrum.
* `bounds_olovsson_eigenfreq`, `bounds_olovsson_cond`, `olovsson_upper_cond_Ms`,
  `olovsson_criticalTimeStep_bounds`: eigenfrequency ratio, condition number, and critical time
  step bounds for Olovsson et al.
* `hoffmannA`, `hoffmannG`, `hoffmannMass8`, `hoffmannScaling8`, `hoffmannScaledMass8`,
  `hoffmannMassElem`, `hoffmannScalingElem`, `hoffmannScaledMassElem`: element matrices for the
  method of Hoffmann et al.
* `hoffmannA_eigenvalues`, `hoffmannG_eigenvalues`, `hoffmann_element_eig`,
  `hoffmann_elem24_min_eig`, `hoffmann_elem24_max_eig`: explicit spectra of `A`, `G`, and the
  element pair.
* `bounds_hoffmann_eigenfreq`, `bounds_hoffmann_cond`, `hoffmann_criticalTimeStep_bounds`:
  eigenfrequency ratio, condition number, and critical time step bounds for Hoffmann et al.
* `olovsson_two_hex_witness`, `hoffmann_two_hex_witness`: concrete non-degenerate two-element
  hexahedral mesh witnesses inhabiting all standing hypotheses.

## Source correspondence

Corresponds to Section 2.2.4 (`se: olovsson`, `eq: projector`, `cor: bounds_olovsson`,
`eq: element_eig_olovsson`, `eq: upper_cond_Ms`, and the subsequent remark) and Section 2.2.5
(`se: hoffmann`, `cor: bounds_hoffmann`, `eq: element_eig_hoffmann`) of `arXiv:2410.23816v2`
(`main.tex`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2410_23816

/-! ### Private Linear-Algebra Helpers -/

section Helpers

private theorem posSemidef_one_kronecker {δ ι : Type*} [Finite δ] [DecidableEq δ] [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ((1 : Matrix δ δ ℝ) ⊗ₖ A).PosSemidef := by
  have _ : Fintype δ := Fintype.ofFinite δ
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hAij : A j i = A i j := by
      have h := congrFun (congrFun hA.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply] using h
    by_cases hab : b = a
    · subst hab; simp [hAij]
    · simp [hab, Ne.symm hab]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have hinner : ∑ i : ι, x (a, i) *
        ∑ b : δ, ∑ j : ι, ((if a = b then (1 : ℝ) else 0) * A i j) * x (b, j) =
        (fun i ↦ x (a, i)) ⬝ᵥ A *ᵥ (fun i ↦ x (a, i)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner]
    simpa using hA.dotProduct_mulVec_nonneg (fun i ↦ x (a, i))

private theorem posDef_one_kronecker {δ ι : Type*} [Finite δ] [DecidableEq δ] [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ((1 : Matrix δ δ ℝ) ⊗ₖ A).PosDef := by
  have _ : Fintype δ := Fintype.ofFinite δ
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_one_kronecker (δ := δ) hA.posSemidef).isHermitian, fun x hx ↦ ?_⟩
  have hex : ∃ a : δ, (fun i : ι ↦ x (a, i)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext ⟨a, i⟩
    exact congrFun (hall a) i
  rcases hex with ⟨a₀, ha₀⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hterm : ∀ a : δ, ∑ i : ι, x (a, i) *
      ∑ b : δ, ∑ j : ι, ((if a = b then (1 : ℝ) else 0) * A i j) * x (b, j) =
      (fun i ↦ x (a, i)) ⬝ᵥ A *ᵥ (fun i ↦ x (a, i)) := by
    intro a
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ _, ?_⟩
  · simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (a, i))
  · simpa using hA.dotProduct_mulVec_pos ha₀

private theorem eigenvaluesInc_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (h : (c • (1 : Matrix ι ι ℝ)).IsHermitian) (k : Fin (Fintype.card ι)) :
    h.eigenvaluesInc k = c := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let U : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of (fun i j ↦ if e i = j then 1 else 0)
  have hUTU : Uᵀ * U = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro i _ hi
      have hne : e i ≠ a := fun h' ↦ hi (e.injective (by simpa using h'))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hU1U : Uᵀ * (1 : Matrix ι ι ℝ) * U = 1 := by
    rw [Matrix.mul_one, hUTU]
  have hUcU : Uᵀ * (c • (1 : Matrix ι ι ℝ)) * U = diagonal (fun _ ↦ c) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUTU]
    ext a b
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [← genEigenvalues_one_right h k]
  exact genEigenvalues_of_simultaneous_diag_mono h Matrix.PosDef.one U rfl monotone_const
    hUcU hU1U k

private def hadamardInt (i j : Fin 8) : ℤ :=
  (-1 : ℤ) ^ ((i.1 % 2) * (j.1 % 2) + ((i.1 / 2) % 2) * ((j.1 / 2) % 2) +
    ((i.1 / 4) % 2) * ((j.1 / 4) % 2))

private theorem hadamardInt_sum_col (j : Fin 8) :
    ∑ i : Fin 8, hadamardInt i j = if j = 0 then 8 else 0 := by
  decide +revert

private theorem hadamardInt_orth (a b : Fin 8) :
    ∑ i : Fin 8, hadamardInt i a * hadamardInt i b = if a = b then 8 else 0 := by
  decide +revert

end Helpers

/-! ### Method of Olovsson et al. (2005) -/

section Olovsson

/-- Scalar 8-node lumped mass matrix `M_e = (m_e / 8) I_8` for a linear hexahedral element. -/
def olovssonMass8 (mₑ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (mₑ / 8) • (1 : Matrix (Fin 8) (Fin 8) ℝ)

theorem olovssonMass8_def (mₑ : ℝ) :
    olovssonMass8 mₑ = (mₑ / 8) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  rfl

@[simp]
theorem olovssonMass8_apply (mₑ : ℝ) (i j : Fin 8) :
    olovssonMass8 mₑ i j = if i = j then mₑ / 8 else 0 := by
  rw [olovssonMass8_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Scalar 8-node mass-scaling matrix `E_e = (β m_e / 56) (8 I_8 - e eᵀ)` of Olovsson et al.
(2005). -/
def olovssonScaling8 (β mₑ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (β * mₑ / 56) • ((8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
    Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)))

theorem olovssonScaling8_def (β mₑ : ℝ) :
    olovssonScaling8 β mₑ =
      (β * mₑ / 56) • ((8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
        Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ))) := by
  rfl

/-- Explicit entry formula for `olovssonScaling8`: diagonal entries `7 (β m_e / 56)` and
off-diagonal entries `-(β m_e / 56)`. -/
theorem olovssonScaling8_entry (β mₑ : ℝ) (i j : Fin 8) :
    olovssonScaling8 β mₑ i j =
      if i = j then 7 * (β * mₑ / 56) else -(β * mₑ / 56) := by
  rw [olovssonScaling8_def]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- Projector representation `E_e = (β m_e / 7) (I_8 - u uᵀ)` with `u = (1 / √8) e`
(`eq: projector`). -/
theorem olovssonScaling8_eq_projector (β mₑ : ℝ) :
    olovssonScaling8 β mₑ =
      (β * mₑ / 7) • ((1 : Matrix (Fin 8) (Fin 8) ℝ) -
        Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ) / Real.sqrt 8)
          (fun _ : Fin 8 ↦ (1 : ℝ) / Real.sqrt 8)) := by
  ext i j
  rw [olovssonScaling8_entry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have hsq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  rw [hsq]
  split_ifs <;> ring

/-- Conservation of linear momentum (zero row-sum): the all-ones vector lies in `ker(E_e)`. -/
theorem olovssonScaling8_mulVec_ones (β mₑ : ℝ) :
    olovssonScaling8 β mₑ *ᵥ (fun _ : Fin 8 ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, olovssonScaling8_entry, Pi.zero_apply, mul_one]
  fin_cases i <;> simp [Fin.sum_univ_eight] <;> ring

/-- The scalar Olovsson scaling matrix `E_e` is symmetric positive semidefinite for `β ≥ 0` and
`m_e ≥ 0`. -/
theorem olovssonScaling8_posSemidef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ mₑ) :
    (olovssonScaling8 β mₑ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, olovssonScaling8_entry]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hquad : x ⬝ᵥ olovssonScaling8 β mₑ *ᵥ x =
        (β * mₑ / 112) * ∑ i : Fin 8, ∑ j : Fin 8, (x i - x j) ^ 2 := by
      have hL : x ⬝ᵥ olovssonScaling8 β mₑ *ᵥ x =
          (β * mₑ / 56) * (8 * (∑ i : Fin 8, (x i) ^ 2) - (∑ i : Fin 8, x i) ^ 2) := by
        rw [olovssonScaling8_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, one_mul, mul_one]
        have h1 : ∑ i : Fin 8, x i * x i = ∑ i : Fin 8, (x i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
        have h2 : ∑ i : Fin 8, x i * ∑ j : Fin 8, x j = (∑ i : Fin 8, x i) ^ 2 := by
          rw [← Finset.sum_mul, sq]
        rw [h1, h2]
      have hR : ∑ i : Fin 8, ∑ j : Fin 8, (x i - x j) ^ 2 =
          2 * (8 * (∑ i : Fin 8, (x i) ^ 2) - (∑ i : Fin 8, x i) ^ 2) := by
        have hexp : ∀ i j : Fin 8, (x i - x j) ^ 2 =
            (x i) ^ 2 + (x j) ^ 2 - 2 * (x i * x j) := fun i j ↦ by ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsq : (∑ i : Fin 8, x i) * (∑ j : Fin 8, x j) = (∑ i : Fin 8, x i) ^ 2 :=
          (sq _).symm
        rw [hsq]
        ring
      rw [hL, hR]
      ring
    simp only [star_trivial]
    rw [hquad]
    exact mul_nonneg (div_nonneg (mul_nonneg hβ hm) (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- The scalar lumped mass matrix `M_e = (m_e / 8) I_8` is positive definite for `m_e > 0`. -/
theorem olovssonMass8_posDef {mₑ : ℝ} (hm : 0 < mₑ) : (olovssonMass8 mₑ).PosDef := by
  rw [olovssonMass8_def]
  exact Matrix.PosDef.one.smul (div_pos hm (by norm_num))

/-- Scalar 8-node scaled mass matrix `M̄_e = M_e + E_e` of Olovsson et al. (2005). -/
def olovssonScaledMass8 (β mₑ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  olovssonMass8 mₑ + olovssonScaling8 β mₑ

theorem olovssonScaledMass8_def (β mₑ : ℝ) :
    olovssonScaledMass8 β mₑ = olovssonMass8 mₑ + olovssonScaling8 β mₑ := by
  rfl

/-- The scalar scaled mass matrix `M̄_e` is positive definite for `β ≥ 0` and `m_e > 0`. -/
theorem olovssonScaledMass8_posDef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    (olovssonScaledMass8 β mₑ).PosDef := by
  rw [olovssonScaledMass8_def]
  exact (olovssonMass8_posDef hm).add_posSemidef (olovssonScaling8_posSemidef hβ (le_of_lt hm))

/-- 24-DOF hexahedral element lumped mass matrix `I_3 ⊗ M_e`. -/
def olovssonMassElem (mₑ : ℝ) : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ olovssonMass8 mₑ

theorem olovssonMassElem_def (mₑ : ℝ) :
    olovssonMassElem mₑ = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ olovssonMass8 mₑ := by
  rfl

/-- 24-DOF hexahedral element scaling matrix `I_3 ⊗ E_e` of Olovsson et al. (2005). -/
def olovssonScalingElem (β mₑ : ℝ) : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ olovssonScaling8 β mₑ

theorem olovssonScalingElem_def (β mₑ : ℝ) :
    olovssonScalingElem β mₑ = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ olovssonScaling8 β mₑ := by
  rfl

/-- 24-DOF hexahedral element scaled mass matrix `M̄_e = M_e + E_e` of Olovsson et al. (2005). -/
def olovssonScaledMassElem (β mₑ : ℝ) : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ :=
  olovssonMassElem mₑ + olovssonScalingElem β mₑ

theorem olovssonScaledMassElem_def (β mₑ : ℝ) :
    olovssonScaledMassElem β mₑ = olovssonMassElem mₑ + olovssonScalingElem β mₑ := by
  rfl

/-- Kronecker-product factorization of the 24-DOF scaled element mass matrix. -/
theorem olovssonScaledMassElem_eq_kronecker (β mₑ : ℝ) :
    olovssonScaledMassElem β mₑ =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ olovssonScaledMass8 β mₑ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [olovssonScaledMassElem_def, Matrix.add_apply, olovssonMassElem_def, olovssonScalingElem_def,
    olovssonScaledMass8_def]
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]
  ring

/-- The 24-DOF element lumped mass matrix equals `(m_e / 8) I_{24}`. -/
theorem olovssonMassElem_eq_smul_one (mₑ : ℝ) :
    olovssonMassElem mₑ = (mₑ / 8) • (1 : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [olovssonMassElem_def]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, olovssonMass8_apply, Matrix.smul_apply,
    smul_eq_mul, Prod.mk.injEq]
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij]

/-- The 24-DOF element lumped mass matrix is positive definite for `m_e > 0`. -/
theorem olovssonMassElem_posDef {mₑ : ℝ} (hm : 0 < mₑ) : (olovssonMassElem mₑ).PosDef := by
  rw [olovssonMassElem_def]
  exact posDef_one_kronecker (olovssonMass8_posDef hm)

/-- The 24-DOF element scaling matrix is positive semidefinite for `β ≥ 0` and `m_e ≥ 0`. -/
theorem olovssonScalingElem_posSemidef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ mₑ) :
    (olovssonScalingElem β mₑ).PosSemidef := by
  rw [olovssonScalingElem_def]
  exact posSemidef_one_kronecker (olovssonScaling8_posSemidef hβ hm)

/-- The 24-DOF element scaled mass matrix is positive definite for `β ≥ 0` and `m_e > 0`. -/
theorem olovssonScaledMassElem_posDef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    (olovssonScaledMassElem β mₑ).PosDef := by
  rw [olovssonScaledMassElem_eq_kronecker]
  exact posDef_one_kronecker (olovssonScaledMass8_posDef hβ hm)

/-- Exact generalized eigenvalues of the 8-node Olovsson element pair (`eq: element_eig_olovsson`):
`λ_1 = 1` and `λ_k = 1 + (8 / 7) β` for `k = 2, …, 8`. -/
theorem olovsson_element_eig {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ)
    (k : Fin (Fintype.card (Fin 8))) :
    genEigenvalues (olovssonScaledMass8_posDef hβ hm).isHermitian (olovssonMass8_posDef hm) k =
      if k.1 = 0 then 1 else 1 + (8 / 7 : ℝ) * β := by
  let H : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of (fun i j ↦ (hadamardInt i j : ℝ))
  let U : Matrix (Fin 8) (Fin 8) ℝ := (1 / Real.sqrt mₑ) • H
  let d : Fin 8 → ℝ := fun j ↦ if j.1 = 0 then 1 else 1 + (8 / 7 : ℝ) * β
  have hsqrt_sq : (1 / Real.sqrt mₑ) * (1 / Real.sqrt mₑ) = 1 / mₑ := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hm)]
  have hHTH : Hᵀ * H = (8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hcast : (∑ i : Fin 8, (hadamardInt i a : ℝ) * (hadamardInt i b : ℝ)) =
        ((∑ i : Fin 8, hadamardInt i a * hadamardInt i b : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hadamardInt_orth]
    split_ifs <;> norm_num
  have hUTMU : Uᵀ * olovssonMass8 mₑ * U = 1 := by
    rw [olovssonMass8_def]
    have h1 : Uᵀ * ((mₑ / 8) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) * U =
        ((1 / Real.sqrt mₑ) * (1 / Real.sqrt mₑ) * (mₑ / 8)) • (Hᵀ * H) := by
      simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul]
      congr 1; ring
    rw [h1, hsqrt_sq, hHTH, smul_smul]
    have hcoeff : 1 / mₑ * (mₑ / 8) * 8 = 1 := by field_simp [ne_of_gt hm]
    rw [hcoeff, one_smul]
  have hUTEU : Uᵀ * olovssonScaling8 β mₑ * U =
      diagonal (fun j : Fin 8 ↦ if j.1 = 0 then 0 else (8 / 7 : ℝ) * β) := by
    rw [olovssonScaling8_def]
    have hH1H : Hᵀ * Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)) * H =
        diagonal (fun j : Fin 8 ↦ if j.1 = 0 then (64 : ℝ) else 0) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply,
        Matrix.vecMulVec_apply, mul_one, Matrix.diagonal_apply]
      have hfactor : ∑ x : Fin 8, (∑ y : Fin 8, (hadamardInt y a : ℝ)) *
          (hadamardInt x b : ℝ) =
          (∑ y : Fin 8, (hadamardInt y a : ℝ)) * (∑ x : Fin 8, (hadamardInt x b : ℝ)) := by
        rw [← Finset.mul_sum]
      rw [hfactor]
      have hsum : ∀ j : Fin 8,
          (∑ i : Fin 8, (hadamardInt i j : ℝ)) = if j = 0 then (8 : ℝ) else 0 := by
        intro j
        have hcast : (∑ i : Fin 8, (hadamardInt i j : ℝ)) =
            ((∑ i : Fin 8, hadamardInt i j : ℤ) : ℝ) := by
          push_cast; rfl
        rw [hcast, hadamardInt_sum_col]
        split_ifs <;> norm_num
      rw [hsum a, hsum b]
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha; subst hb; norm_num
      · subst ha
        have hab : (0 : Fin 8) ≠ b := Ne.symm hb
        simp [hb, hab]
      · subst hb
        simp [ha]
      · by_cases hab : a = b <;> simp [ha, hb, hab]
    have hsplit : Uᵀ * ((β * mₑ / 56) • ((8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
        Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)))) * U =
        ((1 / Real.sqrt mₑ) * (1 / Real.sqrt mₑ) * (β * mₑ / 56)) •
          ((8 : ℝ) • (Hᵀ * H) -
            Hᵀ * Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)) * H) := by
      simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      congr 1; ring
    rw [hsplit, hsqrt_sq, hHTH, hH1H]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a.1 = 0
      · simp only [ha, ↓reduceIte]
        field_simp [ne_of_gt hm]; ring
      · simp only [ha, ↓reduceIte]
        field_simp [ne_of_gt hm]; ring
    · simp [hab]
  have hUTAU : Uᵀ * olovssonScaledMass8 β mₑ * U = diagonal d := by
    rw [olovssonScaledMass8_def, Matrix.mul_add, Matrix.add_mul, hUTMU, hUTEU]
    ext a b
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, d]
    by_cases hab : a = b
    · subst hab; split_ifs <;> ring
    · simp [hab]
  have hd_mono : Monotone d := by
    intro a b hab
    simp only [d]
    split_ifs with ha hb
    · exact le_rfl
    · linarith
    · exfalso; exact ha (Nat.le_zero.mp (by omega))
    · exact le_rfl
  exact genEigenvalues_of_simultaneous_diag_mono (olovssonScaledMass8_posDef hβ hm).isHermitian
    (olovssonMass8_posDef hm) U (Fintype.card_fin 8) hd_mono hUTAU hUTMU k

/-- Minimum generalized eigenvalue of the 24-DOF Olovsson element pair equals `1`. -/
theorem olovsson_elem24_min_eig {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    genEigenvalues (olovssonScaledMassElem_posDef hβ hm).isHermitian
        (olovssonMassElem_posDef hm) ⟨0, Fintype.card_pos⟩ = 1 := by
  have hcongr := congrFun (genEigenvalues_congr (olovssonScaledMassElem_eq_kronecker β mₑ)
    (olovssonMassElem_def mₑ) (olovssonScaledMassElem_posDef hβ hm).isHermitian
    (olovssonMassElem_posDef hm)
    (posDef_one_kronecker (δ := Fin 3) (olovssonScaledMass8_posDef hβ hm)).isHermitian
    (posDef_one_kronecker (δ := Fin 3) (olovssonMass8_posDef hm))) ⟨0, Fintype.card_pos⟩
  rw [hcongr, genEigenvalues_kronecker_one_left_zero
    (olovssonScaledMass8_posDef hβ hm).isHermitian (olovssonMass8_posDef hm),
    olovsson_element_eig hβ hm]
  simp

/-- Maximum generalized eigenvalue of the 24-DOF Olovsson element pair equals `1 + (8 / 7) β`. -/
theorem olovsson_elem24_max_eig {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    genEigenvalues (olovssonScaledMassElem_posDef hβ hm).isHermitian
        (olovssonMassElem_posDef hm)
        ⟨Fintype.card (Fin 3 × Fin 8) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      1 + (8 / 7 : ℝ) * β := by
  have hcongr := congrFun (genEigenvalues_congr (olovssonScaledMassElem_eq_kronecker β mₑ)
    (olovssonMassElem_def mₑ) (olovssonScaledMassElem_posDef hβ hm).isHermitian
    (olovssonMassElem_posDef hm)
    (posDef_one_kronecker (δ := Fin 3) (olovssonScaledMass8_posDef hβ hm)).isHermitian
    (posDef_one_kronecker (δ := Fin 3) (olovssonMass8_posDef hm)))
    ⟨Fintype.card (Fin 3 × Fin 8) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [hcongr, genEigenvalues_kronecker_one_left_last
    (olovssonScaledMass8_posDef hβ hm).isHermitian (olovssonMass8_posDef hm),
    olovsson_element_eig hβ hm]
  simp

/-- Eigenfrequency ratio bounds for the mass scaling method of Olovsson et al.
(`cor: bounds_olovsson`): `1 ≤ ω_i / ω̄_i ≤ √(1 + (8 / 7) β)`. -/
theorem bounds_olovsson_eigenfreq {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin (Fintype.card ι)) :
    1 ≤ eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) i /
        eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) i ∧
    eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) i /
        eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) i ≤
      Real.sqrt (1 + (8 / 7 : ℝ) * β) := by
  have h := local_eigenfreq_ratio_bounds φ hcov hK
    (fun e ↦ olovssonMassElem_posDef (hme e))
    (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e))
    (fun e ↦ le_of_eq (olovsson_elem24_min_eig hβ (hme e)).symm)
    (fun e ↦ le_of_eq (olovsson_elem24_max_eig hβ (hme e))) i
  simpa using h

/-- Condition number ratio bound for the mass scaling method of Olovsson et al.
(`cor: bounds_olovsson`): `κ(M̄) / κ(M) ≤ 1 + (8 / 7) β`. -/
theorem bounds_olovsson_cond {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β) :
    condNum (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) /
        condNum (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) ≤
      1 + (8 / 7 : ℝ) * β := by
  have h := local_cond_ratio_bound φ hcov
    (fun e ↦ olovssonMassElem_posDef (hme e))
    (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e))
    zero_lt_one
    (fun e ↦ le_of_eq (olovsson_elem24_min_eig hβ (hme e)).symm)
    (fun e ↦ le_of_eq (olovsson_elem24_max_eig hβ (hme e)))
  simpa using h

/-- Explicit upper bound on the condition number of the assembled Olovsson scaled mass matrix
(`eq: upper_cond_Ms`): `κ(M̄) ≤ p_max (1 + (8 / 7) β) (max_e m_e / min_e m_e)`. -/
theorem olovsson_upper_cond_Ms {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β) :
    condNum (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) ≤
      (maxNodeMultiplicity φ : ℝ) * (1 + (8 / 7 : ℝ) * β) *
        (Finset.univ.sup' Finset.univ_nonempty me / Finset.univ.inf' Finset.univ_nonempty me) := by
  set hM := assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov
  set hMbar := assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov
  have heig : ∀ (e : E) (k : Fin (Fintype.card (Fin 3 × Fin 8))),
      (olovssonMassElem_posDef (hme e)).isHermitian.eigenvaluesInc k = me e / 8 := by
    intro e k
    have hsmul : ((me e / 8) • (1 : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ)).IsHermitian := by
      rw [← olovssonMassElem_eq_smul_one]
      exact (olovssonMassElem_posDef (hme e)).isHermitian
    have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr
      (olovssonMassElem_eq_smul_one (me e)) (olovssonMassElem_posDef (hme e)).isHermitian hsmul) k
    rw [hcongr, eigenvaluesInc_smul_one]
  have hMcond := (upper_cond_M φ hcov (fun e ↦ olovssonMassElem_posDef (hme e))).2
  simp_rw [heig] at hMcond
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun e ↦ me e / 8) =
      Finset.univ.sup' Finset.univ_nonempty me / 8 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro e _
      exact div_le_div_of_nonneg_right (Finset.le_sup' me (Finset.mem_univ e)) (by norm_num)
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8), Finset.sup'_le_iff]
      intro e _
      have := Finset.le_sup' (fun e ↦ me e / 8) (Finset.mem_univ e)
      linarith
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun e ↦ me e / 8) =
      Finset.univ.inf' Finset.univ_nonempty me / 8 := by
    apply le_antisymm
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), Finset.le_inf'_iff]
      intro e _
      have := Finset.inf'_le (fun e ↦ me e / 8) (Finset.mem_univ e)
      linarith
    · rw [Finset.le_inf'_iff]
      intro e _
      exact div_le_div_of_nonneg_right (Finset.inf'_le me (Finset.mem_univ e)) (by norm_num)
  rw [hsup, hinf, div_div_div_cancel_right₀ (by norm_num : (8 : ℝ) ≠ 0)] at hMcond
  have hratio := bounds_olovsson_cond φ hcov hme hβ
  have hMpos : 0 < condNum hM := condNum_pos hM
  have hMbar_le : condNum hMbar ≤ (1 + (8 / 7 : ℝ) * β) * condNum hM :=
    (div_le_iff₀ hMpos).mp hratio
  have hfac : 0 ≤ 1 + (8 / 7 : ℝ) * β := by linarith
  calc condNum hMbar
      ≤ (1 + (8 / 7 : ℝ) * β) * condNum hM := hMbar_le
    _ ≤ (1 + (8 / 7 : ℝ) * β) *
          ((maxNodeMultiplicity φ : ℝ) *
            (Finset.univ.sup' Finset.univ_nonempty me /
              Finset.univ.inf' Finset.univ_nonempty me)) :=
        mul_le_mul_of_nonneg_left hMcond hfac
    _ = (maxNodeMultiplicity φ : ℝ) * (1 + (8 / 7 : ℝ) * β) *
          (Finset.univ.sup' Finset.univ_nonempty me /
            Finset.univ.inf' Finset.univ_nonempty me) := by ring

/-- Central-difference critical time step ratio bounds for the method of Olovsson et al.:
`1 ≤ Δt̄_c / Δt_c ≤ √(1 + (8 / 7) β)`. -/
theorem olovsson_criticalTimeStep_bounds {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β) :
    1 ≤ criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) /
        criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) ∧
    criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) /
        criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) ≤
      Real.sqrt (1 + (8 / 7 : ℝ) * β) := by
  rw [criticalTimeStep_ratio hK]
  exact bounds_olovsson_eigenfreq φ hcov hK hme hβ
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

end Olovsson

/-! ### Method of Hoffmann et al. (2023) -/

section Hoffmann

private def hoffmannAInt (i j : Fin 2) : ℤ :=
  if i = j then 1 else -1

private def hoffmannQAInt (i j : Fin 2) : ℤ :=
  if i.1 = 1 ∧ j.1 = 1 then -1 else 1

private theorem hoffmannQAInt_orth (a b : Fin 2) :
    ∑ i : Fin 2, hoffmannQAInt i a * hoffmannQAInt i b = if a = b then 2 else 0 := by
  decide +revert

private theorem hoffmannQAInt_diag (a b : Fin 2) :
    ∑ x : Fin 2, (∑ y : Fin 2, hoffmannQAInt y a * hoffmannAInt y x) * hoffmannQAInt x b =
      if a = b then (if a.1 = 0 then 0 else 4) else 0 := by
  decide +revert

private def hoffmannGInt (i j : Fin 4) : ℤ :=
  match (i.1, j.1) with
  | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 4
  | (0, 1) | (1, 0) | (1, 2) | (2, 1) | (2, 3) | (3, 2) | (0, 3) | (3, 0) => 2
  | _ => 1

private def hoffmannQGInt (i j : Fin 4) : ℤ :=
  match (i.1, j.1) with
  | (0, _) => 1
  | (1, 0) | (1, 2) => -1
  | (1, _) => 1
  | (2, 1) | (2, 2) => -1
  | (2, _) => 1
  | (3, 0) | (3, 1) => -1
  | _ => 1

private def hoffmannGDiagInt (k : Fin 4) : ℤ :=
  match k.1 with
  | 0 => 4
  | 1 => 12
  | 2 => 12
  | _ => 36

private theorem hoffmannQGInt_orth (a b : Fin 4) :
    ∑ i : Fin 4, hoffmannQGInt i a * hoffmannQGInt i b = if a = b then 4 else 0 := by
  decide +revert

private theorem hoffmannQGInt_diag (a b : Fin 4) :
    ∑ x : Fin 4, (∑ y : Fin 4, hoffmannQGInt y a * hoffmannGInt y x) * hoffmannQGInt x b =
      if a = b then hoffmannGDiagInt a else 0 := by
  decide +revert

/-- The `2 × 2` factor matrix `A` in the scaling matrix of Hoffmann et al. (2023). -/
def hoffmannA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦ if i = j then 1 else -1)

theorem hoffmannA_def :
    hoffmannA = Matrix.of (fun i j ↦ if i = j then 1 else -1) := by
  rfl

@[simp]
theorem hoffmannA_apply (i j : Fin 2) :
    hoffmannA i j = if i = j then 1 else -1 := by
  rfl

/-- Symmetry of `hoffmannA`. -/
theorem hoffmannA_isHermitian : hoffmannA.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, hoffmannA_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Exact ascending eigenvalues of `hoffmannA`: `Λ(A) = {0, 2}`. -/
theorem hoffmannA_eigenvalues (k : Fin (Fintype.card (Fin 2))) :
    hoffmannA_isHermitian.eigenvaluesInc k = if k.1 = 0 then 0 else 2 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / Real.sqrt 2) • Matrix.of (fun i j ↦ (hoffmannQAInt i j : ℝ))
  let d : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 0 else 2
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hQTQ : Qᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Q = 1 := by
    rw [Matrix.mul_one]
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    have hcast : (∑ i : Fin 2, (hoffmannQAInt i a : ℝ) * (hoffmannQAInt i b : ℝ)) =
        ((∑ i : Fin 2, hoffmannQAInt i a * hoffmannQAInt i b : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hoffmannQAInt_orth]
    split_ifs <;> norm_num
  have hQTAQ : Qᵀ * hoffmannA * Q = diagonal d := by
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul, d]
    have hAcast : ∀ i j : Fin 2, hoffmannA i j = (hoffmannAInt i j : ℝ) := by
      intro i j; simp [hoffmannA_apply, hoffmannAInt]
    simp_rw [hAcast]
    have hcast : (∑ x : Fin 2, (∑ y : Fin 2, (hoffmannQAInt y a : ℝ) * (hoffmannAInt y x : ℝ)) *
        (hoffmannQAInt x b : ℝ)) =
        ((∑ x : Fin 2, (∑ y : Fin 2, hoffmannQAInt y a * hoffmannAInt y x) *
          hoffmannQAInt x b : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hoffmannQAInt_diag]
    split_ifs <;> norm_num
  have hd_mono : Monotone d := by
    intro a b hab
    simp only [d]
    split_ifs with ha hb
    · exact le_rfl
    · norm_num
    · exfalso; exact ha (Nat.le_zero.mp (by omega))
    · exact le_rfl
  rw [← genEigenvalues_one_right hoffmannA_isHermitian k]
  exact genEigenvalues_of_simultaneous_diag_mono hoffmannA_isHermitian Matrix.PosDef.one Q
    (Fintype.card_fin 2) hd_mono hQTAQ hQTQ k

/-- The `4 × 4` factor matrix `G` in the scaling matrix of Hoffmann et al. (2023). -/
def hoffmannG : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun i j ↦
    match (i.1, j.1) with
    | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 4
    | (0, 1) | (1, 0) | (1, 2) | (2, 1) | (2, 3) | (3, 2) | (0, 3) | (3, 0) => 2
    | _ => 1)

theorem hoffmannG_def :
    hoffmannG = Matrix.of (fun i j ↦
      match (i.1, j.1) with
      | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 4
      | (0, 1) | (1, 0) | (1, 2) | (2, 1) | (2, 3) | (3, 2) | (0, 3) | (3, 0) => 2
      | _ => 1) := by
  rfl

@[simp]
theorem hoffmannG_apply (i j : Fin 4) :
    hoffmannG i j =
      match (i.1, j.1) with
      | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 4
      | (0, 1) | (1, 0) | (1, 2) | (2, 1) | (2, 3) | (3, 2) | (0, 3) | (3, 0) => 2
      | _ => 1 := by
  rfl

/-- Symmetry of `hoffmannG`. -/
theorem hoffmannG_isHermitian : hoffmannG.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact ascending eigenvalues of `hoffmannG`: `Λ(G) = {1, 3, 3, 9}`. -/
theorem hoffmannG_eigenvalues (k : Fin (Fintype.card (Fin 4))) :
    hoffmannG_isHermitian.eigenvaluesInc k =
      match k.1 with
      | 0 => 1
      | 1 => 3
      | 2 => 3
      | _ => 9 := by
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 2 : ℝ) • Matrix.of (fun i j ↦ (hoffmannQGInt i j : ℝ))
  let d : Fin 4 → ℝ := fun j ↦
    match j.1 with
    | 0 => 1
    | 1 => 3
    | 2 => 3
    | _ => 9
  have hQTQ : Qᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) * Q = 1 := by
    rw [Matrix.mul_one]
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    have hcast : (∑ i : Fin 4, (hoffmannQGInt i a : ℝ) * (hoffmannQGInt i b : ℝ)) =
        ((∑ i : Fin 4, hoffmannQGInt i a * hoffmannQGInt i b : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hoffmannQGInt_orth]
    split_ifs <;> norm_num
  have hQTGQ : Qᵀ * hoffmannG * Q = diagonal d := by
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul, d]
    have hGcast : ∀ i j : Fin 4, hoffmannG i j = (hoffmannGInt i j : ℝ) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hoffmannG_apply, hoffmannGInt]
    simp_rw [hGcast]
    have hcast : (∑ x : Fin 4, (∑ y : Fin 4, (hoffmannQGInt y a : ℝ) * (hoffmannGInt y x : ℝ)) *
        (hoffmannQGInt x b : ℝ)) =
        ((∑ x : Fin 4, (∑ y : Fin 4, hoffmannQGInt y a * hoffmannGInt y x) *
          hoffmannQGInt x b : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hoffmannQGInt_diag]
    by_cases hab : a = b
    · subst hab
      fin_cases a <;> norm_num [hoffmannGDiagInt]
    · simp [hab]
  have hd_mono : Monotone d := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [d] <;> norm_num
  rw [← genEigenvalues_one_right hoffmannG_isHermitian k]
  exact genEigenvalues_of_simultaneous_diag_mono hoffmannG_isHermitian Matrix.PosDef.one Q
    (Fintype.card_fin 4) hd_mono hQTGQ hQTQ k

/-- Scalar 8-node lumped mass matrix `M_e = (m_e / 8) I_8` indexed by `Fin 2 × Fin 4`. -/
def hoffmannMass8 (mₑ : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  (mₑ / 8) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ)

theorem hoffmannMass8_def (mₑ : ℝ) :
    hoffmannMass8 mₑ = (mₑ / 8) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ) := by
  rfl

@[simp]
theorem hoffmannMass8_apply (mₑ : ℝ) (p q : Fin 2 × Fin 4) :
    hoffmannMass8 mₑ p q = if p = q then mₑ / 8 else 0 := by
  rw [hoffmannMass8_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Scalar 8-node scaling matrix `E_e = (β (m_e / 8) / 4) (A ⊗ G)` of Hoffmann et al. (2023). -/
def hoffmannScaling8 (β mₑ : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  (β * (mₑ / 8) / 4) • (hoffmannA ⊗ₖ hoffmannG)

theorem hoffmannScaling8_def (β mₑ : ℝ) :
    hoffmannScaling8 β mₑ = (β * (mₑ / 8) / 4) • (hoffmannA ⊗ₖ hoffmannG) := by
  rfl

private def hoffmannQInt (p : Fin 2 × Fin 4) (k : Fin 8) : ℤ :=
  hoffmannQAInt p.1 ⟨k.1 / 4, by omega⟩ * hoffmannQGInt p.2 ⟨k.1 % 4, by omega⟩

private def hoffmannAGDiag (k : Fin 8) : ℝ :=
  if k.1 < 4 then 0
  else if k.1 = 4 then 2
  else if k.1 < 7 then 6
  else 18

private theorem hoffmannQInt_orth (a b : Fin 8) :
    ∑ p : Fin 2 × Fin 4, hoffmannQInt p a * hoffmannQInt p b = if a = b then 8 else 0 := by
  rw [Fintype.sum_prod_type]
  have hfac : ∑ i : Fin 2, ∑ j : Fin 4,
      (hoffmannQAInt i ⟨a.1 / 4, by omega⟩ * hoffmannQGInt j ⟨a.1 % 4, by omega⟩) *
      (hoffmannQAInt i ⟨b.1 / 4, by omega⟩ * hoffmannQGInt j ⟨b.1 % 4, by omega⟩) =
      (∑ i : Fin 2, hoffmannQAInt i ⟨a.1 / 4, by omega⟩ * hoffmannQAInt i ⟨b.1 / 4, by omega⟩) *
      (∑ j : Fin 4, hoffmannQGInt j ⟨a.1 % 4, by omega⟩ * hoffmannQGInt j ⟨b.1 % 4, by omega⟩) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  change ∑ i : Fin 2, ∑ j : Fin 4,
      (hoffmannQAInt i ⟨a.1 / 4, by omega⟩ * hoffmannQGInt j ⟨a.1 % 4, by omega⟩) *
      (hoffmannQAInt i ⟨b.1 / 4, by omega⟩ * hoffmannQGInt j ⟨b.1 % 4, by omega⟩) = _
  rw [hfac, hoffmannQAInt_orth, hoffmannQGInt_orth]
  fin_cases a <;> fin_cases b <;> decide

private theorem hoffmannQInt_orth_rows (p q : Fin 2 × Fin 4) :
    ∑ k : Fin 8, hoffmannQInt p k * hoffmannQInt q k = if p = q then 8 else 0 := by
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> decide

private theorem hoffmannQInt_diag_AG (a b : Fin 8) :
    ((1 / 8 : ℝ) * ∑ q : Fin 2 × Fin 4,
      (∑ p : Fin 2 × Fin 4, (hoffmannQInt p a : ℝ) * (hoffmannA ⊗ₖ hoffmannG) p q) *
        (hoffmannQInt q b : ℝ)) =
      if a = b then hoffmannAGDiag a else 0 := by
  have hAcast : ∀ i j : Fin 2, hoffmannA i j = (hoffmannAInt i j : ℝ) := by
    intro i j; simp [hoffmannA_apply, hoffmannAInt]
  have hGcast : ∀ i j : Fin 4, hoffmannG i j = (hoffmannGInt i j : ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hoffmannG_apply, hoffmannGInt]
  have hsum : ∑ q : Fin 2 × Fin 4,
      (∑ p : Fin 2 × Fin 4, (hoffmannQInt p a : ℝ) * (hoffmannA ⊗ₖ hoffmannG) p q) *
        (hoffmannQInt q b : ℝ) =
      ((∑ x : Fin 2, (∑ y : Fin 2, hoffmannQAInt y ⟨a.1 / 4, by omega⟩ * hoffmannAInt y x) *
          hoffmannQAInt x ⟨b.1 / 4, by omega⟩ : ℤ) : ℝ) *
      ((∑ x : Fin 4, (∑ y : Fin 4, hoffmannQGInt y ⟨a.1 % 4, by omega⟩ * hoffmannGInt y x) *
          hoffmannQGInt x ⟨b.1 % 4, by omega⟩ : ℤ) : ℝ) := by
    push_cast
    rw [Fintype.sum_prod_type]
    have hinner : ∀ (x₁ : Fin 2) (x₂ : Fin 4),
        (∑ p : Fin 2 × Fin 4, (hoffmannQInt p a : ℝ) * (hoffmannA ⊗ₖ hoffmannG) p (x₁, x₂)) =
        (∑ y₁ : Fin 2, (hoffmannQAInt y₁ ⟨a.1 / 4, by omega⟩ : ℝ) * (hoffmannAInt y₁ x₁ : ℝ)) *
        (∑ y₂ : Fin 4, (hoffmannQGInt y₂ ⟨a.1 % 4, by omega⟩ : ℝ) * (hoffmannGInt y₂ x₂ : ℝ)) := by
      intro x₁ x₂
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      simp only [hoffmannQInt, Matrix.kroneckerMap_apply, hAcast, hGcast, Int.cast_mul]
      ring
    simp_rw [hinner]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp only [hoffmannQInt, Int.cast_mul]
    ring
  rw [hsum, hoffmannQAInt_diag, hoffmannQGInt_diag]
  by_cases hab : a = b
  · subst hab
    fin_cases a <;> norm_num [hoffmannAGDiag, hoffmannGDiagInt]
  · simp only [hab, ↓reduceIte]
    have hne : (⟨a.1 / 4, by omega⟩ : Fin 2) ≠ ⟨b.1 / 4, by omega⟩ ∨
        (⟨a.1 % 4, by omega⟩ : Fin 4) ≠ ⟨b.1 % 4, by omega⟩ := by
      by_contra h
      push Not at h
      apply hab
      ext
      have h1 : a.1 / 4 = b.1 / 4 := congrArg Fin.val h.1
      have h2 : a.1 % 4 = b.1 % 4 := congrArg Fin.val h.2
      omega
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

/-- The Kronecker product `hoffmannA ⊗ₖ hoffmannG` is symmetric positive semidefinite. -/
theorem hoffmannA_kronecker_hoffmannG_posSemidef :
    (hoffmannA ⊗ₖ hoffmannG).PosSemidef := by
  let Q : Matrix (Fin 2 × Fin 4) (Fin 8) ℝ :=
    (1 / Real.sqrt 8) • Matrix.of (fun p k ↦ (hoffmannQInt p k : ℝ))
  have hsq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hQQT : Q * Qᵀ = 1 := by
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    ext p q
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    have hcast : (∑ k : Fin 8, (hoffmannQInt p k : ℝ) * (hoffmannQInt q k : ℝ)) =
        ((∑ k : Fin 8, hoffmannQInt p k * hoffmannQInt q k : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hoffmannQInt_orth_rows]
    split_ifs <;> norm_num
  have hdiag : Qᵀ * (hoffmannA ⊗ₖ hoffmannG) * Q = diagonal hoffmannAGDiag := by
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    exact hoffmannQInt_diag_AG a b
  have hfac : hoffmannA ⊗ₖ hoffmannG = Q * diagonal hoffmannAGDiag * Qᵀ := by
    calc hoffmannA ⊗ₖ hoffmannG
        = (Q * Qᵀ) * (hoffmannA ⊗ₖ hoffmannG) * (Q * Qᵀ) := by
            rw [hQQT, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * (hoffmannA ⊗ₖ hoffmannG) * Q) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * diagonal hoffmannAGDiag * Qᵀ := by rw [hdiag]
  rw [hfac]
  have hd_nonneg : (diagonal hoffmannAGDiag).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    simp only [hoffmannAGDiag]
    split_ifs <;> norm_num
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hd_nonneg.mul_mul_conjTranspose_same Q

/-- The scalar Hoffmann scaling matrix `E_e` is symmetric positive semidefinite for `β ≥ 0` and
`m_e ≥ 0`. -/
theorem hoffmannScaling8_posSemidef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ mₑ) :
    (hoffmannScaling8 β mₑ).PosSemidef := by
  rw [hoffmannScaling8_def]
  exact hoffmannA_kronecker_hoffmannG_posSemidef.smul
    (div_nonneg (mul_nonneg hβ (div_nonneg hm (by norm_num))) (by norm_num))

/-- The scalar lumped mass matrix `hoffmannMass8 m_e` is positive definite for `m_e > 0`. -/
theorem hoffmannMass8_posDef {mₑ : ℝ} (hm : 0 < mₑ) : (hoffmannMass8 mₑ).PosDef := by
  rw [hoffmannMass8_def]
  exact Matrix.PosDef.one.smul (div_pos hm (by norm_num))

/-- Scalar 8-node scaled mass matrix `M̄_e = M_e + E_e` of Hoffmann et al. (2023). -/
def hoffmannScaledMass8 (β mₑ : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  hoffmannMass8 mₑ + hoffmannScaling8 β mₑ

theorem hoffmannScaledMass8_def (β mₑ : ℝ) :
    hoffmannScaledMass8 β mₑ = hoffmannMass8 mₑ + hoffmannScaling8 β mₑ := by
  rfl

/-- The scalar Hoffmann scaled mass matrix `M̄_e` is positive definite for `β ≥ 0` and `m_e > 0`.
-/
theorem hoffmannScaledMass8_posDef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    (hoffmannScaledMass8 β mₑ).PosDef := by
  rw [hoffmannScaledMass8_def]
  exact (hoffmannMass8_posDef hm).add_posSemidef (hoffmannScaling8_posSemidef hβ (le_of_lt hm))

/-- 24-DOF hexahedral element lumped mass matrix `I_3 ⊗ M_e` in Hoffmann indexing. -/
def hoffmannMassElem (mₑ : ℝ) :
    Matrix (Fin 3 × (Fin 2 × Fin 4)) (Fin 3 × (Fin 2 × Fin 4)) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ hoffmannMass8 mₑ

theorem hoffmannMassElem_def (mₑ : ℝ) :
    hoffmannMassElem mₑ = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ hoffmannMass8 mₑ := by
  rfl

/-- 24-DOF hexahedral element scaling matrix `I_3 ⊗ E_e` of Hoffmann et al. (2023). -/
def hoffmannScalingElem (β mₑ : ℝ) :
    Matrix (Fin 3 × (Fin 2 × Fin 4)) (Fin 3 × (Fin 2 × Fin 4)) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ hoffmannScaling8 β mₑ

theorem hoffmannScalingElem_def (β mₑ : ℝ) :
    hoffmannScalingElem β mₑ = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ hoffmannScaling8 β mₑ := by
  rfl

/-- 24-DOF hexahedral element scaled mass matrix `M̄_e = M_e + E_e` of Hoffmann et al. (2023). -/
def hoffmannScaledMassElem (β mₑ : ℝ) :
    Matrix (Fin 3 × (Fin 2 × Fin 4)) (Fin 3 × (Fin 2 × Fin 4)) ℝ :=
  hoffmannMassElem mₑ + hoffmannScalingElem β mₑ

theorem hoffmannScaledMassElem_def (β mₑ : ℝ) :
    hoffmannScaledMassElem β mₑ = hoffmannMassElem mₑ + hoffmannScalingElem β mₑ := by
  rfl

/-- Kronecker-product factorization of the 24-DOF Hoffmann scaled element mass matrix. -/
theorem hoffmannScaledMassElem_eq_kronecker (β mₑ : ℝ) :
    hoffmannScaledMassElem β mₑ =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ hoffmannScaledMass8 β mₑ := by
  ext ⟨a, p⟩ ⟨b, q⟩
  rw [hoffmannScaledMassElem_def, Matrix.add_apply, hoffmannMassElem_def, hoffmannScalingElem_def,
    hoffmannScaledMass8_def]
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]
  ring

/-- The 24-DOF Hoffmann element lumped mass matrix is positive definite for `m_e > 0`. -/
theorem hoffmannMassElem_posDef {mₑ : ℝ} (hm : 0 < mₑ) : (hoffmannMassElem mₑ).PosDef := by
  rw [hoffmannMassElem_def]
  exact posDef_one_kronecker (hoffmannMass8_posDef hm)

/-- The 24-DOF Hoffmann element scaling matrix is positive semidefinite for `β ≥ 0` and `m_e ≥ 0`.
-/
theorem hoffmannScalingElem_posSemidef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ mₑ) :
    (hoffmannScalingElem β mₑ).PosSemidef := by
  rw [hoffmannScalingElem_def]
  exact posSemidef_one_kronecker (hoffmannScaling8_posSemidef hβ hm)

/-- The 24-DOF Hoffmann element scaled mass matrix is positive definite for `β ≥ 0` and `m_e > 0`.
-/
theorem hoffmannScaledMassElem_posDef {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    (hoffmannScaledMassElem β mₑ).PosDef := by
  rw [hoffmannScaledMassElem_eq_kronecker]
  exact posDef_one_kronecker (hoffmannScaledMass8_posDef hβ hm)

/-- Exact generalized eigenvalues of the 8-node Hoffmann element pair
(`eq: element_eig_hoffmann`): `1` (multiplicity 4), `1 + β/2`, `1 + 3β/2` (multiplicity 2), and
`1 + 9β/2`. -/
theorem hoffmann_element_eig {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ)
    (k : Fin (Fintype.card (Fin 2 × Fin 4))) :
    genEigenvalues (hoffmannScaledMass8_posDef hβ hm).isHermitian (hoffmannMass8_posDef hm) k =
      if k.1 < 4 then 1
      else if k.1 = 4 then 1 + β / 2
      else if k.1 < 7 then 1 + 3 * β / 2
      else 1 + 9 * β / 2 := by
  let U : Matrix (Fin 2 × Fin 4) (Fin 8) ℝ :=
    (1 / Real.sqrt mₑ) • Matrix.of (fun p j ↦ (hoffmannQInt p j : ℝ))
  let d : Fin 8 → ℝ := fun j ↦
    if j.1 < 4 then 1
    else if j.1 = 4 then 1 + β / 2
    else if j.1 < 7 then 1 + 3 * β / 2
    else 1 + 9 * β / 2
  have hsq : (1 / Real.sqrt mₑ) * (1 / Real.sqrt mₑ) = 1 / mₑ := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hm)]
  have hUTMU : Uᵀ * hoffmannMass8 mₑ * U = 1 := by
    rw [hoffmannMass8_def]
    simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    have hcast : (∑ p : Fin 2 × Fin 4, (hoffmannQInt p a : ℝ) * (hoffmannQInt p b : ℝ)) =
        ((∑ p : Fin 2 × Fin 4, hoffmannQInt p a * hoffmannQInt p b : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hoffmannQInt_orth]
    have hcoeff : 1 / Real.sqrt mₑ * (mₑ / 8 * (1 / Real.sqrt mₑ)) = 1 / 8 := by
      calc 1 / Real.sqrt mₑ * (mₑ / 8 * (1 / Real.sqrt mₑ))
          = ((1 / Real.sqrt mₑ) * (1 / Real.sqrt mₑ)) * (mₑ / 8) := by ring
        _ = (1 / mₑ) * (mₑ / 8) := by rw [hsq]
        _ = 1 / 8 := by field_simp [ne_of_gt hm]
    rw [hcoeff]
    split_ifs <;> norm_num
  have hUTEU : Uᵀ * hoffmannScaling8 β mₑ * U =
      diagonal (fun j : Fin 8 ↦ (β / 4) * hoffmannAGDiag j) := by
    rw [hoffmannScaling8_def]
    simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    have hcoeff : 1 / Real.sqrt mₑ * (β * (mₑ / 8) / 4 * (1 / Real.sqrt mₑ)) =
        (β / 4) * (1 / 8) := by
      calc 1 / Real.sqrt mₑ * (β * (mₑ / 8) / 4 * (1 / Real.sqrt mₑ))
          = ((1 / Real.sqrt mₑ) * (1 / Real.sqrt mₑ)) * (β * (mₑ / 8) / 4) := by ring
        _ = (1 / mₑ) * (β * (mₑ / 8) / 4) := by rw [hsq]
        _ = (β / 4) * (1 / 8) := by field_simp [ne_of_gt hm]
    rw [hcoeff, mul_assoc, hoffmannQInt_diag_AG]
    split_ifs <;> ring
  have hUTAU : Uᵀ * hoffmannScaledMass8 β mₑ * U = diagonal d := by
    rw [hoffmannScaledMass8_def, Matrix.mul_add, Matrix.add_mul, hUTMU, hUTEU]
    ext a b
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, d, hoffmannAGDiag]
    by_cases hab : a = b
    · subst hab
      split_ifs <;> ring
    · simp [hab]
  have hd_mono : Monotone d := by
    intro a b hab
    simp only [d]
    split_ifs <;> first | linarith | omega
  have hcard : Fintype.card (Fin 2 × Fin 4) = 8 := by decide
  have hres := genEigenvalues_of_simultaneous_diag_mono
    (hoffmannScaledMass8_posDef hβ hm).isHermitian (hoffmannMass8_posDef hm) U hcard hd_mono
    hUTAU hUTMU k
  simpa [d] using hres

/-- Minimum generalized eigenvalue of the 24-DOF Hoffmann element pair equals `1`. -/
theorem hoffmann_elem24_min_eig {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    genEigenvalues (hoffmannScaledMassElem_posDef hβ hm).isHermitian
        (hoffmannMassElem_posDef hm) ⟨0, Fintype.card_pos⟩ = 1 := by
  have hcongr := congrFun (genEigenvalues_congr (hoffmannScaledMassElem_eq_kronecker β mₑ)
    (hoffmannMassElem_def mₑ) (hoffmannScaledMassElem_posDef hβ hm).isHermitian
    (hoffmannMassElem_posDef hm)
    (posDef_one_kronecker (δ := Fin 3) (hoffmannScaledMass8_posDef hβ hm)).isHermitian
    (posDef_one_kronecker (δ := Fin 3) (hoffmannMass8_posDef hm))) ⟨0, Fintype.card_pos⟩
  rw [hcongr, genEigenvalues_kronecker_one_left_zero
    (hoffmannScaledMass8_posDef hβ hm).isHermitian (hoffmannMass8_posDef hm),
    hoffmann_element_eig hβ hm]
  simp

/-- Maximum generalized eigenvalue of the 24-DOF Hoffmann element pair equals `1 + (9 / 2) β`. -/
theorem hoffmann_elem24_max_eig {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ) :
    genEigenvalues (hoffmannScaledMassElem_posDef hβ hm).isHermitian
        (hoffmannMassElem_posDef hm)
        ⟨Fintype.card (Fin 3 × (Fin 2 × Fin 4)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      1 + (9 / 2 : ℝ) * β := by
  have hcongr := congrFun (genEigenvalues_congr (hoffmannScaledMassElem_eq_kronecker β mₑ)
    (hoffmannMassElem_def mₑ) (hoffmannScaledMassElem_posDef hβ hm).isHermitian
    (hoffmannMassElem_posDef hm)
    (posDef_one_kronecker (δ := Fin 3) (hoffmannScaledMass8_posDef hβ hm)).isHermitian
    (posDef_one_kronecker (δ := Fin 3) (hoffmannMass8_posDef hm)))
    ⟨Fintype.card (Fin 3 × (Fin 2 × Fin 4)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [hcongr, genEigenvalues_kronecker_one_left_last
    (hoffmannScaledMass8_posDef hβ hm).isHermitian (hoffmannMass8_posDef hm),
    hoffmann_element_eig hβ hm]
  have hcard : Fintype.card (Fin 2 × Fin 4) - 1 = 7 := by decide
  simp only [hcard]
  norm_num
  ring

/-- Eigenfrequency ratio bounds for the mass scaling method of Hoffmann et al.
(`cor: bounds_hoffmann`): `1 ≤ ω_i / ω̄_i ≤ √(1 + (9 / 2) β)`. -/
theorem bounds_hoffmann_eigenfreq {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × (Fin 2 × Fin 4)) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin (Fintype.card ι)) :
    1 ≤ eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) i /
        eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) i ∧
    eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) i /
        eigenfreq hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) i ≤
      Real.sqrt (1 + (9 / 2 : ℝ) * β) := by
  have h := local_eigenfreq_ratio_bounds φ hcov hK
    (fun e ↦ hoffmannMassElem_posDef (hme e))
    (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e))
    (fun e ↦ le_of_eq (hoffmann_elem24_min_eig hβ (hme e)).symm)
    (fun e ↦ le_of_eq (hoffmann_elem24_max_eig hβ (hme e))) i
  simpa using h

/-- Condition number ratio bound for the mass scaling method of Hoffmann et al.
(`cor: bounds_hoffmann`): `κ(M̄) / κ(M) ≤ 1 + (9 / 2) β`. -/
theorem bounds_hoffmann_cond {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × (Fin 2 × Fin 4)) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β) :
    condNum (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) /
        condNum (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) ≤
      1 + (9 / 2 : ℝ) * β := by
  have h := local_cond_ratio_bound φ hcov
    (fun e ↦ hoffmannMassElem_posDef (hme e))
    (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e))
    zero_lt_one
    (fun e ↦ le_of_eq (hoffmann_elem24_min_eig hβ (hme e)).symm)
    (fun e ↦ le_of_eq (hoffmann_elem24_max_eig hβ (hme e)))
  simpa using h

/-- Central-difference critical time step ratio bounds for the method of Hoffmann et al.:
`1 ≤ Δt̄_c / Δt_c ≤ √(1 + (9 / 2) β)`. -/
theorem hoffmann_criticalTimeStep_bounds {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × (Fin 2 × Fin 4)) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {me : E → ℝ} (hme : ∀ e, 0 < me e) {β : ℝ} (hβ : 0 ≤ β) :
    1 ≤ criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) /
        criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) ∧
    criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) /
        criticalTimeStep hK.isHermitian
          (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) ≤
      Real.sqrt (1 + (9 / 2 : ℝ) * β) := by
  rw [criticalTimeStep_ratio hK]
  exact bounds_hoffmann_eigenfreq φ hcov hK hme hβ
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

end Hoffmann

/-! ### Non-Vacuity Concrete Two-Element Hexahedral Mesh Witnesses -/

section NonVacuity

private def twoHexNodeMap (e : Fin 2) : Fin 8 ↪ Fin 12 where
  toFun j := if e.1 = 0 then ⟨j.1, by omega⟩ else ⟨j.1 + 4, by omega⟩
  inj' a b h := by
    by_cases he : e.1 = 0 <;> simp only [he, ↓reduceIte, Fin.mk.injEq] at h <;> ext <;> omega

private def twoHexOlovssonMap (e : Fin 2) : (Fin 3 × Fin 8) ↪ (Fin 3 × Fin 12) where
  toFun p := (p.1, twoHexNodeMap e p.2)
  inj' p q h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 ((twoHexNodeMap e).injective h.2)

private def twoHexHoffmannMap (e : Fin 2) :
    (Fin 3 × (Fin 2 × Fin 4)) ↪ (Fin 3 × Fin 12) where
  toFun p := (p.1, twoHexNodeMap e ⟨4 * p.2.1.1 + p.2.2.1, by omega⟩)
  inj' p q h := by
    simp only [Prod.mk.injEq] at h
    have hidx : 4 * p.2.1.1 + p.2.2.1 = 4 * q.2.1.1 + q.2.2.1 :=
      congrArg Fin.val ((twoHexNodeMap e).injective h.2)
    have hp1 : p.2.1 = q.2.1 := Fin.ext (by omega)
    have hp2 : p.2.2 = q.2.2 := Fin.ext (by omega)
    exact Prod.ext h.1 (Prod.ext hp1 hp2)

private def twoHexMass : Fin 2 → ℝ :=
  fun e ↦ if e.1 = 0 then 1 else 2

private def twoHexStiffness : Matrix (Fin 3 × Fin 12) (Fin 3 × Fin 12) ℝ :=
  diagonal (fun p ↦ (p.2.1 + 1 : ℝ))

private theorem twoHexStiffness_posDef : twoHexStiffness.PosDef := by
  rw [twoHexStiffness, Matrix.posDef_diagonal_iff]
  intro p
  positivity

private theorem twoHexMass_pos (e : Fin 2) : 0 < twoHexMass e := by
  fin_cases e <;> norm_num [twoHexMass]

private theorem twoHexOlovsson_cov (i : Fin 3 × Fin 12) :
    ∃ e k, twoHexOlovssonMap e k = i := by
  rcases i with ⟨d, n⟩
  by_cases hn : n.1 < 8
  · refine ⟨0, (d, ⟨n.1, hn⟩), ?_⟩
    simp [twoHexOlovssonMap, twoHexNodeMap]
  · refine ⟨1, (d, ⟨n.1 - 4, by omega⟩), ?_⟩
    simp only [twoHexOlovssonMap, Function.Embedding.coeFn_mk, twoHexNodeMap, Fin.val_one,
      one_ne_zero, ↓reduceIte, Prod.mk.injEq, true_and]
    apply Fin.ext
    dsimp only
    omega

private theorem twoHexHoffmann_cov (i : Fin 3 × Fin 12) :
    ∃ e k, twoHexHoffmannMap e k = i := by
  rcases i with ⟨d, n⟩
  by_cases hn : n.1 < 8
  · refine ⟨0, (d, (⟨n.1 / 4, by omega⟩, ⟨n.1 % 4, by omega⟩)), ?_⟩
    simp only [twoHexHoffmannMap, Function.Embedding.coeFn_mk, twoHexNodeMap, Fin.val_zero,
      ↓reduceIte, Prod.mk.injEq, true_and]
    apply Fin.ext
    dsimp only
    omega
  · refine ⟨1, (d, (⟨(n.1 - 4) / 4, by omega⟩, ⟨(n.1 - 4) % 4, by omega⟩)), ?_⟩
    simp only [twoHexHoffmannMap, Function.Embedding.coeFn_mk, twoHexNodeMap, Fin.val_one,
      one_ne_zero, ↓reduceIte, Prod.mk.injEq, true_and]
    apply Fin.ext
    dsimp only
    omega

/-- Non-vacuity witness for the Olovsson et al. hexahedral scaling bounds on a concrete
two-element mesh with a shared 4-node face, distinct element masses `1` and `2`, scaling parameter
`β = 1`, and a non-scalar SPD stiffness matrix. -/
theorem olovsson_two_hex_witness :
    ∃ (φ : Fin 2 → ((Fin 3 × Fin 8) ↪ (Fin 3 × Fin 12)))
      (hcov : ∀ i, ∃ e k, φ e k = i)
      (K : Matrix (Fin 3 × Fin 12) (Fin 3 × Fin 12) ℝ) (hK : K.PosDef)
      (me : Fin 2 → ℝ) (hme : ∀ e, 0 < me e) (β : ℝ) (hβ : 0 ≤ β),
      me 0 ≠ me 1 ∧ maxNodeMultiplicity φ = 2 ∧
      (∀ i, 1 ≤ eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) i /
          eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) i ∧
        eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) i /
          eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) i ≤
          Real.sqrt (1 + (8 / 7 : ℝ) * β)) ∧
      condNum (assembleMatrix_posDef φ (fun e ↦ olovssonScaledMassElem_posDef hβ (hme e)) hcov) /
          condNum (assembleMatrix_posDef φ (fun e ↦ olovssonMassElem_posDef (hme e)) hcov) ≤
        1 + (8 / 7 : ℝ) * β := by
  refine ⟨twoHexOlovssonMap, twoHexOlovsson_cov, twoHexStiffness, twoHexStiffness_posDef,
    twoHexMass, twoHexMass_pos, 1, zero_le_one, ?_, ?_,
    fun i ↦ bounds_olovsson_eigenfreq twoHexOlovssonMap twoHexOlovsson_cov
      twoHexStiffness_posDef twoHexMass_pos zero_le_one i,
    bounds_olovsson_cond twoHexOlovssonMap twoHexOlovsson_cov twoHexMass_pos zero_le_one⟩
  · norm_num [twoHexMass]
  · rw [maxNodeMultiplicity_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      rw [nodeMultiplicity_def]
      exact le_trans (Finset.card_filter_le _ _) (by decide)
    · have h2 : nodeMultiplicity twoHexOlovssonMap (0, 4) = 2 := by
        rw [nodeMultiplicity_def]
        have hfilt : Finset.univ.filter
            (fun e : Fin 2 ↦ ∃ k : Fin 3 × Fin 8, twoHexOlovssonMap e k = (0, 4)) =
            Finset.univ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          fin_cases e
          · exact ⟨(0, 4), by simp [twoHexOlovssonMap, twoHexNodeMap]⟩
          · exact ⟨(0, 0), by simp [twoHexOlovssonMap, twoHexNodeMap]⟩
        rw [hfilt]
        decide
      exact le_trans (le_of_eq h2.symm)
        (Finset.le_sup' (nodeMultiplicity twoHexOlovssonMap) (Finset.mem_univ _))

/-- Non-vacuity witness for the Hoffmann et al. hexahedral scaling bounds on a concrete
two-element mesh with a shared 4-node face, distinct element masses `1` and `2`, scaling parameter
`β = 1`, and a non-scalar SPD stiffness matrix. -/
theorem hoffmann_two_hex_witness :
    ∃ (φ : Fin 2 → ((Fin 3 × (Fin 2 × Fin 4)) ↪ (Fin 3 × Fin 12)))
      (hcov : ∀ i, ∃ e k, φ e k = i)
      (K : Matrix (Fin 3 × Fin 12) (Fin 3 × Fin 12) ℝ) (hK : K.PosDef)
      (me : Fin 2 → ℝ) (hme : ∀ e, 0 < me e) (β : ℝ) (hβ : 0 ≤ β),
      me 0 ≠ me 1 ∧ maxNodeMultiplicity φ = 2 ∧
      (∀ i, 1 ≤ eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) i /
          eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) i ∧
        eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) i /
          eigenfreq hK.isHermitian
            (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) i ≤
          Real.sqrt (1 + (9 / 2 : ℝ) * β)) ∧
      condNum (assembleMatrix_posDef φ (fun e ↦ hoffmannScaledMassElem_posDef hβ (hme e)) hcov) /
          condNum (assembleMatrix_posDef φ (fun e ↦ hoffmannMassElem_posDef (hme e)) hcov) ≤
        1 + (9 / 2 : ℝ) * β := by
  refine ⟨twoHexHoffmannMap, twoHexHoffmann_cov, twoHexStiffness, twoHexStiffness_posDef,
    twoHexMass, twoHexMass_pos, 1, zero_le_one, ?_, ?_,
    fun i ↦ bounds_hoffmann_eigenfreq twoHexHoffmannMap twoHexHoffmann_cov
      twoHexStiffness_posDef twoHexMass_pos zero_le_one i,
    bounds_hoffmann_cond twoHexHoffmannMap twoHexHoffmann_cov twoHexMass_pos zero_le_one⟩
  · norm_num [twoHexMass]
  · rw [maxNodeMultiplicity_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      rw [nodeMultiplicity_def]
      exact le_trans (Finset.card_filter_le _ _) (by decide)
    · have h2 : nodeMultiplicity twoHexHoffmannMap (0, 4) = 2 := by
        rw [nodeMultiplicity_def]
        have hfilt : Finset.univ.filter
            (fun e : Fin 2 ↦ ∃ k : Fin 3 × (Fin 2 × Fin 4), twoHexHoffmannMap e k = (0, 4)) =
            Finset.univ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          fin_cases e
          · exact ⟨(0, (1, 0)), by simp [twoHexHoffmannMap, twoHexNodeMap]⟩
          · exact ⟨(0, (0, 0)), by simp [twoHexHoffmannMap, twoHexNodeMap]⟩
        rw [hfilt]
        decide
      exact le_trans (le_of_eq h2.symm)
        (Finset.le_sup' (nodeMultiplicity twoHexHoffmannMap) (Finset.mem_univ _))

end NonVacuity

end Papers.arxiv_2410_23816

end
