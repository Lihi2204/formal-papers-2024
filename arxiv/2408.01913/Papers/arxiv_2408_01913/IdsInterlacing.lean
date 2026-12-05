module

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2408_01913.OperatorBridge
public import Papers.arxiv_2408_01913.ShnolTheorem

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Finite-Volume Integrated Density of States and Cauchy Interlacing

This module formalizes Hermitian finite-volume submatrices, the finite-volume integrated density of
states `finiteVolumeIDS` (`\mathscr{N}_\Lambda(E; \theta)`), the resolvent and energy-gap
spectral-oscillation lemmas, and the two-step Cauchy interlacing bound of Section 7
(`ShiWen-manuscript.tex`, `arXiv:2408.01913v1`).

## Main declarations

- **Hermitian submatrices and finite-volume IDS**:
  `isHermitian_toSubMatrix`, `eigenvalueCountLe`, `eigenvalueCountLe_def`,
  `eigenvalueCountLe_proof_irrel`, `eigenvalueCountLe_eq_eigenvalues₀`,
  `eigenvalueCountLe_le_card`, `eigenvalueCountLe_mono`, `abs_eigenvalue_toSubMatrix_le`,
  `finiteVolumeIDS`, `finiteVolumeIDS_def`, `finiteVolumeIDS_eq_of_isSelfAdjoint`,
  `finiteVolumeIDS_nonneg`, `finiteVolumeIDS_le_one`, `finiteVolumeIDS_mono`,
  `finiteVolumeIDS_eq_zero_of_lt`, `finiteVolumeIDS_eq_one_of_le`.
- **Spectral-gap and energy-gap oscillation bounds**:
  `eigenvalueCountLe_Ioc_eq_zero_of_greenOp_lt`, `finiteVolumeIDS_sub_eq_zero_of_dist_gt`.
- **Cauchy interlacing eigenvalue-count bounds**:
  `eigenvalueCountLe_mono_subset`, `eigenvalueCountLe_le_add_card_sdiff`,
  `finiteVolumeIDS_oscillation_le_of_greenOp`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1.1.2 (`\eqref{ids}`,
lines 304–315) and Section 7 (`\eqref{et-1}`, lines 2893–3024).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Hermitian Finite-Volume Submatrices and `finiteVolumeIDS` -/

section FiniteVolumeIDS

variable {d : ℕ}

/-- Any finite principal submatrix `toSubMatrix H Λ` of a self-adjoint operator `H : L2Op d`
is Hermitian. -/
theorem isHermitian_toSubMatrix {H : L2Op d} (hH : IsSelfAdjoint H) (Λ : Finset (Fin d → ℤ)) :
    (toSubMatrix H Λ).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  rw [toSubMatrix_apply, toSubMatrix_apply]
  exact ((isSelfAdjoint_iff_opEntry H).mp hH j.1 i.1).symm

/-- Number of eigenvalues of a Hermitian finite submatrix `toSubMatrix H Λ` that are at most `E`,
counted with multiplicity. -/
def eigenvalueCountLe {Λ : Finset (Fin d → ℤ)} {H : L2Op d}
    (hH : (toSubMatrix H Λ).IsHermitian) (E : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Λ ↦ hH.eigenvalues i ≤ E).card

theorem eigenvalueCountLe_def {Λ : Finset (Fin d → ℤ)} {H : L2Op d}
    (hH : (toSubMatrix H Λ).IsHermitian) (E : ℝ) :
    eigenvalueCountLe hH E = (Finset.univ.filter fun i : Λ ↦ hH.eigenvalues i ≤ E).card := by
  rw [eigenvalueCountLe]

/-- `eigenvalueCountLe` depends only on the matrix, not on the proof of Hermitianness. -/
theorem eigenvalueCountLe_proof_irrel {Λ : Finset (Fin d → ℤ)} {H : L2Op d}
    (h₁ h₂ : (toSubMatrix H Λ).IsHermitian) (E : ℝ) :
    eigenvalueCountLe h₁ E = eigenvalueCountLe h₂ E := rfl

/-- `eigenvalueCountLe` equals the count over the descending sorted eigenvalues `eigenvalues₀`. -/
theorem eigenvalueCountLe_eq_eigenvalues₀ {Λ : Finset (Fin d → ℤ)} {H : L2Op d}
    (hH : (toSubMatrix H Λ).IsHermitian) (E : ℝ) :
    eigenvalueCountLe hH E =
      (Finset.univ.filter fun j : Fin (Fintype.card Λ) ↦ hH.eigenvalues₀ j ≤ E).card := by
  classical
  rw [eigenvalueCountLe_def]
  refine Finset.card_bij
    (fun i _ ↦ (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Λ))).symm i)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · exact (Fintype.equivOfCardEq _).symm.injective h
  · refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Λ)) j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] using hj
    · simp

/-- The eigenvalue count `eigenvalueCountLe hH E` is at most the cardinality `Λ.card`. -/
theorem eigenvalueCountLe_le_card {Λ : Finset (Fin d → ℤ)} {H : L2Op d}
    (hH : (toSubMatrix H Λ).IsHermitian) (E : ℝ) : eigenvalueCountLe hH E ≤ Λ.card := by
  calc
    eigenvalueCountLe hH E ≤ (Finset.univ : Finset Λ).card := Finset.card_filter_le _ _
    _ = Λ.card := Fintype.card_coe Λ

/-- `eigenvalueCountLe hH` is monotone nondecreasing in the energy threshold `E`. -/
theorem eigenvalueCountLe_mono {Λ : Finset (Fin d → ℤ)} {H : L2Op d}
    (hH : (toSubMatrix H Λ).IsHermitian) {E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) :
    eigenvalueCountLe hH E₁ ≤ eigenvalueCountLe hH E₂ := by
  rw [eigenvalueCountLe_def, eigenvalueCountLe_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hE

/-- Every eigenvalue of `toSubMatrix H Λ` is bounded in absolute value by `‖H‖`. -/
theorem abs_eigenvalue_toSubMatrix_le {Λ : Finset (Fin d → ℤ)} {H : L2Op d}
    (hH : (toSubMatrix H Λ).IsHermitian) (i : Λ) : |hH.eigenvalues i| ≤ ‖H‖ := by
  let u : EuclideanSpace ℂ Λ := hH.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hu_mul : Matrix.mulVec (toSubMatrix H Λ) ⇑u = (hH.eigenvalues i : ℂ) • ⇑u := by
    have hmul := hH.mulVec_eigenvectorBasis i
    simpa [u, RCLike.real_smul_eq_coe_smul] using hmul
  let v : L2Lattice d := ⟨fun n : Fin d → ℤ ↦ if hn : n ∈ Λ then u ⟨n, hn⟩ else 0, by
    refine memℓp_gen ?_
    have hsum : Summable (fun n : Fin d → ℤ ↦ if hn : n ∈ Λ then ‖u ⟨n, hn⟩‖ ^ (2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := Λ) fun n hn ↦ by simp [hn]
    exact hsum.congr fun n ↦ by by_cases hn : n ∈ Λ <;> simp [hn]⟩
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
    have h2 := EuclideanSpace.norm_sq_eq u
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [tsum_eq_sum (s := Λ) fun n hn ↦ by simp [v, hn]] at h1
    have h1' : ‖v‖ ^ 2 = ∑ x : Λ, ‖v x.1‖ ^ 2 := by
      rw [h1, ← Finset.sum_attach Λ]; rfl
    have hsum_eq : ∑ x : Λ, ‖v x.1‖ ^ 2 = ∑ x : Λ, ‖u x‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by simp [v, x.2]
    rw [hsum_eq] at h1'
    have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    linarith
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  have hinner_v : ⟪v, H v⟫_ℂ = (hH.eigenvalues i : ℂ) := by
    have hv_sum : v = ∑ y : Λ, u y • deltaBasis y.1 := by
      ext n
      rw [lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, deltaBasis_apply]
      by_cases hn : n ∈ Λ
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp [v, hn]
        · intro y _ hy
          have hne : n ≠ y.1 := fun h ↦ hy (Subtype.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero]
        · simp [v, hn]
        · intro y _
          have hne : n ≠ y.1 := fun h ↦ hn (h ▸ y.2)
          simp [hne]
    have hinner_delta : ∀ x y : Λ, ⟪deltaBasis x.1, H (deltaBasis y.1)⟫_ℂ = toSubMatrix H Λ x y :=
      fun x y ↦ by rw [toSubMatrix_apply, opEntry_def]
    conv_lhs => rw [hv_sum, map_sum, sum_inner]
    calc
      ∑ x : Λ, ⟪u x • deltaBasis x.1, ∑ y : Λ, H (u y • deltaBasis y.1)⟫_ℂ
          = ∑ x : Λ, ∑ y : Λ, star (u x) * u y * toSubMatrix H Λ x y := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [inner_smul_left, map_smul, inner_smul_right, hinner_delta x y]
            simp only [RCLike.star_def]
            ring
      _ = ∑ x : Λ, star (u x) * (Matrix.mulVec (toSubMatrix H Λ) ⇑u x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            ring
      _ = ∑ x : Λ, star (u x) * ((hH.eigenvalues i : ℂ) * u x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx := congrFun hu_mul x
            simp only [Pi.smul_apply, smul_eq_mul] at hx
            rw [hx]
      _ = (hH.eigenvalues i : ℂ) * ∑ x : Λ, (‖u x‖ ^ 2 : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hconj : star (u x) * u x = (‖u x‖ ^ 2 : ℂ) := by
              rw [mul_comm]
              simp only [RCLike.star_def, RCLike.mul_conj]
              norm_cast
            calc
              star (u x) * ((hH.eigenvalues i : ℂ) * u x)
                  = (hH.eigenvalues i : ℂ) * (star (u x) * u x) := by ring
              _ = (hH.eigenvalues i : ℂ) * (‖u x‖ ^ 2 : ℂ) := by rw [hconj]
      _ = (hH.eigenvalues i : ℂ) := by
            have hsum_real : ∑ x : Λ, ‖u x‖ ^ 2 = 1 := by
              have h2 := EuclideanSpace.norm_sq_eq u
              rw [hu_norm, one_pow] at h2
              linarith
            have hsumC : (∑ x : Λ, (‖u x‖ ^ 2 : ℂ)) = 1 := by
              exact_mod_cast hsum_real
            rw [hsumC, mul_one]
  calc
    |hH.eigenvalues i| = ‖(hH.eigenvalues i : ℂ)‖ := by simp
    _ = ‖⟪v, H v⟫_ℂ‖ := by rw [hinner_v]
    _ ≤ ‖v‖ * ‖H v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖H‖ * ‖v‖) := by gcongr; exact H.le_opNorm v
    _ = ‖H‖ := by rw [hv_norm, mul_one, one_mul]

/-- Finite-volume integrated density of states `mathscr{N}_Λ(E; θ)`: the fraction of eigenvalues
of `H_Λ(θ)` at most `E`, totalized to `0` if `Λ = ∅` or `H_Λ(θ)` is not Hermitian. -/
def finiteVolumeIDS (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (θ : ℝ) (E : ℝ) : ℝ :=
  let _ : Decidable ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) Λ).IsHermitian ∧
    Λ.Nonempty) := Classical.dec _
  if h : (toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) Λ).IsHermitian ∧ Λ.Nonempty then
    (eigenvalueCountLe h.1 E : ℝ) / (Λ.card : ℝ) else 0

theorem finiteVolumeIDS_def (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (θ : ℝ) (E : ℝ) :
    finiteVolumeIDS Λ v ω φ ε θ E =
      let _ : Decidable ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) Λ).IsHermitian ∧
        Λ.Nonempty) := Classical.dec _
      if h : (toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) Λ).IsHermitian ∧ Λ.Nonempty then
        (eigenvalueCountLe h.1 E : ℝ) / (Λ.card : ℝ) else 0 := by
  rw [finiteVolumeIDS]

/-- Unfolding formula for `finiteVolumeIDS` whenever `H(θ)` is self-adjoint and `Λ` is
nonempty. -/
theorem finiteVolumeIDS_eq_of_isSelfAdjoint {Λ : Finset (Fin d → ℤ)} (hΛ : Λ.Nonempty)
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ : ℝ}
    (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ))) (E : ℝ) :
    finiteVolumeIDS Λ v ω φ ε θ E =
      (eigenvalueCountLe (isHermitian_toSubMatrix hSA Λ) E : ℝ) / (Λ.card : ℝ) := by
  rw [finiteVolumeIDS_def]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true ⟨isHermitian_toSubMatrix hSA Λ, hΛ⟩)]

/-- `finiteVolumeIDS` is always nonnegative. -/
theorem finiteVolumeIDS_nonneg (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (θ : ℝ) (E : ℝ) :
    0 ≤ finiteVolumeIDS Λ v ω φ ε θ E := by
  rw [finiteVolumeIDS_def]; dsimp only
  split_ifs
  · positivity
  · exact le_rfl

/-- `finiteVolumeIDS` is bounded above by `1`. -/
theorem finiteVolumeIDS_le_one (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (θ : ℝ) (E : ℝ) :
    finiteVolumeIDS Λ v ω φ ε θ E ≤ 1 := by
  rw [finiteVolumeIDS_def]; dsimp only
  split_ifs with h
  · have hpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr h.2.card_pos
    rw [div_le_one hpos]
    exact_mod_cast eigenvalueCountLe_le_card h.1 E
  · exact zero_le_one

/-- `finiteVolumeIDS` is monotone nondecreasing in the energy `E`. -/
theorem finiteVolumeIDS_mono (Λ : Finset (Fin d → ℤ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (θ : ℝ) {E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) :
    finiteVolumeIDS Λ v ω φ ε θ E₁ ≤ finiteVolumeIDS Λ v ω φ ε θ E₂ := by
  rw [finiteVolumeIDS_def, finiteVolumeIDS_def]; dsimp only
  split_ifs with h
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (eigenvalueCountLe_mono h.1 hE))
      (Nat.cast_nonneg _)
  · exact le_rfl

/-- `finiteVolumeIDS` vanishes for energies strictly below `-‖qpHamiltonian v ω φ ε θ‖`. -/
theorem finiteVolumeIDS_eq_zero_of_lt {Λ : Finset (Fin d → ℤ)} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ : ℝ}
    (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ))) {E : ℝ}
    (hE : E < -‖qpHamiltonian v ω φ ε (θ : ℂ)‖) :
    finiteVolumeIDS Λ v ω φ ε θ E = 0 := by
  by_cases hΛ : Λ.Nonempty
  · rw [finiteVolumeIDS_eq_of_isSelfAdjoint hΛ hSA E]
    have hfilt : (Finset.univ.filter fun i : Λ ↦
        (isHermitian_toSubMatrix hSA Λ).eigenvalues i ≤ E) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      push Not
      have hbd := abs_eigenvalue_toSubMatrix_le (isHermitian_toSubMatrix hSA Λ) i
      linarith [(abs_le.mp hbd).1]
    rw [eigenvalueCountLe_def, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  · rw [finiteVolumeIDS_def]; dsimp only
    rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hΛ h.2)]

/-- `finiteVolumeIDS` equals `1` on nonempty `Λ` for `E ≥ ‖qpHamiltonian v ω φ ε θ‖`. -/
theorem finiteVolumeIDS_eq_one_of_le {Λ : Finset (Fin d → ℤ)} (hΛ : Λ.Nonempty)
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ : ℝ}
    (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ))) {E : ℝ}
    (hE : ‖qpHamiltonian v ω φ ε (θ : ℂ)‖ ≤ E) :
    finiteVolumeIDS Λ v ω φ ε θ E = 1 := by
  rw [finiteVolumeIDS_eq_of_isSelfAdjoint hΛ hSA E]
  have hfilt : (Finset.univ.filter fun i : Λ ↦
      (isHermitian_toSubMatrix hSA Λ).eigenvalues i ≤ E) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (abs_le.mp (abs_eigenvalue_toSubMatrix_le (isHermitian_toSubMatrix hSA Λ) i)).2.trans hE
  rw [eigenvalueCountLe_def, hfilt, Finset.card_univ, Fintype.card_coe]
  have hpos : (Λ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.card_pos.ne'
  exact div_self hpos

end FiniteVolumeIDS

/-! ### 2. Resolvent Spectral-Gap and Energy-Gap Oscillation Lemmas -/

section SpectralGap

variable {d : ℕ}

private lemma toSubMatrix_shiftedOp_eq_sub_smul_one (Λ : Finset (Fin d → ℤ))
    (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε θ E : ℂ) :
    toSubMatrix (shiftedOp v ω φ ε θ E) Λ =
      toSubMatrix (qpHamiltonian v ω φ ε θ) Λ - E • (1 : Matrix Λ Λ ℂ) := by
  ext m n
  rw [toSubMatrix_apply, shiftedOp_def, opEntry_sub, opEntry_smul, opEntry_one,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, toSubMatrix_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Subtype.coe_ne_coe.mpr hmn]

private lemma exists_max_norm_coord {Λ : Finset (Fin d → ℤ)} (u : EuclideanSpace ℂ Λ)
    (hu : u ≠ 0) :
    ∃ i₀ : Λ, 0 < ‖u i₀‖ ∧ ∀ j : Λ, ‖u j‖ ≤ ‖u i₀‖ := by
  have hΛ : (Finset.univ : Finset Λ).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : IsEmpty Λ := ⟨fun x ↦ by have := Finset.mem_univ x; rw [hne] at this; simp at this⟩
    exact hu (Subsingleton.elim u 0)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset Λ) (fun j ↦ ‖u j‖) hΛ
  have hpos : 0 < ‖u i₀‖ := by
    by_contra hle
    push Not at hle
    have h0 : ∀ j : Λ, u j = 0 := fun j ↦
      norm_eq_zero.mp (le_antisymm ((hi₀ j (Finset.mem_univ j)).trans hle) (norm_nonneg _))
    exact hu (PiLp.ext h0)
  exact ⟨i₀, hpos, fun j ↦ hi₀ j (Finset.mem_univ j)⟩

/-- Resolvent spectral-gap lemma: if `(shiftedOp v ω φ ε θ E)_{Λ''}` is invertible with
`sobolevNorm 0 (greenOp Λ'' (shiftedOp ...)) < ENNReal.ofReal ((1 / 2) * η⁻¹)` for `η > 0`, then
`toSubMatrix (qpHamiltonian v ω φ ε θ) Λ''` has no eigenvalues in `[E - η, E + η]`, so
`eigenvalueCountLe hH'' (E + η) = eigenvalueCountLe hH'' (E - η)`. -/
theorem eigenvalueCountLe_Ioc_eq_zero_of_greenOp_lt {Λ'' : Finset (Fin d → ℤ)}
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ E η : ℝ}
    (hη : 0 < η) (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ)))
    (hinv : IsInvertibleOn (Λ'' : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)))
    (hgreen : sobolevNorm 0 (greenOp (Λ'' : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ))) < ENNReal.ofReal ((1 / 2) * η⁻¹)) :
    (∀ i : Λ'',
      |((isHermitian_toSubMatrix hSA Λ'').eigenvalues i) - E| > η) ∧
    eigenvalueCountLe (isHermitian_toSubMatrix hSA Λ'') (E + η) =
      eigenvalueCountLe (isHermitian_toSubMatrix hSA Λ'') (E - η) := by
  let hH'' := isHermitian_toSubMatrix hSA Λ''
  let T := shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)
  let A := toSubMatrix T Λ''
  have hdet : IsUnit A.det := (isInvertibleOn_iff_isUnit_det Λ'' T).mp hinv
  have hmat_lt : matZeroNorm A⁻¹ < (1 / 2) * η⁻¹ := by
    have hnorm := sobolevNorm_zero_greenOp_eq_matZeroNorm_inv hdet
    rw [hnorm] at hgreen
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hgreen
  have hno : ∀ i : Λ'', η < |hH''.eigenvalues i - E| := by
    intro i
    by_contra hle
    push Not at hle
    let lam : ℝ := hH''.eigenvalues i
    let u : EuclideanSpace ℂ Λ'' := hH''.eigenvectorBasis i
    have hu_ne : u ≠ 0 := hH''.eigenvectorBasis.orthonormal.ne_zero i
    obtain ⟨i₀, hi₀_pos, hi₀_max⟩ := exists_max_norm_coord u hu_ne
    have hAu : Matrix.mulVec A ⇑u = ((lam - E : ℝ) : ℂ) • ⇑u := by
      have hH_mul : Matrix.mulVec (toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) Λ'') ⇑u =
          (lam : ℂ) • ⇑u := by
        simpa [u, lam, RCLike.real_smul_eq_coe_smul] using hH''.mulVec_eigenvectorBasis i
      rw [show A = toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) Λ'' -
          (E : ℂ) • (1 : Matrix Λ'' Λ'' ℂ) from toSubMatrix_shiftedOp_eq_sub_smul_one ..,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hH_mul]
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
      ring
    have hu_eq : ⇑u = ((lam - E : ℝ) : ℂ) • (Matrix.mulVec A⁻¹ ⇑u) := by
      have h1 : Matrix.mulVec A⁻¹ (Matrix.mulVec A ⇑u) = ⇑u := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      have h2 : Matrix.mulVec A⁻¹ (((lam - E : ℝ) : ℂ) • ⇑u) =
          ((lam - E : ℝ) : ℂ) • (Matrix.mulVec A⁻¹ ⇑u) :=
        Matrix.mulVec_smul A⁻¹ _ ⇑u
      rw [← hAu, h1] at h2
      exact h2
    have hcoord := congrFun hu_eq i₀
    have hnorm_coord : ‖u i₀‖ ≤ |lam - E| * matZeroNorm A⁻¹ * ‖u i₀‖ := by
      calc
        ‖u i₀‖ = ‖((lam - E : ℝ) : ℂ) * (Matrix.mulVec A⁻¹ ⇑u) i₀‖ := by rw [hcoord]; rfl
        _ = |lam - E| * ‖∑ j : Λ'', A⁻¹ i₀ j * u j‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
        _ ≤ |lam - E| * ∑ j : Λ'', ‖A⁻¹ i₀ j‖ * ‖u j‖ := by
            gcongr
            exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
        _ ≤ |lam - E| * ∑ j : Λ'', ‖A⁻¹ i₀ j‖ * ‖u i₀‖ := by
            gcongr with j
            exact hi₀_max j
        _ = |lam - E| * (∑ j : Λ'', ‖A⁻¹ i₀ j‖) * ‖u i₀‖ := by
            rw [← Finset.sum_mul]; ring
        _ ≤ |lam - E| * matZeroNorm A⁻¹ * ‖u i₀‖ := by
            gcongr
            exact sum_row_norm_le_rectMatZeroNorm A⁻¹ i₀
    have hlt_coord : |lam - E| * matZeroNorm A⁻¹ * ‖u i₀‖ < ‖u i₀‖ := by
      have hmul_lt : |lam - E| * matZeroNorm A⁻¹ < 1 / 2 := by
        calc
          |lam - E| * matZeroNorm A⁻¹ ≤ η * matZeroNorm A⁻¹ :=
            mul_le_mul_of_nonneg_right hle (rectMatZeroNorm_nonneg A⁻¹)
          _ < η * ((1 / 2) * η⁻¹) := mul_lt_mul_of_pos_left hmat_lt hη
          _ = 1 / 2 := by field_simp [hη.ne']
      nlinarith [hi₀_pos]
    linarith
  refine ⟨hno, le_antisymm ?_ (eigenvalueCountLe_mono hH'' (by linarith))⟩
  rw [eigenvalueCountLe_def, eigenvalueCountLe_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hgt := lt_abs.mp (hno i)
  rcases hgt with hpos | hneg <;> linarith

/-- Energy-gap lemma: if `|v(x) - E| > ‖ε‖ * W_norm + η` for all `x : ℝ`, where
`sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm`, then `toSubMatrix H Λ` has no eigenvalues in
`[E - η, E + η]` and `finiteVolumeIDS Λ ... (E + η) - finiteVolumeIDS Λ ... (E - η) = 0`. -/
theorem finiteVolumeIDS_sub_eq_zero_of_dist_gt {Λ : Finset (Fin d → ℤ)}
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ E η W_norm : ℝ}
    (hη : 0 < η) (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ)))
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn (fun x : ℝ ↦ v (x : ℂ)) Set.univ)
    (hW : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm) (hW0 : 0 ≤ W_norm)
    (hgap : ∀ x : ℝ, ‖ε‖ * W_norm + η < ‖v (x : ℂ) - (E : ℂ)‖) :
    finiteVolumeIDS Λ v ω φ ε θ (E + η) - finiteVolumeIDS Λ v ω φ ε θ (E - η) = 0 := by
  by_cases hΛ : Λ.Nonempty
  · have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) := by
      have hK_compact : IsCompact ((fun x : ℝ ↦ v (x : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
        isCompact_Icc.image_of_continuousOn (hcont.mono (Set.subset_univ _))
      obtain ⟨M, hM⟩ := hK_compact.bddAbove_image continuous_norm.continuousOn
      refine ⟨M, ?_⟩
      rintro _ ⟨n, rfl⟩
      let x : ℝ := θ + dotOmega n ω
      have hx_mod : x - ⌊x⌋ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
      have hper_int : ∀ z : ℂ, ∀ k : ℤ, v (z + (k : ℂ)) = v z := fun z k ↦ by
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
        | pred m ih =>
          have h1 := hper (z + (-(m : ℤ) - 1 : ℤ))
          rw [show z + (-(m : ℤ) - 1 : ℤ) + 1 = z + (-(m : ℤ) : ℤ) by push_cast; ring] at h1
          exact h1.symm.trans ih
      have hxeq : v ((θ : ℂ) + (dotOmega n ω : ℂ)) = v ((x - ⌊x⌋ : ℝ) : ℂ) := by
        have hx0 : ((θ : ℂ) + (dotOmega n ω : ℂ)) = ((x - ⌊x⌋ : ℝ) : ℂ) + ((⌊x⌋ : ℤ) : ℂ) := by
          dsimp only [x]; push_cast; ring
        rw [hx0, hper_int]
      dsimp only
      rw [hxeq]
      exact hM ⟨v ((x - ⌊x⌋ : ℝ) : ℂ), ⟨x - ⌊x⌋, hx_mod, rfl⟩, rfl⟩
    let hH := isHermitian_toSubMatrix hSA Λ
    have hno : ∀ i : Λ, η < |hH.eigenvalues i - E| := by
      intro i
      by_contra hle
      push Not at hle
      let lam : ℝ := hH.eigenvalues i
      let u : EuclideanSpace ℂ Λ := hH.eigenvectorBasis i
      have hu_ne : u ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero i
      obtain ⟨i₀, hi₀_pos, hi₀_max⟩ := exists_max_norm_coord u hu_ne
      have hrow : ((lam : ℂ) - v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ)) * u i₀ =
          ε * ∑ j : Λ, φ (i₀.1 - j.1) * u j := by
        have hx := congrFun (hH.mulVec_eigenvectorBasis i) i₀
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, toSubMatrix_apply] at hx
        have hLHS : ∑ j : Λ, opEntry (qpHamiltonian v ω φ ε (θ : ℂ)) i₀.1 j.1 * u j =
            v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ) * u i₀ +
              ε * ∑ j : Λ, φ (i₀.1 - j.1) * u j := by
          have hterm (j : Λ) : opEntry (qpHamiltonian v ω φ ε (θ : ℂ)) i₀.1 j.1 * u j =
              ε * (φ (i₀.1 - j.1) * u j) +
                (if i₀.1 = j.1 then v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ) * u j else 0) := by
            rw [opEntry_qpHamiltonian (ε := ε) (θ := (θ : ℂ)) hφ hvbdd]
            by_cases hij : i₀ = j
            · subst hij; simp [Complex.ofReal_add]; ring
            · have hne : i₀.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
              simp only [hne, ↓reduceIte, add_zero]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hdiag : (∑ j : Λ, if i₀.1 = j.1 then
              v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ) * u j else 0) =
              v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ) * u i₀ := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hj; simp [show i₀.1 ≠ j.1 from fun h ↦ hj (Subtype.ext h.symm)]
            · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
          rw [hdiag, add_comm]
        rw [hLHS] at hx
        have hsmul : hH.eigenvalues i • (hH.eigenvectorBasis i).ofLp i₀ = (lam : ℂ) * u i₀ := by
          change hH.eigenvalues i • (u i₀ : ℂ) = (lam : ℂ) * u i₀
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
          rfl
        have hx' : v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ) * u i₀ +
            ε * ∑ j : Λ, φ (i₀.1 - j.1) * u j = (lam : ℂ) * u i₀ := by
          simpa [u, hsmul] using hx
        linear_combination -hx'
      have hW_mat : matZeroNorm (toSubMatrix (hoppingOp φ) Λ) ≤ W_norm := by
        have h1 : ENNReal.ofReal (matZeroNorm (toSubMatrix (hoppingOp φ) Λ)) ≤
            ENNReal.ofReal W_norm := by
          rw [← sobolevNorm_zero_restrictSub_eq_matZeroNorm]
          exact (sobolevNorm_restrictSub_le 0 (hoppingOp φ) _).trans hW
        exact (ENNReal.ofReal_le_ofReal_iff hW0).mp h1
      have hHop_bound : ‖ε * ∑ j : Λ, φ (i₀.1 - j.1) * u j‖ ≤ ‖ε‖ * W_norm * ‖u i₀‖ := by
        calc
          ‖ε * ∑ j : Λ, φ (i₀.1 - j.1) * u j‖ = ‖ε‖ * ‖∑ j : Λ, φ (i₀.1 - j.1) * u j‖ :=
            norm_mul _ _
          _ ≤ ‖ε‖ * ∑ j : Λ, ‖φ (i₀.1 - j.1)‖ * ‖u j‖ := by
              gcongr
              exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
          _ ≤ ‖ε‖ * ∑ j : Λ, ‖toSubMatrix (hoppingOp φ) Λ i₀ j‖ * ‖u i₀‖ := by
              gcongr with j
              · rw [toSubMatrix_apply, opEntry_hoppingOp hφ]
              · exact hi₀_max j
          _ = ‖ε‖ * (∑ j : Λ, ‖toSubMatrix (hoppingOp φ) Λ i₀ j‖) * ‖u i₀‖ := by
              rw [← Finset.sum_mul]; ring
          _ ≤ ‖ε‖ * matZeroNorm (toSubMatrix (hoppingOp φ) Λ) * ‖u i₀‖ := by
              gcongr
              exact sum_row_norm_le_rectMatZeroNorm (toSubMatrix (hoppingOp φ) Λ) i₀
          _ ≤ ‖ε‖ * W_norm * ‖u i₀‖ := by gcongr
      have hdiff_le : ‖(lam : ℂ) - v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ)‖ ≤ ‖ε‖ * W_norm := by
        have hnorm_eq := congrArg norm hrow
        rw [norm_mul] at hnorm_eq
        have hle' : ‖(lam : ℂ) - v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ)‖ * ‖u i₀‖ ≤
            (‖ε‖ * W_norm) * ‖u i₀‖ := hnorm_eq.trans_le hHop_bound
        exact le_of_mul_le_mul_right hle' hi₀_pos
      have htri : ‖v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ) - (E : ℂ)‖ ≤
          ‖(lam : ℂ) - v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ)‖ + |lam - E| := by
        calc
          ‖v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ) - (E : ℂ)‖
              = ‖-((lam : ℂ) - v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ)) + ((lam : ℂ) - (E : ℂ))‖ := by
                ring_nf
          _ ≤ ‖-((lam : ℂ) - v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ))‖ + ‖(lam : ℂ) - (E : ℂ)‖ :=
              norm_add_le _ _
          _ = ‖(lam : ℂ) - v ((θ + dotOmega i₀.1 ω : ℝ) : ℂ)‖ + |lam - E| := by
              rw [norm_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hstrict := hgap (θ + dotOmega i₀.1 ω)
      linarith
    have hcount_eq : eigenvalueCountLe hH (E + η) = eigenvalueCountLe hH (E - η) := by
      refine le_antisymm ?_ (eigenvalueCountLe_mono hH (by linarith))
      rw [eigenvalueCountLe_def, eigenvalueCountLe_def]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hgt := lt_abs.mp (hno i)
      rcases hgt with hpos | hneg <;> linarith
    rw [finiteVolumeIDS_eq_of_isSelfAdjoint hΛ hSA (E + η),
      finiteVolumeIDS_eq_of_isSelfAdjoint hΛ hSA (E - η), hcount_eq, sub_self]
  · rw [finiteVolumeIDS_def, finiteVolumeIDS_def]; dsimp only
    rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hΛ h.2),
      dite_eq_right_of_eq_false (eq_false fun h ↦ hΛ h.2), sub_self]

end SpectralGap

/-! ### 3. Two-Step Cauchy Interlacing Eigenvalue-Count Bounds -/

section CauchyInterlacing

variable {d : ℕ}

private lemma eigenvalues₀_toSubMatrix_eq_submatrix {Λ_sub Λ_big : Finset (Fin d → ℤ)}
    {H : L2Op d} (h_sub : (toSubMatrix H Λ_sub).IsHermitian)
    (h_big : (toSubMatrix H Λ_big).IsHermitian) (hsub : Λ_sub ⊆ Λ_big) :
    h_sub.eigenvalues₀ =
      (h_big.submatrix (fun x : ↥Λ_sub ↦ (⟨x.1, hsub x.2⟩ : ↥Λ_big))).eigenvalues₀ := by
  let f : ↥Λ_sub → ↥Λ_big := fun x ↦ ⟨x.1, hsub x.2⟩
  have hmat : toSubMatrix H Λ_sub = (toSubMatrix H Λ_big).submatrix f f := by
    ext m n; simp [toSubMatrix_apply, f]
  let h_sub' : ((toSubMatrix H Λ_big).submatrix f f).IsHermitian := h_big.submatrix f
  have hchar : (toSubMatrix H Λ_sub).charpoly = ((toSubMatrix H Λ_big).submatrix f f).charpoly := by
    rw [hmat]
  have heigs : h_sub.eigenvalues = h_sub'.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff h_sub h_sub').mpr hchar
  ext j
  have heq := congrFun heigs ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ↥Λ_sub))) j)
  simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using heq

/-- Cauchy interlacing lower bound on `eigenvalueCountLe`: if `Λ_sub ⊆ Λ_big`, then
`eigenvalueCountLe h_sub E ≤ eigenvalueCountLe h_big E`. -/
theorem eigenvalueCountLe_mono_subset {Λ_sub Λ_big : Finset (Fin d → ℤ)} {H : L2Op d}
    (h_sub : (toSubMatrix H Λ_sub).IsHermitian) (h_big : (toSubMatrix H Λ_big).IsHermitian)
    (hsub : Λ_sub ⊆ Λ_big) (E : ℝ) :
    eigenvalueCountLe h_sub E ≤ eigenvalueCountLe h_big E := by
  classical
  let f : ↥Λ_sub ↪ ↥Λ_big :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let h_sub' : ((toSubMatrix H Λ_big).submatrix f f).IsHermitian := h_big.submatrix f
  have hcard_le : Fintype.card ↥Λ_sub ≤ Fintype.card ↥Λ_big := Fintype.card_le_of_embedding f
  rw [eigenvalueCountLe_eq_eigenvalues₀ h_sub E,
    eigenvalues₀_toSubMatrix_eq_submatrix h_sub h_big hsub,
    eigenvalueCountLe_eq_eigenvalues₀ h_big E]
  let k : ℕ := Fintype.card ↥Λ_big - Fintype.card ↥Λ_sub
  refine Finset.card_le_card_of_injOn
    (fun j ↦ Fin.cast (Nat.add_sub_of_le hcard_le) (j.addNat k))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_submatrix h_big f j).trans hj
  · refine Fin.ext ?_
    have := congrArg Fin.val h
    simp only [Fin.val_cast, Fin.val_addNat] at this
    omega

/-- Cauchy interlacing upper bound on `eigenvalueCountLe`: if `Λ_sub ⊆ Λ_big`, then
`eigenvalueCountLe h_big E ≤ eigenvalueCountLe h_sub E + (Λ_big \ Λ_sub).card`. -/
theorem eigenvalueCountLe_le_add_card_sdiff {Λ_sub Λ_big : Finset (Fin d → ℤ)} {H : L2Op d}
    (h_sub : (toSubMatrix H Λ_sub).IsHermitian) (h_big : (toSubMatrix H Λ_big).IsHermitian)
    (hsub : Λ_sub ⊆ Λ_big) (E : ℝ) :
    eigenvalueCountLe h_big E ≤ eigenvalueCountLe h_sub E + (Λ_big \ Λ_sub).card := by
  classical
  let f : ↥Λ_sub ↪ ↥Λ_big :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let h_sub' : ((toSubMatrix H Λ_big).submatrix f f).IsHermitian := h_big.submatrix f
  have hcard_le : Fintype.card ↥Λ_sub ≤ Fintype.card ↥Λ_big := Fintype.card_le_of_embedding f
  rw [eigenvalueCountLe_eq_eigenvalues₀ h_sub E,
    eigenvalues₀_toSubMatrix_eq_submatrix h_sub h_big hsub,
    eigenvalueCountLe_eq_eigenvalues₀ h_big E]
  have hsdiff : (Λ_big \ Λ_sub).card = Fintype.card ↥Λ_big - Fintype.card ↥Λ_sub := by
    rw [Finset.card_sdiff_of_subset hsub, Fintype.card_coe, Fintype.card_coe]
  rw [hsdiff]
  let S_big : Finset (Fin (Fintype.card ↥Λ_big)) :=
    Finset.univ.filter fun j ↦ h_big.eigenvalues₀ j ≤ E
  let S_hi : Finset (Fin (Fintype.card ↥Λ_big)) :=
    S_big.filter fun j ↦ j.1 < Fintype.card ↥Λ_sub
  let S_tail : Finset (Fin (Fintype.card ↥Λ_big)) :=
    S_big.filter fun j ↦ Fintype.card ↥Λ_sub ≤ j.1
  have hpart : S_big.card ≤ S_hi.card + S_tail.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    exact Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hlt : j.1 < Fintype.card ↥Λ_sub
      · exact Or.inl ⟨hj, hlt⟩
      · exact Or.inr ⟨hj, Nat.le_of_not_lt hlt⟩
  have h_hi : S_hi.card ≤
      (Finset.univ.filter fun j : Fin (Fintype.card ↥Λ_sub) ↦ h_sub'.eigenvalues₀ j ≤ E).card := by
    by_cases h0 : Fintype.card ↥Λ_sub = 0
    · have hS0 : S_hi = ∅ := Finset.filter_eq_empty_iff.mpr fun j _ ↦ by omega
      rw [hS0, Finset.card_empty]; exact Nat.zero_le _
    have hpos : 0 < Fintype.card ↥Λ_sub := Nat.pos_of_ne_zero h0
    refine Finset.card_le_card_of_injOn
      (fun j ↦ if h : j.1 < Fintype.card ↥Λ_sub then Fin.castLT j h else ⟨0, hpos⟩)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    · have hj' := (Finset.mem_filter.mp hj)
      have hj_big := (Finset.mem_filter.mp hj'.1).2
      have hlt : j.1 < Fintype.card ↥Λ_sub := hj'.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hlt, ↓reduceDIte]
      have hcast : Fin.castLE hcard_le (Fin.castLT j hlt) = j := by ext; rfl
      exact (hcast ▸ Matrix.IsHermitian.eigenvalues₀_submatrix_le h_big f (Fin.castLT j hlt)).trans
        hj_big
    · have h1 : j₁.1 < Fintype.card ↥Λ_sub := (Finset.mem_filter.mp hj₁).2
      have h2 : j₂.1 < Fintype.card ↥Λ_sub := (Finset.mem_filter.mp hj₂).2
      simp only [h1, h2, ↓reduceDIte] at h
      exact Fin.ext (by simpa using congrArg Fin.val h)
  have h_tail : S_tail.card ≤ Fintype.card ↥Λ_big - Fintype.card ↥Λ_sub := by
    let tailAll : Finset (Fin (Fintype.card ↥Λ_big)) :=
      Finset.univ.filter fun j ↦ Fintype.card ↥Λ_sub ≤ j.1
    have hsub_tail : S_tail ⊆ tailAll := Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hcard_tail : tailAll.card ≤ Fintype.card ↥Λ_big - Fintype.card ↥Λ_sub := by
      have hinj : tailAll.card ≤ (Finset.Ico (Fintype.card ↥Λ_sub) (Fintype.card ↥Λ_big)).card := by
        refine Finset.card_le_card_of_injOn Fin.val
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
      simpa [Nat.card_Ico] using hinj
    exact (Finset.card_le_card hsub_tail).trans hcard_tail
  exact hpart.trans (Nat.add_le_add h_hi h_tail)

/-- Two-step Cauchy interlacing oscillation bound: given `Λ_N ⊆ Λtilde` and `Λ'' ⊆ Λtilde` with
`Λ_N.Nonempty`, if `(shiftedOp ... E)_{Λ''}` is invertible with
`sobolevNorm 0 (greenOp Λ'' (shiftedOp ... E)) < ENNReal.ofReal ((1 / 2) * η⁻¹)` (`0 < η`), then
`finiteVolumeIDS Λ_N v ω φ ε θ (E + η) - finiteVolumeIDS Λ_N v ω φ ε θ (E - η) ≤
((Λtilde \ Λ'').card + (Λtilde \ Λ_N).card : ℝ) / Λ_N.card`. -/
theorem finiteVolumeIDS_oscillation_le_of_greenOp
    {Λ_N Λtilde Λ'' : Finset (Fin d → ℤ)} (hN_ne : Λ_N.Nonempty)
    (hN_sub : Λ_N ⊆ Λtilde) (h''_sub : Λ'' ⊆ Λtilde)
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ E η : ℝ}
    (hη : 0 < η) (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ)))
    (hinv : IsInvertibleOn (Λ'' : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)))
    (hgreen : sobolevNorm 0 (greenOp (Λ'' : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ))) < ENNReal.ofReal ((1 / 2) * η⁻¹)) :
    finiteVolumeIDS Λ_N v ω φ ε θ (E + η) - finiteVolumeIDS Λ_N v ω φ ε θ (E - η) ≤
      (((Λtilde \ Λ'').card + (Λtilde \ Λ_N).card : ℕ) : ℝ) / (Λ_N.card : ℝ) := by
  let hHN := isHermitian_toSubMatrix hSA Λ_N
  let hHtilde := isHermitian_toSubMatrix hSA Λtilde
  let hH'' := isHermitian_toSubMatrix hSA Λ''
  have hgap := (eigenvalueCountLe_Ioc_eq_zero_of_greenOp_lt hη hSA hinv hgreen).2
  have h1 : eigenvalueCountLe hHN (E + η) ≤ eigenvalueCountLe hHtilde (E + η) :=
    eigenvalueCountLe_mono_subset hHN hHtilde hN_sub (E + η)
  have h2 : eigenvalueCountLe hHtilde (E + η) ≤
      eigenvalueCountLe hH'' (E + η) + (Λtilde \ Λ'').card :=
    eigenvalueCountLe_le_add_card_sdiff hH'' hHtilde h''_sub (E + η)
  have h3 : eigenvalueCountLe hH'' (E - η) ≤ eigenvalueCountLe hHtilde (E - η) :=
    eigenvalueCountLe_mono_subset hH'' hHtilde h''_sub (E - η)
  have h4 : eigenvalueCountLe hHtilde (E - η) ≤
      eigenvalueCountLe hHN (E - η) + (Λtilde \ Λ_N).card :=
    eigenvalueCountLe_le_add_card_sdiff hHN hHtilde hN_sub (E - η)
  have hcount_le : eigenvalueCountLe hHN (E + η) ≤
      eigenvalueCountLe hHN (E - η) + ((Λtilde \ Λ'').card + (Λtilde \ Λ_N).card) := by
    omega
  rw [finiteVolumeIDS_eq_of_isSelfAdjoint hN_ne hSA (E + η),
    finiteVolumeIDS_eq_of_isSelfAdjoint hN_ne hSA (E - η), ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hreal : (eigenvalueCountLe hHN (E + η) : ℝ) ≤
      (eigenvalueCountLe hHN (E - η) : ℝ) +
        (((Λtilde \ Λ'').card + (Λtilde \ Λ_N).card : ℕ) : ℝ) := by
    exact_mod_cast hcount_le
  linarith

end CauchyInterlacing

end Papers.arxiv_2408_01913
