module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Xavier Luciani, Sebastian
   Miron, Yassine Zniyed, "Multilinear Analysis of Quaternion Arrays: Theory and Computation",
   arXiv:2412.05409, https://arxiv.org/abs/2412.05409, DOI: https://doi.org/10.1137/24m1715532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.BlockTermUniqueness
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import Papers.arxiv_2412_05409.QCPDBasic

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Uniqueness of the Quaternion Canonical Polyadic Decomposition

Formalization of Section 4.3 ("Uniqueness of the Q-CPD") and Appendix A ("Proof of
Proposition 4.5") of J. Flamant, X. Luciani, S. Miron, and Y. Zniyed, *"Multilinear Analysis
of Quaternion Arrays: Theory and Computation"* (`arXiv:2412.05409`), strictly under standard
Lean axioms.

## Main declarations

* **Essential uniqueness of Q-CPD**: `IsEssentiallyUniqueQCPD`, `isEssentiallyUniqueQCPD_iff`,
  `isEssentiallyUniqueQCPD_iff_matrix`.
* **Equivalence with structured rank-`(2, 2, 1)` BTD**: `IsEssentiallyUniqueStructuredBTD`,
  `isEssentiallyUniqueStructuredBTD_iff`,
  `isEssentiallyUniqueStructuredBTD_of_isEssentiallyUniqueBTD`,
  `isEssentiallyUniqueQCPD_iff_structuredBTD`,
  `isEssentiallyUniqueQCPD_iff_structuredBTD_of_qcpdRank_eq`.
* **Rank and Kruskal-rank bridges**: `blockKruskalRank_directAdjColBlock_eq_rightKruskalRank`,
  `blockKruskalRank_reverseAdjColBlock_eq_leftKruskalRank`,
  `kruskalRank_map_ofReal_eq_matrixKruskalRank`, `rightRank_eq_card_iff_rightKruskalRank_eq_card`,
  `leftRank_eq_card_iff_leftKruskalRank_eq_card`, `card_le_mul_of_kruskal_sum`.
* **Sufficient Q-CPD uniqueness conditions**: `isEssentiallyUniqueQCPD_of_full_rank`,
  `isEssentiallyUniqueQCPD_of_full_rank_of_qcpdRank_eq`, `isEssentiallyUniqueQCPD_of_full_B`,
  `isEssentiallyUniqueQCPD_of_full_A`, `isEssentiallyUniqueQCPD_of_full_C`,
  `isEssentiallyUniqueQCPD_of_kruskal`, `isEssentiallyUniqueQCPD_of_five_conditions`.
* **Kruskal's permutation lemma & CONFAC essential uniqueness of `B`**: `vecSupportWeight`,
  `vecSupportWeight_eq_card_filter`, `vecSupportWeight_eq_ncard`, `kruskal_permutation_lemma`,
  `kruskal_permutation_lemma_of_two_le_kruskalRank`, `kruskal_permutation_lemma_matrix`,
  `prop1_essential_uniqueness_B_T1`, `prop1_essential_uniqueness_B_T1_real`,
  `prop1_essential_uniqueness_B_T2`, `prop1_essential_uniqueness_B_T2_real`.
* **Non-vacuity intended-domain witness**: `exists_nonreal_qcpd_uniqueness_and_confac_witness`.

## Source correspondence

* `main.tex` (`\label{sub:uniquenessQuaternionCPD}` and
  `\label{app:technical}`):
  - `\label{def:uniquenessQCPD}`: `IsEssentiallyUniqueQCPD`, `isEssentiallyUniqueQCPD_iff`,
    `isEssentiallyUniqueQCPD_iff_matrix`.
  - `\label{prop:uniquenessEquiv}`: `IsEssentiallyUniqueStructuredBTD`,
    `isEssentiallyUniqueQCPD_iff_structuredBTD`,
    `isEssentiallyUniqueQCPD_iff_structuredBTD_of_qcpdRank_eq`.
  - `\label{thm:uniquenessQCPD_kruskal}`: `isEssentiallyUniqueQCPD_of_full_rank`,
    `isEssentiallyUniqueQCPD_of_full_B`, `isEssentiallyUniqueQCPD_of_full_A`,
    `isEssentiallyUniqueQCPD_of_full_C`, `isEssentiallyUniqueQCPD_of_kruskal`,
    `isEssentiallyUniqueQCPD_of_five_conditions`, `card_le_mul_of_kruskal_sum`.
  - `\label{kpl}`: `vecSupportWeight`, `kruskal_permutation_lemma`,
    `kruskal_permutation_lemma_of_two_le_kruskalRank`, `kruskal_permutation_lemma_matrix`.
  - `\label{prop1}`: `prop1_essential_uniqueness_B_T1`, `prop1_essential_uniqueness_B_T1_real`,
    `prop1_essential_uniqueness_B_T2`, `prop1_essential_uniqueness_B_T2_real`.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2412_05409

/-! ### 1. Essential uniqueness of the Q-CPD -/

section QCPDUniquenessDef

variable {m₁ m₂ m₃ f : Type*}

private lemma quat_coe_comm_local (r : ℝ) (q : ℍ[ℝ]) : (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) := by
  ext <;> simp [mul_comm]

/-- Essential uniqueness of a rank-`f` Q-CPD `⟦A, B, C⟧` (`\label{def:uniquenessQCPD}`). -/
def IsEssentiallyUniqueQCPD [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) : Prop :=
  ∀ (A' : Matrix m₁ f ℍ[ℝ]) (B' : Matrix m₂ f ℝ) (C' : Matrix m₃ f ℍ[ℝ]),
    qcpd A' B' C' = qcpd A B C →
    ∃ (σ : Equiv.Perm f) (α γ : f → ℍ[ℝ]) (β : f → ℝ),
      (∀ r, α r * (β r : ℍ[ℝ]) * γ r = 1) ∧
      (∀ i₁ r, A' i₁ r = A i₁ (σ r) * α (σ r)) ∧
      (∀ i₂ r, B' i₂ r = B i₂ (σ r) * β (σ r)) ∧
      (∀ i₃ r, C' i₃ r = γ (σ r) * C i₃ (σ r))

theorem isEssentiallyUniqueQCPD_iff [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    IsEssentiallyUniqueQCPD A B C ↔
      ∀ (A' : Matrix m₁ f ℍ[ℝ]) (B' : Matrix m₂ f ℝ) (C' : Matrix m₃ f ℍ[ℝ]),
        qcpd A' B' C' = qcpd A B C →
        ∃ (σ : Equiv.Perm f) (α γ : f → ℍ[ℝ]) (β : f → ℝ),
          (∀ r, α r * (β r : ℍ[ℝ]) * γ r = 1) ∧
          (∀ i₁ r, A' i₁ r = A i₁ (σ r) * α (σ r)) ∧
          (∀ i₂ r, B' i₂ r = B i₂ (σ r) * β (σ r)) ∧
          (∀ i₃ r, C' i₃ r = γ (σ r) * C i₃ (σ r)) := by rfl

private lemma reverseMul_diag_perm_apply [Fintype f] [DecidableEq f]
    (C : Matrix m₃ f ℍ[ℝ]) (γ : f → ℍ[ℝ]) (σ : Equiv.Perm f) (i₃ : m₃) (r : f) :
    reverseMul C (Matrix.diagonal γ * (permMatrix σ).map Quaternion.coe) i₃ r =
      γ (σ r) * C i₃ (σ r) := by
  simp only [reverseMul_apply, Matrix.diagonal_mul, Matrix.map_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (σ r)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Matrix-product characterization of `IsEssentiallyUniqueQCPD` (`\label{def:uniquenessQCPD}`). -/
theorem isEssentiallyUniqueQCPD_iff_matrix [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    IsEssentiallyUniqueQCPD A B C ↔
      ∀ (A' : Matrix m₁ f ℍ[ℝ]) (B' : Matrix m₂ f ℝ) (C' : Matrix m₃ f ℍ[ℝ]),
        qcpd A' B' C' = qcpd A B C →
        ∃ (σ : Equiv.Perm f) (α γ : f → ℍ[ℝ]) (β : f → ℝ),
          (Matrix.diagonal α * Matrix.diagonal γ) * (Matrix.diagonal β).map Quaternion.coe = 1 ∧
          A' = A * (Matrix.diagonal α * (permMatrix σ).map Quaternion.coe) ∧
          B' = B * (Matrix.diagonal β * permMatrix σ) ∧
          C' = reverseMul C (Matrix.diagonal γ * (permMatrix σ).map Quaternion.coe) := by
  rw [isEssentiallyUniqueQCPD_iff]
  refine forall_congr' fun A' ↦ forall_congr' fun B' ↦ forall_congr' fun C' ↦
    imp_congr_right fun _ ↦ exists_congr fun σ ↦ exists_congr fun α ↦ exists_congr fun γ ↦
    exists_congr fun β ↦ ?_
  rw [scaling_diag_eq_one_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · refine ⟨fun h ↦ Matrix.ext fun i₁ r ↦ ?_, fun h i₁ r ↦ ?_⟩
    · rw [← Matrix.mul_assoc, mul_permMatrix_quat_apply, Matrix.mul_diagonal]; exact h i₁ r
    · have h' := congr_fun₂ h i₁ r
      rwa [← Matrix.mul_assoc, mul_permMatrix_quat_apply, Matrix.mul_diagonal] at h'
  · refine ⟨fun h ↦ Matrix.ext fun i₂ r ↦ ?_, fun h i₂ r ↦ ?_⟩
    · rw [← Matrix.mul_assoc, mul_permMatrix_apply, Matrix.mul_diagonal]; exact h i₂ r
    · have h' := congr_fun₂ h i₂ r
      rwa [← Matrix.mul_assoc, mul_permMatrix_apply, Matrix.mul_diagonal] at h'
  · refine ⟨fun h ↦ Matrix.ext fun i₃ r ↦ ?_, fun h i₃ r ↦ ?_⟩
    · rw [reverseMul_diag_perm_apply]; exact h i₃ r
    · have h' := congr_fun₂ h i₃ r
      rwa [reverseMul_diag_perm_apply] at h'

end QCPDUniquenessDef

/-! ### 2. Equivalence with structured rank-`(2, 2, 1)` BTD uniqueness -/

section StructuredBTDEquiv

variable {m₁ m₂ m₃ f : Type*}

/-- Essential uniqueness of the structured rank-`(2, 2, 1)` complex adjoint BTD associated with
`(A, B, C)` (`\label{prop:uniquenessEquiv}`). -/
def IsEssentiallyUniqueStructuredBTD [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) : Prop :=
  ∀ (A' : Matrix m₁ f ℍ[ℝ]) (B' : Matrix m₂ f ℝ) (C' : Matrix m₃ f ℍ[ℝ]),
    (∀ i₂ : m₂,
      Matrix.btdSlice (directAdjColBlock A') (reverseAdjColBlock C') (B'.map Complex.ofReal) i₂ =
      Matrix.btdSlice (directAdjColBlock A) (reverseAdjColBlock C) (B.map Complex.ofReal) i₂) →
    ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
      (∀ i₂ r, (B' i₂ r : ℂ) = d r * (B i₂ (σ r) : ℂ)) ∧
      (∀ r, directAdjColBlock A' r * (reverseAdjColBlock C' r)ᵀ =
        (d r)⁻¹ • (directAdjColBlock A (σ r) * (reverseAdjColBlock C (σ r))ᵀ))

theorem isEssentiallyUniqueStructuredBTD_iff [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    IsEssentiallyUniqueStructuredBTD A B C ↔
      ∀ (A' : Matrix m₁ f ℍ[ℝ]) (B' : Matrix m₂ f ℝ) (C' : Matrix m₃ f ℍ[ℝ]),
        (∀ i₂ : m₂,
          Matrix.btdSlice (directAdjColBlock A') (reverseAdjColBlock C')
            (B'.map Complex.ofReal) i₂ =
          Matrix.btdSlice (directAdjColBlock A) (reverseAdjColBlock C)
            (B.map Complex.ofReal) i₂) →
        ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
          (∀ i₂ r, (B' i₂ r : ℂ) = d r * (B i₂ (σ r) : ℂ)) ∧
          (∀ r, directAdjColBlock A' r * (reverseAdjColBlock C' r)ᵀ =
            (d r)⁻¹ • (directAdjColBlock A (σ r) * (reverseAdjColBlock C (σ r))ᵀ)) := by rfl

/-- Unconstrained BTD essential uniqueness immediately implies structured BTD uniqueness. -/
theorem isEssentiallyUniqueStructuredBTD_of_isEssentiallyUniqueBTD [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (h : Matrix.IsEssentiallyUniqueBTD
      (directAdjColBlock A) (reverseAdjColBlock C) (B.map Complex.ofReal)) :
    IsEssentiallyUniqueStructuredBTD A B C :=
  fun A' B' C' hEq ↦ h (directAdjColBlock A') (reverseAdjColBlock C') (B'.map Complex.ofReal) hEq

/-- Proposition `\label{prop:uniquenessEquiv}`: when all columns of `A`, `B`, `C` are nonzero,
the Q-CPD `⟦A, B, C⟧` is essentially unique if and only if its structured rank-`(2, 2, 1)`
complex adjoint decomposition is essentially unique. -/
theorem isEssentiallyUniqueQCPD_iff_structuredBTD [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hA : ∀ r : f, (fun i₁ ↦ A i₁ r) ≠ 0)
    (hB : ∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0)
    (hC : ∀ r : f, (fun i₃ ↦ C i₃ r) ≠ 0) :
    IsEssentiallyUniqueQCPD A B C ↔ IsEssentiallyUniqueStructuredBTD A B C := by
  have hslice_iff : ∀ (A' : Matrix m₁ f ℍ[ℝ]) (B' : Matrix m₂ f ℝ) (C' : Matrix m₃ f ℍ[ℝ]),
      qcpd A' B' C' = qcpd A B C ↔
        ∀ i₂ : m₂,
          Matrix.btdSlice (directAdjColBlock A') (reverseAdjColBlock C')
            (B'.map Complex.ofReal) i₂ =
          Matrix.btdSlice (directAdjColBlock A) (reverseAdjColBlock C)
            (B.map Complex.ofReal) i₂ := fun A' B' C' ↦ by
    rw [eq_comm, eq_qcpd_iff_complexAdjTensor_eq_btdSlice]
    refine forall_congr' fun i₂ ↦ by rw [complexAdjTensor_qcpd_eq_btdSlice, eq_comm]
  constructor
  · intro hQ A' B' C' hEq
    obtain ⟨σ, α, γ, β, hscale, hA', hB', hC'⟩ := hQ A' B' C' ((hslice_iff A' B' C').mpr hEq)
    have hβ_ne : ∀ r : f, β r ≠ 0 := fun r h0 ↦ by
      have h1 := hscale r; rw [h0, Quaternion.coe_zero, mul_zero, zero_mul] at h1
      exact zero_ne_one h1
    refine ⟨σ, fun r ↦ (β (σ r) : ℂ), fun r ↦ Complex.ofReal_ne_zero.mpr (hβ_ne (σ r)),
      fun i₂ r ↦ by rw [hB' i₂ r, Complex.ofReal_mul, mul_comm], fun r ↦ ?_⟩
    rw [← Complex.ofReal_inv]
    refine (structured_block_ambiguity_iff (hβ_ne (σ r)) (hA (σ r)) (hC (σ r))).mpr
      ⟨α (σ r), γ (σ r), ?_, fun i₁ ↦ hA' i₁ r, fun i₃ ↦ hC' i₃ r⟩
    have hs := hscale (σ r)
    rwa [mul_assoc, quat_coe_comm_local (β (σ r)) (γ (σ r)), ← mul_assoc] at hs
  · intro hS A' B' C' hEq
    obtain ⟨σ, d, hd, hB', hAC'⟩ := hS A' B' C' ((hslice_iff A' B' C').mp hEq)
    have hd_real : ∀ r : f, ((d r).re : ℂ) = d r := fun r ↦ by
      obtain ⟨i₂₀, hi₂₀⟩ : ∃ i₂, B i₂ (σ r) ≠ 0 := Function.ne_iff.mp (hB (σ r))
      have him := congrArg Complex.im (hB' i₂₀ r)
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
      have hdim : (d r).im = 0 := (mul_eq_zero.mp him.symm).resolve_right hi₂₀
      exact Complex.ext rfl (by simp [hdim])
    let β₀ (r : f) : ℝ := (d r).re
    have hβ₀_ne : ∀ r : f, β₀ r ≠ 0 := fun r h0 ↦ hd r (by
      rw [← hd_real r]; exact congrArg Complex.ofReal h0 |>.trans Complex.ofReal_zero)
    have hex_ac : ∀ r : f, ∃ α₀ γ₀ : ℍ[ℝ], α₀ * γ₀ * (β₀ r : ℍ[ℝ]) = 1 ∧
        (∀ i₁, A' i₁ r = A i₁ (σ r) * α₀) ∧ (∀ i₃, C' i₃ r = γ₀ * C i₃ (σ r)) := fun r ↦
      (structured_block_ambiguity_iff (hβ₀_ne r) (hA (σ r)) (hC (σ r))).mp
        (by simpa [Complex.ofReal_inv, hd_real r, β₀] using hAC' r)
    choose α₀ γ₀ hscale₀ hA₀ hC₀ using hex_ac
    refine ⟨σ, fun s ↦ α₀ (σ.symm s), fun s ↦ γ₀ (σ.symm s), fun s ↦ β₀ (σ.symm s),
      fun s ↦ ?_, fun i₁ r ↦ by simpa using hA₀ r i₁, fun i₂ r ↦ ?_,
      fun i₃ r ↦ by simpa using hC₀ r i₃⟩
    · have hs := hscale₀ (σ.symm s)
      rwa [mul_assoc, (quat_coe_comm_local (β₀ (σ.symm s)) (γ₀ (σ.symm s))).symm, ← mul_assoc] at hs
    · have hb := hB' i₂ r
      rw [← hd_real r, ← Complex.ofReal_mul] at hb
      simpa [β₀, mul_comm] using Complex.ofReal_injective hb

/-- Minimal-rank corollary of `\label{prop:uniquenessEquiv}`. -/
theorem isEssentiallyUniqueQCPD_iff_structuredBTD_of_qcpdRank_eq
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hmin : qcpdRank (qcpd A B C) = Fintype.card f) :
    IsEssentiallyUniqueQCPD A B C ↔ IsEssentiallyUniqueStructuredBTD A B C := by
  obtain ⟨hA, hB, hC⟩ := col_ne_zero_of_qcpdRank_eq hmin
  exact isEssentiallyUniqueQCPD_iff_structuredBTD hA hB hC

end StructuredBTDEquiv

/-! ### 3. Bridge lemmas to `BlockTermUniqueness` -/

section Bridges

variable {m₁ m₂ m₃ f : Type*}

/-- The block Kruskal rank of `directAdjColBlock A` coincides with `rightKruskalRank A`. -/
theorem blockKruskalRank_directAdjColBlock_eq_rightKruskalRank [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) :
    Matrix.blockKruskalRank (directAdjColBlock A) = rightKruskalRank A := by
  rw [rightKruskalRank_eq_kpRankUniform_directAdjCol, Matrix.blockKruskalRank_def,
    kpRankUniform_def]
  rfl

/-- The block Kruskal rank of `reverseAdjColBlock C` coincides with `leftKruskalRank C`. -/
theorem blockKruskalRank_reverseAdjColBlock_eq_leftKruskalRank [Fintype f]
    (C : Matrix m₃ f ℍ[ℝ]) :
    Matrix.blockKruskalRank (reverseAdjColBlock C) = leftKruskalRank C := by
  rw [leftKruskalRank_eq_kpRankUniform_reverseAdjCol, Matrix.blockKruskalRank_def,
    kpRankUniform_def]
  rfl

private lemma linearIndepOn_map_ofReal_iff (B : Matrix m₂ f ℝ) (S : Set f) :
    LinearIndepOn ℂ (fun r i₂ ↦ (B i₂ r : ℂ)) S ↔ LinearIndepOn ℝ (fun r i₂ ↦ B i₂ r) S := by
  rw [LinearIndepOn, LinearIndepOn, linearIndependent_iff', linearIndependent_iff']
  refine ⟨fun h t g hg r hr ↦ ?_, fun h t g hg r hr ↦ ?_⟩
  · have hC : ∑ j ∈ t, (g j : ℂ) • (fun i₂ ↦ (B i₂ j.1 : ℂ)) = 0 := funext fun i₂ ↦ by
      have hi := congrFun hg i₂
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      exact_mod_cast hi
    exact Complex.ofReal_eq_zero.mp (h t (fun j ↦ (g j : ℂ)) hC r hr)
  · have hre : ∑ j ∈ t, (g j).re • (fun i₂ ↦ B i₂ j.1) = 0 := funext fun i₂ ↦ by
      have hi := congrArg Complex.re (congrFun hg i₂)
      simpa [Finset.sum_apply, Complex.re_sum] using hi
    have him : ∑ j ∈ t, (g j).im • (fun i₂ ↦ B i₂ j.1) = 0 := funext fun i₂ ↦ by
      have hi := congrArg Complex.im (congrFun hg i₂)
      simpa [Finset.sum_apply, Complex.im_sum] using hi
    exact Complex.ext (h t (fun j ↦ (g j).re) hre r hr) (h t (fun j ↦ (g j).im) him r hr)

/-- Complexifying a real matrix `B` preserves its Kruskal rank. -/
theorem kruskalRank_map_ofReal_eq_matrixKruskalRank [Fintype f] (B : Matrix m₂ f ℝ) :
    Module.kruskalRank ℂ (B.map Complex.ofReal)ᵀ = matrixKruskalRank B := by
  change Module.kruskalRank ℂ (fun r i₂ ↦ (B i₂ r : ℂ)) =
    Module.kruskalRank ℝ (fun r i₂ ↦ B i₂ r)
  refine le_antisymm ?_ ?_
  · rw [Module.le_kruskalRank_iff]
    exact ⟨Module.kruskalRank_le_card _, fun S hS ↦ (linearIndepOn_map_ofReal_iff B S).mp
      (Module.linearIndepOn_of_card_le_kruskalRank (K := ℂ)
        (u := fun r i₂ ↦ (B i₂ r : ℂ)) hS.le)⟩
  · rw [Module.le_kruskalRank_iff]
    exact ⟨Module.kruskalRank_le_card _, fun S hS ↦ (linearIndepOn_map_ofReal_iff B S).mpr
      (Module.linearIndepOn_of_card_le_kruskalRank (K := ℝ)
        (u := fun r i₂ ↦ B i₂ r) hS.le)⟩

/-- Full right rank is equivalent to full right Kruskal rank. -/
theorem rightRank_eq_card_iff_rightKruskalRank_eq_card [Fintype f] (A : Matrix m₁ f ℍ[ℝ]) :
    rightRank A = Fintype.card f ↔ rightKruskalRank A = Fintype.card f := by
  rw [rightKruskalRank_def, Module.kruskalRank_eq_card_iff_linearIndependent,
    linearIndependent_iff_card_eq_finrank_span, rightRank_def, rightColSpan_def, eq_comm]
  rfl

/-- Full left rank is equivalent to full left Kruskal rank. -/
theorem leftRank_eq_card_iff_leftKruskalRank_eq_card [Fintype f] (C : Matrix m₃ f ℍ[ℝ]) :
    leftRank C = Fintype.card f ↔ leftKruskalRank C = Fintype.card f := by
  rw [leftKruskalRank_def, Module.kruskalRank_eq_card_iff_linearIndependent,
    linearIndependent_iff_card_eq_finrank_span, leftRank_def, leftColSpan_def, eq_comm]
  rfl

/-- The side condition `N₁ * N₃ ≥ F` in Condition 5 of `\label{thm:uniquenessQCPD_kruskal}` is
automatically implied by `rightKruskalRank A + matrixKruskalRank B + leftKruskalRank C ≥ 2F + 2`. -/
theorem card_le_mul_of_kruskal_sum [Fintype m₁] [Fintype m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hK : 2 * Fintype.card f + 2 ≤
      rightKruskalRank A + matrixKruskalRank B + leftKruskalRank C) :
    Fintype.card f ≤ Fintype.card m₁ * Fintype.card m₃ := by
  have hkA_le_m₁ : rightKruskalRank A ≤ Fintype.card m₁ :=
    (Module.kruskalRank_le_finrank_span (K := ℍ[ℝ]ᵐᵒᵖ) (fun j i ↦ A i j)).trans
      ((rightRank_le_min A).trans (min_le_left _ _))
  have hkC_le_m₃ : leftKruskalRank C ≤ Fintype.card m₃ :=
    (Module.kruskalRank_le_finrank_span (K := ℍ[ℝ]) (fun j i ↦ C i j)).trans
      ((leftRank_le_min C).trans (min_le_left _ _))
  have hkA_le_f : rightKruskalRank A ≤ Fintype.card f := Module.kruskalRank_le_card _
  have hkB_le_f : matrixKruskalRank B ≤ Fintype.card f := Module.kruskalRank_le_card _
  have hkC_le_f : leftKruskalRank C ≤ Fintype.card f := Module.kruskalRank_le_card _
  have hkA2 : 2 ≤ rightKruskalRank A := by omega
  have hkC2 : 2 ≤ leftKruskalRank C := by omega
  nlinarith

end Bridges

/-! ### 4. Sufficient Q-CPD uniqueness conditions (`\label{thm:uniquenessQCPD_kruskal}`) -/

section KruskalUniqueness

variable {m₁ m₂ m₃ f : Type*}

/-- Condition 1 of `\label{thm:uniquenessQCPD_kruskal}`: full right rank of `A`, full left rank
of `C`, and nonzero pairwise non-proportional columns of `B` guarantee Q-CPD uniqueness. -/
theorem isEssentiallyUniqueQCPD_of_full_rank [Finite m₂] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hA : rightRank A = Fintype.card f)
    (hC : leftRank C = Fintype.card f)
    (hB₀ : ∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0)
    (hB₂ : ∀ r₁ r₂ : f, r₁ ≠ r₂ → ∀ c : ℝ, (fun i₂ ↦ B i₂ r₁) ≠ c • (fun i₂ ↦ B i₂ r₂)) :
    IsEssentiallyUniqueQCPD A B C := by
  have hkA : rightKruskalRank A = Fintype.card f :=
    (rightRank_eq_card_iff_rightKruskalRank_eq_card A).mp hA
  have hkC : leftKruskalRank C = Fintype.card f :=
    (leftRank_eq_card_iff_leftKruskalRank_eq_card C).mp hC
  have hA₀ : ∀ r : f, (fun i₁ ↦ A i₁ r) ≠ 0 := fun r ↦ by
    have : Nonempty f := ⟨r⟩
    exact Module.one_le_kruskalRank_iff.mp (hkA.symm ▸ Fintype.card_pos) r
  have hC₀ : ∀ r : f, (fun i₃ ↦ C i₃ r) ≠ 0 := fun r ↦ by
    have : Nonempty f := ⟨r⟩
    exact Module.one_le_kruskalRank_iff.mp (hkC.symm ▸ Fintype.card_pos) r
  refine (isEssentiallyUniqueQCPD_iff_structuredBTD hA₀ hB₀ hC₀).mpr
    (isEssentiallyUniqueStructuredBTD_of_isEssentiallyUniqueBTD ?_)
  refine Matrix.isEssentiallyUniqueBTD_of_full_col_rank
    (by rw [blockKruskalRank_directAdjColBlock_eq_rightKruskalRank, hkA])
    (by rw [blockKruskalRank_reverseAdjColBlock_eq_leftKruskalRank, hkC])
    (fun r h0 ↦ hB₀ r (funext fun i₂ ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i₂)))
    (fun r₁ r₂ hne c hprop ↦ hB₂ r₁ r₂ hne c.re (funext fun i₂ ↦ by
      simpa using congrArg Complex.re (congrFun hprop i₂)))

/-- Minimal-rank form of Condition 1: assuming `qcpdRank (qcpd A B C) = Fintype.card f` removes
the explicit nonzero-column assumption on `B`. -/
theorem isEssentiallyUniqueQCPD_of_full_rank_of_qcpdRank_eq
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hmin : qcpdRank (qcpd A B C) = Fintype.card f)
    (hA : rightRank A = Fintype.card f)
    (hC : leftRank C = Fintype.card f)
    (hB₂ : ∀ r₁ r₂ : f, r₁ ≠ r₂ → ∀ c : ℝ, (fun i₂ ↦ B i₂ r₁) ≠ c • (fun i₂ ↦ B i₂ r₂)) :
    IsEssentiallyUniqueQCPD A B C :=
  isEssentiallyUniqueQCPD_of_full_rank hA hC (col_ne_zero_of_qcpdRank_eq hmin).2.1 hB₂

/-- Condition 5 of `\label{thm:uniquenessQCPD_kruskal}` (generalized quaternion Kruskal theorem):
`rightKruskalRank A + matrixKruskalRank B + leftKruskalRank C ≥ 2F + 2` implies Q-CPD uniqueness. -/
theorem isEssentiallyUniqueQCPD_of_kruskal
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hK : 2 * Fintype.card f + 2 ≤
      rightKruskalRank A + matrixKruskalRank B + leftKruskalRank C) :
    IsEssentiallyUniqueQCPD A B C := by
  have hkA_le : rightKruskalRank A ≤ Fintype.card f := Module.kruskalRank_le_card _
  have hkB_le : matrixKruskalRank B ≤ Fintype.card f := Module.kruskalRank_le_card _
  have hkC_le : leftKruskalRank C ≤ Fintype.card f := Module.kruskalRank_le_card _
  have : Nonempty f := Fintype.card_pos_iff.mp (by omega)
  have hA₀ : ∀ r : f, (fun i₁ ↦ A i₁ r) ≠ 0 :=
    Module.one_le_kruskalRank_iff.mp (by omega : 1 ≤ rightKruskalRank A)
  have hB₀ : ∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0 :=
    Module.one_le_kruskalRank_iff.mp (by omega : 1 ≤ matrixKruskalRank B)
  have hC₀ : ∀ r : f, (fun i₃ ↦ C i₃ r) ≠ 0 :=
    Module.one_le_kruskalRank_iff.mp (by omega : 1 ≤ leftKruskalRank C)
  refine (isEssentiallyUniqueQCPD_iff_structuredBTD hA₀ hB₀ hC₀).mpr
    (isEssentiallyUniqueStructuredBTD_of_isEssentiallyUniqueBTD ?_)
  refine Matrix.isEssentiallyUniqueBTD_of_kruskal ?_
  rw [blockKruskalRank_directAdjColBlock_eq_rightKruskalRank,
    blockKruskalRank_reverseAdjColBlock_eq_leftKruskalRank,
    kruskalRank_map_ofReal_eq_matrixKruskalRank]
  omega

/-- Condition 2 of `\label{thm:uniquenessQCPD_kruskal}`. -/
theorem isEssentiallyUniqueQCPD_of_full_B
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hB : matrixKruskalRank B = Fintype.card f)
    (hAC : Fintype.card f + 2 ≤ rightKruskalRank A + leftKruskalRank C) :
    IsEssentiallyUniqueQCPD A B C :=
  isEssentiallyUniqueQCPD_of_kruskal (by omega)

/-- Condition 3 of `\label{thm:uniquenessQCPD_kruskal}`. -/
theorem isEssentiallyUniqueQCPD_of_full_A
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hA : rightKruskalRank A = Fintype.card f)
    (hBC : Fintype.card f + 2 ≤ matrixKruskalRank B + leftKruskalRank C) :
    IsEssentiallyUniqueQCPD A B C :=
  isEssentiallyUniqueQCPD_of_kruskal (by omega)

/-- Condition 4 of `\label{thm:uniquenessQCPD_kruskal}`. -/
theorem isEssentiallyUniqueQCPD_of_full_C
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hC : leftKruskalRank C = Fintype.card f)
    (hAB : Fintype.card f + 2 ≤ rightKruskalRank A + matrixKruskalRank B) :
    IsEssentiallyUniqueQCPD A B C :=
  isEssentiallyUniqueQCPD_of_kruskal (by omega)

/-- Theorem `\label{thm:uniquenessQCPD_kruskal}`: combined five-condition uniqueness theorem for
the quaternion CPD. -/
theorem isEssentiallyUniqueQCPD_of_five_conditions
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (h :
      (rightRank A = Fintype.card f ∧ leftRank C = Fintype.card f ∧
        (∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0) ∧
        (∀ r₁ r₂ : f, r₁ ≠ r₂ → ∀ c : ℝ, (fun i₂ ↦ B i₂ r₁) ≠ c • (fun i₂ ↦ B i₂ r₂))) ∨
      (matrixKruskalRank B = Fintype.card f ∧
        Fintype.card f + 2 ≤ rightKruskalRank A + leftKruskalRank C) ∨
      (rightKruskalRank A = Fintype.card f ∧
        Fintype.card f + 2 ≤ matrixKruskalRank B + leftKruskalRank C) ∨
      (leftKruskalRank C = Fintype.card f ∧
        Fintype.card f + 2 ≤ rightKruskalRank A + matrixKruskalRank B) ∨
      (2 * Fintype.card f + 2 ≤
        rightKruskalRank A + matrixKruskalRank B + leftKruskalRank C)) :
    IsEssentiallyUniqueQCPD A B C := by
  rcases h with ⟨hA, hC, hB₀, hB₂⟩ | ⟨hB, hAC⟩ | ⟨hA, hBC⟩ | ⟨hC, hAB⟩ | hK
  · exact isEssentiallyUniqueQCPD_of_full_rank hA hC hB₀ hB₂
  · exact isEssentiallyUniqueQCPD_of_full_B hB hAC
  · exact isEssentiallyUniqueQCPD_of_full_A hA hBC
  · exact isEssentiallyUniqueQCPD_of_full_C hC hAB
  · exact isEssentiallyUniqueQCPD_of_kruskal hK

end KruskalUniqueness

/-! ### 5. Kruskal's permutation lemma (`\label{kpl}`) and Proposition `\label{prop1}` -/

section KruskalPermutationAndCONFAC

/-- Hamming weight `w(u)` of a vector `u : f → K`: the number of nonzero entries of `u`. -/
noncomputable def vecSupportWeight {K f : Type*} [Zero K] [Fintype f] (u : f → K) : ℕ := by
  classical exact (Finset.univ.filter fun r : f ↦ u r ≠ 0).card

theorem vecSupportWeight_eq_card_filter {K f : Type*} [Zero K] [DecidableEq K] [Fintype f]
    (u : f → K) :
    vecSupportWeight u = (Finset.univ.filter fun r : f ↦ u r ≠ 0).card := by
  classical unfold vecSupportWeight; congr 1; ext r; simp

theorem vecSupportWeight_eq_ncard {K f : Type*} [Zero K] [Fintype f] (u : f → K) :
    vecSupportWeight u = {r : f | u r ≠ 0}.ncard := by
  classical rw [vecSupportWeight_eq_card_filter, ← Set.ncard_coe_finset]; congr 1; ext r; simp

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : {x : α | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma exists_dual_eq_zero_on_and_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {U : Submodule K V} {x : V} (hx : x ∉ U) :
    ∃ φ : Module.Dual K V, (∀ u ∈ U, φ u = 0) ∧ φ x ≠ 0 := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K
    ((Submodule.Quotient.mk_eq_zero U).not.mpr hx)
  exact ⟨g.comp U.mkQ, fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hu], by simp [hg]⟩

private lemma exists_dual_ker_inf_eq_of_lt_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {W B : Submodule K V} [FiniteDimensional K B]
    (hWB : W ≤ B) (hdim : Module.finrank K W + 1 = Module.finrank K B) :
    ∃ φ : Module.Dual K V, W = LinearMap.ker φ ⊓ B := by
  obtain ⟨x, hxB, hxW⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hWB fun h ↦ by subst h; omega)
  obtain ⟨φ, hφW, hφx⟩ := exists_dual_eq_zero_on_and_ne_zero hxW
  have hle : W ≤ LinearMap.ker φ ⊓ B := fun w hw ↦ ⟨LinearMap.mem_ker.mpr (hφW w hw), hWB hw⟩
  have hker_dim := Module.Dual.finrank_ker_inf_add_one (U := B)
    (fun h ↦ hφx (LinearMap.mem_ker.mp (h hxB)))
  have : FiniteDimensional K ↥(LinearMap.ker φ ⊓ B) :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  exact ⟨φ, Submodule.eq_of_le_of_finrank_eq hle (by omega)⟩

private lemma finrank_sup_span_singleton_of_notMem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {W : Submodule K V} [FiniteDimensional K W] {x : V} (hxW : x ∉ W) :
    Module.finrank K ↥(W ⊔ Submodule.span K {x}) = Module.finrank K W + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hxW (h ▸ W.zero_mem)
  have hinf : W ⊓ Submodule.span K {x} = ⊥ := eq_bot_iff.mpr fun y ⟨hyW, hyx⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp hyx with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hxW ((W.smul_mem_iff hc).mp hyW))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {x})
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hsup

private lemma kruskal_flat_out_le_rankB {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n r : ℕ} (hr : r ≤ n) {a : Fin n → V} {b : Fin r → V}
    (hAB : Submodule.span K (Set.range a) ≤ Submodule.span K (Set.range b))
    (hsupp : ∀ φ : Module.Dual K V,
      {j : Fin r | φ (b j) ≠ 0}.ncard ≤
        n - Module.finrank K (Submodule.span K (Set.range b)) + 1 →
      {i : Fin n | φ (a i) ≠ 0}.ncard ≤ {j : Fin r | φ (b j) ≠ 0}.ncard) :
    ∀ (k : ℕ) (W : Submodule K V), (∃ S : Finset (Fin r), W = Submodule.span K (b '' ↑S)) →
      Module.finrank K (Submodule.span K (Set.range b)) - Module.finrank K W = k →
      {i : Fin n | a i ∉ W}.ncard ≤ {j : Fin r | b j ∉ W}.ncard := by
  classical
  set B_span := Submodule.span K (Set.range b); set dB := Module.finrank K B_span
  have : FiniteDimensional K B_span := FiniteDimensional.span_of_finite K (Set.finite_range b)
  have hdB_le_r : dB ≤ r := (finrank_span_le_card (R := K) (Set.range b)).trans
    (by rw [Set.toFinset_card]; simpa using Fintype.card_range_le b)
  let aOut (W : Submodule K V) : ℕ := (Finset.univ.filter fun i : Fin n ↦ a i ∉ W).card
  let bOut (W : Submodule K V) : ℕ := (Finset.univ.filter fun j : Fin r ↦ b j ∉ W).card
  simp_rw [ncard_setOf_eq_card_filter]
  let IsBSpan (W : Submodule K V) : Prop := ∃ S : Finset (Fin r), W = Submodule.span K (b '' ↑S)
  have hBSpan_le : ∀ {W : Submodule K V}, IsBSpan W → W ≤ B_span := by
    rintro W ⟨S, rfl⟩; exact Submodule.span_mono (Set.image_subset_range b _)
  have hsupp_fin : ∀ φ : Module.Dual K V,
      (Finset.univ.filter fun j : Fin r ↦ φ (b j) ≠ 0).card ≤ n - dB + 1 →
      (Finset.univ.filter fun i : Fin n ↦ φ (a i) ≠ 0).card ≤
        (Finset.univ.filter fun j : Fin r ↦ φ (b j) ≠ 0).card := fun φ hφ ↦ by
    simpa [ncard_setOf_eq_card_filter] using
      hsupp φ ((ncard_setOf_eq_card_filter _).trans_le hφ)
  intro k; induction k with
  | zero =>
    intro W hW hk; have hWB := hBSpan_le hW
    have heqW : W = B_span :=
      Submodule.eq_of_le_of_finrank_eq hWB (by have := Submodule.finrank_mono hWB; omega)
    have ha0 : aOut W = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦
      not_not.mpr (heqW ▸ hAB (Submodule.subset_span ⟨i, rfl⟩)))
    change aOut W ≤ bOut W; omega
  | succ k ih =>
    intro W hW hk; have hWB := hBSpan_le hW
    have : FiniteDimensional K W :=
      FiniteDimensional.of_injective (Submodule.inclusion hWB) (Submodule.inclusion_injective hWB)
    have hdimW_lt : Module.finrank K W < dB := by have := Submodule.finrank_mono hWB; omega
    change aOut W ≤ bOut W; by_cases hk0 : k = 0
    · subst hk0; obtain ⟨φ, hφW⟩ := exists_dual_ker_inf_eq_of_lt_finrank hWB (by omega)
      have haOut_eq : aOut W = (Finset.univ.filter fun i : Fin n ↦ φ (a i) ≠ 0).card :=
        congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
          have hai : a i ∈ B_span := hAB (Submodule.subset_span ⟨i, rfl⟩); simp [hφW, hai])
      have hbOut_eq : bOut W = (Finset.univ.filter fun j : Fin r ↦ φ (b j) ≠ 0).card :=
        congrArg Finset.card (Finset.filter_congr fun j _ ↦ by
          have hbj : b j ∈ B_span := Submodule.subset_span ⟨j, rfl⟩; simp [hφW, hbj])
      rcases hW with ⟨S, hWS⟩
      have hdim_le_in : Module.finrank K W ≤ (Finset.univ.filter fun j : Fin r ↦ b j ∈ W).card :=
        ((by rw [hWS, ← Finset.coe_image]
             exact (finrank_span_finset_le_card _).trans Finset.card_image_le :
          Module.finrank K W ≤ S.card)).trans (Finset.card_le_card fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hWS ▸ Submodule.subset_span ⟨j, hj, rfl⟩⟩)
      have hb_part : (Finset.univ.filter fun j : Fin r ↦ b j ∈ W).card + bOut W = r := by
        simpa [bOut] using
          Finset.card_filter_add_card_filter_not (fun j : Fin r ↦ b j ∈ W) (s := Finset.univ)
      rw [haOut_eq, hbOut_eq]; exact hsupp_fin φ (by rw [← hbOut_eq]; omega)
    · let J_out : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ b j ∉ W
      let U_of (j : Fin r) : Submodule K V := W ⊔ Submodule.span K {b j}
      let U_set : Finset (Submodule K V) := J_out.image U_of
      have hU_bspan : ∀ U ∈ U_set, IsBSpan U ∧ Module.finrank K U = Module.finrank K W + 1 ∧
          W ≤ U := fun U hU ↦ by
        rcases Finset.mem_image.mp hU with ⟨j, hj, rfl⟩; rcases hW with ⟨S, hWS⟩
        refine ⟨⟨insert j S, ?_⟩, finrank_sup_span_singleton_of_notMem
          (Finset.mem_filter.mp hj).2, le_sup_left⟩
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hWS, sup_comm]
      have hcard_U : 2 ≤ U_set.card := by
        obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ ∈ J_out := by
          by_contra! hall
          have : dB ≤ Module.finrank K W := Submodule.finrank_mono (Submodule.span_le.mpr (by
            rintro _ ⟨j, rfl⟩; by_contra hbj
            exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩)) : B_span ≤ W)
          omega
        obtain ⟨j₂, hj₂, hbj₂⟩ : ∃ j₂ ∈ J_out, b j₂ ∉ U_of j₁ := by
          by_contra! hall
          have h1 := hU_bspan (U_of j₁) (Finset.mem_image_of_mem U_of hj₁)
          have : FiniteDimensional K (U_of j₁) :=
            FiniteDimensional.of_injective (Submodule.inclusion (hBSpan_le h1.1))
              (Submodule.inclusion_injective _)
          have hle1 : dB ≤ Module.finrank K (U_of j₁) :=
            Submodule.finrank_mono (Submodule.span_le.mpr (by
              rintro _ ⟨j, rfl⟩; by_cases hjW : b j ∈ W
              · exact (le_sup_left : W ≤ U_of j₁) hjW
              · exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjW⟩)) : B_span ≤ U_of j₁)
          rw [h1.2.1] at hle1; omega
        have hne : U_of j₁ ≠ U_of j₂ := fun h ↦
          hbj₂ (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b j₂)))
        exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun U hU ↦ by
          rcases Finset.mem_insert.mp hU with rfl | hU2
          · exact Finset.mem_image_of_mem U_of hj₁
          · rw [Finset.mem_singleton.mp hU2]; exact Finset.mem_image_of_mem U_of hj₂)
      have huniq_U : ∀ {x : V}, x ∉ W → (U_set.filter fun U ↦ x ∈ U).card ≤ 1 := fun hxW ↦ by
        rw [Finset.card_le_one_iff]; intro U₁ U₂ hU₁ hU₂
        have h1 := hU_bspan U₁ (Finset.mem_filter.mp hU₁).1
        have h2 := hU_bspan U₂ (Finset.mem_filter.mp hU₂).1
        have hWx_dim := finrank_sup_span_singleton_of_notMem hxW
        have : FiniteDimensional K U₁ := FiniteDimensional.of_injective
          (Submodule.inclusion (hBSpan_le h1.1)) (Submodule.inclusion_injective _)
        have : FiniteDimensional K U₂ := FiniteDimensional.of_injective
          (Submodule.inclusion (hBSpan_le h2.1)) (Submodule.inclusion_injective _)
        exact (Submodule.eq_of_le_of_finrank_eq (sup_le h1.2.2 (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hU₁).2)))
          (hWx_dim.trans h1.2.1.symm)).symm.trans
          (Submodule.eq_of_le_of_finrank_eq (sup_le h2.2.2 (Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hU₂).2)))
            (hWx_dim.trans h2.2.1.symm))
      have hsum_aOut : (U_set.card - 1) * aOut W ≤ ∑ U ∈ U_set, aOut U := by
        have hswap : ∑ U ∈ U_set, aOut U = ∑ i : Fin n, (U_set.filter fun U ↦ a i ∉ U).card := by
          simp only [aOut, Finset.card_filter]; exact Finset.sum_comm
        rw [hswap]; refine le_trans ?_
          (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.filter fun i ↦ a i ∉ W)))
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have := Finset.card_filter_add_card_filter_not (fun U ↦ a i ∈ U) (s := U_set)
        have := huniq_U (Finset.mem_filter.mp hi).2; omega
      have hsum_bOut : ∑ U ∈ U_set, bOut U = (U_set.card - 1) * bOut W := by
        have hswap : ∑ U ∈ U_set, bOut U = ∑ j : Fin r, (U_set.filter fun U ↦ b j ∉ U).card := by
          simp only [bOut, Finset.card_filter]; exact Finset.sum_comm
        have hsplit : ∑ j : Fin r, (U_set.filter fun U ↦ b j ∉ U).card =
            ∑ j ∈ J_out, (U_set.filter fun U ↦ b j ∉ U).card :=
          (Finset.sum_subset (Finset.subset_univ J_out) fun j _ hj ↦
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun U hU ↦
              not_not.mpr ((hU_bspan U hU).2.2 (by
                by_contra hnot; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩))))).symm
        have hconst : ∀ j ∈ J_out, (U_set.filter fun U ↦ b j ∉ U).card = U_set.card - 1 := by
          intro j hj
          have hge1 : 1 ≤ (U_set.filter fun U ↦ b j ∈ U).card :=
            Finset.card_pos.mpr ⟨U_of j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem U_of hj,
              Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b j))⟩⟩
          have := huniq_U (Finset.mem_filter.mp hj).2
          have := Finset.card_filter_add_card_filter_not (fun U ↦ b j ∈ U) (s := U_set); omega
        rw [hswap, hsplit, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum_ih : ∑ U ∈ U_set, aOut U ≤ ∑ U ∈ U_set, bOut U :=
        Finset.sum_le_sum fun U hU ↦ ih U (hU_bspan U hU).1 (by have := (hU_bspan U hU).2.1; omega)
      exact Nat.le_of_mul_le_mul_left (hsum_aOut.trans (hsum_ih.trans_eq hsum_bOut)) (by omega)

private lemma exists_equiv_mem_span_of_support_le_rankB {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n r : ℕ} (hr : r ≤ n) {a : Fin n → V} {b : Fin r → V}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hsupp : ∀ φ : Module.Dual K V,
      {j : Fin r | φ (b j) ≠ 0}.ncard ≤
        n - Module.finrank K (Submodule.span K (Set.range b)) + 1 →
      {i : Fin n | φ (a i) ≠ 0}.ncard ≤ {j : Fin r | φ (b j) ≠ 0}.ncard) :
    r = n ∧ ∃ σ : Fin n ≃ Fin r, ∀ i, a i ∈ Submodule.span K {b (σ i)} := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl := Nat.eq_zero_of_le_zero hr
    exact ⟨rfl, Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i⟩
  have hAB : Submodule.span K (Set.range a) ≤ Submodule.span K (Set.range b) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; by_contra hiB
    obtain ⟨φ, hφB, hφi⟩ := exists_dual_eq_zero_on_and_ne_zero hiB
    have hφb : {j : Fin r | φ (b j) ≠ 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hj (hφB (b j) (Submodule.subset_span ⟨j, rfl⟩))
    have hcard_a := hsupp φ (by rw [hφb, Set.ncard_empty]; exact Nat.zero_le _)
    rw [hφb, Set.ncard_empty, Nat.le_zero, Set.ncard_eq_zero] at hcard_a
    exact Set.eq_empty_iff_forall_notMem.mp hcard_a i hφi
  have hOut_le : ∀ (k : ℕ) (W : Submodule K V),
      (∃ S : Finset (Fin r), W = Submodule.span K (b '' ↑S)) →
      Module.finrank K (Submodule.span K (Set.range b)) - Module.finrank K W = k →
      (Finset.univ.filter fun i : Fin n ↦ a i ∉ W).card ≤
        (Finset.univ.filter fun j : Fin r ↦ b j ∉ W).card := fun k W hW hk ↦ by
    simpa [ncard_setOf_eq_card_filter] using kruskal_flat_out_le_rankB hr hAB hsupp k W hW hk
  have hbot_ineq := hOut_le _ ⊥ ⟨∅, by simp⟩ rfl
  have haOut_bot : (Finset.univ.filter fun i : Fin n ↦ a i ∉ (⊥ : Submodule K V)).card = n := by
    rw [Finset.filter_eq_self.mpr fun i _ ↦ by rw [Submodule.mem_bot]; exact ha i,
      Finset.card_univ, Fintype.card_fin]
  have hbOut_bot : (Finset.univ.filter fun j : Fin r ↦ b j ∉ (⊥ : Submodule K V)).card = r := by
    rw [Finset.filter_eq_self.mpr fun j _ ↦ by rw [Submodule.mem_bot]; exact hb j,
      Finset.card_univ, Fintype.card_fin]
  have hrn : r = n := by omega
  subst hrn; refine ⟨rfl, ?_⟩
  let L_set : Finset (Submodule K V) := Finset.univ.image fun j : Fin r ↦ Submodule.span K {b j}
  let aIn (L : Submodule K V) : ℕ := (Finset.univ.filter fun i : Fin r ↦ a i ∈ L).card
  let bIn (L : Submodule K V) : ℕ := (Finset.univ.filter fun j : Fin r ↦ b j ∈ L).card
  have hL_dim : ∀ L ∈ L_set, Module.finrank K L = 1 := by
    intro L hL; rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩; exact finrank_span_singleton (hb j)
  have hbIn_le_aIn : ∀ L ∈ L_set, bIn L ≤ aIn L := fun L hL ↦ by
    rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
    have hout := hOut_le _ (Submodule.span K {b j}) ⟨{j}, by simp⟩ rfl
    have ha_p := Finset.card_filter_add_card_filter_not
      (fun i : Fin r ↦ a i ∈ Submodule.span K {b j}) (s := Finset.univ)
    have hb_p := Finset.card_filter_add_card_filter_not
      (fun j' : Fin r ↦ b j' ∈ Submodule.span K {b j}) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at ha_p hb_p
    change bIn (Submodule.span K {b j}) ≤ aIn (Submodule.span K {b j})
    dsimp only [aIn, bIn]; omega
  have hspan_eq_of_mem : ∀ {x : V} {L : Submodule K V}, x ≠ 0 → L ∈ L_set → x ∈ L →
      Submodule.span K {x} = L := fun {x L} hx0 hL hxL ↦ by
    have hdim := hL_dim L hL
    have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
      ((finrank_span_singleton hx0).trans hdim.symm)
  have huniq_L : ∀ {x : V}, x ≠ 0 → (L_set.filter fun L ↦ x ∈ L).card ≤ 1 := fun hx0 ↦ by
    rw [Finset.card_le_one_iff]; intro L₁ L₂ hL₁ hL₂
    exact (hspan_eq_of_mem hx0 (Finset.mem_filter.mp hL₁).1
      (Finset.mem_filter.mp hL₁).2).symm.trans
      (hspan_eq_of_mem hx0 (Finset.mem_filter.mp hL₂).1 (Finset.mem_filter.mp hL₂).2)
  have hsum_bIn : ∑ L ∈ L_set, bIn L = r := by
    have hswap : ∑ L ∈ L_set, bIn L = ∑ j : Fin r, (L_set.filter fun L ↦ b j ∈ L).card := by
      simp only [bIn, Finset.card_filter]; exact Finset.sum_comm
    have h1 : ∀ j : Fin r, (L_set.filter fun L ↦ b j ∈ L).card = 1 := fun j ↦
      le_antisymm (huniq_L (hb j)) (Finset.card_pos.mpr ⟨Submodule.span K {b j},
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
          Submodule.mem_span_singleton_self (b j)⟩⟩)
    simp [hswap, h1]
  have hsum_aIn_le : ∑ L ∈ L_set, aIn L ≤ r := by
    have hswap : ∑ L ∈ L_set, aIn L = ∑ i : Fin r, (L_set.filter fun L ↦ a i ∈ L).card := by
      simp only [aIn, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]; exact (Finset.sum_le_sum fun i _ ↦ huniq_L (ha i)).trans (by simp)
  have hsum_eq : ∑ L ∈ L_set, bIn L = ∑ L ∈ L_set, aIn L :=
    le_antisymm (Finset.sum_le_sum hbIn_le_aIn) (hsum_aIn_le.trans_eq hsum_bIn.symm)
  have ha_in_Lset : ∀ i : Fin r, Submodule.span K {a i} ∈ L_set := fun i ↦ by
    have hswap : ∑ i' : Fin r, (L_set.filter fun L ↦ a i' ∈ L).card = r :=
      (by simp only [aIn, Finset.card_filter]; exact Finset.sum_comm :
        _ = ∑ L ∈ L_set, aIn L).trans (hsum_eq.symm.trans hsum_bIn)
    have hc1 := (Finset.sum_eq_sum_iff_of_le (fun i' _ ↦ huniq_L (ha i'))).mp
      (by simpa using hswap) i (Finset.mem_univ i)
    obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hc1
    rcases Finset.mem_filter.mp (hL ▸ Finset.mem_singleton_self L) with ⟨hL_in, hai_in⟩
    rwa [hspan_eq_of_mem (ha i) hL_in hai_in]
  have hcard_fiber : ∀ L : Submodule K V,
      Fintype.card {i : Fin r // Submodule.span K {a i} = L} =
        Fintype.card {j : Fin r // Submodule.span K {b j} = L} := fun L ↦ by
    by_cases hL : L ∈ L_set
    · have ha_iff : ∀ i : Fin r, Submodule.span K {a i} = L ↔ a i ∈ L := fun i ↦
        ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (ha i) hL⟩
      have hb_iff : ∀ j : Fin r, Submodule.span K {b j} = L ↔ b j ∈ L := fun j ↦
        ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (hb j) hL⟩
      simpa only [aIn, bIn, Fintype.card_subtype, ha_iff, hb_iff] using
        ((Finset.sum_eq_sum_iff_of_le hbIn_le_aIn).mp hsum_eq L hL).symm
    · have : IsEmpty {i : Fin r // Submodule.span K {a i} = L} :=
        ⟨fun ⟨i, hi⟩ ↦ hL (hi ▸ ha_in_Lset i)⟩
      have : IsEmpty {j : Fin r // Submodule.span K {b j} = L} :=
        ⟨fun ⟨j, hj⟩ ↦ hL (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      simp
  let ef (L : Submodule K V) := Fintype.equivOfCardEq (hcard_fiber L)
  exact ⟨Equiv.ofFiberEquiv ef, fun i ↦
    (Equiv.ofFiberEquiv_map ef i).symm ▸ Submodule.mem_span_singleton_self (a i)⟩

private lemma range_mulVecLin_eq_span_cols_local {K m l : Type*} [CommSemiring K] [Fintype l]
    (M : Matrix m l K) :
    LinearMap.range M.mulVecLin = Submodule.span K (Set.range fun r i ↦ M i r) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    have hv : M.mulVecLin v = ∑ r : l, v r • (fun i ↦ M i r) := by
      funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rintro _ ⟨r, rfl⟩
    exact ⟨Pi.single r 1, funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩

private lemma linearIndependent_cols_iff_rank_eq_card {K m l : Type*} [Field K] [Fintype l]
    (M : Matrix m l K) :
    LinearIndependent K (fun r i ↦ M i r) ↔ M.rank = Fintype.card l := by
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank, range_mulVecLin_eq_span_cols_local,
    Set.finrank, eq_comm]

/-- **Kruskal's permutation lemma (`\label{kpl}`).** For complex matrices `B, B' : Matrix m₂ f ℂ`
with nonzero columns of `B`, if every `x : m₂ → ℂ` with
`vecSupportWeight (B'ᴴ *ᵥ x) ≤ Fintype.card f - B'.rank + 1` satisfies
`vecSupportWeight (Bᴴ *ᵥ x) ≤ vecSupportWeight (B'ᴴ *ᵥ x)`, then `B'` is obtained from `B` by a
column permutation `σ` and nonzero column scalings `d`. -/
theorem kruskal_permutation_lemma {m₂ f : Type*} [Fintype m₂] [Fintype f]
    {B B' : Matrix m₂ f ℂ}
    (hB : ∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0)
    (hsupp : ∀ x : m₂ → ℂ,
      vecSupportWeight (B'ᴴ *ᵥ x) ≤ Fintype.card f - B'.rank + 1 →
      vecSupportWeight (Bᴴ *ᵥ x) ≤ vecSupportWeight (B'ᴴ *ᵥ x)) :
    ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
      ∀ i₂ r, B' i₂ r = B i₂ (σ r) * d r := by
  classical
  set n := Fintype.card f
  let J : Finset f := Finset.univ.filter fun s : f ↦ (fun i₂ ↦ B' i₂ s) ≠ 0
  have hJ_le : J.card ≤ n := (Finset.card_le_univ J).trans_eq Finset.card_univ
  let e : Fin n ≃ f := (Fintype.equivFin f).symm
  let e' : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let a : Fin n → (m₂ → ℂ) := fun i i₂ ↦ B i₂ (e i)
  let b : Fin J.card → (m₂ → ℂ) := fun j i₂ ↦ B' i₂ (e' j).1
  have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ hB (e i)
  have hb_ne : ∀ j, b j ≠ 0 := fun j ↦ (Finset.mem_filter.mp (e' j).2).2
  have hspan_b :
      Submodule.span ℂ (Set.range b) = Submodule.span ℂ (Set.range fun s i₂ ↦ B' i₂ s) := by
    refine le_antisymm (Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ⟨(e' j).1, hj⟩)
      (Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ ?_)
    subst hs
    by_cases hs0 : (fun i₂ ↦ B' i₂ s) = 0
    · change (fun i₂ ↦ B' i₂ s) ∈ _; rw [hs0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨e'.symm ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs0⟩⟩,
        by simp [b]⟩
  have hrank_b : Module.finrank ℂ (Submodule.span ℂ (Set.range b)) = B'.rank := by
    rw [hspan_b, ← range_mulVecLin_eq_span_cols_local, Matrix.rank]
  have hsupp_dual : ∀ φ : Module.Dual ℂ (m₂ → ℂ),
      {j : Fin J.card | φ (b j) ≠ 0}.ncard ≤
        n - Module.finrank ℂ (Submodule.span ℂ (Set.range b)) + 1 →
      {i : Fin n | φ (a i) ≠ 0}.ncard ≤ {j : Fin J.card | φ (b j) ≠ 0}.ncard := by
    intro φ hφ
    let x : m₂ → ℂ := fun i₂ ↦ star (φ (Pi.single i₂ 1))
    have hφ_eval : ∀ (M : Matrix m₂ f ℂ) (r : f), φ (fun i₂ ↦ M i₂ r) = star ((Mᴴ *ᵥ x) r) := by
      intro M r
      have hdecomp : (fun i₂ ↦ M i₂ r) = ∑ i₂ : m₂, M i₂ r • Pi.single i₂ (1 : ℂ) := by
        funext i₂; simp [Pi.single_apply]
      rw [hdecomp, map_sum]
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, x]
    have ha_card : {i : Fin n | φ (a i) ≠ 0}.ncard = vecSupportWeight (Bᴴ *ᵥ x) := by
      rw [ncard_setOf_eq_card_filter, vecSupportWeight_eq_card_filter]
      refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro i hi; simpa [a, hφ_eval] using hi
      · intro r hr; exact ⟨e.symm r, by simpa [a, hφ_eval] using hr, e.apply_symm_apply r⟩
    have hb_card : {j : Fin J.card | φ (b j) ≠ 0}.ncard = vecSupportWeight (B'ᴴ *ᵥ x) := by
      rw [ncard_setOf_eq_card_filter, vecSupportWeight_eq_card_filter]
      refine Finset.card_bij (fun j _ ↦ (e' j).1) ?_
        (fun _ _ _ _ h ↦ e'.injective (Subtype.ext h)) ?_
      · intro j hj; simpa [b, hφ_eval] using hj
      · intro s hs
        have hcs : (B'ᴴ *ᵥ x) s ≠ 0 := (Finset.mem_filter.mp hs).2
        have hsJ : s ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ s, fun h0 ↦ hcs (by
          have hk0 : ∀ i₂, B' i₂ s = 0 := fun i₂ ↦ congrFun h0 i₂
          simp [Matrix.mulVec, dotProduct, hk0])⟩
        exact ⟨e'.symm ⟨s, hsJ⟩, by simpa [b, hφ_eval] using hcs, by simp⟩
    rw [ha_card, hb_card]; rw [hb_card, hrank_b] at hφ; exact hsupp x hφ
  obtain ⟨hJ_eq, σ₀, hσ₀⟩ :=
    exists_equiv_mem_span_of_support_le_rankB hJ_le ha_ne hb_ne hsupp_dual
  have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J hJ_eq
  let eJ : J ≃ f := ⟨Subtype.val, fun s ↦ ⟨s, hJ_univ ▸ Finset.mem_univ s⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  let τ : Equiv.Perm f := e.symm.trans (σ₀.trans (e'.trans eJ))
  have hex_mu : ∀ r : f, ∃ μ : ℂ, μ ≠ 0 ∧ (fun i₂ ↦ B i₂ r) = μ • (fun i₂ ↦ B' i₂ (τ r)) := by
    intro r
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (by simpa [a, b, τ, eJ] using hσ₀ (e.symm r))
    exact ⟨μ, fun h0 ↦ hB r (by rw [← hμ, h0, zero_smul]), hμ.symm⟩
  choose μ hμ_ne hμ_eq using hex_mu
  refine ⟨τ.symm, fun s ↦ (μ (τ.symm s))⁻¹, fun s ↦ inv_ne_zero (hμ_ne _), fun i₂ s ↦ ?_⟩
  have hvec := congrArg (fun v : m₂ → ℂ ↦ (μ (τ.symm s))⁻¹ • v) (hμ_eq (τ.symm s))
  rw [inv_smul_smul₀ (hμ_ne (τ.symm s)), Equiv.apply_symm_apply] at hvec
  simpa [mul_comm] using (congrFun hvec i₂).symm

/-- Corollary of `kruskal_permutation_lemma` under `2 ≤ matrixKruskalRank B` (`\label{kpl}`). -/
theorem kruskal_permutation_lemma_of_two_le_kruskalRank {m₂ f : Type*} [Fintype m₂] [Fintype f]
    {B B' : Matrix m₂ f ℂ}
    (hB : 2 ≤ matrixKruskalRank B)
    (hsupp : ∀ x : m₂ → ℂ,
      vecSupportWeight (B'ᴴ *ᵥ x) ≤ Fintype.card f - B'.rank + 1 →
      vecSupportWeight (Bᴴ *ᵥ x) ≤ vecSupportWeight (B'ᴴ *ᵥ x)) :
    ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
      ∀ i₂ r, B' i₂ r = B i₂ (σ r) * d r := by
  have hk_le : matrixKruskalRank B ≤ Fintype.card f := Module.kruskalRank_le_card _
  have : Nonempty f := Fintype.card_pos_iff.mp (by omega)
  exact kruskal_permutation_lemma
    (Module.one_le_kruskalRank_iff.mp (by omega : 1 ≤ matrixKruskalRank B)) hsupp

/-- Matrix-product form of Kruskal's permutation lemma: `B' = B * P * D`. -/
theorem kruskal_permutation_lemma_matrix {m₂ f : Type*} [Fintype m₂] [Fintype f] [DecidableEq f]
    {B B' : Matrix m₂ f ℂ}
    (hB : ∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0)
    (hsupp : ∀ x : m₂ → ℂ,
      vecSupportWeight (B'ᴴ *ᵥ x) ≤ Fintype.card f - B'.rank + 1 →
      vecSupportWeight (Bᴴ *ᵥ x) ≤ vecSupportWeight (B'ᴴ *ᵥ x)) :
    ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
      B' = B * (permMatrix σ).map Complex.ofReal * Matrix.diagonal d := by
  obtain ⟨σ, d, hd, hB'⟩ := kruskal_permutation_lemma hB hsupp
  refine ⟨σ, d, hd, Matrix.ext fun i₂ r ↦ ?_⟩
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hperm : ∑ k : f, B i₂ k * ((permMatrix σ).map Complex.ofReal) k r = B i₂ (σ r) := by
    rw [Finset.sum_eq_single (σ r)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hperm]; exact hB' i₂ r

private lemma exists_leftInverse_matrix_of_rank_eq_card {m l : Type*} [Fintype m] [Fintype l]
    [DecidableEq l] {M : Matrix m l ℂ} (hM : M.rank = Fintype.card l) :
    ∃ L : Matrix l m ℂ, L * M = 1 := by
  classical
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    have hker := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [← Matrix.rank, hM, Module.finrank_fintype_fun_eq_card] at hker
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨Llin, hLlin⟩ :=
    M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' Llin, Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one,
    LinearMap.id_apply, Matrix.toLin'_apply']
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hLlin v

private lemma rank_diagonal_eq_vecSupportWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) : (Matrix.diagonal u).rank = vecSupportWeight u := by
  classical
  let e : ({i : ι // u i ≠ 0} → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun w i ↦ if h : u i = 0 then 0 else w ⟨i, h⟩
      map_add' := fun w₁ w₂ ↦ funext fun i ↦ by by_cases hi : u i = 0 <;> simp [hi]
      map_smul' := fun c w ↦ funext fun i ↦ by by_cases hi : u i = 0 <;> simp [hi] }
  have he_inj : Function.Injective e := fun w₁ w₂ h ↦ funext fun ⟨i, hi⟩ ↦ by
    have h' := congrFun h i; simpa [e, hi] using h'
  have hrange : LinearMap.range (Matrix.diagonal u).mulVecLin = LinearMap.range e := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun i ↦ u i.1 * v i.1, funext fun i ↦ ?_⟩
      by_cases hi : u i = 0 <;> simp [e, hi, Matrix.mulVec_diagonal]
    · rintro _ ⟨w, rfl⟩
      refine ⟨fun i ↦ if h : u i = 0 then 0 else (u i)⁻¹ * w ⟨i, h⟩, funext fun i ↦ ?_⟩
      by_cases hi : u i = 0 <;> simp [e, hi, Matrix.mulVec_diagonal]
  rw [Matrix.rank, hrange, LinearMap.finrank_range_of_inj he_inj,
    Module.finrank_fintype_fun_eq_card, vecSupportWeight_eq_card_filter, Fintype.card_subtype]

private lemma vecSupportWeight_sum_elim_self {f : Type*} [Fintype f] (z : f → ℂ) :
    vecSupportWeight (Sum.elim z z) = 2 * vecSupportWeight z := by
  classical
  rw [vecSupportWeight_eq_card_filter, vecSupportWeight_eq_card_filter]
  let S : Finset f := Finset.univ.filter fun r : f ↦ z r ≠ 0
  have hfilter : (Finset.univ.filter fun s : f ⊕ f ↦ Sum.elim z z s ≠ 0) =
      S.image Sum.inl ∪ S.image Sum.inr := by
    ext s; rcases s with r | r <;> simp [S]
  rw [hfilter, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, two_mul]
  · rw [Finset.disjoint_left]; intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨_, _, h⟩; cases h

private lemma confac_essential_uniqueness_B_core
    {m₁ m₂ m₃ f : Type*} [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f] [DecidableEq f]
    {P₁ P₁' : Matrix m₁ (f ⊕ f) ℂ} {P₃ P₃' : Matrix m₃ (f ⊕ f) ℂ}
    {B₀ B' : Matrix m₂ f ℂ}
    (hB₀ : B₀.rank = Fintype.card f)
    (hP₁ : P₁.rank = Fintype.card (f ⊕ f))
    (hP₃ : P₃.rank = Fintype.card (f ⊕ f))
    (hEq : complexCPD3 P₁' (B' * confacPhi f) P₃' = complexCPD3 P₁ (B₀ * confacPhi f) P₃) :
    ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
      ∀ i₂ r, B' i₂ r = B₀ i₂ (σ r) * d r := by
  classical
  let _ : Fintype m₁ := Fintype.ofFinite m₁
  let _ : Fintype m₂ := Fintype.ofFinite m₂
  let _ : Fintype m₃ := Fintype.ofFinite m₃
  obtain ⟨L₁, hL₁⟩ := exists_leftInverse_matrix_of_rank_eq_card hP₁
  obtain ⟨L₃, hL₃⟩ := exists_leftInverse_matrix_of_rank_eq_card hP₃
  let R : Matrix (f ⊕ f) (f ⊕ f) ℂ := L₁ * P₁'
  let S : Matrix (f ⊕ f) (f ⊕ f) ℂ := L₃ * P₃'
  have hB₀_ne : ∀ r : f, (fun i₂ ↦ B₀ i₂ r) ≠ 0 :=
    ((linearIndependent_cols_iff_rank_eq_card B₀).mpr hB₀).ne_zero
  refine kruskal_permutation_lemma hB₀_ne fun x _ ↦ ?_
  let y : m₂ → ℂ := fun i₂ ↦ star (x i₂)
  let z : f → ℂ := B₀ᵀ *ᵥ y
  let z' : f → ℂ := B'ᵀ *ᵥ y
  have hcontract : P₁' * Matrix.diagonal (Sum.elim z' z') * P₃'ᵀ =
      P₁ * Matrix.diagonal (Sum.elim z z) * P₃ᵀ := by
    ext i₁ i₃
    have hside : ∀ (Q₁ : Matrix m₁ (f ⊕ f) ℂ) (Q₃ : Matrix m₃ (f ⊕ f) ℂ) (M : Matrix m₂ f ℂ),
        (Q₁ * Matrix.diagonal (Sum.elim (Mᵀ *ᵥ y) (Mᵀ *ᵥ y)) * Q₃ᵀ) i₁ i₃ =
          ∑ i₂ : m₂, y i₂ * complexCPD3 Q₁ (M * confacPhi f) Q₃ i₁ i₂ i₃ := fun Q₁ Q₃ M ↦ by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, complexCPD3_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hMs : Sum.elim (Mᵀ *ᵥ y) (Mᵀ *ᵥ y) s = ∑ i₂ : m₂, y i₂ * (M * confacPhi f) i₂ s := by
        rcases s with r | r <;> simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hMs, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    rw [hside P₁' P₃' B', hside P₁ P₃ B₀]
    exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [hEq]
  have hdiag : R * Matrix.diagonal (Sum.elim z' z') * Sᵀ = Matrix.diagonal (Sum.elim z z) := by
    have hmul := congrArg (fun M : Matrix m₁ m₃ ℂ ↦ L₁ * M * L₃ᵀ) hcontract
    have hP₃L₃ : P₃ᵀ * L₃ᵀ = 1 := by rw [← Matrix.transpose_mul, hL₃, Matrix.transpose_one]
    calc R * Matrix.diagonal (Sum.elim z' z') * Sᵀ
        = L₁ * (P₁' * Matrix.diagonal (Sum.elim z' z') * P₃'ᵀ) * L₃ᵀ := by
            simp only [R, S, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L₁ * (P₁ * Matrix.diagonal (Sum.elim z z) * P₃ᵀ) * L₃ᵀ := hmul
      _ = (L₁ * P₁) * Matrix.diagonal (Sum.elim z z) * (P₃ᵀ * L₃ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (Sum.elim z z) := by rw [hL₁, hP₃L₃, Matrix.one_mul, Matrix.mul_one]
  have hrank_le : (Matrix.diagonal (Sum.elim z z)).rank ≤ (Matrix.diagonal (Sum.elim z' z')).rank :=
    hdiag ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [rank_diagonal_eq_vecSupportWeight, rank_diagonal_eq_vecSupportWeight,
    vecSupportWeight_sum_elim_self, vecSupportWeight_sum_elim_self] at hrank_le
  have hz_eq : ∀ (M : Matrix m₂ f ℂ), vecSupportWeight (Mᴴ *ᵥ x) = vecSupportWeight (Mᵀ *ᵥ y) := by
    intro M
    rw [vecSupportWeight_eq_card_filter, vecSupportWeight_eq_card_filter]
    refine congrArg Finset.card (Finset.filter_congr fun r _ ↦ ?_)
    have hstar : (Mᴴ *ᵥ x) r = star ((Mᵀ *ᵥ y) r) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        star_sum, star_mul', star_star, y]
    rw [hstar, star_ne_zero]
  rw [hz_eq B₀, hz_eq B']
  dsimp only [z, z'] at hrank_le
  omega

private lemma rank_map_ofReal_eq_card_of_rank_eq_card {m₂ f : Type*} [Fintype f]
    {B : Matrix m₂ f ℝ} (hB : B.rank = Fintype.card f) :
    (B.map Complex.ofReal).rank = Fintype.card f := by
  rw [← linearIndependent_cols_iff_rank_eq_card] at hB ⊢
  have hU := (linearIndepOn_map_ofReal_iff B Set.univ).mpr (linearIndepOn_univ_iff.mpr hB)
  exact linearIndepOn_univ_iff.mp hU

private lemma rank_map_star_eq_card_of_rank_eq_card {m l : Type*} [Fintype l]
    {M : Matrix m l ℂ} (hM : M.rank = Fintype.card l) :
    (M.map star).rank = Fintype.card l := by
  rw [← linearIndependent_cols_iff_rank_eq_card, Fintype.linearIndependent_iff] at hM ⊢
  intro g hg r
  have h0 : ∑ j : l, star (g j) • (fun i ↦ M i j) = 0 := funext fun i ↦ by
    have hi := congrArg star (congrFun hg i)
    simpa [Finset.sum_apply, star_sum] using hi
  exact star_eq_zero.mp (hM (fun j ↦ star (g j)) h0 r)

private lemma real_scalings_of_complex_scalings {m₂ f : Type*} [Fintype f]
    {B B' : Matrix m₂ f ℝ} {σ : Equiv.Perm f} {d : f → ℂ}
    (hB : B.rank = Fintype.card f) (hd : ∀ r, d r ≠ 0)
    (hEq : ∀ i₂ r, (B' i₂ r : ℂ) = (B i₂ (σ r) : ℂ) * d r) :
    ∃ β : f → ℝ, (∀ r, β r ≠ 0) ∧ ∀ i₂ r, B' i₂ r = B i₂ (σ r) * β r := by
  have hB₀ : ∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0 :=
    ((linearIndependent_cols_iff_rank_eq_card B).mpr hB).ne_zero
  refine ⟨fun r ↦ (d r).re, fun r h0 ↦ hd r ?_, fun i₂ r ↦ by
    simpa using congrArg Complex.re (hEq i₂ r)⟩
  obtain ⟨i₂₀, hi₂₀⟩ : ∃ i₂, B i₂ (σ r) ≠ 0 := Function.ne_iff.mp (hB₀ (σ r))
  have him := congrArg Complex.im (hEq i₂₀ r)
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at him
  exact Complex.ext h0 ((mul_eq_zero.mp him.symm).resolve_left hi₂₀)

/-- Proposition `\label{prop1}` for `T₁`: if `B`, `U = confacU A`, and `W = confacW C` have full
column rank, then `B` is essentially unique in `T₁ = ⟦U Ψ, B Φ, conj(W) I_{2F}⟧`. -/
theorem prop1_essential_uniqueness_B_T1
    {m₁ m₂ m₃ f : Type*} [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f] [DecidableEq f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hB : B.rank = Fintype.card f)
    (hU : (confacU A).rank = Fintype.card (f ⊕ f))
    (hW : (confacW C).rank = Fintype.card (f ⊕ f))
    (U' : Matrix m₁ (f ⊕ f) ℂ) (B' : Matrix m₂ f ℂ) (W' : Matrix m₃ (f ⊕ f) ℂ)
    (hEq : quatTensor3CD1 (qcpd A B C) =
      complexCPD3 (U' * confacPsi f) (B' * confacPhi f)
        (W'.map star * (1 : Matrix (f ⊕ f) (f ⊕ f) ℂ))) :
    ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
      ∀ i₂ r, B' i₂ r = (B i₂ (σ r) : ℂ) * d r := by
  have hUPsi : (confacU A * confacPsi f).rank = Fintype.card (f ⊕ f) := by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    have hmul : (confacU A * confacPsi f) * confacOmega f = confacU A := by
      rw [Matrix.mul_assoc, confacPsi_mul_confacOmega, Matrix.mul_one]
    calc Fintype.card (f ⊕ f) = (confacU A).rank := hU.symm
      _ = ((confacU A * confacPsi f) * confacOmega f).rank := by rw [hmul]
      _ ≤ (confacU A * confacPsi f).rank := Matrix.rank_mul_le_left _ _
  have hEq' : complexCPD3 (U' * confacPsi f) (B' * confacPhi f) (W'.map star) =
      complexCPD3 (confacU A * confacPsi f) (B.map Complex.ofReal * confacPhi f)
        ((confacW C).map star) := by
    have h1 := quatTensor3CD1_qcpd_eq_confac A B C
    rw [Matrix.mul_one] at hEq h1; exact hEq.symm.trans h1
  exact confac_essential_uniqueness_B_core
    (rank_map_ofReal_eq_card_of_rank_eq_card hB) hUPsi
    (rank_map_star_eq_card_of_rank_eq_card hW) hEq'

/-- Real-factor specialization of Proposition `\label{prop1}` for `T₁`. -/
theorem prop1_essential_uniqueness_B_T1_real
    {m₁ m₂ m₃ f : Type*} [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f] [DecidableEq f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hB : B.rank = Fintype.card f)
    (hU : (confacU A).rank = Fintype.card (f ⊕ f))
    (hW : (confacW C).rank = Fintype.card (f ⊕ f))
    (U' : Matrix m₁ (f ⊕ f) ℂ) (B' : Matrix m₂ f ℝ) (W' : Matrix m₃ (f ⊕ f) ℂ)
    (hEq : quatTensor3CD1 (qcpd A B C) =
      complexCPD3 (U' * confacPsi f) (B'.map Complex.ofReal * confacPhi f)
        (W'.map star * (1 : Matrix (f ⊕ f) (f ⊕ f) ℂ))) :
    ∃ (σ : Equiv.Perm f) (β : f → ℝ), (∀ r, β r ≠ 0) ∧
      ∀ i₂ r, B' i₂ r = B i₂ (σ r) * β r := by
  obtain ⟨σ, d, hd, hBd⟩ :=
    prop1_essential_uniqueness_B_T1 hB hU hW U' (B'.map Complex.ofReal) W' hEq
  obtain ⟨β, hβ, hBβ⟩ := real_scalings_of_complex_scalings hB hd hBd
  exact ⟨σ, β, hβ, hBβ⟩

/-- Proposition `\label{prop1}` for `T₂` (`main.tex:983`): if `B`, `U = confacU A`, and
`W = confacW C` have full column rank, then `B` is essentially unique in `T₂ = ⟦U, B Φ, W⟧`. -/
theorem prop1_essential_uniqueness_B_T2
    {m₁ m₂ m₃ f : Type*} [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f] [DecidableEq f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hB : B.rank = Fintype.card f)
    (hU : (confacU A).rank = Fintype.card (f ⊕ f))
    (hW : (confacW C).rank = Fintype.card (f ⊕ f))
    (U' : Matrix m₁ (f ⊕ f) ℂ) (B' : Matrix m₂ f ℂ) (W' : Matrix m₃ (f ⊕ f) ℂ)
    (hEq : quatTensor3CD2 (qcpd A B C) = complexCPD3 U' (B' * confacPhi f) W') :
    ∃ (σ : Equiv.Perm f) (d : f → ℂ), (∀ r, d r ≠ 0) ∧
      ∀ i₂ r, B' i₂ r = (B i₂ (σ r) : ℂ) * d r := by
  have hEq' : complexCPD3 U' (B' * confacPhi f) W' =
      complexCPD3 (confacU A) (B.map Complex.ofReal * confacPhi f) (confacW C) := by
    have h2 := quatTensor3CD2_qcpd_eq_confac A B C
    rw [Matrix.mul_one, Matrix.mul_one] at h2; exact hEq.symm.trans h2
  exact confac_essential_uniqueness_B_core
    (rank_map_ofReal_eq_card_of_rank_eq_card hB) hU hW hEq'

/-- Real-factor specialization of Proposition `\label{prop1}` for `T₂`. -/
theorem prop1_essential_uniqueness_B_T2_real
    {m₁ m₂ m₃ f : Type*} [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f] [DecidableEq f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hB : B.rank = Fintype.card f)
    (hU : (confacU A).rank = Fintype.card (f ⊕ f))
    (hW : (confacW C).rank = Fintype.card (f ⊕ f))
    (U' : Matrix m₁ (f ⊕ f) ℂ) (B' : Matrix m₂ f ℝ) (W' : Matrix m₃ (f ⊕ f) ℂ)
    (hEq : quatTensor3CD2 (qcpd A B C) =
      complexCPD3 U' (B'.map Complex.ofReal * confacPhi f) W') :
    ∃ (σ : Equiv.Perm f) (β : f → ℝ), (∀ r, β r ≠ 0) ∧
      ∀ i₂ r, B' i₂ r = B i₂ (σ r) * β r := by
  obtain ⟨σ, d, hd, hBd⟩ :=
    prop1_essential_uniqueness_B_T2 hB hU hW U' (B'.map Complex.ofReal) W' hEq
  obtain ⟨β, hβ, hBβ⟩ := real_scalings_of_complex_scalings hB hd hBd
  exact ⟨σ, β, hβ, hBβ⟩

end KruskalPermutationAndCONFAC

/-! ### 6. Non-vacuity intended-domain witness -/

section Witness

private def witnessA : Matrix (Fin 4) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i r ↦ match i, r with
    | 0, 0 => ⟨0, 1, 0, 0⟩
    | 1, 0 => ⟨0, 0, 1, 0⟩
    | 2, 1 => ⟨1, 1, 0, 0⟩
    | 3, 1 => ⟨0, 0, 0, 1⟩
    | _, _ => 0

private def witnessC : Matrix (Fin 4) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i r ↦ match i, r with
    | 0, 0 => ⟨0, 0, 1, 0⟩
    | 1, 0 => ⟨0, 1, 0, 0⟩
    | 2, 1 => ⟨0, 0, 0, 1⟩
    | 3, 1 => ⟨1, 1, 0, 0⟩
    | _, _ => 0

private lemma rank_eq_card_of_diag_support {m l : Type*} [Fintype l]
    (M : Matrix m l ℂ) (row : l → m)
    (hdiag : ∀ j : l, M (row j) j ≠ 0)
    (hoff : ∀ j j' : l, j' ≠ j → M (row j) j' = 0) :
    M.rank = Fintype.card l := by
  rw [← linearIndependent_cols_iff_rank_eq_card, Fintype.linearIndependent_iff]
  intro g hg j
  have hj := congrFun hg (row j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [hoff j j' hne])
    (fun h ↦ (h (Finset.mem_univ j)).elim)] at hj
  exact (mul_eq_zero.mp hj).resolve_right (hdiag j)

private lemma rightKruskalRank_witnessA : rightKruskalRank witnessA = 2 := by
  change rightKruskalRank witnessA = Fintype.card (Fin 2)
  rw [rightKruskalRank_def, Module.kruskalRank_eq_card_iff_linearIndependent,
    Fintype.linearIndependent_iff]
  intro g hg r; fin_cases r
  · have h0 := congrFun hg 0
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, witnessA,
      Matrix.of_apply, MulOpposite.smul_eq_mul_unop, zero_mul, add_zero] at h0
    exact MulOpposite.unop_injective ((mul_eq_zero.mp h0).resolve_left fun h ↦ by
      have hi := congrArg QuaternionAlgebra.imI h; norm_num at hi)
  · have h3 := congrFun hg 3
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, witnessA,
      Matrix.of_apply, MulOpposite.smul_eq_mul_unop, zero_mul, zero_add] at h3
    exact MulOpposite.unop_injective ((mul_eq_zero.mp h3).resolve_left fun h ↦ by
      have hk := congrArg QuaternionAlgebra.imK h; norm_num at hk)

private lemma leftKruskalRank_witnessC : leftKruskalRank witnessC = 2 := by
  change leftKruskalRank witnessC = Fintype.card (Fin 2)
  rw [leftKruskalRank_def, Module.kruskalRank_eq_card_iff_linearIndependent,
    Fintype.linearIndependent_iff]
  intro g hg r; fin_cases r
  · have h0 := congrFun hg 0
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, witnessC,
      Matrix.of_apply, smul_eq_mul, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right fun h ↦ by
      have hj := congrArg QuaternionAlgebra.imJ h; norm_num at hj
  · have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, witnessC,
      Matrix.of_apply, smul_eq_mul, mul_zero, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_right fun h ↦ by
      have hk := congrArg QuaternionAlgebra.imK h; norm_num at hk

private lemma matrixKruskalRank_one_fin2 :
    matrixKruskalRank (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  change Module.kruskalRank ℝ (fun j i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) =
    Fintype.card (Fin 2)
  rw [Module.kruskalRank_eq_card_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg r
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply] using congrFun hg r

private lemma rank_confacU_witnessA : (confacU witnessA).rank = 4 := by
  let row : Fin 2 ⊕ Fin 2 → Fin 4
    | Sum.inl 0 => 0 | Sum.inr 0 => 1 | Sum.inl 1 => 2 | Sum.inr 1 => 3
  refine (rank_eq_card_of_diag_support (confacU witnessA) row ?_ ?_).trans (by decide)
  · rintro (r | r) <;> fin_cases r <;> intro h
    · have hi := congrArg Complex.im h; simp [row, witnessA] at hi
    · have hr := congrArg Complex.re h; simp [row, witnessA] at hr
    · have hr := congrArg Complex.re h; simp [row, witnessA] at hr
    · have hi := congrArg Complex.im h; simp [row, witnessA] at hi
  · rintro (r | r) (r' | r') hne <;> fin_cases r <;> fin_cases r' <;>
      first | exact (hne rfl).elim | simp [row, witnessA, Complex.ext_iff]

private lemma rank_confacW_witnessC : (confacW witnessC).rank = 4 := by
  let row : Fin 2 ⊕ Fin 2 → Fin 4
    | Sum.inl 0 => 0 | Sum.inr 0 => 1 | Sum.inl 1 => 2 | Sum.inr 1 => 3
  refine (rank_eq_card_of_diag_support (confacW witnessC) row ?_ ?_).trans (by decide)
  · rintro (r | r) <;> fin_cases r <;> intro h
    · have hr := congrArg Complex.re h; simp [row, witnessC] at hr
    · have hi := congrArg Complex.im h; simp [row, witnessC] at hi
    · have hi := congrArg Complex.im h; simp [row, witnessC] at hi
    · have hr := congrArg Complex.re h; simp [row, witnessC] at hr
  · rintro (r | r) (r' | r') hne <;> fin_cases r <;> fin_cases r' <;>
      first | exact (hne rfl).elim | simp [row, witnessC, Complex.ext_iff]

/-- Intended-domain non-vacuity witness: there exists a genuinely non-real, non-commuting
`4 × 2 × 4` rank-`2` quaternion tensor jointly satisfying `\label{thm:uniquenessQCPD_kruskal}`
(`IsEssentiallyUniqueQCPD`) and `\label{prop1}` (full column rank `B`, `confacU A`, and
`confacW C`). -/
theorem exists_nonreal_qcpd_uniqueness_and_confac_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℍ[ℝ]) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 4) (Fin 2) ℍ[ℝ]),
      A 0 0 * C 0 0 ≠ C 0 0 * A 0 0 ∧
      (qcpd A B C 0 0 0).im ≠ 0 ∧
      rightRank A = 2 ∧ leftRank C = 2 ∧
      rightKruskalRank A = 2 ∧ matrixKruskalRank B = 2 ∧ leftKruskalRank C = 2 ∧
      B.rank = 2 ∧ (confacU A).rank = 4 ∧ (confacW C).rank = 4 ∧
      IsEssentiallyUniqueQCPD A B C := by
  refine ⟨witnessA, 1, witnessC, ?_, ?_,
    (rightRank_eq_card_iff_rightKruskalRank_eq_card witnessA).mpr rightKruskalRank_witnessA,
    (leftRank_eq_card_iff_leftKruskalRank_eq_card witnessC).mpr leftKruskalRank_witnessC,
    rightKruskalRank_witnessA, matrixKruskalRank_one_fin2, leftKruskalRank_witnessC,
    by rw [Matrix.rank_one, Fintype.card_fin], rank_confacU_witnessA, rank_confacW_witnessC,
    isEssentiallyUniqueQCPD_of_kruskal (by
      rw [rightKruskalRank_witnessA, matrixKruskalRank_one_fin2, leftKruskalRank_witnessC]; simp)⟩
  · intro h; have hk := congrArg QuaternionAlgebra.imK h; norm_num [witnessA, witnessC] at hk
  · intro h; have hk := congrArg QuaternionAlgebra.imK h
    simp [qcpd_apply, Fin.sum_univ_two, witnessA, witnessC] at hk

end Witness

end Papers.arxiv_2412_05409

end
