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
public import Papers.arxiv_2412_05409.QuaternionTensor

/-!
# Quaternion Canonical Polyadic Decomposition and Equivalent Complex Models

Formalization of Sections 4.1–4.2 ("Definition" and "Equivalent models" for the Quaternion
Canonical Polyadic Decomposition) of J. Flamant, X. Luciani, S. Miron, and Y. Zniyed,
*"Multilinear Analysis of Quaternion Arrays: Theory and Computation"* (`arXiv:2412.05409`).

## Main declarations

* **Q-CPD and rank**: `qcpd`, `diagCore3`, `qcpd_eq_tucker_diagCore3`, `HasQCPDRankAtMost`,
  `qcpdRank`, `exists_hasQCPDRankAtMost`, `qcpdRank_le_iff`, `col_ne_zero_of_qcpdRank_eq`.
* **Trivial ambiguities and polar interpretation**: `permMatrix`, `qcpd_perm`,
  `scaling_diag_eq_one_iff`, `qcpd_scaling`, `scaling_polar_iff`, `scaling_polar_pos_iff`,
  `scaling_polar_neg_axis_iff`, `exists_scaling_ambiguity_arg_counterexample`,
  `scaling_diag_polar_iff`.
* **Q-CPD unfoldings and slices**: `unfold1_qcpd`, `unfold2_qcpd`, `unfold3_qcpd`,
  `horizSlice_qcpd`, `latSlice_qcpd`, `frontSlice_qcpd`.
* **Complex adjoint rank-`(2, 2, 1)` representation**: `complexAdjTensor`,
  `complexAdjTensor_qcpd_eq_mul`, `complexAdjTensor_qcpd_eq_btdSlice`,
  `eq_qcpd_iff_complexAdjTensor_eq_btdSlice`, `exists_qcpd_iff_exists_structuredBTD`,
  `directAdjColBlock_mul_reverseAdjColBlock_transpose`, `structured_block_ambiguity_iff`.
* **Coupled CONFAC model**: `IsConstraintMatrix`, `ComplexTensor3`, `complexCPD3`,
  `HasCONFACDecomp`, `quatTensor3CD1`, `quatTensor3CD2`, `confacU`, `confacW`, `confacPsi`,
  `confacPhi`, `confacOmega`, `isConstraintMatrix_confacPsi`, `isConstraintMatrix_confacPhi`,
  `isConstraintMatrix_one`, `isConstraintMatrix_confacOmega`, `quatTensor3CD1_qcpd_eq_confac`,
  `quatTensor3CD2_qcpd_eq_confac`, `unfold2C`, `unfold2C_quatTensor3CD1_qcpd`,
  `unfold2C_quatTensor3CD2_qcpd`, `hasCONFACDecomp_quatTensor3CD1_qcpd`,
  `hasCONFACDecomp_quatTensor3CD2_qcpd`.

## Source correspondence

* `main.tex` (`\label{sec:quaternionCPD}`):
  - `\label{sub:defQuaternionCPD}`, `\label{eq:CPDformat_elementwise}`: `qcpd`,
    `qcpd_eq_tucker_diagCore3`, `HasQCPDRankAtMost`, `qcpdRank`, `qcpd_perm`, `qcpd_scaling`.
  - Section 4.1 Proposition 4.2 (Interpretation of scaling ambiguities): `scaling_polar_iff`,
    `scaling_polar_pos_iff`, `scaling_polar_neg_axis_iff`, `scaling_diag_polar_iff`, and
    sharpness witness `exists_scaling_ambiguity_arg_counterexample`.
  - `\label{eq:unfold1}`–`\label{eq:unfold3}`,
    `\label{eq:horizontalSliceQCPD}`–`\label{eq:frontalSliceQCPD}`: `unfold1_qcpd`,
    `unfold2_qcpd`, `unfold3_qcpd`, `horizSlice_qcpd`, `latSlice_qcpd`, `frontSlice_qcpd`.
  - `\label{subsub:complexAdjointRep_quatCPD}`, `\label{eq:latSlicesAugmentedTensor}`,
    `\label{eq:LL1_equivalentQCPD}`, `\label{prop:equivalenceLL1_quaternionCPD}`:
    `complexAdjTensor`, `complexAdjTensor_qcpd_eq_mul`, `complexAdjTensor_qcpd_eq_btdSlice`,
    `eq_qcpd_iff_complexAdjTensor_eq_btdSlice`, `exists_qcpd_iff_exists_structuredBTD`,
    `structured_block_ambiguity_iff`.
  - `\label{subsub:secCONFAC}`, `\label{confac1}`, `\label{theoconfacc}`, `\label{cconfac1}`,
    `\label{cconfac2}`, `\label{eqT0}`, `\label{eqT1}`: `IsConstraintMatrix`, `complexCPD3`,
    `HasCONFACDecomp`, `quatTensor3CD1`, `quatTensor3CD2`, `confacU`, `confacW`, `confacPsi`,
    `confacPhi`, `confacOmega`, `isConstraintMatrix_confacPsi`, `isConstraintMatrix_confacPhi`,
    `isConstraintMatrix_one`, `quatTensor3CD1_qcpd_eq_confac`, `quatTensor3CD2_qcpd_eq_confac`,
    `unfold2C_quatTensor3CD1_qcpd`, `unfold2C_quatTensor3CD2_qcpd`,
    `hasCONFACDecomp_quatTensor3CD1_qcpd`, `hasCONFACDecomp_quatTensor3CD2_qcpd`.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2412_05409

/-! ### 1. Definition of Q-CPD, tensor rank, and trivial ambiguities -/

section QCPDDef

variable {m₁ m₂ m₃ f : Type*}

private lemma quat_coe_comm (r : ℝ) (q : ℍ[ℝ]) : (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) := by
  ext <;> simp [mul_comm]

/-- Quaternion Canonical Polyadic Decomposition `⟦A, B, C⟧` of a third-order quaternion tensor,
defined entrywise by `T_{i₁, i₂, i₃} = ∑ r, A_{i₁, r} * B_{i₂, r} * C_{i₃, r}`. -/
def qcpd [Fintype f] (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    QuatTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ ∑ r : f, A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r

theorem qcpd_def [Fintype f] (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    qcpd A B C = fun i₁ i₂ i₃ ↦ ∑ r : f, A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r := by rfl

@[simp] theorem qcpd_apply [Fintype f] (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ)
    (C : Matrix m₃ f ℍ[ℝ]) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    qcpd A B C i₁ i₂ i₃ = ∑ r : f, A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r := by rfl

/-- Superdiagonal identity core tensor of size `f × f × f`. -/
def diagCore3 (f : Type*) [DecidableEq f] : QuatTensor3 f f f :=
  fun r₁ r₂ r₃ ↦ if r₁ = r₂ ∧ r₂ = r₃ then 1 else 0

theorem diagCore3_def (f : Type*) [DecidableEq f] :
    diagCore3 f = fun r₁ r₂ r₃ ↦ if r₁ = r₂ ∧ r₂ = r₃ then 1 else 0 := by rfl

@[simp] theorem diagCore3_apply (f : Type*) [DecidableEq f] (r₁ r₂ r₃ : f) :
    diagCore3 f r₁ r₂ r₃ = if r₁ = r₂ ∧ r₂ = r₃ then 1 else 0 := by rfl

/-- A Q-CPD is the special case of the third-order Tucker format with superdiagonal core. -/
theorem qcpd_eq_tucker_diagCore3 [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    qcpd A B C = tucker (diagCore3 f) A B C := by
  funext i₁ i₂ i₃
  rw [qcpd_apply, tucker_apply]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single r₁]
    · simp
    · intro r₃ _ hr₃; simp [hr₃.symm]
    · intro h; exact absurd (Finset.mem_univ r₁) h
  · intro r₂ _ hr₂
    refine Finset.sum_eq_zero fun r₃ _ ↦ ?_
    simp [hr₂.symm]
  · intro h; exact absurd (Finset.mem_univ r₁) h

/-- Predicate asserting that `T` admits a Q-CPD with `r` rank-1 terms. -/
def HasQCPDRankAtMost (r : ℕ) (T : QuatTensor3 m₁ m₂ m₃) : Prop :=
  ∃ (A : Matrix m₁ (Fin r) ℍ[ℝ]) (B : Matrix m₂ (Fin r) ℝ) (C : Matrix m₃ (Fin r) ℍ[ℝ]),
    T = qcpd A B C

theorem hasQCPDRankAtMost_iff (r : ℕ) (T : QuatTensor3 m₁ m₂ m₃) :
    HasQCPDRankAtMost r T ↔
      ∃ (A : Matrix m₁ (Fin r) ℍ[ℝ]) (B : Matrix m₂ (Fin r) ℝ) (C : Matrix m₃ (Fin r) ℍ[ℝ]),
        T = qcpd A B C := by rfl

/-- Unambiguous Q-CPD rank of a third-order quaternion tensor `T`: the smallest `r` such that
`T` admits a rank-`r` Q-CPD. -/
noncomputable def qcpdRank (T : QuatTensor3 m₁ m₂ m₃) : ℕ :=
  sInf {r : ℕ | HasQCPDRankAtMost r T}

theorem qcpdRank_def (T : QuatTensor3 m₁ m₂ m₃) :
    qcpdRank T = sInf {r : ℕ | HasQCPDRankAtMost r T} := by rfl

/-- Any Q-CPD of length `r₁` pads by zero columns to a Q-CPD of length `r₂ ≥ r₁`. -/
theorem hasQCPDRankAtMost_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : QuatTensor3 m₁ m₂ m₃}
    (hT : HasQCPDRankAtMost r₁ T) : HasQCPDRankAtMost r₂ T := by
  rcases hT with ⟨A, B, C, rfl⟩
  let A' : Matrix m₁ (Fin r₂) ℍ[ℝ] := Matrix.of fun i₁ j ↦
    if h : j.1 < r₁ then A i₁ ⟨j.1, h⟩ else 0
  let B' : Matrix m₂ (Fin r₂) ℝ := Matrix.of fun i₂ j ↦
    if h : j.1 < r₁ then B i₂ ⟨j.1, h⟩ else 0
  let C' : Matrix m₃ (Fin r₂) ℍ[ℝ] := Matrix.of fun i₃ j ↦
    if h : j.1 < r₁ then C i₃ ⟨j.1, h⟩ else 0
  refine ⟨A', B', C', funext fun i₁ ↦ funext fun i₂ ↦ funext fun i₃ ↦ ?_⟩
  simp only [qcpd_apply]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [A', B', C', j.isLt]
  · intro j _ hj
    have hge : ¬ j.1 < r₁ := by
      intro hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [A', hge]

/-- Every finite third-order quaternion tensor admits a finite-rank Q-CPD (of rank at most
`card m₁ * card m₂ * card m₃`). -/
theorem exists_hasQCPDRankAtMost [Finite m₁] [Finite m₂] [Finite m₃]
    (T : QuatTensor3 m₁ m₂ m₃) :
    ∃ r : ℕ, HasQCPDRankAtMost r T := by
  classical
  let _ : Fintype m₁ := Fintype.ofFinite m₁
  let _ : Fintype m₂ := Fintype.ofFinite m₂
  let _ : Fintype m₃ := Fintype.ofFinite m₃
  let e : (m₁ × m₂ × m₃) ≃ Fin (Fintype.card (m₁ × m₂ × m₃)) := Fintype.equivFin _
  refine ⟨Fintype.card (m₁ × m₂ × m₃),
    Matrix.of (fun i₁ k ↦ if i₁ = (e.symm k).1 then T i₁ (e.symm k).2.1 (e.symm k).2.2 else 0),
    Matrix.of (fun i₂ k ↦ if i₂ = (e.symm k).2.1 then 1 else 0),
    Matrix.of (fun i₃ k ↦ if i₃ = (e.symm k).2.2 then 1 else 0),
    funext fun i₁ ↦ funext fun i₂ ↦ funext fun i₃ ↦ ?_⟩
  simp only [qcpd_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e (i₁, i₂, i₃))]
  · simp
  · intro k _ hk
    have hne : e.symm k ≠ (i₁, i₂, i₃) := fun h ↦ hk (by rw [← h, e.apply_symm_apply])
    by_cases h1 : i₁ = (e.symm k).1
    · by_cases h2 : i₂ = (e.symm k).2.1
      · have h3 : i₃ ≠ (e.symm k).2.2 := fun h3 ↦
          hne (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
        simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `qcpdRank T ≤ r` iff `T` admits a Q-CPD of length `r`. -/
theorem qcpdRank_le_iff [Finite m₁] [Finite m₂] [Finite m₃]
    {T : QuatTensor3 m₁ m₂ m₃} {r : ℕ} :
    qcpdRank T ≤ r ↔ HasQCPDRankAtMost r T := by
  constructor
  · intro hle
    have hne : ({k : ℕ | HasQCPDRankAtMost k T}).Nonempty := exists_hasQCPDRankAtMost T
    have hmem : HasQCPDRankAtMost (qcpdRank T) T := Nat.sInf_mem hne
    exact hasQCPDRankAtMost_mono hle hmem
  · exact fun h ↦ Nat.sInf_le h

/-- A tensor has Q-CPD rank `0` iff it is identically zero. -/
theorem qcpdRank_eq_zero_iff [Finite m₁] [Finite m₂] [Finite m₃]
    {T : QuatTensor3 m₁ m₂ m₃} :
    qcpdRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, qcpdRank_le_iff, hasQCPDRankAtMost_iff]
  constructor
  · rintro ⟨A, B, C, rfl⟩; funext i₁ i₂ i₃; simp
  · rintro rfl
    exact ⟨Matrix.of fun _ j ↦ Fin.elim0 j, Matrix.of fun _ j ↦ Fin.elim0 j,
      Matrix.of fun _ j ↦ Fin.elim0 j, funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp⟩

/-- Reindexing a Q-CPD along a bijection of the factor index type preserves `qcpd`. -/
theorem qcpd_reindex [Fintype f] {f' : Type*} [Fintype f'] (e : f' ≃ f)
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    qcpd (A.submatrix id e) (B.submatrix id e) (C.submatrix id e) = qcpd A B C := by
  funext i₁ i₂ i₃
  simp only [qcpd_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp fun r ↦ A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r

/-- In a minimal-rank Q-CPD (`qcpdRank (qcpd A B C) = card f`), every column of `A`, `B`, and `C`
is nonzero. -/
theorem col_ne_zero_of_qcpdRank_eq [Finite m₁] [Finite m₂] [Finite m₃] [Fintype f]
    {A : Matrix m₁ f ℍ[ℝ]} {B : Matrix m₂ f ℝ} {C : Matrix m₃ f ℍ[ℝ]}
    (hmin : qcpdRank (qcpd A B C) = Fintype.card f) :
    (∀ r : f, (fun i₁ ↦ A i₁ r) ≠ 0) ∧
    (∀ r : f, (fun i₂ ↦ B i₂ r) ≠ 0) ∧
    (∀ r : f, (fun i₃ ↦ C i₃ r) ≠ 0) := by
  classical
  have hzero_term : ∀ r₀ : f,
      (∀ i₁ i₂ i₃, A i₁ r₀ * (B i₂ r₀ : ℍ[ℝ]) * C i₃ r₀ = 0) → False := by
    intro r₀ h0
    let e : {r : f // r ≠ r₀} ≃ Fin (Fintype.card {r : f // r ≠ r₀}) := Fintype.equivFin _
    have hcard : Fintype.card {r : f // r ≠ r₀} + 1 = Fintype.card f := by
      have h1 : Fintype.card {r : f // r ≠ r₀} = Fintype.card f - 1 := by
        simp [Fintype.card_subtype_compl]
      have hpos : 0 < Fintype.card f := Fintype.card_pos_iff.mpr ⟨r₀⟩
      omega
    have hlt : HasQCPDRankAtMost (Fintype.card {r : f // r ≠ r₀}) (qcpd A B C) := by
      refine ⟨Matrix.of fun i₁ k ↦ A i₁ (e.symm k).1,
        Matrix.of fun i₂ k ↦ B i₂ (e.symm k).1,
        Matrix.of fun i₃ k ↦ C i₃ (e.symm k).1,
        funext fun i₁ ↦ funext fun i₂ ↦ funext fun i₃ ↦ ?_⟩
      simp only [qcpd_apply, Matrix.of_apply]
      rw [e.symm.sum_comp fun s : {r : f // r ≠ r₀} ↦ A i₁ s.1 * (B i₂ s.1 : ℍ[ℝ]) * C i₃ s.1]
      rw [← Finset.sum_subtype (Finset.univ.erase r₀) (p := (· ≠ r₀)) (fun r ↦ by simp)
        (fun r ↦ A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), h0 i₁ i₂ i₃, zero_add]
    have hle := qcpdRank_le_iff.mpr hlt
    omega
  refine ⟨fun r hA ↦ hzero_term r fun i₁ i₂ i₃ ↦ by simp [congrFun hA i₁],
    fun r hB ↦ hzero_term r fun i₁ i₂ i₃ ↦ by simp [congrFun hB i₂],
    fun r hC ↦ hzero_term r fun i₁ i₂ i₃ ↦ by simp [congrFun hC i₃]⟩

/-- Real permutation matrix `Π_σ` with `(Π_σ)_{i, j} = 1` iff `i = σ j`, so right multiplication
by `Π_σ` permutes columns via `j ↦ σ j`. -/
def permMatrix {f : Type*} [DecidableEq f] (σ : Equiv.Perm f) : Matrix f f ℝ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

theorem permMatrix_def [DecidableEq f] (σ : Equiv.Perm f) :
    permMatrix σ = Matrix.of fun i j ↦ if i = σ j then 1 else 0 := by rfl

@[simp] theorem permMatrix_apply [DecidableEq f] (σ : Equiv.Perm f) (i j : f) :
    permMatrix σ i j = if i = σ j then 1 else 0 := by rfl

@[simp] theorem mul_permMatrix_apply [Fintype f] [DecidableEq f]
    (B : Matrix m₂ f ℝ) (σ : Equiv.Perm f) (i₂ : m₂) (j : f) :
    (B * permMatrix σ) i₂ j = B i₂ (σ j) := by
  simp [Matrix.mul_apply]

@[simp] theorem mul_permMatrix_quat_apply [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (σ : Equiv.Perm f) (i₁ : m₁) (j : f) :
    (A * (permMatrix σ).map Quaternion.coe) i₁ j = A i₁ (σ j) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem reverseMul_permMatrix_quat_apply [Fintype f] [DecidableEq f]
    (C : Matrix m₃ f ℍ[ℝ]) (σ : Equiv.Perm f) (i₃ : m₃) (j : f) :
    reverseMul C ((permMatrix σ).map Quaternion.coe) i₃ j = C i₃ (σ j) := by
  simp only [reverseMul_apply, Matrix.map_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Joint column permutation ambiguity of the Q-CPD:
`⟦A Π, B Π, C Π⟧ = ⟦A, B, C⟧`. -/
theorem qcpd_perm [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) (σ : Equiv.Perm f) :
    qcpd (A * (permMatrix σ).map Quaternion.coe) (B * permMatrix σ)
      (reverseMul C ((permMatrix σ).map Quaternion.coe)) = qcpd A B C := by
  funext i₁ i₂ i₃
  simp only [qcpd_apply, mul_permMatrix_quat_apply, mul_permMatrix_apply,
    reverseMul_permMatrix_quat_apply]
  exact Equiv.sum_comp σ fun r ↦ A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r

/-- The diagonal scaling matrix condition `(Λ_A ·_D Λ_C) Λ_B = I` holds iff
`α r * β r * γ r = 1` for every `r`. -/
theorem scaling_diag_eq_one_iff [Fintype f] [DecidableEq f]
    (α γ : f → ℍ[ℝ]) (β : f → ℝ) :
    (Matrix.diagonal α * Matrix.diagonal γ) * (Matrix.diagonal β).map Quaternion.coe = 1 ↔
      ∀ r : f, α r * (β r : ℍ[ℝ]) * γ r = 1 := by
  have hmap : (Matrix.diagonal β).map Quaternion.coe = Matrix.diagonal (fun r ↦ (β r : ℍ[ℝ])) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j <;> simp [h]
  rw [hmap, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  constructor
  · intro h r
    have hr := congr_fun₂ h r r
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hr
    rw [mul_assoc, quat_coe_comm (β r) (γ r), ← mul_assoc]
    exact hr
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [mul_assoc, (quat_coe_comm (β i) (γ i)).symm, ← mul_assoc]
      exact h i
    · simp [hij]

/-- Diagonal scaling ambiguity of the Q-CPD: if `(Λ_A ·_D Λ_C) Λ_B = I`, then
`⟦A ·_D Λ_A, B Λ_B, C ·_R Λ_C⟧ = ⟦A, B, C⟧`. -/
theorem qcpd_scaling [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (α γ : f → ℍ[ℝ]) (β : f → ℝ)
    (hscale : (Matrix.diagonal α * Matrix.diagonal γ) *
      (Matrix.diagonal β).map Quaternion.coe = 1) :
    qcpd (A * Matrix.diagonal α) (B * Matrix.diagonal β) (reverseMul C (Matrix.diagonal γ)) =
      qcpd A B C := by
  have hpt := (scaling_diag_eq_one_iff α γ β).mp hscale
  funext i₁ i₂ i₃
  simp only [qcpd_apply, Matrix.mul_diagonal, reverseMul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrev : ∑ j : f, Matrix.diagonal γ j r * C i₃ j = γ r * C i₃ r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hrev, Quaternion.coe_mul]
  calc A i₁ r * α r * ((B i₂ r : ℍ[ℝ]) * (β r : ℍ[ℝ])) * (γ r * C i₃ r)
      = A i₁ r * (α r * (B i₂ r : ℍ[ℝ])) * ((β r : ℍ[ℝ]) * γ r) * C i₃ r := by
          simp only [mul_assoc]
    _ = A i₁ r * ((B i₂ r : ℍ[ℝ]) * α r) * ((β r : ℍ[ℝ]) * γ r) * C i₃ r := by
        rw [(quat_coe_comm (B i₂ r) (α r)).symm]
    _ = A i₁ r * (B i₂ r : ℍ[ℝ]) * (α r * (β r : ℍ[ℝ]) * γ r) * C i₃ r := by simp only [mul_assoc]
    _ = A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r := by rw [hpt r, mul_one]

/-! ### 2. Polar interpretation of scaling ambiguities and sharpness counterexample -/

/-- Exact polar characterization of `α * β * γ = 1` for `α, γ : ℍ[ℝ]` and `β : ℝ`:
moduli multiply to `1` and `exp(arg α) = (β / |β|) • exp(-arg γ)`. -/
theorem scaling_polar_iff (α γ : ℍ[ℝ]) (β : ℝ) :
    α * (β : ℍ[ℝ]) * γ = 1 ↔
      ‖α‖ * |β| * ‖γ‖ = 1 ∧ quatExp (quatArg α) = (β / |β|) • quatExp (-quatArg γ) := by
  constructor
  · intro h
    have hnorm : ‖α‖ * |β| * ‖γ‖ = 1 := by
      have hn := congrArg norm h
      simpa [norm_mul, Quaternion.norm_coe, Real.norm_eq_abs] using hn
    have hβ0 : |β| ≠ 0 := fun hz ↦ by simp [hz] at hnorm
    refine ⟨hnorm, ?_⟩
    have hβ_eq : (β : ℍ[ℝ]) = (|β| * (β / |β|)) • (1 : ℍ[ℝ]) := by
      rw [mul_div_cancel₀ _ hβ0]; ext <;> simp
    have hprod : (β / |β|) • (quatExp (quatArg α) * quatExp (quatArg γ)) = 1 := by
      have h1 := h
      conv_lhs at h1 =>
        rw [polar_eq_norm_smul_quatExp_quatArg α, polar_eq_norm_smul_quatExp_quatArg γ, hβ_eq]
      simp only [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul] at h1
      have hcoeff : ‖γ‖ * (|β| * (β / |β|) * ‖α‖) = (‖α‖ * |β| * ‖γ‖) * (β / |β|) := by ring
      rw [hcoeff, hnorm, one_mul] at h1
      exact h1
    have hsign_sq : (β / |β|) * (β / |β|) = 1 := by
      rw [← mul_div_mul_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 (abs_ne_zero.mp hβ0))]
    have h2 := congrArg (fun x ↦ (β / |β|) • (x * quatExp (-quatArg γ))) hprod
    simp only [smul_mul_assoc, smul_smul, hsign_sq, one_smul, mul_assoc,
      quatExp_mul_quatExp_neg_of_pure (quatArg_re γ), mul_one, one_mul] at h2
    exact h2
  · rintro ⟨hnorm, hexp⟩
    have hβ0 : |β| ≠ 0 := fun hz ↦ by simp [hz] at hnorm
    have hsign_sq : (β / |β|) * (β / |β|) = 1 := by
      rw [← mul_div_mul_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 (abs_ne_zero.mp hβ0))]
    have hβ_eq : (β : ℍ[ℝ]) = (|β| * (β / |β|)) • (1 : ℍ[ℝ]) := by
      rw [mul_div_cancel₀ _ hβ0]; ext <;> simp
    conv_lhs =>
      rw [polar_eq_norm_smul_quatExp_quatArg α, polar_eq_norm_smul_quatExp_quatArg γ, hβ_eq]
    rw [hexp]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    have hcoeff : ‖γ‖ * (|β| * (β / |β|) * (‖α‖ * (β / |β|))) =
        (‖α‖ * |β| * ‖γ‖) * ((β / |β|) * (β / |β|)) := by ring
    rw [hcoeff, hnorm, hsign_sq, mul_one, one_smul,
      quatExp_neg_mul_quatExp_of_pure (quatArg_re γ)]

/-- Diagonal-matrix form of the exact polar characterization of Q-CPD scaling ambiguities. -/
theorem scaling_diag_polar_iff [Fintype f] [DecidableEq f]
    (α γ : f → ℍ[ℝ]) (β : f → ℝ) :
    (Matrix.diagonal α * Matrix.diagonal γ) * (Matrix.diagonal β).map Quaternion.coe = 1 ↔
      ∀ r : f, ‖α r‖ * |β r| * ‖γ r‖ = 1 ∧
        quatExp (quatArg (α r)) = (β r / |β r|) • quatExp (-quatArg (γ r)) := by
  rw [scaling_diag_eq_one_iff]
  exact forall_congr' fun r ↦ scaling_polar_iff (α r) (γ r) (β r)

/-- For `β > 0` and `γ` outside the negative real axis, the scaling condition holds iff
`‖α‖ * |β| * ‖γ‖ = 1` and `arg α = -arg γ`. -/
theorem scaling_polar_pos_iff (α γ : ℍ[ℝ]) {β : ℝ} (hβ : 0 < β)
    (hγ : γ.im ≠ 0 ∨ 0 ≤ γ.re) :
    α * (β : ℍ[ℝ]) * γ = 1 ↔ ‖α‖ * |β| * ‖γ‖ = 1 ∧ quatArg α = -quatArg γ := by
  rw [scaling_polar_iff, abs_of_pos hβ, div_self hβ.ne', one_smul]
  refine and_congr_right fun _ ↦ ?_
  have hγlt : ‖-quatArg γ‖ < Real.pi := by
    rw [norm_neg]; exact norm_quatArg_lt_pi_of_not_neg_real hγ
  have hγre : (-quatArg γ).re = 0 := by simp
  constructor
  · intro hexp
    have hαlt : ‖quatArg α‖ < Real.pi := by
      refine lt_of_le_of_ne (norm_quatArg_le_pi α) fun hpi ↦ ?_
      have hneg1 : quatExp (quatArg α) = -1 :=
        (quatExp_eq_neg_one_iff_of_norm_le_pi (quatArg_re α) hpi.le).mpr hpi
      rw [hneg1] at hexp
      linarith [(quatExp_eq_neg_one_iff_of_norm_le_pi hγre hγlt.le).mp hexp.symm]
    exact (quatExp_eq_quatExp_iff_of_norm_lt_pi (quatArg_re α) hγre hαlt hγlt).mp hexp
  · intro harg; rw [harg]

/-- Principal-branch argument relation for `β < 0` and non-real `γ` (`γ.im ≠ 0`),
corresponding to Proposition 4.2 of `arXiv:2412.05409v2`:
writing `θ = ‖arg γ‖ ∈ (0, π)` and unit axis `μ = θ⁻¹ • arg γ`, the scaling condition
`α * β * γ = 1` holds iff `‖α‖ * |β| * ‖γ‖ = 1` and `arg α = (π - θ) • μ`. -/
theorem scaling_polar_neg_axis_iff (α γ : ℍ[ℝ]) {β : ℝ} (hβ : β < 0) (hγ : γ.im ≠ 0) :
    α * (β : ℍ[ℝ]) * γ = 1 ↔
      ‖α‖ * |β| * ‖γ‖ = 1 ∧
        quatArg α = (Real.pi - ‖quatArg γ‖) • (‖quatArg γ‖⁻¹ • quatArg γ) := by
  rw [scaling_polar_iff]
  have hsign : β / |β| = -1 := by rw [abs_of_neg hβ, div_neg_self hβ.ne]
  rw [hsign, neg_one_smul]
  refine and_congr_right fun _ ↦ ?_
  set θ : ℝ := ‖quatArg γ‖ with hθ_def
  have hθ_lt : θ < Real.pi := norm_quatArg_lt_pi_of_not_neg_real (Or.inl hγ)
  have hθ_pos : 0 < θ := by
    refine norm_pos_iff.mpr fun hz ↦ ?_
    have hexp1 : quatExp (quatArg γ) = 1 := by rw [hz, quatExp_zero]
    have hγ_real : γ = (‖γ‖ : ℍ[ℝ]) := by
      conv_lhs => rw [polar_eq_norm_smul_quatExp_quatArg γ, hexp1, ← Quaternion.coe_mul_eq_smul,
        mul_one]
    exact hγ (by rw [hγ_real]; exact Quaternion.im_coe ‖γ‖)
  set p : ℍ[ℝ] := (Real.pi - θ) • (θ⁻¹ • quatArg γ)
  have hp_re : p.re = 0 := by simp [p]
  have hp_norm : ‖p‖ = Real.pi - θ := by
    simp only [p, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hθ_lt),
      abs_of_pos (inv_pos.mpr hθ_pos)]
    rw [← hθ_def, inv_mul_cancel₀ hθ_pos.ne', mul_one]
  have hp_lt : ‖p‖ < Real.pi := by linarith
  have hexp_p : quatExp p = -quatExp (-quatArg γ) := by
    rw [quatExp_of_re_eq_zero hp_re, quatExp_of_re_eq_zero (by simp : (-quatArg γ).re = 0),
      hp_norm, norm_neg, ← hθ_def]
    have hne1 : Real.pi - θ ≠ 0 := (sub_pos.mpr hθ_lt).ne'
    have hne2 : θ ≠ 0 := hθ_pos.ne'
    simp only [hne1, hne2, ↓reduceIte, Real.cos_pi_sub, Real.sin_pi_sub, p, smul_smul, smul_neg,
      neg_add, neg_neg]
    have hc : Real.sin θ / (Real.pi - θ) * ((Real.pi - θ) * θ⁻¹) = Real.sin θ / θ := by
      field_simp [hne1, hne2]
    rw [hc]
    simp [Quaternion.coe_neg]
  rw [← hexp_p]
  constructor
  · intro hexp
    have hαlt : ‖quatArg α‖ < Real.pi := by
      refine lt_of_le_of_ne (norm_quatArg_le_pi α) fun hpi ↦ ?_
      have hneg1 : quatExp (quatArg α) = -1 :=
        (quatExp_eq_neg_one_iff_of_norm_le_pi (quatArg_re α) hpi.le).mpr hpi
      rw [hneg1] at hexp
      linarith [(quatExp_eq_neg_one_iff_of_norm_le_pi hp_re hp_lt.le).mp hexp.symm]
    exact (quatExp_eq_quatExp_iff_of_norm_lt_pi (quatArg_re α) hp_re hαlt hp_lt).mp hexp
  · intro harg; rw [harg]

/-- Sharpness witness for the `β < 0` phase shift in Section 4.1 Proposition 4.2
(`arXiv:2412.05409v2`):
for `α = (-1/2, 1/2, 0, 0)`, `β = -1`, `γ = (1, 1, 0, 0)`, we have `α * β * γ = 1` with both `α`
and `γ` strictly inside the unique principal branch (`‖quatArg‖ < π`), yet
`quatExp (quatArg α) ≠ quatExp (-(β / |β|) • quatArg γ)` (confirming the necessity of the `π`
phase shift `φ_α + φ_γ = π` rather than `arg α = -(β / |β|) • arg γ`). -/
theorem exists_scaling_ambiguity_arg_counterexample :
    ∃ (α γ : ℍ[ℝ]) (β : ℝ),
      β < 0 ∧ α.im ≠ 0 ∧ γ.im ≠ 0 ∧
      α * (β : ℍ[ℝ]) * γ = 1 ∧
      ‖α‖ * |β| * ‖γ‖ = 1 ∧
      quatExp (quatArg α) ≠ quatExp (-(β / |β|) • quatArg γ) ∧
      quatArg α ≠ -(β / |β|) • quatArg γ := by
  let α : ℍ[ℝ] := ⟨-1 / 2, 1 / 2, 0, 0⟩
  let γ : ℍ[ℝ] := ⟨1, 1, 0, 0⟩
  let β : ℝ := -1
  have hβ : β < 0 := by norm_num [β]
  have hα_im : α.im ≠ 0 := by
    intro h; have hi := congrArg QuaternionAlgebra.imI h; norm_num [α] at hi
  have hγ_im : γ.im ≠ 0 := by
    intro h; have hi := congrArg QuaternionAlgebra.imI h; norm_num [γ] at hi
  have hprod : α * (β : ℍ[ℝ]) * γ = 1 := by ext <;> norm_num [α, β, γ]
  have hnorm : ‖α‖ * |β| * ‖γ‖ = 1 := (scaling_polar_iff α γ β).mp hprod |>.1
  have hα_ne : α ≠ 0 := fun h ↦ hα_im (by simp [h])
  have hγ_ne : γ ≠ 0 := fun h ↦ hγ_im (by simp [h])
  have hsign : -(β / |β|) = 1 := by norm_num [β]
  have hexp_ne : quatExp (quatArg α) ≠ quatExp (-(β / |β|) • quatArg γ) := by
    rw [hsign, one_smul, quatExp_quatArg_eq_inv_norm_smul hα_ne,
      quatExp_quatArg_eq_inv_norm_smul hγ_ne]
    intro heq
    have hre := congrArg QuaternionAlgebra.re heq
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul] at hre
    have hα_pos : 0 < ‖α‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hα_ne)
    have hγ_pos : 0 < ‖γ‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hγ_ne)
    have hα_re : α.re = -1 / 2 := rfl
    have hγ_re : γ.re = 1 := rfl
    rw [hα_re, hγ_re] at hre
    nlinarith
  exact ⟨α, γ, β, hβ, hα_im, hγ_im, hprod, hnorm, hexp_ne, fun h ↦ hexp_ne (congrArg quatExp h)⟩

/-! ### 3. Unfoldings and slices of the Q-CPD -/

/-- Mode-1 unfolding of a Q-CPD: `T_{(1)} = A ·_D (C ⊙ B)ᵀ`. -/
theorem unfold1_qcpd [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold1 (qcpd A B C) = directMul A (khatriRao C (B.map Quaternion.coe))ᵀ := by
  refine Matrix.ext fun i₁ ⟨i₃, i₂⟩ ↦ ?_
  simp only [unfold1_apply, qcpd_apply, directMul_apply, Matrix.transpose_apply, khatriRao_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(quat_coe_comm (B i₂ r) (C i₃ r)).symm, mul_assoc]

/-- Mode-2 unfolding of a Q-CPD: `T_{(2)} = B (C ⊙_R A)ᵀ`. -/
theorem unfold2_qcpd [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold2 (qcpd A B C) = directMul (B.map Quaternion.coe) (reverseKhatriRao C A)ᵀ := by
  refine Matrix.ext fun i₂ ⟨i₃, i₁⟩ ↦ ?_
  simp only [unfold2_apply, qcpd_apply, directMul_apply, Matrix.transpose_apply,
    reverseKhatriRao_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, (quat_coe_comm (B i₂ r) (A i₁ r)).symm]

/-- Mode-3 unfolding of a Q-CPD: `T_{(3)} = C ·_R (B ⊙ A)ᵀ`. -/
theorem unfold3_qcpd [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold3 (qcpd A B C) = reverseMul C (khatriRao (B.map Quaternion.coe) A)ᵀ := by
  refine Matrix.ext fun i₃ ⟨i₂, i₁⟩ ↦ ?_
  simp only [unfold3_apply, qcpd_apply, reverseMul_apply, Matrix.transpose_apply, khatriRao_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [quat_coe_comm (B i₂ r) (A i₁ r)]

/-- Horizontal slice of a Q-CPD: `T_{i₁::} = B (D_A^{(i₁)} ·_D Cᵀ)`. -/
theorem horizSlice_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) (i₁ : m₁) :
    horizSlice (qcpd A B C) i₁ =
      directMul (B.map Quaternion.coe) (directMul (Matrix.diagonal (A i₁)) Cᵀ) := by
  refine Matrix.ext fun i₂ i₃ ↦ ?_
  simp only [horizSlice_apply, qcpd_apply, directMul_apply, Matrix.map_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp only [Matrix.diagonal_apply_eq]
    rw [← mul_assoc, quat_coe_comm (B i₂ r) (A i₁ r)]
  · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Lateral slice of a Q-CPD: `T_{:i₂:} = (A D_B^{(i₂)}) ·_D Cᵀ`. -/
theorem latSlice_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) (i₂ : m₂) :
    latSlice (qcpd A B C) i₂ =
      directMul (directMul A ((Matrix.diagonal (B i₂)).map Quaternion.coe)) Cᵀ := by
  have hmap : (Matrix.diagonal (B i₂)).map Quaternion.coe =
      Matrix.diagonal (fun r ↦ (B i₂ r : ℍ[ℝ])) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j <;> simp [h]
  refine Matrix.ext fun i₁ i₃ ↦ ?_
  simp only [latSlice_apply, qcpd_apply, directMul_apply, hmap, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Frontal slice of a Q-CPD: `T_{::i₃} = (A ·_D D_C^{(i₃)}) Bᵀ`. -/
theorem frontSlice_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) (i₃ : m₃) :
    frontSlice (qcpd A B C) i₃ =
      directMul (directMul A (Matrix.diagonal (C i₃))) (B.map Quaternion.coe)ᵀ := by
  refine Matrix.ext fun i₁ i₂ ↦ ?_
  simp only [frontSlice_apply, qcpd_apply, directMul_apply, Matrix.transpose_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp only [Matrix.diagonal_apply_eq]
    rw [mul_assoc, quat_coe_comm (B i₂ r) (C i₃ r), ← mul_assoc]
  · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj]
  · intro h; exact absurd (Finset.mem_univ r) h

end QCPDDef

/-! ### 4. Equivalent model I: Complex adjoint rank-`(2, 2, 1)` representation -/

section ComplexAdjointModel

variable {m₁ m₂ m₃ f : Type*}

/-- Complex adjoint tensor `T_ℂ` of a third-order quaternion tensor `T`, whose `i₂`-th lateral
slice is the direct complex adjoint `χ_D(T_{:i₂:}) ∈ ℂ^{(m₁ ⊕ m₁) × (m₃ ⊕ m₃)}`. -/
def complexAdjTensor (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) : Matrix (m₁ ⊕ m₁) (m₃ ⊕ m₃) ℂ :=
  directAdj (latSlice T i₂)

theorem complexAdjTensor_def (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) :
    complexAdjTensor T i₂ = directAdj (latSlice T i₂) := by rfl

@[simp] theorem complexAdjTensor_apply (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) :
    complexAdjTensor T i₂ = directAdj (latSlice T i₂) := by rfl

@[simp] theorem complexAdjTensor_inj {T₁ T₂ : QuatTensor3 m₁ m₂ m₃} :
    complexAdjTensor T₁ = complexAdjTensor T₂ ↔ T₁ = T₂ := by
  refine ⟨fun h ↦ funext fun i₁ ↦ funext fun i₂ ↦ funext fun i₃ ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hlat : latSlice T₁ i₂ = latSlice T₂ i₂ := directAdj_injective (congrFun h i₂)
  exact congr_fun₂ hlat i₁ i₃

/-- Direct complex adjoint of the `i₂`-th lateral slice of a Q-CPD factors as
`χ_D(A) χ_D(D_B^{(i₂)}) χ_D(Cᵀ)`. -/
theorem complexAdjTensor_qcpd_eq_mul [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) (i₂ : m₂) :
    complexAdjTensor (qcpd A B C) i₂ =
      directAdj A * directAdj ((Matrix.diagonal (B i₂)).map Quaternion.coe) * directAdj Cᵀ := by
  rw [complexAdjTensor_apply, latSlice_qcpd, directMul_def, directMul_def, directAdj_directMul,
    directAdj_directMul]

/-- Rank-2 block outer product identity: `χ_D(a) χ_R(c)ᵀ = χ_D(a cᵀ)` for quaternion columns. -/
theorem directAdjColBlock_mul_reverseAdjColBlock_transpose
    (A : Matrix m₁ f ℍ[ℝ]) (C : Matrix m₃ f ℍ[ℝ]) (r : f) :
    directAdjColBlock A r * (reverseAdjColBlock C r)ᵀ =
      directAdj (Matrix.of fun i₁ i₃ ↦ A i₁ r * C i₃ r) := by
  ext p q
  rcases p with i₁ | i₁ <;> rcases q with i₃ | i₃ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, directAdjColBlock_apply,
      reverseAdjColBlock_apply, Matrix.transpose_apply, directAdjCol_apply, reverseAdjCol_apply,
      colAdjEquiv_symm_zero, colAdjEquiv_symm_one, directAdj_inl_inl, directAdj_inl_inr,
      directAdj_inr_inl, directAdj_inr_inr, reverseAdj_inl_inl, reverseAdj_inl_inr,
      reverseAdj_inr_inl, reverseAdj_inr_inr, Matrix.of_apply, Quaternion.cFst_mul,
      Quaternion.cSnd_mul, star_sub, star_add, star_mul, star_star] <;> ring

/-- The complex adjoint tensor of `qcpd A B C` has exact rank-`(2, 2, 1)` block term slices
`Matrix.btdSlice (directAdjColBlock A) (reverseAdjColBlock C) (B.map Complex.ofReal)`. -/
theorem complexAdjTensor_qcpd_eq_btdSlice [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) (i₂ : m₂) :
    complexAdjTensor (qcpd A B C) i₂ =
      Matrix.btdSlice (directAdjColBlock A) (reverseAdjColBlock C) (B.map Complex.ofReal) i₂ := by
  rw [Matrix.btdSlice_def]
  simp_rw [directAdjColBlock_mul_reverseAdjColBlock_transpose]
  refine Matrix.ext fun p q ↦ ?_
  rw [complexAdjTensor_apply, Matrix.sum_apply]
  have hlat : latSlice (qcpd A B C) i₂ =
      ∑ r : f, B i₂ r • (Matrix.of fun i₁ i₃ ↦ A i₁ r * C i₃ r) := by
    refine Matrix.ext fun i₁ i₃ ↦ ?_
    simp only [latSlice_apply, qcpd_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, quat_coe_comm (B i₂ r) (A i₁ r)]
  rw [hlat]
  have hlin : directAdj (∑ r : f, B i₂ r • Matrix.of fun i₁ i₃ ↦ A i₁ r * C i₃ r) =
      ∑ r : f, (B i₂ r : ℂ) • directAdj (Matrix.of fun i₁ i₃ ↦ A i₁ r * C i₃ r) := by
    rw [directAdj_def, ← Matrix.quatToComplexLinearMap_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [LinearMap.map_smul, Matrix.quatToComplexLinearMap_apply, ← directAdj_def]
    refine Matrix.ext fun a b ↦ ?_
    simp [Complex.real_smul]
  rw [hlin, Matrix.sum_apply]
  simp

/-- Equivalence between Q-CPD and the structured rank-`(2, 2, 1)` complex adjoint decomposition:
`T = qcpd A B C` iff `complexAdjTensor T` has the corresponding structured `btdSlice`s. -/
theorem eq_qcpd_iff_complexAdjTensor_eq_btdSlice [Fintype f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    T = qcpd A B C ↔
      ∀ i₂ : m₂, complexAdjTensor T i₂ =
        Matrix.btdSlice (directAdjColBlock A) (reverseAdjColBlock C) (B.map Complex.ofReal) i₂ := by
  constructor
  · rintro rfl i₂; exact complexAdjTensor_qcpd_eq_btdSlice A B C i₂
  · intro h
    rw [← complexAdjTensor_inj]
    funext i₂
    rw [h i₂, complexAdjTensor_qcpd_eq_btdSlice]

/-- Existential form of the equivalence between rank-`f` Q-CPD and structured rank-`(2, 2, 1)`
complex adjoint decomposition. -/
theorem exists_qcpd_iff_exists_structuredBTD [Fintype f] (T : QuatTensor3 m₁ m₂ m₃) :
    (∃ (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]), T = qcpd A B C) ↔
      ∃ (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]),
        ∀ i₂ : m₂, complexAdjTensor T i₂ =
          Matrix.btdSlice (directAdjColBlock A) (reverseAdjColBlock C)
            (B.map Complex.ofReal) i₂ := by
  simp_rw [eq_qcpd_iff_complexAdjTensor_eq_btdSlice]

/-- Constrained ambiguity characterization for structured rank-`(2, 2, 1)` quaternion adjoint
blocks (Section 4.2.1 Remark): for nonzero columns `a_r` and `c_r` and nonzero real scalar `d`,
the scaled block outer-product equality holds iff `a'_s = a_r * rA` and `c'_s = rC * c_r` with
`rA * rC * d = 1`. -/
theorem structured_block_ambiguity_iff
    {A A' : Matrix m₁ f ℍ[ℝ]} {C C' : Matrix m₃ f ℍ[ℝ]} {r s : f} {d : ℝ} (hd : d ≠ 0)
    (ha : (fun i₁ ↦ A i₁ r) ≠ 0) (hc : (fun i₃ ↦ C i₃ r) ≠ 0) :
    directAdjColBlock A' s * (reverseAdjColBlock C' s)ᵀ =
        ((d⁻¹ : ℝ) : ℂ) • (directAdjColBlock A r * (reverseAdjColBlock C r)ᵀ) ↔
      ∃ rA rC : ℍ[ℝ], rA * rC * (d : ℍ[ℝ]) = 1 ∧
        (∀ i₁ : m₁, A' i₁ s = A i₁ r * rA) ∧ (∀ i₃ : m₃, C' i₃ s = rC * C i₃ r) := by
  rw [directAdjColBlock_mul_reverseAdjColBlock_transpose,
    directAdjColBlock_mul_reverseAdjColBlock_transpose]
  have hsmul : ((d⁻¹ : ℝ) : ℂ) • directAdj (Matrix.of fun i₁ i₃ ↦ A i₁ r * C i₃ r) =
      directAdj (d⁻¹ • Matrix.of fun i₁ i₃ ↦ A i₁ r * C i₃ r) := by
    rw [directAdj_def, directAdj_def, Matrix.quatToComplex_smul]
    refine Matrix.ext fun a b ↦ ?_
    simp [Complex.real_smul]
  rw [hsmul, directAdj_inj]
  have hd_inv_ne : ((d⁻¹ : ℝ) : ℍ[ℝ]) ≠ 0 := by
    intro h0
    have hre := congrArg QuaternionAlgebra.re h0
    simp only [QuaternionAlgebra.re_zero] at hre
    exact inv_ne_zero hd hre
  constructor
  · intro heq
    have hentry : ∀ i₁ i₃, A' i₁ s * C' i₃ s = ((d⁻¹ : ℝ) : ℍ[ℝ]) * (A i₁ r * C i₃ r) := by
      intro i₁ i₃
      have h := congr_fun₂ heq i₁ i₃
      simpa only [Matrix.of_apply, Matrix.smul_apply, ← Quaternion.coe_mul_eq_smul] using h
    obtain ⟨i₁₀, hi₁₀⟩ : ∃ i₁, A i₁ r ≠ 0 := Function.ne_iff.mp ha
    obtain ⟨i₃₀, hi₃₀⟩ : ∃ i₃, C i₃ r ≠ 0 := Function.ne_iff.mp hc
    have hne : A' i₁₀ s * C' i₃₀ s ≠ 0 := by
      rw [hentry i₁₀ i₃₀]
      exact mul_ne_zero hd_inv_ne (mul_ne_zero hi₁₀ hi₃₀)
    have hA'0 : A' i₁₀ s ≠ 0 := left_ne_zero_of_mul hne
    have hC'0 : C' i₃₀ s ≠ 0 := right_ne_zero_of_mul hne
    let rA : ℍ[ℝ] := (A i₁₀ r)⁻¹ * A' i₁₀ s
    let rC : ℍ[ℝ] := C' i₃₀ s * (C i₃₀ r)⁻¹
    have hprod : rA * rC = ((d⁻¹ : ℝ) : ℍ[ℝ]) := by
      calc rA * rC
          = (A i₁₀ r)⁻¹ * (A' i₁₀ s * C' i₃₀ s) * (C i₃₀ r)⁻¹ := by simp only [rA, rC, mul_assoc]
        _ = (A i₁₀ r)⁻¹ * (((d⁻¹ : ℝ) : ℍ[ℝ]) * (A i₁₀ r * C i₃₀ r)) * (C i₃₀ r)⁻¹ := by
            rw [hentry i₁₀ i₃₀]
        _ = ((d⁻¹ : ℝ) : ℍ[ℝ]) * ((A i₁₀ r)⁻¹ * A i₁₀ r) * (C i₃₀ r * (C i₃₀ r)⁻¹) := by
            rw [← mul_assoc (A i₁₀ r)⁻¹, (quat_coe_comm d⁻¹ (A i₁₀ r)⁻¹).symm]
            simp only [mul_assoc]
        _ = ((d⁻¹ : ℝ) : ℍ[ℝ]) := by
            rw [inv_mul_cancel₀ hi₁₀, mul_inv_cancel₀ hi₃₀, mul_one, mul_one]
    have hscale : rA * rC * (d : ℍ[ℝ]) = 1 := by
      rw [hprod, ← Quaternion.coe_mul, inv_mul_cancel₀ hd, Quaternion.coe_one]
    have hrC_ne : rC ≠ 0 := mul_ne_zero hC'0 (inv_ne_zero hi₃₀)
    have hrA_ne : rA ≠ 0 := mul_ne_zero (inv_ne_zero hi₁₀) hA'0
    refine ⟨rA, rC, hscale, fun i₁ ↦ ?_, fun i₃ ↦ ?_⟩
    · have h1 := hentry i₁ i₃₀
      have h2 : A' i₁ s = ((d⁻¹ : ℝ) : ℍ[ℝ]) * (A i₁ r * C i₃₀ r) * (C' i₃₀ s)⁻¹ := by
        rw [← h1, mul_assoc, mul_inv_cancel₀ hC'0, mul_one]
      have hrC_inv : C i₃₀ r * (C' i₃₀ s)⁻¹ = rC⁻¹ := by
        simp [rC, mul_inv_rev, inv_inv]
      have h3 : ((d⁻¹ : ℝ) : ℍ[ℝ]) * rC⁻¹ = rA := by
        rw [← hprod, mul_assoc, mul_inv_cancel₀ hrC_ne, mul_one]
      calc A' i₁ s
          = ((d⁻¹ : ℝ) : ℍ[ℝ]) * (A i₁ r * (C i₃₀ r * (C' i₃₀ s)⁻¹)) := by
              rw [h2]; simp only [mul_assoc]
        _ = ((d⁻¹ : ℝ) : ℍ[ℝ]) * (A i₁ r * rC⁻¹) := by rw [hrC_inv]
        _ = A i₁ r * (((d⁻¹ : ℝ) : ℍ[ℝ]) * rC⁻¹) := by
            rw [← mul_assoc, quat_coe_comm d⁻¹ (A i₁ r), mul_assoc]
        _ = A i₁ r * rA := by rw [h3]
    · have h1 := hentry i₁₀ i₃
      have h2 : C' i₃ s = (A' i₁₀ s)⁻¹ * (((d⁻¹ : ℝ) : ℍ[ℝ]) * (A i₁₀ r * C i₃ r)) := by
        rw [← h1, ← mul_assoc, inv_mul_cancel₀ hA'0, one_mul]
      have hrA_inv : (A' i₁₀ s)⁻¹ * A i₁₀ r = rA⁻¹ := by
        simp [rA, mul_inv_rev, inv_inv]
      have h3 : rA⁻¹ * ((d⁻¹ : ℝ) : ℍ[ℝ]) = rC := by
        rw [← hprod, ← mul_assoc, inv_mul_cancel₀ hrA_ne, one_mul]
      calc C' i₃ s
          = (A' i₁₀ s)⁻¹ * A i₁₀ r * ((d⁻¹ : ℝ) : ℍ[ℝ]) * C i₃ r := by
            rw [h2, ← mul_assoc (A' i₁₀ s)⁻¹, (quat_coe_comm d⁻¹ (A' i₁₀ s)⁻¹).symm,
              mul_assoc ((d⁻¹ : ℝ) : ℍ[ℝ]), ← mul_assoc (A' i₁₀ s)⁻¹,
              ← mul_assoc ((d⁻¹ : ℝ) : ℍ[ℝ]), quat_coe_comm d⁻¹ ((A' i₁₀ s)⁻¹ * A i₁₀ r)]
        _ = rA⁻¹ * ((d⁻¹ : ℝ) : ℍ[ℝ]) * C i₃ r := by rw [hrA_inv]
        _ = rC * C i₃ r := by rw [h3]
  · rintro ⟨rA, rC, hscale, hA', hC'⟩
    have hprod : rA * rC = ((d⁻¹ : ℝ) : ℍ[ℝ]) := by
      have h := congrArg (· * ((d⁻¹ : ℝ) : ℍ[ℝ])) hscale
      rw [mul_assoc, ← Quaternion.coe_mul, mul_inv_cancel₀ hd, Quaternion.coe_one, mul_one,
        one_mul] at h
      exact h
    refine Matrix.ext fun i₁ i₃ ↦ ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, hA' i₁, hC' i₃, ← Quaternion.coe_mul_eq_smul]
    calc A i₁ r * rA * (rC * C i₃ r)
        = A i₁ r * (rA * rC) * C i₃ r := by simp only [mul_assoc]
      _ = A i₁ r * ((d⁻¹ : ℝ) : ℍ[ℝ]) * C i₃ r := by rw [hprod]
      _ = ((d⁻¹ : ℝ) : ℍ[ℝ]) * (A i₁ r * C i₃ r) := by
          rw [(quat_coe_comm d⁻¹ (A i₁ r)).symm, mul_assoc]

end ComplexAdjointModel

/-! ### 5. Equivalent model II: Coupled complex CONFAC decomposition -/

section CoupledCONFAC

variable {m₁ m₂ m₃ f : Type*}

/-- A constraint matrix over a field `K` has full row rank (`P.rank = card l`) and exactly one
nonzero entry in every column. -/
def IsConstraintMatrix {K l fc : Type*} [Field K] [Fintype l] [Fintype fc]
    (P : Matrix l fc K) : Prop :=
  P.rank = Fintype.card l ∧ ∀ j : fc, ∃! i : l, P i j ≠ 0

theorem isConstraintMatrix_iff {K l fc : Type*} [Field K] [Fintype l] [Fintype fc]
    (P : Matrix l fc K) :
    IsConstraintMatrix P ↔ P.rank = Fintype.card l ∧ ∀ j : fc, ∃! i : l, P i j ≠ 0 := by rfl

/-- A complex third-order tensor `m₁ → m₂ → m₃ → ℂ`. -/
abbrev ComplexTensor3 (m₁ m₂ m₃ : Type*) : Type _ := m₁ → m₂ → m₃ → ℂ

/-- Complex Canonical Polyadic Decomposition `⟦U, V, W⟧` of a third-order complex tensor. -/
def complexCPD3 [Fintype f] (U : Matrix m₁ f ℂ) (V : Matrix m₂ f ℂ) (W : Matrix m₃ f ℂ) :
    ComplexTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ ∑ r : f, U i₁ r * V i₂ r * W i₃ r

theorem complexCPD3_def [Fintype f] (U : Matrix m₁ f ℂ) (V : Matrix m₂ f ℂ) (W : Matrix m₃ f ℂ) :
    complexCPD3 U V W = fun i₁ i₂ i₃ ↦ ∑ r : f, U i₁ r * V i₂ r * W i₃ r := by rfl

@[simp] theorem complexCPD3_apply [Fintype f] (U : Matrix m₁ f ℂ) (V : Matrix m₂ f ℂ)
    (W : Matrix m₃ f ℂ) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    complexCPD3 U V W i₁ i₂ i₃ = ∑ r : f, U i₁ r * V i₂ r * W i₃ r := by rfl

/-- A complex third-order tensor `X` admits a CONFAC decomposition of rank `fc` with factor sizes
`(l₁, l₂, l₃)` if `X = ⟦U Ψ, V Φ, W Ω⟧` for factor matrices `U, V, W` and constraint matrices
`Ψ, Φ, Ω`. -/
def HasCONFACDecomp (X : ComplexTensor3 m₁ m₂ m₃) (fc l₁ l₂ l₃ : Type*)
    [Fintype fc] [Fintype l₁] [Fintype l₂] [Fintype l₃] : Prop :=
  ∃ (U : Matrix m₁ l₁ ℂ) (V : Matrix m₂ l₂ ℂ) (W : Matrix m₃ l₃ ℂ)
    (Ψ : Matrix l₁ fc ℂ) (Φ : Matrix l₂ fc ℂ) (Ω : Matrix l₃ fc ℂ),
    IsConstraintMatrix Ψ ∧ IsConstraintMatrix Φ ∧ IsConstraintMatrix Ω ∧
      X = complexCPD3 (U * Ψ) (V * Φ) (W * Ω)

/-- First Cayley–Dickson complex component `T₁` of a quaternion tensor `T = T₁ + T₂ j`. -/
def quatTensor3CD1 (T : QuatTensor3 m₁ m₂ m₃) : ComplexTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ Quaternion.cFst (T i₁ i₂ i₃)

/-- Second Cayley–Dickson complex component `T₂` of a quaternion tensor `T = T₁ + T₂ j`. -/
def quatTensor3CD2 (T : QuatTensor3 m₁ m₂ m₃) : ComplexTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ Quaternion.cSnd (T i₁ i₂ i₃)

@[simp] theorem quatTensor3CD1_apply (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    quatTensor3CD1 T i₁ i₂ i₃ = Quaternion.cFst (T i₁ i₂ i₃) := by rfl

@[simp] theorem quatTensor3CD2_apply (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    quatTensor3CD2 T i₁ i₂ i₃ = Quaternion.cSnd (T i₁ i₂ i₃) := by rfl

/-- Entrywise Cayley–Dickson reconstruction `T = T₁ + T₂ j`. -/
theorem quatTensor3_eq_CD1_add_CD2_mul_j (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    T i₁ i₂ i₃ =
      Quaternion.ofComplex (quatTensor3CD1 T i₁ i₂ i₃) +
        Quaternion.ofComplex (quatTensor3CD2 T i₁ i₂ i₃) * ⟨0, 0, 1, 0⟩ :=
  (Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (T i₁ i₂ i₃)).symm

/-- Coupled CONFAC factor matrix `U = [A₁, A₂] ∈ ℂ^{m₁ × (f ⊕ f)}`. -/
def confacU (A : Matrix m₁ f ℍ[ℝ]) : Matrix m₁ (f ⊕ f) ℂ :=
  Matrix.of fun i₁ s ↦ Sum.elim (fun r ↦ Quaternion.cFst (A i₁ r))
    (fun r ↦ Quaternion.cSnd (A i₁ r)) s

@[simp] theorem confacU_inl (A : Matrix m₁ f ℍ[ℝ]) (i₁ : m₁) (r : f) :
    confacU A i₁ (Sum.inl r) = Quaternion.cFst (A i₁ r) := by rfl

@[simp] theorem confacU_inr (A : Matrix m₁ f ℍ[ℝ]) (i₁ : m₁) (r : f) :
    confacU A i₁ (Sum.inr r) = Quaternion.cSnd (A i₁ r) := by rfl

/-- Coupled CONFAC factor matrix `W = [C₂, conj C₁] ∈ ℂ^{m₃ × (f ⊕ f)}`. -/
def confacW (C : Matrix m₃ f ℍ[ℝ]) : Matrix m₃ (f ⊕ f) ℂ :=
  Matrix.of fun i₃ s ↦ Sum.elim (fun r ↦ Quaternion.cSnd (C i₃ r))
    (fun r ↦ star (Quaternion.cFst (C i₃ r))) s

@[simp] theorem confacW_inl (C : Matrix m₃ f ℍ[ℝ]) (i₃ : m₃) (r : f) :
    confacW C i₃ (Sum.inl r) = Quaternion.cSnd (C i₃ r) := by rfl

@[simp] theorem confacW_inr (C : Matrix m₃ f ℍ[ℝ]) (i₃ : m₃) (r : f) :
    confacW C i₃ (Sum.inr r) = star (Quaternion.cFst (C i₃ r)) := by rfl

/-- Constraint matrix `Ψ = [[0, I_f], [-I_f, 0]] ∈ ℂ^{(f ⊕ f) × (f ⊕ f)}`. -/
def confacPsi (f : Type*) [DecidableEq f] : Matrix (f ⊕ f) (f ⊕ f) ℂ :=
  Matrix.fromBlocks 0 (1 : Matrix f f ℂ) (-(1 : Matrix f f ℂ)) 0

@[simp] theorem confacPsi_inl_inl [DecidableEq f] (r s : f) :
    confacPsi f (Sum.inl r) (Sum.inl s) = 0 := by rfl

@[simp] theorem confacPsi_inl_inr [DecidableEq f] (r s : f) :
    confacPsi f (Sum.inl r) (Sum.inr s) = (1 : Matrix f f ℂ) r s := by rfl

@[simp] theorem confacPsi_inr_inl [DecidableEq f] (r s : f) :
    confacPsi f (Sum.inr r) (Sum.inl s) = -(1 : Matrix f f ℂ) r s := by rfl

@[simp] theorem confacPsi_inr_inr [DecidableEq f] (r s : f) :
    confacPsi f (Sum.inr r) (Sum.inr s) = 0 := by rfl

/-- Constraint matrix `Φ = [I_f, I_f] ∈ ℂ^{f × (f ⊕ f)}`. -/
def confacPhi (f : Type*) [DecidableEq f] : Matrix f (f ⊕ f) ℂ :=
  Matrix.of fun r s ↦ Sum.elim (fun r' ↦ if r = r' then 1 else 0)
    (fun r' ↦ if r = r' then 1 else 0) s

@[simp] theorem confacPhi_inl [DecidableEq f] (r s : f) :
    confacPhi f r (Sum.inl s) = if r = s then 1 else 0 := by rfl

@[simp] theorem confacPhi_inr [DecidableEq f] (r s : f) :
    confacPhi f r (Sum.inr s) = if r = s then 1 else 0 := by rfl

/-- Constraint matrix `Ω = -Ψ = [[0, -I_f], [I_f, 0]] ∈ ℂ^{(f ⊕ f) × (f ⊕ f)}`. -/
def confacOmega (f : Type*) [DecidableEq f] : Matrix (f ⊕ f) (f ⊕ f) ℂ :=
  -confacPsi f

@[simp] theorem confacOmega_apply [DecidableEq f] (a b : f ⊕ f) :
    confacOmega f a b = -confacPsi f a b := by rfl

/-- `Ψ * (-Ψ) = 1` on `f ⊕ f`. -/
theorem confacPsi_mul_confacOmega [Fintype f] [DecidableEq f] :
    confacPsi f * confacOmega f = 1 := by
  ext a b
  rcases a with r | r <;> rcases b with s | s <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- `(-Ψ) * Ψ = 1` on `f ⊕ f`. -/
theorem confacOmega_mul_confacPsi [Fintype f] [DecidableEq f] :
    confacOmega f * confacPsi f = 1 := by
  ext a b
  rcases a with r | r <;> rcases b with s | s <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma rank_eq_card_of_rightInv {l fc : Type*} [Fintype l] [DecidableEq l] [Fintype fc]
    (P : Matrix l fc ℂ) (R : Matrix fc l ℂ) (hPR : P * R = 1) :
    P.rank = Fintype.card l := by
  have hsurj : Function.Surjective P.mulVecLin := fun v ↦
    ⟨R *ᵥ v, by simp [Matrix.mulVec_mulVec, hPR]⟩
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card ℂ]

/-- The identity matrix is a constraint matrix. -/
theorem isConstraintMatrix_one [Fintype f] [DecidableEq f] :
    IsConstraintMatrix (1 : Matrix f f ℂ) := by
  refine ⟨rank_eq_card_of_rightInv 1 1 (mul_one 1), fun j ↦ ⟨j, by simp, fun i hi ↦ ?_⟩⟩
  by_contra hne; exact hi (Matrix.one_apply_ne hne)

/-- `confacPsi f` is a constraint matrix. -/
theorem isConstraintMatrix_confacPsi [Fintype f] [DecidableEq f] :
    IsConstraintMatrix (confacPsi f) := by
  refine ⟨rank_eq_card_of_rightInv (confacPsi f) (confacOmega f) confacPsi_mul_confacOmega, ?_⟩
  rintro (j | j)
  · refine ⟨Sum.inr j, by simp, fun i hi ↦ ?_⟩
    rcases i with r | r
    · simp at hi
    · by_contra hne
      have hrj : r ≠ j := fun h ↦ hne (congrArg Sum.inr h)
      simp [Matrix.one_apply_ne hrj] at hi
  · refine ⟨Sum.inl j, by simp, fun i hi ↦ ?_⟩
    rcases i with r | r
    · by_contra hne
      have hrj : r ≠ j := fun h ↦ hne (congrArg Sum.inl h)
      simp [Matrix.one_apply_ne hrj] at hi
    · simp at hi

/-- `confacOmega f` is a constraint matrix. -/
theorem isConstraintMatrix_confacOmega [Fintype f] [DecidableEq f] :
    IsConstraintMatrix (confacOmega f) := by
  refine ⟨rank_eq_card_of_rightInv (confacOmega f) (confacPsi f) confacOmega_mul_confacPsi, ?_⟩
  intro j
  obtain ⟨i, hi, huniq⟩ := (isConstraintMatrix_confacPsi (f := f)).2 j
  exact ⟨i, by simp [hi], fun i' hi' ↦ huniq i' (by simpa using hi')⟩

/-- `confacPhi f` is a constraint matrix. -/
theorem isConstraintMatrix_confacPhi [Fintype f] [DecidableEq f] :
    IsConstraintMatrix (confacPhi f) := by
  let R : Matrix (f ⊕ f) f ℂ := Matrix.of fun s r ↦
    Sum.elim (fun r' ↦ if r' = r then 1 else 0) (fun _ ↦ 0) s
  have hPR : confacPhi f * R = 1 := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.one_apply]
  refine ⟨rank_eq_card_of_rightInv (confacPhi f) R hPR, ?_⟩
  rintro (j | j)
  · refine ⟨j, by simp, fun i hi ↦ ?_⟩
    by_contra hne; simp [hne] at hi
  · refine ⟨j, by simp, fun i hi ↦ ?_⟩
    by_contra hne; simp [hne] at hi

/-- Entrywise evaluation of `confacU A * confacPsi f`: equals `[-A₂, A₁]`. -/
@[simp] theorem confacU_mul_confacPsi_inl [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (i₁ : m₁) (r : f) :
    (confacU A * confacPsi f) i₁ (Sum.inl r) = -Quaternion.cSnd (A i₁ r) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

@[simp] theorem confacU_mul_confacPsi_inr [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (i₁ : m₁) (r : f) :
    (confacU A * confacPsi f) i₁ (Sum.inr r) = Quaternion.cFst (A i₁ r) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Entrywise evaluation of `B * confacPhi f`: equals `[B, B]`. -/
@[simp] theorem mul_confacPhi_inl [Fintype f] [DecidableEq f]
    (B : Matrix m₂ f ℂ) (i₂ : m₂) (r : f) :
    (B * confacPhi f) i₂ (Sum.inl r) = B i₂ r := by
  simp [Matrix.mul_apply]

@[simp] theorem mul_confacPhi_inr [Fintype f] [DecidableEq f]
    (B : Matrix m₂ f ℂ) (i₂ : m₂) (r : f) :
    (B * confacPhi f) i₂ (Sum.inr r) = B i₂ r := by
  simp [Matrix.mul_apply]

/-- First half of the coupled CONFAC theorem (`\label{cconfac1}`):
`T₁ = ⟦U Ψ, B Φ, conj(W) I_{2F}⟧`. -/
theorem quatTensor3CD1_qcpd_eq_confac [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    quatTensor3CD1 (qcpd A B C) =
      complexCPD3 (confacU A * confacPsi f) ((B.map Complex.ofReal) * confacPhi f)
        ((confacW C).map star * (1 : Matrix (f ⊕ f) (f ⊕ f) ℂ)) := by
  funext i₁ i₂ i₃
  simp only [quatTensor3CD1_apply, qcpd_apply, complexCPD3_apply, Matrix.mul_one,
    Fintype.sum_sum_type, confacU_mul_confacPsi_inl, confacU_mul_confacPsi_inr,
    mul_confacPhi_inl, mul_confacPhi_inr, Matrix.map_apply, confacW_inl, confacW_inr,
    star_star, Quaternion.cFst_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hB : A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r = (B i₂ r : ℍ[ℝ]) * (A i₁ r * C i₃ r) := by
    rw [(quat_coe_comm (B i₂ r) (A i₁ r)).symm, mul_assoc]
  rw [hB, Quaternion.coe_mul_eq_smul, Quaternion.cFst_smul, Quaternion.cFst_mul, Complex.real_smul]
  ring

/-- Second half of the coupled CONFAC theorem (`\label{cconfac2}`):
`T₂ = ⟦U I_{2F}, B Φ, W I_{2F}⟧`. -/
theorem quatTensor3CD2_qcpd_eq_confac [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    quatTensor3CD2 (qcpd A B C) =
      complexCPD3 (confacU A * (1 : Matrix (f ⊕ f) (f ⊕ f) ℂ))
        ((B.map Complex.ofReal) * confacPhi f)
        (confacW C * (1 : Matrix (f ⊕ f) (f ⊕ f) ℂ)) := by
  funext i₁ i₂ i₃
  simp only [quatTensor3CD2_apply, qcpd_apply, complexCPD3_apply, Matrix.mul_one,
    Fintype.sum_sum_type, confacU_inl, confacU_inr, mul_confacPhi_inl, mul_confacPhi_inr,
    Matrix.map_apply, confacW_inl, confacW_inr, Quaternion.cSnd_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hB : A i₁ r * (B i₂ r : ℍ[ℝ]) * C i₃ r = (B i₂ r : ℍ[ℝ]) * (A i₁ r * C i₃ r) := by
    rw [(quat_coe_comm (B i₂ r) (A i₁ r)).symm, mul_assoc]
  rw [hB, Quaternion.coe_mul_eq_smul, Quaternion.cSnd_smul, Quaternion.cSnd_mul, Complex.real_smul]
  ring

/-- Mode-2 unfolding `X^B ∈ ℂ^{m₂ × (m₁ × m₃)}` of a complex third-order tensor (matching the
column ordering `(i₁, i₃)` of equations `\eqref{eqT0}`–`\eqref{eqT1}`). -/
def unfold2C (X : ComplexTensor3 m₁ m₂ m₃) : Matrix m₂ (m₁ × m₃) ℂ :=
  Matrix.of fun i₂ p ↦ X p.1 i₂ p.2

theorem unfold2C_def (X : ComplexTensor3 m₁ m₂ m₃) :
    unfold2C X = Matrix.of fun i₂ p ↦ X p.1 i₂ p.2 := by rfl

@[simp] theorem unfold2C_apply (X : ComplexTensor3 m₁ m₂ m₃) (i₂ : m₂) (p : m₁ × m₃) :
    unfold2C X i₂ p = X p.1 i₂ p.2 := by rfl

/-- Mode-2 unfolding identity for any complex CPD: `unfold2C ⟦U, V, W⟧ = V (U ⊙ W)ᵀ`. -/
theorem unfold2C_complexCPD3 [Fintype f]
    (U : Matrix m₁ f ℂ) (V : Matrix m₂ f ℂ) (W : Matrix m₃ f ℂ) :
    unfold2C (complexCPD3 U V W) = V * (khatriRao U W)ᵀ := by
  ext i₂ ⟨i₁, i₃⟩
  simp only [unfold2C_apply, complexCPD3_apply, Matrix.mul_apply, Matrix.transpose_apply,
    khatriRao_apply]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Coupled CONFAC mode-2 unfolding of `T₁` (`\label{eqT0}`):
`T₁^B = B Φ (U Ψ ⊙ conj(W))ᵀ`. -/
theorem unfold2C_quatTensor3CD1_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold2C (quatTensor3CD1 (qcpd A B C)) =
      (B.map Complex.ofReal) * confacPhi f * (khatriRao (confacU A * confacPsi f)
        ((confacW C).map star))ᵀ := by
  rw [quatTensor3CD1_qcpd_eq_confac, unfold2C_complexCPD3, Matrix.mul_one]

/-- Coupled CONFAC mode-2 unfolding of `T₂` (`\label{eqT1}`):
`T₂^B = B Φ (U ⊙ W)ᵀ`. -/
theorem unfold2C_quatTensor3CD2_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold2C (quatTensor3CD2 (qcpd A B C)) =
      (B.map Complex.ofReal) * confacPhi f * (khatriRao (confacU A) (confacW C))ᵀ := by
  rw [quatTensor3CD2_qcpd_eq_confac, unfold2C_complexCPD3, Matrix.mul_one, Matrix.mul_one]

/-- `T₁` admits a CONFAC decomposition of rank `2F` (`\label{theoconfacc}`). -/
theorem hasCONFACDecomp_quatTensor3CD1_qcpd [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    HasCONFACDecomp (quatTensor3CD1 (qcpd A B C)) (f ⊕ f) (f ⊕ f) f (f ⊕ f) := by
  classical
  exact ⟨confacU A, B.map Complex.ofReal, (confacW C).map star, confacPsi f, confacPhi f, 1,
    isConstraintMatrix_confacPsi, isConstraintMatrix_confacPhi, isConstraintMatrix_one,
    quatTensor3CD1_qcpd_eq_confac A B C⟩

/-- `T₂` admits a CONFAC decomposition of rank `2F` (`\label{theoconfacc}`). -/
theorem hasCONFACDecomp_quatTensor3CD2_qcpd [Fintype f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    HasCONFACDecomp (quatTensor3CD2 (qcpd A B C)) (f ⊕ f) (f ⊕ f) f (f ⊕ f) := by
  classical
  exact ⟨confacU A, B.map Complex.ofReal, confacW C, 1, confacPhi f, 1,
    isConstraintMatrix_one, isConstraintMatrix_confacPhi, isConstraintMatrix_one,
    quatTensor3CD2_qcpd_eq_confac A B C⟩

end CoupledCONFAC

end Papers.arxiv_2412_05409

end
