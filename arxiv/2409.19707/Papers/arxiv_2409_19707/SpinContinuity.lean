module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19707.AifantisRates
public import Papers.arxiv_2409_19707.AppendixA
public import Papers.arxiv_2409_19707.ClassicalRates
public import Papers.arxiv_2409_19707.EigenprojectionSpin

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Korobeynikov Continuity Theorem for Eigenprojection Material Spins

Formalization of Korobeynikov (2011) Theorem 2.2 (cited in Footnote 8, Section 3.1, and
Remark 3.4 of `pos_cor_1_2509.tex`, `arXiv:2409.19707v1`) under standard Lean axioms, without
invoking continuity of eigenvalues or eigenprojections:

- **Spectral box neighborhoods** (`spectralBox`): open neighborhoods `{V | a I < V < b I}`
  inside `SymPosDef3` trapping all distinct eigenvalues of `V` inside `[a, b]`.
- **Frobenius approximation and operator-norm bounds**: quantitative stability of
  `eigenRelativeSpin g V D` with respect to uniform perturbation of the scalar kernel `g` on the
  spectrum of `V`.
- **Polynomial kernel continuity and Stone–Weierstrass**: explicit matrix-polynomial identity
  for `g(x, y) = x ^ r * y ^ s`, subalgebra density on `[a, b] × [a, b]`, and clamping extension.
- **Korobeynikov Theorem 2.2**: joint continuity of `(V, D) ↦ eigenRelativeSpin g V D` on
  `SymPosDef3 × Sym3`, parameter-dependent continuity for `g(V, λ_i, λ_j)` (Remark 3.4), and
  continuity of `leftStretchOfSym3` on `SymPosDef3`.
- **Specializations and counterexample**: continuity wrt both `V` and `B` for Zaremba–Jaumann,
  Green–Naghdi, logarithmic, and Aifantis (`Aif,1` and `Aif,2`) relative spins, and explicit
  discontinuity of the Gurtin–Spear spin at `I` (`sym3One`).

## Source correspondence

- Section 3.1 (`pos_cor_1_2509.tex:1492–1525`, Footnote 8): `spectralBox`,
  `norm_eigenRelativeSpin_sub_le`, `norm_eigenRelativeSpin_le`,
  `coe_eigenRelativeSpin_pow_mul_pow`, `continuousOn_eigenRelativeSpin`,
  `continuousOn_eigenRelativeSpin_left`, `continuousOn_leftStretchOfSym3`,
  `continuous_eigenRelativeSpin_zjSpinKernel`, `continuousOn_eigenRelativeSpin_gnSpinKernel`,
  `continuousOn_eigenRelativeSpin_logSpinKernel`,
  `not_continuousAt_eigenRelativeSpin_gsSpinKernel_sym3One`.
- Remark 3.4 (`pos_cor_1_2509.tex:1560, 1601, 1603–1605`): `continuousOn_eigenRelativeSpin_dep`,
  `continuousOn_eigenRelativeSpin_aifantis1`, `continuousOn_aifantisRelativeSpin_aifantis1`,
  `continuousOn_eigenRelativeSpin_aifantis2`, `continuousOn_aifantisRelativeSpin_aifantis2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private lemma coe_smul_sym3 (c : ℝ) (X : Sym3) : ((c • X : Sym3) : Mat3) = c • (X : Mat3) := rfl

private lemma coe_smul_skew3 (c : ℝ) (X : Skew3) : ((c • X : Skew3) : Mat3) = c • (X : Mat3) :=
  rfl

private lemma exists_orthogonal_coe_principalEigenvalues (V : Sym3) :
    ∃ U : Matrix.orthogonalGroup (Fin 3) ℝ,
      (V : Mat3) = (U : Mat3) * Matrix.diagonal (principalEigenvalues V) * (U : Mat3)ᵀ := by
  obtain ⟨U, hU⟩ := exists_orthogonal_conj_principalEigenvalues V
  exact ⟨U, by simpa only [coe_conjSym3, coe_diagSym3] using congrArg Subtype.val hU⟩

private lemma det_smul_one_sub_conj_diagonal (U : Matrix.orthogonalGroup (Fin 3) ℝ)
    (d : Fin 3 → ℝ) (x : ℝ) :
    (x • (1 : Mat3) - (U : Mat3) * Matrix.diagonal d * (U : Mat3)ᵀ).det =
      ∏ j : Fin 3, (x - d j) := by
  have hUU := mem_orthogonalGroup_fin3_iff.mp U.2
  have hdiag : Matrix.diagonal (fun j ↦ x - d j) = x • (1 : Mat3) - Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]
  have hsub : (U : Mat3) * Matrix.diagonal (fun j ↦ x - d j) * (U : Mat3)ᵀ =
      x • (1 : Mat3) - (U : Mat3) * Matrix.diagonal d * (U : Mat3)ᵀ := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
  have hdetU : (U : Mat3).det * (U : Mat3)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  rw [← hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul, Matrix.det_diagonal]

private lemma mem_distinctEigenvalueFinset_of_conj_diagonal {V : Sym3}
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (V : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ) (k : Fin 3) :
    wv k ∈ distinctEigenvalueFinset V := by
  obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues V
  have hdet_eq : ∏ j : Fin 3, (wv k - principalEigenvalues V j) = ∏ j : Fin 3, (wv k - wv j) := by
    rw [← det_smul_one_sub_conj_diagonal U _ (wv k), ← hUmat, hV,
      det_smul_one_sub_conj_diagonal Q wv (wv k)]
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp
    (hdet_eq.trans (Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)))
  exact (mem_distinctEigenvalueFinset_iff V _).mpr ⟨j, (sub_eq_zero.mp hj).symm⟩

private lemma exists_distinctEigenvalue_eq_of_mem {V : Sym3} {x : ℝ}
    (hx : x ∈ distinctEigenvalueFinset V) :
    ∃ i : Fin (eigenIndex V), distinctEigenvalue V i = x := by
  have hrange : (distinctEigenvalueFinset V : Set ℝ) = Set.range (distinctEigenvalue V) := by
    rw [distinctEigenvalue_def]; exact (Finset.range_orderEmbOfFin _ _).symm
  change x ∈ Set.range (distinctEigenvalue V); rwa [← hrange]

private lemma frobenius_inner_conj_transpose (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X Y : Mat3) :
    ⟪(Q : Mat3)ᵀ * X * (Q : Mat3), (Q : Mat3)ᵀ * Y * (Q : Mat3)⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Q : Mat3)ᵀ, ← Matrix.mul_assoc (Q : Mat3),
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.one_mul,
    Matrix.mul_assoc Xᵀ (Y * (Q : Mat3)) (Q : Mat3)ᵀ, Matrix.mul_assoc Y (Q : Mat3) (Q : Mat3)ᵀ,
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.mul_one]

private lemma frobenius_norm_conj_transpose (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    ‖(Q : Mat3)ᵀ * X * (Q : Mat3)‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, frobenius_inner_conj_transpose]

private def orthTranspose (U : Matrix.orthogonalGroup (Fin 3) ℝ) :
    Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨(U : Mat3)ᵀ, by
    rw [mem_orthogonalGroup_fin3_iff, Matrix.transpose_transpose]
    exact mem_orthogonalGroup_fin3_iff'.mp U.2⟩

private lemma conj_transpose_conj_diagSym3 (U : Matrix.orthogonalGroup (Fin 3) ℝ)
    (w : Fin 3 → ℝ) :
    (U : Mat3)ᵀ * ((U : Mat3) * Matrix.diagonal w * (U : Mat3)ᵀ) * (U : Mat3) =
      Matrix.diagonal w := by
  have hUTU : (U : Mat3)ᵀ * (U : Mat3) = 1 := mem_orthogonalGroup_fin3_iff'.mp U.2
  calc (U : Mat3)ᵀ * ((U : Mat3) * Matrix.diagonal w * (U : Mat3)ᵀ) * (U : Mat3)
      = ((U : Mat3)ᵀ * (U : Mat3)) * Matrix.diagonal w * ((U : Mat3)ᵀ * (U : Mat3)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal w := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]

private lemma conj_transpose_sym3_sub_smul_one (U : Matrix.orthogonalGroup (Fin 3) ℝ)
    {V : Sym3} {w : Fin 3 → ℝ} (hV : V = conjSym3 (U : Mat3) (diagSym3 w)) (a : ℝ) :
    conjSym3 (U : Mat3)ᵀ (V - a • sym3One) = diagSym3 (fun k ↦ w k - a) := Subtype.ext <| by
  rw [coe_conjSym3, AddSubgroup.coe_sub, coe_smul_sym3, coe_sym3One, hV, coe_conjSym3,
    coe_diagSym3, coe_diagSym3, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mem_orthogonalGroup_fin3_iff'.mp U.2,
    conj_transpose_conj_diagSym3]
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma conj_transpose_smul_one_sub_sym3 (U : Matrix.orthogonalGroup (Fin 3) ℝ)
    {V : Sym3} {w : Fin 3 → ℝ} (hV : V = conjSym3 (U : Mat3) (diagSym3 w)) (b : ℝ) :
    conjSym3 (U : Mat3)ᵀ (b • sym3One - V) = diagSym3 (fun k ↦ b - w k) := Subtype.ext <| by
  rw [coe_conjSym3, AddSubgroup.coe_sub, coe_smul_sym3, coe_sym3One, hV, coe_conjSym3,
    coe_diagSym3, coe_diagSym3, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mem_orthogonalGroup_fin3_iff'.mp U.2,
    conj_transpose_conj_diagSym3]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-! ### Part 1: Spectral Box Open Neighborhoods -/

/-- Open spectral box `{V ∈ Sym3 | V - a I > 0 ∧ b I - V > 0}` trapping all eigenvalues of `V`
strictly inside `(a, b)`. -/
def spectralBox (a b : ℝ) : Set Sym3 :=
  {V : Sym3 | V - a • sym3One ∈ SymPosDef3 ∧ b • sym3One - V ∈ SymPosDef3}

/-- Unfolding lemma for `spectralBox`. -/
theorem spectralBox_def (a b : ℝ) :
    spectralBox a b =
      {V : Sym3 | V - a • sym3One ∈ SymPosDef3 ∧ b • sym3One - V ∈ SymPosDef3} := by rfl

/-- Membership characterization for `spectralBox a b`. -/
@[simp, grind =] theorem mem_spectralBox_iff (a b : ℝ) (V : Sym3) :
    V ∈ spectralBox a b ↔ V - a • sym3One ∈ SymPosDef3 ∧ b • sym3One - V ∈ SymPosDef3 := by rfl

/-- Every spectral box `spectralBox a b` is open in `Sym3`. -/
theorem isOpen_spectralBox (a b : ℝ) : IsOpen (spectralBox a b) := by
  have h1 : Continuous fun V : Sym3 ↦ V - a • sym3One := continuous_id.sub continuous_const
  have h2 : Continuous fun V : Sym3 ↦ b • sym3One - V := continuous_const.sub continuous_id
  exact (isOpen_symPosDef3.preimage h1).inter (isOpen_symPosDef3.preimage h2)

/-- Whenever `0 < a`, the spectral box `spectralBox a b` lies inside `SymPosDef3`. -/
theorem spectralBox_subset_symPosDef3 {a b : ℝ} (ha : 0 < a) :
    spectralBox a b ⊆ SymPosDef3 := by
  intro V hV
  have hsub : ((V - a • sym3One : Sym3) : Mat3).PosDef :=
    (mem_symPosDef3_iff _).mp ((mem_spectralBox_iff a b V).mp hV).1
  have ha1 : ((a • sym3One : Sym3) : Mat3).PosDef := by
    rw [coe_smul_sym3, coe_sym3One]
    exact Matrix.PosDef.one.smul ha
  rw [mem_symPosDef3_iff]
  simpa only [AddSubgroup.coe_sub, sub_add_cancel] using hsub.add ha1

/-- Every positive-definite `V₀ ∈ SymPosDef3` lies in an open spectral box `spectralBox a b`
with `0 < a < b` and `spectralBox a b ⊆ SymPosDef3`. -/
theorem exists_spectralBox_mem {V₀ : Sym3} (hV₀ : V₀ ∈ SymPosDef3) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ V₀ ∈ spectralBox a b ∧ spectralBox a b ⊆ SymPosDef3 := by
  let a : ℝ := principalEigenvalues V₀ 2 / 2
  let b : ℝ := 2 * principalEigenvalues V₀ 0
  have h2pos : 0 < principalEigenvalues V₀ 2 := principalEigenvalues_pos_of_mem_symPosDef3 hV₀ 2
  have h0pos : 0 < principalEigenvalues V₀ 0 := principalEigenvalues_pos_of_mem_symPosDef3 hV₀ 0
  have h20 : principalEigenvalues V₀ 2 ≤ principalEigenvalues V₀ 0 :=
    antitone_principalEigenvalues V₀ (by decide)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨U, hU⟩ := exists_orthogonal_conj_principalEigenvalues V₀
  have hV_a : V₀ - a • sym3One ∈ SymPosDef3 := by
    rw [← conjSym3_mem_symPosDef3_iff (orthTranspose U)]
    change conjSym3 (U : Mat3)ᵀ (V₀ - a • sym3One) ∈ SymPosDef3
    rw [conj_transpose_sym3_sub_smul_one U hU a, diagSym3_mem_symPosDef3_iff]
    intro k
    have hk : principalEigenvalues V₀ 2 ≤ principalEigenvalues V₀ k :=
      antitone_principalEigenvalues V₀ (by fin_cases k <;> decide)
    dsimp [a]; linarith
  have hV_b : b • sym3One - V₀ ∈ SymPosDef3 := by
    rw [← conjSym3_mem_symPosDef3_iff (orthTranspose U)]
    change conjSym3 (U : Mat3)ᵀ (b • sym3One - V₀) ∈ SymPosDef3
    rw [conj_transpose_smul_one_sub_sym3 U hU b, diagSym3_mem_symPosDef3_iff]
    intro k
    have hk : principalEigenvalues V₀ k ≤ principalEigenvalues V₀ 0 :=
      antitone_principalEigenvalues V₀ (by fin_cases k <;> decide)
    dsimp [b]; linarith
  exact ⟨a, b, ha_pos, hab, (mem_spectralBox_iff a b V₀).mpr ⟨hV_a, hV_b⟩,
    spectralBox_subset_symPosDef3 ha_pos⟩

/-- Every distinct eigenvalue of `V ∈ spectralBox a b` lies in `Set.Icc a b`. -/
theorem distinctEigenvalue_mem_Icc_of_mem_spectralBox {a b : ℝ} {V : Sym3}
    (hV : V ∈ spectralBox a b) (i : Fin (eigenIndex V)) :
    distinctEigenvalue V i ∈ Set.Icc a b := by
  obtain ⟨U, hU⟩ := exists_orthogonal_conj_principalEigenvalues V
  obtain ⟨hVa, hVb⟩ := (mem_spectralBox_iff a b V).mp hV
  have ha_lt : ∀ k : Fin 3, a < principalEigenvalues V k := by
    rw [← conjSym3_mem_symPosDef3_iff (orthTranspose U)] at hVa
    change conjSym3 (U : Mat3)ᵀ (V - a • sym3One) ∈ SymPosDef3 at hVa
    rw [conj_transpose_sym3_sub_smul_one U hU a, diagSym3_mem_symPosDef3_iff] at hVa
    intro k; linarith [hVa k]
  have hb_gt : ∀ k : Fin 3, principalEigenvalues V k < b := by
    rw [← conjSym3_mem_symPosDef3_iff (orthTranspose U)] at hVb
    change conjSym3 (U : Mat3)ᵀ (b • sym3One - V) ∈ SymPosDef3 at hVb
    rw [conj_transpose_smul_one_sub_sym3 U hU b, diagSym3_mem_symPosDef3_iff] at hVb
    intro k; linarith [hVb k]
  obtain ⟨k, hk⟩ := (mem_distinctEigenvalueFinset_iff V _).mp
    (Finset.orderEmbOfFin_mem (distinctEigenvalueFinset V) (eigenIndex_def V).symm i)
  rw [← distinctEigenvalue_apply] at hk
  rw [← hk]
  exact ⟨(ha_lt k).le, (hb_gt k).le⟩

/-! ### Part 2: Frobenius Approximation and Operator-Norm Bounds -/

/-- Frobenius-norm stability bound for `eigenRelativeSpin` under perturbation of the scalar
kernel on the distinct eigenvalues of `V`. -/
theorem norm_eigenRelativeSpin_sub_le (g₁ g₂ : ℝ → ℝ → ℝ) (V D : Sym3) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ i j : Fin (eigenIndex V), i ≠ j →
      |(1 / 2 : ℝ) * (g₁ (distinctEigenvalue V i) (distinctEigenvalue V j) -
          g₁ (distinctEigenvalue V j) (distinctEigenvalue V i)) -
        (1 / 2 : ℝ) * (g₂ (distinctEigenvalue V i) (distinctEigenvalue V j) -
          g₂ (distinctEigenvalue V j) (distinctEigenvalue V i))| ≤ δ) :
    ‖(eigenRelativeSpin g₁ V D : Mat3) - (eigenRelativeSpin g₂ V D : Mat3)‖ ≤
      δ * ‖(D : Mat3)‖ := by
  obtain ⟨Q, hV⟩ := exists_orthogonal_coe_principalEigenvalues V
  set wv := principalEigenvalues V
  set d : Mat3 := (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)
  set A : Mat3 := (Q : Mat3)ᵀ *
    ((eigenRelativeSpin g₁ V D : Mat3) - (eigenRelativeSpin g₂ V D : Mat3)) * (Q : Mat3)
  have hA_sq : ‖(eigenRelativeSpin g₁ V D : Mat3) - (eigenRelativeSpin g₂ V D : Mat3)‖ ^ 2 =
      ∑ r : Fin 3, ∑ c : Fin 3, A r c ^ 2 := by
    rw [← frobenius_norm_conj_transpose Q, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [sq]; rfl
  have hd_sq : ‖(D : Mat3)‖ ^ 2 = ∑ r : Fin 3, ∑ c : Fin 3, d r c ^ 2 := by
    rw [← frobenius_norm_conj_transpose Q (D : Mat3), ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [sq]; rfl
  have hA_entry (r c : Fin 3) : A r c ^ 2 ≤ δ ^ 2 * d r c ^ 2 := by
    have hsub : A r c =
        ((Q : Mat3)ᵀ * (eigenRelativeSpin g₁ V D : Mat3) * (Q : Mat3)) r c -
          ((Q : Mat3)ᵀ * (eigenRelativeSpin g₂ V D : Mat3) * (Q : Mat3)) r c := by
      dsimp only [A]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    rw [hsub, conj_transpose_eigenRelativeSpin_apply g₁ hV D r c,
      conj_transpose_eigenRelativeSpin_apply g₂ hV D r c]
    by_cases hrc : wv r = wv c
    · simp only [hrc, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc, ite_eq_right_iff.mpr fun h ↦ absurd h hrc]
      obtain ⟨ir, hir⟩ := exists_distinctEigenvalue_eq_of_mem
        (mem_distinctEigenvalueFinset_of_conj_diagonal hV r)
      obtain ⟨ic, hic⟩ := exists_distinctEigenvalue_eq_of_mem
        (mem_distinctEigenvalueFinset_of_conj_diagonal hV c)
      have hij : ir ≠ ic := fun h ↦ hrc (hir.symm.trans (h ▸ hic))
      rw [← hir, ← hic, ← sub_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg ir ic hij) 2
  have hsum_sq :
      ‖(eigenRelativeSpin g₁ V D : Mat3) - (eigenRelativeSpin g₂ V D : Mat3)‖ ^ 2 ≤
        (δ * ‖(D : Mat3)‖) ^ 2 := by
    rw [hA_sq, mul_pow, hd_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ hA_entry r c
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp hsum_sq

/-- Metric distance bound on `Skew3` for `eigenRelativeSpin` under kernel perturbation. -/
theorem dist_eigenRelativeSpin_le (g₁ g₂ : ℝ → ℝ → ℝ) (V D : Sym3) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ i j : Fin (eigenIndex V), i ≠ j →
      |(1 / 2 : ℝ) * (g₁ (distinctEigenvalue V i) (distinctEigenvalue V j) -
          g₁ (distinctEigenvalue V j) (distinctEigenvalue V i)) -
        (1 / 2 : ℝ) * (g₂ (distinctEigenvalue V i) (distinctEigenvalue V j) -
          g₂ (distinctEigenvalue V j) (distinctEigenvalue V i))| ≤ δ) :
    dist (eigenRelativeSpin g₁ V D) (eigenRelativeSpin g₂ V D) ≤ δ * ‖(D : Mat3)‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact norm_eigenRelativeSpin_sub_le g₁ g₂ V D hδ hg

/-- Box-uniform Frobenius distance bound for `eigenRelativeSpin` on `spectralBox a b`, requiring
no antisymmetry assumption on `g₁` or `g₂`. -/
theorem dist_eigenRelativeSpin_le_of_mem_spectralBox {a b : ℝ} (g₁ g₂ : ℝ → ℝ → ℝ)
    {V : Sym3} (hV : V ∈ spectralBox a b) (D : Sym3) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g₁ x y - g₂ x y| ≤ δ) :
    dist (eigenRelativeSpin g₁ V D) (eigenRelativeSpin g₂ V D) ≤ δ * ‖(D : Mat3)‖ := by
  refine dist_eigenRelativeSpin_le g₁ g₂ V D hδ fun i j _ ↦ ?_
  set xi := distinctEigenvalue V i
  set xj := distinctEigenvalue V j
  have h1 : |g₁ xi xj - g₂ xi xj| ≤ δ :=
    hg xi (distinctEigenvalue_mem_Icc_of_mem_spectralBox hV i)
      xj (distinctEigenvalue_mem_Icc_of_mem_spectralBox hV j)
  have h2 : |g₁ xj xi - g₂ xj xi| ≤ δ :=
    hg xj (distinctEigenvalue_mem_Icc_of_mem_spectralBox hV j)
      xi (distinctEigenvalue_mem_Icc_of_mem_spectralBox hV i)
  have hrew : (1 / 2 : ℝ) * (g₁ xi xj - g₁ xj xi) - (1 / 2 : ℝ) * (g₂ xi xj - g₂ xj xi) =
      (1 / 2 : ℝ) * ((g₁ xi xj - g₂ xi xj) - (g₁ xj xi - g₂ xj xi)) := by ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |(g₁ xi xj - g₂ xi xj) - (g₁ xj xi - g₂ xj xi)|
      ≤ (1 / 2 : ℝ) * (|g₁ xi xj - g₂ xi xj| + |g₁ xj xi - g₂ xj xi|) := by
          gcongr; exact abs_sub _ _
    _ ≤ (1 / 2 : ℝ) * (δ + δ) := by gcongr
    _ = δ := by ring

/-- Operator-norm bound `‖eigenRelativeSpin g V D‖ ≤ M * ‖D‖` from bounded antisymmetrized
kernel values on the spectrum of `V`. -/
theorem norm_eigenRelativeSpin_le (g : ℝ → ℝ → ℝ) (V D : Sym3) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ i j : Fin (eigenIndex V), i ≠ j →
      |(1 / 2 : ℝ) * (g (distinctEigenvalue V i) (distinctEigenvalue V j) -
        g (distinctEigenvalue V j) (distinctEigenvalue V i))| ≤ M) :
    ‖(eigenRelativeSpin g V D : Mat3)‖ ≤ M * ‖(D : Mat3)‖ := by
  have h0 : (eigenRelativeSpin (fun _ _ ↦ 0) V D : Mat3) = 0 := by
    rw [coe_eigenRelativeSpin]; simp
  simpa only [h0, sub_zero] using
    norm_eigenRelativeSpin_sub_le g (fun _ _ ↦ 0) V D hM (fun i j hij ↦ by
      simpa only [sub_zero, mul_zero] using hg i j hij)

/-! ### Part 3: Polynomial Kernel Identity and Stone–Weierstrass Engine -/

/-- Exact matrix-polynomial identity for monomial spin kernels `g(x, y) = x ^ r * y ^ s`. -/
theorem coe_eigenRelativeSpin_pow_mul_pow (r s : ℕ) (V D : Sym3) :
    (eigenRelativeSpin (fun x y ↦ x ^ r * y ^ s) V D : Mat3) =
      (1 / 2 : ℝ) • ((V : Mat3) ^ r * (D : Mat3) * (V : Mat3) ^ s -
        (V : Mat3) ^ s * (D : Mat3) * (V : Mat3) ^ r) := by
  have hprod (a b : ℕ) : (V : Mat3) ^ a * (D : Mat3) * (V : Mat3) ^ b =
      ∑ i : Fin (eigenIndex V), ∑ j : Fin (eigenIndex V),
        (distinctEigenvalue V i ^ a * distinctEigenvalue V j ^ b) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
    rw [coe_pow_eq_sum_distinctEigenvalue_pow_smul_eigenProjection V a,
      coe_pow_eq_sum_distinctEigenvalue_pow_smul_eigenProjection V b,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  rw [hprod r s, hprod s r, ← Finset.sum_sub_distrib, coe_eigenRelativeSpin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : (distinctEigenvalue V i ^ r * distinctEigenvalue V i ^ s) •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) -
      (distinctEigenvalue V i ^ s * distinctEigenvalue V i ^ r) •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) = 0 := by
    rw [← sub_smul, show distinctEigenvalue V i ^ r * distinctEigenvalue V i ^ s -
      distinctEigenvalue V i ^ s * distinctEigenvalue V i ^ r = 0 by ring, zero_smul]
  rw [hdiag, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_smul, smul_smul]
  congr 1; ring

/-- Vanishing of `eigenRelativeSpin` for the zero kernel. -/
@[simp, grind =] theorem eigenRelativeSpin_zero_kernel (V D : Sym3) :
    eigenRelativeSpin (fun _ _ ↦ 0) V D = 0 := Subtype.ext <| by
  rw [coe_eigenRelativeSpin]; simp

/-- Additivity of `eigenRelativeSpin` in the scalar kernel `g`. -/
theorem eigenRelativeSpin_add_kernel (g₁ g₂ : ℝ → ℝ → ℝ) (V D : Sym3) :
    eigenRelativeSpin (fun x y ↦ g₁ x y + g₂ x y) V D =
      eigenRelativeSpin g₁ V D + eigenRelativeSpin g₂ V D := Subtype.ext <| by
  rw [AddSubgroup.coe_add, coe_eigenRelativeSpin, coe_eigenRelativeSpin, coe_eigenRelativeSpin,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul]
  congr 1; ring

/-- Homogeneity of `eigenRelativeSpin` under scalar multiplication of the kernel `g`. -/
theorem eigenRelativeSpin_smul_kernel (c : ℝ) (g : ℝ → ℝ → ℝ) (V D : Sym3) :
    eigenRelativeSpin (fun x y ↦ c * g x y) V D = c • eigenRelativeSpin g V D := Subtype.ext <| by
  rw [coe_smul_skew3, coe_eigenRelativeSpin, coe_eigenRelativeSpin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]
  congr 1; ring

/-- Global continuity of `(V, D) ↦ eigenRelativeSpin (fun x y ↦ x ^ r * y ^ s) V D`. -/
theorem continuous_eigenRelativeSpin_pow_mul_pow (r s : ℕ) :
    Continuous fun p : Sym3 × Sym3 ↦
      eigenRelativeSpin (fun x y ↦ x ^ r * y ^ s) p.1 p.2 := by
  refine continuous_induced_rng.mpr ?_
  have hfn : (fun p : Sym3 × Sym3 ↦
      (eigenRelativeSpin (fun x y ↦ x ^ r * y ^ s) p.1 p.2 : Mat3)) =
      fun p : Sym3 × Sym3 ↦
        (1 / 2 : ℝ) • ((p.1 : Mat3) ^ r * (p.2 : Mat3) * (p.1 : Mat3) ^ s -
          (p.1 : Mat3) ^ s * (p.2 : Mat3) * (p.1 : Mat3) ^ r) :=
    funext fun p ↦ coe_eigenRelativeSpin_pow_mul_pow r s p.1 p.2
  change Continuous fun p : Sym3 × Sym3 ↦
    (eigenRelativeSpin (fun x y ↦ x ^ r * y ^ s) p.1 p.2 : Mat3)
  rw [hfn]
  have h1 : Continuous fun p : Sym3 × Sym3 ↦ (p.1 : Mat3) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Sym3 × Sym3 ↦ (p.2 : Mat3) :=
    continuous_subtype_val.comp continuous_snd
  exact (continuous_const (y := (1 / 2 : ℝ))).smul
    ((((h1.pow r).mul h2).mul (h1.pow s)).sub (((h1.pow s).mul h2).mul (h1.pow r)))

private noncomputable def polyKernelSubalgebra : Subalgebra ℝ C(ℝ × ℝ, ℝ) :=
  Algebra.adjoin ℝ {ContinuousMap.fst, ContinuousMap.snd}

private lemma separatesPoints_polyKernelSubalgebra : polyKernelSubalgebra.SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
    refine ⟨(ContinuousMap.snd : ℝ × ℝ → ℝ),
      ⟨ContinuousMap.snd, Algebra.subset_adjoin (by simp), rfl⟩, h2⟩
  · refine ⟨(ContinuousMap.fst : ℝ × ℝ → ℝ),
      ⟨ContinuousMap.fst, Algebra.subset_adjoin (by simp), rfl⟩, h1⟩

private lemma exists_pow_mul_pow_of_mem_submonoid {m : C(ℝ × ℝ, ℝ)}
    (hm : m ∈ Submonoid.closure
      ({ContinuousMap.fst, ContinuousMap.snd} : Set C(ℝ × ℝ, ℝ))) :
    ∃ r s : ℕ, ∀ x y : ℝ, m (x, y) = x ^ r * y ^ s := by
  induction hm using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with rfl | rfl
    · exact ⟨1, 0, fun x y ↦ by simp⟩
    · exact ⟨0, 1, fun x y ↦ by simp⟩
  | one => exact ⟨0, 0, fun x y ↦ by simp⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨r₁, s₁, hf⟩ := ihf
    obtain ⟨r₂, s₂, hg⟩ := ihg
    refine ⟨r₁ + r₂, s₁ + s₂, fun x y ↦ ?_⟩
    simp only [ContinuousMap.mul_apply, hf x y, hg x y, pow_add]
    ring

private lemma continuous_eigenRelativeSpin_of_mem_polyKernelSubalgebra {q : C(ℝ × ℝ, ℝ)}
    (hq : q ∈ polyKernelSubalgebra) :
    Continuous fun p : Sym3 × Sym3 ↦ eigenRelativeSpin (fun x y ↦ q (x, y)) p.1 p.2 := by
  have hspan : q ∈ Submodule.span ℝ
      (Submonoid.closure ({ContinuousMap.fst, ContinuousMap.snd} : Set C(ℝ × ℝ, ℝ)) :
        Set C(ℝ × ℝ, ℝ)) := by
    rw [← Algebra.adjoin_eq_span]; exact hq
  clear hq
  induction hspan using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨r, s, hrs⟩ := exists_pow_mul_pow_of_mem_submonoid hm
    have hfun : (fun x y ↦ m (x, y)) = fun x y ↦ x ^ r * y ^ s :=
      funext fun x ↦ funext fun y ↦ hrs x y
    simpa only [hfun] using continuous_eigenRelativeSpin_pow_mul_pow r s
  | zero =>
    simpa only [ContinuousMap.zero_apply, eigenRelativeSpin_zero_kernel] using continuous_const
  | add f g _ _ ihf ihg =>
    have hadd : (fun p : Sym3 × Sym3 ↦
        eigenRelativeSpin (fun x y ↦ (f + g) (x, y)) p.1 p.2) =
        fun p ↦ eigenRelativeSpin (fun x y ↦ f (x, y)) p.1 p.2 +
          eigenRelativeSpin (fun x y ↦ g (x, y)) p.1 p.2 :=
      funext fun p ↦ eigenRelativeSpin_add_kernel _ _ p.1 p.2
    rw [hadd]
    exact ihf.add ihg
  | smul c f _ ihf =>
    have hsmul : (fun p : Sym3 × Sym3 ↦
        ((eigenRelativeSpin (fun x y ↦ (c • f) (x, y)) p.1 p.2 : Skew3) : Mat3)) =
        fun p : Sym3 × Sym3 ↦ c • ((eigenRelativeSpin (fun x y ↦ f (x, y)) p.1 p.2 : Skew3) :
          Mat3) := funext fun p ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, eigenRelativeSpin_smul_kernel,
        coe_smul_skew3]
    exact continuous_induced_rng.mpr (by
      change Continuous fun p : Sym3 × Sym3 ↦
        ((eigenRelativeSpin (fun x y ↦ (c • f) (x, y)) p.1 p.2 : Skew3) : Mat3)
      rw [hsmul]
      exact (continuous_const (y := c)).smul (continuous_subtype_val.comp ihf))

private noncomputable def clampKernelCont {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    C(ℝ × ℝ, ℝ) where
  toFun p := g (max a (min b p.1)) (max a (min b p.2))
  continuous_toFun := by
    have hmap : Continuous fun p : ℝ × ℝ ↦ (max a (min b p.1), max a (min b p.2)) :=
      (continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_const.max (continuous_const.min continuous_snd))
    refine hg.comp_continuous hmap fun p ↦ ⟨⟨le_max_left a _, ?_⟩, ⟨le_max_left a _, ?_⟩⟩
    · exact max_le hab (min_le_left b p.1)
    · exact max_le hab (min_le_left b p.2)

private lemma clampKernelCont_apply_of_mem {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    clampKernelCont hab hg (x, y) = g x y := by
  change g (max a (min b x)) (max a (min b y)) = g x y
  rw [min_eq_right hx.2, max_eq_right hx.1, min_eq_right hy.2, max_eq_right hy.1]

/-- Joint continuity of `(V, D) ↦ eigenRelativeSpin g V D` on `spectralBox a b × Set.univ`
whenever `g` is continuous on `[a, b] × [a, b]`. -/
theorem continuousOn_eigenRelativeSpin_spectralBox {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun p : Sym3 × Sym3 ↦ eigenRelativeSpin g p.1 p.2)
      (spectralBox a b ×ˢ Set.univ) := by
  intro ⟨V₀, D₀⟩ ⟨hV₀, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let M : ℝ := ‖(D₀ : Mat3)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := ε / (3 * M)
  have hδ : 0 < δ := by positivity
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨q, hq_mem, hq_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separatesPoints_polyKernelSubalgebra (clampKernelCont hab hg) hK hδ
  have hq_cont := continuous_eigenRelativeSpin_of_mem_polyKernelSubalgebra hq_mem
  have hq_nhds : ∀ᶠ p : Sym3 × Sym3 in nhds (V₀, D₀),
      dist (eigenRelativeSpin (fun x y ↦ q (x, y)) p.1 p.2)
        (eigenRelativeSpin (fun x y ↦ q (x, y)) V₀ D₀) < ε / 3 :=
    Metric.tendsto_nhds.mp (hq_cont.continuousAt (x := (V₀, D₀))).tendsto (ε / 3) (by positivity)
  have hbox_nhds : ∀ᶠ p : Sym3 × Sym3 in nhds (V₀, D₀), p.1 ∈ spectralBox a b :=
    continuousAt_fst.eventually ((isOpen_spectralBox a b).mem_nhds hV₀)
  have hnorm_nhds : ∀ᶠ p : Sym3 × Sym3 in nhds (V₀, D₀), ‖(p.2 : Mat3)‖ < M :=
    ((continuous_subtype_val.comp continuous_snd).norm.continuousAt (x := (V₀, D₀))).eventually
      (isOpen_Iio.mem_nhds (show ‖((V₀, D₀).2 : Mat3)‖ < M from lt_add_one ‖(D₀ : Mat3)‖))
  filter_upwards [hq_nhds, hbox_nhds, hnorm_nhds] with p hpq hpV hpD
  have hq_box : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x y - q (x, y)| ≤ δ :=
    fun x hx y hy ↦ by
      rw [abs_sub_comm, ← Real.norm_eq_abs, ← clampKernelCont_apply_of_mem hab hg hx hy]
      exact (hq_approx (x, y) ⟨hx, hy⟩).le
  have hd1 : dist (eigenRelativeSpin g p.1 p.2)
      (eigenRelativeSpin (fun x y ↦ q (x, y)) p.1 p.2) ≤ ε / 3 := by
    refine (dist_eigenRelativeSpin_le_of_mem_spectralBox _ _ hpV p.2 hδ.le hq_box).trans ?_
    calc δ * ‖(p.2 : Mat3)‖ ≤ δ * M := by gcongr
      _ = ε / 3 := by dsimp [δ]; field_simp [hM.ne']
  have hd3 : dist (eigenRelativeSpin (fun x y ↦ q (x, y)) V₀ D₀)
      (eigenRelativeSpin g V₀ D₀) ≤ ε / 3 := by
    rw [dist_comm]
    refine (dist_eigenRelativeSpin_le_of_mem_spectralBox _ _ hV₀ D₀ hδ.le hq_box).trans ?_
    have hD0 : ‖(D₀ : Mat3)‖ ≤ M := by dsimp [M]; linarith
    calc δ * ‖(D₀ : Mat3)‖ ≤ δ * M := by gcongr
      _ = ε / 3 := by dsimp [δ]; field_simp [hM.ne']
  exact (dist_triangle4 (eigenRelativeSpin g p.1 p.2)
    (eigenRelativeSpin (fun x y ↦ q (x, y)) p.1 p.2)
    (eigenRelativeSpin (fun x y ↦ q (x, y)) V₀ D₀)
    (eigenRelativeSpin g V₀ D₀)).trans_lt (by linarith)

/-! ### Part 4: Korobeynikov (2011) Theorem 2.2 -/

/-- **Korobeynikov (2011) Theorem 2.2 (joint form)**: whenever `g` is continuous on `(0, ∞)²`,
`(V, D) ↦ eigenRelativeSpin g V D` is continuous on `SymPosDef3 × Sym3`. -/
theorem continuousOn_eigenRelativeSpin {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ContinuousOn (fun p : Sym3 × Sym3 ↦ eigenRelativeSpin g p.1 p.2)
      (SymPosDef3 ×ˢ Set.univ) := by
  intro ⟨V₀, D₀⟩ ⟨hV₀, _⟩
  obtain ⟨a, b, ha_pos, hab, hV₀_box, _⟩ := exists_spectralBox_mem hV₀
  have hIcc_sub : Set.Icc a b ×ˢ Set.Icc a b ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    Set.prod_mono (fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1)
      (fun _ hy ↦ lt_of_lt_of_le ha_pos hy.1)
  have hbox := continuousOn_eigenRelativeSpin_spectralBox hab.le (hg.mono hIcc_sub)
  have hcontAt := hbox.continuousAt
    ((isOpen_spectralBox a b).prod isOpen_univ |>.mem_nhds ⟨hV₀_box, Set.mem_univ D₀⟩)
  exact hcontAt.continuousWithinAt

/-- **Korobeynikov (2011) Theorem 2.2 (fixed `D`)**: for continuous `g` on `(0, ∞)²` and any
`D : Sym3`, `V ↦ eigenRelativeSpin g V D` is continuous on `SymPosDef3`. -/
theorem continuousOn_eigenRelativeSpin_left {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0)) (D : Sym3) :
    ContinuousOn (fun V ↦ eigenRelativeSpin g V D) SymPosDef3 :=
  (continuousOn_eigenRelativeSpin hg).comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hV ↦ ⟨hV, Set.mem_univ D⟩

/-- **Korobeynikov (2011) Theorem 2.2 (parameter-dependent form, Remark 3.4)**: whenever
`(V, x, y) ↦ g V x y` is continuous on `SymPosDef3 × (0, ∞)²`,
`(V, D) ↦ eigenRelativeSpin (g V) V D` is continuous on `SymPosDef3 × Sym3`. -/
theorem continuousOn_eigenRelativeSpin_dep {g : Sym3 → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : Sym3 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (SymPosDef3 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0))) :
    ContinuousOn (fun p : Sym3 × Sym3 ↦ eigenRelativeSpin (g p.1) p.1 p.2)
      (SymPosDef3 ×ˢ Set.univ) := by
  intro ⟨V₀, D₀⟩ ⟨hV₀, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨a, b, ha_pos, _, hV₀_box, _⟩ := exists_spectralBox_mem hV₀
  let M : ℝ := ‖(D₀ : Mat3)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := by positivity
  have hg_V₀ : ContinuousOn (fun z : ℝ × ℝ ↦ g V₀ z.1 z.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hV₀, hz⟩
  have hcont_V₀ : ContinuousOn (fun p : Sym3 × Sym3 ↦ eigenRelativeSpin (g V₀) p.1 p.2)
      (SymPosDef3 ×ˢ Set.univ) :=
    continuousOn_eigenRelativeSpin hg_V₀
  have h2_nhds : ∀ᶠ p : Sym3 × Sym3 in nhds (V₀, D₀),
      dist (eigenRelativeSpin (g V₀) p.1 p.2) (eigenRelativeSpin (g V₀) V₀ D₀) < ε / 2 :=
    Metric.tendsto_nhds.mp (hcont_V₀.continuousAt
      ((isOpen_symPosDef3.prod isOpen_univ).mem_nhds ⟨hV₀, Set.mem_univ D₀⟩)).tendsto
      (ε / 2) (by positivity)
  let O : Set (Sym3 × ℝ × ℝ) := SymPosDef3 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0)
  have hO_open : IsOpen O := isOpen_symPosDef3.prod (isOpen_Ioi.prod isOpen_Ioi)
  have hdiff_cont :
      ContinuousOn (fun q : Sym3 × ℝ × ℝ ↦ |g q.1 q.2.1 q.2.2 - g V₀ q.2.1 q.2.2|) O :=
    (hg.sub (hg_V₀.comp continuousOn_snd fun _ hq ↦ hq.2)).abs
  let n : Set (Sym3 × ℝ × ℝ) :=
    O ∩ (fun q : Sym3 × ℝ × ℝ ↦ |g q.1 q.2.1 q.2.2 - g V₀ q.2.1 q.2.2|) ⁻¹' Set.Iio δ
  have hn_open : IsOpen n := hdiff_cont.isOpen_inter_preimage hO_open isOpen_Iio
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    Set.prod_mono (fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1)
      (fun _ hy ↦ lt_of_lt_of_le ha_pos hy.1)
  have htube_sub : ({V₀} : Set Sym3) ×ˢ K ⊆ n := by
    rintro ⟨V, z⟩ ⟨rfl, hz⟩
    exact ⟨⟨hV₀, hK_sub hz⟩, by simp [hδ]⟩
  obtain ⟨u, _, hu_open, _, hV₀_u, hK_v, huv_n⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hn_open htube_sub
  have hu_nhds : ∀ᶠ p : Sym3 × Sym3 in nhds (V₀, D₀), p.1 ∈ u :=
    continuousAt_fst.eventually (hu_open.mem_nhds (hV₀_u rfl))
  have hbox_nhds : ∀ᶠ p : Sym3 × Sym3 in nhds (V₀, D₀), p.1 ∈ spectralBox a b :=
    continuousAt_fst.eventually ((isOpen_spectralBox a b).mem_nhds hV₀_box)
  have hnorm_nhds : ∀ᶠ p : Sym3 × Sym3 in nhds (V₀, D₀), ‖(p.2 : Mat3)‖ < M :=
    ((continuous_subtype_val.comp continuous_snd).norm.continuousAt (x := (V₀, D₀))).eventually
      (isOpen_Iio.mem_nhds (show ‖((V₀, D₀).2 : Mat3)‖ < M from lt_add_one ‖(D₀ : Mat3)‖))
  filter_upwards [h2_nhds, hu_nhds, hbox_nhds, hnorm_nhds] with p hp2 hpu hpbox hpD
  have hbox_g : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g p.1 x y - g V₀ x y| ≤ δ := by
    intro x hx y hy
    have hmem : (p.1, (x, y)) ∈ n := huv_n ⟨hpu, hK_v ⟨hx, hy⟩⟩
    exact hmem.2.le
  have hp1 : dist (eigenRelativeSpin (g p.1) p.1 p.2)
      (eigenRelativeSpin (g V₀) p.1 p.2) ≤ ε / 2 := by
    refine (dist_eigenRelativeSpin_le_of_mem_spectralBox _ _ hpbox p.2 hδ.le hbox_g).trans ?_
    calc δ * ‖(p.2 : Mat3)‖ ≤ δ * M := by gcongr
      _ = ε / 2 := by dsimp [δ]; field_simp [hM.ne']
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Fixed-`D` parameter-dependent form of Korobeynikov (2011) Theorem 2.2 (Remark 3.4). -/
theorem continuousOn_eigenRelativeSpin_dep_left {g : Sym3 → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : Sym3 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (SymPosDef3 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0))) (D : Sym3) :
    ContinuousOn (fun V ↦ eigenRelativeSpin (g V) V D) SymPosDef3 :=
  (continuousOn_eigenRelativeSpin_dep hg).comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hV ↦ ⟨hV, Set.mem_univ D⟩

/-- Continuity of the symmetric matrix square root `B ↦ leftStretchOfSym3 B = √B` on
`SymPosDef3`. -/
theorem continuousOn_leftStretchOfSym3 : ContinuousOn leftStretchOfSym3 SymPosDef3 := by
  have hsqrt_cd : ContDiffOn ℝ 1 Real.sqrt (Set.Ioi 0) := fun x hx ↦
    (Real.contDiffAt_sqrt (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
  have hcont_primary : ContinuousOn (primarySymFun Real.sqrt) SymPosDef3 := fun B hB ↦
    (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hsqrt_cd
      (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).continuousAt.continuousWithinAt
  refine hcont_primary.congr fun B hB ↦ Subtype.ext ?_
  rw [coe_leftStretchOfSym3, coe_primarySymFun_sqrt (mem_symPosSemidef3_of_mem_symPosDef3 hB)]

/-- Continuity of `B ↦ eigenRelativeSpin g (leftStretchOfSym3 B) D` on `SymPosDef3` for any
continuous kernel `g` on `(0, ∞)²`. -/
theorem continuousOn_eigenRelativeSpin_left_of_continuousOn_symPosDef3 {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0)) (D : Sym3) :
    ContinuousOn (fun B ↦ eigenRelativeSpin g (leftStretchOfSym3 B) D) SymPosDef3 :=
  (continuousOn_eigenRelativeSpin_left hg D).comp continuousOn_leftStretchOfSym3
    fun B hB ↦ (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB

/-! ### Part 5: Classical Rates, Aifantis Rates, and Gurtin–Spear Discontinuity -/

/-- Global continuity of the Zaremba–Jaumann relative spin `(V, D) ↦ Υ̃^{ZJ}(V, D) = 0`. -/
theorem continuous_eigenRelativeSpin_zjSpinKernel :
    Continuous fun p : Sym3 × Sym3 ↦ eigenRelativeSpin zjSpinKernel p.1 p.2 := by
  have h0 : (fun p : Sym3 × Sym3 ↦ eigenRelativeSpin zjSpinKernel p.1 p.2) = fun _ ↦ 0 :=
    funext fun p ↦ eigenRelativeSpin_zjSpinKernel p.1 p.2
  rw [h0]
  exact continuous_const

/-- Continuity of the Green–Naghdi relative spin `(V, D) ↦ Υ̃^{GN}(V, D)` on
`SymPosDef3 × Sym3`. -/
theorem continuousOn_eigenRelativeSpin_gnSpinKernel :
    ContinuousOn (fun p : Sym3 × Sym3 ↦ eigenRelativeSpin gnSpinKernel p.1 p.2)
      (SymPosDef3 ×ˢ Set.univ) :=
  continuousOn_eigenRelativeSpin continuousOn_gnSpinKernel

/-- Continuity of `V ↦ Υ̃^{GN}(V, D)` on `SymPosDef3`. -/
theorem continuousOn_eigenRelativeSpin_left_gnSpinKernel (D : Sym3) :
    ContinuousOn (fun V ↦ eigenRelativeSpin gnSpinKernel V D) SymPosDef3 :=
  continuousOn_eigenRelativeSpin_left continuousOn_gnSpinKernel D

/-- Continuity of `B ↦ Υ̃^{GN}(√B, D)` on `SymPosDef3`. -/
theorem continuousOn_eigenRelativeSpin_left_gnSpinKernel_B (D : Sym3) :
    ContinuousOn (fun B ↦ eigenRelativeSpin gnSpinKernel (leftStretchOfSym3 B) D) SymPosDef3 :=
  continuousOn_eigenRelativeSpin_left_of_continuousOn_symPosDef3 continuousOn_gnSpinKernel D

/-- Continuity of the logarithmic relative spin `(V, D) ↦ Υ̃^{\log}(V, D)` on
`SymPosDef3 × Sym3`. -/
theorem continuousOn_eigenRelativeSpin_logSpinKernel :
    ContinuousOn (fun p : Sym3 × Sym3 ↦ eigenRelativeSpin logSpinKernel p.1 p.2)
      (SymPosDef3 ×ˢ Set.univ) :=
  continuousOn_eigenRelativeSpin continuousOn_logSpinKernel

/-- Continuity of `V ↦ Υ̃^{\log}(V, D)` on `SymPosDef3`. -/
theorem continuousOn_eigenRelativeSpin_left_logSpinKernel (D : Sym3) :
    ContinuousOn (fun V ↦ eigenRelativeSpin logSpinKernel V D) SymPosDef3 :=
  continuousOn_eigenRelativeSpin_left continuousOn_logSpinKernel D

/-- Continuity of `B ↦ Υ̃^{\log}(√B, D)` on `SymPosDef3`. -/
theorem continuousOn_eigenRelativeSpin_left_logSpinKernel_B (D : Sym3) :
    ContinuousOn (fun B ↦ eigenRelativeSpin logSpinKernel (leftStretchOfSym3 B) D) SymPosDef3 :=
  continuousOn_eigenRelativeSpin_left_of_continuousOn_symPosDef3 continuousOn_logSpinKernel D

private lemma sym3Sq_det_rpow_continuousAt {q : Sym3 × ℝ × ℝ} (hq : q.1 ∈ SymPosDef3) (p : ℝ) :
    ContinuousAt (fun r : Sym3 × ℝ × ℝ ↦ (sym3Sq r.1 : Mat3).det ^ p) q := by
  have hdet_pos : 0 < (sym3Sq q.1 : Mat3).det := by
    rw [coe_sym3Sq, Matrix.det_pow]
    exact pow_pos ((mem_symPosDef3_iff q.1).mp hq).det_pos 2
  have hdet_cont : ContinuousAt (fun r : Sym3 × ℝ × ℝ ↦ (sym3Sq r.1 : Mat3).det) q := by
    rw [show (fun r : Sym3 × ℝ × ℝ ↦ (sym3Sq r.1 : Mat3).det) =
      fun r : Sym3 × ℝ × ℝ ↦ ((r.1 : Mat3) ^ 2).det from
      funext fun r ↦ congrArg Matrix.det (coe_sym3Sq r.1)]
    exact ((continuous_subtype_val.comp continuous_fst).pow 2).matrix_det.continuousAt
  exact hdet_cont.rpow_const (Or.inl hdet_pos.ne')

private lemma snd_sq_sub_continuousAt (q : Sym3 × ℝ × ℝ) :
    ContinuousAt (fun r : Sym3 × ℝ × ℝ ↦ r.2.1 ^ 2 - r.2.2 ^ 2) q :=
  ((continuousAt_fst.comp continuousAt_snd).pow 2).sub
    ((continuousAt_snd.comp continuousAt_snd).pow 2)

/-- Continuity of the first Aifantis relative spin wrt `V ∈ SymPosDef3` (Remark 3.4). -/
theorem continuousOn_eigenRelativeSpin_aifantis1 (ζ : ℝ) (D : Sym3) :
    ContinuousOn (fun V ↦ eigenRelativeSpin (aifantis1SpinKernel ζ (sym3Sq V)) V D)
      SymPosDef3 := by
  refine continuousOn_eigenRelativeSpin_dep_left ?_ D
  intro q hq
  simp only [aifantis1SpinKernel_apply]
  have hdet_pos : 0 < (sym3Sq q.1 : Mat3).det := by
    rw [coe_sym3Sq, Matrix.det_pow]; exact pow_pos ((mem_symPosDef3_iff q.1).mp hq.1).det_pos 2
  have hrpow_ne : (sym3Sq q.1 : Mat3).det ^ (1 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hdet_pos _).ne'
  exact ((continuousAt_const.div (sym3Sq_det_rpow_continuousAt hq.1 (1 / 3)) hrpow_ne).mul
    (snd_sq_sub_continuousAt q)).continuousWithinAt

/-- Continuity of the first Aifantis relative spin `B ↦ Υ̃^{\Aif,1}(B, D)` on `SymPosDef3`. -/
theorem continuousOn_aifantisRelativeSpin_aifantis1 (ζ : ℝ) (D : Sym3) :
    ContinuousOn (fun B ↦ aifantisRelativeSpin ζ aifantisIsoStress1 B D) SymPosDef3 := by
  have hcomp : ContinuousOn
      (fun B ↦ eigenRelativeSpin (aifantis1SpinKernel ζ (sym3Sq (leftStretchOfSym3 B)))
        (leftStretchOfSym3 B) D) SymPosDef3 :=
    (continuousOn_eigenRelativeSpin_aifantis1 ζ D).comp continuousOn_leftStretchOfSym3
      fun B hB ↦ (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
  refine hcomp.congr fun B hB ↦ ?_
  dsimp only
  have hsq : sym3Sq (leftStretchOfSym3 B) = B := Subtype.ext
    ((coe_sym3Sq (leftStretchOfSym3 B)).trans (leftStretchOfSym3_sq_of_mem_symPosDef3 hB))
  rw [aifantisRelativeSpin_one_eq_eigenRelativeSpin ζ hB D, hsq]

/-- Continuity of the second Aifantis relative spin wrt `V ∈ SymPosDef3` (Remark 3.4). -/
theorem continuousOn_eigenRelativeSpin_aifantis2 (ζ : ℝ) (D : Sym3) :
    ContinuousOn (fun V ↦ eigenRelativeSpin (aifantis2SpinKernel ζ (sym3Sq V)) V D)
      SymPosDef3 := by
  refine continuousOn_eigenRelativeSpin_dep_left ?_ D
  intro q hq
  simp only [aifantis2SpinKernel_apply]
  have hx_ne : q.2.1 ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_Ioi.mp hq.2.1).ne'
  have hy_ne : q.2.2 ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_Ioi.mp hq.2.2).ne'
  have hdiff2 : ContinuousAt (fun r : Sym3 × ℝ × ℝ ↦ (r.2.2 ^ 2)⁻¹ - (r.2.1 ^ 2)⁻¹) q :=
    (((continuousAt_snd.comp continuousAt_snd).pow 2).inv₀ hy_ne).sub
      (((continuousAt_fst.comp continuousAt_snd).pow 2).inv₀ hx_ne)
  exact (continuousAt_const.mul
    (((sym3Sq_det_rpow_continuousAt hq.1 (-(1 / 3))).mul (snd_sq_sub_continuousAt q)).add
      ((sym3Sq_det_rpow_continuousAt hq.1 (1 / 3)).mul hdiff2))).continuousWithinAt

/-- Continuity of the second Aifantis relative spin `B ↦ Υ̃^{\Aif,2}(B, D)` on `SymPosDef3`. -/
theorem continuousOn_aifantisRelativeSpin_aifantis2 (ζ : ℝ) (D : Sym3) :
    ContinuousOn (fun B ↦ aifantisRelativeSpin ζ aifantisIsoStress2 B D) SymPosDef3 := by
  have hcomp : ContinuousOn
      (fun B ↦ eigenRelativeSpin (aifantis2SpinKernel ζ (sym3Sq (leftStretchOfSym3 B)))
        (leftStretchOfSym3 B) D) SymPosDef3 :=
    (continuousOn_eigenRelativeSpin_aifantis2 ζ D).comp continuousOn_leftStretchOfSym3
      fun B hB ↦ (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
  refine hcomp.congr fun B hB ↦ ?_
  dsimp only
  have hsq : sym3Sq (leftStretchOfSym3 B) = B := Subtype.ext
    ((coe_sym3Sq (leftStretchOfSym3 B)).trans (leftStretchOfSym3_sq_of_mem_symPosDef3 hB))
  rw [aifantisRelativeSpin_two_eq_eigenRelativeSpin ζ hB D, hsq]

/-- Discontinuity of the Gurtin–Spear relative spin `V ↦ Υ̃^{GS}(V, D₀)` at `V = I` (`sym3One`)
for `D₀ = sym6CoordInv (Pi.single 3 1)`. -/
theorem not_continuousAt_eigenRelativeSpin_gsSpinKernel_sym3One :
    ¬ ContinuousAt (fun V ↦ eigenRelativeSpin gsSpinKernel V (sym6CoordInv (Pi.single 3 1)))
      sym3One := by
  intro hc
  let D₀ : Sym3 := sym6CoordInv (Pi.single 3 1)
  let V : ℝ → Sym3 := fun t ↦ diagSym3 ![1 + t, 1, 1]
  have hV_cont : Continuous V := by
    refine continuous_induced_rng.mpr ?_
    change Continuous fun t : ℝ ↦ (V t : Mat3)
    have hcoe : (fun t : ℝ ↦ (V t : Mat3)) = fun t : ℝ ↦ Matrix.diagonal ![1 + t, 1, 1] :=
      funext fun t ↦ coe_diagSym3 _
    rw [hcoe]
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · exact (continuous_const.add continuous_id).congr fun t ↦
          (Matrix.diagonal_apply_eq ![1 + t, 1, 1] 0).symm
      · exact continuous_const.congr fun t ↦
          (Matrix.diagonal_apply_eq ![1 + t, 1, 1] 1).symm
      · exact continuous_const.congr fun t ↦
          (Matrix.diagonal_apply_eq ![1 + t, 1, 1] 2).symm
    · exact continuous_const.congr fun t ↦ (Matrix.diagonal_apply_ne ![1 + t, 1, 1] hij).symm
  have hV0 : V 0 = sym3One := Subtype.ext <| by
    rw [coe_diagSym3, coe_sym3One]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcomp : ContinuousAt (fun t : ℝ ↦ ((eigenRelativeSpin gsSpinKernel (V t) D₀ : Mat3)) 0 1)
      0 := by
    have hent : Continuous fun S : Skew3 ↦ (S : Mat3) 0 1 :=
      (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
    have hV_tend : Filter.Tendsto V (nhds 0) (nhds sym3One) := by
      simpa only [hV0] using (hV_cont.continuousAt (x := 0)).tendsto
    have hspin_tend : Filter.Tendsto (fun t : ℝ ↦ eigenRelativeSpin gsSpinKernel (V t) D₀)
        (nhds 0) (nhds (eigenRelativeSpin gsSpinKernel (V 0) D₀)) := by
      change Filter.Tendsto
        ((fun V ↦ eigenRelativeSpin gsSpinKernel V (sym6CoordInv (Pi.single 3 1))) ∘ V)
        (nhds 0) (nhds (eigenRelativeSpin gsSpinKernel (V 0) (sym6CoordInv (Pi.single 3 1))))
      rw [hV0]
      exact hc.tendsto.comp hV_tend
    exact (hent.continuousAt (x := eigenRelativeSpin gsSpinKernel (V 0) D₀)).tendsto.comp
      hspin_tend
  have hval0 : ((eigenRelativeSpin gsSpinKernel (V 0) D₀ : Mat3)) 0 1 = 0 := by
    rw [hV0]
    have h1_diag : (sym3One : Mat3) = ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) *
        Matrix.diagonal (fun _ ↦ (1 : ℝ)) *
        ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ := by
      rw [coe_sym3One, OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.diagonal_one]
    have hev := conj_transpose_eigenRelativeSpin_apply gsSpinKernel h1_diag D₀ 0 1
    simp only [OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      ↓reduceIte] at hev
    exact hev
  rw [ContinuousAt, hval0] at hcomp
  have hcomp_nhds : ∀ᶠ t : ℝ in nhds 0,
      dist ((eigenRelativeSpin gsSpinKernel (V t) D₀ : Mat3) 0 1) 0 < 1 / 2 :=
    Metric.tendsto_nhds.mp hcomp (1 / 2) (by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hcomp_nhds
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith
  have hV_diag : (V t : Mat3) = ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) *
      Matrix.diagonal ![1 + t, 1, 1] *
      ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ := by
    simp [V, coe_diagSym3]
  have hev := conj_transpose_eigenRelativeSpin_apply gsSpinKernel hV_diag D₀ 0 1
  simp only [OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hev
  have hne : (1 + t : ℝ) ≠ 1 := by linarith
  have hD01 : (D₀ : Mat3) 0 1 = 1 := by simp [D₀, coe_sym6CoordInv]
  rw [show (![1 + t, 1, 1] : Fin 3 → ℝ) 0 = 1 + t from rfl,
    show (![1 + t, 1, 1] : Fin 3 → ℝ) 1 = 1 from rfl,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, hD01, mul_one] at hev
  have hanti := ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_gsSpinKernel).1
    (1 + t) (by linarith) 1 zero_lt_one
  have hgs_lt : ((eigenRelativeSpin gsSpinKernel (V t) D₀ : Mat3)) 0 1 < -1 := by
    rw [hev, hanti, show (1 / 2 : ℝ) * (gsSpinKernel (1 + t) 1 - -gsSpinKernel (1 + t) 1) =
      gsSpinKernel (1 + t) 1 by ring, gsSpinKernel_apply, ite_eq_right hne]
    have hden_neg : (1 : ℝ) ^ 2 - (1 + t) ^ 2 < 0 := by nlinarith
    rw [lt_neg, ← div_neg, lt_div_iff₀ (neg_pos.mpr hden_neg)]
    nlinarith
  have hfar := hδ ht_dist
  rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)] at hfar
  linarith

/-- Non-continuity of `V ↦ Υ̃^{GS}(V, D₀)` on `SymPosDef3`. -/
theorem not_continuousOn_eigenRelativeSpin_gsSpinKernel_symPosDef3 :
    ¬ ContinuousOn (fun V ↦ eigenRelativeSpin gsSpinKernel V (sym6CoordInv (Pi.single 3 1)))
      SymPosDef3 := fun hc ↦
  not_continuousAt_eigenRelativeSpin_gsSpinKernel_sym3One
    (hc.continuousAt (isOpen_symPosDef3.mem_nhds sym3One_mem_symPosDef3))

end Papers.arxiv_2409_19707
