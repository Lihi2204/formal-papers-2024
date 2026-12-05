module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, "Closing the duality
   gap of the generalized trace ratio problem", arXiv:2411.09187,
   https://arxiv.org/abs/2411.09187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2411_09187.Defs
public import Papers.arxiv_2411_09187.SpectralBounds

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Lagrangian Duality Gaps for `(GTRP)`, `(GR)`, and `(GS)`

This module formalizes the Lagrangian dual value of the generalized trace ratio problem `(GTRP)`
and its redundant-constraint reformulation `(GR)`, strong duality for the one-dimensional case
`(GRQ1)`, the necessary and sufficient eigenvector characterization for zero duality gap of
`(GTRP)` and `(GR)` (together with an explicit counterexample to the universal quantifier in the
source statement), and the worked `2 × 2` example exhibiting a strictly positive duality gap for the
scaled formulation `(GS)`.

## Main declarations

- **Unconstrained generalized Rayleigh quotient and dual values**:
  `Papers.arxiv_2411_09187.traceRatioObj_le_maxRealEig`,
  `Papers.arxiv_2411_09187.exists_ne_zero_traceRatioObj_eq_maxRealEig`,
  `Papers.arxiv_2411_09187.gtrpValue_le_maxRealEig`,
  `Papers.arxiv_2411_09187.gtrpDualValue_eq_maxRealEig`,
  `Papers.arxiv_2411_09187.grDualValue_eq_maxRealEig`.
- **One-dimensional `(GRQ1)` strong duality**:
  `Papers.arxiv_2411_09187.grq1_value_eq_maxRealEig`,
  `Papers.arxiv_2411_09187.grq1_zero_duality_gap`.
- **Zero duality gap characterization and counterexample**:
  `Papers.arxiv_2411_09187.zero_duality_gap_iff_exists_eigenvector`,
  `Papers.arxiv_2411_09187.gr_zero_duality_gap_iff_exists_eigenvector`,
  `Papers.arxiv_2411_09187.th6_forall_counterexample`,
  `Papers.arxiv_2411_09187.not_th6_forall`.
- **Worked positive duality gap example for `(GS)`**:
  `Papers.arxiv_2411_09187.gsExampleG`, `Papers.arxiv_2411_09187.gsExampleG_def`,
  `Papers.arxiv_2411_09187.gsExampleG_apply`,
  `Papers.arxiv_2411_09187.gsExampleA`, `Papers.arxiv_2411_09187.gsExampleA_def`,
  `Papers.arxiv_2411_09187.gsExampleA_apply`,
  `Papers.arxiv_2411_09187.gsExampleB`, `Papers.arxiv_2411_09187.gsExampleB_def`,
  `Papers.arxiv_2411_09187.gsExampleB_apply`,
  `Papers.arxiv_2411_09187.gs_example_primal`,
  `Papers.arxiv_2411_09187.gs_example_dual`,
  `Papers.arxiv_2411_09187.gs_example_positive_duality_gap`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.09187`), Section 3:
- Section 3.1 (`\label{thDGTRP}`): `traceRatioObj_le_maxRealEig`,
  `exists_ne_zero_traceRatioObj_eq_maxRealEig`, `gtrpValue_le_maxRealEig`,
  `gtrpDualValue_eq_maxRealEig`.
- Section 3.1 (`\label{dGR}`): `grDualValue_eq_maxRealEig`.
- Section 3.1 (`\label{ex1}`): `grq1_value_eq_maxRealEig`, `grq1_zero_duality_gap`.
- Section 3.1 (`\label{th6}`): `zero_duality_gap_iff_exists_eigenvector`,
  `gr_zero_duality_gap_iff_exists_eigenvector`, `th6_forall_counterexample`, `not_th6_forall`.
- Section 3.2 (`Example 2`, lines 950–1026): `gsExampleG`, `gsExampleA`, `gsExampleB`,
  `gs_example_primal`, `gs_example_dual`, `gs_example_positive_duality_gap`.

## Formalization notes

In Section 3.1 (`\label{th6}`, line 878 of `main.tex`), the
zero-duality-gap characterization for `(GTRP)` and `(GR)` states that there is no Lagrangian
duality gap if and only if *any* (all) unit eigenvectors $\mathrm{vec}(\hat{X})$ corresponding to
$\lambda_{\max}(I_p \otimes (A^{-1} B))$ satisfy $\hat{X}^\top \hat{X} = \frac{1}{p} I_p$.
The true necessary and sufficient condition is that *there exists* a unit eigenvector
$\mathrm{vec}(\hat{X})$ of $I_p \otimes (A^{-1} B)$ with eigenvalue
$\lambda_{\max}(I_p \otimes (A^{-1} B))$ satisfying $\hat{X}^\top \hat{X} = \frac{1}{p} I_p$
(`zero_duality_gap_iff_exists_eigenvector`, `gr_zero_duality_gap_iff_exists_eigenvector`). For
$n = p = 2$ and $G = A = B = I_2$, strong duality holds for both `(GTRP)` and `(GR)` while the
unit eigenvector $\hat{X} = E_{00}$ satisfies $\hat{X}^\top \hat{X} \neq \frac{1}{2} I_2$
(`th6_forall_counterexample`, `not_th6_forall`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09187

open scoped Matrix Kronecker MatrixOrder

/-! ### 1. Unconstrained Generalized Rayleigh Quotient and `(GTRP)` / `(GR)` Dual Values -/

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrix_entry {n p : ℕ} (i : Fin n) (j : Fin p) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_trace_mul_transpose_mul {n p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ (G * Xᵀ * M * X).trace) := by
  refine continuous_sum Finset.univ
    (fun i (X : Matrix (Fin n) (Fin p) ℝ) ↦ (G * Xᵀ * M * X) i i) fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine continuous_sum Finset.univ
    (fun j (X : Matrix (Fin n) (Fin p) ℝ) ↦
      (∑ k, (∑ l, G i l * X k l) * M k j) * X j i) fun j _ ↦ Continuous.mul ?_ ?_
  · refine continuous_sum Finset.univ
      (fun k (X : Matrix (Fin n) (Fin p) ℝ) ↦ (∑ l, G i l * X k l) * M k j) fun k _ ↦
      Continuous.mul ?_ continuous_const
    refine continuous_sum Finset.univ
      (fun l (X : Matrix (Fin n) (Fin p) ℝ) ↦ G i l * X k l) fun l _ ↦
      Continuous.mul continuous_const (continuous_matrix_entry k l)
  · exact continuous_matrix_entry j i

private lemma traceRatioObj_smul {n p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : t ≠ 0) (X : Matrix (Fin n) (Fin p) ℝ) :
    traceRatioObj G A B (t • X) = traceRatioObj G A B X := by
  simp only [traceRatioObj_apply, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  have ht2 : t * t ≠ 0 := mul_ne_zero ht ht
  calc (t * (t * (G * Xᵀ * B * X).trace)) / (t * (t * (G * Xᵀ * A * X).trace))
    _ = ((t * t) * (G * Xᵀ * B * X).trace) / ((t * t) * (G * Xᵀ * A * X).trace) := by ring
    _ = (G * Xᵀ * B * X).trace / (G * Xᵀ * A * X).trace := mul_div_mul_left _ _ ht2

private lemma vec_dotProduct_vec_self {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    X.vec ⬝ᵥ X.vec = (Xᵀ * X).trace := by
  have h := trace_mul_transpose_mul_eq_vec (Matrix.isSymm_one (n := Fin p))
    (1 : Matrix (Fin n) (Fin n) ℝ) X
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mulVec] at h
  exact h.symm

private lemma dotProduct_vec_self_pos {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ≠ 0) :
    0 < X.vec ⬝ᵥ X.vec := by
  have hvec : X.vec ≠ 0 := mt Matrix.vec_eq_zero_iff.mp hX
  have hnonneg : 0 ≤ X.vec ⬝ᵥ X.vec := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (X.vec k)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hvec ?_
  have hsum : ∑ k : Fin p × Fin n, X.vec k * X.vec k = 0 := hzero.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (X.vec k)] at hsum
  ext k
  exact mul_self_eq_zero.mp (hsum k (Finset.mem_univ k))

private lemma unitVecSet_nonempty {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    ({X : Matrix (Fin n) (Fin p) ℝ | X.vec ⬝ᵥ X.vec = 1}).Nonempty := by
  let X₀ : Matrix (Fin n) (Fin p) ℝ := Matrix.single ⟨0, hn⟩ ⟨0, hp⟩ 1
  refine ⟨X₀, ?_⟩
  change X₀.vec ⬝ᵥ X₀.vec = 1
  rw [vec_dotProduct_vec_self]
  simp [X₀, Matrix.trace]

private lemma isCompact_unitVecSet (n p : ℕ) :
    IsCompact {X : Matrix (Fin n) (Fin p) ℝ | X.vec ⬝ᵥ X.vec = 1} := by
  have hvec_eq : (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X.vec ⬝ᵥ X.vec) =
      fun X : Matrix (Fin n) (Fin p) ℝ ↦ ∑ k : Fin p × Fin n, X k.2 k.1 * X k.2 k.1 := rfl
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X.vec ⬝ᵥ X.vec) := by
    rw [hvec_eq]
    exact continuous_sum Finset.univ _ fun k _ ↦
      (continuous_matrix_entry k.2 k.1).mul (continuous_matrix_entry k.2 k.1)
  have hclosed : IsClosed {X : Matrix (Fin n) (Fin p) ℝ | X.vec ⬝ᵥ X.vec = 1} :=
    isClosed_singleton.preimage hcont
  let B : Set (Matrix (Fin n) (Fin p) ℝ) :=
    Set.univ.pi fun _ : Fin n ↦ Set.univ.pi fun _ : Fin p ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun X hX i _ j _ ↦ ?_
  have hle : X i j ^ 2 ≤ 1 := by
    have h1 : X.vec ⬝ᵥ X.vec = 1 := hX
    rw [← h1]
    have hsq : X i j ^ 2 = X.vec (j, i) * X.vec (j, i) := by
      rw [sq]
      rfl
    rw [hsq]
    exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (X.vec k)) (Finset.mem_univ (j, i))
  exact ⟨by nlinarith, by nlinarith⟩

private lemma image_unitVecSet_eq_generalizedRayleigh {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) :
    traceRatioObj G A B '' {X : Matrix (Fin n) (Fin p) ℝ | X.vec ⬝ᵥ X.vec = 1} =
      {r : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 ∧
        r = (X.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ X.vec) / (X.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ X.vec)} := by
  have hGsymm : G.IsSymm := hG.isHermitian.isSymm
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX1, rfl⟩
    have hXne : X ≠ 0 := by
      rintro rfl
      simp at hX1
    exact ⟨X, hXne, traceRatioObj_eq_vec hGsymm A B X⟩
  · rintro ⟨X, hXne, rfl⟩
    have hpos : 0 < X.vec ⬝ᵥ X.vec := dotProduct_vec_self_pos hXne
    let s : ℝ := (√(X.vec ⬝ᵥ X.vec))⁻¹
    have hs : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    have hs_sq : s * s = (X.vec ⬝ᵥ X.vec)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    refine ⟨s • X, ?_, ?_⟩
    · rw [Matrix.vec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hs_sq, inv_mul_cancel₀ hpos.ne']
    · rw [traceRatioObj_smul G A B hs X, traceRatioObj_eq_vec hGsymm A B X]

private lemma isCompact_generalizedRayleigh_set {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) :
    IsCompact {r : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 ∧
      r = (X.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ X.vec) / (X.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ X.vec)} := by
  rw [← image_unitVecSet_eq_generalizedRayleigh A B hG]
  refine (isCompact_unitVecSet n p).image_of_continuousOn ?_
  refine (continuous_trace_mul_transpose_mul G B).continuousOn.div
    (continuous_trace_mul_transpose_mul G A).continuousOn fun X hX ↦ ?_
  have hXne : X ≠ 0 := by
    rintro rfl
    simp at hX
  exact (trace_pos_of_posDef hG hA hXne).ne'

/-- For positive-definite $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$ and symmetric
$B \in \mathbb{S}^n$ ($n, p > 0$), the generalized trace ratio objective $\Phi(X)$ is bounded above
by $\lambda_{\max}(A^{-1} B)$ for every nonzero $X \in \mathbb{R}^{n \times p}$. -/
theorem traceRatioObj_le_maxRealEig {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ≠ 0) :
    traceRatioObj G A B X ≤ maxRealEig (A⁻¹ * B) := by
  have hbdd : BddAbove {r : ℝ | ∃ Y : Matrix (Fin n) (Fin p) ℝ, Y ≠ 0 ∧
      r = (Y.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ Y.vec) / (Y.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ Y.vec)} :=
    (isCompact_generalizedRayleigh_set hG hA).bddAbove
  rw [← generalized_rayleigh_iSup_eq hn hp hG hA hB]
  exact le_csSup hbdd ⟨X, hX, traceRatioObj_eq_vec hG.isHermitian.isSymm A B X⟩

/-- For positive-definite $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$ and symmetric
$B \in \mathbb{S}^n$ ($n, p > 0$), there exists a nonzero matrix $X \in \mathbb{R}^{n \times p}$
achieving $\Phi(X) = \lambda_{\max}(A^{-1} B)$. -/
theorem exists_ne_zero_traceRatioObj_eq_maxRealEig {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    ∃ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 ∧ traceRatioObj G A B X = maxRealEig (A⁻¹ * B) := by
  let S : Set ℝ := {r : ℝ | ∃ Y : Matrix (Fin n) (Fin p) ℝ, Y ≠ 0 ∧
    r = (Y.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ Y.vec) / (Y.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ Y.vec)}
  have hcomp : IsCompact S := isCompact_generalizedRayleigh_set hG hA
  have hne : S.Nonempty := by
    dsimp [S]
    rw [← image_unitVecSet_eq_generalizedRayleigh A B hG]
    exact (unitVecSet_nonempty hn hp).image _
  have hmem : sSup S ∈ S := hcomp.isClosed.csSup_mem hne hcomp.bddAbove
  rw [generalized_rayleigh_iSup_eq hn hp hG hA hB] at hmem
  obtain ⟨X, hX, hEq⟩ := hmem
  exact ⟨X, hX, (traceRatioObj_eq_vec hG.isHermitian.isSymm A B X).trans hEq.symm⟩

/-- For $0 < p \le n$, positive-definite $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$, and
symmetric $B \in \mathbb{S}^n$, the optimal value of `(GTRP)` is at most
$\lambda_{\max}(A^{-1} B)$. -/
theorem gtrpValue_le_maxRealEig {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    gtrpValue G A B ≤ maxRealEig (A⁻¹ * B) := by
  obtain ⟨X, hX, hEq⟩ := exists_mem_stiefelSet_traceRatioObj_eq_gtrpValue hp hG hA B
  rw [← hEq]
  exact traceRatioObj_le_maxRealEig (lt_of_lt_of_le hpos hp) hpos hG hA hB
    (ne_zero_of_mem_stiefelSet hpos hX)

private lemma maxRealEig_le_iSup_quad_add {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm)
    {Q : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ} (hQ : Q.IsSymm) (c₀ : ℝ)
    (hc₀ : Q ≤ 0 → 0 ≤ c₀)
    (hzero : Q ≤ 0 → c₀ = 0 → (-Q).trace = 0) :
    (maxRealEig (A⁻¹ * B) : EReal) ≤
      ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
        ((traceRatioObj G A B X.1 + X.1.vec ⬝ᵥ Q *ᵥ X.1.vec + c₀ : ℝ) : EReal) := by
  let μ : ℝ := maxRealEig (A⁻¹ * B)
  have hscale : ∀ (t : ℝ), t ≠ 0 → ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      traceRatioObj G A B (t • X) + (t • X).vec ⬝ᵥ Q *ᵥ (t • X).vec + c₀ =
        traceRatioObj G A B X + t ^ 2 * (X.vec ⬝ᵥ Q *ᵥ X.vec) + c₀ := by
    intro t ht X
    rw [traceRatioObj_smul G A B ht X, Matrix.vec_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  by_cases hQle : Q ≤ 0
  · let N : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ := -Q
    have hN : N.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hQle)
    have hc : 0 ≤ c₀ := hc₀ hQle
    obtain ⟨X₀, hX₀ne, hX₀eq⟩ := exists_ne_zero_traceRatioObj_eq_maxRealEig hn hp hG hA hB
    let d : ℝ := X₀.vec ⬝ᵥ N *ᵥ X₀.vec
    have hd_nonneg : 0 ≤ d := by
      simpa only [d, star_trivial] using hN.dotProduct_mulVec_nonneg X₀.vec
    have hQ_eq : X₀.vec ⬝ᵥ Q *ᵥ X₀.vec = -d := by
      simp [d, N, Matrix.neg_mulVec, dotProduct_neg]
    by_cases hd0 : d = 0
    · refine le_iSup_of_le ⟨(1 : ℝ) • X₀, by simpa using hX₀ne⟩ (EReal.coe_le_coe_iff.mpr ?_)
      dsimp only
      rw [hscale 1 one_ne_zero X₀, hX₀eq, hQ_eq, hd0]
      linarith
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      have hc_ne : c₀ ≠ 0 := by
        intro hc0
        have hN0 : N = 0 := hN.trace_eq_zero_iff.mp (hzero hQle hc0)
        apply hd0
        simp [d, hN0]
      have hc_pos : 0 < c₀ := lt_of_le_of_ne hc (Ne.symm hc_ne)
      let t : ℝ := √(c₀ / d)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hc_pos hd_pos)
      have htX₀ : t • X₀ ≠ 0 := smul_ne_zero ht_pos.ne' hX₀ne
      refine le_iSup_of_le ⟨t • X₀, htX₀⟩ (EReal.coe_le_coe_iff.mpr ?_)
      dsimp only
      rw [hscale t ht_pos.ne' X₀, hX₀eq, hQ_eq]
      have ht2 : t ^ 2 * d = c₀ := by
        rw [Real.sq_sqrt (div_pos hc_pos hd_pos).le, div_mul_cancel₀ c₀ hd_pos.ne']
      linarith
  · have hNherm : (-Q).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ.neg
    have hNpsd : ¬ (-Q).PosSemidef := fun h ↦
      hQle (neg_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr h))
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hNpsd
    push Not at hNpsd
    obtain ⟨v, hv⟩ := hNpsd hNherm
    have hv' : v ⬝ᵥ (-Q) *ᵥ v < 0 := by simpa only [star_trivial] using hv
    have hpos : 0 < v ⬝ᵥ Q *ᵥ v := by
      simpa [Matrix.neg_mulVec, dotProduct_neg] using hv'
    let X₀ : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ v (j, i)
    have hX₀vec : X₀.vec = v := rfl
    have hX₀ne : X₀ ≠ 0 := by
      intro hX₀0
      have hv0 : v = 0 := by rw [← hX₀vec, hX₀0, Matrix.vec_zero]
      rw [hv0] at hpos
      simp at hpos
    let q : ℝ := X₀.vec ⬝ᵥ Q *ᵥ X₀.vec
    have hq_pos : 0 < q := by simpa only [q, hX₀vec] using hpos
    let a : ℝ := traceRatioObj G A B X₀ + c₀
    let t : ℝ := √(max 0 ((μ - a) / q)) + 1
    have ht_pos : 0 < t := by positivity
    have htX₀ : t • X₀ ≠ 0 := smul_ne_zero ht_pos.ne' hX₀ne
    refine le_iSup_of_le ⟨t • X₀, htX₀⟩ (EReal.coe_le_coe_iff.mpr ?_)
    dsimp only
    rw [hscale t ht_pos.ne' X₀]
    have hsq : (μ - a) / q ≤ t ^ 2 := by
      have h1 : √(max 0 ((μ - a) / q)) ≤ t := le_add_of_nonneg_right zero_le_one
      have h2 : max 0 ((μ - a) / q) ≤ t ^ 2 := by
        calc max 0 ((μ - a) / q)
          _ = (√(max 0 ((μ - a) / q))) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
          _ ≤ t ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      exact (le_max_right _ _).trans h2
    have hqt : μ - a ≤ q * t ^ 2 := by
      calc μ - a
        _ = q * ((μ - a) / q) := (mul_div_cancel₀ (μ - a) hq_pos.ne').symm
        _ ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hsq hq_pos.le
    change μ ≤ traceRatioObj G A B X₀ + t ^ 2 * q + c₀
    linarith

/-- The extended-real Lagrangian dual value of `(GTRP)` equals $\lambda_{\max}(A^{-1} B)$ when
$n, p > 0$, $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$ are positive definite, and
$B \in \mathbb{S}^n$ is symmetric. -/
theorem gtrpDualValue_eq_maxRealEig {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    gtrpDualValue G A B = (maxRealEig (A⁻¹ * B) : EReal) := by
  rw [gtrpDualValue_def]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le ⟨0, Matrix.isSymm_zero⟩ ?_
    refine iSup_le fun X ↦ ?_
    rw [EReal.coe_le_coe_iff, gtrpLagrangian_apply, Matrix.zero_mul, Matrix.trace_zero, add_zero]
    exact traceRatioObj_le_maxRealEig hn hp hG hA hB X.2
  · refine le_iInf fun M ↦ ?_
    let Q : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ :=
      M.1 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
    have hQ : Q.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_kronecker, M.2.eq, Matrix.transpose_one]
    have hexp : ∀ X : Matrix (Fin n) (Fin p) ℝ,
        gtrpLagrangian G A B M.1 X =
          traceRatioObj G A B X + X.vec ⬝ᵥ Q *ᵥ X.vec + (-M.1.trace) := by
      intro X
      rw [gtrpLagrangian_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
      have htr : (M.1 * (Xᵀ * X)).trace = X.vec ⬝ᵥ Q *ᵥ X.vec := by
        have h := trace_mul_transpose_mul_eq_vec M.2 (1 : Matrix (Fin n) (Fin n) ℝ) X
        rwa [Matrix.mul_one, Matrix.mul_assoc M.1 Xᵀ X] at h
      rw [htr]
      ring
    simp_rw [hexp]
    refine maxRealEig_le_iSup_quad_add hn hp hG hA hB hQ (-M.1.trace) ?_ ?_
    · intro hQle
      have hN : (-Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hQle)
      have htr : (-Q).trace = (n : ℝ) * (-M.1.trace) := by
        simp [Q, Matrix.trace_kronecker, Matrix.trace_one, mul_comm]
      have hnonneg : 0 ≤ (n : ℝ) * (-M.1.trace) := htr ▸ hN.trace_nonneg
      exact nonneg_of_mul_nonneg_right hnonneg (Nat.cast_pos.mpr hn)
    · intro _ hc0
      have hM0 : M.1.trace = 0 := neg_eq_zero.mp hc0
      simp [Q, Matrix.trace_kronecker, hM0]

/-- The extended-real Lagrangian dual value of `(GR)` equals $\lambda_{\max}(A^{-1} B)$ when
$0 < p \le n$, $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$ are positive definite, and
$B \in \mathbb{S}^n$ is symmetric. -/
theorem grDualValue_eq_maxRealEig {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    grDualValue G A B = (maxRealEig (A⁻¹ * B) : EReal) := by
  have hn : 0 < n := lt_of_lt_of_le hpos hp
  rw [grDualValue_def]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le ⟨0, Matrix.isSymm_zero⟩ (iInf_le_of_le ⟨0, Matrix.PosSemidef.zero⟩ ?_)
    refine iSup_le fun X ↦ EReal.coe_le_coe_iff.mpr ?_
    dsimp only
    simp only [grLagrangian_apply, Matrix.zero_mul, Matrix.trace_zero, add_zero]
    exact traceRatioObj_le_maxRealEig hn hpos hG hA hB X.2
  · refine le_iInf fun M ↦ le_iInf fun W ↦ ?_
    have hWsymm : W.1.IsSymm := W.2.isHermitian.isSymm
    let Q : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ :=
      M.1 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W.1
    have hQ : Q.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_kronecker,
        Matrix.transpose_kronecker, M.2.eq, hWsymm.eq, Matrix.transpose_one, Matrix.transpose_one]
    have hQtr : (-Q).trace = (p : ℝ) * W.1.trace - (n : ℝ) * M.1.trace := by
      simp only [Q, neg_sub, Matrix.trace_sub, Matrix.trace_kronecker, Matrix.trace_one,
        Fintype.card_fin]
      ring
    have hexp : ∀ X : Matrix (Fin n) (Fin p) ℝ,
        grLagrangian G A B M.1 W.1 X =
          traceRatioObj G A B X + X.vec ⬝ᵥ Q *ᵥ X.vec + (W.1.trace - M.1.trace) := by
      intro X
      rw [grLagrangian_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
        Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
      have hMtr : (M.1 * (Xᵀ * X)).trace =
          X.vec ⬝ᵥ (M.1 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ X.vec := by
        have h := trace_mul_transpose_mul_eq_vec M.2 (1 : Matrix (Fin n) (Fin n) ℝ) X
        rwa [Matrix.mul_one, Matrix.mul_assoc M.1 Xᵀ X] at h
      have hWtr : (W.1 * (X * Xᵀ)).trace =
          X.vec ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W.1) *ᵥ X.vec :=
        trace_mul_mul_transpose_eq_vec hWsymm X
      rw [hMtr, hWtr]
      simp only [Q, Matrix.sub_mulVec, dotProduct_sub]
      ring
    simp_rw [hexp]
    refine maxRealEig_le_iSup_quad_add hn hpos hG hA hB hQ (W.1.trace - M.1.trace) ?_ ?_
    · intro hQle
      have hN : (-Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hQle)
      have hNtr : 0 ≤ (p : ℝ) * W.1.trace - (n : ℝ) * M.1.trace := hQtr ▸ hN.trace_nonneg
      have hWnonneg : 0 ≤ W.1.trace := W.2.trace_nonneg
      have hpn : (p : ℝ) ≤ n := Nat.cast_le.mpr hp
      have hmul : (n : ℝ) * M.1.trace ≤ (n : ℝ) * W.1.trace := by nlinarith
      have hle : M.1.trace ≤ W.1.trace :=
        le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hn)
      linarith
    · intro hQle hc0
      have hN : (-Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hQle)
      have hNtr : 0 ≤ (p : ℝ) * W.1.trace - (n : ℝ) * M.1.trace := hQtr ▸ hN.trace_nonneg
      have hWnonneg : 0 ≤ W.1.trace := W.2.trace_nonneg
      have hpn : (p : ℝ) ≤ n := Nat.cast_le.mpr hp
      have hMW : M.1.trace = W.1.trace := by linarith
      rw [hQtr, hMW]
      nlinarith

/-! ### 2. One-Dimensional Generalized Rayleigh Quotient `(GRQ1)` Strong Duality -/

/-- When $p = 1$, $n > 0$, $G \succ 0$, $A \succ 0$, and $B$ is symmetric, the optimal value of
`(GTRP)` equals $\lambda_{\max}(A^{-1} B)$. -/
theorem grq1_value_eq_maxRealEig {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin 1) (Fin 1) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    gtrpValue G A B = maxRealEig (A⁻¹ * B) := by
  refine le_antisymm (gtrpValue_le_maxRealEig Nat.one_pos hn hG hA hB) ?_
  obtain ⟨X, hXne, hXeq⟩ := exists_ne_zero_traceRatioObj_eq_maxRealEig hn Nat.one_pos hG hA hB
  let s : ℝ := (Xᵀ * X) 0 0
  have hs_pos : 0 < s := by
    have htr : s = X.vec ⬝ᵥ X.vec := by
      rw [vec_dotProduct_vec_self]
      simp [s, Matrix.trace]
    rw [htr]
    exact dotProduct_vec_self_pos hXne
  let r : ℝ := (√s)⁻¹
  have hr_ne : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hs_pos).ne'
  let Y : Matrix (Fin n) (Fin 1) ℝ := r • X
  have hYmem : Y ∈ stiefelSet n 1 := by
    rw [mem_stiefelSet_iff]
    ext j k
    fin_cases j
    fin_cases k
    simp only [Y, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq]
    have hr2 : r * r = s⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hs_pos.le]
    calc r * (r * (Xᵀ * X) 0 0)
      _ = (r * r) * s := by ring
      _ = s⁻¹ * s := by rw [hr2]
      _ = 1 := inv_mul_cancel₀ hs_pos.ne'
  calc maxRealEig (A⁻¹ * B)
    _ = traceRatioObj G A B X := hXeq.symm
    _ = traceRatioObj G A B Y := (traceRatioObj_smul G A B hr_ne X).symm
    _ ≤ gtrpValue G A B :=
        (gtrpValue_le_iff hn hG hA B (gtrpValue G A B)).mp le_rfl Y hYmem

/-- Strong Lagrangian duality holds for `(GTRP)` in the one-dimensional case $p = 1$:
`gtrpDualValue G A B = (gtrpValue G A B : EReal)`. -/
theorem grq1_zero_duality_gap {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin 1) (Fin 1) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    gtrpDualValue G A B = (gtrpValue G A B : EReal) := by
  rw [gtrpDualValue_eq_maxRealEig hn Nat.one_pos hG hA hB,
    grq1_value_eq_maxRealEig hn hG hA hB]

/-! ### 3. Zero Duality Gap Characterization and Counterexample -/

private lemma posSemidef_of_trace_mul_rankOne_nonneg {n p : ℕ} (hpos : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (hnonneg : ∀ Z : Matrix (Fin n) (Fin p) ℝ, Z ≠ 0 → 0 ≤ (G * Zᵀ * K * Z).trace) :
    K.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hK)
    fun x ↦ ?_
  simp only [star_trivial]
  by_cases hx : x = 0
  · subst hx
    simp
  · let j₀ : Fin p := ⟨0, hpos⟩
    let Z : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ if j = j₀ then x i else 0
    have hZne : Z ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      intro hZ0
      have h0 : x i₀ = 0 := by simpa [Z] using congr_fun₂ hZ0 i₀ j₀
      exact hi₀ h0
    have htr_nonneg : 0 ≤ (G * Zᵀ * K * Z).trace := hnonneg Z hZne
    have htr_eq : (G * Zᵀ * K * Z).trace = G j₀ j₀ * (x ⬝ᵥ K *ᵥ x) := by
      rw [Matrix.mul_assoc G Zᵀ K, Matrix.mul_assoc G (Zᵀ * K) Z]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Z,
        Matrix.of_apply, dotProduct, Matrix.mulVec]
      have hcol : ∀ k j : Fin p,
          (∑ i₁ : Fin n, (∑ i₂ : Fin n,
            (if k = j₀ then x i₂ else 0) * K i₂ i₁) * (if j = j₀ then x i₁ else 0)) =
          if k = j₀ ∧ j = j₀ then ∑ i₁ : Fin n, (∑ i₂ : Fin n, x i₂ * K i₂ i₁) * x i₁ else 0 := by
        intro k j
        by_cases hk : k = j₀ <;> by_cases hj : j = j₀ <;> simp [hk, hj]
      simp_rw [hcol]
      have hsumj : ∀ j : Fin p,
          (∑ k : Fin p, G j k *
            if k = j₀ ∧ j = j₀ then ∑ i₁ : Fin n, (∑ i₂ : Fin n, x i₂ * K i₂ i₁) * x i₁ else 0) =
          if j = j₀ then G j₀ j₀ * ∑ i₁ : Fin n, (∑ i₂ : Fin n, x i₂ * K i₂ i₁) * x i₁ else 0 := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp
        · simp [hj]
      simp_rw [hsumj, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      have hKentry : K i₂ i₁ = K i₁ i₂ := (congr_fun₂ hK i₂ i₁).symm
      rw [hKentry]
      ring
    rw [htr_eq] at htr_nonneg
    exact nonneg_of_mul_nonneg_right htr_nonneg (hG.diag_pos (i := j₀))

private lemma mul_eq_zero_of_posDef_trace_mul_eq_zero {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) (htr : (G * Xᵀ * K * X).trace = 0) :
    K * X = 0 := by
  classical
  have hXKX_psd : (Xᵀ * K * X).PosSemidef := by
    have h1 : (Xᴴ * K * X).PosSemidef := hK.conjTranspose_mul_mul_same X
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hGXKX : G * (Xᵀ * K * X) = 0 := by
    refine (hG.posSemidef.trace_mul_eq_zero_iff hXKX_psd).mp ?_
    simpa only [Matrix.mul_assoc] using htr
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hXKX : Xᵀ * K * X = 0 := by
    calc Xᵀ * K * X
      _ = (G⁻¹ * G) * (Xᵀ * K * X) := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.one_mul]
      _ = G⁻¹ * (G * (Xᵀ * K * X)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGXKX, Matrix.mul_zero]
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt K
  have hRh : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  have hRR : R * R = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hRX_sq : (R * X)ᴴ * (R * X) = 0 := by
    rw [Matrix.conjTranspose_mul, hRh, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc Xᵀ R (R * X), ← Matrix.mul_assoc R R X, hRR, ← Matrix.mul_assoc, hXKX]
  have hRX : R * X = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hRX_sq
  calc K * X
    _ = (R * R) * X := by rw [hRR]
    _ = R * (R * X) := Matrix.mul_assoc R R X
    _ = 0 := by rw [hRX, Matrix.mul_zero]

private lemma one_kronecker_mulVec_vec {n p : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ M) *ᵥ X.vec = (M * X).vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]

/-- Necessary and sufficient eigenvector characterization for zero Lagrangian duality gap of
`(GTRP)` when $0 < p \le n$, $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$ are positive definite,
and $B \in \mathbb{S}^n$ is symmetric. -/
theorem zero_duality_gap_iff_exists_eigenvector {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    (gtrpDualValue G A B = (gtrpValue G A B : EReal)) ↔
      ∃ Xhat : Matrix (Fin n) (Fin p) ℝ,
        Xhat.vec ⬝ᵥ Xhat.vec = 1 ∧
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (A⁻¹ * B)) *ᵥ Xhat.vec =
          maxRealEig ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (A⁻¹ * B)) • Xhat.vec ∧
        Xhatᵀ * Xhat = ((1 : ℝ) / p) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hpos hp
  let μ : ℝ := maxRealEig (A⁻¹ * B)
  have hμ : maxRealEig ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (A⁻¹ * B)) = μ :=
    maxRealEig_one_kronecker hpos (A⁻¹ * B)
  rw [gtrpDualValue_eq_maxRealEig hn hpos hG hA hB, EReal.coe_eq_coe_iff, hμ]
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  constructor
  · intro hgap
    obtain ⟨Xtilde, hXtilde_mem, hXtilde_eq⟩ :=
      exists_mem_stiefelSet_traceRatioObj_eq_gtrpValue hp hG hA B
    have hXtilde_val : traceRatioObj G A B Xtilde = μ := hXtilde_eq.trans hgap.symm
    let K : Matrix (Fin n) (Fin n) ℝ := μ • A - B
    have hKsymm : K.IsSymm := (hA.isHermitian.isSymm.smul μ).sub hB
    have hKpsd : K.PosSemidef := by
      refine posSemidef_of_trace_mul_rankOne_nonneg hpos hG hKsymm fun Z hZne ↦ ?_
      have hZle : traceRatioObj G A B Z ≤ μ :=
        traceRatioObj_le_maxRealEig hn hpos hG hA hB hZne
      have hden : 0 < (G * Zᵀ * A * Z).trace := trace_pos_of_posDef hG hA hZne
      rw [traceRatioObj_apply, div_le_iff₀ hden] at hZle
      have htr : (G * Zᵀ * K * Z).trace =
          μ * (G * Zᵀ * A * Z).trace - (G * Zᵀ * B * Z).trace := by
        simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      linarith
    have hXtilde_ne : Xtilde ≠ 0 := ne_zero_of_mem_stiefelSet hpos hXtilde_mem
    have hden_pos : 0 < (G * Xtildeᵀ * A * Xtilde).trace :=
      trace_pos_of_posDef hG hA hXtilde_ne
    have htr0 : (G * Xtildeᵀ * K * Xtilde).trace = 0 := by
      rw [traceRatioObj_apply, div_eq_iff hden_pos.ne'] at hXtilde_val
      have htr : (G * Xtildeᵀ * K * Xtilde).trace =
          μ * (G * Xtildeᵀ * A * Xtilde).trace - (G * Xtildeᵀ * B * Xtilde).trace := by
        simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      linarith
    have hKXtilde : K * Xtilde = 0 :=
      mul_eq_zero_of_posDef_trace_mul_eq_zero hG hKpsd Xtilde htr0
    have hBXtilde : B * Xtilde = μ • (A * Xtilde) := by
      have h1 : μ • (A * Xtilde) - B * Xtilde = 0 := by
        simpa only [K, Matrix.sub_mul, Matrix.smul_mul] using hKXtilde
      exact (sub_eq_zero.mp h1).symm
    have hEigXtilde : (A⁻¹ * B) * Xtilde = μ • Xtilde := by
      calc (A⁻¹ * B) * Xtilde
        _ = A⁻¹ * (B * Xtilde) := Matrix.mul_assoc A⁻¹ B Xtilde
        _ = A⁻¹ * (μ • (A * Xtilde)) := by rw [hBXtilde]
        _ = μ • ((A⁻¹ * A) * Xtilde) := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
        _ = μ • Xtilde := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul]
    let Xhat : Matrix (Fin n) (Fin p) ℝ := (√(p : ℝ))⁻¹ • Xtilde
    have hgram : Xhatᵀ * Xhat = ((1 : ℝ) / p) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      have hsq : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (1 : ℝ) / p := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p), one_div]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        mem_stiefelSet_iff.mp hXtilde_mem, smul_smul, hsq]
    refine ⟨Xhat, ?_, ?_, hgram⟩
    · rw [vec_dotProduct_vec_self, hgram, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, one_div_mul_cancel hp_ne]
    · rw [one_kronecker_mulVec_vec, Matrix.mul_smul, hEigXtilde, smul_comm, ← Matrix.vec_smul]
  · rintro ⟨Xhat, -, heig, hgram⟩
    rw [one_kronecker_mulVec_vec, ← Matrix.vec_smul, Matrix.vec_inj] at heig
    let Xtilde : Matrix (Fin n) (Fin p) ℝ := √(p : ℝ) • Xhat
    have hXtilde_mem : Xtilde ∈ stiefelSet n p := by
      rw [mem_stiefelSet_iff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hgram,
        smul_smul, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg p),
        mul_one_div_cancel hp_ne, one_smul]
    have hBXhat : B * Xhat = μ • (A * Xhat) := by
      calc B * Xhat
        _ = (A * A⁻¹) * B * Xhat := by rw [Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
        _ = A * ((A⁻¹ * B) * Xhat) := by simp only [Matrix.mul_assoc]
        _ = A * (μ • Xhat) := by rw [heig]
        _ = μ • (A * Xhat) := Matrix.mul_smul A μ Xhat
    have hBXtilde : B * Xtilde = μ • (A * Xtilde) := by
      calc B * Xtilde
        _ = √(p : ℝ) • (B * Xhat) := Matrix.mul_smul B (√(p : ℝ)) Xhat
        _ = √(p : ℝ) • (μ • (A * Xhat)) := by rw [hBXhat]
        _ = μ • (A * (√(p : ℝ) • Xhat)) := by rw [Matrix.mul_smul, smul_comm]
        _ = μ • (A * Xtilde) := rfl
    have hden_pos : 0 < (G * Xtildeᵀ * A * Xtilde).trace :=
      trace_pos_of_posDef hG hA (ne_zero_of_mem_stiefelSet hpos hXtilde_mem)
    have hobj : traceRatioObj G A B Xtilde = μ := by
      rw [traceRatioObj_apply, Matrix.mul_assoc (G * Xtildeᵀ) B Xtilde, hBXtilde,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc (G * Xtildeᵀ) A Xtilde,
        mul_div_cancel_right₀ μ hden_pos.ne']
    refine le_antisymm ?_ (gtrpValue_le_maxRealEig hpos hp hG hA hB)
    calc μ
      _ = traceRatioObj G A B Xtilde := hobj.symm
      _ ≤ gtrpValue G A B :=
          (gtrpValue_le_iff hp hG hA B (gtrpValue G A B)).mp le_rfl Xtilde hXtilde_mem

/-- Necessary and sufficient eigenvector characterization for zero Lagrangian duality gap of `(GR)`
when $0 < p \le n$, $G \in \mathbb{S}^p$ and $A \in \mathbb{S}^n$ are positive definite, and
$B \in \mathbb{S}^n$ is symmetric. -/
theorem gr_zero_duality_gap_iff_exists_eigenvector {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    (grDualValue G A B = (grValue G A B : EReal)) ↔
      ∃ Xhat : Matrix (Fin n) (Fin p) ℝ,
        Xhat.vec ⬝ᵥ Xhat.vec = 1 ∧
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (A⁻¹ * B)) *ᵥ Xhat.vec =
          maxRealEig ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (A⁻¹ * B)) • Xhat.vec ∧
        Xhatᵀ * Xhat = ((1 : ℝ) / p) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hpos hp
  rw [grValue_eq_gtrpValue, grDualValue_eq_maxRealEig hpos hp hG hA hB,
    ← gtrpDualValue_eq_maxRealEig hn hpos hG hA hB]
  exact zero_duality_gap_iff_exists_eigenvector hpos hp hG hA hB

private lemma maxRealEig_one_fin_two :
    maxRealEig (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [maxRealEig_def]
  have hspec : spectrum ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ) = {1} := by
    ext μ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_singleton_iff]
    have hsub : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 =
        Matrix.diagonal (fun _ : Fin 2 ↦ μ - 1) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsub, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    simp [sub_eq_zero]
  rw [hspec, csSup_singleton]

/-- Explicit `2 × 2` counterexample showing that zero duality gap for `(GTRP)` and `(GR)` does
not require every unit eigenvector of $I_p \otimes (A^{-1} B)$ corresponding to
$\lambda_{\max}(I_p \otimes (A^{-1} B))$ to satisfy $\hat{X}^\top \hat{X} = \frac{1}{p} I_p$. -/
theorem th6_forall_counterexample :
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Xhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 (1 : ℝ)
    G.PosDef ∧ A.PosDef ∧ B.IsSymm ∧
      gtrpDualValue G A B = (gtrpValue G A B : EReal) ∧
      grDualValue G A B = (grValue G A B : EReal) ∧
      Xhat.vec ⬝ᵥ Xhat.vec = 1 ∧
      maxRealEig ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (A⁻¹ * B)) = 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (A⁻¹ * B)) *ᵥ Xhat.vec =
        maxRealEig ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (A⁻¹ * B)) • Xhat.vec ∧
      Xhatᵀ * Xhat ≠ ((1 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro G A B Xhat
  have hG : G.PosDef := Matrix.PosDef.one
  have hA : A.PosDef := Matrix.PosDef.one
  have hB : B.IsSymm := Matrix.isSymm_one
  have hmax : maxRealEig ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (A⁻¹ * B)) = 1 := by
    have h1 : A⁻¹ * B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [A, B]
    rw [h1, maxRealEig_one_kronecker Nat.two_pos, maxRealEig_one_fin_two]
  have hval : gtrpValue G A B = 1 := by
    refine le_antisymm ?_ ?_
    · rw [gtrpValue_le_iff le_rfl hG hA B 1]
      intro X hX
      have hXne : X ≠ 0 := ne_zero_of_mem_stiefelSet Nat.two_pos hX
      have hpos : 0 < (G * Xᵀ * A * X).trace := trace_pos_of_posDef hG hA hXne
      rw [traceRatioObj_apply]
      have hGA : G * Xᵀ * A * X = G * Xᵀ * B * X := by simp [G, A, B]
      rw [hGA, div_self hpos.ne']
    · have h1mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stiefelSet 2 2 := by
        rw [mem_stiefelSet_iff, Matrix.transpose_one, Matrix.one_mul]
      have hobj : traceRatioObj G A B 1 = 1 := by
        simp [traceRatioObj_apply, G, A, B]
      rw [← hobj]
      exact (gtrpValue_le_iff le_rfl hG hA B (gtrpValue G A B)).mp le_rfl 1 h1mem
  have hgtrpGap : gtrpDualValue G A B = (gtrpValue G A B : EReal) := by
    rw [gtrpDualValue_eq_maxRealEig Nat.two_pos Nat.two_pos hG hA hB, hval]
    have h1 : A⁻¹ * B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [A, B]
    rw [h1, maxRealEig_one_fin_two]
  have hgrGap : grDualValue G A B = (grValue G A B : EReal) := by
    rw [grValue_eq_gtrpValue, grDualValue_eq_maxRealEig Nat.two_pos le_rfl hG hA hB,
      ← gtrpDualValue_eq_maxRealEig Nat.two_pos Nat.two_pos hG hA hB, hgtrpGap]
  refine ⟨hG, hA, hB, hgtrpGap, hgrGap, ?_, hmax, ?_, ?_⟩
  · rw [vec_dotProduct_vec_self]
    simp [Xhat, Matrix.trace]
  · rw [hmax, one_smul]
    have h1 : A⁻¹ * B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [A, B]
    rw [h1, Matrix.one_kronecker_one, Matrix.one_mulVec]
  · intro heq
    have h11 := congr_fun₂ heq 1 1
    simp [Xhat, Matrix.mul_apply] at h11

/-- Negation of the universal quantifier formulation of the zero-duality-gap criterion for `(GTRP)`
and `(GR)`. -/
theorem not_th6_forall :
    ¬ ∀ (n p : ℕ), 0 < p → p ≤ n →
      ∀ (G : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ),
        G.PosDef → A.PosDef → B.IsSymm →
        ((gtrpDualValue G A B = (gtrpValue G A B : EReal)) ↔
          ∀ Xhat : Matrix (Fin n) (Fin p) ℝ,
            Xhat.vec ⬝ᵥ Xhat.vec = 1 →
            ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (A⁻¹ * B)) *ᵥ Xhat.vec =
              maxRealEig ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (A⁻¹ * B)) • Xhat.vec →
            Xhatᵀ * Xhat = ((1 : ℝ) / p) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  intro h
  obtain ⟨hG, hA, hB, hgap, -, hunit, -, heig, hne⟩ := th6_forall_counterexample
  exact hne ((h 2 2 Nat.two_pos le_rfl 1 1 1 hG hA hB).mp hgap _ hunit heig)

/-! ### 4. Worked Positive Duality Gap Example for `(GS)` -/

/-- Weight matrix $G = \mathrm{diag}(1, 2)$ for the `2 × 2` `(GS)` duality-gap example. -/
def gsExampleG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]

/-- Definitional formula for `gsExampleG`. -/
lemma gsExampleG_def : gsExampleG = Matrix.diagonal ![1, 2] := rfl

/-- Entrywise evaluation formula for `gsExampleG`. -/
@[simp, grind =]
lemma gsExampleG_apply (i j : Fin 2) :
    gsExampleG i j = if i = j then (![1, 2] : Fin 2 → ℝ) i else 0 := by
  rw [gsExampleG_def, Matrix.diagonal_apply]

/-- Denominator matrix $A = I_2$ for the `2 × 2` `(GS)` duality-gap example. -/
def gsExampleA : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional formula for `gsExampleA`. -/
lemma gsExampleA_def : gsExampleA = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Entrywise evaluation formula for `gsExampleA`. -/
@[simp, grind =]
lemma gsExampleA_apply (i j : Fin 2) :
    gsExampleA i j = if i = j then (1 : ℝ) else 0 := by
  rw [gsExampleA_def, Matrix.one_apply]

/-- Numerator matrix $B = \mathrm{diag}(1, 3)$ for the `2 × 2` `(GS)` duality-gap example. -/
def gsExampleB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]

/-- Definitional formula for `gsExampleB`. -/
lemma gsExampleB_def : gsExampleB = Matrix.diagonal ![1, 3] := rfl

/-- Entrywise evaluation formula for `gsExampleB`. -/
@[simp, grind =]
lemma gsExampleB_apply (i j : Fin 2) :
    gsExampleB i j = if i = j then (![1, 3] : Fin 2 → ℝ) i else 0 := by
  rw [gsExampleB_def, Matrix.diagonal_apply]

private lemma gsExampleG_posDef : gsExampleG.PosDef := by
  rw [gsExampleG_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private lemma gsExampleA_posDef : gsExampleA.PosDef := by
  rw [gsExampleA_def]
  exact Matrix.PosDef.one

/-- Primal optimal value `gsValue gsExampleG gsExampleA gsExampleB = 7 / 3` of the `2 × 2` `(GS)`
example. -/
theorem gs_example_primal : gsValue gsExampleG gsExampleA gsExampleB = 7 / 3 := by
  have hG : gsExampleG.PosDef := gsExampleG_posDef
  have hA : gsExampleA.PosDef := gsExampleA_posDef
  rw [gsValue_eq_gtrpValue hG hA gsExampleB]
  refine le_antisymm ?_ ?_
  · rw [gtrpValue_le_iff le_rfl hG hA gsExampleB (7 / 3)]
    intro X hX
    rw [mem_stiefelSet_iff] at hX
    have hden : (gsExampleG * Xᵀ * gsExampleA * X).trace = 3 := by
      rw [gsExampleA_def, Matrix.mul_one, Matrix.mul_assoc gsExampleG Xᵀ X, hX, Matrix.mul_one,
        gsExampleG_def, Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have hUtU : Uᵀ * U = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]
    have hG_eq : gsExampleG = U * Matrix.diagonal ![2, 1] * Uᵀ := by
      rw [gsExampleG_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hB_eq : gsExampleB = U * Matrix.diagonal ![3, 1] * Uᵀ := by
      rw [gsExampleB_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hlam : Antitone (![2, 1] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hsigma : Antitone (![3, 1] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hnum : (gsExampleG * Xᵀ * gsExampleB * X).trace ≤ 7 := by
      have hle := trace_orth_mul_le hlam hsigma hUtU hUtU hG_eq hB_eq hX
      have hsum : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℝ) i * (![3, 1] : Fin 2 → ℝ) i) = 7 := by
        rw [Fin.sum_univ_two]
        norm_num
      linarith
    rw [traceRatioObj_apply, hden]
    linarith
  · have h1mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stiefelSet 2 2 := by
      rw [mem_stiefelSet_iff, Matrix.transpose_one, Matrix.one_mul]
    have hobj : traceRatioObj gsExampleG gsExampleA gsExampleB 1 = 7 / 3 := by
      rw [traceRatioObj_apply, gsExampleG_def, gsExampleA_def, gsExampleB_def]
      simp [Matrix.trace]
      norm_num
    rw [← hobj]
    exact (gtrpValue_le_iff le_rfl hG hA gsExampleB
      (gtrpValue gsExampleG gsExampleA gsExampleB)).mp le_rfl 1 h1mem

private lemma gsExample_trace_A (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (gsExampleG * Xᵀ * gsExampleA * X).trace =
      X 0 0 ^ 2 + X 1 0 ^ 2 + 2 * X 0 1 ^ 2 + 2 * X 1 1 ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    gsExampleG_apply, gsExampleA_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

private lemma gsExample_trace_B (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (gsExampleG * Xᵀ * gsExampleB * X).trace =
      X 0 0 ^ 2 + 3 * X 1 0 ^ 2 + 2 * X 0 1 ^ 2 + 6 * X 1 1 ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    gsExampleG_apply, gsExampleB_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

private lemma gsExample_trace_M (M X : Matrix (Fin 2) (Fin 2) ℝ) :
    (M * (Xᵀ * X - 1)).trace =
      M 0 0 * (X 0 0 ^ 2 + X 1 0 ^ 2 - 1) +
      M 0 1 * (X 0 1 * X 0 0 + X 1 1 * X 1 0) +
      M 1 0 * (X 0 0 * X 0 1 + X 1 0 * X 1 1) +
      M 1 1 * (X 0 1 ^ 2 + X 1 1 ^ 2 - 1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

private lemma gsExample_lagrangian_col0 (M : Matrix (Fin 2) (Fin 2) ℝ) {t : ℝ} (ht : t ≠ 0) :
    gsLagrangian gsExampleG gsExampleA gsExampleB M (t • Matrix.single 1 0 (1 : ℝ)) =
      3 + M 0 0 - (M 0 0 + M 1 1) / t ^ 2 := by
  rw [gsLagrangian_apply, gsExample_trace_A, gsExample_trace_B, gsExample_trace_M]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  norm_num
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  field_simp [ht2]
  ring

private lemma gsExample_lagrangian_col1 (M : Matrix (Fin 2) (Fin 2) ℝ) {t : ℝ} (ht : t ≠ 0) :
    gsLagrangian gsExampleG gsExampleA gsExampleB M (t • Matrix.single 1 1 (1 : ℝ)) =
      3 + M 1 1 / 2 - (M 0 0 + M 1 1) / (2 * t ^ 2) := by
  rw [gsLagrangian_apply, gsExample_trace_A, gsExample_trace_B, gsExample_trace_M]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  norm_num
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  field_simp [ht2]
  ring

private lemma single_one_zero_smul_ne_zero {t : ℝ} (ht : t ≠ 0) :
    t • Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ) ≠ 0 := by
  intro h
  have h10 := congr_fun₂ h 1 0
  simp [ht] at h10

private lemma single_one_one_smul_ne_zero {t : ℝ} (ht : t ≠ 0) :
    t • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) ≠ 0 := by
  intro h
  have h11 := congr_fun₂ h 1 1
  simp [ht] at h11

/-- Dual optimal value `gsDualValue gsExampleG gsExampleA gsExampleB = (3 : EReal)` of the `2 × 2`
`(GS)` example. -/
theorem gs_example_dual : gsDualValue gsExampleG gsExampleA gsExampleB = (3 : EReal) := by
  have hG : gsExampleG.PosDef := gsExampleG_posDef
  have hA : gsExampleA.PosDef := gsExampleA_posDef
  rw [gsDualValue_def]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le ⟨0, Matrix.isSymm_zero⟩ ?_
    refine iSup_le fun X ↦ ?_
    change ((gsLagrangian gsExampleG gsExampleA gsExampleB 0 X.1 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, gsLagrangian_apply, Matrix.zero_mul, Matrix.trace_zero, add_zero]
    have hden : 0 < (gsExampleG * X.1ᵀ * gsExampleA * X.1).trace :=
      trace_pos_of_posDef hG hA X.2
    rw [div_le_iff₀ hden, gsExample_trace_A, gsExample_trace_B]
    nlinarith [sq_nonneg (X.1 0 0), sq_nonneg (X.1 0 1)]
  · refine le_iInf fun M ↦ ?_
    let s₀ : ℝ := M.1 0 0
    let s₁ : ℝ := M.1 1 1
    rcases lt_trichotomy (s₀ + s₁) 0 with hneg | hzero | hpos
    · let u : ℝ := -(s₀ + s₁)
      have hu : 0 < u := neg_pos.mpr hneg
      let t : ℝ := (√(max 0 (-s₀) / u) + 1)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by positivity)
      refine le_iSup_of_le ⟨t • Matrix.single 1 0 1, single_one_zero_smul_ne_zero ht_pos.ne'⟩
        (EReal.coe_le_coe_iff.mpr ?_)
      rw [gsExample_lagrangian_col0 M.1 ht_pos.ne']
      have hinv2 : max 0 (-s₀) / u ≤ (t⁻¹) ^ 2 := by
        have h1 : √(max 0 (-s₀) / u) ≤ t⁻¹ := by
          rw [inv_inv]
          exact le_add_of_nonneg_right zero_le_one
        calc max 0 (-s₀) / u
          _ = (√(max 0 (-s₀) / u)) ^ 2 :=
              (Real.sq_sqrt (div_nonneg (le_max_left _ _) hu.le)).symm
          _ ≤ (t⁻¹) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hdiv : -s₀ ≤ -(s₀ + s₁) / t ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]
        calc -s₀
          _ ≤ max 0 (-s₀) := le_max_right _ _
          _ = u * (max 0 (-s₀) / u) := (mul_div_cancel₀ _ hu.ne').symm
          _ ≤ u * (t⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hinv2 hu.le
      rw [neg_div] at hdiv
      change 3 ≤ 3 + s₀ - (s₀ + s₁) / t ^ 2
      linarith
    · by_cases hs₀ : 0 ≤ s₀
      · refine le_iSup_of_le ⟨(1 : ℝ) • Matrix.single 1 0 1,
          single_one_zero_smul_ne_zero one_ne_zero⟩ (EReal.coe_le_coe_iff.mpr ?_)
        rw [gsExample_lagrangian_col0 M.1 one_ne_zero]
        change 3 ≤ 3 + s₀ - (s₀ + s₁) / 1 ^ 2
        rw [hzero]
        linarith
      · have hs₁ : 0 ≤ s₁ := by linarith
        refine le_iSup_of_le ⟨(1 : ℝ) • Matrix.single 1 1 1,
          single_one_one_smul_ne_zero one_ne_zero⟩ (EReal.coe_le_coe_iff.mpr ?_)
        rw [gsExample_lagrangian_col1 M.1 one_ne_zero]
        change 3 ≤ 3 + s₁ / 2 - (s₀ + s₁) / (2 * 1 ^ 2)
        rw [hzero]
        linarith
    · by_cases hs₀ : 0 < s₀
      · let t : ℝ := √((s₀ + s₁) / s₀)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hpos hs₀)
        refine le_iSup_of_le ⟨t • Matrix.single 1 0 1, single_one_zero_smul_ne_zero ht_pos.ne'⟩
          (EReal.coe_le_coe_iff.mpr ?_)
        rw [gsExample_lagrangian_col0 M.1 ht_pos.ne']
        have ht2 : t ^ 2 = (s₀ + s₁) / s₀ := Real.sq_sqrt (div_pos hpos hs₀).le
        have hdiv : (s₀ + s₁) / t ^ 2 = s₀ := by
          rw [ht2, div_div_cancel₀ hpos.ne']
        change 3 ≤ 3 + s₀ - (s₀ + s₁) / t ^ 2
        rw [hdiv]
        linarith
      · have hs₁ : 0 < s₁ := by linarith
        let t : ℝ := √((s₀ + s₁) / s₁)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hpos hs₁)
        refine le_iSup_of_le ⟨t • Matrix.single 1 1 1, single_one_one_smul_ne_zero ht_pos.ne'⟩
          (EReal.coe_le_coe_iff.mpr ?_)
        rw [gsExample_lagrangian_col1 M.1 ht_pos.ne']
        have ht2 : t ^ 2 = (s₀ + s₁) / s₁ := Real.sq_sqrt (div_pos hpos hs₁).le
        have hdiv : (s₀ + s₁) / (2 * t ^ 2) = s₁ / 2 := by
          rw [ht2]
          field_simp [hpos.ne', hs₁.ne']
        change 3 ≤ 3 + s₁ / 2 - (s₀ + s₁) / (2 * t ^ 2)
        rw [hdiv]
        linarith

/-- The `2 × 2` example `(gsExampleG, gsExampleA, gsExampleB)` exhibits a strictly positive
Lagrangian duality gap for `(GS)`: $7 / 3 < 3$. -/
theorem gs_example_positive_duality_gap :
    (gsValue gsExampleG gsExampleA gsExampleB : EReal) <
      gsDualValue gsExampleG gsExampleA gsExampleB := by
  rw [gs_example_primal, gs_example_dual]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

end Papers.arxiv_2411_09187
