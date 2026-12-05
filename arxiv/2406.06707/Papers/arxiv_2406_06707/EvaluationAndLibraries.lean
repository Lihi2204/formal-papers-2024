module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum

/-!
# Evaluation Metrics, Normalization, and Multinomial Candidate Libraries

Lean 4 formalization of the evaluation metrics, library and state rescaling transformations, and
multinomial candidate libraries from Section 5 (*Results*) and Appendix A (*Insufficient Candidate
Libraries*) of Teddy Meissner and Karl Glasner, *Simultaneous model discovery and state estimation
under high data corruption* (`arXiv:2406.06707`, `Manuscript.tex`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06707.relFrobeniusError`, `Papers.arxiv_2406_06707.matrixSupport`,
  `Papers.arxiv_2406_06707.truePositives`, `Papers.arxiv_2406_06707.falseNegatives`,
  `Papers.arxiv_2406_06707.falsePositives`, `Papers.arxiv_2406_06707.truePositivityRatio`:
  relative Frobenius error and true positivity ratio with Jaccard identity and exact support
  characterization `truePositivityRatio_eq_one_iff`.
* `Papers.arxiv_2406_06707.monomialExponentsLe`,
  `Papers.arxiv_2406_06707.nonconstMonomialExponentsLe`,
  `Papers.arxiv_2406_06707.evalMonomialMatrix`,
  `Papers.arxiv_2406_06707.monomialMatrixToPoly`: multi-index libraries up to degree $p$, exact
  stars-and-bars counts $\binom{p + d}{d}$ and $\binom{p + d}{d} - 1$, benchmark parameter counts,
  and Hadamard row-sum monomial evaluation.
* `Papers.arxiv_2406_06707.normalizeLibrary`, `Papers.arxiv_2406_06707.scaleColumnsLinearEquiv`,
  `Papers.arxiv_2406_06707.rescaleVectorField`, `Papers.arxiv_2406_06707.recoverScaledCoeffs`:
  column normalization and componentwise state rescaling with closed-form inverse coefficient
  recovery and invariance of `matrixSupport` and `truePositivityRatio`.

## Source correspondence

*  (lines 736–748, 796, 1046): `relFrobeniusError`, `matrixSupport`,
  `truePositives`, `falseNegatives`, `falsePositives`, `truePositivityRatio`,
  `confusion_sum_eq_card_union`, `truePositivityRatio_eq_jaccard`, `truePositivityRatio_eq_one_iff`.
* , , ,
  ,  (lines 627–645, 772–790,
  853–870, 922–942, 1135–1146): `monomialExponentsLe`, `nonconstMonomialExponentsLe`,
  `card_monomialExponentsLe`, `card_nonconstMonomialExponentsLe`, `card_vanDerPol_library_p3`,
  `card_vanDerPol_library_p6`, `card_vanDerPol_insufficient_library_p2`, `card_lorenz_library_p3`,
  `card_lorenz_library_p4`, `card_lorenz96_library_p2`, `evalMonomialMatrix`.
*  &  (lines 733–735, 1030): `normalizeLibrary`,
  `scaleColumnsLinearEquiv`, `evalLinearLibrary_scaleColumns`, `truePositivityRatio_scaleColumns`,
  `rescaleVectorField`, `hasDerivAt_normalizeState_iff`, `recoverScaledCoeffs`,
  `rescaleVectorField_evalMonomialMatrix_recoverScaledCoeffs`,
  `truePositivityRatio_recoverScaledCoeffs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06707

open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

/-! ### 1. Relative Frobenius error and true positivity ratio -/

section Metrics

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Relative Frobenius error $\|\theta - \theta^*\|_F / \|\theta^*\|_F$ on `Matrix m n ℝ`. -/
def relFrobeniusError (θ θStar : Matrix m n ℝ) : ℝ := ‖θ - θStar‖ / ‖θStar‖

theorem relFrobeniusError_def (θ θStar : Matrix m n ℝ) :
    relFrobeniusError θ θStar = ‖θ - θStar‖ / ‖θStar‖ := by rfl

/-- Relative Frobenius error is always nonnegative. -/
theorem relFrobeniusError_nonneg (θ θStar : Matrix m n ℝ) : 0 ≤ relFrobeniusError θ θStar :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp] theorem relFrobeniusError_self (θStar : Matrix m n ℝ) :
    relFrobeniusError θStar θStar = 0 := by simp [relFrobeniusError]

/-- For nonzero ground truth $\theta^* \ne 0$, `relFrobeniusError θ θStar = 0 ↔ θ = θStar`. -/
theorem relFrobeniusError_eq_zero_iff {θ θStar : Matrix m n ℝ} (hStar : θStar ≠ 0) :
    relFrobeniusError θ θStar = 0 ↔ θ = θStar := by
  rw [relFrobeniusError_def, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hStar),
    norm_eq_zero, sub_eq_zero]

/-- Triangle inequality for relative Frobenius error via an intermediate matrix $\theta_2$. -/
theorem relFrobeniusError_triangle (θ₁ θ₂ θStar : Matrix m n ℝ) :
    relFrobeniusError θ₁ θStar ≤ ‖θ₁ - θ₂‖ / ‖θStar‖ + relFrobeniusError θ₂ θStar := by
  rw [relFrobeniusError_def, relFrobeniusError_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  simpa [sub_add_sub_cancel] using norm_add_le (θ₁ - θ₂) (θ₂ - θStar)

/-- Relative Frobenius error is invariant under simultaneous nonzero scalar rescaling. -/
theorem relFrobeniusError_smul {c : ℝ} (hc : c ≠ 0) (θ θStar : Matrix m n ℝ) :
    relFrobeniusError (c • θ) (c • θStar) = relFrobeniusError θ θStar := by
  rw [relFrobeniusError_def, relFrobeniusError_def, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Active-entry support $\{(i, j) \mid \theta_{ij} \ne 0\}$ of a parameter matrix $\theta$. -/
def matrixSupport (θ : Matrix m n ℝ) : Finset (m × n) :=
  @Finset.filter (m × n) (fun p ↦ θ p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ

theorem matrixSupport_def (θ : Matrix m n ℝ) :
    matrixSupport θ =
      @Finset.filter (m × n) (fun p ↦ θ p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_matrixSupport {θ : Matrix m n ℝ} {p : m × n} :
    p ∈ matrixSupport θ ↔ θ p.1 p.2 ≠ 0 := by simp [matrixSupport]

@[simp] theorem matrixSupport_zero : matrixSupport (0 : Matrix m n ℝ) = ∅ := by ext; simp

/-- A matrix has empty active support if and only if it is the zero matrix. -/
theorem matrixSupport_eq_empty_iff {θ : Matrix m n ℝ} : matrixSupport θ = ∅ ↔ θ = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, by rintro rfl ⟨i, j⟩; simp⟩
  ext i j; exact not_not.mp (by simpa using h (i, j))

/-- A matrix has nonempty active support if and only if it is nonzero. -/
theorem matrixSupport_nonempty_iff {θ : Matrix m n ℝ} : (matrixSupport θ).Nonempty ↔ θ ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not, matrixSupport_eq_empty_iff]

/-- Count of true positives: entries active in both $\theta$ and $\theta^*$. -/
def truePositives (θ θStar : Matrix m n ℝ) : ℕ :=
  (@Finset.filter (m × n) (fun p ↦ θ p.1 p.2 ≠ 0 ∧ θStar p.1 p.2 ≠ 0)
    (Classical.decPred _) Finset.univ).card

theorem truePositives_def (θ θStar : Matrix m n ℝ) :
    truePositives θ θStar =
      (@Finset.filter (m × n) (fun p ↦ θ p.1 p.2 ≠ 0 ∧ θStar p.1 p.2 ≠ 0)
        (Classical.decPred _) Finset.univ).card := by rfl

/-- Count of false negatives: active ground-truth entries set to zero in $\theta$. -/
def falseNegatives (θ θStar : Matrix m n ℝ) : ℕ :=
  (@Finset.filter (m × n) (fun p ↦ θ p.1 p.2 = 0 ∧ θStar p.1 p.2 ≠ 0)
    (Classical.decPred _) Finset.univ).card

theorem falseNegatives_def (θ θStar : Matrix m n ℝ) :
    falseNegatives θ θStar =
      (@Finset.filter (m × n) (fun p ↦ θ p.1 p.2 = 0 ∧ θStar p.1 p.2 ≠ 0)
        (Classical.decPred _) Finset.univ).card := by rfl

/-- Count of false positives: inactive ground-truth entries estimated as nonzero in $\theta$. -/
def falsePositives (θ θStar : Matrix m n ℝ) : ℕ :=
  (@Finset.filter (m × n) (fun p ↦ θ p.1 p.2 ≠ 0 ∧ θStar p.1 p.2 = 0)
    (Classical.decPred _) Finset.univ).card

theorem falsePositives_def (θ θStar : Matrix m n ℝ) :
    falsePositives θ θStar =
      (@Finset.filter (m × n) (fun p ↦ θ p.1 p.2 ≠ 0 ∧ θStar p.1 p.2 = 0)
        (Classical.decPred _) Finset.univ).card := by rfl

section SupportSetOperations

variable [DecidableEq m] [DecidableEq n]

/-- The union of two supports is nonempty if and only if at least one matrix is nonzero. -/
theorem matrixSupport_union_nonempty_iff {θ θStar : Matrix m n ℝ} :
    (matrixSupport θ ∪ matrixSupport θStar).Nonempty ↔ θ ≠ 0 ∨ θStar ≠ 0 := by
  rw [Finset.union_nonempty, matrixSupport_nonempty_iff, matrixSupport_nonempty_iff]

/-- True positives equal $|\mathrm{supp}(\theta) \cap \mathrm{supp}(\theta^*)|$. -/
theorem truePositives_eq_card_inter (θ θStar : Matrix m n ℝ) :
    truePositives θ θStar = (matrixSupport θ ∩ matrixSupport θStar).card := by
  rw [truePositives_def]; congr 1; ext p; simp

/-- False negatives equal $|\mathrm{supp}(\theta^*) \setminus \mathrm{supp}(\theta)|$. -/
theorem falseNegatives_eq_card_sdiff (θ θStar : Matrix m n ℝ) :
    falseNegatives θ θStar = (matrixSupport θStar \ matrixSupport θ).card := by
  rw [falseNegatives_def]; congr 1; ext p; simp [and_comm]

/-- False positives equal $|\mathrm{supp}(\theta) \setminus \mathrm{supp}(\theta^*)|$. -/
theorem falsePositives_eq_card_sdiff (θ θStar : Matrix m n ℝ) :
    falsePositives θ θStar = (matrixSupport θ \ matrixSupport θStar).card := by
  rw [falsePositives_def]; congr 1; ext p; simp

/-- Disjoint confusion-set partition: $\mathrm{TP} + \mathrm{FN} + \mathrm{FP} =
|\mathrm{supp}(\theta) \cup \mathrm{supp}(\theta^*)|$. -/
theorem confusion_sum_eq_card_union (θ θStar : Matrix m n ℝ) :
    truePositives θ θStar + falseNegatives θ θStar + falsePositives θ θStar =
      (matrixSupport θ ∪ matrixSupport θStar).card := by
  rw [truePositives_eq_card_inter, falseNegatives_eq_card_sdiff, falsePositives_eq_card_sdiff,
    Finset.inter_comm, Finset.card_inter_add_card_sdiff, Finset.union_comm,
    ← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]

end SupportSetOperations

/-- True positivity ratio $\mathrm{TPR}(\theta, \theta^*) = \mathrm{TP} /
(\mathrm{TP} + \mathrm{FN} + \mathrm{FP})$. -/
def truePositivityRatio (θ θStar : Matrix m n ℝ) : ℝ :=
  (truePositives θ θStar : ℝ) /
    ((truePositives θ θStar + falseNegatives θ θStar + falsePositives θ θStar : ℕ) : ℝ)

theorem truePositivityRatio_def (θ θStar : Matrix m n ℝ) :
    truePositivityRatio θ θStar =
      (truePositives θ θStar : ℝ) /
        ((truePositives θ θStar + falseNegatives θ θStar + falsePositives θ θStar : ℕ) : ℝ) := by
  rfl

/-- Jaccard index representation $|\mathrm{supp}(\theta) \cap \mathrm{supp}(\theta^*)| /
|\mathrm{supp}(\theta) \cup \mathrm{supp}(\theta^*)|$ of `truePositivityRatio`. -/
theorem truePositivityRatio_eq_jaccard [DecidableEq m] [DecidableEq n]
    (θ θStar : Matrix m n ℝ) :
    truePositivityRatio θ θStar =
      ((matrixSupport θ ∩ matrixSupport θStar).card : ℝ) /
        ((matrixSupport θ ∪ matrixSupport θStar).card : ℝ) := by
  rw [truePositivityRatio_def, confusion_sum_eq_card_union, truePositives_eq_card_inter]

/-- Symmetry of the true positivity ratio in estimated and ground-truth parameter matrices. -/
theorem truePositivityRatio_comm (θ θStar : Matrix m n ℝ) :
    truePositivityRatio θ θStar = truePositivityRatio θStar θ := by
  classical
  rw [truePositivityRatio_eq_jaccard, truePositivityRatio_eq_jaccard, Finset.inter_comm,
    Finset.union_comm]

/-- The true positivity ratio is always nonnegative. -/
theorem truePositivityRatio_nonneg (θ θStar : Matrix m n ℝ) : 0 ≤ truePositivityRatio θ θStar := by
  rw [truePositivityRatio_def]; positivity

/-- The true positivity ratio never exceeds $1$. -/
theorem truePositivityRatio_le_one (θ θStar : Matrix m n ℝ) : truePositivityRatio θ θStar ≤ 1 := by
  classical
  rw [truePositivityRatio_eq_jaccard]
  have hsub : matrixSupport θ ∩ matrixSupport θStar ⊆ matrixSupport θ ∪ matrixSupport θStar :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)

/-- Whenever $\theta \ne 0$ or $\theta^* \ne 0$, $\mathrm{TPR}(\theta, \theta^*) = 1$ if and only
if $\mathrm{supp}(\theta) = \mathrm{supp}(\theta^*)$. -/
theorem truePositivityRatio_eq_one_iff {θ θStar : Matrix m n ℝ} (h : θ ≠ 0 ∨ θStar ≠ 0) :
    truePositivityRatio θ θStar = 1 ↔ matrixSupport θ = matrixSupport θStar := by
  classical
  have hne := matrixSupport_union_nonempty_iff.mpr h
  have hcard : ((matrixSupport θ ∪ matrixSupport θStar).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  have hsub : matrixSupport θ ∩ matrixSupport θStar ⊆ matrixSupport θ ∪ matrixSupport θStar :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  rw [truePositivityRatio_eq_jaccard, div_eq_one_iff_eq hcard, Nat.cast_inj]
  refine ⟨fun heq ↦ ?_, fun hsupp ↦ by rw [hsupp, Finset.inter_self, Finset.union_self]⟩
  have hset := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
  exact Finset.Subset.antisymm
    (fun p hp ↦ (Finset.mem_inter.mp (hset ▸ Finset.mem_union_left _ hp)).2)
    (fun p hp ↦ (Finset.mem_inter.mp (hset ▸ Finset.mem_union_right _ hp)).1)

/-- Any nonzero matrix achieves unit true positivity ratio against itself. -/
theorem truePositivityRatio_self {θStar : Matrix m n ℝ} (hStar : θStar ≠ 0) :
    truePositivityRatio θStar θStar = 1 :=
  (truePositivityRatio_eq_one_iff (Or.inr hStar)).mpr rfl

end Metrics

/-! ### 2. Multinomial candidate libraries and exact stars-and-bars parameter counts -/

section MultinomialLibraries

/-- Finite set of $d$-variate multi-indices $\alpha \in \mathbb{N}_0^d$ of total degree $\le p$. -/
def monomialExponentsLe (d p : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α ↦ ∑ i, α i ≤ p

theorem monomialExponentsLe_def (d p : ℕ) :
    monomialExponentsLe d p =
      ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).map
        Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α ↦ ∑ i, α i ≤ p := by rfl

@[simp, grind =] theorem mem_monomialExponentsLe {d p : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ monomialExponentsLe d p ↔ ∑ i, α i ≤ p := by
  rw [monomialExponentsLe_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_map.mpr ⟨α, ?_, Finsupp.equivFunOnFinite_symm_coe α⟩, h⟩⟩
  rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
  have hi : α i ≤ ∑ j, α j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Membership in `monomialExponentsLe d p` iff `monomial α 1` has `totalDegree ≤ p`. -/
theorem mem_monomialExponentsLe_iff_totalDegree {d p : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ monomialExponentsLe d p ↔ (MvPolynomial.monomial α (1 : ℝ)).totalDegree ≤ p := by
  rw [mem_monomialExponentsLe, MvPolynomial.totalDegree_monomial α one_ne_zero,
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

/-- The zero multi-index belongs to every degree-$p$ monomial library. -/
theorem zero_mem_monomialExponentsLe (d p : ℕ) :
    (0 : Fin d →₀ ℕ) ∈ monomialExponentsLe d p := by simp

/-- Monotonicity of `monomialExponentsLe` in the degree bound $p$. -/
theorem monomialExponentsLe_mono {d p q : ℕ} (hpq : p ≤ q) :
    monomialExponentsLe d p ⊆ monomialExponentsLe d q :=
  fun _ hα ↦ mem_monomialExponentsLe.mpr ((mem_monomialExponentsLe.mp hα).trans hpq)

private def consExponentEmbedding (d : ℕ) :
    ((_ : ℕ) × (Fin d →₀ ℕ)) ↪ (Fin (d + 1) →₀ ℕ) where
  toFun s := Finsupp.equivFunOnFinite.symm (Fin.cons s.1 s.2)
  inj' := by
    rintro ⟨k₁, β₁⟩ ⟨k₂, β₂⟩ h
    have hfun := Finsupp.equivFunOnFinite.symm.injective h
    have hk : k₁ = k₂ := by simpa using congr_fun hfun 0
    subst hk; congr 1; ext i; simpa using congr_fun hfun i.succ

private lemma monomialExponentsLe_succ_eq_map_sigma (d p : ℕ) :
    monomialExponentsLe (d + 1) p =
      ((Finset.range (p + 1)).sigma fun k ↦ monomialExponentsLe d (p - k)).map
        (consExponentEmbedding d) := by
  ext α; rw [mem_monomialExponentsLe, Finset.mem_map]
  constructor
  · intro hα
    have hsum : α 0 + ∑ i : Fin d, α i.succ ≤ p := by simpa only [Fin.sum_univ_succ] using hα
    let β : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ α i.succ
    refine ⟨⟨α 0, β⟩, ?_, Finsupp.ext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j⟩
    simp only [Finset.mem_sigma, Finset.mem_range, mem_monomialExponentsLe]
    have hβ : ∑ i : Fin d, β i = ∑ i : Fin d, α i.succ := by rfl
    rw [hβ]; omega
  · rintro ⟨⟨k, β⟩, hmem, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, mem_monomialExponentsLe] at hmem
    have hcons : ∑ j : Fin (d + 1), (consExponentEmbedding d ⟨k, β⟩) j = k + ∑ i : Fin d, β i :=
      Fin.sum_univ_succ _
    rw [hcons]; omega

/-- Exact stars-and-bars count: $|\mathcal{M}_{d, p}| = \binom{p + d}{d}$. -/
theorem card_monomialExponentsLe (d p : ℕ) :
    (monomialExponentsLe d p).card = (p + d).choose d := by
  induction d generalizing p with
  | zero =>
    have heq : monomialExponentsLe 0 p = {0} := by ext α; simp [Subsingleton.elim α 0]
    simp [heq]
  | succ d ih =>
    rw [monomialExponentsLe_succ_eq_map_sigma, Finset.card_map, Finset.card_sigma]
    simp_rw [ih]
    have hrefl := Finset.sum_range_reflect (fun k ↦ (k + d).choose d) (p + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl, Nat.sum_range_add_choose p d, Nat.add_assoc]

/-- Nonconstant $d$-variate multi-indices $\alpha \in \mathbb{N}_0^d \setminus \{0\}$ of degree
$\le p$. -/
def nonconstMonomialExponentsLe (d p : ℕ) : Finset (Fin d →₀ ℕ) :=
  (monomialExponentsLe d p).erase 0

theorem nonconstMonomialExponentsLe_def (d p : ℕ) :
    nonconstMonomialExponentsLe d p = (monomialExponentsLe d p).erase 0 := by rfl

@[simp, grind =] theorem mem_nonconstMonomialExponentsLe {d p : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ nonconstMonomialExponentsLe d p ↔ α ≠ 0 ∧ ∑ i, α i ≤ p := by
  rw [nonconstMonomialExponentsLe_def, Finset.mem_erase, mem_monomialExponentsLe]

/-- Nonconstant multi-indices of degree $\le p$ are those with $1 \le \sum_i \alpha_i \le p$. -/
theorem mem_nonconstMonomialExponentsLe_iff_one_le {d p : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ nonconstMonomialExponentsLe d p ↔ 1 ≤ ∑ i, α i ∧ ∑ i, α i ≤ p := by
  rw [mem_nonconstMonomialExponentsLe]
  refine and_congr_left' ?_
  have hzero : α = 0 ↔ ∑ i, α i = 0 := by rw [Finsupp.ext_iff, Finset.sum_eq_zero_iff]; simp
  rw [Ne, hzero]; omega

/-- Inclusion of nonconstant multi-indices into the full multi-index library of degree $\le p$. -/
theorem nonconstMonomialExponentsLe_subset (d p : ℕ) :
    nonconstMonomialExponentsLe d p ⊆ monomialExponentsLe d p := Finset.erase_subset 0 _

/-- Exact count of nonconstant $d$-variate monomials up to degree $p$: $\binom{p + d}{d} - 1$. -/
theorem card_nonconstMonomialExponentsLe (d p : ℕ) :
    (nonconstMonomialExponentsLe d p).card = (p + d).choose d - 1 := by
  rw [nonconstMonomialExponentsLe_def,
    Finset.card_erase_of_mem (zero_mem_monomialExponentsLe d p), card_monomialExponentsLe]

/-- Guarded additive form $|\mathcal{M}^*_{d, p}| + 1 = \binom{p + d}{d}$. -/
theorem card_nonconstMonomialExponentsLe_add_one (d p : ℕ) :
    (nonconstMonomialExponentsLe d p).card + 1 = (p + d).choose d := by
  have hpos : 1 ≤ (p + d).choose d := Nat.choose_pos (Nat.le_add_left d p)
  rw [card_nonconstMonomialExponentsLe]; omega

/-- Van der Pol cubic nonconstant library ($d = 2, p = 3$): $9$ monomials, $18$ entries. -/
theorem card_vanDerPol_library_p3 :
    (nonconstMonomialExponentsLe 2 3).card = 9 ∧
      2 * (nonconstMonomialExponentsLe 2 3).card = 18 := by
  rw [card_nonconstMonomialExponentsLe]; exact ⟨rfl, rfl⟩

/-- Van der Pol degree-$6$ nonconstant library ($d = 2, p = 6$): $27$ monomials, $54$ entries. -/
theorem card_vanDerPol_library_p6 :
    (nonconstMonomialExponentsLe 2 6).card = 27 ∧
      2 * (nonconstMonomialExponentsLe 2 6).card = 54 := by
  rw [card_nonconstMonomialExponentsLe]; exact ⟨rfl, rfl⟩

/-- Insufficient quadratic Van der Pol library ($d = 2, p = 2$): $5$ monomials, $10$ entries. -/
theorem card_vanDerPol_insufficient_library_p2 :
    (nonconstMonomialExponentsLe 2 2).card = 5 ∧
      2 * (nonconstMonomialExponentsLe 2 2).card = 10 := by
  rw [card_nonconstMonomialExponentsLe]; exact ⟨rfl, rfl⟩

/-- Lorenz cubic nonconstant library ($d = 3, p = 3$): $19$ monomials, $57$ entries. -/
theorem card_lorenz_library_p3 :
    (nonconstMonomialExponentsLe 3 3).card = 19 ∧
      3 * (nonconstMonomialExponentsLe 3 3).card = 57 := by
  rw [card_nonconstMonomialExponentsLe]; exact ⟨rfl, rfl⟩

/-- Lorenz quartic nonconstant library ($d = 3, p = 4$): $34$ monomials, $102$ entries. -/
theorem card_lorenz_library_p4 :
    (nonconstMonomialExponentsLe 3 4).card = 34 ∧
      3 * (nonconstMonomialExponentsLe 3 4).card = 102 := by
  rw [card_nonconstMonomialExponentsLe]; exact ⟨rfl, rfl⟩

/-- Lorenz-96 quadratic library with constant ($d = 5, p = 2$): $21$ monomials, $105$ entries. -/
theorem card_lorenz96_library_p2 :
    (monomialExponentsLe 5 2).card = 21 ∧ 5 * (monomialExponentsLe 5 2).card = 105 := by
  rw [card_monomialExponentsLe]; exact ⟨rfl, rfl⟩

/-- Hadamard row-sum evaluation $(M(x) \odot \theta)\mathbf{1}$ of $\theta \in
\mathbb{R}^{d \times |L|}$ on a monomial exponent set $L$ at $x \in \mathbb{R}^d$. -/
def evalMonomialMatrix {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (θ : Matrix (Fin d) L ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ∑ m : L,
    (Matrix.of (fun (_ : Fin d) (m : L) ↦ MvPolynomial.eval x (MvPolynomial.monomial m.1 1)) ⊙
      θ) i m

theorem evalMonomialMatrix_def {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (θ : Matrix (Fin d) L ℝ) (x : Fin d → ℝ) :
    evalMonomialMatrix L θ x =
      fun i ↦ ∑ m : L,
        (Matrix.of (fun (_ : Fin d) (m : L) ↦
          MvPolynomial.eval x (MvPolynomial.monomial m.1 1)) ⊙ θ) i m := by rfl

@[simp, grind =] theorem evalMonomialMatrix_apply {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (θ : Matrix (Fin d) L ℝ) (x : Fin d → ℝ) (i : Fin d) :
    evalMonomialMatrix L θ x i =
      ∑ m : L, MvPolynomial.eval x (MvPolynomial.monomial m.1 1) * θ i m := by
  simp [evalMonomialMatrix]

@[simp] theorem evalMonomialMatrix_zero {d : ℕ} (L : Finset (Fin d →₀ ℕ)) (x : Fin d → ℝ) :
    evalMonomialMatrix L 0 x = 0 := by ext; simp

@[simp] theorem evalMonomialMatrix_add {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (θ₁ θ₂ : Matrix (Fin d) L ℝ) (x : Fin d → ℝ) :
    evalMonomialMatrix L (θ₁ + θ₂) x = evalMonomialMatrix L θ₁ x + evalMonomialMatrix L θ₂ x := by
  ext; simp [mul_add, Finset.sum_add_distrib]

/-- Linearity of `evalMonomialMatrix` over finite sums of coefficient matrices. -/
theorem evalMonomialMatrix_sum {ι : Type*} {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (S : Finset ι) (θ : ι → Matrix (Fin d) L ℝ) (x : Fin d → ℝ) :
    evalMonomialMatrix L (∑ s ∈ S, θ s) x = ∑ s ∈ S, evalMonomialMatrix L (θ s) x := by
  ext i
  simp only [evalMonomialMatrix_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_apply]
  exact Finset.sum_comm

/-- Elementary coefficient matrix placing weight $c$ on monomial $m \in L$ in equation $i$. -/
def monomialCoeff {d : ℕ} {L : Finset (Fin d →₀ ℕ)} (i : Fin d) (m : L) (c : ℝ) :
    Matrix (Fin d) L ℝ := Matrix.of fun i' m' ↦ if i' = i ∧ m' = m then c else 0

@[simp, grind =] theorem monomialCoeff_apply {d : ℕ} {L : Finset (Fin d →₀ ℕ)}
    (i : Fin d) (m : L) (c : ℝ) (i' : Fin d) (m' : L) :
    monomialCoeff i m c i' m' = if i' = i ∧ m' = m then c else 0 := by rfl

@[simp] theorem evalMonomialMatrix_monomialCoeff {d : ℕ} {L : Finset (Fin d →₀ ℕ)}
    (i : Fin d) (m : L) (c : ℝ) (x : Fin d → ℝ) :
    evalMonomialMatrix L (monomialCoeff i m c) x =
      fun j ↦ if j = i then c * MvPolynomial.eval x (MvPolynomial.monomial m.1 1) else 0 := by
  ext j; rw [evalMonomialMatrix_apply]
  by_cases hj : j = i
  · subst hj; simp [mul_comm]
  · simp [hj]

/-- Active support of a sum of elementary monomial coefficient matrices with nonzero weights. -/
theorem matrixSupport_sum_monomialCoeff {d : ℕ} {L : Finset (Fin d →₀ ℕ)}
    (S : Finset (Fin d × L)) (w : Fin d × L → ℝ) (hw : ∀ p ∈ S, w p ≠ 0) :
    matrixSupport (∑ p ∈ S, monomialCoeff p.1 p.2 (w p)) = S := by
  ext ⟨i, m⟩; rw [mem_matrixSupport, Matrix.sum_apply]
  have hsum : (∑ p ∈ S, monomialCoeff p.1 p.2 (w p) i m) =
      if (i, m) ∈ S then w (i, m) else 0 := by
    by_cases hmem : (i, m) ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Finset.sum_eq_single (i, m)]
      · simp
      · rintro ⟨i', m'⟩ _ hne
        simp only [monomialCoeff_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd rfl hne
      · exact fun hnot ↦ absurd hmem hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
      refine Finset.sum_eq_zero fun ⟨i', m'⟩ hp ↦ ?_
      simp only [monomialCoeff_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd hp hmem
  rw [hsum]; by_cases hmem : (i, m) ∈ S <;> simp [hmem, hw (i, m)]

/-- Multivariate polynomial vector field associated to a coefficient matrix $\theta$. -/
def monomialMatrixToPoly {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (θ : Matrix (Fin d) L ℝ) (i : Fin d) : MvPolynomial (Fin d) ℝ :=
  ∑ m : L, MvPolynomial.monomial m.1 (θ i m)

theorem monomialMatrixToPoly_def {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (θ : Matrix (Fin d) L ℝ) (i : Fin d) :
    monomialMatrixToPoly L θ i = ∑ m : L, MvPolynomial.monomial m.1 (θ i m) := by rfl

/-- Evaluating `monomialMatrixToPoly L θ i` at $x$ agrees with `evalMonomialMatrix L θ x i`. -/
@[simp] theorem eval_monomialMatrixToPoly {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (θ : Matrix (Fin d) L ℝ) (x : Fin d → ℝ) (i : Fin d) :
    MvPolynomial.eval x (monomialMatrixToPoly L θ i) = evalMonomialMatrix L θ x i := by
  rw [monomialMatrixToPoly_def, evalMonomialMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, mul_comm]

private lemma totalDegree_finset_sum_le {ι σ : Type*} (S : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (p : ℕ) (hf : ∀ s ∈ S, (f s).totalDegree ≤ p) :
    (∑ s ∈ S, f s).totalDegree ≤ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a S))
      (ih fun s hs ↦ hf s (Finset.mem_insert_of_mem hs)))

/-- Component polynomials represented on $L \subseteq \mathcal{M}_{d, p}$ have degree $\le p$. -/
theorem totalDegree_monomialMatrixToPoly_le {d p : ℕ} {L : Finset (Fin d →₀ ℕ)}
    (hL : L ⊆ monomialExponentsLe d p) (θ : Matrix (Fin d) L ℝ) (i : Fin d) :
    (monomialMatrixToPoly L θ i).totalDegree ≤ p := by
  rw [monomialMatrixToPoly_def]
  refine totalDegree_finset_sum_le Finset.univ _ p fun m _ ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le m.1 (θ i m)).trans ?_
  rw [Finsupp.sum_fintype m.1 (fun _ ↦ id) (fun _ ↦ rfl)]
  exact mem_monomialExponentsLe.mp (hL m.2)

end MultinomialLibraries

/-! ### 3. Library column normalization and componentwise state rescaling -/

section Normalization

variable {X ι κ : Type*}

/-- Column-normalized candidate library $\tilde{N}_k(u) = s_k^{-1} N_k(u)$. -/
def normalizeLibrary (s : κ → ℝ) (lib : κ → X → ι → ℝ) : κ → X → ι → ℝ :=
  fun k x i ↦ (s k)⁻¹ * lib k x i

@[simp, grind =] theorem normalizeLibrary_apply (s : κ → ℝ) (lib : κ → X → ι → ℝ)
    (k : κ) (x : X) (i : ι) : normalizeLibrary s lib k x i = (s k)⁻¹ * lib k x i := by rfl

/-- Evaluation of a linear candidate library $\sum_k \theta_{ik} N_k(x)_i$ at state $x$. -/
def evalLinearLibrary [Fintype κ] (lib : κ → X → ι → ℝ) (θ : Matrix ι κ ℝ) (x : X) : ι → ℝ :=
  fun i ↦ ∑ k, θ i k * lib k x i

@[simp, grind =] theorem evalLinearLibrary_apply [Fintype κ] (lib : κ → X → ι → ℝ)
    (θ : Matrix ι κ ℝ) (x : X) (i : ι) :
    evalLinearLibrary lib θ x i = ∑ k, θ i k * lib k x i := by rfl

/-- Hadamard row-sum representation of `evalLinearLibrary`. -/
theorem evalLinearLibrary_eq_sum_hadamard [Fintype κ] (lib : κ → X → ι → ℝ)
    (θ : Matrix ι κ ℝ) (x : X) (i : ι) :
    evalLinearLibrary lib θ x i = ∑ k, (Matrix.of (fun i k ↦ lib k x i) ⊙ θ) i k := by
  simp [mul_comm]

/-- Column-wise coefficient rescaling $\theta_{ik} \mapsto \theta_{ik} s_k$. -/
def scaleColumns (s : κ → ℝ) (θ : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i k ↦ θ i k * s k

@[simp, grind =] theorem scaleColumns_apply (s : κ → ℝ) (θ : Matrix ι κ ℝ) (i : ι) (k : κ) :
    scaleColumns s θ i k = θ i k * s k := by rfl

/-- Nonzero column scale factors induce a linear bijection on `Matrix ι κ ℝ`. -/
def scaleColumnsLinearEquiv {s : κ → ℝ} (hs : ∀ k, s k ≠ 0) :
    Matrix ι κ ℝ ≃ₗ[ℝ] Matrix ι κ ℝ where
  toFun := scaleColumns s
  invFun := scaleColumns fun k ↦ (s k)⁻¹
  left_inv θ := by ext i k; simp [mul_assoc, mul_inv_cancel₀ (hs k)]
  right_inv θ := by ext i k; simp [mul_assoc, inv_mul_cancel₀ (hs k)]
  map_add' θ₁ θ₂ := by ext i k; simp [add_mul]
  map_smul' c θ := by ext i k; simp [mul_assoc]

@[simp] theorem scaleColumnsLinearEquiv_apply {s : κ → ℝ} (hs : ∀ k, s k ≠ 0)
    (θ : Matrix ι κ ℝ) : scaleColumnsLinearEquiv hs θ = scaleColumns s θ := by rfl

@[simp] theorem scaleColumnsLinearEquiv_symm_apply {s : κ → ℝ} (hs : ∀ k, s k ≠ 0)
    (θ : Matrix ι κ ℝ) :
    (scaleColumnsLinearEquiv hs).symm θ = scaleColumns (fun k ↦ (s k)⁻¹) θ := by rfl

/-- Column normalization compensated by `scaleColumns s` preserves evaluated vector fields. -/
theorem evalLinearLibrary_scaleColumns [Fintype κ] {s : κ → ℝ} (hs : ∀ k, s k ≠ 0)
    (lib : κ → X → ι → ℝ) (θ : Matrix ι κ ℝ) (x : X) :
    evalLinearLibrary (normalizeLibrary s lib) (scaleColumns s θ) x =
      evalLinearLibrary lib θ x := by
  ext i; simp only [evalLinearLibrary_apply, scaleColumns_apply, normalizeLibrary_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_assoc, ← mul_assoc (s k), mul_inv_cancel₀ (hs k), one_mul]

/-- Nonzero column scaling preserves active matrix support. -/
@[simp] theorem matrixSupport_scaleColumns [Fintype ι] [Fintype κ] {s : κ → ℝ}
    (hs : ∀ k, s k ≠ 0) (θ : Matrix ι κ ℝ) :
    matrixSupport (scaleColumns s θ) = matrixSupport θ := by ext ⟨i, k⟩; simp [hs k]

/-- Nonzero column scaling preserves the true positivity ratio. -/
theorem truePositivityRatio_scaleColumns [Fintype ι] [Fintype κ] {s : κ → ℝ}
    (hs : ∀ k, s k ≠ 0) (θ θStar : Matrix ι κ ℝ) :
    truePositivityRatio (scaleColumns s θ) (scaleColumns s θStar) =
      truePositivityRatio θ θStar := by
  classical
  rw [truePositivityRatio_eq_jaccard, truePositivityRatio_eq_jaccard,
    matrixSupport_scaleColumns hs, matrixSupport_scaleColumns hs]

/-- Componentwise state multiplication $(\sigma \odot \bar{x})_i = \sigma_i \bar{x}_i$. -/
def scaleState (σ x : ι → ℝ) : ι → ℝ := fun i ↦ σ i * x i

@[simp, grind =] theorem scaleState_apply (σ x : ι → ℝ) (i : ι) :
    scaleState σ x i = σ i * x i := by rfl

/-- Componentwise state normalization $\bar{x}_i = x_i / \sigma_i$. -/
def normalizeState (σ x : ι → ℝ) : ι → ℝ := fun i ↦ x i / σ i

@[simp, grind =] theorem normalizeState_apply (σ x : ι → ℝ) (i : ι) :
    normalizeState σ x i = x i / σ i := by rfl

@[simp] theorem scaleState_normalizeState {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) (x : ι → ℝ) :
    scaleState σ (normalizeState σ x) = x := by ext i; simp [mul_div_cancel₀ _ (hσ i)]

@[simp] theorem normalizeState_scaleState {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) (xBar : ι → ℝ) :
    normalizeState σ (scaleState σ xBar) = xBar := by ext i; simp [mul_div_cancel_left₀ _ (hσ i)]

/-- Transformed vector field $\bar{F}_i(\bar{x}) = \sigma_i^{-1} F_i(\sigma \odot \bar{x})$. -/
def rescaleVectorField (σ : ι → ℝ) (F : (ι → ℝ) → (ι → ℝ)) (xBar : ι → ℝ) : ι → ℝ :=
  fun i ↦ (σ i)⁻¹ * F (scaleState σ xBar) i

@[simp, grind =] theorem rescaleVectorField_apply (σ : ι → ℝ) (F : (ι → ℝ) → (ι → ℝ))
    (xBar : ι → ℝ) (i : ι) :
    rescaleVectorField σ F xBar i = (σ i)⁻¹ * F (scaleState σ xBar) i := by rfl

/-- Coordinatewise ODE equivalence under state normalization $\bar{x}_i(t) = x_i(t) / \sigma_i$. -/
theorem hasDerivAt_normalizeState_iff {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (F : (ι → ℝ) → (ι → ℝ)) (x : ℝ → ι → ℝ) (t : ℝ) :
    (∀ i, HasDerivAt (fun s ↦ normalizeState σ (x s) i)
      (rescaleVectorField σ F (normalizeState σ (x t)) i) t) ↔
      ∀ i, HasDerivAt (fun s ↦ x s i) (F (x t) i) t := by
  refine forall_congr' fun i ↦ ?_
  rw [rescaleVectorField_apply, scaleState_normalizeState hσ]
  constructor
  · intro h
    have hfun : (fun s ↦ σ i * (x s i / σ i)) = fun s ↦ x s i :=
      funext fun s ↦ mul_div_cancel₀ _ (hσ i)
    have hval : σ i * ((σ i)⁻¹ * F (x t) i) = F (x t) i := by
      rw [← mul_assoc, mul_inv_cancel₀ (hσ i), one_mul]
    simpa only [normalizeState_apply, hfun, hval] using h.const_mul (σ i)
  · intro h
    simpa only [normalizeState_apply, div_eq_inv_mul] using h.div_const (σ i)

/-- Monomial scaling law: $(\sigma \odot \bar{x})^\alpha = (\prod_j \sigma_j^{\alpha_j})
\bar{x}^\alpha$. -/
theorem eval_monomial_scaleState [Fintype ι] (σ xBar : ι → ℝ) (α : ι →₀ ℕ) :
    MvPolynomial.eval (scaleState σ xBar) (MvPolynomial.monomial α (1 : ℝ)) =
      (∏ j, σ j ^ α j) * MvPolynomial.eval xBar (MvPolynomial.monomial α (1 : ℝ)) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, one_mul,
    Finsupp.prod_pow, Finsupp.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [scaleState_apply, mul_pow]

/-- Closed-form inverse coefficient recovery map $\theta^{\mathrm{orig}}_{i, \alpha} =
\sigma_i (\prod_j \sigma_j^{-\alpha_j}) \theta^{\mathrm{scaled}}_{i, \alpha}$. -/
def recoverScaledCoeffs {d : ℕ} {L : Finset (Fin d →₀ ℕ)} (σ : Fin d → ℝ)
    (θScaled : Matrix (Fin d) L ℝ) : Matrix (Fin d) L ℝ :=
  Matrix.of fun i m ↦ σ i * (∏ j, (σ j) ^ (-(m.1 j : ℤ))) * θScaled i m

@[simp, grind =] theorem recoverScaledCoeffs_apply {d : ℕ} {L : Finset (Fin d →₀ ℕ)}
    (σ : Fin d → ℝ) (θScaled : Matrix (Fin d) L ℝ) (i : Fin d) (m : L) :
    recoverScaledCoeffs σ θScaled i m =
      σ i * (∏ j, (σ j) ^ (-(m.1 j : ℤ))) * θScaled i m := by rfl

/-- Rescaling the vector field of `recoverScaledCoeffs σ θScaled` recovers
`evalMonomialMatrix L θScaled` identically. -/
theorem rescaleVectorField_evalMonomialMatrix_recoverScaledCoeffs {d : ℕ}
    (L : Finset (Fin d →₀ ℕ)) {σ : Fin d → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (θScaled : Matrix (Fin d) L ℝ) (xBar : Fin d → ℝ) :
    rescaleVectorField σ (evalMonomialMatrix L (recoverScaledCoeffs σ θScaled)) xBar =
      evalMonomialMatrix L θScaled xBar := by
  ext i
  rw [rescaleVectorField_apply, evalMonomialMatrix_apply, evalMonomialMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_monomial_scaleState, recoverScaledCoeffs_apply]
  have hprod : (∏ j, σ j ^ m.1 j) * (∏ j, σ j ^ (-(m.1 j : ℤ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [← zpow_natCast (σ j) (m.1 j), ← zpow_add₀ (hσ j), add_neg_cancel, zpow_zero]
  linear_combination
    (MvPolynomial.eval xBar (MvPolynomial.monomial m.1 1) * θScaled i m) *
      ((σ i)⁻¹ * σ i * hprod + inv_mul_cancel₀ (hσ i))

/-- Evaluating the recovered unscaled monomial model at $x$ equals $\sigma \odot
\bar{F}(\bar{x})$ at $\bar{x}_i = x_i / \sigma_i$. -/
theorem evalMonomialMatrix_recoverScaledCoeffs {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    {σ : Fin d → ℝ} (hσ : ∀ i, σ i ≠ 0) (θScaled : Matrix (Fin d) L ℝ) (x : Fin d → ℝ) :
    evalMonomialMatrix L (recoverScaledCoeffs σ θScaled) x =
      scaleState σ (evalMonomialMatrix L θScaled (normalizeState σ x)) := by
  have h := rescaleVectorField_evalMonomialMatrix_recoverScaledCoeffs L hσ θScaled
    (normalizeState σ x)
  ext i; have hi := congr_fun h i
  rw [rescaleVectorField_apply, scaleState_normalizeState hσ] at hi
  rw [scaleState_apply, ← hi, ← mul_assoc, mul_inv_cancel₀ (hσ i), one_mul]

/-- Closed-form inverse coefficient recovery preserves `matrixSupport` for nonzero state scales. -/
@[simp] theorem matrixSupport_recoverScaledCoeffs {d : ℕ} {L : Finset (Fin d →₀ ℕ)}
    {σ : Fin d → ℝ} (hσ : ∀ i, σ i ≠ 0) (θScaled : Matrix (Fin d) L ℝ) :
    matrixSupport (recoverScaledCoeffs σ θScaled) = matrixSupport θScaled := by
  ext ⟨i, m⟩
  have hfac : σ i * (∏ j, σ j ^ (-(m.1 j : ℤ))) ≠ 0 :=
    mul_ne_zero (hσ i) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hσ j))
  rw [mem_matrixSupport, mem_matrixSupport, recoverScaledCoeffs_apply, mul_ne_zero_iff]
  exact and_iff_right hfac

/-- Closed-form inverse coefficient recovery preserves `truePositivityRatio`. -/
theorem truePositivityRatio_recoverScaledCoeffs {d : ℕ} {L : Finset (Fin d →₀ ℕ)}
    {σ : Fin d → ℝ} (hσ : ∀ i, σ i ≠ 0) (θScaled θScaledStar : Matrix (Fin d) L ℝ) :
    truePositivityRatio (recoverScaledCoeffs σ θScaled) (recoverScaledCoeffs σ θScaledStar) =
      truePositivityRatio θScaled θScaledStar := by
  rw [truePositivityRatio_eq_jaccard, truePositivityRatio_eq_jaccard,
    matrixSupport_recoverScaledCoeffs hσ, matrixSupport_recoverScaledCoeffs hσ]

end Normalization

end

end Papers.arxiv_2406_06707
