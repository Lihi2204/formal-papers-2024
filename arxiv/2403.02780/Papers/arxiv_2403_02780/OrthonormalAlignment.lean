module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiyu Nosaka, Yamato Suetake, Yuichi
   Takano, Akiko Yoshise, "Data Collaboration Analysis with Orthonormal Basis Selection and
   Alignment", arXiv:2403.02780 (v9), https://arxiv.org/abs/2403.02780, DOI:
   https://doi.org/10.1016/j.compeleceng.2026.111192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2403_02780.Defs

import Mathlib.Tactic

/-!
# Orthonormal Basis Alignment, Orthogonal Procrustes Uniqueness, and Concordance

Formalization of the Orthonormal Data Collaboration (ODC) alignment procedure and its
theoretical guarantees from `arXiv:2403.02780v9`:

1. **GOPP and OPP formulations**: `goppObjective`, `oppObjective`, global minimum `0`
   (`gopp_global_min`), and equivalence with per-user trace maximization (`opp_term_eq_trace`,
   `oppObjective_eq_trace_sum`, `isMinOn_oppObjective_iff_forall_isMaxOn_trace`).
2. **Gram positive definiteness and ODC alignment**: `(A_iᵀ * A_i).PosDef` under `DCAssumption`,
   invertibility of `A_iᵀ * A_0 * O` under `ODCAssumption`, `odcMatrixFromSVD`, and `odcAlign`.
3. **Uniqueness, orthogonal concordance, and invariance**: `Matrix.traceMaximizerSet` uniqueness
   for `A_iᵀ * A_0 * O` (`odc_svd_eq_transpose_transition_mul`), unique OPP minimizer
   (`opp_unique_minimizer_eq`), orthogonal concordance (`orthogonal_concordance_of_svd`,
   `odcAlign_isOrthogonallyConcordant`), and target-basis invariance
   (`odc_target_basis_invariance`).

## Main declarations

- GOPP / OPP & trace equivalence: `goppObjective`, `oppObjective`, `gopp_global_min`,
  `opp_term_eq_trace`, `oppObjective_eq_trace_sum`,
  `isMinOn_oppObjective_iff_forall_isMaxOn_trace`.
- Gram invertibility & alignment map: `posDef_anchorRep_transpose_mul_self`,
  `det_anchorRep_transpose_mul_self_ne_zero`, `det_anchorRep_transpose_mul_anchor_ne_zero`,
  `odcMatrixFromSVD`, `odcAlign`.
- Uniqueness, concordance & invariance: `traceMaximizerSet_transpose_anchor_mul_eq_singleton`,
  `trace_transpose_mul_anchor_le`, `trace_transpose_mul_anchor_eq_iff`,
  `odc_svd_eq_transpose_transition_mul_of_svd`, `odc_svd_eq_transpose_transition_mul`,
  `opp_unique_minimizer_eq`, `orthogonal_concordance_of_svd`,
  `odcAlign_eq_transpose_transition_mul`, `odcAlign_isOrthogonallyConcordant`,
  `odcAlign_isLeast_oppObjective`, `odc_target_basis_invariance`,
  `exists_odc_orthogonalConcordance_witness`.

## Source correspondence

- `main.tex:1254-1265` (`prob: GOPP`): `goppObjective`, `gopp_global_min`.
- `main.tex:1267-1309` (`OPP`, `eq: ODC_Gi`, `alg: ODC`): `oppObjective`, `odcMatrixFromSVD`,
  `odcAlign`.
- `main.tex:1323-1380` (`theorem: orthogonal concordance`, `eq: GOPP_trace`, `eq: procrustes_ED`):
  `opp_term_eq_trace`, `oppObjective_eq_trace_sum`,
  `isMinOn_oppObjective_iff_forall_isMaxOn_trace`, `posDef_anchorRep_transpose_mul_self`,
  `trace_transpose_mul_anchor_le`, `trace_transpose_mul_anchor_eq_iff`,
  `odc_svd_eq_transpose_transition_mul`, `opp_unique_minimizer_eq`,
  `orthogonal_concordance_of_svd`, `odcAlign_isOrthogonallyConcordant`,
  `odc_target_basis_invariance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02780

section L2OpHelpers

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

private lemma l2_opNorm_le_one_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) : ‖Q‖ ≤ 1 := by
  rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, hQ, sub_self]
  exact Matrix.PosSemidef.zero

private lemma abs_trace_mul_le_nuclearNorm_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    |(C * Q).trace| ≤ Matrix.nuclearNorm C :=
  Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (l2_opNorm_le_one_of_orthogonal hQ)

private lemma mem_traceMaximizerSet_of_orthogonal_of_trace_eq {n : Type*} [Fintype n]
    [DecidableEq n] {C Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1)
    (htr : (C * Q).trace = Matrix.nuclearNorm C) : Q ∈ Matrix.traceMaximizerSet C :=
  Matrix.mem_traceMaximizerSet_iff.mpr ⟨l2_opNorm_le_one_of_orthogonal hQ, htr⟩

end L2OpHelpers

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### 1. GOPP and OPP formulations, global minima, and trace equivalence -/

section GOPPAndOPP

/-- Generalized Orthogonal Procrustes Problem (GOPP) objective (`prob: GOPP`):
`∑ i, ‖A_i G_i - Z‖_F²`. -/
noncomputable def goppObjective {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (Z : Matrix (Fin a) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) : ℝ :=
  ∑ i : Fin c, ‖A_rep i * G i - Z‖ ^ 2

/-- Definitional expansion of `goppObjective`. -/
theorem goppObjective_def {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (Z : Matrix (Fin a) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    goppObjective A_rep Z G = ∑ i : Fin c, ‖A_rep i * G i - Z‖ ^ 2 := by rfl

/-- The GOPP objective is always nonnegative. -/
theorem goppObjective_nonneg {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (Z : Matrix (Fin a) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    0 ≤ goppObjective A_rep Z G := by
  rw [goppObjective_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Orthogonal Procrustes Problem (OPP) objective (`OPP`) with `Z = A_0 * O`:
`∑ i, ‖A_i G_i - A_0 O‖_F²`. -/
noncomputable def oppObjective {c a ℓ : ℕ} [NeZero c]
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (O : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) : ℝ :=
  goppObjective A_rep (A_rep 0 * O) G

/-- Definitional expansion of `oppObjective`. -/
theorem oppObjective_def {c a ℓ : ℕ} [NeZero c] (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    oppObjective A_rep O G = goppObjective A_rep (A_rep 0 * O) G := by rfl

/-- Expanded sum formula for `oppObjective`. -/
theorem oppObjective_eq_sum {c a ℓ : ℕ} [NeZero c] (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    oppObjective A_rep O G = ∑ i : Fin c, ‖A_rep i * G i - A_rep 0 * O‖ ^ 2 := by
  rw [oppObjective_def, goppObjective_def]

/-- The OPP objective is always nonnegative. -/
theorem oppObjective_nonneg {c a ℓ : ℕ} [NeZero c] (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    0 ≤ oppObjective A_rep O G :=
  goppObjective_nonneg A_rep (A_rep 0 * O) G

private lemma orthogonalGroup_transpose_mem {ℓ : ℕ} {Q : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ _).mpr ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ)

/-- Under `ODCAssumption` and `O ∈ O(ℓ)`, `((F 0)ᵀ * F i)ᵀ * O ∈ O(ℓ)`. -/
theorem ODCAssumption.transpose_transition_mul_mem_orthogonalGroup {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c) :
    ((F 0)ᵀ * F i)ᵀ * O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ :=
  (Matrix.orthogonalGroup (Fin ℓ) ℝ).mul_mem
    (orthogonalGroup_transpose_mem (h.transpose_mul_self_mem_orthogonalGroup i).1) hO

/-- Under `ODCAssumption`, `F i * (((F 0)ᵀ * F i)ᵀ * O) = F 0 * O`. -/
theorem ODCAssumption.mul_transpose_transition_mul {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin c) :
    F i * (((F 0)ᵀ * F i)ᵀ * O) = F 0 * O := by
  obtain ⟨hEorth, hFeq⟩ := h.transpose_mul_self_mem_orthogonalGroup i
  have hEEt : ((F 0)ᵀ * F i) * ((F 0)ᵀ * F i)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp hEorth
  calc F i * (((F 0)ᵀ * F i)ᵀ * O)
      = (F 0 * ((F 0)ᵀ * F i)) * (((F 0)ᵀ * F i)ᵀ * O) := by rw [← hFeq]
    _ = F 0 * (((F 0)ᵀ * F i) * ((F 0)ᵀ * F i)ᵀ) * O := by simp only [Matrix.mul_assoc]
    _ = F 0 * O := by rw [hEEt, Matrix.mul_one]

/-- Under `ODCAssumption`, `anchorRep A (F i) * (((F 0)ᵀ * F i)ᵀ * O) = anchorRep A (F 0) * O`. -/
theorem ODCAssumption.anchorRep_mul_transpose_transition_mul {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin c) :
    anchorRep A (F i) * (((F 0)ᵀ * F i)ᵀ * O) = anchorRep A (F 0) * O := by
  rw [anchorRep_def, anchorRep_def, Matrix.mul_assoc, h.mul_transpose_transition_mul O i,
    ← Matrix.mul_assoc]

/-- Under `ODCAssumption`, `anchorRep A (F 0) = anchorRep A (F i) * ((F 0)ᵀ * F i)ᵀ`. -/
theorem ODCAssumption.anchorRep_ref_eq_anchorRep_mul {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) (i : Fin c) :
    anchorRep A (F 0) = anchorRep A (F i) * ((F 0)ᵀ * F i)ᵀ := by
  simpa only [Matrix.mul_one] using (h.anchorRep_mul_transpose_transition_mul 1 i).symm

/-- Global minimum of the GOPP problem (`prob: GOPP`): under `ODCAssumption`, for any
`O ∈ O(ℓ)`, `Z* = A_0 O` and `G_i* = E_iᵀ O` are orthogonal and attain the global minimum `0`. -/
theorem gopp_global_min {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    let Zstar : Matrix (Fin a) (Fin ℓ) ℝ := anchorRep A (F 0) * O
    let Gstar : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun i ↦ ((F 0)ᵀ * F i)ᵀ * O
    (∀ i, Gstar i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) ∧
      goppObjective (fun i ↦ anchorRep A (F i)) Zstar Gstar = 0 ∧
      IsLeast
        ((fun p : Matrix (Fin a) (Fin ℓ) ℝ × (Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) ↦
          goppObjective (fun i ↦ anchorRep A (F i)) p.1 p.2) ''
          {p | ∀ i, p.2 i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ}) 0 := by
  dsimp only
  have hGstar : ∀ i, ((F 0)ᵀ * F i)ᵀ * O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ :=
    fun i ↦ h.transpose_transition_mul_mem_orthogonalGroup hO i
  have hval : goppObjective (fun i ↦ anchorRep A (F i)) (anchorRep A (F 0) * O)
      (fun i ↦ ((F 0)ᵀ * F i)ᵀ * O) = 0 := by
    rw [goppObjective_def]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [h.anchorRep_mul_transpose_transition_mul O i, sub_self, norm_zero, zero_pow two_ne_zero]
  refine ⟨hGstar, hval, ⟨⟨⟨anchorRep A (F 0) * O, fun i ↦ ((F 0)ᵀ * F i)ᵀ * O⟩, hGstar, hval⟩, ?_⟩⟩
  rintro _ ⟨⟨Z, G⟩, -, rfl⟩; exact goppObjective_nonneg _ Z G

/-- Frobenius-trace expansion of a single OPP summand for orthogonal `G_i, O ∈ O(ℓ)`:
`‖A_i G_i - A_0 O‖_F² = ‖A_i‖_F² + ‖A_0‖_F² - 2 * tr(G_iᵀ A_iᵀ A_0 O)`. -/
theorem opp_term_eq_trace {a ℓ : ℕ} (A_i A_0 : Matrix (Fin a) (Fin ℓ) ℝ)
    {G_i O : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hGi : G_i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    ‖A_i * G_i - A_0 * O‖ ^ 2 =
      ‖A_i‖ ^ 2 + ‖A_0‖ ^ 2 - 2 * (G_iᵀ * (A_iᵀ * A_0 * O)).trace := by
  have hGit : G_iᵀ * G_i = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hGi
  have hOOt : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hO
  have hnorm_O : ‖A_0 * O‖ ^ 2 = ‖A_0‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul]
    rw [show Oᵀ * A_0ᵀ * (A_0 * O) = Oᵀ * ((A_0ᵀ * A_0) * O) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, hOOt, Matrix.mul_one]
  have htr : ((A_0 * O)ᵀ * A_i * G_i).trace = (G_iᵀ * (A_iᵀ * A_0 * O)).trace := by
    rw [← Matrix.trace_transpose (G_iᵀ * (A_iᵀ * A_0 * O))]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [norm_sub_rev, Matrix.frobenius_sub_mul_sq_eq (A_0 * O) A_i hGit, hnorm_O, htr]
  ring

/-- Trace-sum formula for `oppObjective` (`eq: GOPP_trace`) over `O ∈ O(ℓ)` and `G_i ∈ O(ℓ)`. -/
theorem oppObjective_eq_trace_sum {c a ℓ : ℕ} [NeZero c]
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hG : ∀ i, G i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    oppObjective A_rep O G =
      (∑ i : Fin c, (‖A_rep i‖ ^ 2 + ‖A_rep 0‖ ^ 2)) -
        2 * ∑ i : Fin c, ((G i)ᵀ * ((A_rep i)ᵀ * A_rep 0 * O)).trace := by
  rw [oppObjective_eq_sum]
  simp_rw [opp_term_eq_trace (A_rep _) (A_rep 0) (hG _) hO]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

/-- Minimizing `oppObjective A_rep O` over `G_i ∈ O(ℓ)` is equivalent to maximizing
`tr(G_iᵀ A_iᵀ A_0 O)` over `O(ℓ)` independently for each `i : Fin c` (`eq: GOPP_trace`). -/
theorem isMinOn_oppObjective_iff_forall_isMaxOn_trace {c a ℓ : ℕ} [NeZero c]
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hG : ∀ i, G i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    IsMinOn (oppObjective A_rep O)
        {G' : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ |
          ∀ i, G' i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ} G ↔
      ∀ i : Fin c, IsMaxOn
        (fun Q : Matrix (Fin ℓ) (Fin ℓ) ℝ ↦ (Qᵀ * ((A_rep i)ᵀ * A_rep 0 * O)).trace)
        {Q : Matrix (Fin ℓ) (Fin ℓ) ℝ | Q ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ} (G i) := by
  classical
  constructor
  · intro hmin i₀ Q hQ
    dsimp only [Set.mem_ofPred_eq] at hQ ⊢
    let G' : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun j ↦ if j = i₀ then Q else G j
    have hG' : ∀ j, G' j ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ := fun j ↦ by
      dsimp only [G']; split_ifs; exacts [hQ, hG j]
    have hle : oppObjective A_rep O G ≤ oppObjective A_rep O G' := hmin hG'
    rw [oppObjective_eq_trace_sum A_rep hO hG, oppObjective_eq_trace_sum A_rep hO hG'] at hle
    have hsum_le : ∑ j : Fin c, ((G' j)ᵀ * ((A_rep j)ᵀ * A_rep 0 * O)).trace ≤
        ∑ j : Fin c, ((G j)ᵀ * ((A_rep j)ᵀ * A_rep 0 * O)).trace := by linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum_le
    have herase : ∑ j ∈ Finset.univ.erase i₀, ((G' j)ᵀ * ((A_rep j)ᵀ * A_rep 0 * O)).trace =
        ∑ j ∈ Finset.univ.erase i₀, ((G j)ᵀ * ((A_rep j)ᵀ * A_rep 0 * O)).trace :=
      Finset.sum_congr rfl fun j hj ↦ by simp [G', (Finset.mem_erase.mp hj).1]
    rw [herase] at hsum_le
    simpa [G'] using le_of_add_le_add_right hsum_le
  · intro hmax G' hG'
    change oppObjective A_rep O G ≤ oppObjective A_rep O G'
    rw [oppObjective_eq_trace_sum A_rep hO hG, oppObjective_eq_trace_sum A_rep hO hG']
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hmax i (hG' i)
    linarith

end GOPPAndOPP

/-! ### 2. Positive definiteness, invertibility, and the ODC alignment map -/

section AlignmentDef

/-- Under `DCAssumption`, every transformed anchor Gram matrix `A_iᵀ * A_i` is positive
definite. -/
theorem posDef_anchorRep_transpose_mul_self {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : DCAssumption A F) (i : Fin c) :
    ((anchorRep A (F i))ᵀ * anchorRep A (F i)).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (anchorRep A (F i)) (h.anchorRep_mulVec_injective i)

/-- Under `DCAssumption`, `det (A_iᵀ * A_i) ≠ 0` for every user `i : Fin c`. -/
theorem det_anchorRep_transpose_mul_self_ne_zero {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : DCAssumption A F) (i : Fin c) :
    ((anchorRep A (F i))ᵀ * anchorRep A (F i)).det ≠ 0 :=
  (posDef_anchorRep_transpose_mul_self h i).det_pos.ne'

private lemma det_ne_zero_of_mem_orthogonalGroup {ℓ : ℕ} {Q : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) : Q.det ≠ 0 := fun h0 ↦ by
  have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ); simp [h0] at h1

/-- Under `ODCAssumption`, `A_iᵀ * A_0 * O = (A_iᵀ * A_i) * (((F 0)ᵀ * F i)ᵀ * O)`. -/
theorem ODCAssumption.anchorRep_transpose_mul_anchor_eq {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin c) :
    (anchorRep A (F i))ᵀ * anchorRep A (F 0) * O =
      ((anchorRep A (F i))ᵀ * anchorRep A (F i)) * (((F 0)ᵀ * F i)ᵀ * O) := by
  rw [h.anchorRep_ref_eq_anchorRep_mul i]; simp only [Matrix.mul_assoc]

/-- Under `ODCAssumption` and `O ∈ O(ℓ)`, `det (A_iᵀ * A_0 * O) ≠ 0` for every `i : Fin c`. -/
theorem det_anchorRep_transpose_mul_anchor_ne_zero {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c) :
    ((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O).det ≠ 0 := by
  rw [h.anchorRep_transpose_mul_anchor_eq O i, Matrix.det_mul]
  exact mul_ne_zero (det_anchorRep_transpose_mul_self_ne_zero h.toDCAssumption i)
    (det_ne_zero_of_mem_orthogonalGroup (h.transpose_transition_mul_mem_orthogonalGroup hO i))

/-- Construct `D.U * D.Vᵀ` from a square compact SVD `D : Matrix.CompactSVD ℓ ℓ ℓ`
(`eq: ODC_Gi`, `alg: ODC`). -/
def odcMatrixFromSVD {ℓ : ℕ} (D : Matrix.CompactSVD ℓ ℓ ℓ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  D.U * D.Vᵀ

/-- Definitional expansion of `odcMatrixFromSVD`. -/
theorem odcMatrixFromSVD_def {ℓ : ℕ} (D : Matrix.CompactSVD ℓ ℓ ℓ) :
    odcMatrixFromSVD D = D.U * D.Vᵀ := by rfl

/-- Entrywise evaluation of `odcMatrixFromSVD`. -/
@[simp, grind =]
theorem odcMatrixFromSVD_apply {ℓ : ℕ} (D : Matrix.CompactSVD ℓ ℓ ℓ) (r s : Fin ℓ) :
    odcMatrixFromSVD D r s = (D.U * D.Vᵀ) r s := by rfl

/-- If `D : Matrix.CompactSVD ℓ ℓ ℓ` is a compact SVD of `M`, then `odcMatrixFromSVD D ∈ O(ℓ)`. -/
theorem odcMatrixFromSVD_mem_orthogonalGroup {ℓ : ℕ} {D : Matrix.CompactSVD ℓ ℓ ℓ}
    {M : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hD : D.IsCompactSVD M) :
    odcMatrixFromSVD D ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ := by
  rcases hD with ⟨hU, hV, -, -⟩
  rw [odcMatrixFromSVD_def]
  exact (Matrix.orthogonalGroup (Fin ℓ) ℝ).mul_mem
    ((mem_orthogonalGroup_iff_isOrthonormalCols _).mpr hU)
    (orthogonalGroup_transpose_mem ((mem_orthogonalGroup_iff_isOrthonormalCols _).mpr hV))

/-- ODC alignment (`alg: ODC`): `U_i * V_iᵀ` from the thin SVD of `(A_rep i)ᵀ * A_rep 0 * O`. -/
noncomputable def odcAlign {c a ℓ : ℕ} [NeZero c]
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin c) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  odcMatrixFromSVD ((Matrix.canonicalThinSVD ((A_rep i)ᵀ * A_rep 0 * O)).castRank (min_self ℓ))

/-- Definitional expansion of `odcAlign`. -/
theorem odcAlign_def {c a ℓ : ℕ} [NeZero c]
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin c) :
    odcAlign A_rep O i = odcMatrixFromSVD
      ((Matrix.canonicalThinSVD ((A_rep i)ᵀ * A_rep 0 * O)).castRank (min_self ℓ)) := by rfl

/-- Every matrix produced by `odcAlign` belongs to `Matrix.orthogonalGroup (Fin ℓ) ℝ`. -/
theorem odcAlign_mem_orthogonalGroup {c a ℓ : ℕ} [NeZero c]
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (O : Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin c) :
    odcAlign A_rep O i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ := by
  rw [odcAlign_def]
  exact odcMatrixFromSVD_mem_orthogonalGroup
    ((Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (min_self ℓ))

end AlignmentDef

/-! ### 3. Closed-form OPP uniqueness, orthogonal concordance, and target-basis invariance -/

section OrthogonalConcordance

private lemma nuclearNorm_transpose_anchor_mul {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c) :
    Matrix.nuclearNorm (((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O)ᵀ) =
      ((anchorRep A (F i))ᵀ * anchorRep A (F i)).trace := by
  have hGstar : ((((F 0)ᵀ * F i)ᵀ * O)ᵀ) * (((F 0)ᵀ * F i)ᵀ * O) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp (h.transpose_transition_mul_mem_orthogonalGroup hO i)
  rw [Matrix.nuclearNorm_transpose, h.anchorRep_transpose_mul_anchor_eq O i,
    Matrix.nuclearNorm_mul_orthogonal hGstar,
    Matrix.nuclearNorm_of_posSemidef
      (posDef_anchorRep_transpose_mul_self h.toDCAssumption i).posSemidef]

/-- Under `ODCAssumption` and `O ∈ O(ℓ)`, the trace-maximizer set of `(A_iᵀ * A_0 * O)ᵀ` is the
singleton `{((F 0)ᵀ * F i)ᵀ * O}`. -/
theorem traceMaximizerSet_transpose_anchor_mul_eq_singleton {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c) :
    Matrix.traceMaximizerSet (((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O)ᵀ) =
      {((F 0)ᵀ * F i)ᵀ * O} := by
  let A_i := anchorRep A (F i)
  let M_i := A_iᵀ * anchorRep A (F 0) * O
  let Gstar := ((F 0)ᵀ * F i)ᵀ * O
  have hGstar_orth := h.transpose_transition_mul_mem_orthogonalGroup hO i
  have hGstar_gram : Gstarᵀ * Gstar = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hGstar_orth
  have hGstar_gram' : Gstar * Gstarᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hGstar_orth
  have hsym : (A_iᵀ * A_i)ᵀ = A_iᵀ * A_i := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr : (M_iᵀ * Gstar).trace = Matrix.nuclearNorm (M_iᵀ) := by
    rw [nuclearNorm_transpose_anchor_mul h hO i,
      show M_i = (A_iᵀ * A_i) * Gstar from h.anchorRep_transpose_mul_anchor_eq O i,
      Matrix.transpose_mul, hsym, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hGstar_gram', Matrix.one_mul]
  have hmem := mem_traceMaximizerSet_of_orthogonal_of_trace_eq hGstar_gram htr
  have hdet : (M_iᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact det_anchorRep_transpose_mul_anchor_ne_zero h hO i
  exact ((Matrix.subsingleton_traceMaximizerSet_iff_det_ne_zero (M_iᵀ)).mpr
    hdet).eq_singleton_of_mem hmem

/-- Spectral trace upper bound (`eq: GOPP_trace`, `eq: procrustes_ED`): under `ODCAssumption`
and `O ∈ O(ℓ)`, for every `G ∈ O(ℓ)`, `tr(Gᵀ * A_iᵀ * A_0 * O) ≤ tr(A_iᵀ * A_i)`. -/
theorem trace_transpose_mul_anchor_le {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c)
    {G : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hG : G ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    (Gᵀ * ((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O)).trace ≤
      ((anchorRep A (F i))ᵀ * anchorRep A (F i)).trace := by
  let M_i := (anchorRep A (F i))ᵀ * anchorRep A (F 0) * O
  have hG_gram : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hG
  have htr_eq : (Gᵀ * M_i).trace = (M_iᵀ * G).trace := by
    rw [← Matrix.trace_transpose (M_iᵀ * G), Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (Gᵀ * M_i).trace = (M_iᵀ * G).trace := htr_eq
    _ ≤ |(M_iᵀ * G).trace| := le_abs_self _
    _ ≤ Matrix.nuclearNorm (M_iᵀ) := abs_trace_mul_le_nuclearNorm_of_orthogonal (M_iᵀ) hG_gram
    _ = ((anchorRep A (F i))ᵀ * anchorRep A (F i)).trace := nuclearNorm_transpose_anchor_mul h hO i

/-- Equality in the spectral trace bound holds for `G ∈ O(ℓ)` if and only if
`G = ((F 0)ᵀ * F i)ᵀ * O`. -/
theorem trace_transpose_mul_anchor_eq_iff {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c)
    {G : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hG : G ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    (Gᵀ * ((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O)).trace =
        ((anchorRep A (F i))ᵀ * anchorRep A (F i)).trace ↔
      G = ((F 0)ᵀ * F i)ᵀ * O := by
  let M_i := (anchorRep A (F i))ᵀ * anchorRep A (F 0) * O
  have hG_gram : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hG
  have htr_eq : (Gᵀ * M_i).trace = (M_iᵀ * G).trace := by
    rw [← Matrix.trace_transpose (M_iᵀ * G), Matrix.transpose_mul, Matrix.transpose_transpose]
  have hnuc := nuclearNorm_transpose_anchor_mul h hO i
  constructor
  · intro htr
    have hmem := mem_traceMaximizerSet_of_orthogonal_of_trace_eq hG_gram
      (by rw [← htr_eq, htr, hnuc])
    rwa [traceMaximizerSet_transpose_anchor_mul_eq_singleton h hO i, Set.mem_singleton_iff]
      at hmem
  · rintro rfl
    have hmem : ((F 0)ᵀ * F i)ᵀ * O ∈ Matrix.traceMaximizerSet (M_iᵀ) := by
      rw [traceMaximizerSet_transpose_anchor_mul_eq_singleton h hO i, Set.mem_singleton_iff]
    rw [htr_eq, (Matrix.mem_traceMaximizerSet_iff.mp hmem).2, hnuc]

/-- Raw-SVD characterization of the ODC closed-form Procrustes factor: under `ODCAssumption` and
`O ∈ O(ℓ)`, any real SVD `A_iᵀ * A_0 * O = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`,
and `σ ≥ 0` satisfies `U * Vᵀ = ((F 0)ᵀ * F i)ᵀ * O`. -/
theorem odc_svd_eq_transpose_transition_mul_of_svd {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c)
    {U V : Matrix (Fin ℓ) (Fin ℓ) ℝ} {σ : Fin ℓ → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hSVD : (anchorRep A (F i))ᵀ * anchorRep A (F 0) * O = U * Matrix.diagonal σ * Vᵀ) :
    U * Vᵀ = ((F 0)ᵀ * F i)ᵀ * O := by
  let M_i := (anchorRep A (F i))ᵀ * anchorRep A (F 0) * O
  have hSVDt : M_iᵀ = V * Matrix.diagonal σ * Uᵀ := by
    rw [show M_i = U * Matrix.diagonal σ * Vᵀ from hSVD, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hdet : (M_iᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact det_anchorRep_transpose_mul_anchor_ne_zero h hO i
  have hmem : U * Vᵀ ∈ Matrix.traceMaximizerSet (M_iᵀ) := by
    rw [Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hV hU hσ hSVDt hdet]; rfl
  rwa [traceMaximizerSet_transpose_anchor_mul_eq_singleton h hO i, Set.mem_singleton_iff] at hmem

/-- `CompactSVD.IsCompactSVD` characterization of the ODC closed-form Procrustes factor: under
`ODCAssumption` and `O ∈ O(ℓ)`, any `D : Matrix.CompactSVD ℓ ℓ ℓ` with
`D.IsCompactSVD (A_iᵀ * A_0 * O)` satisfies `D.U * D.Vᵀ = ((F 0)ᵀ * F i)ᵀ * O`. -/
theorem odc_svd_eq_transpose_transition_mul {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c)
    {D : Matrix.CompactSVD ℓ ℓ ℓ}
    (hD : D.IsCompactSVD ((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O)) :
    D.U * D.Vᵀ = ((F 0)ᵀ * F i)ᵀ * O := by
  rw [Matrix.CompactSVD.isCompactSVD_iff, Matrix.CompactSVD.eval_def] at hD
  exact odc_svd_eq_transpose_transition_mul_of_svd h hO i hD.1 hD.2.1 hD.2.2.1 hD.2.2.2

/-- Uniqueness of the single-user OPP minimizer: under `ODCAssumption` and `O ∈ O(ℓ)`,
`G ∈ O(ℓ)` minimizes `G' ↦ ‖A_i G' - A_0 O‖_F²` over `O(ℓ)` iff `G = ((F 0)ᵀ * F i)ᵀ * O`. -/
theorem opp_unique_minimizer_eq {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c)
    {G : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hG : G ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    IsMinOn (fun G' ↦ ‖anchorRep A (F i) * G' - anchorRep A (F 0) * O‖ ^ 2)
        {G' : Matrix (Fin ℓ) (Fin ℓ) ℝ | G' ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ} G ↔
      G = ((F 0)ᵀ * F i)ᵀ * O := by
  let A_i := anchorRep A (F i)
  let A_0 := anchorRep A (F 0)
  let Gstar := ((F 0)ᵀ * F i)ᵀ * O
  have hGstar_orth := h.transpose_transition_mul_mem_orthogonalGroup hO i
  have hzero : ‖A_i * Gstar - A_0 * O‖ ^ 2 = 0 := by
    rw [h.anchorRep_mul_transpose_transition_mul O i, sub_self, norm_zero, zero_pow two_ne_zero]
  constructor
  · intro hmin
    have heq0 : ‖A_i * G - A_0 * O‖ ^ 2 = 0 :=
      le_antisymm ((hmin hGstar_orth).trans_eq hzero) (sq_nonneg _)
    have hexp := opp_term_eq_trace A_i A_0 hG hO
    have hexp_star := opp_term_eq_trace A_i A_0 hGstar_orth hO
    have htr_star := (trace_transpose_mul_anchor_eq_iff h hO i hGstar_orth).mpr rfl
    exact (trace_transpose_mul_anchor_eq_iff h hO i hG).mp (by linarith)
  · rintro rfl G' _
    dsimp only [Set.mem_ofPred_eq]; rw [hzero]; exact sq_nonneg _

/-- **Orthogonal Concordance of ODC** (`theorem: orthogonal concordance`): under `ODCAssumption`,
for any `O ∈ O(ℓ)` and compact SVDs `D i` of `A_iᵀ * A_0 * O`, `G* i = (D i).U * (D i).Vᵀ`
equals `((F 0)ᵀ * F i)ᵀ * O`, satisfies `IsOrthogonallyConcordant F G*`, and attains the global
minimum `0` of `oppObjective`. -/
theorem orthogonal_concordance_of_svd {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ)
    (D : (i : Fin c) → Matrix.CompactSVD ℓ ℓ ℓ)
    (hD : ∀ i : Fin c, (D i).IsCompactSVD ((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O)) :
    let Gstar : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun i ↦ (D i).U * (D i).Vᵀ
    (∀ i : Fin c, Gstar i = ((F 0)ᵀ * F i)ᵀ * O) ∧
      IsOrthogonallyConcordant F Gstar ∧
      oppObjective (fun i ↦ anchorRep A (F i)) O Gstar = 0 ∧
      IsLeast ((oppObjective (fun i ↦ anchorRep A (F i)) O) ''
        {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ |
          ∀ i, G i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ}) 0 := by
  dsimp only
  have hGstar_eq : ∀ i : Fin c, (D i).U * (D i).Vᵀ = ((F 0)ᵀ * F i)ᵀ * O :=
    fun i ↦ odc_svd_eq_transpose_transition_mul h hO i (hD i)
  have hGstar_orth : ∀ i : Fin c, (D i).U * (D i).Vᵀ ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ :=
    fun i ↦ by rw [hGstar_eq i]; exact h.transpose_transition_mul_mem_orthogonalGroup hO i
  have hconc : IsOrthogonallyConcordant F (fun i ↦ (D i).U * (D i).Vᵀ) := by
    rw [isOrthogonallyConcordant_def]
    refine ⟨hGstar_orth, fun i j ↦ ?_⟩
    rw [hGstar_eq i, hGstar_eq j, h.mul_transpose_transition_mul O i,
      h.mul_transpose_transition_mul O j]
  have hval : oppObjective (fun i ↦ anchorRep A (F i)) O (fun i ↦ (D i).U * (D i).Vᵀ) = 0 := by
    rw [oppObjective_eq_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hGstar_eq i, h.anchorRep_mul_transpose_transition_mul O i, sub_self, norm_zero,
        zero_pow two_ne_zero]
  refine ⟨hGstar_eq, hconc, hval, ⟨⟨fun i ↦ (D i).U * (D i).Vᵀ, hGstar_orth, hval⟩, ?_⟩⟩
  rintro _ ⟨G, -, rfl⟩; exact oppObjective_nonneg _ O G

private lemma odcAlign_concordance_tuple {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    (∀ i : Fin c, odcAlign (fun j ↦ anchorRep A (F j)) O i = ((F 0)ᵀ * F i)ᵀ * O) ∧
      IsOrthogonallyConcordant F (odcAlign (fun j ↦ anchorRep A (F j)) O) ∧
      oppObjective (fun j ↦ anchorRep A (F j)) O (odcAlign (fun j ↦ anchorRep A (F j)) O) = 0 ∧
      IsLeast ((oppObjective (fun j ↦ anchorRep A (F j)) O) ''
        {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ |
          ∀ i, G i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ}) 0 := by
  let D : (i : Fin c) → Matrix.CompactSVD ℓ ℓ ℓ := fun i ↦
    (Matrix.canonicalThinSVD ((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O)).castRank (min_self ℓ)
  have hD : ∀ i, (D i).IsCompactSVD ((anchorRep A (F i))ᵀ * anchorRep A (F 0) * O) :=
    fun i ↦ (Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (min_self ℓ)
  rw [show odcAlign (fun j ↦ anchorRep A (F j)) O = fun i ↦ (D i).U * (D i).Vᵀ from
    funext fun i ↦ by rw [odcAlign_def, odcMatrixFromSVD_def]]
  exact orthogonal_concordance_of_svd h hO D hD

/-- Under `ODCAssumption` and `O ∈ O(ℓ)`, `odcAlign` equals `((F 0)ᵀ * F i)ᵀ * O`. -/
theorem odcAlign_eq_transpose_transition_mul {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (i : Fin c) :
    odcAlign (fun j ↦ anchorRep A (F j)) O i = ((F 0)ᵀ * F i)ᵀ * O :=
  (odcAlign_concordance_tuple h hO).1 i

/-- Under `ODCAssumption` and `O ∈ O(ℓ)`, `odcAlign` satisfies orthogonal concordance
(`def:orth_concordance`, `theorem: orthogonal concordance`). -/
theorem odcAlign_isOrthogonallyConcordant {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    IsOrthogonallyConcordant F (odcAlign (fun i ↦ anchorRep A (F i)) O) :=
  (odcAlign_concordance_tuple h hO).2.1

/-- Under `ODCAssumption` and `O ∈ O(ℓ)`, `odcAlign` attains global minimum `0` of
`oppObjective`. -/
theorem odcAlign_isLeast_oppObjective {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    oppObjective (fun i ↦ anchorRep A (F i)) O (odcAlign (fun i ↦ anchorRep A (F i)) O) = 0 ∧
      IsLeast ((oppObjective (fun i ↦ anchorRep A (F i)) O) ''
        {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ |
          ∀ i, G i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ}) 0 :=
  (odcAlign_concordance_tuple h hO).2.2

/-- **Target-basis invariance of ODC**: under `ODCAssumption`, replacing `O₁ ∈ O(ℓ)` by `O₂ ∈ O(ℓ)`
right-multiplies every aligned basis `F i * G₁ i` by `O₁ᵀ * O₂ ∈ O(ℓ)`, preserving all pairwise
Euclidean inner products and pairwise Euclidean distances across user sample rows. -/
theorem odc_target_basis_invariance {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {O₁ O₂ : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hO₁ : O₁ ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ)
    (hO₂ : O₂ ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    let A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ := fun i ↦ anchorRep A (F i)
    let G₁ : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ := odcAlign A_rep O₁
    let G₂ : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ := odcAlign A_rep O₂
    O₁ᵀ * O₂ ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ ∧
      (∀ i : Fin c, F i * G₂ i = (F i * G₁ i) * (O₁ᵀ * O₂)) ∧
      (∀ {k₁ k₂ : ℕ} (X₁ : Matrix (Fin k₁) (Fin m) ℝ)
          (X₂ : Matrix (Fin k₂) (Fin m) ℝ) (i₁ i₂ : Fin c) (r₁ : Fin k₁) (r₂ : Fin k₂),
        @inner ℝ (EuclideanSpace ℝ (Fin ℓ)) _
            (WithLp.toLp 2 ((alignedData (intermediateRep X₁ (F i₁)) (G₂ i₁)) r₁))
            (WithLp.toLp 2 ((alignedData (intermediateRep X₂ (F i₂)) (G₂ i₂)) r₂)) =
          @inner ℝ (EuclideanSpace ℝ (Fin ℓ)) _
            (WithLp.toLp 2 ((alignedData (intermediateRep X₁ (F i₁)) (G₁ i₁)) r₁))
            (WithLp.toLp 2 ((alignedData (intermediateRep X₂ (F i₂)) (G₁ i₂)) r₂)) ∧
        ‖WithLp.toLp 2 ((alignedData (intermediateRep X₁ (F i₁)) (G₂ i₁)) r₁) -
            WithLp.toLp 2 ((alignedData (intermediateRep X₂ (F i₂)) (G₂ i₂)) r₂)‖ =
          ‖WithLp.toLp 2 ((alignedData (intermediateRep X₁ (F i₁)) (G₁ i₁)) r₁) -
            WithLp.toLp 2 ((alignedData (intermediateRep X₂ (F i₂)) (G₁ i₂)) r₂)‖) := by
  dsimp only
  let Q : Matrix (Fin ℓ) (Fin ℓ) ℝ := O₁ᵀ * O₂
  have hQ := (Matrix.orthogonalGroup (Fin ℓ) ℝ).mul_mem (orthogonalGroup_transpose_mem hO₁) hO₂
  have hO₁t : O₁ * O₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hO₁
  have hFG_rel : ∀ i : Fin c, F i * odcAlign (fun j ↦ anchorRep A (F j)) O₂ i =
      (F i * odcAlign (fun j ↦ anchorRep A (F j)) O₁ i) * Q := fun i ↦ by
    rw [odcAlign_eq_transpose_transition_mul h hO₂ i, odcAlign_eq_transpose_transition_mul h hO₁ i,
      Matrix.mul_assoc]
    congr 1
    rw [← Matrix.one_mul O₂, ← hO₁t, Matrix.mul_assoc]
    simp only [Q, Matrix.mul_assoc]
  refine ⟨hQ, hFG_rel, fun {k₁ k₂} X₁ X₂ i₁ i₂ r₁ r₂ ↦ ?_⟩
  have hX : ∀ {k : ℕ} (X : Matrix (Fin k) (Fin m) ℝ) (i : Fin c),
      alignedData (intermediateRep X (F i)) (odcAlign (fun j ↦ anchorRep A (F j)) O₂ i) =
        alignedData (alignedData (intermediateRep X (F i))
          (odcAlign (fun j ↦ anchorRep A (F j)) O₁ i)) Q := fun X i ↦ by
    rw [alignedData_intermediateRep, alignedData_def, alignedData_intermediateRep, hFG_rel i,
      ← Matrix.mul_assoc]
  rw [hX X₁ i₁, hX X₂ i₂]
  exact ⟨alignedRow_inner_eq_of_orthogonal _ _ hQ r₁ r₂,
    alignedRow_norm_sub_eq_of_orthogonal _ _ hQ r₁ r₂⟩

/-- Concrete non-degenerate witness instantiating `odcAlign_isOrthogonallyConcordant`,
`odcAlign_isLeast_oppObjective`, and `odc_target_basis_invariance` on `exists_odcAssumption_witness`
with distinct orthogonal targets `1` and `Matrix.givensFinTwo`. -/
theorem exists_odc_orthogonalConcordance_witness :
    ∃ (A : Matrix (Fin 4) (Fin 3) ℝ) (F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (O₁ O₂ : Matrix (Fin 2) (Fin 2) ℝ),
      ODCAssumption A F ∧ F 0 ≠ F 1 ∧ O₁ ≠ O₂ ∧
        O₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ O₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        IsOrthogonallyConcordant F (odcAlign (fun i ↦ anchorRep A (F i)) O₁) ∧
        IsOrthogonallyConcordant F (odcAlign (fun i ↦ anchorRep A (F i)) O₂) ∧
        (∀ i : Fin 2, F i * odcAlign (fun j ↦ anchorRep A (F j)) O₂ i =
          (F i * odcAlign (fun j ↦ anchorRep A (F j)) O₁ i) * (O₁ᵀ * O₂)) := by
  obtain ⟨A, F, hODC, -, hFne⟩ := exists_odcAssumption_witness
  have hO1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.orthogonalGroup (Fin 2) ℝ).one_mem
  have hO2 : Matrix.givensFinTwo ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (mem_orthogonalGroup_iff_isOrthonormalCols _).mpr Matrix.isOrthonormalCols_givensFinTwo
  have hOne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ Matrix.givensFinTwo := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.givensFinTwo_def] at h01
    norm_num at h01
  have hinv := odc_target_basis_invariance hODC hO1 hO2
  exact ⟨A, F, 1, Matrix.givensFinTwo, hODC, hFne, hOne, hO1, hO2,
    odcAlign_isOrthogonallyConcordant hODC hO1,
    odcAlign_isOrthogonallyConcordant hODC hO2, hinv.2.1⟩

end OrthogonalConcordance

end Papers.arxiv_2403_02780
