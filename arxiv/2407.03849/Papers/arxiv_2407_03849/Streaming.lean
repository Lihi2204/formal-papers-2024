module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bucci, Behnam Hashemi, "A
   sequential multilinear Nystr\"om algorithm for streaming low-rank approximation of tensors in
   Tucker format", arXiv:2407.03849 (v2), https://arxiv.org/abs/2407.03849v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03849.Defs

/-!
# Streaming Sequential Multilinear Nyström (Algorithms 1–3)

This module formalizes Algorithm 1 (`\label{alg:sequential MLN}`, `accepted_paper.tex` lines
273–291) and Section 4 (`\label{streamable_imp:sec}`, `accepted_paper.tex` lines 293–339:
Algorithm 2 `SMLN_Sketch` `\label{alg:SMLN_Sketch}`, Algorithm 3 `SMLN_Recovery`
`\label{alg:SMLN_Recovery}`, and streaming linear combinations) of Bucci and Hashemi
(`arXiv:2407.03849v2`) inside `namespace Papers.arxiv_2407_03849`:

1. **Algorithm 2 (`SMLN_Sketch`, `accepted_paper.tex` lines 305–315)**:
   - Sequential step tensors `B_k = B_{k-1} ×_k Y_kᵀ` (`smlnSketchStep`) via `Matrix.seqModeProd`
     (with `B_0 = H` for the input tensor `H` of `SMLN_Sketch`), bridged at every step `k` to
     `prefixSketchedTensor Y H k` and at `k = d` to `smlnCoreSketch H Y = H ×_{k=1}^d Y_kᵀ`.
   - Stepwise identification of `Ω_k = B_{k-1} ×_{-k} X_k` with `smlnOmega H X Y k =
     H_k (I ⊗ Y_{⊗_{< k}}) X_k` and `Ψ_k = Y_kᵀ Ω_k` with `smlnPsi H X Y k`.
   - Exact streaming linearity (`accepted_paper.tex` lines 294, 332–335): for any linear
     combination `A = ∑_{s=1}^m λ_s H_s`, `smlnSketch A X Y` equals the weighted sum of the
     individual stream sketches `∑_{s=1}^m λ_s • smlnSketch (H_s) X Y`.
2. **Algorithm 3 (`SMLN_Recovery`, `accepted_paper.tex` lines 319–330)
   and Algorithm 1 (`\label{alg:sequential MLN}`, `accepted_paper.tex` lines 273–291)**:
   - Recovery of the multilinear-rank `(r_1, …, r_d)` Tucker decomposition `⟨C, F⟩` with
     `F_k = Ω_k R_k⁺` (or `Ω_k R_k⁻¹` in Algorithm 1) and `C = B_d ×_{k=1}^d Q_kᵀ` from economy QR
     factorizations `Ψ_k = Q_k R_k` (proved unconditionally available whenever `Ψ_k` has full
     column rank via `exists_qr_of_smlnPsi_inj`).
   - Exact equivalence theorem: when `Ψ_k = Q_k R_k` has orthonormal columns `Q_k` and full column
     rank, `(smlnRecovery (smlnSketch A X Y) Q R_mat).eval = smlnApprox A X Y`, and the two-phase
     streaming pipeline on `A = ∑_{s=1}^m λ_s H_s` reconstructs `smlnApprox A X Y`.
   - General mode ordering `p : Fin d ≃ Fin d` for Algorithm 1 via `smlnAlg1TuckerPermuted` and
     `smlnApproxPermuted`.
3. **Skip-mode partial Tucker Algorithm 1 (`\label{alg:sequential MLN}`, `accepted_paper.tex`
   lines 273–291)**:
   - Dimension profiles `partialRankDim`, `partialSketchDim`, and `partialRankOut` for mode
     ordering `p : Fin d ≃ Fin d`, compressing the first `j` modes `k.1 < j` while skipping modes
     `p_j, …, p_{d-1}` (`j ≤ k.1`) with identity factors.
   - Extended sketch and QR families `partialYFamily` and `partialQFamily`, sequential partial
     sketches `smlnAlg1PartialOmega` and `smlnAlg1PartialPsi`, and early-stopping core equivalence
     `smlnSketchStep_partial_eq_coreSketch`.
   - Partial Tucker decomposition `smlnAlg1PartialTuckerPermuted`, partial mode projections
     `smlnAlg1PartialModeProj`, evaluation equivalence `smlnAlg1PartialTuckerPermuted_eval_eq`,
     full-mode specialization `smlnAlg1PartialTuckerPermuted_j_eq_d` (`j = d`), and total-sketch
     agreement `smlnAlg1PartialModeProj_eq_smlnModeProj_of_extend`.
-/

public section

namespace Papers.arxiv_2407_03849

open Matrix
open scoped BigOperators Kronecker Matrix

/-! ### 1. Algorithm 2 (`SMLN_Sketch`) and Stepwise Sequential Reduction -/

section SMLNSketch

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- Sequential intermediate tensor `B_m` of Algorithm 2 (`\label{alg:SMLN_Sketch}`,
`accepted_paper.tex` lines 310–313), defined recursively by `B_0 = H` and
`B_{m+1} = B_m ×_{m+1} Y_{m+1}ᵀ` via `Matrix.seqModeProd`. -/
def smlnSketchStep (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (hm : m ≤ d) :
    ((k : Fin d) → Fin (seqModeProdDim n s m k)) → ℝ :=
  seqModeProd (fun k ↦ (Y k)ᵀ) H m hm

/-- Definitional expansion of `smlnSketchStep`. -/
theorem smlnSketchStep_def (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (hm : m ≤ d) :
    smlnSketchStep H Y m hm = seqModeProd (fun k ↦ (Y k)ᵀ) H m hm := by rfl

/-- Base case `B_0 = H` of Algorithm 2 (`accepted_paper.tex` line 310). -/
@[simp, grind =] theorem smlnSketchStep_zero (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnSketchStep H Y 0 (Nat.zero_le d) =
      castDimTensor (seqModeProdDim_zero n s).symm H := by
  rw [smlnSketchStep_def, seqModeProd_zero]

/-- Loop step `B_{m+1} = B_m ×_{m+1} Y_{m+1}ᵀ` of Algorithm 2 (`accepted_paper.tex` line 312). -/
theorem smlnSketchStep_succ (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (hm : m + 1 ≤ d) :
    smlnSketchStep H Y (m + 1) hm =
      castDimTensor (seqModeProdDim_succ n s hm)
        (modeProd ⟨m, hm⟩
          (((Y ⟨m, hm⟩)ᵀ).submatrix id
            (Fin.cast (seqModeProdDim_apply_ge n s (Nat.lt_irrefl m))))
          (smlnSketchStep H Y m (Nat.le_of_succ_le hm))) := by
  rw [smlnSketchStep_def, seqModeProd_succ, ← smlnSketchStep_def]

/-- At every step `m ≤ d`, the sequential state `smlnSketchStep H Y m hm` coincides with the
simultaneous prefix contraction `prefixSketchedTensor Y H m`. -/
theorem smlnSketchStep_eq_prefixSketchedTensor (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (hm : m ≤ d) :
    smlnSketchStep H Y m hm = prefixSketchedTensor Y H m := by
  induction m with
  | zero =>
    ext i
    rw [smlnSketchStep_zero, castDimTensor_apply, prefixSketchedTensor_def]
    have hgoal : H (fun k ↦ Fin.cast (congr_fun (seqModeProdDim_zero n s) k) (i k)) =
        multilinearContract (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)) H
          (fun k ↦ Fin.cast (congr_fun (seqModeProdDim_zero n s) k) (i k)) := by
      rw [multilinearContract_one]
    rw [hgoal, multilinearContract_apply, multilinearContract_apply]
    refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * H θ) (Finset.prod_congr rfl fun k _ ↦ ?_)
    simp [prefixSketchMatrix_def, Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    ext i
    rw [smlnSketchStep_succ, castDimTensor_apply, modeProd_def, ih (Nat.le_of_succ_le hm),
      prefixSketchedTensor_def, prefixSketchedTensor_def, multilinearContract_multilinearContract,
      multilinearContract_apply, multilinearContract_apply]
    refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * H θ) (Finset.prod_congr rfl fun k _ ↦ ?_)
    by_cases hkm : k = ⟨m, hm⟩
    · subst hkm
      have hnotlt : ¬ ((⟨m, hm⟩ : Fin d).1 < m) := Nat.lt_irrefl m
      have hlt : (⟨m, hm⟩ : Fin d).1 < m + 1 := Nat.lt_succ_self m
      simp only [Matrix.mul_apply, singleModeMatrix_def, submatrix_apply, id_eq,
        prefixSketchMatrix_def, of_apply, hnotlt, hlt, ↓reduceDIte]
      rw [Finset.sum_eq_single (Fin.cast (seqModeProdDim_apply_ge n s hnotlt).symm (θ ⟨m, hm⟩))]
      · simp
      · intro x _ hx
        have hne : x.1 ≠ (θ ⟨m, hm⟩).1 := fun heq ↦ hx (Fin.ext heq)
        simp [hne]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · have hval : k.1 ≠ m := fun heq ↦ hkm (Fin.ext heq)
      simp only [Matrix.mul_apply, singleModeMatrix_def, prefixSketchMatrix_def, of_apply,
        hkm, ↓reduceDIte]
      have heq_dim : Function.update (seqModeProdDim n s m) ⟨m, hm⟩ (s ⟨m, hm⟩) k =
          seqModeProdDim n s m k :=
        Function.update_of_ne hkm (s ⟨m, hm⟩) (seqModeProdDim n s m)
      rw [Finset.sum_eq_single (Fin.cast
        ((congr_fun (seqModeProdDim_succ n s hm).symm k).trans heq_dim) (i k))]
      · simp only [Fin.val_cast, ↓reduceIte, one_mul]
        by_cases hlt : k.1 < m
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ (k.1 < m + 1) :=
            fun h ↦ hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hval)
          simp [hlt, hlt']
      · intro x _ hx
        have hne : (i k).1 ≠ x.1 := fun heq ↦ hx (Fin.ext heq.symm)
        simp [hne]
      · intro h
        exact False.elim (h (Finset.mem_univ _))

/-- After all `d` steps of Algorithm 2, `B_d` equals the core sketch `H ×_{k=1}^d Y_kᵀ`
(`accepted_paper.tex` lines 311–313, 317). -/
theorem smlnSketchStep_all_eq_smlnCoreSketch (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    castDimTensor (seqModeProdDim_self n s) (smlnSketchStep H Y d le_rfl) =
      smlnCoreSketch H Y := by
  rw [smlnSketchStep_def, smlnCoreSketch_def]
  exact seqModeProd_eq_multilinearContract (fun k ↦ (Y k)ᵀ) H

/-- In Algorithm 2 (`accepted_paper.tex` line 312), the all-but-mode-`k` contraction
`Ω_k = B_{k-1} ×_{-k} X_k` computed from the sequential state `B_{k-1}` equals
`smlnOmega H X Y k = H_k (I ⊗ Y_{⊗_{< k}}) X_k`. -/
theorem modeProdCompl_smlnSketchStep_eq_smlnOmega (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    (modeProdCompl k (X k) (smlnSketchStep H Y k.1 (le_of_lt k.2))).submatrix
        (Fin.cast (seqModeProdDim_apply_ge n s (Nat.lt_irrefl k.1)).symm) id =
      smlnOmega H X Y k := by
  rw [modeProdCompl_def, smlnSketchStep_eq_prefixSketchedTensor,
    modeUnfold_prefixSketchedTensor_eq, smlnOmega_def]
  ext i j
  simp [Matrix.mul_apply]

/-- **Algorithm 2 (`SMLN_Sketch`)** (`\label{alg:SMLN_Sketch}`, `accepted_paper.tex`
lines 305–315): given an input tensor `H` and sketching matrices `{X_k}`, `{Y_k}`, sequentially
computes `B_k`, `Ω_k = B_{k-1} ×_{-k} X_k`, and `Ψ_k = Y_kᵀ Ω_k`, returning
`[B_d, {Ω_k}, {Ψ_k}]`. -/
def smlnSketch (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    SMLNSketchOutput d n r s where
  B_d := castDimTensor (seqModeProdDim_self n s) (smlnSketchStep H Y d le_rfl)
  Omega := fun k ↦
    (modeProdCompl k (X k) (smlnSketchStep H Y k.1 (le_of_lt k.2))).submatrix
      (Fin.cast (seqModeProdDim_apply_ge n s (Nat.lt_irrefl k.1)).symm) id
  Psi := fun k ↦
    (Y k)ᵀ *
      (modeProdCompl k (X k) (smlnSketchStep H Y k.1 (le_of_lt k.2))).submatrix
        (Fin.cast (seqModeProdDim_apply_ge n s (Nat.lt_irrefl k.1)).symm) id

/-- The sketched core `(smlnSketch H X Y).B_d` equals `smlnCoreSketch H Y = H ×_{k=1}^d Y_kᵀ`. -/
@[simp, grind =] theorem smlnSketch_B_d (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    (smlnSketch H X Y).B_d = smlnCoreSketch H Y :=
  smlnSketchStep_all_eq_smlnCoreSketch H Y

/-- The mode-`k` sketch `(smlnSketch H X Y).Omega k` equals `smlnOmega H X Y k =
H_k (I ⊗ Y_{⊗_{< k}}) X_k`. -/
@[simp, grind =] theorem smlnSketch_Omega (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    (smlnSketch H X Y).Omega k = smlnOmega H X Y k :=
  modeProdCompl_smlnSketchStep_eq_smlnOmega H X Y k

/-- The mode-`k` core sketch `(smlnSketch H X Y).Psi k` equals `smlnPsi H X Y k = Y_kᵀ Ω_k`. -/
@[simp, grind =] theorem smlnSketch_Psi (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    (smlnSketch H X Y).Psi k = smlnPsi H X Y k := by
  change (Y k)ᵀ * (smlnSketch H X Y).Omega k = smlnPsi H X Y k
  rw [smlnSketch_Omega, smlnPsi_def]

/-- `smlnSketch` maps the zero tensor to zero. -/
@[simp, grind =] theorem smlnSketch_zero
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnSketch (0 : ((k : Fin d) → Fin (n k)) → ℝ) X Y = 0 := by
  have hunf_zero : ∀ k : Fin d, modeUnfold k (0 : ((k : Fin d) → Fin (n k)) → ℝ) = 0 :=
    fun k ↦ by ext i rest; simp [modeUnfold_apply]
  refine SMLNSketchOutput.ext ?_ ?_ ?_
  · ext i; simp [smlnCoreSketch_def]
  · ext k i j; simp [smlnOmega_def, hunf_zero]
  · ext k i j; simp [smlnPsi_def, smlnOmega_def, hunf_zero]

/-- `smlnSketch` is additive in the input tensor `H`. -/
theorem smlnSketch_add (H₁ H₂ : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnSketch (H₁ + H₂) X Y = smlnSketch H₁ X Y + smlnSketch H₂ X Y := by
  have hunf_add : ∀ k : Fin d, modeUnfold k (H₁ + H₂) = modeUnfold k H₁ + modeUnfold k H₂ :=
    fun k ↦ by ext i rest; simp [modeUnfold_apply]
  refine SMLNSketchOutput.ext ?_ ?_ ?_
  · simp [smlnCoreSketch_def, multilinearContract_add]
  · ext k i j; simp [smlnOmega_def, hunf_add, Matrix.add_mul]
  · ext k i j; simp [smlnPsi_def, smlnOmega_def, hunf_add, Matrix.add_mul, Matrix.mul_add]

/-- `smlnSketch` commutes with scalar multiplication in the input tensor `H`. -/
theorem smlnSketch_smul (c : ℝ) (H : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnSketch (c • H) X Y = c • smlnSketch H X Y := by
  have hunf_smul : ∀ k : Fin d, modeUnfold k (c • H) = c • modeUnfold k H :=
    fun k ↦ by ext i rest; simp [modeUnfold_apply]
  refine SMLNSketchOutput.ext ?_ ?_ ?_
  · simp [smlnCoreSketch_def, multilinearContract_smul]
  · ext k i j; simp [smlnOmega_def, hunf_smul]
  · ext k i j; simp [smlnPsi_def, smlnOmega_def, hunf_smul]

/-- **Streaming sketch linearity** (`accepted_paper.tex` Section 4, lines 294, 332–335): for any
stream of tensors `A = ∑_{s ∈ t} λ_s H_s`, `smlnSketch` satisfies
`B_d(A) = ∑_{s ∈ t} λ_s B_d^{(s)}`, `Ω_k(A) = ∑_{s ∈ t} λ_s Ω_k^{(s)}`, and
`Ψ_k(A) = ∑_{s ∈ t} λ_s Ψ_k^{(s)}`. -/
theorem smlnSketch_sum_smul {ι : Type*} (t : Finset ι) (lam : ι → ℝ)
    (H : ι → ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnSketch (∑ i ∈ t, lam i • H i) X Y =
      ∑ i ∈ t, lam i • smlnSketch (H i) X Y := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, smlnSketch_add, smlnSketch_smul, ih]

end SMLNSketch

/-! ### 2. Algorithm 3 (`SMLN_Recovery`), Algorithm 1, and Streaming Equivalence -/

section SMLNRecovery

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- **Algorithm 3 (`SMLN_Recovery`)** (`\label{alg:SMLN_Recovery}`, `accepted_paper.tex`
lines 319–330): from sketched factors `S = [B_d, {Ω_k}, {Ψ_k}]` and economy QR factorizations
`[Q_k, R_k] = qr(Ψ_k)`, computes the Tucker factor matrices `F_k = Ω_k R_k⁺` and core tensor
`C = B_d ×_{k=1}^d Q_kᵀ`, returning the multilinear-rank `(r_1, …, r_d)` Tucker decomposition
`⟨C, F⟩`. -/
noncomputable def smlnRecovery (S : SMLNSketchOutput d n r s)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    TuckerDecomp d n r ℝ where
  core := multilinearContract (fun k ↦ (Q k)ᵀ) S.B_d
  factors := fun k ↦ S.Omega k * (R_mat k).pinv

/-- Core tensor of `smlnRecovery`: `C = B_d ×_{k=1}^d Q_kᵀ`. -/
@[simp, grind =] theorem smlnRecovery_core (S : SMLNSketchOutput d n r s)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    (smlnRecovery S Q R_mat).core = multilinearContract (fun k ↦ (Q k)ᵀ) S.B_d := by rfl

/-- Mode-`k` factor matrix of `smlnRecovery`: `F_k = Ω_k R_k⁺`. -/
@[simp, grind =] theorem smlnRecovery_factors (S : SMLNSketchOutput d n r s)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) (k : Fin d) :
    (smlnRecovery S Q R_mat).factors k = S.Omega k * (R_mat k).pinv := by rfl

/-- **Algorithm 1 (natural mode ordering `0, …, d - 1`)** (`\label{alg:sequential MLN}`,
`accepted_paper.tex` lines 273–291): from economy QR factorizations `Ψ_k = Q_k * R_mat k`,
computes `F_k = Ω_k R_k⁻¹` and core `C = B_d ×_{k=1}^d Q_kᵀ`. -/
noncomputable def smlnAlg1Tucker (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    TuckerDecomp d n r ℝ where
  core := multilinearContract (fun k ↦ (Q k)ᵀ) (smlnSketch A X Y).B_d
  factors := fun k ↦ (smlnSketch A X Y).Omega k * (R_mat k)⁻¹

/-- Core tensor of `smlnAlg1Tucker`. -/
@[simp, grind =] theorem smlnAlg1Tucker_core (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    (smlnAlg1Tucker A X Y Q R_mat).core =
      multilinearContract (fun k ↦ (Q k)ᵀ) (smlnSketch A X Y).B_d := by rfl

/-- Mode-`k` factor matrix of `smlnAlg1Tucker`. -/
@[simp, grind =] theorem smlnAlg1Tucker_factors (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) (k : Fin d) :
    (smlnAlg1Tucker A X Y Q R_mat).factors k =
      (smlnSketch A X Y).Omega k * (R_mat k)⁻¹ := by rfl

/-- Full column rank of `smlnPsi A X Y k` implies `r k ≤ s k` and guarantees an economy QR
factorization `smlnPsi A X Y k = Q_k * R_k` with `Q_k.IsOrthonormalCols` and `R_k` upper
triangular (satisfying the QR inputs of Algorithms 1 and 3). -/
theorem exists_qr_of_smlnPsi_inj (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi A X Y k).mulVec) :
    (∀ k : Fin d, r k ≤ s k) ∧
      ∃ (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
        (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ),
        (∀ k, (Q k).IsOrthonormalCols) ∧ (∀ k, (R_mat k).IsUpperTriangular) ∧
          (∀ k, smlnPsi A X Y k = Q k * R_mat k) := by
  have hrs : ∀ k : Fin d, r k ≤ s k := fun k ↦ by
    have hrank : (smlnPsi A X Y k).rank = r k := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj (hfull k), Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    simpa only [hrank, Fintype.card_fin] using (smlnPsi A X Y k).rank_le_card_height
  choose Q R_mat hQ hR hQR using fun k : Fin d ↦ exists_real_thin_qr (hrs k) (smlnPsi A X Y k)
  exact ⟨hrs, Q, R_mat, hQ, hR, hQR⟩

/-- **Equivalence of Algorithm 1, Algorithm 2 + Algorithm 3, and Equation (2)**
(`accepted_paper.tex` lines 267, 280–286, 326–330): if `Ψ_k = Q_k * R_mat k` is an economy QR
factorization (`(Q k).IsOrthonormalCols`) and `Ψ_k` has full column rank
(`Function.Injective (smlnPsi A X Y k).mulVec`) for every mode `k : Fin d`, then:
1. `smlnRecovery (smlnSketch A X Y) Q R_mat = smlnAlg1Tucker A X Y Q R_mat`, and
2. `(smlnRecovery (smlnSketch A X Y) Q R_mat).eval = smlnApprox A X Y`. -/
theorem smlnRecovery_eval_eq_smlnApprox (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (hQR : ∀ k : Fin d, smlnPsi A X Y k = Q k * R_mat k)
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi A X Y k).mulVec) :
    smlnRecovery (smlnSketch A X Y) Q R_mat = smlnAlg1Tucker A X Y Q R_mat ∧
      (smlnRecovery (smlnSketch A X Y) Q R_mat).eval = smlnApprox A X Y := by
  have hunit_pinv : ∀ k : Fin d,
      IsUnit (R_mat k) ∧ (smlnPsi A X Y k).pinv = (R_mat k)⁻¹ * (Q k)ᵀ :=
    fun k ↦ isUnit_and_pinv_of_qr_of_mulVec_injective (hQR k) (hQ k) (hfull k)
  have hrec_eq : smlnRecovery (smlnSketch A X Y) Q R_mat = smlnAlg1Tucker A X Y Q R_mat := by
    ext : 1
    · simp
    · funext k
      simp [(hunit_pinv k).1.pinv_eq_inv]
  refine ⟨hrec_eq, ?_⟩
  rw [TuckerDecomp.eval_def, smlnRecovery_core, smlnSketch_B_d, smlnCoreSketch_def,
    multilinearContract_multilinearContract, multilinearContract_multilinearContract,
    smlnApprox_def]
  refine congr_arg (fun M ↦ multilinearContract M A) (funext fun k ↦ ?_)
  rw [smlnRecovery_factors, smlnSketch_Omega, (hunit_pinv k).1.pinv_eq_inv,
    smlnModeProj_eq_mul_transpose, smlnFactor_def, (hunit_pinv k).2]
  simp only [Matrix.mul_assoc]

/-- Direct evaluation equivalence for **Algorithm 1**:
`(smlnAlg1Tucker A X Y Q R_mat).eval = smlnApprox A X Y`. -/
theorem smlnAlg1Tucker_eval_eq_smlnApprox (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (hQR : ∀ k : Fin d, smlnPsi A X Y k = Q k * R_mat k)
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi A X Y k).mulVec) :
    (smlnAlg1Tucker A X Y Q R_mat).eval = smlnApprox A X Y := by
  have h := smlnRecovery_eval_eq_smlnApprox A X Y Q R_mat hQR hQ hfull
  rw [← h.1]
  exact h.2

/-- **Streaming SMLN correctness theorem** (`accepted_paper.tex` Section 4, lines 332–335):
for a stream of tensors `A = ∑_{i ∈ t} λ_i H_i`, running `smlnRecovery` on the streamed linear
combination `∑_{i ∈ t} λ_i • smlnSketch (H_i) X Y` recovers the exact SMLN approximant
`smlnApprox A X Y`. -/
theorem streaming_smln_eval_eq_smlnApprox {ι : Type*} (t : Finset ι) (lam : ι → ℝ)
    (H : ι → ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (hQR : ∀ k : Fin d, smlnPsi (∑ i ∈ t, lam i • H i) X Y k = Q k * R_mat k)
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi (∑ i ∈ t, lam i • H i) X Y k).mulVec) :
    (smlnRecovery (∑ i ∈ t, lam i • smlnSketch (H i) X Y) Q R_mat).eval =
      smlnApprox (∑ i ∈ t, lam i • H i) X Y := by
  rw [← smlnSketch_sum_smul]
  exact (smlnRecovery_eval_eq_smlnApprox (∑ i ∈ t, lam i • H i) X Y Q R_mat hQR hQ hfull).2

/-- **Algorithm 1 with general mode ordering `p : Fin d ≃ Fin d`** (`\label{alg:sequential MLN}`,
`accepted_paper.tex` lines 277, 280–286): permutes the modes of `A` by `p`, applies `smlnApprox`
along the ordered modes, and permutes the modes back by `p.symm`. -/
noncomputable def smlnApproxPermuted (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ) :
    ((k : Fin d) → Fin (n k)) → ℝ :=
  (permuteModes ℝ p).symm (smlnApprox (permuteModes ℝ p A) X Y)

/-- Definitional expansion of `smlnApproxPermuted`. -/
theorem smlnApproxPermuted_def (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ) :
    smlnApproxPermuted p A X Y =
      (permuteModes ℝ p).symm (smlnApprox (permuteModes ℝ p A) X Y) := by rfl

/-- Bundled Tucker decomposition returned by Algorithm 1 (`\label{alg:sequential MLN}`,
`accepted_paper.tex` lines 273–291) for an arbitrary mode ordering `p : Fin d ≃ Fin d`, transported
back to the original mode dimensions `n` and ranks `r`. -/
noncomputable def smlnAlg1TuckerPermuted (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ) :
    TuckerDecomp d n r ℝ where
  core := (permuteModes ℝ p).symm
    (smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).core
  factors := fun k ↦
    ((smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).factors (p.symm k)).submatrix
      (Fin.cast (congr_arg n (p.apply_symm_apply k)).symm)
      (Fin.cast (congr_arg r (p.apply_symm_apply k)).symm)

/-- Core tensor of `smlnAlg1TuckerPermuted`. -/
@[simp, grind =] theorem smlnAlg1TuckerPermuted_core (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ) :
    (smlnAlg1TuckerPermuted p A X Y Q R_mat).core =
      (permuteModes ℝ p).symm
        (smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).core := by rfl

/-- Mode-`k` factor matrix of `smlnAlg1TuckerPermuted`. -/
@[simp, grind =] theorem smlnAlg1TuckerPermuted_factors (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ) (k : Fin d) :
    (smlnAlg1TuckerPermuted p A X Y Q R_mat).factors k =
      ((smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).factors (p.symm k)).submatrix
        (Fin.cast (congr_arg n (p.apply_symm_apply k)).symm)
        (Fin.cast (congr_arg r (p.apply_symm_apply k)).symm) := by rfl

/-- For any ordering `p : Fin d ≃ Fin d`, evaluating `smlnAlg1TuckerPermuted` equals
`(permuteModes ℝ p).symm` applied to `smlnAlg1Tucker (permuteModes ℝ p A) ... .eval`, and
under economy QR and full column rank agrees with `smlnApproxPermuted p A X Y`. -/
theorem smlnAlg1TuckerPermuted_eval_eq (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (hQR : ∀ k : Fin d, smlnPsi (permuteModes ℝ p A) X Y k = Q k * R_mat k)
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi (permuteModes ℝ p A) X Y k).mulVec) :
    (smlnAlg1TuckerPermuted p A X Y Q R_mat).eval = smlnApproxPermuted p A X Y := by
  have heval_perm : (smlnAlg1TuckerPermuted p A X Y Q R_mat).eval =
      (permuteModes ℝ p).symm (smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).eval := by
    ext i
    rw [TuckerDecomp.eval_apply, permuteModes_symm_apply, TuckerDecomp.eval_apply]
    let e : ((k : Fin d) → Fin (r k)) ≃ ((k' : Fin d) → Fin (r (p k'))) :=
      (Equiv.piCongrLeft (fun k ↦ Fin (r k)) p).symm
    refine (Fintype.sum_equiv e _ _ fun idx ↦ ?_)
    have hcore : (smlnAlg1TuckerPermuted p A X Y Q R_mat).core idx =
        (smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).core (e idx) := by
      dsimp only [smlnAlg1TuckerPermuted, e]
      rw [permuteModes_symm_apply]
      rfl
    rw [hcore]
    congr 1
    rw [← p.prod_comp]
    refine Finset.prod_congr rfl fun k' _ ↦ ?_
    dsimp only [smlnAlg1TuckerPermuted, submatrix_apply]
    have hleft : ∀ (j : Fin d) (hj : p j = p k'),
        (smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).factors j
            (Fin.cast (congr_arg n hj).symm (i (p k')))
            (Fin.cast (congr_arg r hj).symm (idx (p k'))) =
          (smlnAlg1Tucker (permuteModes ℝ p A) X Y Q R_mat).factors k'
            (i (p k')) (idx (p k')) := by
      intro j hj
      obtain rfl := p.injective hj
      rfl
    have heq := hleft (p.symm (p k')) (p.apply_symm_apply (p k'))
    simpa [e, Equiv.piCongrLeft_symm_apply] using heq
  rw [heval_perm, smlnApproxPermuted_def]
  congr 1
  have hrec := smlnRecovery_eval_eq_smlnApprox (permuteModes ℝ p A) X Y Q R_mat hQR hQ hfull
  rw [← hrec.1]
  exact hrec.2

/-- When the mode ordering `p` is the identity `Equiv.refl (Fin d)`, `smlnApproxPermuted` reduces
to `smlnApprox A X Y`. -/
@[simp, grind =] theorem smlnApproxPermuted_refl (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnApproxPermuted (Equiv.refl (Fin d)) A X Y = smlnApprox A X Y := by
  have hperm : permuteModes ℝ (Equiv.refl (Fin d)) A = A := by
    ext j
    rw [permuteModes_apply]
    simp
    rfl
  change (permuteModes ℝ (Equiv.refl (Fin d))).symm
    (smlnApprox (permuteModes ℝ (Equiv.refl (Fin d)) A) X Y) = smlnApprox A X Y
  rw [hperm]
  ext i
  rw [permuteModes_symm_apply]
  rfl

end SMLNRecovery

/-! ### 3. Algorithm 1 with Skip Modes (Partial Tucker Decomposition) -/

section PartialTuckerAlg1

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- Target rank profile in permuted order `p : Fin d ≃ Fin d` when the first `j` modes (`k.1 < j`)
are compressed to `r (p k)` and the remaining skip modes `p_j, …, p_{d-1}` (`j ≤ k.1`) retain
their ambient dimension `n (p k)` (`accepted_paper.tex` lines 277, 291). -/
@[expose] def partialRankDim (n r : Fin d → ℕ) (p : Fin d ≃ Fin d) (j : ℕ) (k : Fin d) : ℕ :=
  if k.1 < j then r (p k) else n (p k)

/-- Definitional expansion of `partialRankDim`. -/
theorem partialRankDim_def (n r : Fin d → ℕ) (p : Fin d ≃ Fin d) (j : ℕ) (k : Fin d) :
    partialRankDim n r p j k = if k.1 < j then r (p k) else n (p k) := by rfl

/-- On compressed modes `k.1 < j`, `partialRankDim n r p j k = r (p k)`. -/
@[simp, grind =] theorem partialRankDim_of_lt (n r : Fin d → ℕ) (p : Fin d ≃ Fin d)
    {j : ℕ} {k : Fin d} (hk : k.1 < j) :
    partialRankDim n r p j k = r (p k) := by
  simp [partialRankDim, hk]

/-- On skip modes `j ≤ k.1`, `partialRankDim n r p j k = n (p k)`. -/
@[simp, grind =] theorem partialRankDim_of_le (n r : Fin d → ℕ) (p : Fin d ≃ Fin d)
    {j : ℕ} {k : Fin d} (hk : j ≤ k.1) :
    partialRankDim n r p j k = n (p k) := by
  simp [partialRankDim, Nat.not_lt_of_ge hk]

/-- Sketch dimension profile in permuted order `p : Fin d ≃ Fin d` when the first `j` modes
(`k.1 < j`) are sketched to `s (p k)` and skip modes `j ≤ k.1` keep ambient dimension `n (p k)`
(`accepted_paper.tex` lines 277, 281, 291). -/
@[expose] def partialSketchDim (n s : Fin d → ℕ) (p : Fin d ≃ Fin d) (j : ℕ) (k : Fin d) : ℕ :=
  if k.1 < j then s (p k) else n (p k)

/-- Definitional expansion of `partialSketchDim`. -/
theorem partialSketchDim_def (n s : Fin d → ℕ) (p : Fin d ≃ Fin d) (j : ℕ) (k : Fin d) :
    partialSketchDim n s p j k = if k.1 < j then s (p k) else n (p k) := by rfl

/-- On compressed modes `k.1 < j`, `partialSketchDim n s p j k = s (p k)`. -/
@[simp, grind =] theorem partialSketchDim_of_lt (n s : Fin d → ℕ) (p : Fin d ≃ Fin d)
    {j : ℕ} {k : Fin d} (hk : k.1 < j) :
    partialSketchDim n s p j k = s (p k) := by
  simp [partialSketchDim, hk]

/-- On skip modes `j ≤ k.1`, `partialSketchDim n s p j k = n (p k)`. -/
@[simp, grind =] theorem partialSketchDim_of_le (n s : Fin d → ℕ) (p : Fin d ≃ Fin d)
    {j : ℕ} {k : Fin d} (hk : j ≤ k.1) :
    partialSketchDim n s p j k = n (p k) := by
  simp [partialSketchDim, Nat.not_lt_of_ge hk]

/-- Output core dimension profile in original mode indexing `m : Fin d` for skip-mode Algorithm 1
(`accepted_paper.tex` lines 286, 291): equals `r m` if `(p.symm m).1 < j` and `n m` otherwise. -/
@[expose] def partialRankOut (n r : Fin d → ℕ) (p : Fin d ≃ Fin d) (j : ℕ) (m : Fin d) : ℕ :=
  partialRankDim n r p j (p.symm m)

/-- Definitional expansion of `partialRankOut`. -/
theorem partialRankOut_def (n r : Fin d → ℕ) (p : Fin d ≃ Fin d) (j : ℕ) (m : Fin d) :
    partialRankOut n r p j m = partialRankDim n r p j (p.symm m) := by rfl

/-- On compressed original modes `(p.symm m).1 < j`, `partialRankOut n r p j m = r m`. -/
@[simp, grind =] theorem partialRankOut_apply_of_lt (n r : Fin d → ℕ) (p : Fin d ≃ Fin d)
    {j : ℕ} {m : Fin d} (hm : (p.symm m).1 < j) :
    partialRankOut n r p j m = r m := by
  simp [partialRankOut, hm]

/-- On skipped original modes `j ≤ (p.symm m).1`, `partialRankOut n r p j m = n m`. -/
@[simp, grind =] theorem partialRankOut_apply_of_le (n r : Fin d → ℕ) (p : Fin d ≃ Fin d)
    {j : ℕ} {m : Fin d} (hm : j ≤ (p.symm m).1) :
    partialRankOut n r p j m = n m := by
  simp [partialRankOut, hm]

/-- Total left-sketching family over all `k : Fin d` extending a partial family
`Y` defined on `k.1 < j` by the identity matrix `1` on skip modes `j ≤ k.1`
(`accepted_paper.tex` lines 281, 291). -/
def partialYFamily {p : Fin d ≃ Fin d} {j : ℕ}
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ) (k : Fin d) :
    Matrix (Fin (n (p k))) (Fin (partialSketchDim n s p j k)) ℝ :=
  if hk : k.1 < j then
    (Y k hk).submatrix id (Fin.cast (partialSketchDim_of_lt n s p hk))
  else
    (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix id
      (Fin.cast (partialSketchDim_of_le n s p (Nat.le_of_not_lt hk)))

/-- Definitional expansion of `partialYFamily`. -/
theorem partialYFamily_def {p : Fin d ≃ Fin d} {j : ℕ}
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ) (k : Fin d) :
    partialYFamily Y k =
      if hk : k.1 < j then
        (Y k hk).submatrix id (Fin.cast (partialSketchDim_of_lt n s p hk))
      else
        (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix id
          (Fin.cast (partialSketchDim_of_le n s p (Nat.le_of_not_lt hk))) := by rfl

/-- On compressed modes `k.1 < j`, `partialYFamily Y k` is `Y k hk` cast along
`partialSketchDim_of_lt`. -/
@[simp, grind =] theorem partialYFamily_of_lt {p : Fin d ≃ Fin d} {j : ℕ}
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    {k : Fin d} (hk : k.1 < j) :
    partialYFamily Y k =
      (Y k hk).submatrix id (Fin.cast (partialSketchDim_of_lt n s p hk)) := by
  simp [partialYFamily, hk]

/-- On skip modes `j ≤ k.1`, `partialYFamily Y k` is the identity matrix cast along
`partialSketchDim_of_le`. -/
@[simp, grind =] theorem partialYFamily_of_le {p : Fin d ≃ Fin d} {j : ℕ}
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    {k : Fin d} (hk : j ≤ k.1) :
    partialYFamily Y k =
      (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix id
        (Fin.cast (partialSketchDim_of_le n s p hk)) := by
  simp [partialYFamily, Nat.not_lt_of_ge hk]

/-- Total `Q`-factor family over all `k : Fin d` extending a partial QR family `Q` defined on
`k.1 < j` by the identity matrix `1` on skip modes `j ≤ k.1`
(`accepted_paper.tex` lines 283, 286, 291). -/
def partialQFamily {p : Fin d ≃ Fin d} {j : ℕ}
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ) (k : Fin d) :
    Matrix (Fin (partialSketchDim n s p j k)) (Fin (partialRankDim n r p j k)) ℝ :=
  if hk : k.1 < j then
    (Q k hk).submatrix
      (Fin.cast (partialSketchDim_of_lt n s p hk))
      (Fin.cast (partialRankDim_of_lt n r p hk))
  else
    (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix
      (Fin.cast (partialSketchDim_of_le n s p (Nat.le_of_not_lt hk)))
      (Fin.cast (partialRankDim_of_le n r p (Nat.le_of_not_lt hk)))

/-- Definitional expansion of `partialQFamily`. -/
theorem partialQFamily_def {p : Fin d ≃ Fin d} {j : ℕ}
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ) (k : Fin d) :
    partialQFamily (n := n) Q k =
      if hk : k.1 < j then
        (Q k hk).submatrix
          (Fin.cast (partialSketchDim_of_lt n s p hk))
          (Fin.cast (partialRankDim_of_lt n r p hk))
      else
        (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix
          (Fin.cast (partialSketchDim_of_le n s p (Nat.le_of_not_lt hk)))
          (Fin.cast (partialRankDim_of_le n r p (Nat.le_of_not_lt hk))) := by rfl

/-- On compressed modes `k.1 < j`, `partialQFamily Q k` is `Q k hk` cast along
`partialSketchDim_of_lt` and `partialRankDim_of_lt`. -/
@[simp, grind =] theorem partialQFamily_of_lt {p : Fin d ≃ Fin d} {j : ℕ}
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    {k : Fin d} (hk : k.1 < j) :
    partialQFamily (n := n) Q k =
      (Q k hk).submatrix
        (Fin.cast (partialSketchDim_of_lt n s p hk))
        (Fin.cast (partialRankDim_of_lt n r p hk)) := by
  simp [partialQFamily, hk]

/-- On skip modes `j ≤ k.1`, `partialQFamily Q k` is the identity matrix cast along
`partialSketchDim_of_le` and `partialRankDim_of_le`. -/
@[simp, grind =] theorem partialQFamily_of_le {p : Fin d ≃ Fin d} {j : ℕ}
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    {k : Fin d} (hk : j ≤ k.1) :
    partialQFamily (n := n) Q k =
      (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix
        (Fin.cast (partialSketchDim_of_le n s p hk))
        (Fin.cast (partialRankDim_of_le n r p hk)) := by
  simp [partialQFamily, Nat.not_lt_of_ge hk]

/-- Sequential right sketch `B_{p_k} X_{p_k}` at compressed step `k.1 < j` of Algorithm 1
(`accepted_paper.tex` lines 280–282). -/
def smlnAlg1PartialOmega (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (k : Fin d) (hk : k.1 < j) :
    Matrix (Fin (n (p k))) (Fin (r (p k))) ℝ :=
  (modeProdCompl k (X k hk)
    (smlnSketchStep (permuteModes ℝ p A) (partialYFamily Y) k.1 (le_of_lt k.2))).submatrix
    (Fin.cast (seqModeProdDim_apply_ge (n ∘ p) (partialSketchDim n s p j)
      (Nat.lt_irrefl k.1)).symm) id

/-- Definitional expansion of `smlnAlg1PartialOmega`. -/
theorem smlnAlg1PartialOmega_def (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (k : Fin d) (hk : k.1 < j) :
    smlnAlg1PartialOmega p j A X Y k hk =
      (modeProdCompl k (X k hk)
        (smlnSketchStep (permuteModes ℝ p A) (partialYFamily Y) k.1 (le_of_lt k.2))).submatrix
        (Fin.cast (seqModeProdDim_apply_ge (n ∘ p) (partialSketchDim n s p j)
          (Nat.lt_irrefl k.1)).symm) id := by rfl

/-- Explicit unfolding–Kronecker formula for `smlnAlg1PartialOmega`:
`Ω_k = (permuteModes ℝ p A)_k (I ⊗ (partialYFamily Y)_{⊗_{< k}}) X_k`. -/
theorem smlnAlg1PartialOmega_eq_modeUnfold_mul (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (k : Fin d) (hk : k.1 < j) :
    smlnAlg1PartialOmega p j A X Y k hk =
      modeUnfold (n := n ∘ p) k (permuteModes ℝ p A) *
        prefixKronEmbed (n := n ∘ p) (partialYFamily Y) k * X k hk := by
  rw [smlnAlg1PartialOmega_def, modeProdCompl_def, smlnSketchStep_eq_prefixSketchedTensor,
    modeUnfold_prefixSketchedTensor_eq (n := n ∘ p)]
  ext i c
  simp [Matrix.mul_apply]

/-- Two-sided sketch `Ψ_{p_k} = Y_{p_k}ᵀ B_{p_k} X_{p_k}` at compressed step `k.1 < j` of
Algorithm 1 (`accepted_paper.tex` lines 282–283). -/
def smlnAlg1PartialPsi (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (k : Fin d) (hk : k.1 < j) :
    Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ :=
  (Y k hk)ᵀ * smlnAlg1PartialOmega p j A X Y k hk

/-- Definitional expansion of `smlnAlg1PartialPsi`. -/
theorem smlnAlg1PartialPsi_def (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (k : Fin d) (hk : k.1 < j) :
    smlnAlg1PartialPsi p j A X Y k hk =
      (Y k hk)ᵀ * smlnAlg1PartialOmega p j A X Y k hk := by rfl

/-- Stopping `seqModeProdDim (n ∘ p) (partialSketchDim n s p j)` at step `j` gives the full
`partialSketchDim n s p j` profile. -/
theorem seqModeProdDim_partialSketchDim_eq (n s : Fin d → ℕ) (p : Fin d ≃ Fin d) (j : ℕ) :
    seqModeProdDim (n ∘ p) (partialSketchDim n s p j) j = partialSketchDim n s p j := by
  ext k
  by_cases hk : k.1 < j
  · rw [seqModeProdDim_apply_lt _ _ hk]
  · rw [seqModeProdDim_apply_ge _ _ hk, partialSketchDim_of_le _ _ _ (Nat.le_of_not_lt hk)]
    rfl

/-- Stopping the sequential sketch loop of Algorithm 1 at step `j ≤ d` equals the full
`smlnCoreSketch` along `partialYFamily Y`, since skip modes `j ≤ k.1` carry identity matrices
(`accepted_paper.tex` lines 280–286, 291). -/
theorem smlnSketchStep_partial_eq_coreSketch (p : Fin d ≃ Fin d) (j : ℕ) (hj : j ≤ d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ) :
    castDimTensor (seqModeProdDim_partialSketchDim_eq n s p j)
        (smlnSketchStep (permuteModes ℝ p A) (partialYFamily Y) j hj) =
      smlnCoreSketch (permuteModes ℝ p A) (partialYFamily Y) := by
  ext i
  rw [castDimTensor_apply, smlnSketchStep_eq_prefixSketchedTensor, prefixSketchedTensor_def,
    smlnCoreSketch_def, multilinearContract_apply, multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦
    congr_arg (· * permuteModes ℝ p A θ) (Finset.prod_congr rfl fun k _ ↦ ?_)
  by_cases hk : k.1 < j
  · simp only [prefixSketchMatrix_def, of_apply, hk, ↓reduceDIte, transpose_apply]
    have hcast : Fin.cast (seqModeProdDim_apply_lt (n ∘ p) (partialSketchDim n s p j) hk)
        (Fin.cast (congr_fun (seqModeProdDim_partialSketchDim_eq n s p j).symm k) (i k)) =
        i k := by
      ext; rfl
    rw [hcast]
  · have hle : j ≤ k.1 := Nat.le_of_not_lt hk
    simp only [prefixSketchMatrix_def, of_apply, hk, ↓reduceDIte, Fin.val_cast,
      transpose_apply, partialYFamily_of_le _ hle, submatrix_apply, id_eq, Matrix.one_apply,
      Fin.ext_iff]
    by_cases hval : (i k).1 = (θ k).1
    · simp [hval]
    · simp [hval, Ne.symm hval]

/-- Partial Tucker decomposition returned by Algorithm 1 (`\label{alg:sequential MLN}`,
`accepted_paper.tex` lines 273–291) with mode ordering `p : Fin d ≃ Fin d` and skip modes
`p_j, …, p_{d-1}`: compressed modes `(p.symm m).1 < j` receive `Ω * R⁻¹`, while skip modes
`j ≤ (p.symm m).1` receive identity factors. -/
noncomputable def smlnAlg1PartialTuckerPermuted (p : Fin d ≃ Fin d) (j : ℕ) (hj : j ≤ d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < j → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ) :
    TuckerDecomp d n (partialRankOut n r p j) ℝ where
  core := permuteModes ℝ p.symm
    (multilinearContract (fun k ↦ (partialQFamily (n := n) Q k)ᵀ)
      (castDimTensor (seqModeProdDim_partialSketchDim_eq n s p j)
        (smlnSketchStep (permuteModes ℝ p A) (partialYFamily Y) j hj)))
  factors := fun m ↦
    if hm : (p.symm m).1 < j then
      (smlnAlg1PartialOmega p j A X Y (p.symm m) hm * (R_mat (p.symm m) hm)⁻¹).submatrix
        (Fin.cast (congr_arg n (p.apply_symm_apply m)).symm)
        (Fin.cast (partialRankDim_of_lt n r p hm))
    else
      (1 : Matrix (Fin (n m)) (Fin (n m)) ℝ).submatrix id
        (Fin.cast (partialRankOut_apply_of_le n r p (Nat.le_of_not_lt hm)))

/-- Core tensor of `smlnAlg1PartialTuckerPermuted`. -/
@[simp, grind =] theorem smlnAlg1PartialTuckerPermuted_core (p : Fin d ≃ Fin d) (j : ℕ)
    (hj : j ≤ d) (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < j → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ) :
    (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).core =
      permuteModes ℝ p.symm
        (multilinearContract (fun k ↦ (partialQFamily (n := n) Q k)ᵀ)
          (castDimTensor (seqModeProdDim_partialSketchDim_eq n s p j)
            (smlnSketchStep (permuteModes ℝ p A) (partialYFamily Y) j hj))) := by rfl

/-- Mode-`m` factor matrix of `smlnAlg1PartialTuckerPermuted`. -/
@[simp, grind =] theorem smlnAlg1PartialTuckerPermuted_factors (p : Fin d ≃ Fin d) (j : ℕ)
    (hj : j ≤ d) (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < j → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ) (m : Fin d) :
    (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).factors m =
      if hm : (p.symm m).1 < j then
        (smlnAlg1PartialOmega p j A X Y (p.symm m) hm * (R_mat (p.symm m) hm)⁻¹).submatrix
          (Fin.cast (congr_arg n (p.apply_symm_apply m)).symm)
          (Fin.cast (partialRankDim_of_lt n r p hm))
      else
        (1 : Matrix (Fin (n m)) (Fin (n m)) ℝ).submatrix id
          (Fin.cast (partialRankOut_apply_of_le n r p (Nat.le_of_not_lt hm))) := by rfl

/-- On compressed modes `(p.symm m).1 < j`, the factor matrix of `smlnAlg1PartialTuckerPermuted`
is `Ω * R⁻¹` transported along `p.apply_symm_apply m` and `partialRankDim_of_lt`. -/
theorem smlnAlg1PartialTuckerPermuted_factors_of_lt (p : Fin d ≃ Fin d) (j : ℕ) (hj : j ≤ d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < j → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    {m : Fin d} (hm : (p.symm m).1 < j) :
    (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).factors m =
      (smlnAlg1PartialOmega p j A X Y (p.symm m) hm * (R_mat (p.symm m) hm)⁻¹).submatrix
        (Fin.cast (congr_arg n (p.apply_symm_apply m)).symm)
        (Fin.cast (partialRankDim_of_lt n r p hm)) := by
  rw [smlnAlg1PartialTuckerPermuted_factors]
  split_ifs
  rfl

/-- On skip modes `j ≤ (p.symm m).1`, the factor matrix of `smlnAlg1PartialTuckerPermuted` is
the identity matrix `1` cast along `partialRankOut_apply_of_le`. -/
theorem smlnAlg1PartialTuckerPermuted_factors_of_le (p : Fin d ≃ Fin d) (j : ℕ) (hj : j ≤ d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < j → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    {m : Fin d} (hm : j ≤ (p.symm m).1) :
    (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).factors m =
      (1 : Matrix (Fin (n m)) (Fin (n m)) ℝ).submatrix id
        (Fin.cast (partialRankOut_apply_of_le n r p hm)) := by
  rw [smlnAlg1PartialTuckerPermuted_factors]
  split_ifs with h
  · exact False.elim (Nat.not_lt_of_ge hm h)
  · rfl

/-- Partial oblique/identity mode projector family in permuted coordinates (`accepted_paper.tex`
lines 262, 284, 291): equals `Ω_k Ψ_k⁺ Y_kᵀ` on compressed modes `k.1 < j` and `1` on skip
modes `j ≤ k.1`. -/
noncomputable def smlnAlg1PartialModeProj (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (k : Fin d) : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ :=
  if hk : k.1 < j then
    smlnAlg1PartialOmega p j A X Y k hk *
      (smlnAlg1PartialPsi p j A X Y k hk).pinv * (Y k hk)ᵀ
  else
    1

/-- Definitional expansion of `smlnAlg1PartialModeProj`. -/
theorem smlnAlg1PartialModeProj_def (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (k : Fin d) :
    smlnAlg1PartialModeProj p j A X Y k =
      if hk : k.1 < j then
        smlnAlg1PartialOmega p j A X Y k hk *
          (smlnAlg1PartialPsi p j A X Y k hk).pinv * (Y k hk)ᵀ
      else
        1 := by rfl

/-- On compressed modes `k.1 < j`, `smlnAlg1PartialModeProj` equals `Ω_k Ψ_k⁺ Y_kᵀ`. -/
@[simp, grind =] theorem smlnAlg1PartialModeProj_of_lt (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    {k : Fin d} (hk : k.1 < j) :
    smlnAlg1PartialModeProj p j A X Y k =
      smlnAlg1PartialOmega p j A X Y k hk *
        (smlnAlg1PartialPsi p j A X Y k hk).pinv * (Y k hk)ᵀ := by
  simp [smlnAlg1PartialModeProj, hk]

/-- On skip modes `j ≤ k.1`, `smlnAlg1PartialModeProj` is the identity matrix `1`. -/
@[simp, grind =] theorem smlnAlg1PartialModeProj_of_le (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    {k : Fin d} (hk : j ≤ k.1) :
    smlnAlg1PartialModeProj p j A X Y k = 1 := by
  simp [smlnAlg1PartialModeProj, Nat.not_lt_of_ge hk]

private lemma submatrix_cast_mul_submatrix_cast {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (A : Matrix (Fin a₂) (Fin b₂) ℝ) (B : Matrix (Fin b₂) (Fin c₂) ℝ) :
    A.submatrix (Fin.cast ha) (Fin.cast hb) * B.submatrix (Fin.cast hb) (Fin.cast hc) =
      (A * B).submatrix (Fin.cast ha) (Fin.cast hc) := by
  subst ha; subst hb; subst hc; rfl

private lemma submatrix_id_mul_submatrix_cast {a b₁ b₂ c₁ c₂ : ℕ}
    (hb : b₁ = b₂) (hc : c₁ = c₂)
    (A : Matrix (Fin a) (Fin b₂) ℝ) (B : Matrix (Fin b₂) (Fin c₂) ℝ) :
    A.submatrix id (Fin.cast hb) * B.submatrix (Fin.cast hb) (Fin.cast hc) =
      (A * B).submatrix id (Fin.cast hc) := by
  subst hb; subst hc; rfl

private lemma submatrix_cast_id_mul_submatrix_id_cast {a₁ a₂ b c₁ c₂ : ℕ}
    (ha : a₁ = a₂) (hc : c₁ = c₂)
    (A : Matrix (Fin a₂) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c₂) ℝ) :
    A.submatrix (Fin.cast ha) id * B.submatrix id (Fin.cast hc) =
      (A * B).submatrix (Fin.cast ha) (Fin.cast hc) := by
  subst ha; subst hc; rfl

private lemma submatrix_id_mul_submatrix_id {a b₁ b₂ c : ℕ} (hb : b₁ = b₂)
    (A : Matrix (Fin a) (Fin b₂) ℝ) (B : Matrix (Fin b₂) (Fin c) ℝ) :
    A.submatrix id (Fin.cast hb) * B.submatrix (Fin.cast hb) id = A * B := by
  subst hb; rfl

private lemma mul_submatrix_id_cast {a c₁ c₂ : ℕ} {β : Type*} [Fintype β] (hc : c₁ = c₂)
    (A : Matrix (Fin a) β ℝ) (B : Matrix β (Fin c₂) ℝ) :
    A * B.submatrix id (Fin.cast hc) = (A * B).submatrix id (Fin.cast hc) := by
  subst hc; rfl

private lemma pinv_submatrix_cast {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (M : Matrix (Fin a₂) (Fin b₂) ℝ) :
    (M.submatrix (Fin.cast ha) (Fin.cast hb)).pinv =
      (M.pinv).submatrix (Fin.cast hb) (Fin.cast ha) := by
  subst ha; subst hb; rfl

private lemma smlnAlg1PartialTuckerPermuted_eval_unfold (p : Fin d ≃ Fin d) (j : ℕ) (hj : j ≤ d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < j → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ) :
    (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).eval =
      (permuteModes ℝ p).symm
        (multilinearContract
          (fun k ↦
            if hk : k.1 < j then
              (smlnAlg1PartialOmega p j A X Y k hk * (R_mat k hk)⁻¹ * (Q k hk)ᵀ * (Y k hk)ᵀ)
            else
              1)
          (permuteModes ℝ p A)) := by
  let F_perm : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (partialRankDim n r p j k)) ℝ :=
    fun k ↦
      if hk : k.1 < j then
        (smlnAlg1PartialOmega p j A X Y k hk * (R_mat k hk)⁻¹).submatrix
          id (Fin.cast (partialRankDim_of_lt n r p hk))
      else
        (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix
          id (Fin.cast (partialRankDim_of_le n r p (Nat.le_of_not_lt hk)))
  let core' : ((k : Fin d) → Fin (partialRankDim n r p j k)) → ℝ :=
    multilinearContract (fun k ↦ (partialQFamily (n := n) Q k)ᵀ)
      (castDimTensor (seqModeProdDim_partialSketchDim_eq n s p j)
        (smlnSketchStep (permuteModes ℝ p A) (partialYFamily Y) j hj))
  have heval_perm : (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).eval =
      (permuteModes ℝ p).symm (multilinearContract F_perm core') := by
    ext i
    rw [TuckerDecomp.eval_apply, permuteModes_symm_apply, multilinearContract_apply]
    let e : ((k : Fin d) → Fin (partialRankDim n r p j k)) ≃
        ((m : Fin d) → Fin (partialRankOut n r p j m)) :=
      { toFun := fun idx' m ↦ Fin.cast (partialRankOut_def n r p j m).symm (idx' (p.symm m))
        invFun := fun idx k ↦
          Fin.cast (congr_arg (partialRankDim n r p j) (p.symm_apply_apply k))
            (Fin.cast (partialRankOut_def n r p j (p k)) (idx (p k)))
        left_inv := fun idx' ↦ funext fun k ↦ Fin.ext <| by
          simp only [Fin.val_cast]
          exact (fun (k₀ : Fin d) (hk₀ : k₀ = k) ↦
            show (idx' k₀).1 = (idx' k).1 by subst hk₀; rfl)
            (p.symm (p k)) (p.symm_apply_apply k)
        right_inv := fun idx ↦ funext fun m ↦ Fin.ext <| by
          simp only [Fin.val_cast]
          exact (fun (m₀ : Fin d) (hm₀ : m₀ = m) ↦
            show (idx m₀).1 = (idx m).1 by subst hm₀; rfl)
            (p (p.symm m)) (p.apply_symm_apply m) }
    refine (Fintype.sum_equiv e _ _ fun idx' ↦ ?_).symm
    have hcore : (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).core (e idx') =
        core' idx' := by
      rw [smlnAlg1PartialTuckerPermuted_core]
      change permuteModes ℝ p.symm core'
          ((Equiv.piCongrLeft (fun k ↦ Fin (partialRankDim n r p j k)) p.symm).symm idx') =
        core' idx'
      rw [permuteModes_apply, Equiv.apply_symm_apply]
    rw [hcore]
    congr 1
    conv_rhs => rw [← p.prod_comp]
    refine (Finset.prod_congr rfl fun k _ ↦ ?_).symm
    rw [smlnAlg1PartialTuckerPermuted_factors]
    have hleft : ∀ (k₀ : Fin d) (hk₀ : p k₀ = p k)
        (c : Fin (partialRankDim n r p j k₀)) (hc : c.1 = (idx' k).1),
        (if hm : k₀.1 < j then
          ((smlnAlg1PartialOmega p j A X Y k₀ hm * (R_mat k₀ hm)⁻¹).submatrix
            (Fin.cast (congr_arg n hk₀).symm)
            (Fin.cast (partialRankDim_of_lt n r p hm))) (i (p k)) c
        else
          ((1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix id
            (Fin.cast ((partialRankDim_of_le n r p (Nat.le_of_not_lt hm)).trans
              (congr_arg n hk₀))))
            (i (p k)) c) =
          F_perm k (i (p k)) (idx' k) := by
      intro k₀ hk₀ c hc
      obtain rfl := p.injective hk₀
      have hceq : c = idx' k₀ := Fin.ext hc
      subst hceq
      by_cases hk : k₀.1 < j
      · simp [F_perm, hk]
      · simp [F_perm, hk, Matrix.one_apply, Fin.ext_iff]
    have hspec := hleft (p.symm (p k)) (p.apply_symm_apply (p k))
      (idx' (p.symm (p k))) (by rw [p.symm_apply_apply])
    by_cases hm : (p.symm (p k)).1 < j
    · simp only [hm, ↓reduceDIte] at hspec ⊢
      exact hspec
    · simp only [hm, ↓reduceDIte] at hspec ⊢
      exact hspec
  rw [heval_perm]
  congr 1
  dsimp only [core']
  rw [smlnSketchStep_partial_eq_coreSketch, smlnCoreSketch_def,
    multilinearContract_multilinearContract, multilinearContract_multilinearContract]
  refine congr_arg (fun M ↦ multilinearContract M (permuteModes ℝ p A)) (funext fun k ↦ ?_)
  by_cases hk : k.1 < j
  · have hF : F_perm k =
        (smlnAlg1PartialOmega p j A X Y k hk * (R_mat k hk)⁻¹).submatrix
          id (Fin.cast (partialRankDim_of_lt n r p hk)) := by simp [F_perm, hk]
    have hQ : (partialQFamily (n := n) Q k)ᵀ =
        (Q k hk)ᵀ.submatrix
          (Fin.cast (partialRankDim_of_lt n r p hk))
          (Fin.cast (partialSketchDim_of_lt n s p hk)) := by
      rw [partialQFamily_of_lt _ hk, transpose_submatrix]
    have hY : (partialYFamily Y k)ᵀ =
        (Y k hk)ᵀ.submatrix (Fin.cast (partialSketchDim_of_lt n s p hk)) id := by
      rw [partialYFamily_of_lt _ hk, transpose_submatrix]
    simp only [hk, ↓reduceDIte]
    rw [hF, hQ, hY, submatrix_id_mul_submatrix_cast, submatrix_id_mul_submatrix_id,
      Matrix.mul_assoc]
  · have hle : j ≤ k.1 := Nat.le_of_not_lt hk
    have hF : F_perm k =
        (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix
          id (Fin.cast (partialRankDim_of_le n r p hle)) := by simp [F_perm, hk]
    have hQ : (partialQFamily (n := n) Q k)ᵀ =
        (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix
          (Fin.cast (partialRankDim_of_le n r p hle))
          (Fin.cast (partialSketchDim_of_le n s p hle)) := by
      rw [partialQFamily_of_le _ hle, transpose_submatrix, transpose_one]
    have hY : (partialYFamily Y k)ᵀ =
        (1 : Matrix (Fin (n (p k))) (Fin (n (p k))) ℝ).submatrix
          (Fin.cast (partialSketchDim_of_le n s p hle)) id := by
      rw [partialYFamily_of_le _ hle, transpose_submatrix, transpose_one]
    simp only [hk, ↓reduceDIte]
    rw [hF, hQ, hY, submatrix_id_mul_submatrix_cast, submatrix_id_mul_submatrix_id,
      Matrix.mul_one, Matrix.mul_one]

/-- **Evaluation equivalence for skip-mode Algorithm 1** (`\label{alg:sequential MLN}`,
`accepted_paper.tex` lines 273–291): under economy QR factorizations `Ψ_k = Q_k * R_mat k` and
full column rank of `Ψ_k` on every compressed mode `k.1 < j`, evaluating
`smlnAlg1PartialTuckerPermuted` equals `(permuteModes ℝ p).symm` applied to the multilinear
contraction of `smlnAlg1PartialModeProj` onto `permuteModes ℝ p A`. -/
theorem smlnAlg1PartialTuckerPermuted_eval_eq (p : Fin d ≃ Fin d) (j : ℕ) (hj : j ≤ d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < j → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < j → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (hQR : ∀ (k : Fin d) (hk : k.1 < j),
      smlnAlg1PartialPsi p j A X Y k hk = Q k hk * R_mat k hk)
    (hQ : ∀ (k : Fin d) (hk : k.1 < j), (Q k hk).IsOrthonormalCols)
    (hfull : ∀ (k : Fin d) (hk : k.1 < j),
      Function.Injective (smlnAlg1PartialPsi p j A X Y k hk).mulVec) :
    (smlnAlg1PartialTuckerPermuted p j hj A X Y Q R_mat).eval =
      (permuteModes ℝ p).symm
        (multilinearContract (smlnAlg1PartialModeProj p j A X Y) (permuteModes ℝ p A)) := by
  rw [smlnAlg1PartialTuckerPermuted_eval_unfold]
  congr 1
  refine congr_arg (fun M ↦ multilinearContract M (permuteModes ℝ p A)) (funext fun k ↦ ?_)
  by_cases hk : k.1 < j
  · have hpinv := (isUnit_and_pinv_of_qr_of_mulVec_injective
      (hQR k hk) (hQ k hk) (hfull k hk)).2
    rw [smlnAlg1PartialModeProj_of_lt _ _ _ _ _ hk]
    simp only [hk, ↓reduceDIte, hpinv, Matrix.mul_assoc]
  · simp [hk, Nat.le_of_not_lt hk]

/-- When `j = d`, `seqModeProdDim (n ∘ p) (partialSketchDim n s p d) m.1 k` agrees with
`seqModeProdDim (n ∘ p) (s ∘ p) m.1 k` for all `m, k : Fin d`. -/
theorem seqModeProdDim_partialSketchDim_self (n s : Fin d → ℕ) (p : Fin d ≃ Fin d)
    (m k : Fin d) :
    seqModeProdDim (n ∘ p) (partialSketchDim n s p d) m.1 k =
      seqModeProdDim (n ∘ p) (s ∘ p) m.1 k := by
  by_cases hk : k.1 < m.1
  · simp [seqModeProdDim_apply_lt, hk, k.2]
  · simp [seqModeProdDim_apply_ge, hk]

private lemma smlnAlg1PartialOmega_d_eq_smlnOmega (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < d →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p d) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < d → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (X' : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y' : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (hX : ∀ k : Fin d,
      X k k.2 = (X' k).submatrix (fun c t ↦ Fin.cast
        (seqModeProdDim_partialSketchDim_self n s p k t.1) (c t)) id)
    (hY : ∀ k : Fin d, Y k k.2 = Y' k) (k : Fin d) :
    smlnAlg1PartialOmega p d A X Y k k.2 = smlnOmega (permuteModes ℝ p A) X' Y' k := by
  rw [smlnAlg1PartialOmega_eq_modeUnfold_mul, smlnOmega_def, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext r_idx a
  simp only [Matrix.mul_apply, hX k, submatrix_apply, id_eq]
  let e : SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p d) k ≃
      SMLNSketchColIdx (n ∘ p) (s ∘ p) k :=
    { toFun := fun c t ↦ Fin.cast (seqModeProdDim_partialSketchDim_self n s p k t.1) (c t)
      invFun := fun c' t ↦
        Fin.cast (seqModeProdDim_partialSketchDim_self n s p k t.1).symm (c' t)
      left_inv := fun c ↦ funext fun t ↦ Fin.ext rfl
      right_inv := fun c' ↦ funext fun t ↦ Fin.ext rfl }
  refine Fintype.sum_equiv e _ _ fun c ↦ ?_
  have hkron : prefixKronEmbed (n := n ∘ p) (partialYFamily Y) k r_idx c =
      prefixKronEmbed Y' k r_idx (e c) := by
    rw [prefixKronEmbed_apply, prefixKronEmbed_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    by_cases ht : t.1.1 < k.1
    · simp only [prefixSketchMatrix_def, of_apply, ht, ↓reduceDIte, transpose_apply,
        partialYFamily_of_lt _ t.1.2, submatrix_apply, id_eq, hY t.1]
      congr 1
    · simp only [prefixSketchMatrix_def, of_apply, ht, ↓reduceDIte]
      simp [e]
  rw [hkron]
  rfl

/-- Unconditional full-mode specialization (`j = d`, `hj := le_rfl`) of
`smlnAlg1PartialTuckerPermuted`: its evaluation agrees with `smlnAlg1TuckerPermuted` for matching
total families `X', Y', Q', R_mat'` (`accepted_paper.tex` lines 286, 291). -/
theorem smlnAlg1PartialTuckerPermuted_d_eval_eq (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < d →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p d) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < d → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < d → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < d → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (X' : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y' : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q' : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat' : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (hX : ∀ k : Fin d,
      X k k.2 = (X' k).submatrix (fun c t ↦ Fin.cast
        (seqModeProdDim_partialSketchDim_self n s p k t.1) (c t)) id)
    (hY : ∀ k : Fin d, Y k k.2 = Y' k)
    (hQ_eq : ∀ k : Fin d, Q k k.2 = Q' k)
    (hR_eq : ∀ k : Fin d, R_mat k k.2 = R_mat' k) :
    (smlnAlg1PartialTuckerPermuted p d le_rfl A X Y Q R_mat).eval =
      (smlnAlg1TuckerPermuted p A X' Y' Q' R_mat').eval := by
  rw [smlnAlg1PartialTuckerPermuted_eval_unfold]
  have hrhs : (smlnAlg1TuckerPermuted p A X' Y' Q' R_mat').eval =
      (permuteModes ℝ p).symm (smlnAlg1Tucker (permuteModes ℝ p A) X' Y' Q' R_mat').eval := by
    ext i
    rw [TuckerDecomp.eval_apply, permuteModes_symm_apply, TuckerDecomp.eval_apply]
    let e : ((k : Fin d) → Fin (r k)) ≃ ((k' : Fin d) → Fin (r (p k'))) :=
      (Equiv.piCongrLeft (fun k ↦ Fin (r k)) p).symm
    refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
    have hcore : (smlnAlg1TuckerPermuted p A X' Y' Q' R_mat').core idx =
        (smlnAlg1Tucker (permuteModes ℝ p A) X' Y' Q' R_mat').core (e idx) := by
      dsimp only [smlnAlg1TuckerPermuted, e]
      rw [permuteModes_symm_apply]
      rfl
    rw [hcore]
    congr 1
    rw [← p.prod_comp]
    refine Finset.prod_congr rfl fun k' _ ↦ ?_
    dsimp only [smlnAlg1TuckerPermuted, submatrix_apply]
    have hleft : ∀ (j₀ : Fin d) (hj₀ : p j₀ = p k'),
        (smlnAlg1Tucker (permuteModes ℝ p A) X' Y' Q' R_mat').factors j₀
            (Fin.cast (congr_arg n hj₀).symm (i (p k')))
            (Fin.cast (congr_arg r hj₀).symm (idx (p k'))) =
          (smlnAlg1Tucker (permuteModes ℝ p A) X' Y' Q' R_mat').factors k'
            (i (p k')) (idx (p k')) := by
      intro j₀ hj₀
      obtain rfl := p.injective hj₀
      rfl
    have heq := hleft (p.symm (p k')) (p.apply_symm_apply (p k'))
    simpa [e, Equiv.piCongrLeft_symm_apply] using heq
  rw [hrhs, TuckerDecomp.eval_def, smlnAlg1Tucker_core, smlnSketch_B_d, smlnCoreSketch_def,
    multilinearContract_multilinearContract, multilinearContract_multilinearContract]
  congr 1
  refine congr_arg (fun M ↦ multilinearContract M (permuteModes ℝ p A)) (funext fun k ↦ ?_)
  simp only [k.2, ↓reduceDIte, smlnAlg1Tucker_factors, smlnSketch_Omega, hY k, hQ_eq k, hR_eq k,
    smlnAlg1PartialOmega_d_eq_smlnOmega p A X Y X' Y' hX hY k, Matrix.mul_assoc]

/-- **Full-mode specialization (`j = d`, `hj := le_rfl`) of skip-mode Algorithm 1**
(`accepted_paper.tex` lines 286, 291): for matching total families `X', Y', Q', R_mat'`,
evaluating `smlnAlg1PartialTuckerPermuted` with `j = d` coincides with `smlnAlg1TuckerPermuted`,
and under economy QR and full column rank equals `smlnApproxPermuted`. -/
theorem smlnAlg1PartialTuckerPermuted_j_eq_d (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < d →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p d) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < d → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q : (k : Fin d) → k.1 < d → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat : (k : Fin d) → k.1 < d → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (X' : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y' : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q' : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_mat' : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (hX : ∀ k : Fin d,
      X k k.2 = (X' k).submatrix (fun c t ↦ Fin.cast
        (seqModeProdDim_partialSketchDim_self n s p k t.1) (c t)) id)
    (hY : ∀ k : Fin d, Y k k.2 = Y' k)
    (hQ_eq : ∀ k : Fin d, Q k k.2 = Q' k)
    (hR_eq : ∀ k : Fin d, R_mat k k.2 = R_mat' k)
    (hQR : ∀ k : Fin d, smlnPsi (permuteModes ℝ p A) X' Y' k = Q' k * R_mat' k)
    (hQ : ∀ k : Fin d, (Q' k).IsOrthonormalCols)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi (permuteModes ℝ p A) X' Y' k).mulVec) :
    (smlnAlg1PartialTuckerPermuted p d le_rfl A X Y Q R_mat).eval =
        (smlnAlg1TuckerPermuted p A X' Y' Q' R_mat').eval ∧
      (smlnAlg1PartialTuckerPermuted p d le_rfl A X Y Q R_mat).eval =
        smlnApproxPermuted p A X' Y' := by
  have h1 := smlnAlg1PartialTuckerPermuted_d_eval_eq p A X Y Q R_mat X' Y' Q' R_mat'
    hX hY hQ_eq hR_eq
  refine ⟨h1, h1.trans (smlnAlg1TuckerPermuted_eval_eq p A X' Y' Q' R_mat' hQR hQ hfull)⟩

/-- If a total right-sketch family `X_all` over `partialSketchDim n s p j` and
`partialRankDim n r p j` agrees with `X k hk` (up to `Fin.cast`) on compressed modes `k.1 < j`,
then on every compressed mode `k.1 < j`, the partial oblique projector `smlnAlg1PartialModeProj`
coincides with `smlnModeProj (permuteModes ℝ p A) X_all (partialYFamily Y) k`. -/
theorem smlnAlg1PartialModeProj_eq_smlnModeProj_of_extend (p : Fin d ≃ Fin d) (j : ℕ)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < j →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < j → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (X_all : (k : Fin d) →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p j) k)
        (Fin (partialRankDim n r p j k)) ℝ)
    (hX : ∀ (k : Fin d) (hk : k.1 < j),
      X_all k = (X k hk).submatrix id (Fin.cast (partialRankDim_of_lt n r p hk)))
    (k : Fin d) (hk : k.1 < j) :
    smlnAlg1PartialModeProj p j A X Y k =
      smlnModeProj (permuteModes ℝ p A) X_all (partialYFamily Y) k := by
  rw [smlnAlg1PartialModeProj_of_lt _ _ _ _ _ hk, smlnModeProj_eq_mul_transpose,
    smlnFactor_def, smlnPsi_def]
  have hΩ : smlnOmega (permuteModes ℝ p A) X_all (partialYFamily Y) k =
      (smlnAlg1PartialOmega p j A X Y k hk).submatrix
        id (Fin.cast (partialRankDim_of_lt n r p hk)) := by
    rw [smlnOmega_def, smlnAlg1PartialOmega_eq_modeUnfold_mul, hX k hk, mul_submatrix_id_cast]
  have hY : (partialYFamily Y k)ᵀ =
      (Y k hk)ᵀ.submatrix (Fin.cast (partialSketchDim_of_lt n s p hk)) id := by
    rw [partialYFamily_of_lt _ hk, transpose_submatrix]
  have hΨ : (partialYFamily Y k)ᵀ * smlnOmega (permuteModes ℝ p A) X_all (partialYFamily Y) k =
      (smlnAlg1PartialPsi p j A X Y k hk).submatrix
        (Fin.cast (partialSketchDim_of_lt n s p hk))
        (Fin.cast (partialRankDim_of_lt n r p hk)) := by
    rw [hY, hΩ, smlnAlg1PartialPsi_def, submatrix_cast_id_mul_submatrix_id_cast]
  rw [hΨ, hΩ, hY, pinv_submatrix_cast, submatrix_id_mul_submatrix_cast,
    submatrix_id_mul_submatrix_id]

end PartialTuckerAlg1

end Papers.arxiv_2407_03849
