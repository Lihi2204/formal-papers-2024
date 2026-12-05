module

/- Source paper attribution (adapted work):
   Adapted from: Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   "X-matrices", arXiv:2403.17962, https://arxiv.org/abs/2403.17962.
   Copyright (c) 2024 Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2403_17962.Bisymmetric

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Cassini Ovals, Eigenvalue Inclusion, Isospectral Transform, and Appendix Formulas

This module formalizes Subsection 6.2 (`Eigenvalue Inclusion for X-Matrices`) and Section 8
(`Appendix: Eigenvalues, Eigenvectors of X-matrices`) of `XMatrices240219.tex`
(`arXiv:2403.17962`):

1. **Cassini ovals and X-matrix Gershgorin/Brauer sets**: defines `Matrix.cassiniOval` on `ℂ`,
   proves `frontier (cassiniOval z₁ z₂ d) = {s : ℂ | ‖s - z₁‖ * ‖s - z₂‖ = d}` for `d : ℝ`
   (`Matrix.frontier_cassiniOval`), and identifies `A.gershgorinRowDisk` and `A.brauerCassiniOval`
   for X-matrices (`Matrix.IsXMatrix.gershgorinRowDisk_eq`,
   `Matrix.IsXMatrix.brauerCassiniOval_pair_eq`).
2. **Eigenvalues on Cassini oval boundaries**: every eigenvalue of a complex X-matrix `A` (and
   hence every complex eigenvalue of a real X-matrix `A`) lies on the boundary of a paired Cassini
   oval `frontier (cassiniOval ...)` or equals the odd-dimension center entry
   (`Matrix.IsXMatrix.eigenvalue_mem_frontier_cassiniOval`,
   `Matrix.IsXMatrix.real_eigenvalue_mem_frontier_cassiniOval`), and lies in
   `frontier (A.brauerCassiniOval j j.rev)` (`Matrix.IsXMatrix.eigenvalue_mem_frontier_brauer`).
3. **Isospectral X-matrix transform (repaired)**: constructs `Matrix.isospectralCompanionTransform`
   preserving `Matrix.IsXMatrix` and `Matrix.charpoly` while altering the Cassini ovals,
   illustrated on the concrete `4 × 4` pair `X` and `C`.
4. **Appendix quadratic Vieta eigenvalues and eigenvectors (repaired)**: quadratic block roots via
   `Complex.sqrt (θ ^ 2 - 4 * δ)`, Vieta sum/product identities, explicit eigenvectors for general
   `2 × 2` blocks (with non-vanishing eigenvector selection covering zero off-diagonal blocks),
   and explicit `(1, ±1)` eigenvectors for bi-symmetric X-matrices.

## Main declarations

- `Matrix.cassiniOval`, `Matrix.frontier_cassiniOval`,
  `Matrix.IsXMatrix.gershgorinRowDisk_eq`, `Matrix.IsXMatrix.brauerCassiniOval_pair_eq`.
- `Matrix.IsXMatrix.eigenvalue_mem_frontier_cassiniOval`,
  `Matrix.IsXMatrix.real_eigenvalue_mem_frontier_cassiniOval`,
  `Matrix.IsXMatrix.eigenvalue_mem_frontier_brauer`.
- `Matrix.isospectralCompanionTransform`, `Matrix.charpoly_isospectralCompanionTransform`,
  `Matrix.isospectral_four_by_four_example`.
- `Matrix.xBlockDet`, `Matrix.xBlockTrace`, `Matrix.xMatrixEigvalPos`,
  `Matrix.xMatrixEigvalNeg`, `Matrix.xMatrixEigvalPos_add_neg`,
  `Matrix.xMatrixEigvalPos_mul_neg`, `Matrix.isRoot_charpoly_xMatrixEigvalPos`,
  `Matrix.isRoot_charpoly_xMatrixEigvalNeg`, `Matrix.mulVec_xMatrix_eigenvector_pos`,
  `Matrix.mulVec_xMatrix_eigenvector_neg`, `Matrix.IsXMatrix.exists_block_eigenvector`,
  `Matrix.IsXMatrix.bisymmetric_eigenvector_add`,
  `Matrix.IsXMatrix.bisymmetric_eigenvector_sub`.

## Source correspondence

- `XMatrices240219.tex`, Subsection 6.2 & Section 8
  (`arXiv:2403.17962`):
  - Cassini ovals `C(z_1, z_2, d)` and Gershgorin disks: `Matrix.cassiniOval`,
    `Matrix.frontier_cassiniOval`, `Matrix.IsXMatrix.gershgorinRowDisk_eq`,
    `Matrix.IsXMatrix.brauerCassiniOval_pair_eq`.
  - Theorem (eigenvalues of real X-matrices on Cassini oval boundaries):
    `Matrix.IsXMatrix.eigenvalue_mem_frontier_cassiniOval`,
    `Matrix.IsXMatrix.real_eigenvalue_mem_frontier_cassiniOval`,
    `Matrix.IsXMatrix.eigenvalue_mem_frontier_brauer`.
  - Remark (isospectral transform & `4 × 4` example, repaired):
    `Matrix.isospectralCompanionTransform`, `Matrix.charpoly_isospectralCompanionTransform`,
    `Matrix.isospectral_four_by_four_example`.
  - Section 8 Appendix (quadratic equation, Vieta, eigenvectors, bi-symmetric simplification):
    `Matrix.xBlockDet`, `Matrix.xBlockTrace`, `Matrix.xMatrixEigvalPos`,
    `Matrix.xMatrixEigvalNeg`, `Matrix.xMatrixEigvalPos_add_neg`,
    `Matrix.xMatrixEigvalPos_mul_neg`, `Matrix.mulVec_xMatrix_eigenvector_pos`,
    `Matrix.mulVec_xMatrix_eigenvector_neg`, `Matrix.IsXMatrix.exists_block_eigenvector`,
    `Matrix.IsXMatrix.bisymmetric_eigenvector_add`,
    `Matrix.IsXMatrix.bisymmetric_eigenvector_sub`.

## Formalization Notes

- Subsection 6.2 Remark (`XMatrices240219.tex`, lines 896–906): the index bound `i < n / 2` omits
  `i = n / 2` (1-based) for even `n`, contradicting the `4 × 4` matrix `C` in the same remark, and
  applying the `f_{n-i+1}, g_{n-i+1}` transform at the odd-`n` center `(n + 1) / 2` alters the
  center eigenvalue from `d_c` to `2 d_c` / quadratic. Repaired in
  `Matrix.isospectralCompanionTransform` using `i : Fin (n / 2)` (`0 ≤ i < n / 2` in 0-based
  indexing) and preserving the center entry for odd `n`.
- Section 8 Appendix (`XMatrices240219.tex`, lines 937–938 and 945–949): the quadratic root and
  eigenvector formulas write `\sqrt{4 \delta_i - \theta_i^2}` instead of
  `\sqrt{\theta_i^2 - 4 \delta_i}`, and the eigenvector formulas `(a_{i,n-i+1}, \lambda_{i,1} -
  a_{i,i})` / `(\lambda_{i,2} - a_{n-i+1,n-i+1}, a_{n-i+1,i})` yield `(0, 0)` when the
  off-diagonal entry vanishes and the eigenvalue equals the corresponding diagonal entry. Repaired
  in `Matrix.xMatrixEigvalPos`, `Matrix.xMatrixEigvalNeg`,
  `Matrix.mulVec_xMatrix_eigenvector_pos`, `Matrix.mulVec_xMatrix_eigenvector_neg`, and
  `Matrix.IsXMatrix.exists_block_eigenvector` (with witnesses in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Matrix

open Polynomial

section CassiniOvals

/-- The Cassini oval `{s : ℂ | ‖s - z₁‖ * ‖s - z₂‖ ≤ d}` with foci `z₁, z₂ : ℂ` and
parameter `d : ℝ`. -/
def cassiniOval (z₁ z₂ : ℂ) (d : ℝ) : Set ℂ :=
  {s : ℂ | ‖s - z₁‖ * ‖s - z₂‖ ≤ d}

/-- Definitional unfolding of `Matrix.cassiniOval`. -/
theorem cassiniOval_def (z₁ z₂ : ℂ) (d : ℝ) :
    cassiniOval z₁ z₂ d = {s : ℂ | ‖s - z₁‖ * ‖s - z₂‖ ≤ d} :=
  rfl

@[simp, grind =]
theorem mem_cassiniOval_iff {z₁ z₂ s : ℂ} {d : ℝ} :
    s ∈ cassiniOval z₁ z₂ d ↔ ‖s - z₁‖ * ‖s - z₂‖ ≤ d :=
  Iff.rfl

/-- Symmetry of `Matrix.cassiniOval` in its two foci. -/
theorem cassiniOval_comm (z₁ z₂ : ℂ) (d : ℝ) :
    cassiniOval z₁ z₂ d = cassiniOval z₂ z₁ d := by
  ext s
  simp [mul_comm]

/-- A Cassini oval is a closed subset of `ℂ`. -/
theorem isClosed_cassiniOval (z₁ z₂ : ℂ) (d : ℝ) :
    IsClosed (cassiniOval z₁ z₂ d) := by
  have hcont : Continuous fun s : ℂ ↦ ‖s - z₁‖ * ‖s - z₂‖ :=
    ((continuous_id.sub continuous_const).norm).mul ((continuous_id.sub continuous_const).norm)
  exact isClosed_Iic.preimage hcont

/-- For any `z₁, z₂ : ℂ` and `d : ℝ`, the topological boundary (`frontier`) of `cassiniOval z₁ z₂ d`
equals `{s : ℂ | ‖s - z₁‖ * ‖s - z₂‖ = d}`. -/
theorem frontier_cassiniOval (z₁ z₂ : ℂ) (d : ℝ) :
    frontier (cassiniOval z₁ z₂ d) = {s : ℂ | ‖s - z₁‖ * ‖s - z₂‖ = d} := by
  have hcont : Continuous fun s : ℂ ↦ ‖s - z₁‖ * ‖s - z₂‖ :=
    ((continuous_id.sub continuous_const).norm).mul ((continuous_id.sub continuous_const).norm)
  have hclosed : IsClosed (cassiniOval z₁ z₂ d) := isClosed_cassiniOval z₁ z₂ d
  ext s
  rw [frontier, hclosed.closure_eq, Set.mem_sdiff, mem_cassiniOval_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hnot_int⟩
    refine le_antisymm hs ?_
    by_contra! hlt
    have hopen : IsOpen {w : ℂ | ‖w - z₁‖ * ‖w - z₂‖ < d} := isOpen_Iio.preimage hcont
    have hsub : {w : ℂ | ‖w - z₁‖ * ‖w - z₂‖ < d} ⊆ cassiniOval z₁ z₂ d :=
      fun _ hw ↦ mem_cassiniOval_iff.mpr (le_of_lt hw)
    exact hnot_int (mem_interior.mpr ⟨_, hsub, hopen, hlt⟩)
  · intro heq
    have hs : ‖s - z₁‖ * ‖s - z₂‖ ≤ d := le_of_eq heq
    refine ⟨hs, ?_⟩
    intro hint
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let ε : ℝ := r ^ 2 / 4
    have hε_pos : 0 < ε := by positivity
    let w₀ : ℂ := (s - z₁) * (s - z₂)
    have hw₀_norm : ‖w₀‖ = d := by
      dsimp only [w₀]
      rw [norm_mul, heq]
    let u : ℂ := if w₀ = 0 then 1 else (‖w₀‖⁻¹ : ℝ) • w₀
    have hu_norm : ‖u‖ = 1 := by
      by_cases hw : w₀ = 0
      · simp [u, hw]
      · simp only [u, hw, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_nonneg
          (inv_nonneg.mpr (norm_nonneg w₀))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
    have htarget_norm : ‖w₀ + (ε : ℂ) * u‖ = d + ε := by
      by_cases hw : w₀ = 0
      · have hd0 : d = 0 := by rw [← hw₀_norm, hw, norm_zero]
        simp [u, hw, hd0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      · have hprod : w₀ + (ε : ℂ) * u = ((1 + ε * ‖w₀‖⁻¹ : ℝ) : ℂ) * w₀ := by
          simp only [u, hw, ↓reduceIte, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_mul]
          ring
        rw [hprod, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 ≤ 1 + ε * ‖w₀‖⁻¹ := by positivity
        rw [abs_of_nonneg hpos, add_mul, one_mul, mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), mul_one, hw₀_norm]
    let p : ℂ[X] := X ^ 2 + C (2 * s - z₁ - z₂) * X - C ((ε : ℂ) * u)
    have hp_monic : p.Monic := by
      dsimp only [p]
      monicity!
    have hp_deg : p.natDegree = 2 := by
      dsimp only [p]
      compute_degree!
    have hsplits : p.Splits := IsAlgClosed.splits p
    have hcard : p.roots.toList.length = 2 := by
      rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, hp_deg]
    let h₁ : ℂ := p.roots.toList[0]'(by omega)
    let h₂ : ℂ := p.roots.toList[1]'(by omega)
    have hp_fac : p = (X - C h₁) * (X - C h₂) := by
      have heq_roots : p = (p.roots.map fun a ↦ X - C a).prod :=
        hsplits.eq_prod_roots_of_monic hp_monic
      have hlist_eq : (p.roots.map fun a ↦ X - C a).prod =
          (p.roots.toList.map fun a ↦ X - C a).prod := by
        rw [← Multiset.prod_coe]
        congr 1
        rw [← Multiset.map_coe, Multiset.coe_toList]
      have hl_decomp : p.roots.toList = [h₁, h₂] := by
        apply List.ext_getElem
        · simp [hcard]
        · intro k hk1 hk2
          rw [hcard] at hk1
          interval_cases k <;> rfl
      rw [heq_roots, hlist_eq]
      conv_lhs => rw [hl_decomp]
      simp [h₁, h₂]
    have hprod_roots : h₁ * h₂ = -((ε : ℂ) * u) := by
      have h0 := congrArg (eval (0 : ℂ)) hp_fac
      simp only [p, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h0
      linear_combination -h0
    have hnorm_prod : ‖h₁‖ * ‖h₂‖ = (r / 2) ^ 2 := by
      rw [← norm_mul, hprod_roots, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε_pos, hu_norm, mul_one]
      dsimp only [ε]
      ring
    have hex_small : ∃ h : ℂ, p.IsRoot h ∧ ‖h‖ < r := by
      have hmin : ‖h₁‖ ≤ r / 2 ∨ ‖h₂‖ ≤ r / 2 := by
        by_contra! hboth
        have hm := mul_lt_mul'' hboth.1 hboth.2 (by positivity) (by positivity)
        linarith
      rcases hmin with hle | hle
      · refine ⟨h₁, ?_, by linarith⟩
        rw [IsRoot.def, hp_fac]; simp
      · refine ⟨h₂, ?_, by linarith⟩
        rw [IsRoot.def, hp_fac]; simp
    obtain ⟨h, hp_root, hh_lt⟩ := hex_small
    have hmem_ball : s + h ∈ Metric.ball s r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh_lt
    have hle_d : ‖s + h - z₁‖ * ‖s + h - z₂‖ ≤ d := hball hmem_ball
    have heval_zero : h ^ 2 + (2 * s - z₁ - z₂) * h - (ε : ℂ) * u = 0 := by
      simpa [p, IsRoot.def] using hp_root
    have hprod_val : (s + h - z₁) * (s + h - z₂) = w₀ + (ε : ℂ) * u := by
      dsimp only [w₀]
      linear_combination heval_zero
    have hgt_d : d < ‖s + h - z₁‖ * ‖s + h - z₂‖ := by
      rw [← norm_mul, hprod_val, htarget_norm]
      linarith
    exact absurd hle_d (not_le.mpr hgt_d)

end CassiniOvals

section EigenvalueInclusion

/-- For an X-matrix `A` over any normed commutative ring and any non-center index `i ≠ i.rev`,
the off-diagonal row sum `A.offDiagRowSum i` equals `‖A i i.rev‖`. -/
theorem IsXMatrix.offDiagRowSum_eq_of_ne_rev {n : ℕ} {K : Type*} [NormedCommRing K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsXMatrix) {i : Fin n} (hrev : i ≠ i.rev) :
    A.offDiagRowSum i = ‖A i i.rev‖ := by
  rw [offDiagRowSum_def, Finset.sum_eq_single i.rev]
  · intro j hj hne
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [hA.apply_eq_zero hij hne, norm_zero]
  · intro h
    exact absurd (Finset.mem_erase.mpr ⟨hrev.symm, Finset.mem_univ i.rev⟩) h

/-- For an odd-dimension X-matrix `A`, the off-diagonal row sum at the center index vanishes. -/
theorem IsXMatrix.offDiagRowSum_center {n : ℕ} (hn : Odd n) {K : Type*} [NormedCommRing K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsXMatrix) :
    A.offDiagRowSum ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩ = 0 := by
  let c : Fin n := ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
  have hcrev : c.rev = c := by
    ext
    simp only [Fin.val_rev, c]
    obtain ⟨m, rfl⟩ := hn
    omega
  rw [offDiagRowSum_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : c ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hrev : j ≠ c.rev := by rwa [hcrev, ne_comm]
  rw [hA.apply_eq_zero hij hrev, norm_zero]

/-- Gershgorin row disk of an X-matrix at any non-center index `i ≠ i.rev`. -/
theorem IsXMatrix.gershgorinRowDisk_eq {n : ℕ} {K : Type*} [NormedCommRing K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsXMatrix) {i : Fin n} (hrev : i ≠ i.rev) :
    A.gershgorinRowDisk i = Metric.closedBall (A i i) ‖A i i.rev‖ := by
  rw [gershgorinRowDisk_eq_closedBall, hA.offDiagRowSum_eq_of_ne_rev hrev]

/-- Paired Brauer oval of Cassini `A.brauerCassiniOval (xMatrixPairIdx i) (xMatrixPairIdx i).rev`
for a complex X-matrix `A` equals `cassiniOval (A p p) (A p.rev p.rev) ‖A p p.rev * A p.rev p‖`. -/
theorem IsXMatrix.brauerCassiniOval_pair_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsXMatrix) (i : Fin (n / 2)) :
    let p := xMatrixPairIdx i
    A.brauerCassiniOval p p.rev =
      cassiniOval (A p p) (A p.rev p.rev) ‖A p p.rev * A p.rev p‖ := by
  intro p
  have hne : p ≠ p.rev := xMatrixPairIdx_ne_rev i
  have hne_rev : p.rev ≠ p.rev.rev := by simpa [Fin.rev_rev] using hne.symm
  ext s
  rw [mem_brauerCassiniOval_iff, mem_cassiniOval_iff,
    hA.offDiagRowSum_eq_of_ne_rev hne, hA.offDiagRowSum_eq_of_ne_rev hne_rev,
    Fin.rev_rev, norm_mul]

/-- Every eigenvalue of a complex X-matrix `A : Matrix (Fin n) (Fin n) ℂ` lies either on the
boundary of a paired Cassini oval or (when `n` is odd) equals the center diagonal entry. -/
theorem IsXMatrix.eigenvalue_mem_frontier_cassiniOval {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsXMatrix) {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    (∃ i : Fin (n / 2),
        let p := xMatrixPairIdx i
        μ ∈ frontier (cassiniOval (A p p) (A p.rev p.rev) ‖A p p.rev * A p.rev p‖)) ∨
      (∃ (hn : Odd n),
        μ = A ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
          ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩) := by
  have hroot_lin : (Matrix.toLin' A).charpoly.IsRoot μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mp hμ
  have hroot : A.charpoly.IsRoot μ := by rwa [Matrix.charpoly_toLin'] at hroot_lin
  rw [IsRoot.def] at hroot
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · rw [hA.charpoly_eq_even hn_even, eval_prod] at hroot
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hroot
    refine Or.inl ⟨i, ?_⟩
    dsimp only
    rw [frontier_cassiniOval, Set.mem_ofPred_eq]
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_eq_zero] at hi
    rw [← norm_mul, ← hi, norm_mul]
  · rw [hA.charpoly_eq_odd hn_odd, eval_mul, eval_prod] at hroot
    rcases mul_eq_zero.mp hroot with hprod | hcenter
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
      refine Or.inl ⟨i, ?_⟩
      dsimp only
      rw [frontier_cassiniOval, Set.mem_ofPred_eq]
      simp only [eval_sub, eval_mul, eval_X, eval_C, sub_eq_zero] at hi
      rw [← norm_mul, ← hi, norm_mul]
    · exact Or.inr ⟨hn_odd, sub_eq_zero.mp (by simpa using hcenter)⟩

/-- Every complex eigenvalue of a real X-matrix `A : Matrix (Fin n) (Fin n) ℝ` (eigenvalue of
`A.map Complex.ofReal`) lies either on the boundary of one of the `⌊n / 2⌋` paired Cassini ovals or
(when `n` is odd) equals the center diagonal entry. -/
theorem IsXMatrix.real_eigenvalue_mem_frontier_cassiniOval {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsXMatrix) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    (∃ i : Fin (n / 2),
        let p := xMatrixPairIdx i
        μ ∈ frontier (cassiniOval (A p p : ℂ) (A p.rev p.rev : ℂ)
          |A p p.rev * A p.rev p|)) ∨
      (∃ (hn : Odd n),
        μ = A ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
          ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩) := by
  have hAC : (A.map Complex.ofReal).IsXMatrix := hA.map Complex.ofReal_zero
  simpa [Matrix.map_apply, Complex.norm_real] using
    hAC.eigenvalue_mem_frontier_cassiniOval hμ

/-- Unified Brauer-oval boundary statement: every eigenvalue `μ : ℂ` of a complex X-matrix `A`
belongs to `frontier (A.brauerCassiniOval j j.rev)` for some index `j : Fin n`. -/
theorem IsXMatrix.eigenvalue_mem_frontier_brauer {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsXMatrix) {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ j : Fin n, μ ∈ frontier (A.brauerCassiniOval j j.rev) := by
  rcases hA.eigenvalue_mem_frontier_cassiniOval hμ with ⟨i, hi⟩ | ⟨hn, rfl⟩
  · refine ⟨xMatrixPairIdx i, ?_⟩
    rw [hA.brauerCassiniOval_pair_eq i]
    exact hi
  · let c : Fin n := ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
    have hcrev : c.rev = c := by
      ext
      simp only [Fin.val_rev, c]
      obtain ⟨m, rfl⟩ := hn
      omega
    refine ⟨c, ?_⟩
    have hset : A.brauerCassiniOval c c.rev = ({A c c} : Set ℂ) := by
      ext s
      rw [hcrev, brauerCassiniOval_self, mem_gershgorinRowDisk_iff, hA.offDiagRowSum_center hn]
      simp [norm_le_zero_iff, sub_eq_zero]
    rw [hset, frontier, isClosed_singleton.closure_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨rfl, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hmem : A c c + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (A c c) r := by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
      linarith
    have hzero : ((r / 2 : ℝ) : ℂ) = 0 := by
      have h := hball hmem
      rw [Set.mem_singleton_iff] at h
      linear_combination h
    have hreal : r / 2 = 0 := Complex.ofReal_eq_zero.mp hzero
    linarith

end EigenvalueInclusion

section IsospectralTransform

/-- Repaired isospectral X-matrix transform: given `A = diagonal d + diagonal e * J`, produces
an X-matrix `Y = diagonal g + diagonal f * J` with the same characteristic polynomial (preserving
the center entry for odd `n`). -/
def isospectralCompanionTransform {n : ℕ} {R : Type*} [CommRing R] (d e : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  let g : Fin n → R := fun j ↦
    if j.val < j.rev.val then 0
    else if j = j.rev then d j
    else d j.rev + d j
  let f : Fin n → R := fun j ↦
    if j.val < j.rev.val then 1
    else if j = j.rev then 0
    else -(d j.rev * d j) + e j.rev * e j
  diagonal g + diagonal f * antiIdentity n R

/-- Definitional unfolding of `Matrix.isospectralCompanionTransform`. -/
theorem isospectralCompanionTransform_def {n : ℕ} {R : Type*} [CommRing R] (d e : Fin n → R) :
    isospectralCompanionTransform d e =
      diagonal (fun j ↦ if j.val < j.rev.val then 0
        else if j = j.rev then d j else d j.rev + d j) +
      diagonal (fun j ↦ if j.val < j.rev.val then 1
        else if j = j.rev then 0 else -(d j.rev * d j) + e j.rev * e j) * antiIdentity n R :=
  rfl

/-- `Matrix.isospectralCompanionTransform d e` is always an X-matrix. -/
theorem isXMatrix_isospectralCompanionTransform {n : ℕ} {R : Type*} [CommRing R]
    (d e : Fin n → R) :
    (isospectralCompanionTransform d e).IsXMatrix :=
  isXMatrix_diagonal_add_mul_antiIdentity _ _

/-- `Matrix.isospectralCompanionTransform d e` has the exact same characteristic polynomial as
`diagonal d + diagonal e * antiIdentity n R` whenever `e c = 0` at any center entry `c`. -/
theorem charpoly_isospectralCompanionTransform {n : ℕ} {R : Type*} [CommRing R]
    (d e : Fin n → R) (hcenter : ∀ j : Fin n, j = j.rev → e j = 0) :
    (isospectralCompanionTransform d e).charpoly =
      (diagonal d + diagonal e * antiIdentity n R).charpoly := by
  let A := diagonal d + diagonal e * antiIdentity n R
  let Y := isospectralCompanionTransform d e
  have hAX : A.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity d e
  have hYX : Y.IsXMatrix := isXMatrix_isospectralCompanionTransform d e
  have hpair : ∀ i : Fin (n / 2),
      let p := xMatrixPairIdx i
      (X - C (Y p p)) * (X - C (Y p.rev p.rev)) - C (Y p p.rev * Y p.rev p) =
        (X - C (A p p)) * (X - C (A p.rev p.rev)) - C (A p p.rev * A p.rev p) := by
    intro i p
    have hlt : p.val < p.rev.val := xMatrixPairIdx_lt_rev i
    have hne : p ≠ p.rev := Fin.ne_of_lt hlt
    have hrev_gt : ¬ p.rev.val < p.rev.rev.val := by rw [Fin.rev_rev]; omega
    have hrev_ne : p.rev ≠ p.rev.rev := by rw [Fin.rev_rev]; exact hne.symm
    have hYpp : Y p p = 0 := by
      dsimp only [Y, isospectralCompanionTransform_def]
      rw [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_left hlt, ite_eq_right hne, add_zero]
    have hYprpr : Y p.rev p.rev = d p + d p.rev := by
      dsimp only [Y, isospectralCompanionTransform_def]
      rw [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_right hrev_ne, ite_eq_right hrev_gt, ite_eq_right hrev_ne,
        Fin.rev_rev, add_zero]
    have hYppr : Y p p.rev = 1 := by
      dsimp only [Y, isospectralCompanionTransform_def]
      rw [Matrix.add_apply, mul_antiIdentity_apply, Fin.rev_rev, diagonal_apply, diagonal_apply,
        ite_eq_right hne, ite_eq_left rfl, ite_eq_left hlt, zero_add]
    have hYprp : Y p.rev p = -(d p * d p.rev) + e p * e p.rev := by
      dsimp only [Y, isospectralCompanionTransform_def]
      rw [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply, diagonal_apply,
        ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_right hrev_gt, ite_eq_right hrev_ne,
        Fin.rev_rev, zero_add]
    have hApp : A p p = d p := by
      dsimp only [A]
      rw [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_right hne, add_zero]
    have hAprpr : A p.rev p.rev = d p.rev := by
      dsimp only [A]
      rw [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_right hrev_ne, add_zero]
    have hAppr : A p p.rev = e p := by
      dsimp only [A]
      rw [Matrix.add_apply, mul_antiIdentity_apply, Fin.rev_rev, diagonal_apply, diagonal_apply,
        ite_eq_right hne, ite_eq_left rfl, zero_add]
    have hAprp : A p.rev p = e p.rev := by
      dsimp only [A]
      rw [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply, diagonal_apply,
        ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
    rw [hYpp, hYprpr, hYppr, hYprp, hApp, hAprpr, hAppr, hAprp]
    simp only [C_0, sub_zero, one_mul, C_add, C_neg, C_mul]
    ring
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · rw [hYX.charpoly_eq_even hn_even, hAX.charpoly_eq_even hn_even]
    exact Finset.prod_congr rfl fun i _ ↦ hpair i
  · rw [hYX.charpoly_eq_odd hn_odd, hAX.charpoly_eq_odd hn_odd]
    let c : Fin n := ⟨n / 2, Nat.div_lt_self hn_odd.pos (by decide : 1 < 2)⟩
    have hcrev : c.rev = c := by
      ext
      simp only [Fin.val_rev, c]
      obtain ⟨m, rfl⟩ := hn_odd
      omega
    have hYcenter : Y c c = A c c := by
      have hec : e c = 0 := hcenter c hcrev.symm
      have hnot : ¬ c.val < c.rev.val := by rw [hcrev]; exact lt_irrefl _
      dsimp only [Y, A, isospectralCompanionTransform_def]
      rw [Matrix.add_apply, Matrix.add_apply, mul_antiIdentity_apply, mul_antiIdentity_apply,
        hcrev, diagonal_apply, diagonal_apply, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right hnot, ite_eq_left hcrev.symm, ite_eq_right hnot, ite_eq_left hcrev.symm,
        hec, add_zero]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ hpair i
    · rw [hYcenter]

/-- Concrete `4 × 4` isospectral example: `X` and `C = isospectralCompanionTransform d e` are both
X-matrices with identical characteristic polynomials, yet `10` lies in the paired Brauer Cassini
oval `(0, 3)` of `C` and outside all paired Cassini ovals of `X`. -/
theorem isospectral_four_by_four_example :
    let d : Fin 4 → ℝ := ![6, -5, 6, 1]
    let e : Fin 4 → ℝ := ![6, -8, -4, -5]
    let Xmat : Matrix (Fin 4) (Fin 4) ℝ := diagonal d + diagonal e * antiIdentity 4 ℝ
    let Cmat : Matrix (Fin 4) (Fin 4) ℝ := isospectralCompanionTransform d e
    Xmat.IsXMatrix ∧ Cmat.IsXMatrix ∧ Xmat.charpoly = Cmat.charpoly ∧
      (10 : ℝ) ∈ Cmat.brauerCassiniOval 0 3 ∧
      ∀ p : Fin 4, (10 : ℝ) ∉ Xmat.brauerCassiniOval p p.rev := by
  intro d e Xmat Cmat
  have hX : Xmat.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity d e
  have hC : Cmat.IsXMatrix := isXMatrix_isospectralCompanionTransform d e
  have hchar : Xmat.charpoly = Cmat.charpoly :=
    (charpoly_isospectralCompanionTransform d e fun j hj ↦ by
      fin_cases j <;> simp at hj).symm
  have h10_in : (10 : ℝ) ∈ Cmat.brauerCassiniOval 0 3 := by
    rw [mem_brauerCassiniOval_iff]
    have h0rev : (0 : Fin 4).rev = 3 := by decide
    have h3rev : (3 : Fin 4).rev = 0 := by decide
    have h0 : Cmat.offDiagRowSum 0 = 1 := by
      have h := hC.offDiagRowSum_eq_of_ne_rev (i := (0 : Fin 4)) (by decide)
      rw [h0rev] at h
      have hv : Cmat 0 3 = 1 := by
        dsimp only [Cmat, isospectralCompanionTransform_def]
        rw [Matrix.add_apply, mul_antiIdentity_apply, h3rev, diagonal_apply, diagonal_apply,
          ite_eq_right (by decide : (0 : Fin 4) ≠ 3), ite_eq_left rfl, ite_eq_left (by decide),
          zero_add]
      rw [h, hv, norm_one]
    have h3 : Cmat.offDiagRowSum 3 = 36 := by
      have h := hC.offDiagRowSum_eq_of_ne_rev (i := (3 : Fin 4)) (by decide)
      rw [h3rev] at h
      have hv : Cmat 3 0 = -36 := by
        dsimp only [Cmat, isospectralCompanionTransform_def]
        rw [Matrix.add_apply, mul_antiIdentity_apply, h0rev, diagonal_apply, diagonal_apply,
          ite_eq_right (by decide : (3 : Fin 4) ≠ 0), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), h3rev, zero_add]
        norm_num [d, e]
      rw [h, hv]
      norm_num
    have hC00 : Cmat 0 0 = 0 := by
      dsimp only [Cmat, isospectralCompanionTransform_def]
      rw [Matrix.add_apply, mul_antiIdentity_apply, h0rev, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_right (by decide : (0 : Fin 4) ≠ 3), ite_eq_left (by decide),
        add_zero]
    have hC33 : Cmat 3 3 = 7 := by
      dsimp only [Cmat, isospectralCompanionTransform_def]
      rw [Matrix.add_apply, mul_antiIdentity_apply, h3rev, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_right (by decide : (3 : Fin 4) ≠ 0),
        ite_eq_right (by decide), ite_eq_right (by decide), h3rev, add_zero]
      norm_num [d]
    rw [h0, h3, hC00, hC33]
    norm_num
  have h10_out : ∀ p : Fin 4, (10 : ℝ) ∉ Xmat.brauerCassiniOval p p.rev := by
    have hX_ne_rev : ∀ j : Fin 4, j ≠ j.rev := by decide
    have hXdiag : ∀ j : Fin 4, Xmat j j = d j := fun j ↦ by
      dsimp only [Xmat]
      rw [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply, diagonal_apply,
        ite_eq_left rfl, ite_eq_right (hX_ne_rev j), add_zero]
    have hXoff : ∀ j : Fin 4, Xmat.offDiagRowSum j = |e j| := fun j ↦ by
      rw [hX.offDiagRowSum_eq_of_ne_rev (hX_ne_rev j)]
      dsimp only [Xmat]
      rw [Matrix.add_apply, mul_antiIdentity_apply, Fin.rev_rev, diagonal_apply, diagonal_apply,
        ite_eq_right (hX_ne_rev j), ite_eq_left rfl, zero_add, Real.norm_eq_abs]
    intro p hmem
    rw [mem_brauerCassiniOval_iff, hXdiag p, hXdiag p.rev, hXoff p, hXoff p.rev] at hmem
    fin_cases p <;> norm_num [d, e, Fin.rev] at hmem
  exact ⟨hX, hC, hchar, h10_in, h10_out⟩

end IsospectralTransform

section AppendixEigenvaluesAndEigenvectors

/-- Determinant `δ_i` of the `i`-th paired `2 × 2` block of `A`. -/
def xBlockDet {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : Fin (n / 2)) : R :=
  A (xMatrixPairIdx i) (xMatrixPairIdx i) *
      A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev -
    A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
      A (xMatrixPairIdx i).rev (xMatrixPairIdx i)

/-- Definitional unfolding of `Matrix.xBlockDet`. -/
theorem xBlockDet_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : Fin (n / 2)) :
    xBlockDet A i =
      A (xMatrixPairIdx i) (xMatrixPairIdx i) *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev -
        A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
          A (xMatrixPairIdx i).rev (xMatrixPairIdx i) :=
  rfl

/-- Trace `θ_i` of the `i`-th paired `2 × 2` block of `A`. -/
def xBlockTrace {n : ℕ} {R : Type*} [Add R] (A : Matrix (Fin n) (Fin n) R)
    (i : Fin (n / 2)) : R :=
  A (xMatrixPairIdx i) (xMatrixPairIdx i) +
    A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev

/-- Definitional unfolding of `Matrix.xBlockTrace`. -/
theorem xBlockTrace_def {n : ℕ} {R : Type*} [Add R] (A : Matrix (Fin n) (Fin n) R)
    (i : Fin (n / 2)) :
    xBlockTrace A i =
      A (xMatrixPairIdx i) (xMatrixPairIdx i) +
        A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev :=
  rfl

/-- Positive-branch complex eigenvalue formula (repaired) for the `i`-th paired `2 × 2` block:
`λ_{i, 1} = (θ_i + √(θ_i^2 - 4 δ_i)) / 2`. -/
noncomputable def xMatrixEigvalPos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n / 2)) : ℂ :=
  (xBlockTrace A i + Complex.sqrt (xBlockTrace A i ^ 2 - 4 * xBlockDet A i)) / 2

/-- Definitional unfolding of `Matrix.xMatrixEigvalPos`. -/
theorem xMatrixEigvalPos_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n / 2)) :
    xMatrixEigvalPos A i =
      (xBlockTrace A i + Complex.sqrt (xBlockTrace A i ^ 2 - 4 * xBlockDet A i)) / 2 :=
  rfl

/-- Negative-branch complex eigenvalue formula (repaired) for the `i`-th paired `2 × 2` block:
`λ_{i, 2} = (θ_i - √(θ_i^2 - 4 δ_i)) / 2`. -/
noncomputable def xMatrixEigvalNeg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n / 2)) : ℂ :=
  (xBlockTrace A i - Complex.sqrt (xBlockTrace A i ^ 2 - 4 * xBlockDet A i)) / 2

/-- Definitional unfolding of `Matrix.xMatrixEigvalNeg`. -/
theorem xMatrixEigvalNeg_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n / 2)) :
    xMatrixEigvalNeg A i =
      (xBlockTrace A i - Complex.sqrt (xBlockTrace A i ^ 2 - 4 * xBlockDet A i)) / 2 :=
  rfl

/-- Vieta sum identity `λ_{i, 1} + λ_{i, 2} = θ_i`. -/
theorem xMatrixEigvalPos_add_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n / 2)) :
    xMatrixEigvalPos A i + xMatrixEigvalNeg A i = xBlockTrace A i := by
  dsimp only [xMatrixEigvalPos, xMatrixEigvalNeg]
  ring

/-- Vieta product identity `λ_{i, 1} * λ_{i, 2} = δ_i`. -/
theorem xMatrixEigvalPos_mul_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n / 2)) :
    xMatrixEigvalPos A i * xMatrixEigvalNeg A i = xBlockDet A i := by
  dsimp only [xMatrixEigvalPos, xMatrixEigvalNeg]
  have hsq : Complex.sqrt (xBlockTrace A i ^ 2 - 4 * xBlockDet A i) ^ 2 =
      xBlockTrace A i ^ 2 - 4 * xBlockDet A i := by
    rw [Complex.sqrt]
    exact Complex.cpow_ofNat_inv_pow _ 2
  linear_combination -hsq / 4

/-- `xMatrixEigvalPos A i` is a root of the characteristic polynomial of any complex X-matrix
`A`. -/
theorem isRoot_charpoly_xMatrixEigvalPos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsXMatrix) (i : Fin (n / 2)) :
    A.charpoly.IsRoot (xMatrixEigvalPos A i) := by
  have hquad : (xMatrixEigvalPos A i - A (xMatrixPairIdx i) (xMatrixPairIdx i)) *
      (xMatrixEigvalPos A i - A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev) -
      A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
        A (xMatrixPairIdx i).rev (xMatrixPairIdx i) = 0 := by
    have hsum := xMatrixEigvalPos_add_neg A i
    have hprod := xMatrixEigvalPos_mul_neg A i
    have hsq : xMatrixEigvalPos A i ^ 2 - xBlockTrace A i * xMatrixEigvalPos A i +
        xBlockDet A i = 0 := by
      have h0 : (xMatrixEigvalPos A i - xMatrixEigvalPos A i) *
          (xMatrixEigvalPos A i - xMatrixEigvalNeg A i) = 0 := by simp
      linear_combination h0 + xMatrixEigvalPos A i * hsum - hprod
    dsimp only [xBlockTrace, xBlockDet] at hsq
    linear_combination hsq
  rw [IsRoot.def]
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · rw [hA.charpoly_eq_even hn_even, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hquad])
  · rw [hA.charpoly_eq_odd hn_odd, eval_mul, eval_prod]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hquad])) _

/-- `xMatrixEigvalNeg A i` is a root of the characteristic polynomial of any complex X-matrix
`A`. -/
theorem isRoot_charpoly_xMatrixEigvalNeg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsXMatrix) (i : Fin (n / 2)) :
    A.charpoly.IsRoot (xMatrixEigvalNeg A i) := by
  have hsum := xMatrixEigvalPos_add_neg A i
  have hprod := xMatrixEigvalPos_mul_neg A i
  have hsq : xMatrixEigvalNeg A i ^ 2 - xBlockTrace A i * xMatrixEigvalNeg A i +
      xBlockDet A i = 0 := by
    have h0 : (xMatrixEigvalNeg A i - xMatrixEigvalPos A i) *
        (xMatrixEigvalNeg A i - xMatrixEigvalNeg A i) = 0 := by simp
    linear_combination h0 + xMatrixEigvalNeg A i * hsum - hprod
  have hquad : (xMatrixEigvalNeg A i - A (xMatrixPairIdx i) (xMatrixPairIdx i)) *
      (xMatrixEigvalNeg A i - A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev) -
      A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
        A (xMatrixPairIdx i).rev (xMatrixPairIdx i) = 0 := by
    dsimp only [xBlockTrace, xBlockDet] at hsq
    linear_combination hsq
  rw [IsRoot.def]
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · rw [hA.charpoly_eq_even hn_even, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hquad])
  · rw [hA.charpoly_eq_odd hn_odd, eval_mul, eval_prod]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hquad])) _

private lemma mulVec_single_pair_of_isXMatrix {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) (i : Fin (n / 2)) (α β : R) :
    let p := xMatrixPairIdx i
    A *ᵥ (α • Pi.single p 1 + β • Pi.single p.rev 1) =
      (α * A p p + β * A p p.rev) • Pi.single p 1 +
        (α * A p.rev p + β * A p.rev p.rev) • Pi.single p.rev 1 := by
  classical
  intro p
  have hne : p ≠ p.rev := xMatrixPairIdx_ne_rev i
  ext k
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (A *ᵥ Pi.single p 1) k =
      if k = p then A p p else if k = p.rev then A p.rev p else 0 := by
    rw [mulVec, dotProduct, Fintype.sum_eq_single p
      (fun j hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero]), Pi.single_eq_same, mul_one]
    split_ifs with hkp hkrev
    · subst hkp; rfl
    · subst hkrev; rfl
    · exact hA.apply_eq_zero hkp (fun h ↦ hkrev (by rw [h, Fin.rev_rev]))
  have h2 : (A *ᵥ Pi.single p.rev 1) k =
      if k = p.rev then A p.rev p.rev else if k = p then A p p.rev else 0 := by
    rw [mulVec, dotProduct, Fintype.sum_eq_single p.rev
      (fun j hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero]), Pi.single_eq_same, mul_one]
    split_ifs with hkrev hkp
    · subst hkrev; rfl
    · subst hkp; rfl
    · exact hA.apply_eq_zero hkrev (fun h ↦ hkp (Fin.rev_injective h.symm))
  rw [h1, h2]
  by_cases hkp : k = p
  · subst hkp; simp [hne]
  · by_cases hkrev : k = p.rev
    · subst hkrev; simp [hne.symm]
    · simp [hkp, hkrev]

/-- Repaired Appendix eigenvector identity for `λ_{i, 1} = xMatrixEigvalPos A i` with
`α = A p p.rev` and `β = (A p.rev p.rev - A p p + √(θ_i^2 - 4 δ_i)) / 2`. -/
theorem mulVec_xMatrix_eigenvector_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsXMatrix) (i : Fin (n / 2)) :
    let p := xMatrixPairIdx i
    let α : ℂ := A p p.rev
    let β : ℂ := (A p.rev p.rev - A p p +
      Complex.sqrt (xBlockTrace A i ^ 2 - 4 * xBlockDet A i)) / 2
    let v : Fin n → ℂ := α • Pi.single p 1 + β • Pi.single p.rev 1
    A *ᵥ v = xMatrixEigvalPos A i • v := by
  intro p α β v
  dsimp only [v]
  rw [mulVec_single_pair_of_isXMatrix hA i α β, smul_add, smul_smul, smul_smul]
  have hβ_eq : β = xMatrixEigvalPos A i - A p p := by
    dsimp only [β, xMatrixEigvalPos, xBlockTrace]
    ring
  have h1 : α * A p p + β * A p p.rev = xMatrixEigvalPos A i * α := by
    rw [hβ_eq]; dsimp only [α]; ring
  have hsq : (xMatrixEigvalPos A i - A p p) * (xMatrixEigvalPos A i - A p.rev p.rev) =
      A p p.rev * A p.rev p := by
    have hsum := xMatrixEigvalPos_add_neg A i
    have hprod := xMatrixEigvalPos_mul_neg A i
    have h0 : (xMatrixEigvalPos A i - xMatrixEigvalPos A i) *
        (xMatrixEigvalPos A i - xMatrixEigvalNeg A i) = 0 := by simp
    have hquad : xMatrixEigvalPos A i ^ 2 - xBlockTrace A i * xMatrixEigvalPos A i +
        xBlockDet A i = 0 := by
      linear_combination h0 + xMatrixEigvalPos A i * hsum - hprod
    dsimp only [xBlockTrace, xBlockDet] at hquad
    linear_combination hquad
  have h2 : α * A p.rev p + β * A p.rev p.rev = xMatrixEigvalPos A i * β := by
    rw [hβ_eq]
    dsimp only [α]
    linear_combination -hsq
  rw [h1, h2]

/-- Repaired Appendix eigenvector identity for `λ_{i, 2} = xMatrixEigvalNeg A i` with
`α = (A p p - A p.rev p.rev - √(θ_i^2 - 4 δ_i)) / 2` and `β = A p.rev p`. -/
theorem mulVec_xMatrix_eigenvector_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsXMatrix) (i : Fin (n / 2)) :
    let p := xMatrixPairIdx i
    let α : ℂ := (A p p - A p.rev p.rev -
      Complex.sqrt (xBlockTrace A i ^ 2 - 4 * xBlockDet A i)) / 2
    let β : ℂ := A p.rev p
    let v : Fin n → ℂ := α • Pi.single p 1 + β • Pi.single p.rev 1
    A *ᵥ v = xMatrixEigvalNeg A i • v := by
  intro p α β v
  dsimp only [v]
  rw [mulVec_single_pair_of_isXMatrix hA i α β, smul_add, smul_smul, smul_smul]
  have hα_eq : α = xMatrixEigvalNeg A i - A p.rev p.rev := by
    dsimp only [α, xMatrixEigvalNeg, xBlockTrace]
    ring
  have hsq : (xMatrixEigvalNeg A i - A p p) * (xMatrixEigvalNeg A i - A p.rev p.rev) =
      A p p.rev * A p.rev p := by
    have hsum := xMatrixEigvalPos_add_neg A i
    have hprod := xMatrixEigvalPos_mul_neg A i
    have h0 : (xMatrixEigvalNeg A i - xMatrixEigvalPos A i) *
        (xMatrixEigvalNeg A i - xMatrixEigvalNeg A i) = 0 := by simp
    have hquad : xMatrixEigvalNeg A i ^ 2 - xBlockTrace A i * xMatrixEigvalNeg A i +
        xBlockDet A i = 0 := by
      linear_combination h0 + xMatrixEigvalNeg A i * hsum - hprod
    dsimp only [xBlockTrace, xBlockDet] at hquad
    linear_combination hquad
  have h1 : α * A p p + β * A p p.rev = xMatrixEigvalNeg A i * α := by
    rw [hα_eq]; dsimp only [β]; linear_combination -hsq
  have h2 : α * A p.rev p + β * A p.rev p.rev = xMatrixEigvalNeg A i * β := by
    rw [hα_eq]; dsimp only [β]; ring
  rw [h1, h2]

/-- Over any field `K`, for any X-matrix `A` and any root `λ : K` of the `i`-th `2 × 2` block's
characteristic polynomial, there exists a **nonzero** eigenvector of the form
`α • e_p + β • e_{p.rev}` for `λ` (handling degenerate zero off-diagonal entries cleanly). -/
theorem IsXMatrix.exists_block_eigenvector {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsXMatrix) (i : Fin (n / 2)) {μ : K}
    (hμ : (μ - A (xMatrixPairIdx i) (xMatrixPairIdx i)) *
        (μ - A (xMatrixPairIdx i).rev (xMatrixPairIdx i).rev) -
      A (xMatrixPairIdx i) (xMatrixPairIdx i).rev *
        A (xMatrixPairIdx i).rev (xMatrixPairIdx i) = 0) :
    let p := xMatrixPairIdx i
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧
      let v : Fin n → K := α • Pi.single p 1 + β • Pi.single p.rev 1
      v ≠ 0 ∧ A *ᵥ v = μ • v := by
  classical
  intro p
  have hne : p ≠ p.rev := xMatrixPairIdx_ne_rev i
  have hnz_vec : ∀ α β : K, (α ≠ 0 ∨ β ≠ 0) →
      (α • Pi.single p (1 : K) + β • Pi.single p.rev 1 : Fin n → K) ≠ 0 := by
    intro α β hne_coeff hv0
    rcases hne_coeff with hα | hβ
    · have hp := congrFun hv0 p
      simp [hne, hα] at hp
    · have hp := congrFun hv0 p.rev
      simp [hne.symm, hβ] at hp
  by_cases h1 : A p p.rev ≠ 0 ∨ μ ≠ A p p
  · refine ⟨A p p.rev, μ - A p p, ?_, hnz_vec _ _ ?_, ?_⟩
    · rcases h1 with ha | hb
      · exact Or.inl ha
      · exact Or.inr (sub_ne_zero.mpr hb)
    · rcases h1 with ha | hb
      · exact Or.inl ha
      · exact Or.inr (sub_ne_zero.mpr hb)
    · rw [mulVec_single_pair_of_isXMatrix hA i, smul_add, smul_smul, smul_smul]
      have h1' : A p p.rev * A p p + (μ - A p p) * A p p.rev = μ * A p p.rev := by ring
      have h2' : A p p.rev * A p.rev p + (μ - A p p) * A p.rev p.rev = μ * (μ - A p p) := by
        linear_combination -hμ
      rw [h1', h2']
  · push Not at h1
    rcases h1 with ⟨ha0, rfl⟩
    by_cases h2 : A p.rev p ≠ 0 ∨ A p p ≠ A p.rev p.rev
    · refine ⟨A p p - A p.rev p.rev, A p.rev p, ?_, hnz_vec _ _ ?_, ?_⟩
      · rcases h2 with ha | hb
        · exact Or.inr ha
        · exact Or.inl (sub_ne_zero.mpr hb)
      · rcases h2 with ha | hb
        · exact Or.inr ha
        · exact Or.inl (sub_ne_zero.mpr hb)
      · rw [mulVec_single_pair_of_isXMatrix hA i, smul_add, smul_smul, smul_smul, ha0]
        have h1' : (A p p - A p.rev p.rev) * A p p + A p.rev p * 0 =
            A p p * (A p p - A p.rev p.rev) := by ring
        have h2' : (A p p - A p.rev p.rev) * A p.rev p + A p.rev p * A p.rev p.rev =
            A p p * A p.rev p := by ring
        rw [h1', h2']
    · push Not at h2
      refine ⟨1, 0, Or.inl one_ne_zero, hnz_vec 1 0 (Or.inl one_ne_zero), ?_⟩
      rw [mulVec_single_pair_of_isXMatrix hA i, smul_add, smul_smul, smul_smul]
      have h21 : A p.rev p = 0 := h2.1
      dsimp only [p] at h21 ⊢
      simp [h21]

/-- Explicit `(1, 1)` eigenvector for any bi-symmetric X-matrix over a commutative ring `R`,
with eigenvalue `A p p + A p p.rev`. -/
theorem IsXMatrix.bisymmetric_eigenvector_add {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hX : A.IsXMatrix) (hB : A.IsBisymmetric)
    (i : Fin (n / 2)) :
    let p := xMatrixPairIdx i
    let v : Fin n → R := Pi.single p 1 + Pi.single p.rev 1
    A *ᵥ v = (A p p + A p p.rev) • v := by
  intro p v
  dsimp only [v]
  have h1 := mulVec_single_pair_of_isXMatrix hX i 1 1
  simp only [one_smul, one_mul] at h1
  rw [h1, ← hB.apply_diag_rev p, ← hB.apply_antiDiag_symm p, add_comm (A p p.rev) (A p p),
    ← smul_add]

/-- Explicit `(1, -1)` eigenvector for any bi-symmetric X-matrix over a commutative ring `R`,
with eigenvalue `A p p - A p p.rev`. -/
theorem IsXMatrix.bisymmetric_eigenvector_sub {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hX : A.IsXMatrix) (hB : A.IsBisymmetric)
    (i : Fin (n / 2)) :
    let p := xMatrixPairIdx i
    let v : Fin n → R := Pi.single p 1 - Pi.single p.rev 1
    A *ᵥ v = (A p p - A p p.rev) • v := by
  intro p v
  have hv : v = Pi.single p 1 + (-1 : R) • Pi.single p.rev 1 := by
    dsimp only [v]
    rw [neg_one_smul, sub_eq_add_neg]
  have h1 := mulVec_single_pair_of_isXMatrix hX i 1 (-1)
  simp only [one_smul, one_mul, neg_one_mul] at h1
  conv_lhs => rw [hv, h1]
  rw [← hB.apply_diag_rev p, ← hB.apply_antiDiag_symm p,
    show A p p + -A p p.rev = A p p - A p p.rev by ring,
    show A p p.rev + -A p p = -(A p p - A p p.rev) by ring,
    neg_smul, ← sub_eq_add_neg, ← smul_sub]

end AppendixEigenvaluesAndEigenvectors

end Matrix
