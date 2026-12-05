module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Paupa, Piotr M. Sołtan,
   "Invariants of the quantum graph of the partial trace", arXiv:2408.16858 (v1),
   https://arxiv.org/abs/2408.16858v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16858.IndependenceAndCapacity
public import Papers.arxiv_2408_16858.PartialTransposeBound
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lovász and Quantum Lovász Functions of the Partial Trace Quantum Graph

This module formalizes Theorem 2.4, the concrete $4 \times 3$ and
$3 \times 4$ witness matrices, and Corollary 2.5 from Section 2.3 of Wojciech Paupa and
Piotr M. Sołtan, *Invariants of the quantum graph of the partial trace* (`arXiv:2408.16858v1`),
under standard Lean axioms:

1. **Upper bounds for $\vartheta(S)$ (`main.tex:262–272`)**:
   - `lovaszTheta_partialTraceSystem_le_mul`: $\vartheta(S) \le n k$ via `opTrace` and Eq. (2.1).
   - `lovaszTheta_partialTraceSystem_le_sq`: $\vartheta(S) \le k^2$ via
     `norm_le_card_mul_norm_partialTraceRight` (which repairs the proof citation at
     `main.tex:270` by proving $\|X\| \le k \|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)\|$
     directly instead of invoking Lemma 2.3 on the swapped tensor factor).
2. **Constructive witnesses and Theorem 2.4 (`main.tex:251–364`)**:
   - `thetaWitnessGe` for $0 < k \le n$ and `thetaWitnessLe` for $n \le k$,
   - `lovaszTheta_partialTraceSystem`: $\vartheta(S) = k^2$ if $k < n$, and $nk$ if $n \le k$,
   - explicit matrix entries for $(n, k) = (4, 3)$ and $(3, 4)$ matching `main.tex:290–305` and
     `main.tex:331–347`.
3. **Corollary 2.5 (`main.tex:368–386`)**:
   - `mapOperatorSubsystem_strongProduct_top_partialTraceSystem`:
     $B(\mathbb{C}^m) \otimes S_{n,k} \cong S_{mn, k}$,
   - `quantumLovaszTheta_partialTraceSystem`: $\tilde{\vartheta}(S) = k^2$ for all $n > 0$.

## Main declarations

- `Papers.arxiv_2408_16858.lovaszTheta_partialTraceSystem_le_mul`
- `Papers.arxiv_2408_16858.lovaszTheta_partialTraceSystem_le_sq`
- `Papers.arxiv_2408_16858.psiDiag`, `Papers.arxiv_2408_16858.thetaWitnessGe`
- `Papers.arxiv_2408_16858.phiDiag`, `Papers.arxiv_2408_16858.thetaWitnessLe`
- `Papers.arxiv_2408_16858.lovaszTheta_partialTraceSystem`
- `Papers.arxiv_2408_16858.blockMatrixEntry`
- `Papers.arxiv_2408_16858.ampPartialTraceEquiv`
- `Papers.arxiv_2408_16858.mapOperatorSubsystem_strongProduct_top_partialTraceSystem`
- `Papers.arxiv_2408_16858.lovaszTheta_strongProduct_top_partialTraceSystem`
- `Papers.arxiv_2408_16858.quantumLovaszTheta_partialTraceSystem`
- `Papers.arxiv_2408_16858.witness_lovaszTheta_four_three_and_three_four`

## Source correspondence

- `main.tex`, lines 251–386 (Theorem `\ref{thm:theta}` and
  final Corollary, Section 2.3).

## Formalization Notes

In `main.tex`:
- Line 270 applies Lemma 2.3 (which concerns $\mathrm{Tr}_n \otimes \mathrm{id}_k$) to
  $(\mathrm{id}_n \otimes \mathrm{Tr}_k)(\mathds{1} + T)$; swapped Lemma 2.3 would only yield
  factor $n$, not $k$, so we instead apply `norm_le_card_mul_norm_partialTraceRight`
  ($\|X\| \le k \|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)\|$), establishing the same bound
  $\|\mathds{1} + T\| \le k^2$.
- Minor display typos: `b_{k,1}A` for `b_{1,k}A` (`main.tex:281`), `\Mat_2(\Mat_4(\CC))` for
  `\Mat_3(\Mat_4(\CC))` (`main.tex:288`), and `B(\CC^n) \otimes S` for `B(\CC^m) \otimes S`
  (`main.tex:385`).
-/

public section

namespace Papers.arxiv_2408_16858

open scoped InnerProductSpace TensorProduct

/-! ### Helper lemmas for sums, scalar products, and unitary conjugation -/

section Helpers

private theorem ketBra_sum_left {H K ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (s : Finset ι) (f : ι → H) (η : K) :
    ketBra (∑ i ∈ s, f i) η = ∑ i ∈ s, ketBra (f i) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ketBra_add_left, ih]

private theorem ketBra_sum_right {H K ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ξ : H) (s : Finset ι) (g : ι → K) :
    ketBra ξ (∑ j ∈ s, g j) = ∑ j ∈ s, ketBra ξ (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ketBra_add_right, ih]

private theorem natCast_smul_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) {X : H →L[ℂ] H} (hX : 0 ≤ X) : 0 ≤ (m : ℂ) • X := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    exact add_nonneg ih hX

private theorem sub_one_mem_hsOrthogonal_iff {n k : ℕ}
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    X - 1 ∈ hsOrthogonal (partialTraceSystem n k).carrier ↔
      partialTraceRight n k X = (k : ℂ) • (1 : Cn n →L[ℂ] Cn n) := by
  rw [mem_hsOrthogonal_partialTraceSystem_iff, partialTraceRight_sub, partialTraceRight_one,
    sub_eq_zero]

private theorem conjStarAlgEquiv_symm_eq' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (Y : H₂ →L[ℂ] H₂) :
    (U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap =
      U.symm.conjStarAlgEquiv Y := by
  ext x; simp

private theorem conjStarAlgEquiv_ketBra' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (ξ η : H₁) :
    U.conjStarAlgEquiv (ketBra ξ η) = ketBra (U ξ) (U η) := by
  ext y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ketBra_apply, ketBra_apply,
    map_smul, U.inner_map_eq_flip]

end Helpers

/-! ### 1. Upper bounds for $\vartheta(S)$ (`main.tex:262-272`) -/

section UpperBounds

/-- Trace upper bound in Theorem 2.4 (`main.tex:263–267`): $\vartheta(S) \le n k$. -/
theorem lovaszTheta_partialTraceSystem_le_mul (n k : ℕ) :
    lovaszTheta (partialTraceSystem n k) ≤ (n : ℝ) * k := by
  refine lovaszTheta_le_of_forall fun T hT hpos ↦ ?_
  have htr : opTrace (1 + T) = ((n : ℂ) * (k : ℂ)) := by
    rw [← opTrace_partialTraceRight n k (1 + T), partialTraceRight_add,
      (mem_hsOrthogonal_partialTraceSystem_iff n k T).mp hT, add_zero, partialTraceRight_one,
      opTrace_smul, opTrace_one, finrank_euclideanSpace_fin]
    ring
  calc ‖1 + T‖ ≤ (opTrace (1 + T)).re := norm_le_re_opTrace_of_nonneg hpos
    _ = ((n : ℝ) * k) := by rw [htr]; simp

/-- Partial-trace / CB-norm upper bound in Theorem 2.4 (`main.tex:268–271`, proved via
`norm_le_card_mul_norm_partialTraceRight`): $\vartheta(S) \le k^2$. -/
theorem lovaszTheta_partialTraceSystem_le_sq (n k : ℕ) :
    lovaszTheta (partialTraceSystem n k) ≤ (k : ℝ) ^ 2 := by
  refine lovaszTheta_le_of_forall fun T hT hpos ↦ ?_
  have hpt : partialTraceRight n k (1 + T) = (k : ℂ) • (1 : Cn n →L[ℂ] Cn n) := by
    rw [partialTraceRight_add, (mem_hsOrthogonal_partialTraceSystem_iff n k T).mp hT, add_zero,
      partialTraceRight_one]
  have hnorm : ‖partialTraceRight n k (1 + T)‖ ≤ (k : ℝ) := by
    rw [hpt, norm_smul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Nat.cast_nonneg k)).trans_eq
      (mul_one _)
  calc ‖1 + T‖ ≤ (k : ℝ) * ‖partialTraceRight n k (1 + T)‖ :=
        norm_le_card_mul_norm_partialTraceRight n k hpos
    _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg k)
    _ = (k : ℝ) ^ 2 := (sq (k : ℝ)).symm

/-- Combined upper bound for Theorem 2.4:
$\vartheta(S) \le k^2$ if $k < n$, and $\vartheta(S) \le n k$ if $n \le k$. -/
theorem lovaszTheta_partialTraceSystem_le (n k : ℕ) :
    lovaszTheta (partialTraceSystem n k) ≤ if k < n then (k : ℝ) ^ 2 else (n : ℝ) * k := by
  split_ifs with h
  · exact lovaszTheta_partialTraceSystem_le_sq n k
  · exact lovaszTheta_partialTraceSystem_le_mul n k

end UpperBounds

/-! ### 2. Constructive witnesses and Theorem 2.4 (`main.tex:251-364`) -/

section WitnessConstruction

/-- The maximally correlated vector $\sum_{i=1}^k e_i^n \otimes e_i^k \in
\mathbb{C}^n \otimes \mathbb{C}^k$ when $k \le n$. -/
noncomputable def psiDiag (n k : ℕ) (hkn : k ≤ n) : Cn n ⊗[ℂ] Ck k :=
  ∑ i : Fin k, stdCn n ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ ⊗ₜ[ℂ] stdCk k i

/-- Definitional unfolding of `psiDiag`. -/
theorem psiDiag_def (n k : ℕ) (hkn : k ≤ n) :
    psiDiag n k hkn =
      ∑ i : Fin k, stdCn n ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ ⊗ₜ[ℂ] stdCk k i := by
  rfl

/-- Squared norm of `psiDiag`: $\|\psi_{\mathrm{diag}}\|^2 = k$. -/
theorem norm_sq_psiDiag (n k : ℕ) (hkn : k ≤ n) :
    ‖psiDiag n k hkn‖ ^ 2 = (k : ℝ) := by
  apply Complex.ofReal_injective
  rw [show ((‖psiDiag n k hkn‖ ^ 2 : ℝ) : ℂ) = ⟪psiDiag n k hkn, psiDiag n k hkn⟫_ℂ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast]
  simp only [psiDiag_def, sum_inner, inner_sum, TensorProduct.inner_tmul,
    orthonormal_iff_ite.mp (stdCn n).orthonormal,
    orthonormal_iff_ite.mp (stdCk k).orthonormal]
  trans ∑ _x : Fin k, (1 : ℂ)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hi; simp [hi]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp

private theorem partialTraceRight_ketBra_psiDiag (n k : ℕ) (hkn : k ≤ n) :
    partialTraceRight n k (ketBra (psiDiag n k hkn) (psiDiag n k hkn)) =
      ∑ i : Fin k, ketBra (stdCn n ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩)
        (stdCn n ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩) := by
  rw [psiDiag_def, ketBra_sum_left]
  simp_rw [ketBra_sum_right, partialTraceRight_sum, partialTraceRight_ketBra_tmul,
    orthonormal_iff_ite.mp (stdCk k).orthonormal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Tail indicator vector $e_l^n \otimes e_k^k$ ($k \le l$) used in the $n \ge k$ witness of
Theorem 2.4 (`main.tex:276`). -/
noncomputable def tailVecGe (n k : ℕ) (hk : 0 < k) (l : Fin n) : Cn n ⊗[ℂ] Ck k :=
  stdCn n l ⊗ₜ[ℂ] stdCk k ⟨k - 1, Nat.sub_lt hk one_pos⟩

/-- The optimal positive feasible operator $\mathds{1} + T$ for $0 < k \le n$
(`main.tex:276`):
$k \bigl(|\psi_{\mathrm{diag}}\rangle\langle\psi_{\mathrm{diag}}| +
\sum_{l=k}^n |e_l^n \otimes e_k^k\rangle\langle e_l^n \otimes e_k^k|\bigr)$. -/
noncomputable def thetaWitnessGe (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k) :=
  (k : ℂ) • (ketBra (psiDiag n k hkn) (psiDiag n k hkn) +
    ∑ l : Fin n, if k ≤ l.1 then ketBra (tailVecGe n k hk l) (tailVecGe n k hk l) else 0)

/-- Definitional unfolding of `thetaWitnessGe`. -/
theorem thetaWitnessGe_def (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    thetaWitnessGe n k hk hkn =
      (k : ℂ) • (ketBra (psiDiag n k hkn) (psiDiag n k hkn) +
        ∑ l : Fin n,
          if k ≤ l.1 then ketBra (tailVecGe n k hk l) (tailVecGe n k hk l) else 0) := by
  rfl

/-- Positivity of the $0 < k \le n$ Lovász witness `thetaWitnessGe`. -/
theorem thetaWitnessGe_nonneg (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    0 ≤ thetaWitnessGe n k hk hkn := by
  rw [thetaWitnessGe_def]
  refine natCast_smul_nonneg k (add_nonneg (ketBra_self_nonneg _) ?_)
  exact Finset.sum_nonneg fun l _ ↦ by
    split_ifs
    · exact ketBra_self_nonneg _
    · exact le_rfl

/-- Right partial trace of `thetaWitnessGe` equals $k \mathds{1}_n$. -/
theorem partialTraceRight_thetaWitnessGe (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    partialTraceRight n k (thetaWitnessGe n k hk hkn) = (k : ℂ) • (1 : Cn n →L[ℂ] Cn n) := by
  rw [thetaWitnessGe_def, partialTraceRight_smul, partialTraceRight_add,
    partialTraceRight_ketBra_psiDiag, partialTraceRight_sum]
  have htail (l : Fin n) :
      partialTraceRight n k
          (if k ≤ l.1 then ketBra (tailVecGe n k hk l) (tailVecGe n k hk l) else 0) =
        if k ≤ l.1 then ketBra (stdCn n l) (stdCn n l) else 0 := by
    split_ifs with hl
    · simp [tailVecGe]
    · simp
  simp_rw [htail]
  have hsplit : (∑ i : Fin k, ketBra (stdCn n ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩)
        (stdCn n ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩)) =
      ∑ l : Fin n, if l.1 < k then ketBra (stdCn n l) (stdCn n l) else 0 := by
    let emb : Fin k → Fin n := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    rw [← Finset.sum_image (f := fun l : Fin n ↦ ketBra (stdCn n l) (stdCn n l))
      (fun _ _ _ _ h ↦ hemb h)]
    have himg : Finset.image emb Finset.univ = Finset.univ.filter (fun l : Fin n ↦ l.1 < k) := by
      ext l
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hl ↦ ⟨⟨l.1, hl⟩, rfl⟩⟩
    rw [himg, Finset.sum_filter]
  rw [hsplit, ← Finset.sum_add_distrib]
  have hcomb (l : Fin n) :
      (if l.1 < k then ketBra (stdCn n l) (stdCn n l) else 0) +
          (if k ≤ l.1 then ketBra (stdCn n l) (stdCn n l) else 0) =
        ketBra (stdCn n l) (stdCn n l) := by
    by_cases hl : l.1 < k
    · have hnle : ¬ k ≤ l.1 := by omega
      simp [hl, hnle]
    · have hle : k ≤ l.1 := by omega
      simp [hl, hle]
  simp_rw [hcomb, sum_ketBra_orthonormalBasis]
  rfl

/-- Feasibility of `thetaWitnessGe - 1` in $S^\perp$. -/
theorem thetaWitnessGe_sub_one_mem_hsOrthogonal (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    thetaWitnessGe n k hk hkn - 1 ∈ hsOrthogonal (partialTraceSystem n k).carrier :=
  (sub_one_mem_hsOrthogonal_iff _).mpr (partialTraceRight_thetaWitnessGe n k hk hkn)

/-- Operator norm of `thetaWitnessGe` equals $k^2$. -/
theorem norm_thetaWitnessGe (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ‖thetaWitnessGe n k hk hkn‖ = (k : ℝ) ^ 2 := by
  apply le_antisymm
  · have hpt : ‖partialTraceRight n k (thetaWitnessGe n k hk hkn)‖ ≤ (k : ℝ) := by
      rw [partialTraceRight_thetaWitnessGe, norm_smul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Nat.cast_nonneg k)).trans_eq
        (mul_one _)
    calc ‖thetaWitnessGe n k hk hkn‖
        ≤ (k : ℝ) * ‖partialTraceRight n k (thetaWitnessGe n k hk hkn)‖ :=
          norm_le_card_mul_norm_partialTraceRight n k (thetaWitnessGe_nonneg n k hk hkn)
      _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg k)
      _ = (k : ℝ) ^ 2 := (sq (k : ℝ)).symm
  · have horth (l : Fin n) (hl : k ≤ l.1) : ⟪tailVecGe n k hk l, psiDiag n k hkn⟫_ℂ = 0 := by
      simp only [tailVecGe, psiDiag_def, inner_sum, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp (stdCn n).orthonormal]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : l ≠ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ := by
        intro h
        have hi := congrArg Fin.val h
        dsimp only at hi
        omega
      simp [hne]
    have hact : thetaWitnessGe n k hk hkn (psiDiag n k hkn) =
        ((k : ℂ) * (k : ℂ)) • psiDiag n k hkn := by
      rw [thetaWitnessGe_def, smul_apply, add_apply, ketBra_apply, sum_apply]
      have htail0 : (∑ l : Fin n, (if k ≤ l.1 then ketBra (tailVecGe n k hk l)
          (tailVecGe n k hk l) else 0) (psiDiag n k hkn)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        split_ifs with hl
        · rw [ketBra_apply, horth l hl, zero_smul]
        · simp
      have hdiag : ⟪psiDiag n k hkn, psiDiag n k hkn⟫_ℂ = (k : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        calc ((‖psiDiag n k hkn‖ : ℂ) ^ 2)
            = ((‖psiDiag n k hkn‖ ^ 2 : ℝ) : ℂ) := by norm_cast
          _ = ((k : ℝ) : ℂ) := by rw [norm_sq_psiDiag]
          _ = (k : ℂ) := by simp
      rw [htail0, add_zero, hdiag, smul_smul]
    have hnorm_pos : 0 < ‖psiDiag n k hkn‖ := by
      have hsq : ‖psiDiag n k hkn‖ ^ 2 = (k : ℝ) := norm_sq_psiDiag n k hkn
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      nlinarith [norm_nonneg (psiDiag n k hkn)]
    refine le_of_mul_le_mul_right ?_ hnorm_pos
    calc (k : ℝ) ^ 2 * ‖psiDiag n k hkn‖
        = ‖((k : ℂ) * (k : ℂ)) • psiDiag n k hkn‖ := by
          rw [norm_smul, norm_mul, Complex.norm_natCast]; ring
      _ = ‖thetaWitnessGe n k hk hkn (psiDiag n k hkn)‖ := by rw [hact]
      _ ≤ ‖thetaWitnessGe n k hk hkn‖ * ‖psiDiag n k hkn‖ :=
          ContinuousLinearMap.le_opNorm _ _

/-- The diagonal vector $\sum_{i=1}^n e_i^n \otimes e_i^k \in \mathbb{C}^n \otimes \mathbb{C}^k$
when $n \le k$. -/
noncomputable def phiDiag (n k : ℕ) (hnk : n ≤ k) : Cn n ⊗[ℂ] Ck k :=
  ∑ i : Fin n, stdCn n i ⊗ₜ[ℂ] stdCk k ⟨i.1, Nat.lt_of_lt_of_le i.2 hnk⟩

/-- Definitional unfolding of `phiDiag`. -/
theorem phiDiag_def (n k : ℕ) (hnk : n ≤ k) :
    phiDiag n k hnk =
      ∑ i : Fin n, stdCn n i ⊗ₜ[ℂ] stdCk k ⟨i.1, Nat.lt_of_lt_of_le i.2 hnk⟩ := by
  rfl

/-- Squared norm of `phiDiag`: $\|\varphi_{\mathrm{diag}}\|^2 = n$. -/
theorem norm_sq_phiDiag (n k : ℕ) (hnk : n ≤ k) :
    ‖phiDiag n k hnk‖ ^ 2 = (n : ℝ) := by
  apply Complex.ofReal_injective
  rw [show ((‖phiDiag n k hnk‖ ^ 2 : ℝ) : ℂ) = ⟪phiDiag n k hnk, phiDiag n k hnk⟫_ℂ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast]
  simp only [phiDiag_def, sum_inner, inner_sum, TensorProduct.inner_tmul,
    orthonormal_iff_ite.mp (stdCn n).orthonormal,
    orthonormal_iff_ite.mp (stdCk k).orthonormal]
  trans ∑ _x : Fin n, (1 : ℂ)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hi; simp [hi]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp

/-- The optimal positive feasible operator $\mathds{1} + T$ for $n \le k$
(`main.tex:327`): $k \sum_{i,j=1}^n |e_i^n\rangle\langle e_j^n| \otimes
|e_i^k\rangle\langle e_j^k| = k |\varphi_{\mathrm{diag}}\rangle\langle\varphi_{\mathrm{diag}}|$. -/
noncomputable def thetaWitnessLe (n k : ℕ) (hnk : n ≤ k) :
    (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k) :=
  (k : ℂ) • ketBra (phiDiag n k hnk) (phiDiag n k hnk)

/-- Definitional unfolding of `thetaWitnessLe`. -/
theorem thetaWitnessLe_def (n k : ℕ) (hnk : n ≤ k) :
    thetaWitnessLe n k hnk = (k : ℂ) • ketBra (phiDiag n k hnk) (phiDiag n k hnk) := by
  rfl

/-- Positivity of the $n \le k$ Lovász witness `thetaWitnessLe`. -/
theorem thetaWitnessLe_nonneg (n k : ℕ) (hnk : n ≤ k) :
    0 ≤ thetaWitnessLe n k hnk :=
  natCast_smul_nonneg k (ketBra_self_nonneg _)

/-- Right partial trace of `thetaWitnessLe` equals $k \mathds{1}_n$. -/
theorem partialTraceRight_thetaWitnessLe (n k : ℕ) (hnk : n ≤ k) :
    partialTraceRight n k (thetaWitnessLe n k hnk) = (k : ℂ) • (1 : Cn n →L[ℂ] Cn n) := by
  rw [thetaWitnessLe_def, partialTraceRight_smul, phiDiag_def, ketBra_sum_left]
  simp_rw [ketBra_sum_right, partialTraceRight_sum, partialTraceRight_ketBra_tmul,
    orthonormal_iff_ite.mp (stdCk k).orthonormal]
  have hsum : (∑ x : Fin n, ∑ y : Fin n,
      (if (⟨y.1, Nat.lt_of_lt_of_le y.2 hnk⟩ : Fin k) =
          ⟨x.1, Nat.lt_of_lt_of_le x.2 hnk⟩ then (1 : ℂ) else 0) •
        ketBra (stdCn n x) (stdCn n y)) = (1 : Cn n →L[ℂ] Cn n) := by
    change _ = ContinuousLinearMap.id ℂ (Cn n)
    rw [← sum_ketBra_orthonormalBasis (stdCn n)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hne : (⟨y.1, Nat.lt_of_lt_of_le y.2 hnk⟩ : Fin k) ≠
          ⟨x.1, Nat.lt_of_lt_of_le x.2 hnk⟩ := by
        intro h; apply hy; exact Fin.ext (Fin.mk.inj h)
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum]

/-- Feasibility of `thetaWitnessLe - 1` in $S^\perp$. -/
theorem thetaWitnessLe_sub_one_mem_hsOrthogonal (n k : ℕ) (hnk : n ≤ k) :
    thetaWitnessLe n k hnk - 1 ∈ hsOrthogonal (partialTraceSystem n k).carrier :=
  (sub_one_mem_hsOrthogonal_iff _).mpr (partialTraceRight_thetaWitnessLe n k hnk)

/-- Operator norm of `thetaWitnessLe` equals $n k$. -/
theorem norm_thetaWitnessLe (n k : ℕ) (hnk : n ≤ k) :
    ‖thetaWitnessLe n k hnk‖ = (n : ℝ) * k := by
  rw [thetaWitnessLe_def, norm_smul, Complex.norm_natCast, norm_ketBra, ← sq,
    norm_sq_phiDiag n k hnk]
  ring

/-- **Theorem 2.4 (`thm:theta`, `main.tex:251–259`)**: for $S = B(\mathbb{C}^n) \otimes
\mathds{1}_k$,
$$\vartheta(S) = \begin{cases} k^2 & \text{if } k < n, \\ n k & \text{if } n \le k. \end{cases}$$ -/
theorem lovaszTheta_partialTraceSystem (n k : ℕ) :
    lovaszTheta (partialTraceSystem n k) = if k < n then (k : ℝ) ^ 2 else (n : ℝ) * k := by
  refine le_antisymm (lovaszTheta_partialTraceSystem_le n k) ?_
  split_ifs with h
  · by_cases hk : k = 0
    · subst hk; simp [lovaszTheta_nonneg]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hkn : k ≤ n := le_of_lt h
      have hle := le_lovaszTheta (thetaWitnessGe_sub_one_mem_hsOrthogonal n k hkpos hkn)
        (by simpa only [add_sub_cancel] using thetaWitnessGe_nonneg n k hkpos hkn)
      simpa only [add_sub_cancel, norm_thetaWitnessGe n k hkpos hkn] using hle
  · have hnk : n ≤ k := not_lt.mp h
    have hle := le_lovaszTheta (thetaWitnessLe_sub_one_mem_hsOrthogonal n k hnk)
      (by simpa only [add_sub_cancel] using thetaWitnessLe_nonneg n k hnk)
    simpa only [add_sub_cancel, norm_thetaWitnessLe n k hnk] using hle

end WitnessConstruction

/-! ### 3. Block-matrix identification and concrete $4 \times 3$, $3 \times 4$ examples -/

section MatrixExamples

/-- Entry $(j_1, i_1), (j_2, i_2)$ of an operator $X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$
under the block-matrix identification $B(\mathbb{C}^n \otimes \mathbb{C}^k) \cong
\mathsf{Mat}_k(\mathsf{Mat}_n(\mathbb{C}))$ from `main.tex:278–286` (outer block index in
$\mathrm{Fin}\,k$, inner index in $\mathrm{Fin}\,n$). -/
noncomputable def blockMatrixEntry {n k : ℕ}
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k))
    (p q : Fin k × Fin n) : ℂ :=
  cstarMatrixEquivOfBasis (tensorBasis n k) X (p.2, p.1) (q.2, q.1)

/-- Definitional unfolding of `blockMatrixEntry`. -/
theorem blockMatrixEntry_def {n k : ℕ}
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) (p q : Fin k × Fin n) :
    blockMatrixEntry X p q =
      cstarMatrixEquivOfBasis (tensorBasis n k) X (p.2, p.1) (q.2, q.1) := by
  rfl

/-- Inner-product evaluation formula for `blockMatrixEntry`. -/
theorem blockMatrixEntry_eq_inner {n k : ℕ}
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) (p q : Fin k × Fin n) :
    blockMatrixEntry X p q =
      ⟪stdCn n p.2 ⊗ₜ[ℂ] stdCk k p.1, X (stdCn n q.2 ⊗ₜ[ℂ] stdCk k q.1)⟫_ℂ := by
  rw [blockMatrixEntry_def, cstarMatrixEquivOfBasis_apply_entry, tensorBasis_apply,
    tensorBasis_apply]

/-- Block-matrix formula (`main.tex:280–286`): the $(j_1, j_2)$ block of $A \otimes B$ equals
$b_{j_1, j_2} A$. -/
theorem blockMatrixEntry_mapL {n k : ℕ} (A : Cn n →L[ℂ] Cn n) (B : Ck k →L[ℂ] Ck k)
    (j₁ j₂ : Fin k) (i₁ i₂ : Fin n) :
    blockMatrixEntry (TensorProduct.mapL A B) (j₁, i₁) (j₂, i₂) =
      ⟪stdCk k j₁, B (stdCk k j₂)⟫_ℂ * ⟪stdCn n i₁, A (stdCn n i₂)⟫_ℂ := by
  rw [blockMatrixEntry_eq_inner, TensorProduct.mapL_tmul, TensorProduct.inner_tmul, mul_comm]

/-- Entry formula for the $n \ge k$ witness `thetaWitnessGe` (`main.tex:276`). -/
theorem blockMatrixEntry_thetaWitnessGe (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (j₁ j₂ : Fin k) (i₁ i₂ : Fin n) :
    blockMatrixEntry (thetaWitnessGe n k hk hkn) (j₁, i₁) (j₂, i₂) =
      if (i₁.1 = j₁.1 ∧ i₂.1 = j₂.1) ∨
          (k ≤ i₁.1 ∧ i₁ = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1) then
        (k : ℂ)
      else 0 := by
  rw [blockMatrixEntry_eq_inner]
  dsimp only
  rw [thetaWitnessGe_def, smul_apply, add_apply, sum_apply,
    inner_smul_right, inner_add_right, inner_sum, ketBra_apply]
  have hdiag (j : Fin k) (i : Fin n) :
      ⟪psiDiag n k hkn, stdCn n i ⊗ₜ[ℂ] stdCk k j⟫_ℂ = if i.1 = j.1 then 1 else 0 := by
    simp only [psiDiag_def, sum_inner, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp (stdCn n).orthonormal,
      orthonormal_iff_ite.mp (stdCk k).orthonormal]
    rw [Finset.sum_eq_single j]
    · simp [Fin.ext_iff, eq_comm]
    · intro a _ ha; simp [ha]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdiagL (j : Fin k) (i : Fin n) :
      ⟪stdCn n i ⊗ₜ[ℂ] stdCk k j, psiDiag n k hkn⟫_ℂ = if i.1 = j.1 then 1 else 0 := by
    rw [← inner_conj_symm, hdiag j i]
    split_ifs <;> simp
  have hpsi : ⟪stdCn n i₁ ⊗ₜ[ℂ] stdCk k j₁,
      ⟪psiDiag n k hkn, stdCn n i₂ ⊗ₜ[ℂ] stdCk k j₂⟫_ℂ • psiDiag n k hkn⟫_ℂ =
      if i₁.1 = j₁.1 ∧ i₂.1 = j₂.1 then 1 else 0 := by
    rw [inner_smul_right, hdiagL j₁ i₁, hdiag j₂ i₂]
    by_cases h1 : i₁.1 = j₁.1 <;> by_cases h2 : i₂.1 = j₂.1 <;> simp [h1, h2]
  have htail_term (l : Fin n) :
      ⟪stdCn n i₁ ⊗ₜ[ℂ] stdCk k j₁,
        (if k ≤ l.1 then ketBra (tailVecGe n k hk l) (tailVecGe n k hk l) else 0)
          (stdCn n i₂ ⊗ₜ[ℂ] stdCk k j₂)⟫_ℂ =
        if k ≤ l.1 ∧ l = i₁ ∧ l = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1 then 1 else 0 := by
    by_cases hl : k ≤ l.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      simp only [ketBra_apply, inner_smul_right, tailVecGe, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp (stdCn n).orthonormal,
        orthonormal_iff_ite.mp (stdCk k).orthonormal]
      have h1 : (if i₁ = l then (1 : ℂ) else 0) = if l = i₁ then 1 else 0 := by
        simp only [eq_comm]
      have h2 : (if j₁ = ⟨k - 1, Nat.sub_lt hk one_pos⟩ then (1 : ℂ) else 0) =
          if j₁.1 = k - 1 then 1 else 0 := by
        simp only [Fin.ext_iff]
      have h3 : (if (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k) = j₂ then (1 : ℂ) else 0) =
          if j₂.1 = k - 1 then 1 else 0 := by
        simp only [Fin.ext_iff, eq_comm]
      rw [h1, h2, h3]
      let hrw := fun {P : Prop} [Decidable P] (hP : P) ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd hP h : (if P then (1 : ℂ) else 0) = 1)
      let hrwn := fun {P : Prop} [Decidable P] (hP : ¬ P) ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h hP : (if P then (1 : ℂ) else 0) = 0)
      by_cases ha : l = i₁
      · rw [hrw (P := l = i₁) ha]
        by_cases hb : l = i₂
        · rw [hrw (P := l = i₂) hb]
          by_cases hc : j₁.1 = k - 1
          · rw [hrw (P := j₁.1 = k - 1) hc]
            by_cases hd : j₂.1 = k - 1
            · rw [hrw (P := j₂.1 = k - 1) hd,
                hrw (P := k ≤ l.1 ∧ l = i₁ ∧ l = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1)
                  ⟨hl, ha, hb, hc, hd⟩]; norm_num
            · rw [hrwn (P := j₂.1 = k - 1) hd,
                hrwn (P := k ≤ l.1 ∧ l = i₁ ∧ l = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1)
                  fun h ↦ hd h.2.2.2.2]; norm_num
          · rw [hrwn (P := j₁.1 = k - 1) hc,
              hrwn (P := k ≤ l.1 ∧ l = i₁ ∧ l = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1)
                fun h ↦ hc h.2.2.2.1]; norm_num
        · rw [hrwn (P := l = i₂) hb,
            hrwn (P := k ≤ l.1 ∧ l = i₁ ∧ l = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1)
              fun h ↦ hb h.2.2.1]; norm_num
      · rw [hrwn (P := l = i₁) ha,
          hrwn (P := k ≤ l.1 ∧ l = i₁ ∧ l = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1)
            fun h ↦ ha h.2.1]; norm_num
    · simp [hl]
  have htail : (∑ l : Fin n, ⟪stdCn n i₁ ⊗ₜ[ℂ] stdCk k j₁,
      (if k ≤ l.1 then ketBra (tailVecGe n k hk l) (tailVecGe n k hk l) else 0)
        (stdCn n i₂ ⊗ₜ[ℂ] stdCk k j₂)⟫_ℂ) =
      if k ≤ i₁.1 ∧ i₁ = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1 then 1 else 0 := by
    simp_rw [htail_term]
    by_cases hi1 : k ≤ i₁.1
    · rw [Finset.sum_eq_single i₁]
      · simp [hi1]
      · intro l _ hli; simp [hli]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · rw [Finset.sum_eq_zero (fun l _ ↦ by simp [show ¬(k ≤ l.1 ∧ l = i₁ ∧ l = i₂ ∧
          j₁.1 = k - 1 ∧ j₂.1 = k - 1) from fun h ↦ hi1 (h.2.1 ▸ h.1)])]
      simp [hi1]
  rw [hpsi, htail]
  have hj1_lt : j₁.1 < k := j₁.isLt
  have hsum : (if i₁.1 = j₁.1 ∧ i₂.1 = j₂.1 then (1 : ℂ) else 0) +
      (if k ≤ i₁.1 ∧ i₁ = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1 then 1 else 0) =
      if (i₁.1 = j₁.1 ∧ i₂.1 = j₂.1) ∨
        (k ≤ i₁.1 ∧ i₁ = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1) then 1 else 0 := by
    by_cases hA : i₁.1 = j₁.1 ∧ i₂.1 = j₂.1 <;>
      by_cases hB : k ≤ i₁.1 ∧ i₁ = i₂ ∧ j₁.1 = k - 1 ∧ j₂.1 = k - 1
    · exfalso; omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hA h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hB,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hA) h, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA,
        ite_eq_left_iff.mpr fun h ↦ absurd hB h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hB) h, zero_add]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA,
        ite_eq_right_iff.mpr fun h ↦ absurd h hB,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hA, hB⟩), add_zero]
  rw [hsum]
  split_ifs <;> simp

/-- Concrete $4 \times 3$ matrix verification matching the $12 \times 12$ block matrix displayed at
`main.tex:290–305`. -/
theorem blockMatrixEntry_thetaWitnessGe_four_three (j₁ j₂ : Fin 3) (i₁ i₂ : Fin 4) :
    blockMatrixEntry (thetaWitnessGe 4 3 (by omega) (by decide)) (j₁, i₁) (j₂, i₂) =
      if (i₁.1 = j₁.1 ∧ i₂.1 = j₂.1) ∨
          (i₁ = ⟨3, by omega⟩ ∧ i₂ = ⟨3, by omega⟩ ∧
            j₁ = ⟨2, by omega⟩ ∧ j₂ = ⟨2, by omega⟩) then
        (3 : ℂ)
      else 0 := by
  rw [blockMatrixEntry_thetaWitnessGe 4 3 (by omega) (by decide)]
  have hi1 : i₁.1 < 4 := i₁.isLt
  have hi2 : i₂.1 < 4 := i₂.isLt
  have hj1 : j₁.1 < 3 := j₁.isLt
  have hj2 : j₂.1 < 3 := j₂.isLt
  congr 1; apply propext; constructor
  · rintro (h | ⟨h1, rfl, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega),
        Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  · rintro (h | ⟨rfl, rfl, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by decide, rfl, rfl, rfl⟩

/-- Entry formula for the $n \le k$ witness `thetaWitnessLe` (`main.tex:327`). -/
theorem blockMatrixEntry_thetaWitnessLe (n k : ℕ) (hnk : n ≤ k)
    (j₁ j₂ : Fin k) (i₁ i₂ : Fin n) :
    blockMatrixEntry (thetaWitnessLe n k hnk) (j₁, i₁) (j₂, i₂) =
      if i₁.1 = j₁.1 ∧ i₂.1 = j₂.1 then (k : ℂ) else 0 := by
  rw [blockMatrixEntry_eq_inner]
  dsimp only
  rw [thetaWitnessLe_def, smul_apply, inner_smul_right, ketBra_apply, inner_smul_right]
  have hdiag (j : Fin k) (i : Fin n) :
      ⟪phiDiag n k hnk, stdCn n i ⊗ₜ[ℂ] stdCk k j⟫_ℂ = if i.1 = j.1 then 1 else 0 := by
    simp only [phiDiag_def, sum_inner, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp (stdCn n).orthonormal,
      orthonormal_iff_ite.mp (stdCk k).orthonormal]
    rw [Finset.sum_eq_single i]
    · simp [Fin.ext_iff]
    · intro a _ ha; simp [ha]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdiagL (j : Fin k) (i : Fin n) :
      ⟪stdCn n i ⊗ₜ[ℂ] stdCk k j, phiDiag n k hnk⟫_ℂ = if i.1 = j.1 then 1 else 0 := by
    rw [← inner_conj_symm, hdiag j i]
    split_ifs <;> simp
  rw [hdiagL j₁ i₁, hdiag j₂ i₂]
  by_cases h1 : i₁.1 = j₁.1 <;> by_cases h2 : i₂.1 = j₂.1 <;> simp [h1, h2]

/-- Concrete $3 \times 4$ matrix verification matching the $12 \times 12$ block matrix displayed at
`main.tex:331–347`. -/
theorem blockMatrixEntry_thetaWitnessLe_three_four (j₁ j₂ : Fin 4) (i₁ i₂ : Fin 3) :
    blockMatrixEntry (thetaWitnessLe 3 4 (by decide)) (j₁, i₁) (j₂, i₂) =
      if i₁.1 = j₁.1 ∧ i₂.1 = j₂.1 then (4 : ℂ) else 0 :=
  blockMatrixEntry_thetaWitnessLe 3 4 (by decide) j₁ j₂ i₁ i₂

end MatrixExamples

/-! ### 4. Corollary 2.5: Quantum Lovász $\tilde{\vartheta}(S) = k^2$ (`main.tex:368-386`) -/

section CorollaryQuantumLovasz

/-- Canonical linear isometric equivalence
$\mathbb{C}^m \otimes (\mathbb{C}^n \otimes \mathbb{C}^k) \simeq
\mathbb{C}^{m n} \otimes \mathbb{C}^k$. -/
noncomputable def ampPartialTraceEquiv (m n k : ℕ) :
    (Cn m ⊗[ℂ] (Cn n ⊗[ℂ] Ck k)) ≃ₗᵢ[ℂ] (Cn (m * n) ⊗[ℂ] Ck k) :=
  (TensorProduct.assocIsometry ℂ (Cn m) (Cn n) (Ck k)).symm.trans
    (TensorProduct.congrIsometry (cnTensorEquiv m n) (LinearIsometryEquiv.refl ℂ (Ck k)))

/-- Definitional unfolding of `ampPartialTraceEquiv`. -/
theorem ampPartialTraceEquiv_def (m n k : ℕ) :
    ampPartialTraceEquiv m n k =
      (TensorProduct.assocIsometry ℂ (Cn m) (Cn n) (Ck k)).symm.trans
        (TensorProduct.congrIsometry (cnTensorEquiv m n)
          (LinearIsometryEquiv.refl ℂ (Ck k))) := by
  rfl

@[simp]
theorem ampPartialTraceEquiv_tmul (m n k : ℕ) (u : Cn m) (v : Cn n) (w : Ck k) :
    ampPartialTraceEquiv m n k (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
      cnTensorEquiv m n (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w := by
  simp [ampPartialTraceEquiv_def]

private theorem conjStarAlgEquiv_ampPartialTraceEquiv_mapL (m n k : ℕ)
    (A : Cn m →L[ℂ] Cn m) (B : Cn n →L[ℂ] Cn n) (C : Ck k →L[ℂ] Ck k) :
    (ampPartialTraceEquiv m n k).conjStarAlgEquiv
        (TensorProduct.mapL A (TensorProduct.mapL B C)) =
      TensorProduct.mapL ((cnTensorEquiv m n).conjStarAlgEquiv (TensorProduct.mapL A B)) C := by
  have hagree : ∀ x,
      ampPartialTraceEquiv m n k (TensorProduct.mapL A (TensorProduct.mapL B C) x) =
        TensorProduct.mapL ((cnTensorEquiv m n).conjStarAlgEquiv (TensorProduct.mapL A B)) C
          (ampPartialTraceEquiv m n k x) := by
    intro x
    refine TensorProduct.inductionOn x (fun u vw ↦ ?_)
      (fun a b ha hb ↦ by simp only [map_add]; rw [ha, hb])
    refine TensorProduct.inductionOn vw (fun v w ↦ ?_)
      (fun a b ha hb ↦ by simp only [TensorProduct.tmul_add, map_add]; rw [ha, hb])
    simp only [TensorProduct.mapL_tmul, ampPartialTraceEquiv_tmul,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  apply ContinuousLinearMap.ext; intro y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hagree ((ampPartialTraceEquiv m n k).symm y), LinearIsometryEquiv.apply_symm_apply]

private theorem hilbertSchmidtInner_conjStarAlgEquiv' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A B : H₁ →L[ℂ] H₁) :
    hilbertSchmidtInner (U.conjStarAlgEquiv A) (U.conjStarAlgEquiv B) =
      hilbertSchmidtInner A B := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, ← map_star, ← map_mul]
  exact opTrace_conj_linearIsometryEquiv U (star A * B)

private theorem hilbertSchmidtInner_conjStarAlgEquiv_left' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (Y : H₂ →L[ℂ] H₂) :
    hilbertSchmidtInner (U.conjStarAlgEquiv A) Y =
      hilbertSchmidtInner A (U.symm.conjStarAlgEquiv Y) := by
  have heq : U.conjStarAlgEquiv (U.symm.conjStarAlgEquiv Y) = Y := by ext y; simp
  conv_lhs => rw [← heq]
  exact hilbertSchmidtInner_conjStarAlgEquiv' U A (U.symm.conjStarAlgEquiv Y)

private theorem hilbertSchmidtInner_sum_left' {H₁ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    (s : Finset ι) (f : ι → H₁ →L[ℂ] H₁) (A : H₁ →L[ℂ] H₁) :
    hilbertSchmidtInner (∑ i ∈ s, f i) A = ∑ i ∈ s, hilbertSchmidtInner (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, hilbertSchmidtInner_add_left, ih]

private theorem exists_hilbertSchmidtInner_eq_linearMap' {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] ℂ) :
    ∃ Y : H₁ →L[ℂ] H₁, ∀ A : H₁ →L[ℂ] H₁, hilbertSchmidtInner Y A = φ A := by
  let b := stdOrthonormalBasis ℂ H₁
  refine ⟨∑ i, ∑ j, star (φ (ketBra (b i) (b j))) • ketBra (b i) (b j), fun A ↦ ?_⟩
  have hL : hilbertSchmidtInner (∑ i, ∑ j, star (φ (ketBra (b i) (b j))) •
      ketBra (b i) (b j)) A = ∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ * φ (ketBra (b i) (b j)) := by
    simp only [hilbertSchmidtInner_sum_left', hilbertSchmidtInner_smul_left, star_star,
      hilbertSchmidtInner_ketBra_left]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hL]
  conv_rhs => rw [eq_sum_ketBra_orthonormalBasis b b A]
  simp [map_sum, map_smul, smul_eq_mul]

private theorem hsOrthogonal_hsOrthogonal' {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    (M : Submodule ℂ (H₁ →L[ℂ] H₁)) :
    hsOrthogonal (hsOrthogonal M) = M := by
  apply le_antisymm
  · intro X hX
    by_contra hXM
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hXM inferInstance
    obtain ⟨Y, hY⟩ := exists_hilbertSchmidtInner_eq_linearMap' φ
    have hY_orth : Y ∈ hsOrthogonal M := by
      rw [mem_hsOrthogonal_iff]; intro A hA
      have hmem : φ A ∈ Submodule.map φ M := Submodule.mem_map_of_mem hA
      rw [hφ_ker, Submodule.mem_bot] at hmem
      rw [← hilbertSchmidtInner_conj_symm, hY A, hmem, star_zero]
    have hYX := mem_hsOrthogonal_iff.mp hX Y hY_orth
    rw [hY X] at hYX; exact hφ_ne hYX
  · intro X hX
    rw [mem_hsOrthogonal_iff]; intro Y hY
    rw [← hilbertSchmidtInner_conj_symm, mem_hsOrthogonal_iff.mp hY X hX, star_zero]

private theorem eq_of_hsOrthogonal_eq' {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    {S₁ S₂ : OperatorSubsystem (H₁ →L[ℂ] H₁)}
    (h : hsOrthogonal S₁.carrier = hsOrthogonal S₂.carrier) : S₁ = S₂ := by
  have hc : S₁.carrier = S₂.carrier := by
    rw [← hsOrthogonal_hsOrthogonal' S₁.carrier, h, hsOrthogonal_hsOrthogonal' S₂.carrier]
  exact OperatorSubsystem.ext fun X ↦ by
    rw [← OperatorSubsystem.mem_carrier, hc, OperatorSubsystem.mem_carrier]

private theorem mapL_sum_left' {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (s : Finset ι) (f : ι → H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    TensorProduct.mapL (∑ i ∈ s, f i) B = ∑ i ∈ s, TensorProduct.mapL (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

/-- Identification (`main.tex:375`): $B(\mathbb{C}^m) \otimes S_{n,k} \cong S_{mn,k}$. -/
theorem mapOperatorSubsystem_strongProduct_top_partialTraceSystem (m n k : ℕ) :
    mapOperatorSubsystem (ampPartialTraceEquiv m n k)
        (strongProduct (⊤ : OperatorSubsystem (Cn m →L[ℂ] Cn m)) (partialTraceSystem n k)) =
      partialTraceSystem (m * n) k := by
  refine eq_of_hsOrthogonal_eq' (Submodule.ext fun X ↦ ?_)
  rw [mem_hsOrthogonal_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq',
    mem_hsOrthogonal_strongProduct_iff, mem_hsOrthogonal_iff]
  constructor
  · intro h Y hY
    obtain ⟨C, rfl⟩ := (mem_partialTraceSystem_iff (m * n) k Y).mp hY
    have hAB (A : Cn m →L[ℂ] Cn m) (B : Cn n →L[ℂ] Cn n) :
        hilbertSchmidtInner
            (TensorProduct.mapL ((cnTensorEquiv m n).conjStarAlgEquiv (TensorProduct.mapL A B))
              (1 : Ck k →L[ℂ] Ck k)) X = 0 := by
      rw [← conjStarAlgEquiv_ampPartialTraceEquiv_mapL, hilbertSchmidtInner_conjStarAlgEquiv_left']
      exact h A (OperatorSubsystem.mem_top A) _ (mapL_one_mem_partialTraceSystem n k B)
    have hC : C = ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
        ⟪stdCn (m * n) (finProdFinEquiv p), C (stdCn (m * n) (finProdFinEquiv q))⟫_ℂ •
          ketBra (stdCn (m * n) (finProdFinEquiv p)) (stdCn (m * n) (finProdFinEquiv q)) := by
      conv_lhs => rw [eq_sum_ketBra_orthonormalBasis (stdCn (m * n)) (stdCn (m * n)) C]
      rw [← finProdFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← finProdFinEquiv.sum_comp]
    rw [hC, mapL_sum_left', hilbertSchmidtInner_sum_left']
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [mapL_sum_left', hilbertSchmidtInner_sum_left']
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [TensorProduct.mapL_smul_left, hilbertSchmidtInner_smul_left]
    have hkb : ketBra (stdCn (m * n) (finProdFinEquiv p))
          (stdCn (m * n) (finProdFinEquiv q)) =
        (cnTensorEquiv m n).conjStarAlgEquiv
          (TensorProduct.mapL (ketBra (stdCn m p.1) (stdCn m q.1))
            (ketBra (stdCn n p.2) (stdCn n q.2))) := by
      rw [mapL_ketBra, conjStarAlgEquiv_ketBra', cnTensorEquiv_tmul_stdCn,
        cnTensorEquiv_tmul_stdCn]
    rw [hkb, hAB, mul_zero]
  · intro h A _ Z hZ
    obtain ⟨B, rfl⟩ := (mem_partialTraceSystem_iff n k Z).mp hZ
    rw [← hilbertSchmidtInner_conjStarAlgEquiv_left', conjStarAlgEquiv_ampPartialTraceEquiv_mapL]
    exact h _ (mapL_one_mem_partialTraceSystem (m * n) k _)

/-- Exact Lovász value of the $m$-amplified partial trace system (`main.tex:378–384`):
$\vartheta(B(\mathbb{C}^m) \otimes S_{n,k}) = k^2$ if $k < m n$, and $m n k$ if $m n \le k$. -/
theorem lovaszTheta_strongProduct_top_partialTraceSystem (m n k : ℕ) :
    lovaszTheta (strongProduct (⊤ : OperatorSubsystem (Cn m →L[ℂ] Cn m))
        (partialTraceSystem n k)) =
      if k < m * n then (k : ℝ) ^ 2 else (m * n : ℝ) * k := by
  rw [← lovaszTheta_mapOperatorSubsystem (ampPartialTraceEquiv m n k),
    mapOperatorSubsystem_strongProduct_top_partialTraceSystem,
    lovaszTheta_partialTraceSystem]
  simp

/-- **Corollary 2.5 (`main.tex:368–386`)**: for all $n > 0$, the quantum Lovász function
of $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$ equals $k^2$. -/
theorem quantumLovaszTheta_partialTraceSystem {n k : ℕ} (hn : 0 < n) :
    quantumLovaszTheta (partialTraceSystem n k) = (k : ℝ) ^ 2 := by
  have hle (m : ℕ+) :
      lovaszTheta (strongProduct (⊤ : OperatorSubsystem (Cn m →L[ℂ] Cn m))
        (partialTraceSystem n k)) ≤ (k : ℝ) ^ 2 := by
    rw [lovaszTheta_strongProduct_top_partialTraceSystem]
    split_ifs with h
    · exact le_rfl
    · have hmn : (m * n : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp h
      calc (m * n : ℝ) * (k : ℝ) ≤ (k : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hmn (Nat.cast_nonneg k)
        _ = (k : ℝ) ^ 2 := (sq (k : ℝ)).symm
  refine le_antisymm (quantumLovaszTheta_le_of_forall _ hle) ?_
  have hbdd : BddAbove (Set.range fun m : ℕ+ ↦ lovaszTheta (strongProduct
      (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
      (partialTraceSystem n k))) :=
    ⟨(k : ℝ) ^ 2, by rintro _ ⟨m, rfl⟩; exact hle m⟩
  let m₀ : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hm₀ : k < (m₀ : ℕ) * n := by
    have h1 : k + 1 ≤ (k + 1) * n := Nat.le_mul_of_pos_right (k + 1) hn
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) h1
  have hval : lovaszTheta (strongProduct (⊤ : OperatorSubsystem (Cn m₀ →L[ℂ] Cn m₀))
      (partialTraceSystem n k)) = (k : ℝ) ^ 2 := by
    rw [lovaszTheta_strongProduct_top_partialTraceSystem, ite_eq_left_iff.mpr fun h ↦ absurd hm₀ h]
  rw [← hval]
  exact le_quantumLovaszTheta _ hbdd m₀

/-- Joint non-vacuity and concrete verification for $(n, k) = (4, 3)$ and $(3, 4)$:
all four invariants ($\alpha$, $C_0$, $\vartheta$, $\tilde{\vartheta}$) match Theorem 2.4 and
Corollary 2.5. -/
theorem witness_lovaszTheta_four_three_and_three_four :
    lovaszTheta (partialTraceSystem 4 3) = 9 ∧
      lovaszTheta (partialTraceSystem 3 4) = 12 ∧
      quantumLovaszTheta (partialTraceSystem 4 3) = 9 ∧
      quantumLovaszTheta (partialTraceSystem 3 4) = 16 := by
  have h43 : lovaszTheta (partialTraceSystem 4 3) = 9 := by
    rw [lovaszTheta_partialTraceSystem]; norm_num
  have h34 : lovaszTheta (partialTraceSystem 3 4) = 12 := by
    rw [lovaszTheta_partialTraceSystem]; norm_num
  have hq43 : quantumLovaszTheta (partialTraceSystem 4 3) = 9 := by
    rw [quantumLovaszTheta_partialTraceSystem (by omega)]; norm_num
  have hq34 : quantumLovaszTheta (partialTraceSystem 3 4) = 16 := by
    rw [quantumLovaszTheta_partialTraceSystem (by omega)]; norm_num
  exact ⟨h43, h34, hq43, hq34⟩

end CorollaryQuantumLovasz

end Papers.arxiv_2408_16858
