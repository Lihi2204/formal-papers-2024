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

public import Papers.arxiv_2408_16858.PartialTraceSystem
public import Papers.arxiv_2408_16858.QuantumGraphInvariants
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Independence Number and Zero-Error Capacity of the Partial Trace Quantum Graph

This module formalizes Sections 2.1 and 2.2 of Wojciech Paupa and Piotr M. Sołtan,
*Invariants of the quantum graph of the partial trace* (`arXiv:2408.16858v1`), under standard Lean
axioms:

1. **Ket-bra / Kraus inner product identity** (`hilbertSchmidtInner_ketBra_mapL_one_ketBra`) and
   Kraus Parseval identity (`sum_norm_sq_krausProj`).
2. **Proposition 2.1 (`prop:alphaS`)**: $\alpha(S) = k$ for $S = B(\mathbb{C}^n) \otimes
   \mathds{1}_k$ when $n > 0$ (`independenceNumber_partialTraceSystem`), together with both the
   general witness $e_0^n \otimes e_p^k$ and the diagonal witness $e_p^n \otimes e_p^k$ for
   $k \le n$.
3. **Strong products and strong powers of $S$**: isometric identifications
   $S_1 \otimes S_2 \cong B(\mathbb{C}^{n_1 n_2}) \otimes \mathds{1}_{k_1 k_2}$
   (`mapOperatorSubsystem_strongProduct_partialTraceSystem`) and
   $S^{\otimes m} \cong B(\mathbb{C}^{n^m}) \otimes \mathds{1}_{k^m}$
   (`mapOperatorSubsystem_strongPowerPos_partialTraceSystem`).
4. **Corollary 2.2**: $\alpha(S^{\otimes m}) = k^m$
   (`independenceNumber_strongPowerPos_partialTraceSystem`) and $C_0(S) = \log k$
   (`zeroErrorCapacity_partialTraceSystem`), together with a concrete $n = 4, k = 3$ witness check.

## Main declarations

- `Papers.arxiv_2408_16858.hilbertSchmidtInner_ketBra_mapL_one_ketBra`
- `Papers.arxiv_2408_16858.card_le_of_isIndependentSet_partialTraceSystem`
- `Papers.arxiv_2408_16858.exists_isIndependentSet_not_pairwise_orthogonal_krausProj`
- `Papers.arxiv_2408_16858.isIndependentSet_partialTraceSystem_zero_witness`
- `Papers.arxiv_2408_16858.isIndependentSet_partialTraceSystem_diag_witness`
- `Papers.arxiv_2408_16858.exists_isIndependentSet_partialTraceSystem`
- `Papers.arxiv_2408_16858.independenceNumber_partialTraceSystem`
- `Papers.arxiv_2408_16858.cnTensorEquiv`
- `Papers.arxiv_2408_16858.partialTraceTensorEquiv`
- `Papers.arxiv_2408_16858.mapOperatorSubsystem_strongProduct_partialTraceSystem`
- `Papers.arxiv_2408_16858.iterTensorPartialTraceEquiv`
- `Papers.arxiv_2408_16858.mapOperatorSubsystem_strongPowerPos_partialTraceSystem`
- `Papers.arxiv_2408_16858.independenceNumber_strongPowerPos_partialTraceSystem`
- `Papers.arxiv_2408_16858.zeroErrorCapacity_partialTraceSystem`
- `Papers.arxiv_2408_16858.witness_partialTraceSystem_four_three`

## Source correspondence

- `main.tex`, lines 183–231 (Proposition `\ref{prop:alphaS}`,
  Section 2.1, and Corollary, Section 2.2).

## Formalization Notes

In `main.tex`:
- Line 193 prints `P_n \xi` in place of `P_n \psi`.
- Line 206 asserts pairwise orthogonality of `{P_i \eta_p}_{p,i}` over both `p` and `i`, which
  only holds for distinct `p \neq q` (`exists_isIndependentSet_not_pairwise_orthogonal_krausProj`);
  choosing one `i(p)` per `p` with `P_{i(p)} \eta_p \neq 0` suffices for pairwise orthogonality in
  `\mathbb{C}^k` and `N \le k`.
- Lines 211–216 place `e_p^k` in the `p`-th block (`e_p^n \otimes e_p^k`), which requires `k \le n`,
  whereas `e_0^n \otimes e_p^k` yields an independent set of size `k` for all `n > 0`.
-/

public section

namespace Papers.arxiv_2408_16858

open scoped InnerProductSpace TensorProduct Topology

/-! ### 1. Kraus projection inner products and Parseval identity -/

section KrausInnerProducts

/-- Ket-bra / Kraus projection inner product identity (`main.tex:198–203`):
$\mathrm{Tr}\bigl(|\xi\rangle\langle\eta|^* (|e_i^n\rangle\langle e_j^n| \otimes \mathds{1}_k)\bigr)
= \langle P_i \xi \mid P_j \eta \rangle$. -/
theorem hilbertSchmidtInner_ketBra_mapL_one_ketBra (n k : ℕ)
    (ξ η : Cn n ⊗[ℂ] Ck k) (i j : Fin n) :
    hilbertSchmidtInner (ketBra ξ η)
        (TensorProduct.mapL (ketBra (stdCn n i) (stdCn n j)) 1) =
      ⟪krausProj n k i ξ, krausProj n k j η⟫_ℂ := by
  rw [hilbertSchmidtInner_def, star_ketBra, ← adjoint_krausProj_comp n k i j]
  change opTrace (ketBra η ξ ∘L ((krausProj n k i).adjoint ∘L krausProj n k j)) = _
  rw [← ContinuousLinearMap.comp_assoc, opTrace_comp_comm, ketBra_comp,
    ContinuousLinearMap.adjoint_adjoint, comp_ketBra, opTrace_ketBra]

/-- Parseval identity for the Kraus projections $P_i = \langle e_i^n | \otimes \mathds{1}_k$:
$\sum_{i=1}^n \|P_i \xi\|^2 = \|\xi\|^2$. -/
theorem sum_norm_sq_krausProj (n k : ℕ) (ξ : Cn n ⊗[ℂ] Ck k) :
    (∑ i : Fin n, ‖krausProj n k i ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
  have hC : (∑ i : Fin n, ((‖krausProj n k i ξ‖ ^ 2 : ℝ) : ℂ)) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hterm (i : Fin n) : ((‖krausProj n k i ξ‖ ^ 2 : ℝ) : ℂ) =
        ⟪ξ, ((krausProj n k i).adjoint ∘L krausProj n k i) ξ⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    simp_rw [hterm, ← inner_sum, ← sum_apply]
    rw [sum_adjoint_comp_krausProj, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact Complex.ofReal_injective (by simpa using hC)

/-- Every nonzero vector $\xi \in \mathbb{C}^n \otimes \mathbb{C}^k$ has a nonvanishing Kraus
block component $P_i \xi \neq 0$. -/
theorem exists_krausProj_ne_zero (n k : ℕ) {ξ : Cn n ⊗[ℂ] Ck k} (hξ : ξ ≠ 0) :
    ∃ i : Fin n, krausProj n k i ξ ≠ 0 := by
  by_contra h
  push Not at h
  have hsq := sum_norm_sq_krausProj n k ξ
  have hzero : (∑ i : Fin n, ‖krausProj n k i ξ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [h i]
  rw [hzero] at hsq
  have hn : ‖ξ‖ = 0 := sq_eq_zero_iff.mp hsq.symm
  exact hξ (norm_eq_zero.mp hn)

end KrausInnerProducts

/-! ### 2. Proposition 2.1: Independence number $\alpha(S) = k$ -/

section PropositionAlphaS

/-- For any independent set $\{\eta_1, \dots, \eta_N\}$ of $S = B(\mathbb{C}^n) \otimes
\mathds{1}_k$ and any $p \neq q$, the Kraus block vectors $P_i \eta_p$ and $P_j \eta_q$ are
orthogonal for all $i, j \in \mathrm{Fin}\,n$. -/
theorem krausProj_inner_eq_zero_of_isIndependentSet {n k N : ℕ}
    {η : Fin N → Cn n ⊗[ℂ] Ck k} (hη : IsIndependentSet (partialTraceSystem n k) η)
    {p q : Fin N} (hpq : p ≠ q) (i j : Fin n) :
    ⟪krausProj n k i (η p), krausProj n k j (η q)⟫_ℂ = 0 := by
  have horth := mem_hsOrthogonal_iff.mp (((isIndependentSet_iff _ _).mp hη).2 p q hpq)
    (TensorProduct.mapL (ketBra (stdCn n i) (stdCn n j)) 1)
    (mapL_one_mem_partialTraceSystem n k _)
  have hstar : hilbertSchmidtInner (ketBra (η p) (η q))
      (TensorProduct.mapL (ketBra (stdCn n i) (stdCn n j)) 1) = 0 := by
    rw [← hilbertSchmidtInner_conj_symm, horth, star_zero]
  rwa [hilbertSchmidtInner_ketBra_mapL_one_ketBra] at hstar

/-- Upper bound in Proposition 2.1 (`main.tex:204–208`): every independent set for
`partialTraceSystem n k` has cardinality $N \le k$. -/
theorem card_le_of_isIndependentSet_partialTraceSystem {n k N : ℕ}
    {η : Fin N → Cn n ⊗[ℂ] Ck k} (hη : IsIndependentSet (partialTraceSystem n k) η) :
    N ≤ k := by
  have hne : ∀ p : Fin N, ∃ i : Fin n, krausProj n k i (η p) ≠ 0 := fun p ↦
    exists_krausProj_ne_zero n k ((((isIndependentSet_iff _ _).mp hη).1).ne_zero p)
  choose i hi using hne
  let v : Fin N → Ck k := fun p ↦ krausProj n k (i p) (η p)
  have hv_orth : Pairwise fun p q : Fin N ↦ ⟪v p, v q⟫_ℂ = 0 := fun p q hpq ↦
    krausProj_inner_eq_zero_of_isIndependentSet hη hpq (i p) (i q)
  have hli : LinearIndependent ℂ v := linearIndependent_of_ne_zero_of_inner_eq_zero hi hv_orth
  have hcard := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using hcard

/-- Counterexample to the literal orthogonality overclaim at `main.tex:206`: for all $n \ge 2$ and
$k \ge 1$, the orthonormal family $\eta_p = \frac{1}{\sqrt{2}}(e_0^n + e_1^n) \otimes e_p^k$ is an
independent set of cardinality $k$ for $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$, yet for every
$p \in \mathrm{Fin}\,k$, $\langle P_0 \eta_p \mid P_1 \eta_p \rangle = \frac{1}{2} \neq 0$. -/
theorem exists_isIndependentSet_not_pairwise_orthogonal_krausProj
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∃ (η : Fin k → Cn n ⊗[ℂ] Ck k) (p : Fin k),
      IsIndependentSet (partialTraceSystem n k) η ∧
        ⟪krausProj n k ⟨0, by omega⟩ (η p), krausProj n k ⟨1, hn⟩ (η p)⟫_ℂ ≠ 0 := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let u : Cn n := c • (stdCn n ⟨0, by omega⟩ + stdCn n ⟨1, hn⟩)
  let η : Fin k → Cn n ⊗[ℂ] Ck k := fun p ↦ u ⊗ₜ[ℂ] stdCk k p
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  have h10 : (⟨1, hn⟩ : Fin n) ≠ ⟨0, by omega⟩ := h01.symm
  have hstd (a b : Fin n) : ⟪stdCn n a, stdCn n b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (stdCn n).orthonormal a b
  have hcc : c * c = (1 / 2 : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [c, Complex.ofReal_div, Complex.ofReal_one]
    calc (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (1 / ((Real.sqrt 2 : ℝ) : ℂ))
        = 1 / (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by ring
      _ = 1 / 2 := by rw [hsq]
  have hstar_c : (starRingEnd ℂ) c = c := Complex.conj_ofReal (1 / Real.sqrt 2)
  have hu0 : ⟪stdCn n ⟨0, by omega⟩, u⟫_ℂ = c := by
    simp only [u, inner_smul_right, inner_add_right, hstd, h01, ite_true, ite_false, add_zero,
      mul_one]
  have hu1 : ⟪stdCn n ⟨1, hn⟩, u⟫_ℂ = c := by
    simp only [u, inner_smul_right, inner_add_right, hstd, h10, ite_true, ite_false, zero_add,
      mul_one]
  have huu : ⟪u, u⟫_ℂ = 1 := by
    simp only [u, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hstd,
      h01, h10, ite_true, ite_false, add_zero, zero_add, hstar_c, mul_one]
    rw [← two_mul, ← mul_assoc, mul_comm c 2, mul_assoc, hcc]; norm_num
  refine ⟨η, ⟨0, hk⟩, ?_, ?_⟩
  · rw [isIndependentSet_iff, orthonormal_iff_ite]
    refine ⟨fun p q ↦ ?_, fun p q hpq ↦ ?_⟩
    · simp only [η, TensorProduct.inner_tmul, huu, one_mul,
        orthonormal_iff_ite.mp (stdCk k).orthonormal p q]
    · rw [mem_hsOrthogonal_partialTraceSystem_iff]
      simp only [η, partialTraceRight_ketBra_tmul,
        orthonormal_iff_ite.mp (stdCk k).orthonormal q p]
      rw [ite_eq_right_iff.mpr (fun (h : q = p) ↦ absurd h.symm hpq), zero_smul]
  · simp only [η, krausProj_tmul, hu0, hu1, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp (stdCk k).orthonormal, ite_true, mul_one, hstar_c, hcc]
    norm_num

/-- General independent-set witness of size $k$ for all $n > 0$:
$\eta_p = e_0^n \otimes e_p^k$. -/
theorem isIndependentSet_partialTraceSystem_zero_witness {n k : ℕ} (hn : 0 < n) :
    IsIndependentSet (partialTraceSystem n k)
      (fun p : Fin k ↦ stdCn n ⟨0, hn⟩ ⊗ₜ[ℂ] stdCk k p) := by
  rw [isIndependentSet_iff, orthonormal_iff_ite]
  refine ⟨fun p q ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [TensorProduct.inner_tmul, orthonormal_iff_ite.mp (stdCn n).orthonormal ⟨0, hn⟩ ⟨0, hn⟩,
      orthonormal_iff_ite.mp (stdCk k).orthonormal p q]
    simp
  · rw [mem_hsOrthogonal_partialTraceSystem_iff, partialTraceRight_ketBra_tmul,
      orthonormal_iff_ite.mp (stdCk k).orthonormal q p,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hpq), zero_smul]

/-- Diagonal independent-set witness of size $k$ from `main.tex:211–216` when $k \le n$:
$\eta_p = e_p^n \otimes e_p^k$. -/
theorem isIndependentSet_partialTraceSystem_diag_witness {n k : ℕ} (hkn : k ≤ n) :
    IsIndependentSet (partialTraceSystem n k)
      (fun p : Fin k ↦ stdCn n ⟨p.1, Nat.lt_of_lt_of_le p.2 hkn⟩ ⊗ₜ[ℂ] stdCk k p) := by
  rw [isIndependentSet_iff, orthonormal_iff_ite]
  refine ⟨fun p q ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [TensorProduct.inner_tmul, orthonormal_iff_ite.mp (stdCn n).orthonormal,
      orthonormal_iff_ite.mp (stdCk k).orthonormal]
    by_cases h : p = q
    · subst h; simp
    · have hne : (⟨p.1, Nat.lt_of_lt_of_le p.2 hkn⟩ : Fin n) ≠
          ⟨q.1, Nat.lt_of_lt_of_le q.2 hkn⟩ := by
        intro heq; apply h; exact Fin.ext (Fin.mk.inj heq)
      simp [h, hne]
  · rw [mem_hsOrthogonal_partialTraceSystem_iff, partialTraceRight_ketBra_tmul,
      orthonormal_iff_ite.mp (stdCk k).orthonormal q p,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hpq), zero_smul]

/-- Existence of an independent set of cardinality $k$ for `partialTraceSystem n k` whenever
$n > 0$. -/
theorem exists_isIndependentSet_partialTraceSystem {n k : ℕ} (hn : 0 < n) :
    ∃ η : Fin k → Cn n ⊗[ℂ] Ck k, IsIndependentSet (partialTraceSystem n k) η :=
  ⟨fun p : Fin k ↦ stdCn n ⟨0, hn⟩ ⊗ₜ[ℂ] stdCk k p,
    isIndependentSet_partialTraceSystem_zero_witness hn⟩

/-- **Proposition 2.1 (`prop:alphaS`, `main.tex:185–217`)**: for $n > 0$, the independence number
of the partial trace quantum graph $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$ equals $k$. -/
theorem independenceNumber_partialTraceSystem {n k : ℕ} (hn : 0 < n) :
    independenceNumber (partialTraceSystem n k) = k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨η, hη⟩ := (isGreatest_independenceNumber (partialTraceSystem n k)).1
    exact card_le_of_isIndependentSet_partialTraceSystem hη
  · obtain ⟨η, hη⟩ := exists_isIndependentSet_partialTraceSystem hn
    exact le_independenceNumber hη

end PropositionAlphaS

/-! ### 3. Tensor isometries and strong powers of `partialTraceSystem` -/

section TensorStrongPowers

private theorem conjStarAlgEquiv_symm_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (Y : H₂ →L[ℂ] H₂) :
    (U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap =
      U.symm.conjStarAlgEquiv Y := by
  ext x; simp

section ConjStarAlgEquivHelpers

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private theorem conjStarAlgEquiv_ketBra (U : H₁ ≃ₗᵢ[ℂ] H₂) (ξ η : H₁) :
    U.conjStarAlgEquiv (ketBra ξ η) = ketBra (U ξ) (U η) := by
  ext y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ketBra_apply, ketBra_apply,
    map_smul, U.inner_map_eq_flip]

private theorem conjStarAlgEquiv_symm_conjStarAlgEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv A) = A := by
  ext x; simp

private theorem conjStarAlgEquiv_zero (U : H₁ ≃ₗᵢ[ℂ] H₂) : U.conjStarAlgEquiv 0 = 0 := by
  ext x; simp

private theorem conjStarAlgEquiv_one (U : H₁ ≃ₗᵢ[ℂ] H₂) : U.conjStarAlgEquiv 1 = 1 := by
  ext x; simp

private theorem conjStarAlgEquiv_add (U : H₁ ≃ₗᵢ[ℂ] H₂) (A B : H₁ →L[ℂ] H₁) :
    U.conjStarAlgEquiv (A + B) = U.conjStarAlgEquiv A + U.conjStarAlgEquiv B := by
  ext x; simp

private theorem conjStarAlgEquiv_smul (U : H₁ ≃ₗᵢ[ℂ] H₂) (c : ℂ) (A : H₁ →L[ℂ] H₁) :
    U.conjStarAlgEquiv (c • A) = c • U.conjStarAlgEquiv A := by
  ext x; simp

end ConjStarAlgEquivHelpers

/-- Dimension-cast linear isometric equivalence $\mathbb{C}^a \simeq \mathbb{C}^b$ for
`h : a = b`. -/
noncomputable def cnCastEquiv {a b : ℕ} (h : a = b) : Cn a ≃ₗᵢ[ℂ] Cn b :=
  (stdCn a).equiv (stdCn b) (finCongr h)

/-- Definitional unfolding of `cnCastEquiv`. -/
theorem cnCastEquiv_def {a b : ℕ} (h : a = b) :
    cnCastEquiv h = (stdCn a).equiv (stdCn b) (finCongr h) := by
  rfl

private theorem mapOperatorSubsystem_congrIsometry_partialTraceSystem
    {n₁ k₁ n₂ k₂ : ℕ} (U : Cn n₁ ≃ₗᵢ[ℂ] Cn n₂) (V : Ck k₁ ≃ₗᵢ[ℂ] Ck k₂) :
    mapOperatorSubsystem (TensorProduct.congrIsometry U V) (partialTraceSystem n₁ k₁) =
      partialTraceSystem n₂ k₂ := by
  have hmap (A : Cn n₁ →L[ℂ] Cn n₁) :
      (TensorProduct.congrIsometry U V).conjStarAlgEquiv (TensorProduct.mapL A 1) =
        TensorProduct.mapL (U.conjStarAlgEquiv A) (1 : Ck k₂ →L[ℂ] Ck k₂) := by
    apply ContinuousLinearMap.ext; intro z
    refine TensorProduct.inductionOn z (fun x y ↦ ?_)
      (fun u v hu hv ↦ by simp [map_add, hu, hv])
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, TensorProduct.congrIsometry_symm,
      TensorProduct.congrIsometry_apply, TensorProduct.congrIsometry_apply,
      TensorProduct.congr_tmul, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
      TensorProduct.congr_tmul]
    simp
  ext Y
  rw [mem_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq,
    mem_partialTraceSystem_iff, mem_partialTraceSystem_iff]
  constructor
  · rintro ⟨A₁, hA₁⟩
    refine ⟨U.conjStarAlgEquiv A₁, ?_⟩
    have hY : (TensorProduct.congrIsometry U V).conjStarAlgEquiv
        ((TensorProduct.congrIsometry U V).symm.conjStarAlgEquiv Y) = Y :=
      conjStarAlgEquiv_symm_conjStarAlgEquiv (TensorProduct.congrIsometry U V).symm Y
    rw [← hmap A₁, hA₁, hY]
  · rintro ⟨A₂, rfl⟩
    refine ⟨U.symm.conjStarAlgEquiv A₂, ?_⟩
    have hA₂ : U.conjStarAlgEquiv (U.symm.conjStarAlgEquiv A₂) = A₂ :=
      conjStarAlgEquiv_symm_conjStarAlgEquiv U.symm A₂
    have hY := congrArg (TensorProduct.congrIsometry U V).symm.conjStarAlgEquiv
      (hmap (U.symm.conjStarAlgEquiv A₂))
    rw [hA₂, conjStarAlgEquiv_symm_conjStarAlgEquiv] at hY
    exact hY

/-- Canonical linear isometric equivalence $\mathbb{C}^{n_1} \otimes \mathbb{C}^{n_2} \simeq
\mathbb{C}^{n_1 n_2}$ induced by the product standard basis and `finProdFinEquiv`. -/
noncomputable def cnTensorEquiv (n₁ n₂ : ℕ) : (Cn n₁ ⊗[ℂ] Cn n₂) ≃ₗᵢ[ℂ] Cn (n₁ * n₂) :=
  ((stdCn n₁).tensorProduct (stdCn n₂)).equiv (stdCn (n₁ * n₂)) finProdFinEquiv

/-- Definitional unfolding of `cnTensorEquiv`. -/
theorem cnTensorEquiv_def (n₁ n₂ : ℕ) :
    cnTensorEquiv n₁ n₂ =
      ((stdCn n₁).tensorProduct (stdCn n₂)).equiv (stdCn (n₁ * n₂)) finProdFinEquiv := by
  rfl

@[simp]
theorem cnTensorEquiv_tmul_stdCn (n₁ n₂ : ℕ) (i₁ : Fin n₁) (i₂ : Fin n₂) :
    cnTensorEquiv n₁ n₂ (stdCn n₁ i₁ ⊗ₜ[ℂ] stdCn n₂ i₂) =
      stdCn (n₁ * n₂) (finProdFinEquiv (i₁, i₂)) := by
  rw [cnTensorEquiv_def, OrthonormalBasis.equiv_apply]
  have hvec : stdCn n₁ i₁ ⊗ₜ[ℂ] stdCn n₂ i₂ =
      ((stdCn n₁).tensorProduct (stdCn n₂)) (i₁, i₂) :=
    (OrthonormalBasis.tensorProduct_apply (stdCn n₁) (stdCn n₂) i₁ i₂).symm
  rw [hvec, OrthonormalBasis.repr_self, Finset.sum_eq_single (i₁, i₂)]
  · change (EuclideanSpace.single (i₁, i₂) (1 : ℂ)).ofLp (i₁, i₂) •
        stdCn (n₁ * n₂) (finProdFinEquiv (i₁, i₂)) =
      stdCn (n₁ * n₂) (finProdFinEquiv (i₁, i₂))
    rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
  · intro p _ hp
    change (EuclideanSpace.single (i₁, i₂) (1 : ℂ)).ofLp p •
        stdCn (n₁ * n₂) (finProdFinEquiv p) = 0
    rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hp), zero_smul]
  · intro h; exact absurd (Finset.mem_univ (i₁, i₂)) h

@[simp]
theorem cnTensorEquiv_symm_stdCn (n₁ n₂ : ℕ) (p : Fin (n₁ * n₂)) :
    (cnTensorEquiv n₁ n₂).symm (stdCn (n₁ * n₂) p) =
      stdCn n₁ (finProdFinEquiv.symm p).1 ⊗ₜ[ℂ] stdCn n₂ (finProdFinEquiv.symm p).2 := by
  apply (cnTensorEquiv n₁ n₂).injective
  rw [(cnTensorEquiv n₁ n₂).apply_symm_apply, cnTensorEquiv_tmul_stdCn, Prod.mk.eta,
    finProdFinEquiv.apply_symm_apply]

/-- Four-fold tensor swap linear isometric equivalence
$(H_1 \otimes H_2) \otimes (H_3 \otimes H_4) \simeq (H_1 \otimes H_3) \otimes (H_2 \otimes H_4)$. -/
noncomputable def tensorFourSwapIsometry (H₁ H₂ H₃ H₄ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄] :
    ((H₁ ⊗[ℂ] H₂) ⊗[ℂ] (H₃ ⊗[ℂ] H₄)) ≃ₗᵢ[ℂ] ((H₁ ⊗[ℂ] H₃) ⊗[ℂ] (H₂ ⊗[ℂ] H₄)) :=
  ((((TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] H₂) H₃ H₄).symm.trans
      ((TensorProduct.assocIsometry ℂ H₁ H₂ H₃).rTensor H₄)).trans
      (((TensorProduct.commIsometry ℂ H₂ H₃).lTensor H₁).rTensor H₄)).trans
      (((TensorProduct.assocIsometry ℂ H₁ H₃ H₂).symm).rTensor H₄)).trans
    (TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] H₃) H₂ H₄)

/-- Definitional unfolding of `tensorFourSwapIsometry`. -/
theorem tensorFourSwapIsometry_def (H₁ H₂ H₃ H₄ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄] :
    tensorFourSwapIsometry H₁ H₂ H₃ H₄ =
      ((((TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] H₂) H₃ H₄).symm.trans
          ((TensorProduct.assocIsometry ℂ H₁ H₂ H₃).rTensor H₄)).trans
          (((TensorProduct.commIsometry ℂ H₂ H₃).lTensor H₁).rTensor H₄)).trans
          (((TensorProduct.assocIsometry ℂ H₁ H₃ H₂).symm).rTensor H₄)).trans
        (TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] H₃) H₂ H₄) := by
  rfl

@[simp]
theorem tensorFourSwapIsometry_tmul {H₁ H₂ H₃ H₄ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄]
    (u₁ : H₁) (v₁ : H₂) (u₂ : H₃) (v₂ : H₄) :
    tensorFourSwapIsometry H₁ H₂ H₃ H₄ ((u₁ ⊗ₜ[ℂ] v₁) ⊗ₜ[ℂ] (u₂ ⊗ₜ[ℂ] v₂)) =
      (u₁ ⊗ₜ[ℂ] u₂) ⊗ₜ[ℂ] (v₁ ⊗ₜ[ℂ] v₂) := by
  simp [tensorFourSwapIsometry_def]

/-- Canonical linear isometric equivalence
$(\mathbb{C}^{n_1} \otimes \mathbb{C}^{k_1}) \otimes (\mathbb{C}^{n_2} \otimes \mathbb{C}^{k_2})
\simeq \mathbb{C}^{n_1 n_2} \otimes \mathbb{C}^{k_1 k_2}$. -/
noncomputable def partialTraceTensorEquiv (n₁ k₁ n₂ k₂ : ℕ) :
    ((Cn n₁ ⊗[ℂ] Ck k₁) ⊗[ℂ] (Cn n₂ ⊗[ℂ] Ck k₂)) ≃ₗᵢ[ℂ] (Cn (n₁ * n₂) ⊗[ℂ] Ck (k₁ * k₂)) :=
  (tensorFourSwapIsometry (Cn n₁) (Ck k₁) (Cn n₂) (Ck k₂)).trans
    (TensorProduct.congrIsometry (cnTensorEquiv n₁ n₂) (cnTensorEquiv k₁ k₂))

/-- Definitional unfolding of `partialTraceTensorEquiv`. -/
theorem partialTraceTensorEquiv_def (n₁ k₁ n₂ k₂ : ℕ) :
    partialTraceTensorEquiv n₁ k₁ n₂ k₂ =
      (tensorFourSwapIsometry (Cn n₁) (Ck k₁) (Cn n₂) (Ck k₂)).trans
        (TensorProduct.congrIsometry (cnTensorEquiv n₁ n₂) (cnTensorEquiv k₁ k₂)) := by
  rfl

@[simp]
theorem partialTraceTensorEquiv_tmul (n₁ k₁ n₂ k₂ : ℕ)
    (u₁ : Cn n₁) (v₁ : Ck k₁) (u₂ : Cn n₂) (v₂ : Ck k₂) :
    partialTraceTensorEquiv n₁ k₁ n₂ k₂ ((u₁ ⊗ₜ[ℂ] v₁) ⊗ₜ[ℂ] (u₂ ⊗ₜ[ℂ] v₂)) =
      cnTensorEquiv n₁ n₂ (u₁ ⊗ₜ[ℂ] u₂) ⊗ₜ[ℂ] cnTensorEquiv k₁ k₂ (v₁ ⊗ₜ[ℂ] v₂) := by
  rw [partialTraceTensorEquiv_def, LinearIsometryEquiv.trans_apply, tensorFourSwapIsometry_tmul,
    TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
  rfl

theorem conjStarAlgEquiv_partialTraceTensorEquiv_mapL (n₁ k₁ n₂ k₂ : ℕ)
    (A₁ : Cn n₁ →L[ℂ] Cn n₁) (B₁ : Ck k₁ →L[ℂ] Ck k₁)
    (A₂ : Cn n₂ →L[ℂ] Cn n₂) (B₂ : Ck k₂ →L[ℂ] Ck k₂) :
    (partialTraceTensorEquiv n₁ k₁ n₂ k₂).conjStarAlgEquiv
        (TensorProduct.mapL (TensorProduct.mapL A₁ B₁) (TensorProduct.mapL A₂ B₂)) =
      TensorProduct.mapL
        ((cnTensorEquiv n₁ n₂).conjStarAlgEquiv (TensorProduct.mapL A₁ A₂))
        ((cnTensorEquiv k₁ k₂).conjStarAlgEquiv (TensorProduct.mapL B₁ B₂)) := by
  have hagree : ∀ x,
      partialTraceTensorEquiv n₁ k₁ n₂ k₂
          (TensorProduct.mapL (TensorProduct.mapL A₁ B₁) (TensorProduct.mapL A₂ B₂) x) =
        TensorProduct.mapL
            ((cnTensorEquiv n₁ n₂).conjStarAlgEquiv (TensorProduct.mapL A₁ A₂))
            ((cnTensorEquiv k₁ k₂).conjStarAlgEquiv (TensorProduct.mapL B₁ B₂))
            (partialTraceTensorEquiv n₁ k₁ n₂ k₂ x) := by
    intro x
    refine TensorProduct.inductionOn x (fun x₁ x₂ ↦ ?_)
      (fun a b ha hb ↦ by simp only [map_add]; rw [ha, hb])
    refine TensorProduct.inductionOn x₁ (fun u₁ v₁ ↦ ?_)
      (fun a b ha hb ↦ by simp only [TensorProduct.add_tmul, map_add]; rw [ha, hb])
    refine TensorProduct.inductionOn x₂ (fun u₂ v₂ ↦ ?_)
      (fun a b ha hb ↦ by simp only [TensorProduct.tmul_add, map_add]; rw [ha, hb])
    simp only [TensorProduct.mapL_tmul, partialTraceTensorEquiv_tmul,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  apply ContinuousLinearMap.ext
  intro y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hagree ((partialTraceTensorEquiv n₁ k₁ n₂ k₂).symm y),
    LinearIsometryEquiv.apply_symm_apply]

private theorem mapL_sum_left' {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (s : Finset ι) (f : ι → H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    TensorProduct.mapL (∑ i ∈ s, f i) B = ∑ i ∈ s, TensorProduct.mapL (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

private theorem mapL_sum_right' {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₁) (s : Finset ι) (g : ι → H₂ →L[ℂ] H₂) :
    TensorProduct.mapL A (∑ j ∈ s, g j) = ∑ j ∈ s, TensorProduct.mapL A (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_right, ih]

private noncomputable def kronKraus (n₁ k₁ n₂ k₂ : ℕ) (p : Fin n₁ × Fin n₂) :
    ((Cn n₁ ⊗[ℂ] Ck k₁) ⊗[ℂ] (Cn n₂ ⊗[ℂ] Ck k₂)) →L[ℂ] (Ck k₁ ⊗[ℂ] Ck k₂) :=
  TensorProduct.mapL (krausProj n₁ k₁ p.1) (krausProj n₂ k₂ p.2)

private theorem sum_adjoint_comp_kronKraus (n₁ k₁ n₂ k₂ : ℕ) :
    (∑ p : Fin n₁ × Fin n₂, (kronKraus n₁ k₁ n₂ k₂ p).adjoint ∘L kronKraus n₁ k₁ n₂ k₂ p) =
      ContinuousLinearMap.id ℂ ((Cn n₁ ⊗[ℂ] Ck k₁) ⊗[ℂ] (Cn n₂ ⊗[ℂ] Ck k₂)) := by
  have hprod (p : Fin n₁ × Fin n₂) :
      (kronKraus n₁ k₁ n₂ k₂ p).adjoint ∘L kronKraus n₁ k₁ n₂ k₂ p =
        TensorProduct.mapL ((krausProj n₁ k₁ p.1).adjoint ∘L krausProj n₁ k₁ p.1)
          ((krausProj n₂ k₂ p.2).adjoint ∘L krausProj n₂ k₂ p.2) := by
    rw [kronKraus, TensorProduct.adjoint_mapL, ← TensorProduct.mapL_comp]
  simp_rw [hprod, Fintype.sum_prod_type]
  have hinner (i₁ : Fin n₁) :
      (∑ i₂ : Fin n₂,
        TensorProduct.mapL ((krausProj n₁ k₁ i₁).adjoint ∘L krausProj n₁ k₁ i₁)
          ((krausProj n₂ k₂ i₂).adjoint ∘L krausProj n₂ k₂ i₂)) =
        TensorProduct.mapL ((krausProj n₁ k₁ i₁).adjoint ∘L krausProj n₁ k₁ i₁) 1 := by
    rw [← mapL_sum_right', sum_adjoint_comp_krausProj]; rfl
  simp_rw [hinner, ← mapL_sum_left', sum_adjoint_comp_krausProj]
  exact TensorProduct.mapL_id_id

private theorem strongProduct_partialTraceSystem_eq_kraus (n₁ k₁ n₂ k₂ : ℕ) :
    strongProduct (partialTraceSystem n₁ k₁) (partialTraceSystem n₂ k₂) =
      krausOperatorSystem (kronKraus n₁ k₁ n₂ k₂) (sum_adjoint_comp_kronKraus n₁ k₁ n₂ k₂) := by
  rw [partialTraceSystem_def n₁ k₁, partialTraceSystem_def n₂ k₂]
  exact krausOperatorSystem_kronecker (krausProj n₁ k₁) (sum_adjoint_comp_krausProj n₁ k₁)
    (krausProj n₂ k₂) (sum_adjoint_comp_krausProj n₂ k₂) (sum_adjoint_comp_kronKraus n₁ k₁ n₂ k₂)

private theorem kronKraus_adjoint_comp_kronKraus (n₁ k₁ n₂ k₂ : ℕ)
    (p q : Fin n₁ × Fin n₂) :
    (kronKraus n₁ k₁ n₂ k₂ p).adjoint ∘L kronKraus n₁ k₁ n₂ k₂ q =
      TensorProduct.mapL
        (TensorProduct.mapL (ketBra (stdCn n₁ p.1) (stdCn n₁ q.1)) 1)
        (TensorProduct.mapL (ketBra (stdCn n₂ p.2) (stdCn n₂ q.2)) 1) := by
  rw [kronKraus, kronKraus, TensorProduct.adjoint_mapL, ← TensorProduct.mapL_comp]
  congr 1
  · exact adjoint_krausProj_comp n₁ k₁ p.1 q.1
  · exact adjoint_krausProj_comp n₂ k₂ p.2 q.2

private theorem conjStarAlgEquiv_kronKraus_gen (n₁ k₁ n₂ k₂ : ℕ) (p q : Fin n₁ × Fin n₂) :
    (partialTraceTensorEquiv n₁ k₁ n₂ k₂).conjStarAlgEquiv
        ((kronKraus n₁ k₁ n₂ k₂ p).adjoint ∘L kronKraus n₁ k₁ n₂ k₂ q) =
      (krausProj (n₁ * n₂) (k₁ * k₂) (finProdFinEquiv p)).adjoint ∘L
        krausProj (n₁ * n₂) (k₁ * k₂) (finProdFinEquiv q) := by
  have h1 : (cnTensorEquiv k₁ k₂).conjStarAlgEquiv
      (TensorProduct.mapL (1 : Ck k₁ →L[ℂ] Ck k₁) (1 : Ck k₂ →L[ℂ] Ck k₂)) = 1 := by
    have hid : TensorProduct.mapL (1 : Ck k₁ →L[ℂ] Ck k₁) (1 : Ck k₂ →L[ℂ] Ck k₂) = 1 :=
      TensorProduct.mapL_id_id
    rw [hid, conjStarAlgEquiv_one]
  rw [kronKraus_adjoint_comp_kronKraus, conjStarAlgEquiv_partialTraceTensorEquiv_mapL, h1,
    mapL_ketBra, conjStarAlgEquiv_ketBra (cnTensorEquiv n₁ n₂), cnTensorEquiv_tmul_stdCn,
    cnTensorEquiv_tmul_stdCn, adjoint_krausProj_comp]

private theorem conjStarAlgEquiv_symm_kronKraus_gen (n₁ k₁ n₂ k₂ : ℕ)
    (a b : Fin (n₁ * n₂)) :
    (partialTraceTensorEquiv n₁ k₁ n₂ k₂).symm.conjStarAlgEquiv
        ((krausProj (n₁ * n₂) (k₁ * k₂) a).adjoint ∘L krausProj (n₁ * n₂) (k₁ * k₂) b) =
      (kronKraus n₁ k₁ n₂ k₂ (finProdFinEquiv.symm a)).adjoint ∘L
        kronKraus n₁ k₁ n₂ k₂ (finProdFinEquiv.symm b) := by
  have hg := congrArg (partialTraceTensorEquiv n₁ k₁ n₂ k₂).symm.conjStarAlgEquiv
    (conjStarAlgEquiv_kronKraus_gen n₁ k₁ n₂ k₂
      (finProdFinEquiv.symm a) (finProdFinEquiv.symm b))
  simp only [finProdFinEquiv.apply_symm_apply] at hg
  rw [conjStarAlgEquiv_symm_conjStarAlgEquiv] at hg
  exact hg.symm

private theorem mapOperatorSubsystem_strongProduct_partialTraceSystem_mp (n₁ k₁ n₂ k₂ : ℕ)
    {Y : (Cn (n₁ * n₂) ⊗[ℂ] Ck (k₁ * k₂)) →L[ℂ] (Cn (n₁ * n₂) ⊗[ℂ] Ck (k₁ * k₂))}
    (hY : Y ∈ mapOperatorSubsystem (partialTraceTensorEquiv n₁ k₁ n₂ k₂)
      (krausOperatorSystem (kronKraus n₁ k₁ n₂ k₂) (sum_adjoint_comp_kronKraus n₁ k₁ n₂ k₂))) :
    Y ∈ partialTraceSystem (n₁ * n₂) (k₁ * k₂) := by
  rw [mem_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq, mem_krausOperatorSystem_iff] at hY
  rw [partialTraceSystem_def, mem_krausOperatorSystem_iff]
  have hback : Y = (partialTraceTensorEquiv n₁ k₁ n₂ k₂).conjStarAlgEquiv
      ((partialTraceTensorEquiv n₁ k₁ n₂ k₂).symm.conjStarAlgEquiv Y) :=
    (conjStarAlgEquiv_symm_conjStarAlgEquiv (partialTraceTensorEquiv n₁ k₁ n₂ k₂).symm Y).symm
  rw [hback]
  refine Submodule.span_induction ?_
    (by rw [conjStarAlgEquiv_zero]; exact Submodule.zero_mem _)
    (fun A B _ _ hA hB ↦ by rw [conjStarAlgEquiv_add]; exact add_mem hA hB)
    (fun c A _ hA ↦ by rw [conjStarAlgEquiv_smul]; exact Submodule.smul_mem _ c hA) hY
  rintro _ ⟨p, q, rfl⟩
  rw [conjStarAlgEquiv_kronKraus_gen]
  exact Submodule.subset_span ⟨finProdFinEquiv p, finProdFinEquiv q, rfl⟩

private theorem mapOperatorSubsystem_strongProduct_partialTraceSystem_mpr (n₁ k₁ n₂ k₂ : ℕ)
    {Y : (Cn (n₁ * n₂) ⊗[ℂ] Ck (k₁ * k₂)) →L[ℂ] (Cn (n₁ * n₂) ⊗[ℂ] Ck (k₁ * k₂))}
    (hY : Y ∈ partialTraceSystem (n₁ * n₂) (k₁ * k₂)) :
    Y ∈ mapOperatorSubsystem (partialTraceTensorEquiv n₁ k₁ n₂ k₂)
      (krausOperatorSystem (kronKraus n₁ k₁ n₂ k₂) (sum_adjoint_comp_kronKraus n₁ k₁ n₂ k₂)) := by
  rw [partialTraceSystem_def, mem_krausOperatorSystem_iff] at hY
  rw [mem_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq, mem_krausOperatorSystem_iff]
  refine Submodule.span_induction ?_
    (by rw [conjStarAlgEquiv_zero]; exact Submodule.zero_mem _)
    (fun A B _ _ hA hB ↦ by
      rw [conjStarAlgEquiv_add (partialTraceTensorEquiv n₁ k₁ n₂ k₂).symm]
      exact add_mem hA hB)
    (fun c A _ hA ↦ by
      rw [conjStarAlgEquiv_smul (partialTraceTensorEquiv n₁ k₁ n₂ k₂).symm]
      exact Submodule.smul_mem _ c hA) hY
  rintro _ ⟨a, b, rfl⟩
  rw [conjStarAlgEquiv_symm_kronKraus_gen]
  exact Submodule.subset_span ⟨finProdFinEquiv.symm a, finProdFinEquiv.symm b, rfl⟩

/-- Identification of the strong product of two partial trace operator systems:
$S_1 \otimes S_2 \cong B(\mathbb{C}^{n_1 n_2}) \otimes \mathds{1}_{k_1 k_2}$. -/
theorem mapOperatorSubsystem_strongProduct_partialTraceSystem (n₁ k₁ n₂ k₂ : ℕ) :
    mapOperatorSubsystem (partialTraceTensorEquiv n₁ k₁ n₂ k₂)
        (strongProduct (partialTraceSystem n₁ k₁) (partialTraceSystem n₂ k₂)) =
      partialTraceSystem (n₁ * n₂) (k₁ * k₂) := by
  rw [strongProduct_partialTraceSystem_eq_kraus]
  exact OperatorSubsystem.ext fun _ ↦
    ⟨mapOperatorSubsystem_strongProduct_partialTraceSystem_mp n₁ k₁ n₂ k₂,
     mapOperatorSubsystem_strongProduct_partialTraceSystem_mpr n₁ k₁ n₂ k₂⟩

/-- Iterated linear isometric equivalence
$(\mathbb{C}^n \otimes \mathbb{C}^k)^{\otimes (m+1)} \simeq
\mathbb{C}^{n^{m+1}} \otimes \mathbb{C}^{k^{m+1}}$. -/
noncomputable def iterTensorPartialTraceEquiv (n k : ℕ) :
    (m : ℕ) → iterTensorPos (Cn n ⊗[ℂ] Ck k) m ≃ₗᵢ[ℂ] (Cn (n ^ (m + 1)) ⊗[ℂ] Ck (k ^ (m + 1)))
  | 0 =>
    (iterTensorPosZeroEquiv (Cn n ⊗[ℂ] Ck k)).trans
      (TensorProduct.congrIsometry (cnCastEquiv (pow_one n).symm) (cnCastEquiv (pow_one k).symm))
  | m + 1 =>
    (((iterTensorPosSuccEquiv (Cn n ⊗[ℂ] Ck k) m).trans
        ((iterTensorPartialTraceEquiv n k m).rTensor (Cn n ⊗[ℂ] Ck k))).trans
      (partialTraceTensorEquiv (n ^ (m + 1)) (k ^ (m + 1)) n k)).trans
      (TensorProduct.congrIsometry
        (cnCastEquiv (pow_succ n (m + 1)).symm) (cnCastEquiv (pow_succ k (m + 1)).symm))

/-- Unfolding of `iterTensorPartialTraceEquiv` at `m = 0`. -/
theorem iterTensorPartialTraceEquiv_zero (n k : ℕ) :
    iterTensorPartialTraceEquiv n k 0 =
      (iterTensorPosZeroEquiv (Cn n ⊗[ℂ] Ck k)).trans
        (TensorProduct.congrIsometry
          (cnCastEquiv (pow_one n).symm) (cnCastEquiv (pow_one k).symm)) := by
  rfl

/-- Unfolding of `iterTensorPartialTraceEquiv` at `m + 1`. -/
theorem iterTensorPartialTraceEquiv_succ (n k m : ℕ) :
    iterTensorPartialTraceEquiv n k (m + 1) =
      (((iterTensorPosSuccEquiv (Cn n ⊗[ℂ] Ck k) m).trans
          ((iterTensorPartialTraceEquiv n k m).rTensor (Cn n ⊗[ℂ] Ck k))).trans
        (partialTraceTensorEquiv (n ^ (m + 1)) (k ^ (m + 1)) n k)).trans
        (TensorProduct.congrIsometry
          (cnCastEquiv (pow_succ n (m + 1)).symm) (cnCastEquiv (pow_succ k (m + 1)).symm)) := by
  rfl

/-- Strong-power identification (`main.tex:228`):
$S^{\otimes (m+1)} \cong B(\mathbb{C}^{n^{m+1}}) \otimes \mathds{1}_{k^{m+1}}$. -/
theorem mapOperatorSubsystem_strongPowerPos_partialTraceSystem (n k : ℕ) :
    ∀ m : ℕ,
      mapOperatorSubsystem (iterTensorPartialTraceEquiv n k m)
          (strongPowerPos (partialTraceSystem n k) m) =
        partialTraceSystem (n ^ (m + 1)) (k ^ (m + 1))
  | 0 => by
    rw [iterTensorPartialTraceEquiv_zero, mapOperatorSubsystem_trans,
      mapOperatorSubsystem_iterTensorPosZeroEquiv,
      mapOperatorSubsystem_congrIsometry_partialTraceSystem]
  | m + 1 => by
    rw [iterTensorPartialTraceEquiv_succ, mapOperatorSubsystem_trans, mapOperatorSubsystem_trans,
      mapOperatorSubsystem_trans, mapOperatorSubsystem_iterTensorPosSuccEquiv]
    change mapOperatorSubsystem _ (mapOperatorSubsystem _ (mapOperatorSubsystem
      (TensorProduct.congrIsometry (iterTensorPartialTraceEquiv n k m)
        (LinearIsometryEquiv.refl ℂ (Cn n ⊗[ℂ] Ck k))) _)) = _
    rw [mapOperatorSubsystem_congrIsometry, mapOperatorSubsystem_refl,
      mapOperatorSubsystem_strongPowerPos_partialTraceSystem n k m,
      mapOperatorSubsystem_strongProduct_partialTraceSystem,
      mapOperatorSubsystem_congrIsometry_partialTraceSystem]

end TensorStrongPowers

/-! ### 4. Corollary 2.2: Strong powers and zero-error capacity $C_0(S) = \log k$ -/

section CorollaryZeroErrorCapacity

/-- Independence number of the $(m + 1)$-fold strong power (`main.tex:230`):
$\alpha(S^{\otimes (m+1)}) = k^{m+1}$. -/
theorem independenceNumber_strongPowerPos_partialTraceSystem {n k : ℕ} (hn : 0 < n)
    (m : ℕ) :
    independenceNumber (strongPowerPos (partialTraceSystem n k) m) = k ^ (m + 1) := by
  rw [← independenceNumber_mapOperatorSubsystem (iterTensorPartialTraceEquiv n k m)
      (strongPowerPos (partialTraceSystem n k) m),
    mapOperatorSubsystem_strongPowerPos_partialTraceSystem]
  exact independenceNumber_partialTraceSystem (Nat.pow_pos hn)

/-- **Corollary 2.2 (`main.tex:223–231`)**: for $n, k > 0$, the zero-error capacity of the
partial trace quantum graph $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$ equals $\log k$. -/
theorem zeroErrorCapacity_partialTraceSystem {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    zeroErrorCapacity (partialTraceSystem n k) = Real.log k := by
  refine zeroErrorCapacity_eq_of_tendsto (partialTraceSystem n k) ?_
  have hlog_pow (m : ℕ) : Real.log ((k ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (k : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hpow_ne : (k : ℝ) ^ m ≠ 0 := pow_ne_zero m hk_ne
      rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Real.log_mul hpow_ne hk_ne, ← Nat.cast_pow, ih]
      push_cast
      ring
  refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hind : independenceNumber (strongPowerPos (partialTraceSystem n k) (m - 1)) = k ^ m := by
    have h := independenceNumber_strongPowerPos_partialTraceSystem (k := k) hn (m - 1)
    rwa [Nat.sub_add_cancel hm] at h
  rw [hind, hlog_pow, mul_div_cancel_left₀ _ hm_pos.ne']

/-- Concrete non-vacuity and sanity check for $n = 4$, $k = 3$: both the general witness and
diagonal witness are independent sets of size $3$, $\alpha(S) = 3$, $\alpha(S^{\otimes 2}) = 9$,
and $C_0(S) = \log 3$. -/
theorem witness_partialTraceSystem_four_three :
    IsIndependentSet (partialTraceSystem 4 3)
        (fun p : Fin 3 ↦ stdCn 4 ⟨0, by omega⟩ ⊗ₜ[ℂ] stdCk 3 p) ∧
      IsIndependentSet (partialTraceSystem 4 3)
        (fun p : Fin 3 ↦ stdCn 4 ⟨p.1, Nat.lt_of_lt_of_le p.2 (by decide)⟩ ⊗ₜ[ℂ] stdCk 3 p) ∧
      independenceNumber (partialTraceSystem 4 3) = 3 ∧
      independenceNumber (strongPowerPos (partialTraceSystem 4 3) 1) = 9 ∧
      zeroErrorCapacity (partialTraceSystem 4 3) = Real.log 3 := by
  refine ⟨isIndependentSet_partialTraceSystem_zero_witness (by omega),
    isIndependentSet_partialTraceSystem_diag_witness (by decide),
    independenceNumber_partialTraceSystem (by omega), ?_,
    zeroErrorCapacity_partialTraceSystem (by omega) (by omega)⟩
  simpa using independenceNumber_strongPowerPos_partialTraceSystem (n := 4) (k := 3)
    (by omega) 1

end CorollaryZeroErrorCapacity

end Papers.arxiv_2408_16858
