module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.ApproxDiagonalization
public import Papers.arxiv_2404_06999.MonodromyRemainder
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Approximate Diagonalization of the Conjugated Monodromy Operator (Section 4.2)

This module formalizes Section 4.2 of Treschev's *On quantum Floquet theorem*
(`arXiv:2404.06999v1`), extending the finite unitary diagonalizer $\hat{U} \in U(2N + 1)$ to a
unitary operator $\hat{\mathcal{U}}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$, defining the modified
diagonal operator $\tilde{\mathcal{M}}^{(0)}$ and outer anti-diagonal operator
$\tilde{\mathcal{M}}^{(d)}$, proving the sharp four-regime remainder bounds
with decay exponent $\beta$, and establishing an explicit counterexample
refuting the $2\beta$ exponent written in.

## Main declarations

* `Papers.arxiv_2404_06999.boxEmbedCLM` and `Papers.arxiv_2404_06999.boxEmbedCLM_mem_unitary`:
  unitary extension $\hat{\mathcal{U}}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ of a matrix on
  `SymmBox N`.
* `Papers.arxiv_2404_06999.tildeM0` and `Papers.arxiv_2404_06999.tildeMd`: the modified
  diagonal operator $\tilde{\mathcal{M}}^{(0)}$ and outer anti-diagonal
  operator $\tilde{\mathcal{M}}^{(d)}$.
* `Papers.arxiv_2404_06999.tildeMcConst` and
  `Papers.arxiv_2404_06999.exists_unitary_approx_diag_decomp`: sharp four-regime remainder
  bounds with exponent $\beta$ for $\tilde{\mathcal{M}}^{(c)}$.
* `Papers.arxiv_2404_06999.exists_counterexample_boxEmbed_two_beta` and
  `Papers.arxiv_2404_06999.not_boxEmbed_approx_diag_decomp_two_beta`: explicit rank-2 unitary
  perturbation on $\ell^2(\mathbb{Z}, \mathbb{C})$ refuting the $2\beta$ outer decay exponent in
  for every block cutoff $N$, every finite unitary $\hat{U} \in U(2N + 1)$,
  and every constant $\tilde{c}$.

## Source correspondence

* Finite-block unitary extension $\hat{\mathcal{U}}$ (`Section 4.2`):
  `boxEmbedCLM`, `boxEmbedCLM_mem_unitary`.
* Modified leading terms $\tilde{\mathcal{M}}^{(0)}$ and
  $\tilde{\mathcal{M}}^{(d)}$: `tildeM0`, `tildeMd`.
* Four-regime remainder estimate: `tildeMcConst`,
  `exists_unitary_approx_diag_decomp`, `exists_counterexample_boxEmbed_two_beta`,
  `not_boxEmbed_approx_diag_decomp_two_beta`.

## Formalization Notes

Equation writes $e^{-2\beta(|j|-N)}$, $e^{-2\beta(|k|-N)}$, and
$e^{-2\beta|j-k|}$ in the three outer regimes of $\tilde{\mathcal{M}}^{(c)}$: in Section 4.2
Case (a) (`|j| > N, |k| > N`), $\tilde{\mathcal{N}}_{jk} = \mathcal{N}_{jk}$ inherits only
$e^{-\beta|j-k|}$ from, and in Case (b) (`|k| \le N < |j|`) taking the square root
of $|\tilde{\mathcal{N}}_{jk}|^2 \le c^2 c_2 e^{-2\beta(|j|-N)} \langle j \rangle^{-4}$ halves
$2\beta$ to $\beta$. Theorems `exists_counterexample_boxEmbed_two_beta` and
`not_boxEmbed_approx_diag_decomp_two_beta` formally refute the $2\beta$ bound for $\beta > 0$,
and `exists_unitary_approx_diag_decomp` proves the sharp $\beta$ bound (see
`README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace Matrix Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Unitary extension of a finite `(2N + 1) × (2N + 1)` matrix to $\ell^2(\mathbb{Z})$ -/

private noncomputable def boxDiffKernel (N : ℕ) (U : Matrix (SymmBox N) (SymmBox N) ℂ)
    (j k : ℤ) : ℂ :=
  if h : |j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ) then
    U ⟨j, h.1⟩ ⟨k, h.2⟩ - (if j = k then 1 else 0)
  else 0

private lemma summable_boxDiffKernel (N : ℕ) (U : Matrix (SymmBox N) (SymmBox N) ℂ) :
    Summable (fun p : ℤ × ℤ ↦ ‖boxDiffKernel N U p.1 p.2‖ ^ 2) := by
  let s : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine summable_of_ne_finset_zero (s := s) fun p hp ↦ ?_
  have hnot : ¬(|p.1| ≤ (N : ℤ) ∧ |p.2| ≤ (N : ℤ)) := fun ⟨h1, h2⟩ ↦
    hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h1),
      Finset.mem_Icc.mpr (abs_le.mp h2)⟩)
  simp [boxDiffKernel, hnot]

/-- Extension of a finite `(2N + 1) × (2N + 1)` matrix `U` on `SymmBox N` to a bounded linear
operator $\hat{\mathcal{U}}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ acting as `U` inside
$[-N, N]$ and as the identity outside $[-N, N]$. -/
noncomputable def boxEmbedCLM (N : ℕ) (U : Matrix (SymmBox N) (SymmBox N) ℂ) :
    SeqL2 →L[ℂ] SeqL2 :=
  1 + mkHilbertSchmidtCLM (boxDiffKernel N U) (summable_boxDiffKernel N U)

theorem seqMatrixEntry_boxEmbedCLM (N : ℕ) (U : Matrix (SymmBox N) (SymmBox N) ℂ) (j k : ℤ) :
    seqMatrixEntry (boxEmbedCLM N U) j k =
      if h : |j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ) then U ⟨j, h.1⟩ ⟨k, h.2⟩
      else if j = k then 1 else 0 := by
  rw [boxEmbedCLM, seqMatrixEntry_add, seqMatrixEntry_one, seqMatrixEntry_mkHilbertSchmidtCLM]
  dsimp only [boxDiffKernel]
  split_ifs <;> ring

theorem adjoint_boxEmbedCLM (N : ℕ) (U : Matrix (SymmBox N) (SymmBox N) ℂ) :
    ContinuousLinearMap.adjoint (boxEmbedCLM N U) = boxEmbedCLM N Uᴴ := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_boxEmbedCLM, seqMatrixEntry_boxEmbedCLM]
  by_cases h : |j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ)
  · have h' : |k| ≤ (N : ℤ) ∧ |j| ≤ (N : ℤ) := ⟨h.2, h.1⟩
    simp [h, Matrix.conjTranspose_apply]
  · have h' : ¬(|k| ≤ (N : ℤ) ∧ |j| ≤ (N : ℤ)) := fun ⟨hk, hj⟩ ↦ h ⟨hj, hk⟩
    simp only [h, h', ↓reduceDIte]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]

theorem boxEmbedCLM_comp (N : ℕ) (A B : Matrix (SymmBox N) (SymmBox N) ℂ) :
    (boxEmbedCLM N A).comp (boxEmbedCLM N B) = boxEmbedCLM N (A * B) := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_comp, seqMatrixEntry_boxEmbedCLM]
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  by_cases hj : |j| ≤ (N : ℤ)
  · by_cases hk : |k| ≤ (N : ℤ)
    · simp only [hj, hk, and_self, ↓reduceDIte, Matrix.mul_apply]
      have htsum : (∑' s : ℤ, seqMatrixEntry (boxEmbedCLM N A) j s *
          seqMatrixEntry (boxEmbedCLM N B) s k) =
          ∑ s ∈ s_N, seqMatrixEntry (boxEmbedCLM N A) j s *
            seqMatrixEntry (boxEmbedCLM N B) s k := by
        refine tsum_eq_sum fun s hs ↦ ?_
        have hnot : ¬(|s| ≤ (N : ℤ)) := fun habs ↦ hs (Finset.mem_Icc.mpr (abs_le.mp habs))
        have hne : j ≠ s := fun heq ↦ hnot (heq ▸ hj)
        have hA0 : seqMatrixEntry (boxEmbedCLM N A) j s = 0 := by
          rw [seqMatrixEntry_boxEmbedCLM]; simp [hnot, hne]
        rw [hA0, zero_mul]
      rw [htsum]
      refine (Finset.sum_bij (fun (s : SymmBox N) _ ↦ s.1)
        (fun s _ ↦ Finset.mem_Icc.mpr (abs_le.mp s.2))
        (fun s₁ _ s₂ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, abs_le.mpr (Finset.mem_Icc.mp hs)⟩, Finset.mem_univ _, rfl⟩)
        (fun s _ ↦ ?_)).symm
      rw [seqMatrixEntry_boxEmbedCLM, seqMatrixEntry_boxEmbedCLM]
      simp [hj, hk, s.2]
    · simp only [hj, hk, and_false, ↓reduceDIte]
      have htsum : (∑' s : ℤ, seqMatrixEntry (boxEmbedCLM N A) j s *
          seqMatrixEntry (boxEmbedCLM N B) s k) =
          seqMatrixEntry (boxEmbedCLM N A) j k * seqMatrixEntry (boxEmbedCLM N B) k k := by
        refine tsum_eq_single k fun s hs ↦ ?_
        have hB0 : seqMatrixEntry (boxEmbedCLM N B) s k = 0 := by
          rw [seqMatrixEntry_boxEmbedCLM]; simp [hk, hs]
        rw [hB0, mul_zero]
      rw [htsum, seqMatrixEntry_boxEmbedCLM, seqMatrixEntry_boxEmbedCLM]
      simp [hk]
  · simp only [hj, false_and, ↓reduceDIte]
    have htsum : (∑' s : ℤ, seqMatrixEntry (boxEmbedCLM N A) j s *
        seqMatrixEntry (boxEmbedCLM N B) s k) =
        seqMatrixEntry (boxEmbedCLM N A) j j * seqMatrixEntry (boxEmbedCLM N B) j k := by
      refine tsum_eq_single j fun s hs ↦ ?_
      have hA0 : seqMatrixEntry (boxEmbedCLM N A) j s = 0 := by
        rw [seqMatrixEntry_boxEmbedCLM]; simp [hj, Ne.symm hs]
      rw [hA0, zero_mul]
    rw [htsum, seqMatrixEntry_boxEmbedCLM, seqMatrixEntry_boxEmbedCLM]
    simp [hj]

theorem boxEmbedCLM_one (N : ℕ) :
    boxEmbedCLM N (1 : Matrix (SymmBox N) (SymmBox N) ℂ) = ContinuousLinearMap.id ℂ SeqL2 := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_boxEmbedCLM, seqMatrixEntry_id]
  split_ifs with h hjk
  · subst hjk; simp
  · simp [Subtype.ext_iff, hjk]
  · rfl
  · rfl

/-- If `U` is a unitary `(2N + 1) × (2N + 1)` matrix, then its extension `boxEmbedCLM N U` is
unitary on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem boxEmbedCLM_mem_unitary (N : ℕ) (U : Matrix.unitaryGroup (SymmBox N) ℂ) :
    boxEmbedCLM N (U : Matrix (SymmBox N) (SymmBox N) ℂ) ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_boxEmbedCLM,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
    boxEmbedCLM_comp, boxEmbedCLM_comp]
  have h1 : (U : Matrix (SymmBox N) (SymmBox N) ℂ)ᴴ *
      (U : Matrix (SymmBox N) (SymmBox N) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have h2 : (U : Matrix (SymmBox N) (SymmBox N) ℂ) *
      (U : Matrix (SymmBox N) (SymmBox N) ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.2
  rw [h1, h2, boxEmbedCLM_one]
  exact ⟨rfl, rfl⟩

private lemma seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_gt {N : ℕ}
    (U : Matrix (SymmBox N) (SymmBox N) ℂ) (T : SeqL2 →L[ℂ] SeqL2) {j : ℤ}
    (hj : ¬(|j| ≤ (N : ℤ))) (k : ℤ) :
    seqMatrixEntry ((ContinuousLinearMap.adjoint (boxEmbedCLM N U)).comp T) j k =
      seqMatrixEntry T j k := by
  rw [seqMatrixEntry_comp, tsum_eq_single j]
  · have h1 : seqMatrixEntry (boxEmbedCLM N U) j j = 1 := by
      rw [seqMatrixEntry_boxEmbedCLM]; simp [hj]
    rw [seqMatrixEntry_adjoint, h1, star_one, one_mul]
  · intro j' hj'
    have h0 : seqMatrixEntry (boxEmbedCLM N U) j' j = 0 := by
      rw [seqMatrixEntry_boxEmbedCLM]; simp [hj, hj']
    rw [seqMatrixEntry_adjoint, h0, star_zero, zero_mul]

private lemma seqMatrixEntry_comp_boxEmbedCLM_of_gt {N : ℕ}
    (T : SeqL2 →L[ℂ] SeqL2) (U : Matrix (SymmBox N) (SymmBox N) ℂ) (j : ℤ)
    {k : ℤ} (hk : ¬(|k| ≤ (N : ℤ))) :
    seqMatrixEntry (T.comp (boxEmbedCLM N U)) j k = seqMatrixEntry T j k := by
  rw [seqMatrixEntry_comp, tsum_eq_single k]
  · have h1 : seqMatrixEntry (boxEmbedCLM N U) k k = 1 := by
      rw [seqMatrixEntry_boxEmbedCLM]; simp [hk]
    rw [h1, mul_one]
  · intro k' hk'
    have h0 : seqMatrixEntry (boxEmbedCLM N U) k' k = 0 := by
      rw [seqMatrixEntry_boxEmbedCLM]; simp [hk, hk']
    rw [h0, mul_zero]

private lemma seqMatrixEntry_comp_boxEmbedCLM_of_le {N : ℕ}
    (T : SeqL2 →L[ℂ] SeqL2) (U : Matrix (SymmBox N) (SymmBox N) ℂ) (j : ℤ)
    {k : ℤ} (hk : |k| ≤ (N : ℤ)) :
    seqMatrixEntry (T.comp (boxEmbedCLM N U)) j k =
      ∑ k' : SymmBox N, seqMatrixEntry T j k'.1 * U k' ⟨k, hk⟩ := by
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h_in : (∑' k' : ℤ, seqMatrixEntry T j k' * seqMatrixEntry (boxEmbedCLM N U) k' k) =
      ∑ k' ∈ s_N, seqMatrixEntry T j k' * seqMatrixEntry (boxEmbedCLM N U) k' k := by
    refine tsum_eq_sum fun k' hk' ↦ ?_
    have hk'_not : ¬(|k'| ≤ (N : ℤ)) := fun habs ↦ hk' (Finset.mem_Icc.mpr (abs_le.mp habs))
    have hk'_ne : k' ≠ k := fun heq ↦ hk'_not (heq ▸ hk)
    have hu0 : seqMatrixEntry (boxEmbedCLM N U) k' k = 0 := by
      rw [seqMatrixEntry_boxEmbedCLM]; simp [hk'_not, hk'_ne]
    rw [hu0, mul_zero]
  rw [seqMatrixEntry_comp, h_in]
  refine (Finset.sum_bij (fun (k' : SymmBox N) _ ↦ k'.1)
    (fun k' _ ↦ Finset.mem_Icc.mpr (abs_le.mp k'.2)) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k' hk' ↦ ⟨⟨k', abs_le.mpr (Finset.mem_Icc.mp hk')⟩, Finset.mem_univ _, rfl⟩)
    fun k' _ ↦ ?_).symm
  have hu : seqMatrixEntry (boxEmbedCLM N U) k'.1 k = U k' ⟨k, hk⟩ := by
    rw [seqMatrixEntry_boxEmbedCLM]; simp [k'.2, hk]
  rw [hu]

private lemma seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_le {N : ℕ}
    (U : Matrix (SymmBox N) (SymmBox N) ℂ) (T : SeqL2 →L[ℂ] SeqL2) {j : ℤ}
    (hj : |j| ≤ (N : ℤ)) (k : ℤ) :
    seqMatrixEntry ((ContinuousLinearMap.adjoint (boxEmbedCLM N U)).comp T) j k =
      ∑ j' : SymmBox N, star (U j' ⟨j, hj⟩) * seqMatrixEntry T j'.1 k := by
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h_in : (∑' j' : ℤ,
      seqMatrixEntry (ContinuousLinearMap.adjoint (boxEmbedCLM N U)) j j' *
        seqMatrixEntry T j' k) =
      ∑ j' ∈ s_N,
        seqMatrixEntry (ContinuousLinearMap.adjoint (boxEmbedCLM N U)) j j' *
          seqMatrixEntry T j' k := by
    refine tsum_eq_sum fun j' hj' ↦ ?_
    have hj'_not : ¬(|j'| ≤ (N : ℤ)) := fun habs ↦ hj' (Finset.mem_Icc.mpr (abs_le.mp habs))
    have hj'_ne : j' ≠ j := fun heq ↦ hj'_not (heq ▸ hj)
    have hu0 : seqMatrixEntry (boxEmbedCLM N U) j' j = 0 := by
      rw [seqMatrixEntry_boxEmbedCLM]; simp [hj'_not, hj'_ne]
    rw [seqMatrixEntry_adjoint, hu0, star_zero, zero_mul]
  rw [seqMatrixEntry_comp, h_in]
  refine (Finset.sum_bij (fun (j' : SymmBox N) _ ↦ j'.1)
    (fun j' _ ↦ Finset.mem_Icc.mpr (abs_le.mp j'.2)) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j' hj' ↦ ⟨⟨j', abs_le.mpr (Finset.mem_Icc.mp hj')⟩, Finset.mem_univ _, rfl⟩)
    fun j' _ ↦ ?_).symm
  have hu : seqMatrixEntry (boxEmbedCLM N U) j'.1 j = U j' ⟨j, hj⟩ := by
    rw [seqMatrixEntry_boxEmbedCLM]; simp [j'.2, hj]
  rw [seqMatrixEntry_adjoint, hu]

/-! ### 2. Modified leading operators $\tilde{\mathcal{M}}^{(0)}$ and $\tilde{\mathcal{M}}^{(d)}$ -/

/-- The modified diagonal leading operator $\tilde{\mathcal{M}}^{(0)}_{jk} = d_j \delta_{jk}$
with unimodular eigenvalues $|d_j| = 1$. -/
noncomputable def tildeM0 (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1) : SeqL2 →L[ℂ] SeqL2 :=
  mkDiagCLM d ⟨1, by rintro _ ⟨j, rfl⟩; exact (hd j).le⟩

@[simp]
theorem seqMatrixEntry_tildeM0 (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1) (j k : ℤ) :
    seqMatrixEntry (tildeM0 d hd) j k = if j = k then d j else 0 :=
  seqMatrixEntry_mkDiagCLM d _ j k

private noncomputable def innerMdKernel {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (N : ℕ)
    (j k : ℤ) : ℂ :=
  if |j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ) then seqMatrixEntry (monodromyMd V hV h) j k else 0

private lemma summable_innerMdKernel {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (N : ℕ) :
    Summable (fun p : ℤ × ℤ ↦ ‖innerMdKernel hV h N p.1 p.2‖ ^ 2) := by
  let s : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine summable_of_ne_finset_zero (s := s) fun p hp ↦ ?_
  have hnot : ¬(|p.1| ≤ (N : ℤ) ∧ |p.2| ≤ (N : ℤ)) := fun ⟨h1, h2⟩ ↦
    hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h1),
      Finset.mem_Icc.mpr (abs_le.mp h2)⟩)
  simp [innerMdKernel, hnot]

/-- The modified anti-diagonal operator $\tilde{\mathcal{M}}^{(d)}$, vanishing
on $-N \le j, k \le N$ and agreeing with $\mathcal{M}^{(d)}$ when $|j| > N$ or $|k| > N$. -/
noncomputable def tildeMd (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (N : ℕ) :
    SeqL2 →L[ℂ] SeqL2 :=
  monodromyMd V hV h -
    mkHilbertSchmidtCLM (innerMdKernel hV h N) (summable_innerMdKernel hV h N)

theorem seqMatrixEntry_tildeMd (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (N : ℕ) (j k : ℤ) :
    seqMatrixEntry (tildeMd V hV h N) j k =
      if |j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ) then 0 else seqMatrixEntry (monodromyMd V hV h) j k := by
  rw [tildeMd, seqMatrixEntry_sub, seqMatrixEntry_mkHilbertSchmidtCLM]
  dsimp only [innerMdKernel]
  split_ifs <;> ring

lemma seqMatrixEntry_tildeMd_eq_zero_of_le_left {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (N : ℕ)
    {j k : ℤ} (hj : |j| ≤ (N : ℤ)) :
    seqMatrixEntry (tildeMd V hV h N) j k = 0 := by
  rw [seqMatrixEntry_tildeMd]
  by_cases hk : |k| ≤ (N : ℤ)
  · simp [hj, hk]
  · have hne : j ≠ -k := fun heq ↦ hk (by rw [heq, abs_neg] at hj; exact hj)
    simp [hj, hk, seqMatrixEntry_monodromyMd, hne]

lemma seqMatrixEntry_tildeMd_eq_zero_of_le_right {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (N : ℕ)
    {j k : ℤ} (hk : |k| ≤ (N : ℤ)) :
    seqMatrixEntry (tildeMd V hV h N) j k = 0 := by
  rw [seqMatrixEntry_tildeMd]
  by_cases hj : |j| ≤ (N : ℤ)
  · simp [hj, hk]
  · have hne : j ≠ -k := fun heq ↦ hj (by rw [heq, abs_neg]; exact hk)
    simp [hj, hk, seqMatrixEntry_monodromyMd, hne]

/-! ### 3. Four-regime remainder bounds -/

/-- Explicit remainder constant $\tilde c = \tilde c(h, c_v, \alpha)$ in Theorem 2 for a
conjugated monodromy operator with remainder
constant `c`. -/
noncomputable def tildeMcConst (c_v h c : ℝ) (α : ℕ) : ℝ :=
  c + c * Real.sqrt (convConst 2) + blockApproxConst c_v h c α * convConst 2

lemma tildeMcConst_nonneg {c_v h c : ℝ} (hcv : 0 ≤ c_v) (hh : 0 < h) (hc : 0 ≤ c) (α : ℕ) :
    0 ≤ tildeMcConst c_v h c α := by
  dsimp only [tildeMcConst]
  have h1 : 0 ≤ Real.sqrt (convConst 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ convConst 2 := convConst_nonneg 2
  have h3 : 0 ≤ blockApproxConst c_v h c α := blockApproxConst_nonneg hcv hh hc α
  positivity

private lemma unitary_col_norm_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (k : ι) :
    (∑ j : ι, ‖(U : Matrix ι ι ℂ) j k‖ ^ 2) = 1 := by
  have hgram := congr_fun (congr_fun ((Matrix.mem_unitaryGroup_iff').mp U.2) k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hgram
  have hreal := congr_arg Complex.re hgram
  simp only [Complex.re_sum, Complex.one_re] at hreal
  have h1 : ∀ j : ι, ‖(U : Matrix ι ι ℂ) j k‖ ^ 2 =
      (star ((U : Matrix ι ι ℂ) j k) * (U : Matrix ι ι ℂ) j k).re := fun j ↦ by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact (Complex.ofReal_re _).symm
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, hreal]

private lemma norm_sum_mul_unitary_col_sq_le {N : ℕ}
    (U_hat : Matrix.unitaryGroup (SymmBox N) ℂ) (b : SymmBox N) (f : SymmBox N → ℂ) :
    ‖∑ s : SymmBox N, f s * (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b‖ ^ 2 ≤
      ∑ s : SymmBox N, ‖f s‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SymmBox N))
    (fun s ↦ ‖f s‖) (fun s ↦ ‖(U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b‖)
  rw [unitary_col_norm_sq_sum U_hat b, mul_one] at hcs
  have htri : ‖∑ s : SymmBox N, f s * (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b‖ ≤
      ∑ s : SymmBox N, ‖f s‖ * ‖(U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b‖ := by
    simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (SymmBox N))
      (fun s ↦ f s * (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma norm_sum_star_unitary_col_mul_sq_le {N : ℕ}
    (U_hat : Matrix.unitaryGroup (SymmBox N) ℂ) (b : SymmBox N) (f : SymmBox N → ℂ) :
    ‖∑ s : SymmBox N, star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b) * f s‖ ^ 2 ≤
      ∑ s : SymmBox N, ‖f s‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SymmBox N))
    (fun s ↦ ‖(U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b‖) (fun s ↦ ‖f s‖)
  rw [unitary_col_norm_sq_sum U_hat b, one_mul] at hcs
  have htri : ‖∑ s : SymmBox N, star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b) * f s‖ ≤
      ∑ s : SymmBox N, ‖(U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b‖ * ‖f s‖ := by
    simpa only [norm_mul, norm_star] using norm_sum_le (Finset.univ : Finset (SymmBox N))
      (fun s ↦ star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) s b) * f s)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma sum_symmBox_inv_jb_sq_le (N : ℕ) :
    (∑ k' : SymmBox N, 1 / (japaneseBracket k'.1) ^ 2) ≤ convConst 2 := by
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub : (∑ k' : SymmBox N, 1 / (japaneseBracket k'.1) ^ 2) =
      ∑ k' ∈ s_N, 1 / (japaneseBracket k') ^ 2 :=
    (Finset.sum_subtype s_N (fun m ↦ by simp [s_N, abs_le])
      (fun m ↦ 1 / (japaneseBracket m) ^ 2)).symm
  rw [hsub]
  have hsum : Summable (fun m : ℤ ↦ 1 / (japaneseBracket m) ^ 2) :=
    summable_inv_japaneseBracket_pow le_rfl
  refine (hsum.sum_le_tsum s_N fun m _ ↦
    div_nonneg zero_le_one (japaneseBracket_pow_pos m 2).le).trans ?_
  rw [convConst_def]
  have heq : (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) =
      ∑' k : ℤ, 1 / (japaneseBracket k) ^ (2 : ℝ) :=
    tsum_congr fun k ↦ by norm_num
  rw [heq]
  have hnn : 0 ≤ ∑' k : ℤ, 1 / (japaneseBracket k) ^ (2 : ℝ) :=
    tsum_nonneg fun k ↦ div_nonneg zero_le_one (japaneseBracket_rpow_pos k 2).le
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) + 1) := by norm_num
  linarith [mul_le_mul_of_nonneg_right hpow hnn]

private lemma sum_symmBox_inv_jb_pair_le (N : ℕ) (j : ℤ) :
    (∑ k' : SymmBox N, 1 / ((japaneseBracket (j - k'.1)) ^ 2 * (japaneseBracket k'.1) ^ 2)) ≤
      convConst 2 / (japaneseBracket j) ^ 2 := by
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub :
      (∑ k' : SymmBox N, 1 / ((japaneseBracket (j - k'.1)) ^ 2 * (japaneseBracket k'.1) ^ 2)) =
      ∑ k' ∈ s_N, 1 / ((japaneseBracket (j - k')) ^ 2 * (japaneseBracket k') ^ 2) :=
    (Finset.sum_subtype s_N (fun m ↦ by simp [s_N, abs_le])
      (fun m ↦ 1 / ((japaneseBracket (j - m)) ^ 2 * (japaneseBracket m) ^ 2))).symm
  rw [hsub]
  have hsum :
      Summable (fun m : ℤ ↦ 1 / ((japaneseBracket (j - m)) ^ 2 * (japaneseBracket m) ^ 2)) :=
    (summable_inv_japaneseBracket_pow le_rfl).of_nonneg_of_le
      (fun m ↦ div_nonneg zero_le_one
        (mul_nonneg (japaneseBracket_pow_pos _ 2).le (japaneseBracket_pow_pos _ 2).le))
      (fun m ↦ div_le_div_of_nonneg_left zero_le_one (japaneseBracket_pow_pos _ 2)
        (le_mul_of_one_le_left (japaneseBracket_pow_pos _ 2).le (one_le_japaneseBracket_pow _ 2)))
  have hle := hsum.sum_le_tsum s_N fun m _ ↦
    div_nonneg zero_le_one
      (mul_nonneg (japaneseBracket_pow_pos _ 2).le (japaneseBracket_pow_pos _ 2).le)
  have htsum : (∑' k : ℤ, 1 / ((japaneseBracket (j - k)) ^ 2 * (japaneseBracket k) ^ 2)) ≤
      convConst 2 / (japaneseBracket j) ^ 2 := by
    simpa using tsum_inv_japaneseBracket_rpow_mul_le (ν := 2) (by norm_num) j 0
  exact hle.trans htsum

private lemma symmBox_strip_sq_sum_le {α : ℕ} {β c : ℝ} (hα : 3 ≤ α) (hβ : 0 ≤ β)
    (N : ℕ) (m : ℤ) (g : SymmBox N → ℝ) (hg_nn : ∀ s : SymmBox N, 0 ≤ g s)
    (hg : ∀ s : SymmBox N, g s ≤
      c * Real.exp (-β * |(m - s.1 : ℝ)|) /
        (japaneseBracket m * japaneseBracket s.1 * (japaneseBracket (m - s.1)) ^ (α - 1))) :
    (∑ s : SymmBox N, (g s) ^ 2) ≤
      (c * Real.sqrt (convConst 2) * Real.exp (-β * (|(m : ℝ)| - (N : ℝ))) /
        (japaneseBracket m) ^ 2) ^ 2 := by
  have h_pt_sq : ∀ s : SymmBox N, (g s) ^ 2 ≤
      (c ^ 2 * Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) / (japaneseBracket m) ^ 2) *
        (1 / ((japaneseBracket (m - s.1)) ^ 2 * (japaneseBracket s.1) ^ 2)) := fun s ↦ by
    have hrem_sq := pow_le_pow_left₀ (hg_nn s) (hg s) 2
    have h_abs_ge : |(m : ℝ)| - (N : ℝ) ≤ |(m - s.1 : ℝ)| := by
      have hs_le : |(s.1 : ℝ)| ≤ (N : ℝ) := by exact_mod_cast s.2
      linarith [abs_sub_abs_le_abs_sub (m : ℝ) (s.1 : ℝ)]
    have hexp_le : Real.exp (-2 * β * |(m - s.1 : ℝ)|) ≤
        Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_sq : (Real.exp (-β * |(m - s.1 : ℝ)|)) ^ 2 =
        Real.exp (-2 * β * |(m - s.1 : ℝ)|) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hpow_ge : (japaneseBracket (m - s.1)) ^ 2 ≤
        ((japaneseBracket (m - s.1)) ^ (α - 1)) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
    have hden_pos : 0 < (japaneseBracket m) ^ 2 *
        ((japaneseBracket (m - s.1)) ^ 2 * (japaneseBracket s.1) ^ 2) :=
      mul_pos (japaneseBracket_pow_pos _ 2)
        (mul_pos (japaneseBracket_pow_pos _ 2) (japaneseBracket_pow_pos _ 2))
    have hden_le : (japaneseBracket m) ^ 2 *
        ((japaneseBracket (m - s.1)) ^ 2 * (japaneseBracket s.1) ^ 2) ≤
        (japaneseBracket m * japaneseBracket s.1 * (japaneseBracket (m - s.1)) ^ (α - 1)) ^ 2 := by
      rw [show (japaneseBracket m * japaneseBracket s.1 *
          (japaneseBracket (m - s.1)) ^ (α - 1)) ^ 2 =
          (japaneseBracket m) ^ 2 *
            (((japaneseBracket (m - s.1)) ^ (α - 1)) ^ 2 * (japaneseBracket s.1) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow_ge (japaneseBracket_pow_pos _ 2).le)
        (japaneseBracket_pow_pos _ 2).le
    refine hrem_sq.trans ?_
    rw [div_pow, mul_pow, hexp_sq]
    calc
      c ^ 2 * Real.exp (-2 * β * |(m - s.1 : ℝ)|) /
          (japaneseBracket m * japaneseBracket s.1 * (japaneseBracket (m - s.1)) ^ (α - 1)) ^ 2
        ≤ c ^ 2 * Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) /
            (japaneseBracket m * japaneseBracket s.1 *
              (japaneseBracket (m - s.1)) ^ (α - 1)) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg c)) (sq_nonneg _)
      _ ≤ c ^ 2 * Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) /
            ((japaneseBracket m) ^ 2 *
              ((japaneseBracket (m - s.1)) ^ 2 * (japaneseBracket s.1) ^ 2)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (sq_nonneg c) (Real.exp_pos _).le) hden_pos hden_le
      _ = (c ^ 2 * Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) / (japaneseBracket m) ^ 2) *
            (1 / ((japaneseBracket (m - s.1)) ^ 2 * (japaneseBracket s.1) ^ 2)) := by ring
  calc
    (∑ s : SymmBox N, (g s) ^ 2) ≤ ∑ s : SymmBox N,
        (c ^ 2 * Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) / (japaneseBracket m) ^ 2) *
          (1 / ((japaneseBracket (m - s.1)) ^ 2 * (japaneseBracket s.1) ^ 2)) :=
      Finset.sum_le_sum fun s _ ↦ h_pt_sq s
    _ = (c ^ 2 * Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) / (japaneseBracket m) ^ 2) *
          ∑ s : SymmBox N, 1 / ((japaneseBracket (m - s.1)) ^ 2 * (japaneseBracket s.1) ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (c ^ 2 * Real.exp (-2 * β * (|(m : ℝ)| - (N : ℝ))) / (japaneseBracket m) ^ 2) *
          (convConst 2 / (japaneseBracket m) ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_symmBox_inv_jb_pair_le N m)
        (div_nonneg (mul_nonneg (sq_nonneg c) (Real.exp_pos _).le)
          (japaneseBracket_pow_pos _ 2).le)
    _ = (c * Real.sqrt (convConst 2) * Real.exp (-β * (|(m : ℝ)| - (N : ℝ))) /
          (japaneseBracket m) ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (convConst_nonneg 2), sq (Real.exp _),
        ← Real.exp_add, show -β * (|(m : ℝ)| - (N : ℝ)) + -β * (|(m : ℝ)| - (N : ℝ)) =
          -2 * β * (|(m : ℝ)| - (N : ℝ)) by ring]
      ring

/-- Section 4.2: given a unitary operator `N_op` on $\ell^2(\mathbb{Z})$
satisfying the remainder decay bound with constant `c`, for any
$N \ge N_0(c, \alpha)$ there exists a unitary operator $\hat{\mathcal{U}}$ and unimodular
eigenvalues $d : \mathbb{Z} \to \mathbb{C}$ ($|d_j| = 1$, $d_k = e^{\frac{2\pi}{ih}k^2}$ for
$|k| > N$) such that $\hat{\mathcal{U}}^* \mathcal{N} \hat{\mathcal{U}} -
\tilde{\mathcal{M}}^{(0)} - \tilde{\mathcal{M}}^{(d)} = \tilde{\mathcal{M}}^{(c)}$ satisfies the
sharp four-regime decay estimate with exponent $\beta$ (see
`not_boxEmbed_approx_diag_decomp_two_beta` and `README.md#formalization-notes`). -/
theorem exists_unitary_approx_diag_decomp {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v h c : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hh : 0 < h)
    (hα : 3 ≤ α) (hc : 0 ≤ c)
    (N_op : SeqL2 →L[ℂ] SeqL2) (hN_unit : N_op ∈ unitary (SeqL2 →L[ℂ] SeqL2))
    (hN_rem : ∀ j k : ℤ, ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ ≤
      c * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)))
    {N : ℕ} (hN : blockApproxThreshold c α ≤ N) :
    ∃ (U_hat_op : SeqL2 →L[ℂ] SeqL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1),
      U_hat_op ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) ∧
      let tildeMc :=
        (ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op) -
          tildeM0 d hd - tildeMd V hV h N
      ∀ j k : ℤ,
        (((N : ℤ) < |j| ∧ (N : ℤ) < |k|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            tildeMcConst c_v h c α * Real.exp (-β * |(j - k : ℝ)|) /
              (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1))) ∧
        ((|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            tildeMcConst c_v h c α * Real.exp (-β * (|(j : ℝ)| - (N : ℝ))) /
              (japaneseBracket j) ^ 2) ∧
        ((|j| ≤ (N : ℤ) ∧ (N : ℤ) < |k|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            tildeMcConst c_v h c α * Real.exp (-β * (|(k : ℝ)| - (N : ℝ))) /
              (japaneseBracket k) ^ 2) ∧
        ((|j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ)) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            tildeMcConst c_v h c α / (N + 1 : ℝ) ^ 2) := by
  obtain ⟨U, hU⟩ := exists_unitary_block_approx hV hh hα hc N_op hN_unit hN_rem hN
  obtain ⟨U_hat, D_diag, hD_norm, hU_diag⟩ := exists_unitary_diagonalization U
  let U_hat_op : SeqL2 →L[ℂ] SeqL2 :=
    boxEmbedCLM N (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ)
  let d : ℤ → ℂ := fun j ↦
    if hj : |j| ≤ (N : ℤ) then D_diag ⟨j, hj⟩
    else Complex.exp (((2 * Real.pi : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ)))
  have hd : ∀ j : ℤ, ‖d j‖ = 1 := fun j ↦ by
    dsimp only [d]
    split_ifs with hj
    · exact hD_norm ⟨j, hj⟩
    · have h1 : Complex.exp (((2 * Real.pi : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ))) =
          freePhase h (2 * Real.pi) j := by rw [freePhase_def]; push_cast; rfl
      rw [h1, norm_freePhase hh]
  refine ⟨U_hat_op, d, hd, boxEmbedCLM_mem_unitary N U_hat, ?_, ?_⟩
  · intro k hk
    dsimp only [d]
    exact dite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hk)
  intro tildeMc j k
  let C_tilde : ℝ := tildeMcConst c_v h c α
  have hC_tilde : 0 ≤ C_tilde := tildeMcConst_nonneg hV.cv_nonneg hh hc α
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hj, hk⟩
    have hj_not : ¬(|j| ≤ (N : ℤ)) := not_le.mpr hj
    have hk_not : ¬(|k| ≤ (N : ℤ)) := not_le.mpr hk
    have h_N_eq :
        seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op)) j k =
          seqMatrixEntry N_op j k := by
      rw [seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_gt _ _ hj_not,
        seqMatrixEntry_comp_boxEmbedCLM_of_gt _ _ _ hk_not]
    have h_m0_eq : seqMatrixEntry (tildeM0 d hd) j k = seqMatrixEntry (monodromyM0 h) j k := by
      rw [seqMatrixEntry_tildeM0, seqMatrixEntry_monodromyM0]
      dsimp only [d]; simp only [hj_not, ↓reduceDIte]
      split_ifs with hjk
      · subst hjk; rfl
      · rfl
    have h_md_eq : seqMatrixEntry (tildeMd V hV h N) j k =
        seqMatrixEntry (monodromyMd V hV h) j k := by
      rw [seqMatrixEntry_tildeMd]; simp [hj_not]
    have h_sub_eq : seqMatrixEntry tildeMc j k =
        seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k := by
      dsimp only [tildeMc]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, h_N_eq, h_m0_eq, h_md_eq,
        seqMatrixEntry_sub, seqMatrixEntry_sub]
    rw [h_sub_eq]
    refine (hN_rem j k).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
        (japaneseBracket_pow_pos _ _).le))
    dsimp only [C_tilde, tildeMcConst]
    linarith [mul_nonneg hc (Real.sqrt_nonneg (convConst 2)),
      mul_nonneg (blockApproxConst_nonneg hV.cv_nonneg hh hc α) (convConst_nonneg 2)]
  · rintro ⟨hk, hj⟩
    have hj_not : ¬(|j| ≤ (N : ℤ)) := not_le.mpr hj
    have hjk_ne : j ≠ k := fun heq ↦ hj_not (heq ▸ hk)
    have h_N_eq :
        seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op)) j k =
          ∑ k' : SymmBox N,
            seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k'.1 *
              (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩ := by
      rw [seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_gt _ _ hj_not,
        seqMatrixEntry_comp_boxEmbedCLM_of_le _ _ _ hk]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      have h_m0 : seqMatrixEntry (monodromyM0 h) j k'.1 = 0 := by
        have hne : j ≠ k'.1 := fun heq ↦ hj_not (heq ▸ k'.2)
        rw [seqMatrixEntry_monodromyM0]; simp [hne]
      have h_md : seqMatrixEntry (monodromyMd V hV h) j k'.1 = 0 := by
        have hne : j ≠ -k'.1 := fun heq ↦ hj_not (by rw [heq, abs_neg]; exact k'.2)
        rw [seqMatrixEntry_monodromyMd]; simp [hne]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, h_m0, h_md, sub_zero, sub_zero]
    have h_sub_eq : seqMatrixEntry tildeMc j k =
        ∑ k' : SymmBox N,
          seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k'.1 *
            (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩ := by
      dsimp only [tildeMc]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, h_N_eq, seqMatrixEntry_tildeM0,
        seqMatrixEntry_tildeMd_eq_zero_of_le_right hV h N hk]
      simp [hjk_ne]
    rw [h_sub_eq]
    have h_norm_sq := norm_sum_mul_unitary_col_sq_le U_hat ⟨k, hk⟩
      (fun k' ↦ seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k'.1)
    have h_sum_sq := symmBox_strip_sq_sum_le hα hV.beta_nonneg N j
      (fun k' ↦ ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k'.1‖)
      (fun _ ↦ norm_nonneg _) (fun k' ↦ hN_rem j k'.1)
    have h_norm_le := le_of_sq_le_sq (h_norm_sq.trans h_sum_sq)
      (div_nonneg (mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
        (japaneseBracket_pow_pos _ 2).le)
    refine h_norm_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (japaneseBracket_pow_pos _ 2).le)
    dsimp only [C_tilde, tildeMcConst]
    linarith [mul_nonneg (blockApproxConst_nonneg hV.cv_nonneg hh hc α) (convConst_nonneg 2)]
  · rintro ⟨hj, hk⟩
    have hk_not : ¬(|k| ≤ (N : ℤ)) := not_le.mpr hk
    have hjk_ne : j ≠ k := fun heq ↦ hk_not (heq ▸ hj)
    have h_N_eq :
        seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op)) j k =
          ∑ j' : SymmBox N,
            star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
              seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j'.1 k := by
      rw [seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_le _ _ hj]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [seqMatrixEntry_comp_boxEmbedCLM_of_gt _ _ _ hk_not]
      have h_m0 : seqMatrixEntry (monodromyM0 h) j'.1 k = 0 := by
        have hne : j'.1 ≠ k := fun heq ↦ hk_not (heq ▸ j'.2)
        rw [seqMatrixEntry_monodromyM0]; simp [hne]
      have h_md : seqMatrixEntry (monodromyMd V hV h) j'.1 k = 0 := by
        have hne : j'.1 ≠ -k := fun heq ↦ hk_not (by
          have hle := j'.2; rw [heq, abs_neg] at hle; exact hle)
        rw [seqMatrixEntry_monodromyMd]; simp [hne]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, h_m0, h_md, sub_zero, sub_zero]
    have h_sub_eq : seqMatrixEntry tildeMc j k =
        ∑ j' : SymmBox N,
          star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
            seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j'.1 k := by
      dsimp only [tildeMc]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, h_N_eq, seqMatrixEntry_tildeM0,
        seqMatrixEntry_tildeMd_eq_zero_of_le_left hV h N hj]
      simp [hjk_ne]
    rw [h_sub_eq]
    have h_norm_sq := norm_sum_star_unitary_col_mul_sq_le U_hat ⟨j, hj⟩
      (fun j' ↦ seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j'.1 k)
    have h_sum_sq := symmBox_strip_sq_sum_le hα hV.beta_nonneg N k
      (fun j' ↦ ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j'.1 k‖)
      (fun _ ↦ norm_nonneg _) (fun j' ↦ by
        simpa only [abs_sub_comm (j'.1 : ℝ) (k : ℝ), japaneseBracket_sub_comm j'.1 k,
          mul_comm (japaneseBracket j'.1) (japaneseBracket k)] using hN_rem j'.1 k)
    have h_norm_le := le_of_sq_le_sq (h_norm_sq.trans h_sum_sq)
      (div_nonneg (mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
        (japaneseBracket_pow_pos _ 2).le)
    refine h_norm_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (japaneseBracket_pow_pos _ 2).le)
    dsimp only [C_tilde, tildeMcConst]
    linarith [mul_nonneg (blockApproxConst_nonneg hV.cv_nonneg hh hc α) (convConst_nonneg 2)]
  · rintro ⟨hj, hk⟩
    have h_N_eq :
        seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op)) j k =
          ∑ j' : SymmBox N, ∑ k' : SymmBox N,
            star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
              seqMatrixEntry N_op j'.1 k'.1 *
              (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩ := by
      rw [seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_le _ _ hj]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [seqMatrixEntry_comp_boxEmbedCLM_of_le _ _ _ hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k' _ ↦ by ring
    let W' : SymmBox N → SymmBox N → ℂ := fun j' k' ↦
      seqMatrixEntry N_op j'.1 k'.1 - (U : Matrix (SymmBox N) (SymmBox N) ℂ) j' k'
    have h_diag_term :
        (∑ j' : SymmBox N, ∑ k' : SymmBox N,
          star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
            (U : Matrix (SymmBox N) (SymmBox N) ℂ) j' k' *
            (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩) =
          seqMatrixEntry (tildeM0 d hd) j k := by
      have hmat := congr_fun (congr_fun hU_diag ⟨j, hj⟩) ⟨k, hk⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hmat
      rw [seqMatrixEntry_tildeM0]; dsimp only [d]; simp only [hj, ↓reduceDIte]
      have hsum_eq :
          (∑ j' : SymmBox N, ∑ k' : SymmBox N,
            star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
              (U : Matrix (SymmBox N) (SymmBox N) ℂ) j' k' *
              (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩) =
          ∑ x : SymmBox N,
            (∑ x_1 : SymmBox N,
              star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) x_1 ⟨j, hj⟩) *
                (U : Matrix (SymmBox N) (SymmBox N) ℂ) x_1 x) *
              (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) x ⟨k, hk⟩ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k' _ ↦ by rw [Finset.sum_mul]
      rw [hsum_eq, hmat]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne_sub : (⟨j, hj⟩ : SymmBox N) ≠ ⟨k, hk⟩ := fun h ↦ hjk (congr_arg Subtype.val h)
        simp [hjk, hne_sub]
    have h_sub_eq : seqMatrixEntry tildeMc j k =
        ∑ j' : SymmBox N,
          star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
            (∑ k' : SymmBox N, W' j' k' *
              (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩) := by
      dsimp only [tildeMc]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, h_N_eq, seqMatrixEntry_tildeMd,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hj, hk⟩ hnot), sub_zero, ← h_diag_term]
      have hsplit :
          (∑ j' : SymmBox N, ∑ k' : SymmBox N,
            star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
              seqMatrixEntry N_op j'.1 k'.1 *
              (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩) =
          (∑ j' : SymmBox N, ∑ k' : SymmBox N,
            star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
              (U : Matrix (SymmBox N) (SymmBox N) ℂ) j' k' *
              (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩) +
          (∑ j' : SymmBox N, ∑ k' : SymmBox N,
            star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) *
              (W' j' k' * (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k' _ ↦ by dsimp only [W']; ring
      rw [hsplit, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun j' _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h_sub_eq]
    let c_w : ℝ := blockApproxConst c_v h c α
    have hc_w : 0 ≤ c_w := blockApproxConst_nonneg hV.cv_nonneg hh hc α
    let Q : SymmBox N → ℂ := fun j' ↦
      ∑ k' : SymmBox N, W' j' k' * (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' ⟨k, hk⟩
    have hQ_sq : ∀ j' : SymmBox N,
        ‖Q j'‖ ^ 2 ≤ (c_w ^ 2 * convConst 2) / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4) := by
      intro j'
      have hW_pt : ∀ k' : SymmBox N,
          ‖W' j' k'‖ ^ 2 ≤
            (c_w ^ 2 / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4)) *
              (1 / ((japaneseBracket (j'.1 - k'.1)) ^ 2 * (japaneseBracket k'.1) ^ 2)) := by
        intro k'
        have hW_norm : ‖W' j' k'‖ ≤
            c_w * Real.exp (-β * |(j'.1 - k'.1 : ℝ)|) /
              (japaneseBracket j'.1 * japaneseBracket k'.1 * (N + 1 : ℝ) ^ 2 *
                (japaneseBracket (j'.1 - k'.1)) ^ (α - 1)) := by
          simpa only [W', norm_sub_rev] using hU j' k'
        have hexp_le : Real.exp (-β * |(j'.1 - k'.1 : ℝ)|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (j'.1 - k'.1 : ℝ)])
        have hpow_ge : (japaneseBracket (j'.1 - k'.1)) ^ 2 ≤
            ((japaneseBracket (j'.1 - k'.1)) ^ (α - 1)) ^ 2 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
        have hW_le' : ‖W' j' k'‖ ≤
            c_w / (japaneseBracket j'.1 * japaneseBracket k'.1 * (N + 1 : ℝ) ^ 2 *
              (japaneseBracket (j'.1 - k'.1)) ^ (α - 1)) :=
          hW_norm.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hc_w hexp_le)
            (mul_nonneg (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le
              (japaneseBracket_pos _).le) (sq_nonneg _)) (japaneseBracket_pow_pos _ _).le))
        refine (pow_le_pow_left₀ (norm_nonneg _) hW_le' 2).trans ?_
        rw [div_pow]
        have hden_pos : 0 < (japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4 *
            ((japaneseBracket (j'.1 - k'.1)) ^ 2 * (japaneseBracket k'.1) ^ 2) :=
          mul_pos (mul_pos (japaneseBracket_pow_pos _ 2) (by positivity))
            (mul_pos (japaneseBracket_pow_pos _ 2) (japaneseBracket_pow_pos _ 2))
        have hden_le : (japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4 *
            ((japaneseBracket (j'.1 - k'.1)) ^ 2 * (japaneseBracket k'.1) ^ 2) ≤
            (japaneseBracket j'.1 * japaneseBracket k'.1 * (N + 1 : ℝ) ^ 2 *
              (japaneseBracket (j'.1 - k'.1)) ^ (α - 1)) ^ 2 := by
          rw [show (japaneseBracket j'.1 * japaneseBracket k'.1 * (N + 1 : ℝ) ^ 2 *
              (japaneseBracket (j'.1 - k'.1)) ^ (α - 1)) ^ 2 =
              (japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4 *
                (((japaneseBracket (j'.1 - k'.1)) ^ (α - 1)) ^ 2 *
                  (japaneseBracket k'.1) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_ge (japaneseBracket_pow_pos _ 2).le)
            (mul_nonneg (japaneseBracket_pow_pos _ 2).le (by positivity))
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        refine (div_le_div_of_nonneg_left (sq_nonneg c_w) hden_pos hden_le).trans_eq ?_
        field_simp [japaneseBracket_ne_zero j'.1, japaneseBracket_ne_zero k'.1,
          japaneseBracket_ne_zero (j'.1 - k'.1), hN1]
      have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
      calc
        ‖Q j'‖ ^ 2 ≤ ∑ k' : SymmBox N, ‖W' j' k'‖ ^ 2 :=
          norm_sum_mul_unitary_col_sq_le U_hat ⟨k, hk⟩ (fun k' ↦ W' j' k')
        _ ≤ ∑ k' : SymmBox N,
              (c_w ^ 2 / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4)) *
                (1 / ((japaneseBracket (j'.1 - k'.1)) ^ 2 * (japaneseBracket k'.1) ^ 2)) :=
            Finset.sum_le_sum fun k' _ ↦ hW_pt k'
        _ = (c_w ^ 2 / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4)) *
              ∑ k' : SymmBox N,
                1 / ((japaneseBracket (j'.1 - k'.1)) ^ 2 * (japaneseBracket k'.1) ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (c_w ^ 2 / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4)) *
              (convConst 2 / (japaneseBracket j'.1) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_symmBox_inv_jb_pair_le N j'.1)
              (div_nonneg (sq_nonneg c_w)
                (mul_nonneg (japaneseBracket_pow_pos _ 2).le (by positivity)))
        _ ≤ (c_w ^ 2 * convConst 2) / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4) := by
            have h1_le : (1 : ℝ) ≤ (japaneseBracket j'.1) ^ 2 :=
              one_le_pow₀ (one_le_japaneseBracket j'.1)
            have hden_pos : 0 < (japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4 :=
              mul_pos (japaneseBracket_pow_pos _ 2) (by positivity)
            calc
              (c_w ^ 2 / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4)) *
                  (convConst 2 / (japaneseBracket j'.1) ^ 2)
                = (c_w ^ 2 * convConst 2) /
                    ((japaneseBracket j'.1) ^ 2 *
                      ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4)) := by
                  field_simp [japaneseBracket_ne_zero j'.1, hN1]
              _ ≤ (c_w ^ 2 * convConst 2) /
                    (1 * ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4)) :=
                  div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg c_w) (convConst_nonneg 2))
                    (mul_pos zero_lt_one hden_pos) (mul_le_mul_of_nonneg_right h1_le hden_pos.le)
              _ = (c_w ^ 2 * convConst 2) / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4) := by
                  ring
    have hS_sq :
        ‖∑ j' : SymmBox N,
          star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) * Q j'‖ ^ 2 ≤
          ((c_w * convConst 2) / (N + 1 : ℝ) ^ 2) ^ 2 := by
      have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
      calc
        ‖∑ j' : SymmBox N,
            star ((U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) j' ⟨j, hj⟩) * Q j'‖ ^ 2
          ≤ ∑ j' : SymmBox N, ‖Q j'‖ ^ 2 :=
            norm_sum_star_unitary_col_mul_sq_le U_hat ⟨j, hj⟩ Q
        _ ≤ ∑ j' : SymmBox N,
              (c_w ^ 2 * convConst 2) / ((japaneseBracket j'.1) ^ 2 * (N + 1 : ℝ) ^ 4) :=
            Finset.sum_le_sum fun j' _ ↦ hQ_sq j'
        _ = ((c_w ^ 2 * convConst 2) / (N + 1 : ℝ) ^ 4) *
              ∑ j' : SymmBox N, 1 / (japaneseBracket j'.1) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            field_simp [japaneseBracket_ne_zero j'.1, hN1]
        _ ≤ ((c_w ^ 2 * convConst 2) / (N + 1 : ℝ) ^ 4) * convConst 2 :=
            mul_le_mul_of_nonneg_left (sum_symmBox_inv_jb_sq_le N)
              (div_nonneg (mul_nonneg (sq_nonneg c_w) (convConst_nonneg 2)) (by positivity))
        _ = ((c_w * convConst 2) / (N + 1 : ℝ) ^ 2) ^ 2 := by field_simp [hN1]
    have h_norm_le := le_of_sq_le_sq hS_sq
      (div_nonneg (mul_nonneg hc_w (convConst_nonneg 2)) (by positivity))
    refine h_norm_le.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    dsimp only [C_tilde, tildeMcConst, c_w]
    linarith [add_nonneg hc (mul_nonneg hc (Real.sqrt_nonneg (convConst 2)))]

/-! ### 4. Counterexample to the $2\beta$ outer decay exponent in -/

section TwoBetaCounterexample

open scoped ENNReal

private noncomputable def step2CosPotential (x : AddCircle (2 * Real.pi)) (_t : ℝ) : ℝ :=
  (fourier 1 x).re

private lemma spatialFourierCoeff_step2CosPotential (k : ℤ) (t : ℝ) :
    spatialFourierCoeff step2CosPotential k t =
      if k = 1 ∨ k = -1 then (1 / 2 : ℂ) else 0 := by
  have hre (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by apply Complex.ext <;> simp
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ (step2CosPotential x t : ℂ)) =
      (1 / 2 : ℂ) • ⇑(fourier (T := 2 * Real.pi) 1) +
        (1 / 2 : ℂ) • ⇑(fourier (T := 2 * Real.pi) (-1)) := by
    ext x
    simp only [step2CosPotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hre (fourier 1 x), ← fourier_neg]
    ring
  have hint (m : ℤ) : Integrable ((1 / 2 : ℂ) • ⇑(fourier (T := 2 * Real.pi) m))
      AddCircle.haarAddCircle :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.smul _
  rw [spatialFourierCoeff_def, hfun, congr_fun (fourierCoeff.add (hint 1) (hint (-1))) k,
    Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul, fourierCoeff_fourier,
    fourierCoeff_fourier]
  rcases eq_or_ne k 1 with rfl | hk1
  · simp [Pi.single_eq_same]
  · rcases eq_or_ne k (-1) with rfl | hkm1
    · simp [Pi.single_eq_same]
    · simp [hk1, hkm1, Pi.single_eq_of_ne]

private lemma step2_periodicCGammaNorm_const_le (γ : ℕ) (c : ℂ) :
    periodicCGammaNorm γ (fun _ : ℝ ↦ c) ≤ ‖c‖ := by
  refine periodicCGammaNorm_le_of_forall_le fun r _ t _ ↦ ?_
  cases r with
  | zero => simp [iteratedDeriv_zero]
  | succ m =>
    rw [iteratedDeriv_succ']
    have hdz : deriv (fun _ : ℝ ↦ c) = 0 := by ext s; simp
    rw [hdz]; simp

private lemma isSmoothPotential_step2CosPotential :
    step2CosPotential 0 0 = 1 ∧ HasZeroSpatialMean step2CosPotential ∧
      IsSmoothPotential step2CosPotential 3 2 1 (Real.exp 1 * 8) := by
  refine ⟨by simp [step2CosPotential], ?_, ?_⟩
  · rw [hasZeroSpatialMean_iff]; intro t; rw [spatialFourierCoeff_step2CosPotential]; simp
  · have hfn (k : ℤ) : spatialFourierCoeff step2CosPotential k =
        if k = 1 ∨ k = -1 then (fun _ : ℝ ↦ (1 / 2 : ℂ)) else 0 := by
      ext t; rw [spatialFourierCoeff_step2CosPotential]; split_ifs <;> rfl
    refine
      { beta_nonneg := zero_le_one
        cv_nonneg := by positivity
        continuous_space := fun _ ↦ Complex.continuous_re.comp (fourier 1).continuous
        periodic_time := fun _ _ ↦ rfl
        contDiff_fourier := fun k ↦ by rw [hfn k]; split_ifs <;> exact contDiff_const
        fourier_bound := fun k ↦ ?_ }
    rw [hfn k]
    split_ifs with hk
    · have hk_abs : |(k : ℝ)| = 1 := by rcases hk with rfl | rfl <;> simp
      have hk_jb : japaneseBracket k = 2 := by rw [japaneseBracket_def, hk_abs]; norm_num
      have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrhs : Real.exp 1 * 8 * Real.exp (-1 * |(k : ℝ)|) / (japaneseBracket k) ^ 3 = 1 := by
        rw [hk_abs, hk_jb, mul_one]
        linear_combination hexp
      rw [hrhs]
      exact (step2_periodicCGammaNorm_const_le 2 (1 / 2 : ℂ)).trans (by norm_num)
    · refine (step2_periodicCGammaNorm_const_le 2 0).trans ?_
      rw [norm_zero]
      exact div_nonneg (by positivity) (japaneseBracket_pow_pos k 3).le

private lemma monodromyMd_step2CosPotential_eq_zero :
    monodromyMd step2CosPotential isSmoothPotential_step2CosPotential.2.2 1 = 0 := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_monodromyMd, seqMatrixEntry_zero]
  split_ifs with hjk
  · have hzero : (fun τ : ℝ ↦ spatialFourierCoeff step2CosPotential (-(2 * k)) τ) =
        fun _ ↦ 0 := funext fun τ ↦ by
      rw [spatialFourierCoeff_step2CosPotential]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    simp only [neg_mul, hzero, intervalIntegral.integral_zero, mul_zero]
  · rfl

private lemma tildeMd_step2CosPotential_eq_zero (N : ℕ) :
    tildeMd step2CosPotential isSmoothPotential_step2CosPotential.2.2 1 N = 0 := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_tildeMd, monodromyMd_step2CosPotential_eq_zero, seqMatrixEntry_zero, ite_self]

/-- At $h = 1$, every free-propagator mode $\exp(2\pi k^2 / i) = \exp(-2\pi i k^2)$ equals $1$,
so `monodromyM0 1` is the identity operator on `SeqL2`. -/
theorem monodromyM0_one_eq_id : monodromyM0 1 = ContinuousLinearMap.id ℂ SeqL2 := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_monodromyM0, seqMatrixEntry_id]
  split_ifs with hjk
  · simp only [Complex.ofReal_one, mul_one]
    have hexp : (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / Complex.I) =
        ((-(k ^ 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [div_mul_cancel₀ _ Complex.I_ne_zero]
      push_cast
      calc
        (2 * Real.pi : ℂ) * (k : ℂ) ^ 2 = -((k : ℂ) ^ 2 * (2 * Real.pi) * (-1)) := by ring
        _ = -((k : ℂ) ^ 2 * (2 * Real.pi) * (Complex.I * Complex.I)) := by rw [Complex.I_mul_I]
        _ = -(k : ℂ) ^ 2 * (2 * ↑Real.pi * Complex.I) * Complex.I := by ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  · rfl

private noncomputable def step2RawCoord (k : ℤ) : ℝ :=
  if 1 ≤ k then Real.exp (-(k : ℝ)) / (japaneseBracket k) ^ 3 else 0

private lemma step2RawCoord_nonneg (k : ℤ) : 0 ≤ step2RawCoord k := by
  dsimp only [step2RawCoord]; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (japaneseBracket_pow_pos k 3).le
  · exact le_rfl

private lemma step2RawCoord_le_inv_jb_sq (k : ℤ) :
    step2RawCoord k ≤ 1 / (japaneseBracket k) ^ 2 := by
  dsimp only [step2RawCoord]; split_ifs with hk
  · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
    exact div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (by linarith))
      (japaneseBracket_pow_pos k 2) (pow_le_pow_right₀ (one_le_japaneseBracket k) (by omega))
  · exact div_nonneg zero_le_one (japaneseBracket_pow_pos k 2).le

private lemma memℓp_step2RawCoord : Memℓp (fun k : ℤ ↦ (step2RawCoord k : ℂ)) 2 := by
  have hmaj : Summable (fun k : ℤ ↦ (1 / (japaneseBracket k) ^ 2) ^ 2) :=
    (summable_inv_japaneseBracket_pow (n := 4) (by omega)).congr fun k ↦ by ring
  have hsum : Summable (fun k : ℤ ↦ ‖(step2RawCoord k : ℂ)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (step2RawCoord_nonneg k)]
      exact pow_le_pow_left₀ (step2RawCoord_nonneg k) (step2RawCoord_le_inv_jb_sq k) 2) hmaj
  exact memℓp_gen (hsum.congr fun _ ↦ by norm_cast)

private noncomputable def step2RawSeq : SeqL2 :=
  ⟨fun k : ℤ ↦ (step2RawCoord k : ℂ), memℓp_step2RawCoord⟩

private lemma step2RawSeq_norm_pos : 0 < ‖step2RawSeq‖ := by
  rw [norm_pos_iff]; intro hzero
  have h1 : (step2RawCoord 1 : ℂ) = 0 := by change (step2RawSeq : ℤ → ℂ) 1 = 0; rw [hzero]; rfl
  rw [Complex.ofReal_eq_zero] at h1; dsimp only [step2RawCoord] at h1
  simp only [le_refl, ↓reduceIte, Int.cast_one] at h1
  linarith [div_pos (Real.exp_pos (-1)) (japaneseBracket_pow_pos 1 3)]

private noncomputable def step2Mu : ℝ := ‖step2RawSeq‖⁻¹
private lemma step2Mu_pos : 0 < step2Mu := inv_pos.mpr step2RawSeq_norm_pos
private noncomputable def step2UnitVec : SeqL2 := (step2Mu : ℂ) • step2RawSeq

private lemma step2UnitVec_apply (k : ℤ) :
    step2UnitVec k = ((step2Mu * step2RawCoord k : ℝ) : ℂ) :=
  (Complex.ofReal_mul step2Mu (step2RawCoord k)).symm

private lemma star_step2UnitVec_apply (k : ℤ) : star (step2UnitVec k) = step2UnitVec k := by
  rw [step2UnitVec_apply, RCLike.star_def, Complex.conj_ofReal]

private lemma step2UnitVec_zero : step2UnitVec 0 = 0 := by
  rw [step2UnitVec_apply]; simp [step2RawCoord]

private lemma inner_step2UnitVec_self : ⟪step2UnitVec, step2UnitVec⟫_ℂ = 1 := by
  have hnorm : ‖step2UnitVec‖ = 1 := by
    rw [step2UnitVec, norm_smul, Complex.norm_of_nonneg step2Mu_pos.le, step2Mu,
      inv_mul_cancel₀ step2RawSeq_norm_pos.ne']
  rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num

private noncomputable def rankOneSeqCLM (a b : SeqL2) : SeqL2 →L[ℂ] SeqL2 :=
  (innerSL ℂ a).smulRight b

private lemma rankOneSeqCLM_apply (a b x : SeqL2) : rankOneSeqCLM a b x = ⟪a, x⟫_ℂ • b := rfl

private lemma adjoint_rankOneSeqCLM (a b : SeqL2) :
    ContinuousLinearMap.adjoint (rankOneSeqCLM a b) = rankOneSeqCLM b a := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rankOneSeqCLM_apply, rankOneSeqCLM_apply,
    inner_smul_right, inner_smul_left, inner_conj_symm]; ring

private lemma seqMatrixEntry_rankOneSeqCLM (a b : SeqL2) (j k : ℤ) :
    seqMatrixEntry (rankOneSeqCLM a b) j k = b j * star (a k) := by
  rw [seqMatrixEntry_def, rankOneSeqCLM_apply, inner_smul_right, inner_seqBasis_left,
    inner_seqBasis_right]; ring

private lemma norm_seqMatrixEntry_rankOneSeqCLM_le {a b : SeqL2} {Ca Cb : ℝ} (hCa : 0 ≤ Ca)
    (ha : ∀ m : ℤ, ‖a m‖ ≤ Ca * Real.exp (-|(m : ℝ)|) / (japaneseBracket m) ^ 3)
    (hb : ∀ m : ℤ, ‖b m‖ ≤ Cb * Real.exp (-|(m : ℝ)|) / (japaneseBracket m) ^ 3) (j k : ℤ) :
    ‖seqMatrixEntry (rankOneSeqCLM a b) j k‖ ≤
      (Ca * Cb) * Real.exp (-1 * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ 2) := by
  have hCb : 0 ≤ Cb := by
    have h0 := hb 0
    simp only [Int.cast_zero, abs_zero, neg_zero, Real.exp_zero, mul_one, japaneseBracket_zero,
      one_pow, div_one] at h0
    exact (norm_nonneg _).trans h0
  rw [seqMatrixEntry_rankOneSeqCLM, norm_mul, norm_star]
  have hprod := mul_le_mul (hb j) (ha k) (norm_nonneg _)
    (div_nonneg (mul_nonneg hCb (Real.exp_pos _).le) (japaneseBracket_pow_pos j 3).le)
  have hexp_le : Real.exp (-|(j : ℝ)|) * Real.exp (-|(k : ℝ)|) ≤
      Real.exp (-1 * |(j - k : ℝ)|) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have htri : |(j - k : ℝ)| ≤ |(j : ℝ)| + |(k : ℝ)| := by
      simpa only [Int.cast_sub] using abs_sub (j : ℝ) (k : ℝ)
    linarith
  have hjb_le : japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ 2 ≤
      (japaneseBracket j) ^ 3 * (japaneseBracket k) ^ 3 := by
    have hsq := pow_le_pow_left₀ (japaneseBracket_pos _).le (japaneseBracket_sub_le_mul j k) 2
    exact (mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (japaneseBracket_pos j).le (japaneseBracket_pos k).le)).trans_eq (by ring)
  refine hprod.trans ((by ring :
    (Cb * Real.exp (-|(j : ℝ)|) / (japaneseBracket j) ^ 3) *
      (Ca * Real.exp (-|(k : ℝ)|) / (japaneseBracket k) ^ 3) =
      ((Ca * Cb) * (Real.exp (-|(j : ℝ)|) * Real.exp (-|(k : ℝ)|))) /
        ((japaneseBracket j) ^ 3 * (japaneseBracket k) ^ 3)).trans_le ?_)
  exact div_le_div₀ (mul_nonneg (mul_nonneg hCa hCb) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCa hCb))
    (mul_pos (mul_pos (japaneseBracket_pos j) (japaneseBracket_pos k))
      (japaneseBracket_pow_pos (j - k) 2)) hjb_le

private lemma norm_seqBasis_zero_le (m : ℤ) :
    ‖seqBasis 0 m‖ ≤ 1 * Real.exp (-|(m : ℝ)|) / (japaneseBracket m) ^ 3 := by
  rw [seqBasis_apply]; split_ifs with hm
  · subst hm; simp
  · rw [norm_zero]; exact div_nonneg (by positivity) (japaneseBracket_pow_pos m 3).le

private lemma norm_step2UnitVec_le (m : ℤ) :
    ‖step2UnitVec m‖ ≤ step2Mu * Real.exp (-|(m : ℝ)|) / (japaneseBracket m) ^ 3 := by
  rw [step2UnitVec_apply, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg step2Mu_pos.le (step2RawCoord_nonneg m))]
  dsimp only [step2RawCoord]; split_ifs with hm
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ m by omega)
    rw [abs_of_nonneg hm0, mul_div_assoc]
  · rw [mul_zero]
    exact div_nonneg (mul_nonneg step2Mu_pos.le (Real.exp_pos _).le)
      (japaneseBracket_pow_pos m 3).le

private noncomputable def step2CounterexampleOp : SeqL2 →L[ℂ] SeqL2 :=
  1 - rankOneSeqCLM (seqBasis 0) (seqBasis 0) - rankOneSeqCLM step2UnitVec step2UnitVec -
    rankOneSeqCLM step2UnitVec (seqBasis 0) + rankOneSeqCLM (seqBasis 0) step2UnitVec

private lemma adjoint_step2CounterexampleOp :
    ContinuousLinearMap.adjoint step2CounterexampleOp =
      1 - rankOneSeqCLM (seqBasis 0) (seqBasis 0) - rankOneSeqCLM step2UnitVec step2UnitVec -
        rankOneSeqCLM (seqBasis 0) step2UnitVec + rankOneSeqCLM step2UnitVec (seqBasis 0) := by
  dsimp only [step2CounterexampleOp]
  rw [map_add, map_sub, map_sub, map_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id, adjoint_rankOneSeqCLM, adjoint_rankOneSeqCLM,
    adjoint_rankOneSeqCLM, adjoint_rankOneSeqCLM, ← ContinuousLinearMap.one_def]

private lemma step2CounterexampleOp_mem_unitary :
    step2CounterexampleOp ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  have he00 : ⟪seqBasis 0, seqBasis 0⟫_ℂ = 1 := by rw [inner_seqBasis]; simp
  have hvv : ⟪step2UnitVec, step2UnitVec⟫_ℂ = 1 := inner_step2UnitVec_self
  have hev : ⟪seqBasis 0, step2UnitVec⟫_ℂ = 0 := by rw [inner_seqBasis_left, step2UnitVec_zero]
  have hve : ⟪step2UnitVec, seqBasis 0⟫_ℂ = 0 := by
    rw [inner_seqBasis_right, step2UnitVec_zero, star_zero]
  constructor <;>
    · ext x : 1
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self,
        adjoint_step2CounterexampleOp]
      dsimp only [step2CounterexampleOp]
      simp only [add_apply, sub_apply, one_apply_eq_self, rankOneSeqCLM_apply, inner_add_right,
        inner_sub_right, inner_smul_right, he00, hvv, hev, hve, mul_one, mul_zero, add_zero,
        sub_zero]
      module

private noncomputable def step2RemConst : ℝ := (1 + step2Mu) ^ 2
private lemma step2RemConst_pos : 0 < step2RemConst := by
  dsimp only [step2RemConst]; have := step2Mu_pos; positivity

private lemma norm_seqMatrixEntry_step2CounterexampleOp_rem_le (j k : ℤ) :
    ‖seqMatrixEntry
        (step2CounterexampleOp - monodromyM0 1 -
          monodromyMd step2CosPotential isSmoothPotential_step2CosPotential.2.2 1) j k‖ ≤
      step2RemConst * Real.exp (-1 * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (3 - 1)) := by
  rw [monodromyM0_one_eq_id, monodromyMd_step2CosPotential_eq_zero, sub_zero,
    ← ContinuousLinearMap.one_def]
  have heq : step2CounterexampleOp - 1 =
      (-rankOneSeqCLM (seqBasis 0) (seqBasis 0) - rankOneSeqCLM step2UnitVec step2UnitVec) +
        (-rankOneSeqCLM step2UnitVec (seqBasis 0) + rankOneSeqCLM (seqBasis 0) step2UnitVec) := by
    dsimp only [step2CounterexampleOp]; abel
  rw [heq, seqMatrixEntry_add, seqMatrixEntry_sub, seqMatrixEntry_add, seqMatrixEntry_neg,
    seqMatrixEntry_neg]
  have h1 := norm_seqMatrixEntry_rankOneSeqCLM_le zero_le_one norm_seqBasis_zero_le
    norm_seqBasis_zero_le j k
  have h2 := norm_seqMatrixEntry_rankOneSeqCLM_le step2Mu_pos.le norm_step2UnitVec_le
    norm_step2UnitVec_le j k
  have h3 := norm_seqMatrixEntry_rankOneSeqCLM_le step2Mu_pos.le norm_step2UnitVec_le
    norm_seqBasis_zero_le j k
  have h4 := norm_seqMatrixEntry_rankOneSeqCLM_le zero_le_one norm_seqBasis_zero_le
    norm_step2UnitVec_le j k
  refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq (by rw [norm_neg]))
    ((norm_add_le _ _).trans_eq (by rw [norm_neg])))).trans ?_
  refine (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq ?_
  dsimp only [step2RemConst, Nat.reduceSub]; ring

private lemma seqMatrixEntry_step2CounterexampleOp_of_gt {j k : ℤ} (hj : 1 ≤ j) (hjk : j ≠ k) :
    seqMatrixEntry step2CounterexampleOp j k =
      step2UnitVec j * ((if k = 0 then 1 else 0) - step2UnitVec k) := by
  have hstar0 : star (seqBasis 0 k) = if k = 0 then (1 : ℂ) else 0 := by
    rw [seqBasis_apply]; split_ifs <;> simp
  dsimp only [step2CounterexampleOp]
  rw [seqMatrixEntry_add, seqMatrixEntry_sub, seqMatrixEntry_sub, seqMatrixEntry_sub,
    seqMatrixEntry_one, seqMatrixEntry_rankOneSeqCLM, seqMatrixEntry_rankOneSeqCLM,
    seqMatrixEntry_rankOneSeqCLM, seqMatrixEntry_rankOneSeqCLM, star_step2UnitVec_apply,
    seqBasis_apply_of_ne (by omega : j ≠ 0), hstar0, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  ring

private lemma seqMatrixEntry_adjoint_step2CounterexampleOp_of_gt {j k : ℤ}
    (hj : 1 ≤ j) (hjk : j ≠ k) :
    seqMatrixEntry (ContinuousLinearMap.adjoint step2CounterexampleOp) j k =
      step2UnitVec j * (-((if k = 0 then 1 else 0) + step2UnitVec k)) := by
  have hstar0 : star (seqBasis 0 k) = if k = 0 then (1 : ℂ) else 0 := by
    rw [seqBasis_apply]; split_ifs <;> simp
  rw [adjoint_step2CounterexampleOp, seqMatrixEntry_add, seqMatrixEntry_sub, seqMatrixEntry_sub,
    seqMatrixEntry_sub, seqMatrixEntry_one, seqMatrixEntry_rankOneSeqCLM,
    seqMatrixEntry_rankOneSeqCLM, seqMatrixEntry_rankOneSeqCLM, seqMatrixEntry_rankOneSeqCLM,
    star_step2UnitVec_apply, seqBasis_apply_of_ne (by omega : j ≠ 0), hstar0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  ring

private lemma exists_large_nat_violating_two_beta (N : ℕ) {A B : ℝ} (hA : 0 < A) :
    ∃ m : ℕ, N + 1 < m ∧ B * ((m : ℝ) + 1) ^ 2 < A * Real.exp (m : ℝ) := by
  let M : ℝ := max B 0
  let m : ℕ := max (N + 2) (Nat.ceil (6 * M / A) + 1)
  refine ⟨m, by have : N + 2 ≤ m := le_max_left _ _; omega, ?_⟩
  have hexp : ((m : ℝ) + 1) ^ 2 * ((m : ℝ) / 6) < Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum; nlinarith [sq_nonneg (m : ℝ)]
  have hm_gt : 6 * M / A < (m : ℝ) := by
    have hm_ge : (Nat.ceil (6 * M / A) + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_max_right (N + 2) (Nat.ceil (6 * M / A) + 1)
    linarith [Nat.le_ceil (6 * M / A)]
  have hMA : M < A * ((m : ℝ) / 6) := by linarith [(div_lt_iff₀ hA).mp hm_gt]
  have hsq_pos : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_right (le_max_left B 0) hsq_pos.le).trans_lt
    ((mul_lt_mul_of_pos_right hMA hsq_pos).trans
      ((by ring : (A * ((m : ℝ) / 6)) * ((m : ℝ) + 1) ^ 2 =
        A * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) / 6))).trans_lt (mul_lt_mul_of_pos_left hexp hA)))

private lemma two_beta_rhs_lt_of_hm {m : ℕ} {c_tilde K D A : ℝ} (hD : (m : ℝ) + 1 ≤ D)
    (hm : max c_tilde 0 * Real.exp (2 * K) * ((m : ℝ) + 1) ^ 2 < A * Real.exp (m : ℝ)) :
    c_tilde * Real.exp (-2 * 1 * ((m : ℝ) - K)) / D <
      A * Real.exp (-(m : ℝ)) / ((m : ℝ) + 1) ^ 3 := by
  let B : ℝ := max c_tilde 0 * Real.exp (2 * K)
  have hm1_pos : 0 < (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrhs_le : c_tilde * Real.exp (-2 * 1 * ((m : ℝ) - K)) / D ≤
      B * Real.exp (-2 * (m : ℝ)) / ((m : ℝ) + 1) := by
    rw [show Real.exp (-2 * 1 * ((m : ℝ) - K)) =
        Real.exp (2 * K) * Real.exp (-2 * (m : ℝ)) by rw [← Real.exp_add]; congr 1; ring,
      ← mul_assoc]
    have hct : c_tilde * Real.exp (2 * K) * Real.exp (-2 * (m : ℝ)) ≤
        B * Real.exp (-2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left c_tilde 0) (Real.exp_pos _).le) (Real.exp_pos _).le
    exact (div_le_div_of_nonneg_right hct (lt_of_lt_of_le hm1_pos hD).le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (le_max_right c_tilde 0) (Real.exp_pos _).le) (Real.exp_pos _).le)
        hm1_pos hD)
  refine lt_of_le_of_lt hrhs_le ((div_lt_div_iff₀ hm1_pos (pow_pos hm1_pos 3)).mpr ?_)
  rw [show Real.exp (-(m : ℝ)) = Real.exp (m : ℝ) * Real.exp (-2 * (m : ℝ)) by
    rw [← Real.exp_add]; congr 1; ring]
  calc
    B * Real.exp (-2 * (m : ℝ)) * ((m : ℝ) + 1) ^ 3 =
        (B * ((m : ℝ) + 1) ^ 2) * (Real.exp (-2 * (m : ℝ)) * ((m : ℝ) + 1)) := by ring
    _ < (A * Real.exp (m : ℝ)) * (Real.exp (-2 * (m : ℝ)) * ((m : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right hm (mul_pos (Real.exp_pos _) hm1_pos)
    _ = A * (Real.exp (m : ℝ) * Real.exp (-2 * (m : ℝ))) * ((m : ℝ) + 1) := by ring

private lemma exists_col_mul_ne_zero {N : ℕ} (U_hat : Matrix.unitaryGroup (SymmBox N) ℂ)
    (w : SymmBox N → ℂ) (hw : w ⟨0, by simp⟩ ≠ 0) :
    ∃ k : SymmBox N,
      (∑ k' : SymmBox N, w k' * (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' k) ≠ 0 := by
  by_contra! hall
  let z0 : SymmBox N := ⟨0, by simp⟩
  let U_mat : Matrix (SymmBox N) (SymmBox N) ℂ := U_hat
  have hunit : U_mat * U_matᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U_hat.2
  have hzero : (∑ k : SymmBox N, (∑ k' : SymmBox N, w k' * U_mat k' k) * U_matᴴ k z0) = 0 := by
    simp [U_mat, hall]
  have heval : (∑ k : SymmBox N, (∑ k' : SymmBox N, w k' * U_mat k' k) * U_matᴴ k z0) = w z0 := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    calc
      (∑ x : SymmBox N, ∑ y : SymmBox N, w x * (U_mat x y * U_matᴴ y z0)) =
          ∑ x : SymmBox N, w x * ((U_mat * U_matᴴ) x z0) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, Matrix.mul_apply]
      _ = ∑ x : SymmBox N, w x * (1 : Matrix (SymmBox N) (SymmBox N) ℂ) x z0 := by rw [hunit]
      _ = w z0 := by simp [Matrix.one_apply]
  exact hw (heval.symm.trans hzero)

private lemma norm_step2UnitVec_natCast (m : ℕ) (hm : 1 ≤ m) :
    ‖step2UnitVec (m : ℤ)‖ = step2Mu * Real.exp (-(m : ℝ)) / ((m : ℝ) + 1) ^ 3 := by
  rw [step2UnitVec_apply, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg step2Mu_pos.le (step2RawCoord_nonneg (m : ℤ)))]
  dsimp only [step2RawCoord]
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm' h, japaneseBracket_natCast, Int.cast_natCast,
    mul_div_assoc]

private lemma exists_strip_entry_gt_two_beta {N : ℕ}
    (U_hat : Matrix.unitaryGroup (SymmBox N) ℂ) (M_op : SeqL2 →L[ℂ] SeqL2)
    (w : SymmBox N → ℂ) (hw0 : w ⟨0, by simp⟩ ≠ 0)
    (hM_factor : ∀ (m : ℕ), N + 1 < m → ∀ (k' : SymmBox N),
      seqMatrixEntry M_op (m : ℤ) k'.1 = step2UnitVec (m : ℤ) * w k')
    (c_tilde : ℝ) :
    let U_hat_op := boxEmbedCLM N (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ)
    ∃ (m : ℕ) (k_box : SymmBox N), N + 1 < m ∧
      c_tilde * Real.exp (-2 * 1 * (|((m : ℤ) : ℝ)| - (N : ℝ))) /
        (japaneseBracket (m : ℤ)) ^ 2 <
        ‖seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp
          (M_op.comp U_hat_op)) (m : ℤ) k_box.1‖ := by
  intro U_hat_op
  obtain ⟨k_box, hk_box⟩ := exists_col_mul_ne_zero U_hat w hw0
  let u_val : ℂ := ∑ k' : SymmBox N, w k' * (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ) k' k_box
  let A : ℝ := step2Mu * ‖u_val‖
  let B : ℝ := max c_tilde 0 * Real.exp (2 * (N : ℝ))
  obtain ⟨m, hm_gt, hm_ineq⟩ :=
    exists_large_nat_violating_two_beta N (B := B) (mul_pos step2Mu_pos (norm_pos_iff.mpr hk_box))
  refine ⟨m, k_box, hm_gt, ?_⟩
  let j0 : ℤ := (m : ℕ)
  have hj_not : ¬(|j0| ≤ (N : ℤ)) := by
    dsimp only [j0]; rw [abs_of_nonneg (Int.natCast_nonneg m)]; omega
  have h_N_eq :
      seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp (M_op.comp U_hat_op))
        j0 k_box.1 = step2UnitVec j0 * u_val := by
    rw [seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_gt _ _ hj_not,
      seqMatrixEntry_comp_boxEmbedCLM_of_le _ _ _ k_box.2]
    dsimp only [u_val]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [hM_factor m hm_gt k']; ring
  have hnorm_lhs :
      ‖seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp (M_op.comp U_hat_op))
        j0 k_box.1‖ = A * Real.exp (-(m : ℝ)) / ((m : ℝ) + 1) ^ 3 := by
    rw [h_N_eq, norm_mul, norm_step2UnitVec_natCast m (by omega)]
    dsimp only [A]; ring
  rw [hnorm_lhs, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m), japaneseBracket_natCast]
  exact two_beta_rhs_lt_of_hm
    (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2) hm_ineq

/-- Explicit counterexample to the $2\beta$ outer decay rate in Section 4.2:
there exist a non-zero zero-spatial-mean potential $V \in C^{3, 1, 2}$ ($\beta = 1 > 0$) and a
unitary operator $\mathcal{N}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ satisfying at
$h = 1$ such that for **every** cutoff $N \in \mathbb{N}$, **every** finite-block unitary
$\hat{U} \in U(2N + 1)$, **every** unimodular sequence $d : \mathbb{Z} \to \mathbb{C}$, and
**every** constant $\tilde{c} \in \mathbb{R}$, the conjugated remainder
$\tilde{\mathcal{M}}^{(c)} = \hat{\mathcal{U}}^* \mathcal{N} \hat{\mathcal{U}} -
\tilde{\mathcal{M}}^{(0)} - \tilde{\mathcal{M}}^{(d)}$ violates the $2\beta$ bound in all three
outer regimes (`|j| > N ∧ |k| > N`, `|k| ≤ N < |j|`, and `|j| ≤ N < |k|`). -/
theorem exists_counterexample_boxEmbed_two_beta :
    ∃ (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (c_v c : ℝ)
      (hV : IsSmoothPotential V 3 2 1 c_v) (N_op : SeqL2 →L[ℂ] SeqL2),
      V 0 0 = 1 ∧
      HasZeroSpatialMean V ∧
      0 < c ∧
      N_op ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      (∀ j k : ℤ, ‖seqMatrixEntry (N_op - monodromyM0 1 - monodromyMd V hV 1) j k‖ ≤
        c * Real.exp (-1 * |(j - k : ℝ)|) /
          (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (3 - 1))) ∧
      ∀ (N : ℕ) (U_hat : Matrix.unitaryGroup (SymmBox N) ℂ)
        (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1) (c_tilde : ℝ),
        let U_hat_op := boxEmbedCLM N (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ)
        let tildeMc := (ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op) -
          tildeM0 d hd - tildeMd V hV 1 N
        (∃ j k : ℤ, ((N : ℤ) < |j| ∧ (N : ℤ) < |k|) ∧
          c_tilde * Real.exp (-2 * 1 * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (3 - 1)) <
            ‖seqMatrixEntry tildeMc j k‖) ∧
        (∃ j k : ℤ, (|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) ∧
          c_tilde * Real.exp (-2 * 1 * (|(j : ℝ)| - (N : ℝ))) / (japaneseBracket j) ^ 2 <
            ‖seqMatrixEntry tildeMc j k‖) ∧
        (∃ j k : ℤ, (|j| ≤ (N : ℤ) ∧ (N : ℤ) < |k|) ∧
          c_tilde * Real.exp (-2 * 1 * (|(k : ℝ)| - (N : ℝ))) / (japaneseBracket k) ^ 2 <
            ‖seqMatrixEntry tildeMc j k‖) := by
  refine ⟨step2CosPotential, Real.exp 1 * 8, step2RemConst,
    isSmoothPotential_step2CosPotential.2.2, step2CounterexampleOp,
    isSmoothPotential_step2CosPotential.1, isSmoothPotential_step2CosPotential.2.1,
    step2RemConst_pos, step2CounterexampleOp_mem_unitary,
    norm_seqMatrixEntry_step2CounterexampleOp_rem_le, ?_⟩
  intro N U_hat d hd c_tilde U_hat_op tildeMc
  refine ⟨?_, ?_, ?_⟩
  · -- Regime (a): |j| > N and |k| > N, tested at k = N + 1 and large j = m > N + 1
    let k0 : ℤ := (N + 1 : ℕ)
    have hk0_pos : 0 < ‖step2UnitVec k0‖ := by
      rw [norm_step2UnitVec_natCast (N + 1) (by omega)]
      exact div_pos (mul_pos step2Mu_pos (Real.exp_pos _)) (by positivity)
    let A : ℝ := step2Mu * ‖step2UnitVec k0‖
    let B : ℝ := max c_tilde 0 * Real.exp (2 * (N + 1 : ℝ))
    obtain ⟨m, hm_gt, hm_ineq⟩ :=
      exists_large_nat_violating_two_beta N (B := B) (mul_pos step2Mu_pos hk0_pos)
    let j0 : ℤ := (m : ℕ)
    have hj0_abs : (N : ℤ) < |j0| := by
      dsimp only [j0]; rw [abs_of_nonneg (Int.natCast_nonneg m)]; omega
    have hk0_abs : (N : ℤ) < |k0| := by
      dsimp only [k0]; rw [abs_of_nonneg (Int.natCast_nonneg (N + 1))]; omega
    refine ⟨j0, k0, ⟨hj0_abs, hk0_abs⟩, ?_⟩
    have hj_not : ¬(|j0| ≤ (N : ℤ)) := not_le.mpr hj0_abs
    have hk_not : ¬(|k0| ≤ (N : ℤ)) := not_le.mpr hk0_abs
    have hjk_ne : j0 ≠ k0 := by dsimp only [j0, k0]; omega
    have hk0_ne0 : k0 ≠ 0 := by dsimp only [k0]; omega
    have h_N_eq :
        seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp
          (step2CounterexampleOp.comp U_hat_op)) j0 k0 =
          seqMatrixEntry step2CounterexampleOp j0 k0 := by
      rw [seqMatrixEntry_adjoint_boxEmbedCLM_comp_of_gt _ _ hj_not,
        seqMatrixEntry_comp_boxEmbedCLM_of_gt _ _ _ hk_not]
    have h_mc_eq : seqMatrixEntry tildeMc j0 k0 = -step2UnitVec j0 * step2UnitVec k0 := by
      dsimp only [tildeMc]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, h_N_eq, seqMatrixEntry_tildeM0,
        tildeMd_step2CosPotential_eq_zero, seqMatrixEntry_zero, sub_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk_ne, sub_zero,
        seqMatrixEntry_step2CounterexampleOp_of_gt (by dsimp only [j0]; omega) hjk_ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk0_ne0]
      ring
    have hnorm_lhs : ‖seqMatrixEntry tildeMc j0 k0‖ =
        A * Real.exp (-(m : ℝ)) / ((m : ℝ) + 1) ^ 3 := by
      rw [h_mc_eq, norm_mul, norm_neg, norm_step2UnitVec_natCast m (by omega)]
      dsimp only [A]; ring
    have hdiff_abs : |(j0 - k0 : ℝ)| = (m : ℝ) - (N + 1 : ℝ) := by
      have hle : (N + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt.le
      dsimp only [j0, k0]; push_cast; exact abs_of_nonneg (sub_nonneg.mpr hle)
    have hden_ge : ((m : ℝ) + 1) ≤
        japaneseBracket j0 * japaneseBracket k0 * (japaneseBracket (j0 - k0)) ^ (3 - 1) := by
      simp only [Nat.reduceSub]
      have h1 : 1 ≤ japaneseBracket k0 * (japaneseBracket (j0 - k0)) ^ 2 :=
        (mul_le_mul (one_le_japaneseBracket k0) (one_le_japaneseBracket_pow (j0 - k0) 2)
          zero_le_one (japaneseBracket_pos k0).le).trans_eq' (one_mul 1)
      rw [japaneseBracket_natCast m, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h1
    rw [hnorm_lhs, hdiff_abs]
    exact two_beta_rhs_lt_of_hm hden_ge hm_ineq
  · -- Regime (b): |k| ≤ N < |j|
    let w : SymmBox N → ℂ := fun k' ↦ (if k'.1 = 0 then 1 else 0) - step2UnitVec k'.1
    obtain ⟨m, k_box, hm_gt, hlt⟩ := exists_strip_entry_gt_two_beta U_hat step2CounterexampleOp w
      (by simp [w, step2UnitVec_zero])
      (fun m hm k' ↦ seqMatrixEntry_step2CounterexampleOp_of_gt (by omega)
        (fun heq ↦ by have := abs_le.mp k'.2; omega)) c_tilde
    have hj_abs : (N : ℤ) < |(m : ℤ)| := by rw [abs_of_nonneg (Int.natCast_nonneg m)]; omega
    have hjk_ne : (m : ℤ) ≠ k_box.1 := fun heq ↦ by have := abs_le.mp k_box.2; omega
    refine ⟨(m : ℤ), k_box.1, ⟨k_box.2, hj_abs⟩, ?_⟩
    have hmc_eq : seqMatrixEntry tildeMc (m : ℤ) k_box.1 =
        seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp
          (step2CounterexampleOp.comp U_hat_op)) (m : ℤ) k_box.1 := by
      dsimp only [tildeMc]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, seqMatrixEntry_tildeM0,
        tildeMd_step2CosPotential_eq_zero, seqMatrixEntry_zero, sub_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk_ne, sub_zero]
    rwa [hmc_eq]
  · -- Regime (c): |j| ≤ N < |k|, via adjoint of step2CounterexampleOp
    let w' : SymmBox N → ℂ := fun j' ↦ -((if j'.1 = 0 then 1 else 0) + step2UnitVec j'.1)
    obtain ⟨m, j_box, hm_gt, hlt⟩ := exists_strip_entry_gt_two_beta U_hat
      (ContinuousLinearMap.adjoint step2CounterexampleOp) w'
      (by simp [w', step2UnitVec_zero])
      (fun m hm j' ↦ seqMatrixEntry_adjoint_step2CounterexampleOp_of_gt (by omega)
        (fun heq ↦ by have := abs_le.mp j'.2; omega)) c_tilde
    have hk_abs : (N : ℤ) < |(m : ℤ)| := by rw [abs_of_nonneg (Int.natCast_nonneg m)]; omega
    have hjk_ne : j_box.1 ≠ (m : ℤ) := fun heq ↦ by have := abs_le.mp j_box.2; omega
    refine ⟨j_box.1, (m : ℤ), ⟨j_box.2, hk_abs⟩, ?_⟩
    have hadj_conj :
        ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint U_hat_op).comp
          (step2CounterexampleOp.comp U_hat_op)) =
          (ContinuousLinearMap.adjoint U_hat_op).comp
            ((ContinuousLinearMap.adjoint step2CounterexampleOp).comp U_hat_op) := by
      simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
        star_mul, star_star, mul_assoc]
    have hnorm_eq : ‖seqMatrixEntry tildeMc j_box.1 (m : ℤ)‖ =
        ‖seqMatrixEntry ((ContinuousLinearMap.adjoint U_hat_op).comp
          ((ContinuousLinearMap.adjoint step2CounterexampleOp).comp U_hat_op))
          (m : ℤ) j_box.1‖ := by
      dsimp only [tildeMc]
      rw [seqMatrixEntry_sub, seqMatrixEntry_sub, seqMatrixEntry_tildeM0,
        tildeMd_step2CosPotential_eq_zero, seqMatrixEntry_zero, sub_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk_ne, sub_zero, ← hadj_conj,
        seqMatrixEntry_adjoint, norm_star]
    rwa [hnorm_eq]

/-- Formal refutation of the Section 4.2 block-unitary conjugation claim with
the $2\beta$ exponent written in: even allowing an arbitrary cutoff threshold
$N_0$ and an arbitrary constant $\tilde{c}$, no finite-block unitary extension
`boxEmbedCLM N U_hat` can improve the outer decay exponent from $\beta$ to $2\beta$ when
$\beta > 0$. -/
theorem not_boxEmbed_approx_diag_decomp_two_beta :
    ¬ ∀ (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (α γ : ℕ) (β c_v h c : ℝ)
        (hV : IsSmoothPotential V α γ β c_v),
        0 < h → 3 ≤ α → 0 ≤ c →
        ∀ (N_op : SeqL2 →L[ℂ] SeqL2),
          N_op ∈ unitary (SeqL2 →L[ℂ] SeqL2) →
          (∀ j k : ℤ, ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ ≤
            c * Real.exp (-β * |(j - k : ℝ)|) /
              (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1))) →
          ∃ (N₀ : ℕ) (c_tilde : ℝ), ∀ N : ℕ, N₀ ≤ N →
            ∃ (U_hat : Matrix.unitaryGroup (SymmBox N) ℂ) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1),
              (∀ k : ℤ, (N : ℤ) < |k| →
                d k = Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) ∧
              let U_hat_op := boxEmbedCLM N (U_hat : Matrix (SymmBox N) (SymmBox N) ℂ)
              let tildeMc := (ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op) -
                tildeM0 d hd - tildeMd V hV h N
              ∀ j k : ℤ,
                (((N : ℤ) < |j| ∧ (N : ℤ) < |k|) →
                  ‖seqMatrixEntry tildeMc j k‖ ≤
                    c_tilde * Real.exp (-2 * β * |(j - k : ℝ)|) /
                      (japaneseBracket j * japaneseBracket k *
                        (japaneseBracket (j - k)) ^ (α - 1))) ∧
                ((|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) →
                  ‖seqMatrixEntry tildeMc j k‖ ≤
                    c_tilde * Real.exp (-2 * β * (|(j : ℝ)| - (N : ℝ))) /
                      (japaneseBracket j) ^ 2) ∧
                ((|j| ≤ (N : ℤ) ∧ (N : ℤ) < |k|) →
                  ‖seqMatrixEntry tildeMc j k‖ ≤
                    c_tilde * Real.exp (-2 * β * (|(k : ℝ)| - (N : ℝ))) /
                      (japaneseBracket k) ^ 2) ∧
                ((|j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ)) →
                  ‖seqMatrixEntry tildeMc j k‖ ≤ c_tilde / (N + 1 : ℝ) ^ 2) := by
  intro hAll
  obtain ⟨V, c_v, c, hV, N_op, _, _, hc_pos, hN_unit, hN_rem, hFail⟩ :=
    exists_counterexample_boxEmbed_two_beta
  obtain ⟨N₀, c_tilde, hN₀⟩ := hAll V 3 2 1 c_v 1 c hV zero_lt_one le_rfl hc_pos.le N_op
    hN_unit hN_rem
  obtain ⟨U_hat, d, hd, _, hFour⟩ := hN₀ N₀ le_rfl
  obtain ⟨⟨j, k, hjk, hlt⟩, _, _⟩ := hFail N₀ U_hat d hd c_tilde
  exact not_le_of_gt hlt ((hFour j k).1 hjk)

end TwoBetaCounterexample

end Papers.arxiv_2404_06999
