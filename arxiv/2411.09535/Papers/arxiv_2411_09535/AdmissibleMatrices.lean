module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v2), https://arxiv.org/abs/2411.09535v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.ModelAndMarkov

/-!
# Admissible Matrices and Signed-Permutation Classification (Section 3.3, Lemma 3.8)

This module formalizes the admissibility and game-symmetry predicates of Section 3.3
(`main.tex:806-841`) of `arXiv:2411.09535v2` under standard Lean axioms:

* `HasMemoryNStructure`, `IsAdmissibleMatrix`, `IsGameSymmetryMatrix`.
* **Lemma 3.8 (`main.tex:821-841`)**: sharp signed-permutation classification
  `isPermutationMatrix_or_neg_of_isAdmissible` ($O$ or $-O$ is a permutation matrix for any
  admissible orthogonal $O$) and `counterexample_lemma3_8_neg_one` ($O = -I$).
-/

public section
namespace Papers.arxiv_2411_09535
open Matrix BigOperators

/-! ### Part 1: Admissibility and Game-Symmetry Predicates (`main.tex:807-829`) -/

/-- Structural conditions (1) and (2) of `main.tex:808-816`: `M` has the memory-$N$ four-diagonal
support and every row's four active entries form a probability quadruple `quadrupleProb y z` with
`y, z ∈ [0, 1]`. -/
def HasMemoryNStructure (N : ℕ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) : Prop :=
  (∀ i j, j.val / 4 ≠ i.val % 2 ^ (2 * (N - 1)) → M i j = 0) ∧
    ∀ i, ∃ y ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Set.Icc (0 : ℝ) 1,
      ∀ j, j.val / 4 = i.val % 2 ^ (2 * (N - 1)) →
        M i j = quadrupleProb y z ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

theorem hasMemoryNStructure_def (N : ℕ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    HasMemoryNStructure N M =
      ((∀ i j, j.val / 4 ≠ i.val % 2 ^ (2 * (N - 1)) → M i j = 0) ∧
        ∀ i, ∃ y ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Set.Icc (0 : ℝ) 1,
          ∀ j, j.val / 4 = i.val % 2 ^ (2 * (N - 1)) →
            M i j = quadrupleProb y z ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩) := by rfl

@[simp] theorem hasMemoryNStructure_iff {N : ℕ}
    {M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} :
    HasMemoryNStructure N M ↔
      (∀ i j, j.val / 4 ≠ i.val % 2 ^ (2 * (N - 1)) → M i j = 0) ∧
        ∀ i, ∃ y ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Set.Icc (0 : ℝ) 1,
          ∀ j, j.val / 4 = i.val % 2 ^ (2 * (N - 1)) →
            M i j = quadrupleProb y z ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- `O` is admissible if $O \mathbf{M}_N(\mathbf{p}, \mathbf{q}) O^T$ satisfies
`HasMemoryNStructure` for all interior strategies $\mathbf{p}, \mathbf{q} \in (0, 1)^{2^{2N}}$
(`main.tex:807-818`). -/
def IsAdmissibleMatrix (N : ℕ)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) : Prop :=
  ∀ p ∈ openStrategyCube N, ∀ q ∈ openStrategyCube N,
    HasMemoryNStructure N (O * transitionMatrix N p q * Oᵀ)

theorem isAdmissibleMatrix_def (N : ℕ)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    IsAdmissibleMatrix N O = ∀ p ∈ openStrategyCube N, ∀ q ∈ openStrategyCube N,
      HasMemoryNStructure N (O * transitionMatrix N p q * Oᵀ) := by rfl

@[simp] theorem isAdmissibleMatrix_iff {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} :
    IsAdmissibleMatrix N O ↔ ∀ p ∈ openStrategyCube N, ∀ q ∈ openStrategyCube N,
      HasMemoryNStructure N (O * transitionMatrix N p q * Oᵀ) := by rfl

/-- Stronger game-symmetry property `(\ref{eq: admissible})` (`main.tex:827-829`): for all
$\mathbf{p}, \mathbf{q} \in (0, 1)^{2^{2N}}$, $O \mathbf{M}_N(\mathbf{p}, \mathbf{q}) O^T =
\mathbf{M}_N(\mathbf{p}', \mathbf{q}')$ for some $\mathbf{p}', \mathbf{q}' \in (0, 1)^{2^{2N}}$. -/
def IsGameSymmetryMatrix (N : ℕ)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) : Prop :=
  ∀ p ∈ openStrategyCube N, ∀ q ∈ openStrategyCube N,
    ∃ p' ∈ openStrategyCube N, ∃ q' ∈ openStrategyCube N,
      O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q'

theorem isGameSymmetryMatrix_def (N : ℕ)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    IsGameSymmetryMatrix N O = ∀ p ∈ openStrategyCube N, ∀ q ∈ openStrategyCube N,
      ∃ p' ∈ openStrategyCube N, ∃ q' ∈ openStrategyCube N,
        O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q' := by rfl

@[simp] theorem isGameSymmetryMatrix_iff {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} :
    IsGameSymmetryMatrix N O ↔ ∀ p ∈ openStrategyCube N, ∀ q ∈ openStrategyCube N,
      ∃ p' ∈ openStrategyCube N, ∃ q' ∈ openStrategyCube N,
        O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q' := by rfl

/-- Every memory-$N$ transition matrix with strategies in $[0, 1]^{2^{2N}}$ satisfies
`HasMemoryNStructure`. -/
theorem hasMemoryNStructure_transitionMatrix {N : ℕ} {p q : StrategySpace N}
    (hp : p ∈ closedStrategyCube N) (hq : q ∈ closedStrategyCube N) :
    HasMemoryNStructure N (transitionMatrix N p q) := by
  refine ⟨fun i j hne ↦ by simp [hne], fun i ↦ ?_⟩
  rw [mem_closedStrategyCube_iff] at hp hq
  exact ⟨p.ofLp i, hp i, q.ofLp (dualState N i), hq (dualState N i), fun j hj ↦ by simp [hj]⟩

/-- Every game-symmetry matrix is admissible. -/
theorem IsGameSymmetryMatrix.isAdmissibleMatrix {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} (hO : IsGameSymmetryMatrix N O) :
    IsAdmissibleMatrix N O := fun p hp q hq ↦ by
  obtain ⟨p', hp', q', hq', heq⟩ := hO p hp q hq; rw [heq]
  exact hasMemoryNStructure_transitionMatrix
    (openStrategyCube_subset_closedStrategyCube N hp')
    (openStrategyCube_subset_closedStrategyCube N hq')

private theorem HasMemoryNStructure.nonneg {N : ℕ}
    {M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} (hM : HasMemoryNStructure N M)
    (i j : Fin (2 ^ (2 * N))) : 0 ≤ M i j := by
  by_cases hij : j.val / 4 = i.val % 2 ^ (2 * (N - 1))
  · obtain ⟨y, ⟨hy0, hy1⟩, z, ⟨hz0, hz1⟩, hq⟩ := hM.2 i; rw [hq j hij]
    generalize (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = d
    fin_cases d <;> simp <;> nlinarith
  · rw [hM.1 i j hij]

private theorem HasMemoryNStructure.mulVec_ones {N : ℕ} (hN : 1 ≤ N)
    {M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} (hM : HasMemoryNStructure N M) :
    M *ᵥ (onesVec N).ofLp = (onesVec N).ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
  obtain ⟨y, _, z, _, hq⟩ := hM.2 i
  rw [← Equiv.sum_comp (splitNewestRound hN).symm, Fintype.sum_prod_type]
  let r₀ : Fin (2 ^ (2 * (N - 1))) := ⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩
  have hterm : ∀ r d, M i ((splitNewestRound hN).symm (r, d)) =
      if r = r₀ then quadrupleProb y z d else 0 := fun r d ↦ by
    have hdiv : ((splitNewestRound hN).symm (r, d)).val / 4 = r.val := by
      rw [splitNewestRound_symm_val]; omega
    have hmod : (⟨((splitNewestRound hN).symm (r, d)).val % 4, Nat.mod_lt _ (by decide)⟩ :
        Fin 4) = d := by ext; simp only [splitNewestRound_symm_val]; omega
    by_cases hr : r = r₀
    · simp only [hr, ↓reduceIte]; subst hr; rw [hq _ hdiv, hmod]
    · simp only [hr, ↓reduceIte]; exact hM.1 _ _ (by rw [hdiv]; exact fun h ↦ hr (Fin.ext h))
  simp_rw [hterm]; rw [Finset.sum_comm]; simp [sum_quadrupleProb]

/-! ### Part 2: Lemma 3.8 (`main.tex:821-841`) — Signed-Permutation Classification -/

private theorem two_pow_two_mul_succ_eq (m : ℕ) : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
  rw [Nat.mul_add, pow_add]; ring

private theorem four_mul_add_mod_four_mul (u c P : ℕ) (hP : 0 < P) (hc : c < 4) :
    (4 * u + c) % (4 * P) = 4 * (u % P) + c := by
  have h1 : 4 * u + c = (4 * (u % P) + c) + (u / P) * (4 * P) := by
    have := Nat.div_add_mod u P; linarith
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := Nat.mod_lt u hP; omega)]

private theorem continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem nonneg_zero_of_continuous_of_Ioo {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t) : 0 ≤ g 0 := by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (-g 0) (by linarith)
  set t := min (δ / 2) (1 / 2)
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hdist : dist (g t) (g 0) < -g 0 := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2, h t ht]

private def funcMatrix {α : Type*} [DecidableEq α] (f : α → α) : Matrix α α ℝ :=
  Matrix.of fun i j ↦ if f i = j then 1 else 0

private theorem funcMatrix_mul {α : Type*} [Fintype α] [DecidableEq α] (f g : α → α) :
    funcMatrix f * funcMatrix g = funcMatrix (g ∘ f) := by
  ext i j; simp only [funcMatrix, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (f i) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp

private def detY : Fin 4 → ℝ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
private def detZ : Fin 4 → ℝ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0

private theorem detYZ_smul_mem_closed (N : ℕ) (d : Fin 4) :
    detY d • onesVec N ∈ closedStrategyCube N ∧ detZ d • onesVec N ∈ closedStrategyCube N := by
  fin_cases d <;> simp [detY, detZ, mem_closedStrategyCube_iff]

private theorem transitionMatrix_detYZ_eq_funcMatrix {N : ℕ} (hN : 1 ≤ N) (d : Fin 4) :
    transitionMatrix N (detY d • onesVec N) (detZ d • onesVec N) =
      funcMatrix fun i ↦
        (splitNewestRound hN).symm
          (⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩, d) := by
  ext i j
  have hqp : ∀ d' : Fin 4, quadrupleProb (detY d) (detZ d) d' = if d' = d then 1 else 0 :=
    fun d' ↦ by fin_cases d <;> fin_cases d' <;> simp [detY, detZ]
  have hiff : (j.val / 4 = i.val % 2 ^ (2 * (N - 1)) ∧
      (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = d) ↔
      (splitNewestRound hN).symm
        (⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩, d) = j := by
    rw [Equiv.symm_apply_eq, Prod.ext_iff]; constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨Fin.ext (by simp [h1]), Fin.ext (by simpa [Fin.ext_iff] using h2.symm)⟩
    · refine ⟨by simpa [Fin.ext_iff] using h1.symm, Fin.ext (by simpa [Fin.ext_iff] using h2.symm)⟩
  simp only [transitionMatrix_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one, hqp,
    funcMatrix, Matrix.of_apply]
  by_cases h1 : j.val / 4 = i.val % 2 ^ (2 * (N - 1))
  · by_cases h2 : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = d
    · simp [h1, h2, hiff.mp ⟨h1, h2⟩]
    · have hne : (splitNewestRound hN).symm
          (⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩, d) ≠ j :=
        fun h ↦ h2 (hiff.mpr h).2
      simp [h1, h2, hne]
  · have hne : (splitNewestRound hN).symm
        (⟨i.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩, d) ≠ j :=
      fun h ↦ h1 (hiff.mpr h).1
    simp [h1, hne]

private theorem row_unique_one_of_orth_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAAT : A * Aᵀ = 1) (hATA : Aᵀ * A = 1) (hnn : ∀ i j, 0 ≤ A i j) (i : Fin n) :
    ∃ j, A i j = 1 ∧ ∀ k, k ≠ j → A i k = 0 := by
  have hdiag : ∑ j, A i j * A i j = 1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hAAT i) i
  obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hdiag]; exact one_ne_zero)
  have hj_pos : 0 < A i j := lt_of_le_of_ne (hnn i j) (fun h ↦ hj_ne (by simp [← h]))
  have hoff : ∀ k, k ≠ j → A i k = 0 := fun k hkj ↦ by
    have hcol : ∑ l, A l j * A l k = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, hkj.symm] using congr_fun (congr_fun hATA j) k
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ mul_nonneg (hnn l j) (hnn l k))).mp
      hcol i (Finset.mem_univ i)
    exact (mul_eq_zero.mp h0).resolve_left hj_pos.ne'
  refine ⟨j, ?_, hoff⟩
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hoff k hk]) (by simp)] at hdiag
  nlinarith [hnn i j]

private theorem isPermutationMatrix_of_orthogonal_of_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hnn : ∀ i j, 0 ≤ A i j) : Matrix.IsPermutationMatrix A := by
  have hAAT : A * Aᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA
  have hATA : Aᵀ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  rw [Matrix.isPermutationMatrix_iff_unique_one]
  refine ⟨row_unique_one_of_orth_nonneg hAAT hATA hnn, fun j ↦ ?_⟩
  obtain ⟨i, hi1, hi0⟩ := row_unique_one_of_orth_nonneg
    (A := Aᵀ) (by simpa using hATA) (by simpa using hAAT) (fun r c ↦ hnn c r) j
  exact ⟨i, hi1, fun k hk ↦ hi0 k hk⟩

/-- **Lemma 3.8 (sharp signed-permutation classification, repairing `main.tex:821-841`)**: if
$1 \le N$ and $O \in O(2^{2N})$ is admissible, then either $O$ or $-O$ is a permutation matrix. -/
theorem isPermutationMatrix_or_neg_of_isAdmissible {N : ℕ} (hN : 1 ≤ N)
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ)
    (hadm : IsAdmissibleMatrix N O) :
    Matrix.IsPermutationMatrix O ∨ Matrix.IsPermutationMatrix (-O) := by
  have hOOT : O * Oᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hO
  have hOTO : Oᵀ * O = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hO
  let p₀ : StrategySpace N := (1 / 2 : ℝ) • onesVec N
  have hp₀ : p₀ ∈ openStrategyCube N := by simp [p₀, mem_openStrategyCube_iff]; norm_num
  have hfix1 : (O * transitionMatrix N p₀ p₀ * Oᵀ) *ᵥ (onesVec N).ofLp = (onesVec N).ofLp :=
    (hadm p₀ hp₀ p₀ hp₀).mulVec_ones hN
  have hfix_OT : transitionMatrix N p₀ p₀ *ᵥ (Oᵀ *ᵥ (onesVec N).ofLp) =
      Oᵀ *ᵥ (onesVec N).ofLp := by
    calc transitionMatrix N p₀ p₀ *ᵥ (Oᵀ *ᵥ (onesVec N).ofLp)
        = (Oᵀ * (O * transitionMatrix N p₀ p₀ * Oᵀ)) *ᵥ (onesVec N).ofLp := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hOTO, Matrix.one_mul, Matrix.mulVec_mulVec]
      _ = Oᵀ *ᵥ (onesVec N).ofLp := by rw [← Matrix.mulVec_mulVec, hfix1]
  obtain ⟨c, hc⟩ := exists_eq_smul_ones_of_transitionMatrix_mulVec hN hp₀ hp₀ hfix_OT
  have hcc : c * c = 1 := by
    have hdot1 : (Oᵀ *ᵥ (onesVec N).ofLp) ⬝ᵥ (Oᵀ *ᵥ (onesVec N).ofLp) =
        (onesVec N).ofLp ⬝ᵥ (onesVec N).ofLp := by
      have hv : ∀ u, Oᵀ *ᵥ u = u ᵥ* O := fun u ↦ by
        ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      rw [Matrix.dotProduct_mulVec, hv, Matrix.vecMul_vecMul, hOOT, Matrix.vecMul_one]
    rw [hc] at hdot1
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdot1
    exact mul_left_cancel₀ (by positivity : ((2 ^ (2 * N) : ℕ) : ℝ) ≠ 0)
      (by simpa [mul_one] using hdot1)
  let O' : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ := c • O
  have hO'O'T : O' * O'ᵀ = 1 := by simp [O', smul_smul, hcc, hOOT]
  have hO'TO' : O'ᵀ * O' = 1 := by simp [O', smul_smul, hcc, hOTO]
  have hO'_orth : O' ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]; simpa [Matrix.star_eq_conjTranspose] using hO'O'T
  have hO'1 : O' *ᵥ (onesVec N).ofLp = (onesVec N).ofLp := by
    have hOT1 : O'ᵀ *ᵥ (onesVec N).ofLp = (onesVec N).ofLp := by
      simp [O', Matrix.transpose_smul, Matrix.smul_mulVec, hc, smul_smul, hcc]
    calc O' *ᵥ (onesVec N).ofLp = O' *ᵥ (O'ᵀ *ᵥ (onesVec N).ofLp) := by rw [hOT1]
      _ = (onesVec N).ofLp := by rw [Matrix.mulVec_mulVec, hO'O'T, Matrix.one_mulVec]
  have hclosed_nn : ∀ {p q : StrategySpace N}, p ∈ closedStrategyCube N →
      q ∈ closedStrategyCube N → ∀ a b, 0 ≤ (O' * transitionMatrix N p q * O'ᵀ) a b := by
    intro p q hp hq a b
    let g : ℝ → ℝ := fun t ↦
      (O' * transitionMatrix N (((1 - t) • p) + t • p₀) (((1 - t) • q) + t • p₀) * O'ᵀ) a b
    rw [← show g 0 = (O' * transitionMatrix N p q * O'ᵀ) a b by simp [g]]
    refine nonneg_zero_of_continuous_of_Ioo ?_ fun t ht ↦ ?_
    · simp only [g, Matrix.mul_apply, transitionMatrix_apply]
      refine continuous_sum_finset _ fun x _ ↦ Continuous.mul ?_ continuous_const
      refine continuous_sum_finset _ fun y _ ↦ Continuous.mul continuous_const ?_
      by_cases hxy : x.val / 4 = y.val % 2 ^ (2 * (N - 1))
      · simp only [hxy, ↓reduceIte]
        rcases hd : (⟨x.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) with ⟨m, hm⟩
        interval_cases m
        · simp only [Fin.zero_eta, quadrupleProb_zero, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]; fun_prop
        · simp only [Fin.mk_one, quadrupleProb_one, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]; fun_prop
        · simp only [show (⟨2, hm⟩ : Fin 4) = 2 from rfl, quadrupleProb_two, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]; fun_prop
        · simp only [show (⟨3, hm⟩ : Fin 4) = 3 from rfl, quadrupleProb_three, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]; fun_prop
      · simp only [hxy, ↓reduceIte]; exact continuous_const
    · have hc_open : ∀ {u : StrategySpace N}, u ∈ closedStrategyCube N →
          ((1 - t) • u) + t • p₀ ∈ openStrategyCube N := fun hu ↦ by
        rw [mem_openStrategyCube_iff]; intro i; have hi := mem_closedStrategyCube_iff.mp hu i
        simp only [p₀, PiLp.add_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
        exact ⟨by nlinarith [ht.1, ht.2, hi.1], by nlinarith [ht.1, ht.2, hi.2]⟩
      have hconj : O' * transitionMatrix N (((1 - t) • p) + t • p₀) (((1 - t) • q) + t • p₀) *
          O'ᵀ = O * transitionMatrix N (((1 - t) • p) + t • p₀) (((1 - t) • q) + t • p₀) * Oᵀ := by
        simp [O', smul_smul, hcc]
      dsimp only [g]; rw [hconj]; exact (hadm _ (hc_open hp) _ (hc_open hq)).nonneg a b
  have hreach : ∀ m ≤ N, ∀ r : Fin (2 ^ (2 * m)),
      ∃ f : Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N)),
        (∀ a b, 0 ≤ (O' * funcMatrix f * O'ᵀ) a b) ∧ ∀ i, (f i).val % 2 ^ (2 * m) = r.val := by
    intro m; induction m with
    | zero =>
      intro _ r; refine ⟨id, fun a b ↦ ?_, fun i ↦ by simp [Nat.mod_one]⟩
      have hid : funcMatrix (id : Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N))) = 1 := by
        ext i j; simp [funcMatrix, Matrix.one_apply]
      rw [hid, Matrix.mul_one, hO'O'T, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro hm r; have hpow := two_pow_two_mul_succ_eq m
      let r' : Fin (2 ^ (2 * m)) := ⟨r.val / 4, by have := r.isLt; omega⟩
      let d : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨f₀, hf₀_nn, hf₀_mod⟩ := ih (by omega) r'
      let step : Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N)) := fun x ↦
        (splitNewestRound hN).symm (⟨x.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩, d)
      refine ⟨step ∘ f₀, fun a b ↦ ?_, fun i ↦ ?_⟩
      · have hprod : O' * funcMatrix (step ∘ f₀) * O'ᵀ = (O' * funcMatrix f₀ * O'ᵀ) *
            (O' * transitionMatrix N (detY d • onesVec N) (detZ d • onesVec N) * O'ᵀ) := by
          rw [transitionMatrix_detYZ_eq_funcMatrix hN d, ← funcMatrix_mul]
          calc O' * (funcMatrix f₀ * funcMatrix step) * O'ᵀ
              = O' * funcMatrix f₀ * (O'ᵀ * O') * funcMatrix step * O'ᵀ := by
                  rw [hO'TO']; simp [Matrix.mul_assoc]
            _ = (O' * funcMatrix f₀ * O'ᵀ) * (O' * funcMatrix step * O'ᵀ) := by
                  simp [Matrix.mul_assoc]
        rw [hprod, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hf₀_nn a k) (hclosed_nn
          (detYZ_smul_mem_closed N d).1 (detYZ_smul_mem_closed N d).2 k b)
      · dsimp only [Function.comp_apply, step]; rw [splitNewestRound_symm_val]; dsimp only
        rw [congrArg (_ % ·) hpow, four_mul_add_mod_four_mul _ _ _ (by positivity) d.isLt,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), hf₀_mod i]
        dsimp [r', d]; omega
  have hO'_nn : ∀ b s, 0 ≤ O' b s := fun b s ↦ by
    obtain ⟨f, hf_nn, hf_mod⟩ := hreach N le_rfl s
    have hf_const : f = fun _ ↦ s := funext fun i ↦ Fin.ext (by
      simpa [Nat.mod_eq_of_lt (f i).isLt] using hf_mod i)
    rw [hf_const] at hf_nn
    have hrow0 : ∑ i, O' 0 i = 1 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hO'1 0
    have hentry : (O' * funcMatrix (fun _ ↦ s) * O'ᵀ) 0 b = O' b s := by
      simp only [Matrix.mul_apply, funcMatrix, Matrix.of_apply, Matrix.transpose_apply]
      have hinner : ∀ x, (∑ j, O' 0 j * if s = x then (1 : ℝ) else 0) =
          if s = x then 1 else 0 := fun x ↦ by by_cases hxs : s = x <;> simp [hxs, hrow0]
      simp_rw [hinner]; simp
    rw [← hentry]; exact hf_nn 0 b
  have hperm := isPermutationMatrix_of_orthogonal_of_nonneg hO'_orth hO'_nn
  rcases sq_eq_one_iff.mp (by rw [sq, hcc] : c ^ 2 = 1) with rfl | rfl
  · left; simpa [O'] using hperm
  · right; simpa [O'] using hperm

/-- Explicit orthogonal counterexample $O = -I$ to the literal unsigned statement of Lemma 3.8
(`main.tex:821-823`). -/
theorem counterexample_lemma3_8_neg_one {N : ℕ} :
    (-1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) ∈
        Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ ∧
      IsGameSymmetryMatrix N (-1) ∧ IsAdmissibleMatrix N (-1) ∧
      ¬ Matrix.IsPermutationMatrix (-1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) := by
  have hgame : IsGameSymmetryMatrix N (-1) := fun p hp q hq ↦ ⟨p, hp, q, hq, by simp⟩
  refine ⟨by rw [Matrix.mem_unitaryGroup_iff]; simp, hgame, hgame.isAdmissibleMatrix, ?_⟩
  rintro ⟨σ, hσ⟩; have h := congr_fun (congr_fun hσ 0) (σ 0)
  simp only [Matrix.neg_apply, Matrix.one_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, ↓reduceIte] at h
  split_ifs at h <;> linarith

end Papers.arxiv_2411_09535
