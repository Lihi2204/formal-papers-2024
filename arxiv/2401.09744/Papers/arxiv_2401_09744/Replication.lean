module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.Basic

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Birkhoff–von Neumann Replication Lemma and Quantization Helpers

This module provides Lemma 4.1 (Birkhoff–von Neumann replication scaling for optimal permutation
matchings) and finite quantization / template helpers of Yang and Huang (`arXiv:2401.09744v1`),
used in the proof of Theorem 4.2 (`UniformlyGeneric.lean`):

1. **Lemma 4.1 (`permMatch_replicate_fintype`, `permMatchSum_replicate_eq`)**: If two sequences on
   a replicated domain repeat each element of base sequences of length $n - m$ exactly $l$ times,
   then their optimal permutation matching sum equals $l$ times the base matching sum.
2. **Subset matching identity (`inf_bij_subset_replicate`)**: Bijection minimization between
   size-$l K$ subsets `A` and `B` realizing $l$ copies of templates `xbar, ybar : Fin K → X`.
3. **Partition fiber maps (`exists_fiber_map_of_biUnion_card_eq`)**: Factoring the construction of
   $l$-to-1 fiber maps `A → Fin K` and `B → Fin K` shared across Lemma 4.4 and Lemma 4.5.
4. **Quantization and truncation helpers (`quantizePt`, `exists_template_of_sum_eq`,
   `exists_truncation_sum_eq`)**.

## Main declarations

- `Papers.arxiv_2401_09744.permMatch_replicate_fintype`,
  `Papers.arxiv_2401_09744.permMatchSum_replicate_eq` (Lemma 4.1).
- `Papers.arxiv_2401_09744.inf_bij_subset_replicate`.
- `Papers.arxiv_2401_09744.exists_fiber_map_of_biUnion_card_eq`.
- `Papers.arxiv_2401_09744.quantizePt`, `Papers.arxiv_2401_09744.quantizePt_eq_of_mem`,
  `Papers.arxiv_2401_09744.exists_template_of_sum_eq`,
  `Papers.arxiv_2401_09744.exists_truncation_sum_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 4:
- Lemma 4.1 (`main.tex:557-564`): `permMatchSum_replicate_eq`.
- Equation `(4.22)` (`main.tex:835`): `inf_bij_subset_replicate`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2401_09744

/-! ### 1. Lemma 4.1: Birkhoff–von Neumann replication identity -/

section Lemma41

/-- Abstract `Fintype` Birkhoff–von Neumann replication lemma: if `φ : ι → κ` and `ψ : ι → κ`
both have every fiber of exact cardinality `l > 0`, then minimizing
`∑ j : ι, dist (x (φ j)) (y (ψ (σ j)))` over `σ : Equiv.Perm ι` yields
`l * ⨅ τ : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ i))`. -/
theorem permMatch_replicate_fintype {X ι κ : Type*} [PseudoMetricSpace X]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {l : ℕ} (hl : 0 < l)
    (φ ψ : ι → κ)
    (hφ : ∀ i : κ, (Finset.univ.filter fun j : ι ↦ φ j = i).card = l)
    (hψ : ∀ i : κ, (Finset.univ.filter fun j : ι ↦ ψ j = i).card = l)
    (x y : κ → X) :
    (⨅ σ : Equiv.Perm ι, ∑ j : ι, dist (x (φ j)) (y (ψ (σ j)))) =
      (l : ℝ) * (⨅ τ : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ i))) := by
  classical
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hge : (l : ℝ) * (⨅ τ : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ i))) ≤
      ⨅ σ : Equiv.Perm ι, ∑ j : ι, dist (x (φ j)) (y (ψ (σ j))) := by
    refine le_ciInf fun σ ↦ ?_
    let M : Matrix κ κ ℝ := Matrix.of fun i₁ i₂ ↦
      ((Finset.univ.filter fun j : ι ↦ φ j = i₁ ∧ ψ (σ j) = i₂).card : ℝ) / (l : ℝ)
    have hM_mem : M ∈ doublyStochastic ℝ κ := by
      rw [mem_doublyStochastic]
      refine ⟨fun i₁ i₂ ↦ ?_, ?_, ?_⟩
      · exact div_nonneg (Nat.cast_nonneg _) hlR.le
      · ext i₁
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, M, Matrix.of_apply,
          ← Finset.sum_div]
        have hpart : ∑ i₂ : κ,
            (Finset.univ.filter fun j : ι ↦ φ j = i₁ ∧ ψ (σ j) = i₂).card =
            (Finset.univ.filter fun j : ι ↦ φ j = i₁).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext j; simp
          · intro a _ b _ hab
            refine Finset.disjoint_left.mpr fun j hja hjb ↦ hab ?_
            exact (Finset.mem_filter.mp hja).2.2.symm.trans (Finset.mem_filter.mp hjb).2.2
        rw [← Nat.cast_sum, hpart, hφ i₁, div_self hlR.ne']
      · ext i₂
        simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, M, Matrix.of_apply,
          ← Finset.sum_div]
        have hpart : ∑ i₁ : κ,
            (Finset.univ.filter fun j : ι ↦ φ j = i₁ ∧ ψ (σ j) = i₂).card =
            (Finset.univ.filter fun j : ι ↦ ψ (σ j) = i₂).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext j; simp
          · intro a _ b _ hab
            refine Finset.disjoint_left.mpr fun j hja hjb ↦ hab ?_
            exact (Finset.mem_filter.mp hja).2.1.symm.trans (Finset.mem_filter.mp hjb).2.1
        have hperm_card : (Finset.univ.filter fun j : ι ↦ ψ (σ j) = i₂).card =
            (Finset.univ.filter fun j : ι ↦ ψ j = i₂).card := by
          refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro _ _ _ _ h; exact σ.injective h
          · intro j hj
            exact ⟨σ.symm j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
        rw [← Nat.cast_sum, hpart, hperm_card, hψ i₂, div_self hlR.ne']
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM_mem
    have hcost_M : ∑ j : ι, dist (x (φ j)) (y (ψ (σ j))) =
        (l : ℝ) * ∑ i₁ : κ, ∑ i₂ : κ, M i₁ i₂ * dist (x i₁) (y i₂) := by
      have hgroup : ∑ j : ι, dist (x (φ j)) (y (ψ (σ j))) =
          ∑ i₁ : κ, ∑ i₂ : κ,
            ((Finset.univ.filter fun j : ι ↦ φ j = i₁ ∧ ψ (σ j) = i₂).card : ℝ) *
              dist (x i₁) (y i₂) := by
        have h1 : ∀ i₁ i₂ : κ,
            ((Finset.univ.filter fun j : ι ↦ φ j = i₁ ∧ ψ (σ j) = i₂).card : ℝ) *
              dist (x i₁) (y i₂) =
            ∑ j ∈ Finset.univ.filter (fun j : ι ↦ φ j = i₁ ∧ ψ (σ j) = i₂),
              dist (x (φ j)) (y (ψ (σ j))) := fun i₁ i₂ ↦ by
          rw [Finset.sum_congr rfl fun j hj ↦ by
            have h := (Finset.mem_filter.mp hj).2; rw [h.1, h.2]]
          simp
        simp_rw [h1]
        have h2 : ∀ i₁ : κ,
            ∑ i₂ : κ, ∑ j ∈ Finset.univ.filter (fun j : ι ↦ φ j = i₁ ∧ ψ (σ j) = i₂),
              dist (x (φ j)) (y (ψ (σ j))) =
            ∑ j ∈ Finset.univ.filter (fun j : ι ↦ φ j = i₁),
              dist (x (φ j)) (y (ψ (σ j))) := fun i₁ ↦ by
          rw [← Finset.sum_biUnion]
          · congr 1; ext j; simp
          · intro a _ b _ hab
            refine Finset.disjoint_left.mpr fun j hja hjb ↦ hab ?_
            exact (Finset.mem_filter.mp hja).2.2.symm.trans (Finset.mem_filter.mp hjb).2.2
        simp_rw [h2]
        rw [← Finset.sum_biUnion]
        · congr 1; ext j; simp
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun j hja hjb ↦ hab ?_
          exact (Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2
      rw [hgroup, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      simp only [M, Matrix.of_apply]
      field_simp [hlR.ne']
    rw [hcost_M]
    refine mul_le_mul_of_nonneg_left ?_ hlR.le
    have hM_expand : ∑ i₁ : κ, ∑ i₂ : κ, M i₁ i₂ * dist (x i₁) (y i₂) =
        ∑ τ : Equiv.Perm κ, w τ * ∑ i₁ : κ, dist (x i₁) (y (τ i₁)) := by
      have hentry : ∀ i₁ i₂ : κ, M i₁ i₂ = ∑ τ : Equiv.Perm κ, w τ * (τ.permMatrix ℝ i₁ i₂) := by
        intro i₁ i₂
        have h := congrFun (congrFun hw_eq.symm i₁) i₂
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
      simp_rw [hentry, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ i₂ : κ, ∑ τ : Equiv.Perm κ, ∑ i₁ : κ,
          w τ * τ.permMatrix ℝ i₁ i₂ * dist (x i₁) (y i₂)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      have hterm : ∑ i₂ : κ, w τ * τ.permMatrix ℝ i₁ i₂ * dist (x i₁) (y i₂) =
          w τ * dist (x i₁) (y (τ i₁)) := by
        rw [Finset.sum_eq_single (τ i₁)]
        · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        · intro i₂ _ hi₂
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hi₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hterm
    rw [hM_expand]
    calc
      ⨅ τ : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ i))
        = (∑ τ : Equiv.Perm κ, w τ) * (⨅ τ : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ i))) := by
          rw [hw_sum, one_mul]
      _ = ∑ τ : Equiv.Perm κ, w τ * (⨅ τ' : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ' i))) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ τ : Equiv.Perm κ, w τ * ∑ i₁ : κ, dist (x i₁) (y (τ i₁)) :=
          Finset.sum_le_sum fun τ _ ↦
            mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow τ) (hw_nn τ)
  have hle : (⨅ σ : Equiv.Perm ι, ∑ j : ι, dist (x (φ j)) (y (ψ (σ j)))) ≤
      (l : ℝ) * (⨅ τ : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ i))) := by
    obtain ⟨τ, _, hτ_min⟩ := Finset.exists_min_image Finset.univ
      (fun τ : Equiv.Perm κ ↦ ∑ i : κ, dist (x i) (y (τ i))) Finset.univ_nonempty
    have hτ_eq : (⨅ τ' : Equiv.Perm κ, ∑ i : κ, dist (x i) (y (τ' i))) =
        ∑ i : κ, dist (x i) (y (τ i)) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow τ)
        (le_ciInf fun τ' ↦ hτ_min τ' (Finset.mem_univ _))
    rw [hτ_eq]
    have hbij : ∀ i : κ,
        Nonempty ((Finset.univ.filter fun j : ι ↦ φ j = i) ≃
          (Finset.univ.filter fun j : ι ↦ ψ j = τ i)) := fun i ↦
      ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (hφ i).trans (hψ (τ i)).symm)⟩
    let e : ∀ i : κ, (Finset.univ.filter fun j : ι ↦ φ j = i) ≃
        (Finset.univ.filter fun j : ι ↦ ψ j = τ i) := fun i ↦ Classical.choice (hbij i)
    let σfun : ι → ι := fun j ↦
      (e (φ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).1
    have hσ_ψ : ∀ j : ι, ψ (σfun j) = τ (φ j) := fun j ↦
      (Finset.mem_filter.mp (e (φ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).2).2
    have hσ_inj : Injective σfun := by
      intro j₁ j₂ h
      have hφ_eq : φ j₁ = φ j₂ := τ.injective (by rw [← hσ_ψ j₁, ← hσ_ψ j₂, h])
      have hcast : ∀ {u v : κ} (hu : u = v) (hj : φ j₁ = u),
          (e v ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hu ▸ hj⟩⟩).1 =
          (e u ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj⟩⟩).1 := by
        rintro u _ rfl hj; rfl
      have heq_sub :
          (⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hφ_eq⟩⟩ :
            Finset.univ.filter fun j : ι ↦ φ j = φ j₂) =
          ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, rfl⟩⟩ := by
        apply (e (φ j₂)).injective
        apply Subtype.ext
        exact (hcast hφ_eq rfl).trans h
      exact congrArg Subtype.val heq_sub
    let σ : Equiv.Perm ι := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    refine (ciInf_le (Set.finite_range _).bddBelow σ).trans_eq ?_
    have hsum : ∑ j : ι, dist (x (φ j)) (y (ψ (σ j))) =
        ∑ j : ι, dist (x (φ j)) (y (τ (φ j))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show σ j = σfun j from rfl, hσ_ψ j]
    rw [hsum]
    have hpart : ∑ j : ι, dist (x (φ j)) (y (τ (φ j))) =
        ∑ i : κ, ∑ j ∈ Finset.univ.filter (fun j : ι ↦ φ j = i), dist (x (φ j)) (y (τ (φ j))) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext j; simp
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun j hja hjb ↦ hab ?_
        exact (Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]]
    simp [hφ i]
  exact le_antisymm hle hge

/-- **Lemma 4.1 (Birkhoff–von Neumann replication scaling)**: Let `X` be a metric space and
`m, n, l ∈ ℕ` with `0 < l`. If `x, y, x', y' : ℕ → X` satisfy that on `[m, m + l * (n - m))`
each index `i ∈ [m, n)` corresponds to `l` positions of `x'` and `l` positions of `y'` via
maps `φ, ψ` with constant fiber size `l`, then
$\inf_{\sigma \in S_{m + l(n-m), m}} \sum_{j=m}^{m + l(n-m) - 1} d(x'_j, y'_{\sigma(j)})
= l \cdot \inf_{\sigma \in S_{n, m}} \sum_{i=m}^{n - 1} d(x_i, y_{\sigma(i)})$. -/
theorem permMatchSum_replicate_eq {X : Type*} [PseudoMetricSpace X]
    {m n l : ℕ} (hl : 0 < l)
    (x y x' y' : ℕ → X)
    (φ ψ : Finset.Ico m (m + l * (n - m)) → Finset.Ico m n)
    (hφ_val : ∀ j, x' j.1 = x (φ j).1)
    (hψ_val : ∀ j, y' j.1 = y (ψ j).1)
    (hφ_card : ∀ i : Finset.Ico m n, (Finset.univ.filter fun j ↦ φ j = i).card = l)
    (hψ_card : ∀ i : Finset.Ico m n, (Finset.univ.filter fun j ↦ ψ j = i).card = l) :
    permMatchSum m (m + l * (n - m)) x' y' = (l : ℝ) * permMatchSum m n x y := by
  classical
  simp only [permMatchSum_def]
  have h1 : ∀ σ : Equiv.Perm (Finset.Ico m (m + l * (n - m))),
      ∑ j : Finset.Ico m (m + l * (n - m)), dist (x' j.1) (y' (σ j).1) =
      ∑ j : Finset.Ico m (m + l * (n - m)), dist (x (φ j).1) (y (ψ (σ j)).1) :=
    fun σ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hφ_val j, hψ_val (σ j)]
  simp_rw [h1]
  exact permMatch_replicate_fintype hl φ ψ hφ_card hψ_card
    (fun i : Finset.Ico m n ↦ x i.1) (fun i : Finset.Ico m n ↦ y i.1)

end Lemma41

/-! ### 2. Subset matching, fiber maps, and quantization helpers -/

section Helpers

/-- Subset-matching identity for `permMatchSum`: if `A` and `B` are finite subsets of `[m, n)` of
cardinality `l * K` with `l > 0`, and `xhat` on `A` / `yhat` on `B` take each template value
`xbar i` / `ybar i` (`i ∈ Fin K`) with multiplicity `l`, then minimizing over bijections `A ≃ B`
yields `l * ⨅ τ : Equiv.Perm (Fin K), ∑ i : Fin K, dist (xbar i) (ybar (τ i))`. -/
lemma inf_bij_subset_replicate {X : Type*} [PseudoMetricSpace X]
    {m n K l : ℕ} (hl : 0 < l)
    (A B : Finset (Finset.Ico m n))
    (xhat yhat : ℕ → X) (xbar ybar : Fin K → X)
    (φ : A → Fin K) (ψ : B → Fin K)
    (hφ_val : ∀ k : A, xhat k.1.1 = xbar (φ k))
    (hψ_val : ∀ k : B, yhat k.1.1 = ybar (ψ k))
    (hφ_card : ∀ i : Fin K, (Finset.univ.filter fun k : A ↦ φ k = i).card = l)
    (hψ_card : ∀ i : Fin K, (Finset.univ.filter fun k : B ↦ ψ k = i).card = l) :
    (⨅ e : A ≃ B, ∑ k : A, dist (xhat k.1.1) (yhat (e k).1.1)) =
      (l : ℝ) * (⨅ τ : Equiv.Perm (Fin K), ∑ i : Fin K, dist (xbar i) (ybar (τ i))) := by
  classical
  have hcardA : A.card = K * l := by
    have h1 : A.card = ∑ i : Fin K, (Finset.univ.filter fun k : A ↦ φ k = i).card := by
      rw [← Finset.card_biUnion]
      · have heq : Finset.univ.biUnion (fun i : Fin K ↦ Finset.univ.filter fun k : A ↦ φ k = i) =
            (Finset.univ : Finset A) := by ext k; simp
        rw [heq, Finset.card_univ, Fintype.card_coe]
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun k hka hkb ↦ hab ?_
        exact (Finset.mem_filter.mp hka).2.symm.trans (Finset.mem_filter.mp hkb).2
    rw [h1]
    simp_rw [hφ_card]
    simp
  have hcardB : B.card = K * l := by
    have h1 : B.card = ∑ i : Fin K, (Finset.univ.filter fun k : B ↦ ψ k = i).card := by
      rw [← Finset.card_biUnion]
      · have heq : Finset.univ.biUnion (fun i : Fin K ↦ Finset.univ.filter fun k : B ↦ ψ k = i) =
            (Finset.univ : Finset B) := by ext k; simp
        rw [heq, Finset.card_univ, Fintype.card_coe]
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun k hka hkb ↦ hab ?_
        exact (Finset.mem_filter.mp hka).2.symm.trans (Finset.mem_filter.mp hkb).2
    rw [h1]
    simp_rw [hψ_card]
    simp
  have hne_equiv : Nonempty (A ≃ B) := ⟨Fintype.equivOfCardEq (by simp [hcardA, hcardB])⟩
  let e₀ : A ≃ B := Classical.choice hne_equiv
  have hψ' : ∀ i : Fin K, (Finset.univ.filter fun k : A ↦ ψ (e₀ k) = i).card = l := fun i ↦ by
    rw [← hψ_card i]
    refine Finset.card_bij (fun k _ ↦ e₀ k) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro _ _ _ _ h; exact e₀.injective h
    · intro b hb
      exact ⟨e₀.symm b, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, by simp⟩
  have hrep := permMatch_replicate_fintype hl φ (fun k : A ↦ ψ (e₀ k)) hφ_card hψ' xbar ybar
  rw [← hrep]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun σ ↦ ?_
    refine (ciInf_le (Set.finite_range _).bddBelow (σ.trans e₀)).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : ((σ.trans e₀) k).1.1 = (e₀ (σ k)).1.1 := rfl
    rw [hφ_val k, hsub, hψ_val (e₀ (σ k))]
  · refine le_ciInf fun e ↦ ?_
    refine (ciInf_le (Set.finite_range _).bddBelow (e.trans e₀.symm)).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : e₀ ((e.trans e₀.symm) k) = e k := by
      simp [Equiv.trans_apply]
    rw [hφ_val k, hsub, hψ_val (e k)]

/-- Quantize a point `z` using pairwise disjoint sets `U` and representatives `pts`. -/
noncomputable def quantizePt {X : Type*} {k₀ : ℕ} (U : Fin k₀ → Set X)
    (pts : Fin k₀ → X) (fallback : X) (z : X) : X :=
  let _ := Classical.propDecidable
  if h : ∃ i : Fin k₀, z ∈ U i then pts h.choose else fallback

/-- On `U i` (when `U` are pairwise disjoint), `quantizePt` equals `pts i`. -/
lemma quantizePt_eq_of_mem {X : Type*} {k₀ : ℕ} {U : Fin k₀ → Set X}
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (pts : Fin k₀ → X) (fallback : X) {z : X} {i : Fin k₀} (hz : z ∈ U i) :
    quantizePt U pts fallback z = pts i := by
  classical
  have hex : ∃ j : Fin k₀, z ∈ U j := ⟨i, hz⟩
  have heq_if : quantizePt U pts fallback z = pts hex.choose := by
    simp only [quantizePt, dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hz
  rw [heq_if, heq]

/-- Build a finite template `Fin K → Fin r₀` where each `r : Fin r₀` appears with exact
multiplicity `counts r` (assuming `∑ r, counts r = K`). -/
lemma exists_template_of_sum_eq {r₀ K : ℕ} (counts : Fin r₀ → ℕ)
    (hsum : ∑ r : Fin r₀, counts r = K) :
    ∃ f : Fin K → Fin r₀,
      ∀ r : Fin r₀, (Finset.univ.filter fun i : Fin K ↦ f i = r).card = counts r := by
  classical
  let σType := Σ r : Fin r₀, Fin (counts r)
  have hcard : Fintype.card σType = K := by simp [σType, hsum]
  let e : Fin K ≃ σType := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).1, fun r ↦ ?_⟩
  have h1 : (Finset.univ.filter fun i : Fin K ↦ (e i).1 = r).card =
      (Finset.univ.filter fun p : σType ↦ p.1 = r).card := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      exact ⟨e.symm p, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩, by simp⟩
  have h2 : (Finset.univ.filter fun p : σType ↦ p.1 = r).card = counts r := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (counts r))))
      (fun p hp ↦ Fin.cast (congrArg counts (Finset.mem_filter.mp hp).2) p.2)
      ?_ ?_ ?_).trans ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 = r := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = r := (Finset.mem_filter.mp hp₂).2
      have hcast_eq : ∀ {u v : Fin r₀} (hu : u = r) (hv : v = r)
          (a : Fin (counts u)) (b : Fin (counts v)),
          Fin.cast (congrArg counts hu) a = Fin.cast (congrArg counts hv) b →
          (⟨u, a⟩ : σType) = ⟨v, b⟩ := by
        rintro u v rfl rfl a b h
        exact congrArg (Sigma.mk _) (Fin.ext (by simpa using congrArg Fin.val h))
      exact hcast_eq h1 h2 p₁.2 p₂.2 heq
    · intro k _
      exact ⟨⟨r, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · simp only [Finset.card_univ, Fintype.card_fin]
  exact h1.trans h2

/-- Given `K ≤ ∑ s, m s`, truncate `m` to `m' ≤ m` with `∑ s, m' s = K`. -/
lemma exists_truncation_sum_eq {s₀ : ℕ} (m : Fin s₀ → ℕ) {K : ℕ}
    (hK : K ≤ ∑ s : Fin s₀, m s) :
    ∃ m' : Fin s₀ → ℕ, (∀ s, m' s ≤ m s) ∧ ∑ s : Fin s₀, m' s = K := by
  induction s₀ generalizing K with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hK
    exact ⟨fun s ↦ s.elim0, fun s ↦ s.elim0, by simp [hK]⟩
  | succ k ih =>
    rw [Fin.sum_univ_castSucc] at hK
    let lastVal : ℕ := min (m (Fin.last k)) K
    have hrem : K - lastVal ≤ ∑ i : Fin k, m i.castSucc := by
      simp only [lastVal]; omega
    obtain ⟨m0, hm0_le, hm0_sum⟩ := ih (fun i ↦ m i.castSucc) hrem
    refine ⟨Fin.snoc m0 lastVal, fun s ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) s
      · simp only [Fin.snoc_last, lastVal]; exact min_le_left _ _
      · simp only [Fin.snoc_castSucc]; exact hm0_le i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hm0_sum]
      have : lastVal ≤ K := min_le_right _ _
      omega

/-- Build an $l$-to-1 fiber map `φ : (Finset.univ.biUnion Ax) → Fin K` matching the template
`f : Fin K → Fin r₀` and quantized orbit sequence `orb`. -/
lemma exists_fiber_map_of_biUnion_card_eq {X α : Type*} {r₀ K l : ℕ}
    [DecidableEq α] {U : Fin r₀ → Set X}
    (hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (rep : Fin r₀ → X) (fallback : X) (orb : α → X)
    (Ax : Fin r₀ → Finset α)
    (hAx_sub : ∀ r k, k ∈ Ax r → orb k ∈ U r)
    (hAx_disj : Pairwise fun i j ↦ Disjoint (Ax i) (Ax j))
    (counts : Fin r₀ → ℕ)
    (hAx_card : ∀ r, (Ax r).card = l * counts r)
    (f : Fin K → Fin r₀)
    (hf : ∀ r, (Finset.univ.filter fun i : Fin K ↦ f i = r).card = counts r) :
    ∃ φ : (↥(Finset.univ.biUnion Ax) → Fin K),
      (∀ k : ↥(Finset.univ.biUnion Ax),
        quantizePt U rep fallback (orb k.1) = rep (f (φ k))) ∧
      (∀ i : Fin K, (Finset.univ.filter fun k ↦ φ k = i).card = l) := by
  classical
  let A : Finset α := Finset.univ.biUnion Ax
  have hbij_r : ∀ r : Fin r₀,
      Nonempty ((Ax r) ≃ ({i : Fin K // f i = r} × Fin l)) := fun r ↦ by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, hAx_card r]
    have hc : Fintype.card {i : Fin K // f i = r} = counts r := by
      rw [Fintype.card_subtype]; exact hf r
    rw [hc, mul_comm]
  let eA : ∀ r : Fin r₀, (Ax r) ≃ ({i : Fin K // f i = r} × Fin l) :=
    fun r ↦ Classical.choice (hbij_r r)
  let φ : A → Fin K := fun k ↦
    let r := (Finset.mem_biUnion.mp k.2).choose
    have hr : k.1 ∈ Ax r := (Finset.mem_biUnion.mp k.2).choose_spec.2
    (eA r ⟨k.1, hr⟩).1.1
  refine ⟨φ, ?_, fun i ↦ ?_⟩
  · intro k
    set r := (Finset.mem_biUnion.mp k.2).choose
    have hr : k.1 ∈ Ax r := (Finset.mem_biUnion.mp k.2).choose_spec.2
    have hmem : orb k.1 ∈ U r := hAx_sub r k.1 hr
    have hq : quantizePt U rep fallback (orb k.1) = rep r :=
      quantizePt_eq_of_mem hU_disj rep fallback hmem
    have hfx_eq : f (φ k) = r := (eA r ⟨k.1, hr⟩).1.2
    rw [hq, hfx_eq]
  · set r := f i
    have hmemA : ∀ (k : A) (hk : φ k = i), k.1 ∈ Ax r := fun k hk ↦ by
      set r' := (Finset.mem_biUnion.mp k.2).choose
      have hr' : k.1 ∈ Ax r' := (Finset.mem_biUnion.mp k.2).choose_spec.2
      have hfeq : f (φ k) = r' := (eA r' ⟨k.1, hr'⟩).1.2
      have hrr' : r' = r := hfeq.symm.trans (congrArg f hk)
      exact hrr' ▸ hr'
    have hfst : ∀ (k : A) (hk : φ k = i), (eA r ⟨k.1, hmemA k hk⟩).1 = ⟨i, rfl⟩ := fun k hk ↦ by
      apply Subtype.ext
      set r' := (Finset.mem_biUnion.mp k.2).choose
      have hr' : k.1 ∈ Ax r' := (Finset.mem_biUnion.mp k.2).choose_spec.2
      have hfeq : f (φ k) = r' := (eA r' ⟨k.1, hr'⟩).1.2
      have hrr' : r' = r := hfeq.symm.trans (congrArg f hk)
      have hcast : ∀ {u v : Fin r₀} (h : u = v) (hu : k.1 ∈ Ax u),
          (eA v ⟨k.1, h ▸ hu⟩).1.1 = (eA u ⟨k.1, hu⟩).1.1 := by
        rintro u _ rfl hu; rfl
      exact (hcast hrr' hr').trans hk
    have hbi : (Finset.univ.filter fun k : A ↦ φ k = i).card =
        (Finset.univ : Finset (Fin l)).card := by
      refine Finset.card_bij
        (fun k hk ↦ (eA r ⟨k.1, hmemA k (Finset.mem_filter.mp hk).2⟩).2)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := hfst k₁ (Finset.mem_filter.mp hk₁).2
        have h2 := hfst k₂ (Finset.mem_filter.mp hk₂).2
        have hpair : eA r ⟨k₁.1, hmemA k₁ (Finset.mem_filter.mp hk₁).2⟩ =
            eA r ⟨k₂.1, hmemA k₂ (Finset.mem_filter.mp hk₂).2⟩ :=
          Prod.ext (h1.trans h2.symm) heq
        have hval : (⟨k₁.1, hmemA k₁ (Finset.mem_filter.mp hk₁).2⟩ : Ax r).1 =
            (⟨k₂.1, hmemA k₂ (Finset.mem_filter.mp hk₂).2⟩ : Ax r).1 :=
          congrArg Subtype.val ((eA r).injective hpair)
        exact Subtype.ext hval
      · intro t _
        let k0 : Ax r := (eA r).symm (⟨i, rfl⟩, t)
        have hk0A : k0.1 ∈ A := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, k0.2⟩
        let k : A := ⟨k0.1, hk0A⟩
        have hφk : φ k = i := by
          set r' := (Finset.mem_biUnion.mp k.2).choose
          have hr' : k.1 ∈ Ax r' := (Finset.mem_biUnion.mp k.2).choose_spec.2
          have hrr' : r' = r := by
            by_contra hne
            exact Finset.disjoint_left.mp (hAx_disj hne) hr' k0.2
          have hcast : ∀ {u v : Fin r₀} (h : u = v) (hu : k.1 ∈ Ax u),
              (eA u ⟨k.1, hu⟩).1.1 = (eA v ⟨k.1, h ▸ hu⟩).1.1 := by
            rintro u _ rfl hu; rfl
          change (eA r' ⟨k.1, hr'⟩).1.1 = i
          rw [hcast hrr' hr']
          have hsub : (⟨k.1, hrr' ▸ hr'⟩ : Ax r) = k0 := rfl
          rw [hsub]
          simp [k0]
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφk⟩, ?_⟩
        have hsub : (⟨k.1, hmemA k hφk⟩ : Ax r) = k0 := rfl
        rw [hsub]
        simp [k0]
    simpa using hbi

end Helpers

end Papers.arxiv_2401_09744
