module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05512.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Equivalence of MPLSE and MSup-LE and Star-Graph Counterexamples

This module establishes the affine spectral equivalence between negative-perturbation MPLSE
and MSup-LE (with perturbation parameter scaled by `τ`), together with compiling
counterexamples on connected star graphs `K_{1,4}` and `K_{1,3}` refuting the unscaled
(`τ ≠ 1`) and positive-sign variants in `arXiv:2406.05512v1`, proved under standard Lean
axioms.

## Main declarations

- **Equivalence of MPLSE and MSup-LE**: `stochasticLaplacian_mem_doublyStochastic_of_maxDegree`,
  `one_sub_smul_perturbedLaplacianNeg`, `isMPLSENegOptimal_iff_isMSupLEOptimal`,
  `isMPLSEOptimal_neg_iff_isMSupLEOptimal`,
  `argmax_perturbedLaplacianNeg_eq_argmin_superStochasticMatrix`,
  `argmax_perturbedLaplacian_neg_eq_argmin_superStochasticMatrix`.
- **Star-graph counterexamples**: `starGraph_degree_lt`,
  `not_isMPLSENegOptimal_iff_isMSupLEOptimal_unscaled`,
  `not_isMPLSEOptimal_iff_isMSupLEOptimal_plus`,
  `not_isMPLSEOptimal_iff_isMSupLEOptimal_plus_scaled`.

## Source correspondence

Corresponds to `main.tex` and `appendix.tex`:
- `\label{eq:tau:inequality}` -> `stochasticLaplacian_mem_doublyStochastic_of_maxDegree`.
- `\label{thm:superstochastic_eigenshift}` -> `isMPLSENegOptimal_iff_isMSupLEOptimal`,
  `isMPLSEOptimal_neg_iff_isMSupLEOptimal`,
  `argmax_perturbedLaplacianNeg_eq_argmin_superStochasticMatrix`,
  `argmax_perturbedLaplacian_neg_eq_argmin_superStochasticMatrix`.

## Formalization notes

- In `\label{def:optim:all3}` (`premain.tex`, line 279) and
  `\label{thm:superstochastic_eigenshift}` (`main.tex`, line 236; `appendix.tex`, lines
  193--228), Eq. (2) writes
  `^S\tilde{L}_n := L_n - \epsilon \sum_{j \in S} e_j e_j^T` (whereas Sections 3--4 use
  `+ \epsilon` for `^S\tilde{L}_n`) and
  `^S\tilde{Z}_n := Z_n + \epsilon \sum_{j \in S} e_j e_j^T` without scaling `\epsilon` by
  `\tau` in `^S\tilde{Z}_n`, while `appendix.tex` line 209 writes
  `I_n - \tau ^S\tilde{L}_n = Z_n + \tau \epsilon \sum_{j \in S} e_j e_j^T`. Both the
  unscaled-`\epsilon` equivalence for `\tau \ne 1` (witnessed on `K_{1,4}` by
  `not_isMPLSENegOptimal_iff_isMSupLEOptimal_unscaled`) and the `+ \epsilon` equivalence claim
  (witnessed on `K_{1,3}` by `not_isMPLSEOptimal_iff_isMSupLEOptimal_plus` and
  `not_isMPLSEOptimal_iff_isMSupLEOptimal_plus_scaled`) fail under all standing assumptions.
-/

public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2406_05512

open Matrix SimpleGraph

/-! ### 1. Equivalence of MPLSE and MSup-LE -/

section Equivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Matrix identity `I - τ (L - ε E_S) = Z + (τ ε) E_S`. -/
theorem one_sub_smul_perturbedLaplacianNeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ ε : ℝ) (S : Finset V) :
    (1 : Matrix V V ℝ) - τ • perturbedLaplacianNeg G ε S =
      superStochasticMatrix G τ (τ * ε) S := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, perturbedLaplacianNeg_def,
    superStochasticMatrix_def, stochasticLaplacian_def, Matrix.add_apply, portProj_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- Repaired equivalence between negative-sign MPLSE and MSup-LE (with scaled perturbation
`τ * ε`): for every `τ > 0`, `S` maximizes `λ_min (L - ε E_S)` if and only if `S` minimizes
`λ_max (Z + (τ * ε) E_S)`. -/
theorem isMPLSENegOptimal_iff_isMSupLEOptimal [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (k : ℕ) (S : Finset V) :
    IsMPLSENegOptimal G ε k S ↔ IsMSupLEOptimal G τ (τ * ε) k S := by
  simp only [isMPLSENegOptimal_def, isMSupLEOptimal_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun S' _ ↦ ?_
  have hS :
      (isHermitian_superStochasticMatrix G τ (τ * ε) S).maxEigenvalue =
        1 - τ * (isHermitian_perturbedLaplacianNeg G ε S).minEigenvalue := by
    rw [isHermitian_maxEigenvalue_congr (one_sub_smul_perturbedLaplacianNeg G τ ε S).symm
      (isHermitian_superStochasticMatrix G τ (τ * ε) S)
      (isHermitian_one_sub_smul (isHermitian_perturbedLaplacianNeg G ε S) τ),
      maxEigenvalue_one_sub_pos_smul (isHermitian_perturbedLaplacianNeg G ε S) hτ]
  have hS' :
      (isHermitian_superStochasticMatrix G τ (τ * ε) S').maxEigenvalue =
        1 - τ * (isHermitian_perturbedLaplacianNeg G ε S').minEigenvalue := by
    rw [isHermitian_maxEigenvalue_congr (one_sub_smul_perturbedLaplacianNeg G τ ε S').symm
      (isHermitian_superStochasticMatrix G τ (τ * ε) S')
      (isHermitian_one_sub_smul (isHermitian_perturbedLaplacianNeg G ε S') τ),
      maxEigenvalue_one_sub_pos_smul (isHermitian_perturbedLaplacianNeg G ε S') hτ]
  rw [hS, hS']
  constructor <;> intro h <;> nlinarith

/-- Equivalence in terms of `perturbedLaplacian` at `-ε`. -/
theorem isMPLSEOptimal_neg_iff_isMSupLEOptimal [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (k : ℕ) (S : Finset V) :
    IsMPLSEOptimal G (-ε) k S ↔ IsMSupLEOptimal G τ (τ * ε) k S := by
  have heq : IsMPLSEOptimal G (-ε) k S ↔ IsMPLSENegOptimal G ε k S := by
    simp only [isMPLSEOptimal_def, isMPLSENegOptimal_def]
    refine and_congr_right fun _ ↦ forall₂_congr fun S' _ ↦ ?_
    rw [Matrix.IsHermitian.minEigenvalue_congr
        (perturbedLaplacianNeg_eq_perturbedLaplacian G ε S').symm
        (isHermitian_perturbedLaplacian G (-ε) S')
        (isHermitian_perturbedLaplacianNeg G ε S'),
      Matrix.IsHermitian.minEigenvalue_congr
        (perturbedLaplacianNeg_eq_perturbedLaplacian G ε S).symm
        (isHermitian_perturbedLaplacian G (-ε) S)
        (isHermitian_perturbedLaplacianNeg G ε S)]
  exact heq.trans (isMPLSENegOptimal_iff_isMSupLEOptimal G hτ ε k S)

end Equivalence

/-- Under `0 < τ` and `G.maxDegree = 0 ∨ τ < 1 / G.maxDegree`, every vertex satisfies
`τ * G.degree v < 1` and `stochasticLaplacian G τ` belongs to `doublyStochastic ℝ V`. -/
theorem stochasticLaplacian_mem_doublyStochastic_of_maxDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} (hτ0 : 0 < τ) (hτΔ : G.maxDegree = 0 ∨ τ < 1 / (G.maxDegree : ℝ)) :
    (∀ v : V, τ * (G.degree v : ℝ) < 1) ∧ stochasticLaplacian G τ ∈ doublyStochastic ℝ V := by
  have hdeg_lt : ∀ v : V, τ * (G.degree v : ℝ) < 1 := by
    intro v
    by_cases h0 : G.maxDegree = 0
    · have hdv : G.degree v = 0 := Nat.eq_zero_of_le_zero (h0 ▸ G.degree_le_maxDegree v)
      simp [hdv]
    · have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hτlt : τ < 1 / (G.maxDegree : ℝ) := hτΔ.resolve_left h0
      have hmul1 : τ * (G.degree v : ℝ) ≤ τ * (G.maxDegree : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.degree_le_maxDegree v)) hτ0.le
      have hmul2 : τ * (G.maxDegree : ℝ) < 1 := (lt_div_iff₀ hΔpos).mp hτlt
      exact hmul1.trans_lt hmul2
  exact ⟨hdeg_lt, stochasticLaplacian_mem_doublyStochastic G hτ0.le fun v ↦ (hdeg_lt v).le⟩

/-- Set-equality form of `isMPLSENegOptimal_iff_isMSupLEOptimal`: the `k`-element subsets
maximizing `λ_min (L - ε E_S)` equal those minimizing `λ_max (Z + (τ * ε) E_S)`. -/
theorem argmax_perturbedLaplacianNeg_eq_argmin_superStochasticMatrix
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (k : ℕ) :
    @Finset.filter _ (IsMPLSENegOptimal G ε k) (Classical.decPred _) Finset.univ =
      @Finset.filter _ (IsMSupLEOptimal G τ (τ * ε) k) (Classical.decPred _) Finset.univ := by
  classical
  exact Finset.filter_congr fun S _ ↦ isMPLSENegOptimal_iff_isMSupLEOptimal G hτ ε k S

/-- Set-equality form of `isMPLSEOptimal_neg_iff_isMSupLEOptimal`: the `k`-element subsets
maximizing `λ_min (L - ε E_S)` equal those minimizing `λ_max (Z + (τ * ε) E_S)`. -/
theorem argmax_perturbedLaplacian_neg_eq_argmin_superStochasticMatrix
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (k : ℕ) :
    @Finset.filter _ (IsMPLSEOptimal G (-ε) k) (Classical.decPred _) Finset.univ =
      @Finset.filter _ (IsMSupLEOptimal G τ (τ * ε) k) (Classical.decPred _) Finset.univ := by
  classical
  exact Finset.filter_congr fun S _ ↦ isMPLSEOptimal_neg_iff_isMSupLEOptimal G hτ ε k S

/-! ### 2. Compiled-Statement Errata Counterexamples on Star Graphs -/

section ErrataWitnesses

/-- Every vertex of `SimpleGraph.starGraph (0 : Fin (m + 1))` has degree at most `m`
(`τ * deg(v) < 1` whenever `0 < τ` and `τ * m < 1`). -/
theorem starGraph_degree_lt {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτm : τ * (m : ℝ) < 1)
    (v : Fin (m + 1)) :
    τ * ((starGraph (0 : Fin (m + 1))).degree v : ℝ) < 1 := by
  have hdeg : (starGraph (0 : Fin (m + 1))).degree v ≤ m := by
    have hcard := (starGraph (0 : Fin (m + 1))).degree_lt_card_verts v
    rw [Fintype.card_fin] at hcard
    omega
  have hle : ((starGraph (0 : Fin (m + 1))).degree v : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hdeg
  nlinarith

private lemma starGraph_perturbed_quad {m : ℕ} (ε : ℝ) (S : Finset (Fin (m + 1)))
    (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε S *ᵥ x) =
      (∑ j : Fin m, (x 0 - x j.succ) ^ 2) + ε * ∑ i ∈ S, x i ^ 2 := by
  rw [perturbedLaplacian_def, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_portProj_mulVec]
  congr 1
  have hlin := (starGraph (0 : Fin (m + 1))).lapMatrix_toLinearMap₂' ℝ x
  rw [Matrix.toLinearMap₂'_apply'] at hlin
  rw [hlin]
  have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (starGraph (0 : Fin (m + 1))).Adj i j then (x i - x j) ^ 2 else 0) =
      2 * ∑ j : Fin m, (x 0 - x j.succ) ^ 2 := by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (m + 1),
        if (starGraph (0 : Fin (m + 1))).Adj 0 j then (x 0 - x j) ^ 2 else 0) =
        ∑ j : Fin m, (x 0 - x j.succ) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp [SimpleGraph.starGraph_adj, Fin.succ_ne_zero, eq_comm]
    have hrest : (∑ i : Fin m, ∑ j : Fin (m + 1),
        if (starGraph (0 : Fin (m + 1))).Adj i.succ j then (x i.succ - x j) ^ 2 else 0) =
        ∑ i : Fin m, (x 0 - x i.succ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      have hsucc0 : (starGraph (0 : Fin (m + 1))).Adj i.succ 0 :=
        SimpleGraph.starGraph_adj.mpr ⟨Fin.succ_ne_zero i, Or.inr rfl⟩
      have hsucc_succ :
          ∀ j : Fin m, ¬ (starGraph (0 : Fin (m + 1))).Adj i.succ j.succ := by
        intro j; simp [SimpleGraph.starGraph_adj, Fin.succ_ne_zero]
      simp only [hsucc0, ↓reduceIte, hsucc_succ, Finset.sum_const_zero, add_zero]
      ring
    rw [h0, hrest]
    ring
  rw [hsplit]
  ring

private lemma starGraph_minEigenvalue_perm {m : ℕ} (ε : ℝ)
    (S₁ S₂ : Finset (Fin (m + 1))) (e : Equiv.Perm (Fin (m + 1))) (he0 : e 0 = 0)
    (hS : Finset.image e S₁ = S₂) :
    (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε S₁).minEigenvalue =
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε S₂).minEigenvalue := by
  have hle : ∀ T₁ T₂ : Finset (Fin (m + 1)), ∀ g : Equiv.Perm (Fin (m + 1)),
      g 0 = 0 → Finset.image g T₁ = T₂ →
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε T₁).minEigenvalue ≤
        (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε T₂).minEigenvalue := by
    intro T₁ T₂ g hg0 hgT
    refine le_minEigenvalue_of_forall_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε T₂) fun y ↦ ?_
    let w : Fin (m + 1) → ℝ := fun u ↦ y (g u)
    have hnorm : w ⬝ᵥ w = y ⬝ᵥ y := by
      simpa [dotProduct, w] using (Equiv.sum_comp g fun u ↦ y u * y u)
    have hlap : w ⬝ᵥ ((starGraph (0 : Fin (m + 1))).lapMatrix ℝ *ᵥ w) =
        y ⬝ᵥ ((starGraph (0 : Fin (m + 1))).lapMatrix ℝ *ᵥ y) := by
      have hadj : ∀ u v,
          (starGraph (0 : Fin (m + 1))).Adj (g u) (g v) ↔
            (starGraph (0 : Fin (m + 1))).Adj u v := by
        intro u v
        rw [SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
        have hzero : ∀ z : Fin (m + 1), g z = 0 ↔ z = 0 := fun z ↦
          ⟨fun h ↦ g.injective (h.trans hg0.symm), fun h ↦ (congrArg g h).trans hg0⟩
        rw [g.injective.ne_iff, hzero u, hzero v]
      have he1 := (starGraph (0 : Fin (m + 1))).lapMatrix_toLinearMap₂' ℝ w
      have he2 := (starGraph (0 : Fin (m + 1))).lapMatrix_toLinearMap₂' ℝ y
      rw [Matrix.toLinearMap₂'_apply'] at he1 he2
      rw [he1, he2]
      congr 1
      have houter : (∑ i, ∑ j,
          if (starGraph (0 : Fin (m + 1))).Adj i j then (w i - w j) ^ 2 else 0) =
          ∑ i, ∑ j, if (starGraph (0 : Fin (m + 1))).Adj (g i) (g j)
            then (y (g i) - y (g j)) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hadj i j, w]
      rw [houter]
      trans (∑ i, ∑ j,
          if (starGraph (0 : Fin (m + 1))).Adj (g i) j then (y (g i) - y j) ^ 2 else 0)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Equiv.sum_comp g fun j ↦
          if (starGraph (0 : Fin (m + 1))).Adj (g i) j then (y (g i) - y j) ^ 2 else 0
      · exact Equiv.sum_comp g fun i ↦
          ∑ j, if (starGraph (0 : Fin (m + 1))).Adj i j then (y i - y j) ^ 2 else 0
    have hport : ∑ u ∈ T₁, w u ^ 2 = ∑ v ∈ T₂, y v ^ 2 := by
      rw [← hgT, Finset.sum_image (fun a _ b _ h ↦ g.injective h)]
    have hquad : w ⬝ᵥ (perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε T₁ *ᵥ w) =
        y ⬝ᵥ (perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε T₂ *ᵥ y) := by
      simp only [perturbedLaplacian_def, add_mulVec, dotProduct_add, smul_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_portProj_mulVec, hlap, hport]
    have hmin := (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin (m + 1))) ε T₁).minEigenvalue_mul_dotProduct_le w
    rw [hnorm, hquad] at hmin
    exact hmin
  refine le_antisymm (hle S₁ S₂ e he0 hS)
    (hle S₂ S₁ e.symm ((Equiv.symm_apply_eq e).mpr he0.symm) ?_)
  ext x; rw [← hS]; simp

private lemma starGraph_two_orbits {m : ℕ} (hm : 2 ≤ m) (ε : ℝ)
    {S : Finset (Fin (m + 1))} (hcard : S.card = 2) :
    (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε S).minEigenvalue =
        (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε
          {0, ⟨1, by omega⟩}).minEigenvalue ∨
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε S).minEigenvalue =
        (isHermitian_perturbedLaplacian (starGraph (0 : Fin (m + 1))) ε
          {⟨1, by omega⟩, ⟨2, by omega⟩}).minEigenvalue := by
  let f1 : Fin (m + 1) := ⟨1, by omega⟩
  let f2 : Fin (m + 1) := ⟨2, by omega⟩
  have hf01 : f1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [f1] at this
  have hf02 : f2 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [f2] at this
  have hf12 : f2 ≠ f1 := by intro h; have := congrArg Fin.val h; simp [f1, f2] at this
  rw [Finset.card_eq_two] at hcard
  obtain ⟨a, b, hab, rfl⟩ := hcard
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := hab.symm
    left
    refine (starGraph_minEigenvalue_perm ε {0, f1} {0, b}
      (Equiv.swap f1 b) ?_ ?_).symm
    · exact Equiv.swap_apply_of_ne_of_ne hf01.symm hb0.symm
    · ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hf01.symm hb0.symm)
        · exact Or.inr (Equiv.swap_apply_left _ _)
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, Equiv.swap_apply_of_ne_of_ne hf01.symm hb0.symm⟩
        · exact ⟨f1, Or.inr rfl, Equiv.swap_apply_left _ _⟩
  · by_cases hb0 : b = 0
    · subst hb0
      left
      rw [Finset.pair_comm]
      refine (starGraph_minEigenvalue_perm ε {0, f1} {0, a}
        (Equiv.swap f1 a) ?_ ?_).symm
      · exact Equiv.swap_apply_of_ne_of_ne hf01.symm (Ne.symm ha0)
      · ext x
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨y, rfl | rfl, rfl⟩
          · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hf01.symm (Ne.symm ha0))
          · exact Or.inr (Equiv.swap_apply_left _ _)
        · rintro (rfl | rfl)
          · exact ⟨0, Or.inl rfl, Equiv.swap_apply_of_ne_of_ne hf01.symm (Ne.symm ha0)⟩
          · exact ⟨f1, Or.inr rfl, Equiv.swap_apply_left _ _⟩
    · right
      let e1 : Equiv.Perm (Fin (m + 1)) := Equiv.swap f1 a
      let b' := e1.symm b
      have hb'1 : b' ≠ f1 := fun h ↦ hab ((Equiv.symm_apply_eq e1).mp h).symm
      have hb'0 : b' ≠ 0 := by
        intro h
        have h1 : b = e1 0 := (Equiv.symm_apply_eq e1).mp h
        rw [Equiv.swap_apply_of_ne_of_ne hf01.symm (Ne.symm ha0)] at h1
        exact hb0 h1
      let e2 : Equiv.Perm (Fin (m + 1)) := Equiv.swap f2 b'
      let e := e2.trans e1
      have he0 : e 0 = 0 := by
        simp only [e, Equiv.trans_apply, e2, e1]
        rw [Equiv.swap_apply_of_ne_of_ne hf02.symm hb'0.symm,
          Equiv.swap_apply_of_ne_of_ne hf01.symm (Ne.symm ha0)]
      have hef1 : e f1 = a := by
        simp only [e, Equiv.trans_apply, e2, e1]
        rw [Equiv.swap_apply_of_ne_of_ne hf12.symm hb'1.symm, Equiv.swap_apply_left]
      have hef2 : e f2 = b := by
        simp [e, e2, b']
      refine (starGraph_minEigenvalue_perm ε {f1, f2} {a, b} e he0 ?_).symm
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl hef1
        · exact Or.inr hef2
      · rintro (rfl | rfl)
        · exact ⟨f1, Or.inl rfl, hef1⟩
        · exact ⟨f2, Or.inr rfl, hef2⟩

/-- Counterexample to unscaled-`ε` equivalence between `IsMPLSENegOptimal` and
`IsMSupLEOptimal`: on the connected 5-vertex star graph `SimpleGraph.starGraph (0 : Fin 5)`
(`K_{1,4}`, `Δ = 4`) with `0 < τ = 1/10 < 1/4`, `ε = 1/2 > 0`, and `k = 2`, `S = {0, 1}`
satisfies `IsMPLSENegOptimal` (`L - (1/2) E_S`) but fails `IsMSupLEOptimal`
(`Z + (1/2) E_S` without `τ * ε`). -/
theorem not_isMPLSENegOptimal_iff_isMSupLEOptimal_unscaled :
    (starGraph (0 : Fin 5)).Connected ∧ (0 : ℝ) < 1 / 10 ∧
      (∀ v : Fin 5, (1 / 10 : ℝ) * ((starGraph (0 : Fin 5)).degree v : ℝ) < 1) ∧
      (0 : ℝ) < 1 / 2 ∧
      ¬ (IsMPLSENegOptimal (starGraph (0 : Fin 5)) (1 / 2) 2 ({0, 1} : Finset (Fin 5)) ↔
          IsMSupLEOptimal (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) 2
            ({0, 1} : Finset (Fin 5))) := by
  refine ⟨connected_starGraph (0 : Fin 5), by norm_num,
    starGraph_degree_lt (by norm_num) (by norm_num), by norm_num, ?_⟩
  let S₀ : Finset (Fin 5) := {0, 1}
  let S₁ : Finset (Fin 5) := {1, 2}
  have hhi1 :
      (-1 / 4 : ℝ) ≤ (isHermitian_perturbedLaplacian
        (starGraph (0 : Fin 5)) (-(1 / 2)) S₀).minEigenvalue := by
    refine le_minEigenvalue_of_forall_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-(1 / 2)) S₀) fun x ↦ ?_
    rw [starGraph_perturbed_quad (m := 4), Fin.sum_univ_four,
      show ∑ i ∈ S₀, x i ^ 2 = x 0 ^ 2 + x 1 ^ 2 from Finset.sum_pair (by decide),
      dotProduct, Fin.sum_univ_five]
    have hsucc : x (Fin.succ (0 : Fin 4)) = x 1 ∧ x (Fin.succ (1 : Fin 4)) = x 2 ∧
        x (Fin.succ (2 : Fin 4)) = x 3 ∧ x (Fin.succ (3 : Fin 4)) = x 4 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hsucc.1, hsucc.2.1, hsucc.2.2.1, hsucc.2.2.2]
    have hdiff : ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2) +
        (-(1 / 2)) * (x 0 ^ 2 + x 1 ^ 2) -
        (-1 / 4 : ℝ) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) =
        (15 / 4) * (x 0 - (4 / 15) * x 1 - (4 / 15) * x 2 - (4 / 15) * x 3 -
          (4 / 15) * x 4) ^ 2 +
        (29 / 60) * (x 1 - (16 / 29) * x 2 - (16 / 29) * x 3 - (16 / 29) * x 4) ^ 2 +
        (97 / 116) * (x 2 - (48 / 97) * x 3 - (48 / 97) * x 4) ^ 2 +
        (245 / 388) * (x 3 - (48 / 49) * x 4) ^ 2 +
        (5 / 196) * x 4 ^ 2 := by ring
    have hnn : 0 ≤
        (15 / 4) * (x 0 - (4 / 15) * x 1 - (4 / 15) * x 2 - (4 / 15) * x 3 -
          (4 / 15) * x 4) ^ 2 +
        (29 / 60) * (x 1 - (16 / 29) * x 2 - (16 / 29) * x 3 - (16 / 29) * x 4) ^ 2 +
        (97 / 116) * (x 2 - (48 / 97) * x 3 - (48 / 97) * x 4) ^ 2 +
        (245 / 388) * (x 3 - (48 / 49) * x 4) ^ 2 +
        (5 / 196) * x 4 ^ 2 := by positivity
    linarith
  have hlo1 : (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 5)) (-(1 / 2)) S₁).minEigenvalue < -1 / 4 := by
    let y : Fin 5 → ℝ := ![15, 20, 20, 12, 12]
    refine minEigenvalue_lt_of_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-(1 / 2)) S₁) (y := y) ?_ ?_
    · rw [dotProduct, Fin.sum_univ_five]
      norm_num [y]
    · rw [starGraph_perturbed_quad (m := 4), Fin.sum_univ_four,
        show ∑ i ∈ S₁, y i ^ 2 = y 1 ^ 2 + y 2 ^ 2 from Finset.sum_pair (by decide),
        dotProduct, Fin.sum_univ_five]
      norm_num [y]
  have hMPLSE : IsMPLSENegOptimal (starGraph (0 : Fin 5)) (1 / 2) 2 S₀ := by
    rw [isMPLSENegOptimal_def]
    refine ⟨by decide, fun S' hS' ↦ ?_⟩
    rw [Matrix.IsHermitian.minEigenvalue_congr
        (perturbedLaplacianNeg_eq_perturbedLaplacian _ _ _)
        (isHermitian_perturbedLaplacianNeg _ _ _)
        (isHermitian_perturbedLaplacian _ _ _),
      Matrix.IsHermitian.minEigenvalue_congr
        (perturbedLaplacianNeg_eq_perturbedLaplacian _ _ _)
        (isHermitian_perturbedLaplacianNeg _ _ _)
        (isHermitian_perturbedLaplacian _ _ _)]
    rcases starGraph_two_orbits (m := 4) (by omega) (-(1 / 2 : ℝ)) hS' with h1 | h2
    · exact le_of_eq h1
    · rw [h2]; exact (hlo1.trans_le hhi1).le
  have hhi2 :
      (-43 / 10 : ℝ) ≤ (isHermitian_perturbedLaplacian
        (starGraph (0 : Fin 5)) (-5) S₁).minEigenvalue := by
    refine le_minEigenvalue_of_forall_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₁) fun x ↦ ?_
    rw [starGraph_perturbed_quad (m := 4), Fin.sum_univ_four,
      show ∑ i ∈ S₁, x i ^ 2 = x 1 ^ 2 + x 2 ^ 2 from Finset.sum_pair (by decide),
      dotProduct, Fin.sum_univ_five]
    have hsucc : x (Fin.succ (0 : Fin 4)) = x 1 ∧ x (Fin.succ (1 : Fin 4)) = x 2 ∧
        x (Fin.succ (2 : Fin 4)) = x 3 ∧ x (Fin.succ (3 : Fin 4)) = x 4 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hsucc.1, hsucc.2.1, hsucc.2.2.1, hsucc.2.2.2]
    have hdiff : ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2) +
        (-5) * (x 1 ^ 2 + x 2 ^ 2) -
        (-43 / 10 : ℝ) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) =
        (83 / 10) * (x 0 - (10 / 83) * x 1 - (10 / 83) * x 2 - (10 / 83) * x 3 -
          (10 / 83) * x 4) ^ 2 +
        (149 / 830) * (x 1 - (100 / 149) * x 2 - (100 / 149) * x 3 - (100 / 149) * x 4) ^ 2 +
        (147 / 1490) * (x 2 - (100 / 49) * x 3 - (100 / 49) * x 4) ^ 2 +
        (2297 / 490) * (x 3 - (300 / 2297) * x 4) ^ 2 +
        (105841 / 22970) * x 4 ^ 2 := by ring
    have hnn : 0 ≤
        (83 / 10) * (x 0 - (10 / 83) * x 1 - (10 / 83) * x 2 - (10 / 83) * x 3 -
          (10 / 83) * x 4) ^ 2 +
        (149 / 830) * (x 1 - (100 / 149) * x 2 - (100 / 149) * x 3 - (100 / 149) * x 4) ^ 2 +
        (147 / 1490) * (x 2 - (100 / 49) * x 3 - (100 / 49) * x 4) ^ 2 +
        (2297 / 490) * (x 3 - (300 / 2297) * x 4) ^ 2 +
        (105841 / 22970) * x 4 ^ 2 := by positivity
    linarith
  have hlo2 : (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 5)) (-5) S₀).minEigenvalue < -43 / 10 := by
    let y : Fin 5 → ℝ := ![7, 20, 1, 1, 1]
    refine minEigenvalue_lt_of_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₀) (y := y) ?_ ?_
    · rw [dotProduct, Fin.sum_univ_five]
      norm_num [y]
    · rw [starGraph_perturbed_quad (m := 4), Fin.sum_univ_four,
        show ∑ i ∈ S₀, y i ^ 2 = y 0 ^ 2 + y 1 ^ 2 from Finset.sum_pair (by decide),
        dotProduct, Fin.sum_univ_five]
      norm_num [y]
  have hnotMSup : ¬ IsMSupLEOptimal (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) 2 S₀ := by
    rw [isMSupLEOptimal_def]
    rintro ⟨_, hopt⟩
    have hle := hopt S₁ (by decide)
    have hZ0 : superStochasticMatrix (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) S₀ =
        (1 : Matrix (Fin 5) (Fin 5) ℝ) -
          (1 / 10 : ℝ) • perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₀ := by
      have h := one_sub_smul_perturbedLaplacianNeg (starGraph (0 : Fin 5)) (1 / 10) 5 S₀
      rw [perturbedLaplacianNeg_eq_perturbedLaplacian] at h
      norm_num at h
      exact h.symm
    have hZ1 : superStochasticMatrix (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) S₁ =
        (1 : Matrix (Fin 5) (Fin 5) ℝ) -
          (1 / 10 : ℝ) • perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₁ := by
      have h := one_sub_smul_perturbedLaplacianNeg (starGraph (0 : Fin 5)) (1 / 10) 5 S₁
      rw [perturbedLaplacianNeg_eq_perturbedLaplacian] at h
      norm_num at h
      exact h.symm
    have heig0 :
        (isHermitian_superStochasticMatrix
          (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) S₀).maxEigenvalue =
          1 - (1 / 10 : ℝ) * (isHermitian_perturbedLaplacian
            (starGraph (0 : Fin 5)) (-5) S₀).minEigenvalue := by
      rw [isHermitian_maxEigenvalue_congr hZ0
        (isHermitian_superStochasticMatrix (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) S₀)
        (isHermitian_one_sub_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₀) (1 / 10)),
        maxEigenvalue_one_sub_pos_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₀) (by norm_num)]
    have heig1 :
        (isHermitian_superStochasticMatrix
          (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) S₁).maxEigenvalue =
          1 - (1 / 10 : ℝ) * (isHermitian_perturbedLaplacian
            (starGraph (0 : Fin 5)) (-5) S₁).minEigenvalue := by
      rw [isHermitian_maxEigenvalue_congr hZ1
        (isHermitian_superStochasticMatrix (starGraph (0 : Fin 5)) (1 / 10) (1 / 2) S₁)
        (isHermitian_one_sub_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₁) (1 / 10)),
        maxEigenvalue_one_sub_pos_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 5)) (-5) S₁) (by norm_num)]
    rw [heig0, heig1] at hle
    linarith
  intro hiff
  exact hnotMSup (hiff.mp hMPLSE)

private lemma starGraph4_quad_expand (ε : ℝ) (S : Finset (Fin 4)) (x : Fin 4 → ℝ) :
    x ⬝ᵥ (perturbedLaplacian (starGraph (0 : Fin 4)) ε S *ᵥ x) =
      ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2) + ε * ∑ i ∈ S, x i ^ 2 := by
  rw [starGraph_perturbed_quad (m := 3), Fin.sum_univ_three]
  rfl

private lemma starGraph4_plus_one :
    IsMPLSEOptimal (starGraph (0 : Fin 4)) 1 2 ({0, 1} : Finset (Fin 4)) := by
  let S₀ : Finset (Fin 4) := {0, 1}
  let S₁ : Finset (Fin 4) := {1, 2}
  have hhi : (1 / 3 : ℝ) ≤ (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 4)) 1 S₀).minEigenvalue := by
    refine le_minEigenvalue_of_forall_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) 1 S₀) fun x ↦ ?_
    rw [starGraph4_quad_expand,
      show ∑ i ∈ S₀, x i ^ 2 = x 0 ^ 2 + x 1 ^ 2 from Finset.sum_pair (by decide),
      dotProduct, Fin.sum_univ_four]
    have hdiff : ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2) +
        1 * (x 0 ^ 2 + x 1 ^ 2) -
        (1 / 3 : ℝ) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) =
        (11 / 3) * (x 0 - (3 / 11) * x 1 - (3 / 11) * x 2 - (3 / 11) * x 3) ^ 2 +
        (46 / 33) * (x 1 - (9 / 46) * x 2 - (9 / 46) * x 3) ^ 2 +
        (47 / 138) * (x 2 - (45 / 47) * x 3) ^ 2 +
        (4 / 141) * x 3 ^ 2 := by ring
    have hnn : 0 ≤
        (11 / 3) * (x 0 - (3 / 11) * x 1 - (3 / 11) * x 2 - (3 / 11) * x 3) ^ 2 +
        (46 / 33) * (x 1 - (9 / 46) * x 2 - (9 / 46) * x 3) ^ 2 +
        (47 / 138) * (x 2 - (45 / 47) * x 3) ^ 2 +
        (4 / 141) * x 3 ^ 2 := by positivity
    linarith
  have hlo : (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 4)) 1 S₁).minEigenvalue < 1 / 3 := by
    let y : Fin 4 → ℝ := ![14, 8, 8, 20]
    refine minEigenvalue_lt_of_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) 1 S₁) (y := y) ?_ ?_
    · rw [dotProduct, Fin.sum_univ_four]
      norm_num [y]
    · rw [starGraph4_quad_expand,
        show ∑ i ∈ S₁, y i ^ 2 = y 1 ^ 2 + y 2 ^ 2 from Finset.sum_pair (by decide),
        dotProduct, Fin.sum_univ_four]
      norm_num [y]
  rw [isMPLSEOptimal_def]
  refine ⟨by decide, fun S' hS' ↦ ?_⟩
  rcases starGraph_two_orbits (m := 3) (by omega) 1 hS' with h1 | h2
  · exact le_of_eq h1
  · rw [h2]; exact (hlo.trans_le hhi).le

/-- Counterexample showing that positive-sign `IsMPLSEOptimal G ε k S` (`L + ε E_S`) is not
equivalent to unscaled `IsMSupLEOptimal G τ ε k S` (`Z + ε E_S`): witnessed on the connected
4-vertex star graph `SimpleGraph.starGraph (0 : Fin 4)` (`K_{1,3}`, `Δ = 3`) with
`0 < τ = 1/5 < 1/3`, `ε = 1 > 0`, and `k = 2`. -/
theorem not_isMPLSEOptimal_iff_isMSupLEOptimal_plus :
    (starGraph (0 : Fin 4)).Connected ∧ (0 : ℝ) < 1 / 5 ∧
      (∀ v : Fin 4, (1 / 5 : ℝ) * ((starGraph (0 : Fin 4)).degree v : ℝ) < 1) ∧
      (0 : ℝ) < 1 ∧
      ¬ (IsMPLSEOptimal (starGraph (0 : Fin 4)) 1 2 ({0, 1} : Finset (Fin 4)) ↔
          IsMSupLEOptimal (starGraph (0 : Fin 4)) (1 / 5) 1 2 ({0, 1} : Finset (Fin 4))) := by
  refine ⟨connected_starGraph (0 : Fin 4), by norm_num,
    starGraph_degree_lt (by norm_num) (by norm_num), by norm_num, ?_⟩
  let S₀ : Finset (Fin 4) := {0, 1}
  let S₁ : Finset (Fin 4) := {1, 2}
  have hhi : (-43 / 10 : ℝ) ≤ (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 4)) (-5) S₁).minEigenvalue := by
    refine le_minEigenvalue_of_forall_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₁) fun x ↦ ?_
    rw [starGraph4_quad_expand,
      show ∑ i ∈ S₁, x i ^ 2 = x 1 ^ 2 + x 2 ^ 2 from Finset.sum_pair (by decide),
      dotProduct, Fin.sum_univ_four]
    have hdiff : ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2) +
        (-5) * (x 1 ^ 2 + x 2 ^ 2) -
        (-43 / 10 : ℝ) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) =
        (73 / 10) * (x 0 - (10 / 73) * x 1 - (10 / 73) * x 2 - (10 / 73) * x 3) ^ 2 +
        (119 / 730) * (x 1 - (100 / 119) * x 2 - (100 / 119) * x 3) ^ 2 +
        (57 / 1190) * (x 2 - (100 / 19) * x 3) ^ 2 +
        (707 / 190) * x 3 ^ 2 := by ring
    have hnn : 0 ≤
        (73 / 10) * (x 0 - (10 / 73) * x 1 - (10 / 73) * x 2 - (10 / 73) * x 3) ^ 2 +
        (119 / 730) * (x 1 - (100 / 119) * x 2 - (100 / 119) * x 3) ^ 2 +
        (57 / 1190) * (x 2 - (100 / 19) * x 3) ^ 2 +
        (707 / 190) * x 3 ^ 2 := by positivity
    linarith
  have hlo : (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 4)) (-5) S₀).minEigenvalue < -43 / 10 := by
    let y : Fin 4 → ℝ := ![2, 5, 0, 0]
    refine minEigenvalue_lt_of_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₀) (y := y) ?_ ?_
    · rw [dotProduct, Fin.sum_univ_four]
      norm_num [y]
    · rw [starGraph4_quad_expand,
        show ∑ i ∈ S₀, y i ^ 2 = y 0 ^ 2 + y 1 ^ 2 from Finset.sum_pair (by decide),
        dotProduct, Fin.sum_univ_four]
      norm_num [y]
  have hnotMSup : ¬ IsMSupLEOptimal (starGraph (0 : Fin 4)) (1 / 5) 1 2 S₀ := by
    rw [isMSupLEOptimal_def]
    rintro ⟨_, hopt⟩
    have hle := hopt S₁ (by decide)
    have hZ0 : superStochasticMatrix (starGraph (0 : Fin 4)) (1 / 5) 1 S₀ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 5 : ℝ) • perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₀ := by
      have h := one_sub_smul_perturbedLaplacianNeg (starGraph (0 : Fin 4)) (1 / 5) 5 S₀
      rw [perturbedLaplacianNeg_eq_perturbedLaplacian] at h
      norm_num at h
      exact h.symm
    have hZ1 : superStochasticMatrix (starGraph (0 : Fin 4)) (1 / 5) 1 S₁ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 5 : ℝ) • perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₁ := by
      have h := one_sub_smul_perturbedLaplacianNeg (starGraph (0 : Fin 4)) (1 / 5) 5 S₁
      rw [perturbedLaplacianNeg_eq_perturbedLaplacian] at h
      norm_num at h
      exact h.symm
    have heig0 :
        (isHermitian_superStochasticMatrix
          (starGraph (0 : Fin 4)) (1 / 5) 1 S₀).maxEigenvalue =
          1 - (1 / 5 : ℝ) * (isHermitian_perturbedLaplacian
            (starGraph (0 : Fin 4)) (-5) S₀).minEigenvalue := by
      rw [isHermitian_maxEigenvalue_congr hZ0
        (isHermitian_superStochasticMatrix (starGraph (0 : Fin 4)) (1 / 5) 1 S₀)
        (isHermitian_one_sub_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₀) (1 / 5)),
        maxEigenvalue_one_sub_pos_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₀) (by norm_num)]
    have heig1 :
        (isHermitian_superStochasticMatrix
          (starGraph (0 : Fin 4)) (1 / 5) 1 S₁).maxEigenvalue =
          1 - (1 / 5 : ℝ) * (isHermitian_perturbedLaplacian
            (starGraph (0 : Fin 4)) (-5) S₁).minEigenvalue := by
      rw [isHermitian_maxEigenvalue_congr hZ1
        (isHermitian_superStochasticMatrix (starGraph (0 : Fin 4)) (1 / 5) 1 S₁)
        (isHermitian_one_sub_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₁) (1 / 5)),
        maxEigenvalue_one_sub_pos_smul
          (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-5) S₁) (by norm_num)]
    rw [heig0, heig1] at hle
    linarith
  intro hiff
  exact hnotMSup (hiff.mp starGraph4_plus_one)

/-- Even after scaling `\epsilon` by `\tau`, positive-sign `IsMPLSEOptimal G ε k S`
(`L + ε E_S`) is not equivalent to `IsMSupLEOptimal G τ (τ * ε) k S` (`Z + (τ * ε) E_S`):
witnessed on `SimpleGraph.starGraph (0 : Fin 4)` (`K_{1,3}`) with `\tau = 1/5`, `\epsilon = 1`,
`k = 2`. -/
theorem not_isMPLSEOptimal_iff_isMSupLEOptimal_plus_scaled :
    ¬ (IsMPLSEOptimal (starGraph (0 : Fin 4)) 1 2 ({0, 1} : Finset (Fin 4)) ↔
        IsMSupLEOptimal (starGraph (0 : Fin 4)) (1 / 5) ((1 / 5) * 1) 2
          ({0, 1} : Finset (Fin 4))) := by
  let S₀ : Finset (Fin 4) := {0, 1}
  let S₁ : Finset (Fin 4) := {1, 2}
  have hhi : (-2 / 3 : ℝ) ≤ (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 4)) (-1) S₁).minEigenvalue := by
    refine le_minEigenvalue_of_forall_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-1) S₁) fun x ↦ ?_
    rw [starGraph4_quad_expand,
      show ∑ i ∈ S₁, x i ^ 2 = x 1 ^ 2 + x 2 ^ 2 from Finset.sum_pair (by decide),
      dotProduct, Fin.sum_univ_four]
    have hdiff : ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2) +
        (-1) * (x 1 ^ 2 + x 2 ^ 2) -
        (-2 / 3 : ℝ) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) =
        (11 / 3) * (x 0 - (3 / 11) * x 1 - (3 / 11) * x 2 - (3 / 11) * x 3) ^ 2 +
        (13 / 33) * (x 1 - (9 / 13) * x 2 - (9 / 13) * x 3) ^ 2 +
        (8 / 39) * (x 2 - (9 / 4) * x 3) ^ 2 +
        (1 / 6) * x 3 ^ 2 := by ring
    have hnn : 0 ≤
        (11 / 3) * (x 0 - (3 / 11) * x 1 - (3 / 11) * x 2 - (3 / 11) * x 3) ^ 2 +
        (13 / 33) * (x 1 - (9 / 13) * x 2 - (9 / 13) * x 3) ^ 2 +
        (8 / 39) * (x 2 - (9 / 4) * x 3) ^ 2 +
        (1 / 6) * x 3 ^ 2 := by positivity
    linarith
  have hlo : (isHermitian_perturbedLaplacian
      (starGraph (0 : Fin 4)) (-1) S₀).minEigenvalue < -2 / 3 := by
    let y : Fin 4 → ℝ := ![14, 20, 8, 8]
    refine minEigenvalue_lt_of_dotProduct
      (isHermitian_perturbedLaplacian (starGraph (0 : Fin 4)) (-1) S₀) (y := y) ?_ ?_
    · rw [dotProduct, Fin.sum_univ_four]
      norm_num [y]
    · rw [starGraph_perturbed_quad (m := 3), Fin.sum_univ_three,
        show ∑ i ∈ S₀, y i ^ 2 = y 0 ^ 2 + y 1 ^ 2 from Finset.sum_pair (by decide),
        dotProduct, Fin.sum_univ_four]
      norm_num [y]
  have hnotNeg : ¬ IsMPLSENegOptimal (starGraph (0 : Fin 4)) 1 2 S₀ := by
    rw [isMPLSENegOptimal_def]
    rintro ⟨_, hopt⟩
    have hle := hopt S₁ (by decide)
    rw [Matrix.IsHermitian.minEigenvalue_congr
        (perturbedLaplacianNeg_eq_perturbedLaplacian _ _ _)
        (isHermitian_perturbedLaplacianNeg _ _ _)
        (isHermitian_perturbedLaplacian _ _ _),
      Matrix.IsHermitian.minEigenvalue_congr
        (perturbedLaplacianNeg_eq_perturbedLaplacian _ _ _)
        (isHermitian_perturbedLaplacianNeg _ _ _)
        (isHermitian_perturbedLaplacian _ _ _)] at hle
    linarith
  rw [← isMPLSENegOptimal_iff_isMSupLEOptimal (starGraph (0 : Fin 4))
    (by norm_num : (0 : ℝ) < 1 / 5) 1 2 S₀]
  intro hiff
  exact hnotNeg (hiff.mp starGraph4_plus_one)

end ErrataWitnesses

end Papers.arxiv_2406_05512
