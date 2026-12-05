module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.BlockApprox

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Contingency-Table Double-Coset Counting, Stirling Bounds, and Birkhoff Matrix Rounding

This module develops in Lean with standard axioms the finite-N combinatorial machinery for proving
Theorem 3.7 (`Theorem_LDP`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Contingency matrices and exact double-coset fiber counting**:
   `contingencyMatrix`, `sum_contingency_row`, `sum_contingency_col`, and
   `card_perms_with_contingency_mul_prod_factorial`.
2. **Elementary Stirling inequalities and exact contingency-entropy cancellation**:
   `pow_mul_exp_neg_le_factorial`, `factorial_le_pow_mul_exp`, and `contingency_energy_algebra`.
3. **Birkhoff–von Neumann fractional matrix rounding**: `exists_nat_matrix_round_marginals`,
   rounding any nonnegative real `m × m` matrix with integer row and column sums to a natural-number
   matrix preserving marginals and support with entrywise error `≤ m`.
4. **Refinement grids and empirical-height vertex matching**: `refineDiscreteGrid`,
   `refineUnitGrid`, `refineUnitGrid_step_le`, `refineDiscreteGrid_contains_coarse`,
   `refineDiscreteGrid_cell_sub_coarse`, and `permHeightFun_contingency_vertex`.

## Main declarations

* `Papers.arxiv_2408_14446.contingencyMatrix`,
  `Papers.arxiv_2408_14446.card_perms_with_contingency_mul_prod_factorial`: contingency tables of
  permutations and exact double-coset cardinality identity.
* `Papers.arxiv_2408_14446.exists_nat_matrix_round_marginals`: support- and marginal-preserving
  integer rounding of nonnegative real matrices via Birkhoff's theorem.
* `Papers.arxiv_2408_14446.refineDiscreteGrid`, `Papers.arxiv_2408_14446.refineUnitGrid`,
  `Papers.arxiv_2408_14446.permHeightFun_contingency_vertex`: `(M * L)`-subdivision grids and
  exact empirical-height vertex evaluation.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{Section_asymptotic_regime}` and `\label{Theorem_LDP}`: combinatorial permutation counting
  and discretization bridges for `Theorem_LDP`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Contingency Counting and Elementary Stirling Bounds -/

/-- Contingency matrix `c_{a,b} = #{j : Fin N | X.blockOf (σ j) = a ∧ Y.blockOf j = b}` of a
permutation `σ : Equiv.Perm (Fin N)` with respect to `(X, Y : DiscreteGrid m N)`. -/
def contingencyMatrix {m N : ℕ} (X Y : DiscreteGrid m N) (σ : Equiv.Perm (Fin N)) :
    Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun a b ↦
    (Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a ∧ Y.blockOf j = b).card

/-- Definitional unfolding of `contingencyMatrix`. -/
theorem contingencyMatrix_apply {m N : ℕ} (X Y : DiscreteGrid m N) (σ : Equiv.Perm (Fin N))
    (a b : Fin m) :
    contingencyMatrix X Y σ a b =
      (Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a ∧ Y.blockOf j = b).card := rfl

private lemma card_block_subtype {m N : ℕ} (X : DiscreteGrid m N) (a : Fin m) :
    Fintype.card {i : Fin N // X.blockOf i = a} = X.step a := by
  have heq : {i : Fin N // X.blockOf i = a} ≃ Fin (X.step a) :=
    { toFun := fun ⟨i, hi⟩ ↦
        have hm := hi ▸ X.mem_blockOf i
        ⟨i.val - X a.castSucc, by rw [DiscreteGrid.step_def]; omega⟩
      invFun := fun t ↦
        have hstep : X.step a = X a.succ - X a.castSucc := DiscreteGrid.step_def X a
        have hlt_a : X a.castSucc + t.val < X a.succ := by
          have ht := t.isLt; omega
        have hle_N : X a.succ ≤ N := X.apply_le a.succ
        ⟨⟨X a.castSucc + t.val, lt_of_lt_of_le hlt_a hle_N⟩,
          ((X.eq_blockOf_iff _ a).mp ⟨by dsimp; omega, hlt_a⟩).symm⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        have hm := hi ▸ X.mem_blockOf i
        ext; dsimp; omega
      right_inv := fun t ↦ by ext; dsimp; omega }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- Row sums of `contingencyMatrix X Y σ` equal `X.step`. -/
theorem sum_contingency_row {m N : ℕ} (X Y : DiscreteGrid m N) (σ : Equiv.Perm (Fin N))
    (a : Fin m) : ∑ b : Fin m, contingencyMatrix X Y σ a b = X.step a := by
  simp_rw [contingencyMatrix_apply]
  have hpart : (Finset.univ.biUnion fun b : Fin m ↦
      Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a ∧ Y.blockOf j = b) =
      Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a := by
    ext j; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun b ↦ Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a ∧ Y.blockOf j = b) :=
    fun b₁ _ b₂ _ hne ↦ Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  rw [← Finset.card_biUnion hdisj, hpart]
  have hbij : (Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a).card =
      (Finset.univ.filter fun i : Fin N ↦ X.blockOf i = a).card :=
    Finset.card_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
  rw [hbij, ← Fintype.card_subtype, card_block_subtype]

/-- Column sums of `contingencyMatrix X Y σ` equal `Y.step`. -/
theorem sum_contingency_col {m N : ℕ} (X Y : DiscreteGrid m N) (σ : Equiv.Perm (Fin N))
    (b : Fin m) : ∑ a : Fin m, contingencyMatrix X Y σ a b = Y.step b := by
  simp_rw [contingencyMatrix_apply]
  have hpart : (Finset.univ.biUnion fun a : Fin m ↦
      Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a ∧ Y.blockOf j = b) =
      Finset.univ.filter fun j : Fin N ↦ Y.blockOf j = b := by
    ext j; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun a ↦ Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ j) = a ∧ Y.blockOf j = b) :=
    fun a₁ _ a₂ _ hne ↦ Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [← Finset.card_biUnion hdisj, hpart, ← Fintype.card_subtype, card_block_subtype]

/-- Exact double-coset counting formula for permutations realizing a given contingency table `c`:
if `c` has row sums `X.step` and column sums `Y.step`, then
`#{σ : Perm (Fin N) | contingencyMatrix X Y σ = c} * ∏_{a,b} (c a b)! =
(∏_a (X.step a)!) * (∏_b (Y.step b)!)`. -/
theorem card_perms_with_contingency_mul_prod_factorial {m N : ℕ} (X Y : DiscreteGrid m N)
    (c : Matrix (Fin m) (Fin m) ℕ)
    (hrow : ∀ a, ∑ b, c a b = X.step a) (hcol : ∀ b, ∑ a, c a b = Y.step b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ contingencyMatrix X Y σ = c).card *
      (∏ a : Fin m, ∏ b : Fin m, (c a b).factorial) =
      (∏ a : Fin m, (X.step a).factorial) * (∏ b : Fin m, (Y.step b).factorial) := by
  let Idx := Σ p : Fin m × Fin m, Fin (c p.1 p.2)
  have heX_part : ∀ a : Fin m, (Σ b : Fin m, Fin (c a b)) ≃ {i : Fin N // X.blockOf i = a} :=
    fun a ↦ Fintype.equivOfCardEq (by simp [hrow a, card_block_subtype X a])
  have heY_part : ∀ b : Fin m, (Σ a : Fin m, Fin (c a b)) ≃ {j : Fin N // Y.blockOf j = b} :=
    fun b ↦ Fintype.equivOfCardEq (by simp [hcol b, card_block_subtype Y b])
  let eX : Idx ≃ Fin N :=
    { toFun := fun ⟨⟨a, b⟩, t⟩ ↦ (heX_part a ⟨b, t⟩).1
      invFun := fun i ↦
        let bt := (heX_part (X.blockOf i)).symm ⟨i, rfl⟩
        ⟨(X.blockOf i, bt.1), bt.2⟩
      left_inv := fun ⟨⟨a, b⟩, t⟩ ↦ by
        have ha : X.blockOf (heX_part a ⟨b, t⟩).1 = a := (heX_part a ⟨b, t⟩).2
        dsimp
        revert ha
        generalize h_val : (heX_part a ⟨b, t⟩).1 = i
        intro ha; subst ha
        have hsub : (⟨i, rfl⟩ : {j : Fin N // X.blockOf j = X.blockOf i}) = heX_part _ ⟨b, t⟩ :=
          Subtype.ext h_val.symm
        rw [hsub, Equiv.symm_apply_apply]
      right_inv := fun i ↦ by
        dsimp; exact congrArg Subtype.val ((heX_part (X.blockOf i)).apply_symm_apply ⟨i, rfl⟩) }
  let eY : Idx ≃ Fin N :=
    { toFun := fun ⟨⟨a, b⟩, t⟩ ↦ (heY_part b ⟨a, t⟩).1
      invFun := fun j ↦
        let at_ := (heY_part (Y.blockOf j)).symm ⟨j, rfl⟩
        ⟨(at_.1, Y.blockOf j), at_.2⟩
      left_inv := fun ⟨⟨a, b⟩, t⟩ ↦ by
        have hb : Y.blockOf (heY_part b ⟨a, t⟩).1 = b := (heY_part b ⟨a, t⟩).2
        dsimp
        revert hb
        generalize h_val : (heY_part b ⟨a, t⟩).1 = j
        intro hb; subst hb
        have hsub : (⟨j, rfl⟩ : {r : Fin N // Y.blockOf r = Y.blockOf j}) = heY_part _ ⟨a, t⟩ :=
          Subtype.ext h_val.symm
        rw [hsub, Equiv.symm_apply_apply]
      right_inv := fun j ↦ by
        dsimp; exact congrArg Subtype.val ((heY_part (Y.blockOf j)).apply_symm_apply ⟨j, rfl⟩) }
  let σ₀ : Equiv.Perm (Fin N) := eY.symm.trans eX
  have hσ₀_c : contingencyMatrix X Y σ₀ = c := by
    ext a b
    rw [contingencyMatrix_apply]
    have hbij : (Finset.univ.filter fun j : Fin N ↦ X.blockOf (σ₀ j) = a ∧ Y.blockOf j = b).card =
        (Finset.univ : Finset (Fin (c a b))).card := by
      refine Finset.card_bij (fun j hj ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · let q := eY.symm j
        have hq1 : q.1 = (a, b) := by
          have hj_eq : j = eY q := (eY.apply_symm_apply j).symm
          have hσj : σ₀ j = eX q := rfl
          have hx : X.blockOf (eX q) = q.1.1 := (heX_part q.1.1 ⟨q.1.2, q.2⟩).2
          have hy : Y.blockOf (eY q) = q.1.2 := (heY_part q.1.2 ⟨q.1.1, q.2⟩).2
          obtain ⟨ha', hb'⟩ := (Finset.mem_filter.mp hj).2
          exact Prod.ext (hx.symm.trans (hσj ▸ ha')) (hy.symm.trans (hj_eq ▸ hb'))
        exact Fin.cast (by rw [hq1]) q.2
      · intro j₁ hj₁ j₂ hj₂ heq
        apply eY.symm.injective
        have h1 : (eY.symm j₁).1 = (a, b) := by
          obtain ⟨ha', hb'⟩ := (Finset.mem_filter.mp hj₁).2
          have hx : X.blockOf (eX (eY.symm j₁)) = (eY.symm j₁).1.1 := (heX_part _ _).2
          have hy : Y.blockOf (eY (eY.symm j₁)) = (eY.symm j₁).1.2 := (heY_part _ _).2
          rw [eY.apply_symm_apply] at hy
          exact Prod.ext (hx.symm.trans ha') (hy.symm.trans hb')
        have h2 : (eY.symm j₂).1 = (a, b) := by
          obtain ⟨ha', hb'⟩ := (Finset.mem_filter.mp hj₂).2
          have hx : X.blockOf (eX (eY.symm j₂)) = (eY.symm j₂).1.1 := (heX_part _ _).2
          have hy : Y.blockOf (eY (eY.symm j₂)) = (eY.symm j₂).1.2 := (heY_part _ _).2
          rw [eY.apply_symm_apply] at hy
          exact Prod.ext (hx.symm.trans ha') (hy.symm.trans hb')
        rcases q1 : eY.symm j₁ with ⟨⟨a₁, b₁⟩, t₁⟩
        rcases q2 : eY.symm j₂ with ⟨⟨a₂, b₂⟩, t₂⟩
        rw [q1] at h1; rw [q2] at h2
        dsimp at h1 h2
        cases h1; cases h2
        have hval : ((Fin.cast _ (eY.symm j₁).2) : ℕ) = ((Fin.cast _ (eY.symm j₂).2) : ℕ) :=
          congrArg Fin.val heq
        rw [Fin.val_cast, Fin.val_cast, q1, q2] at hval
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
      · intro t _
        let q : Idx := ⟨(a, b), t⟩
        refine ⟨eY q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hσ : σ₀ (eY q) = eX q := by simp [σ₀]
          rw [hσ]
          exact ⟨(heX_part a ⟨b, t⟩).2, (heY_part b ⟨a, t⟩).2⟩
        · apply Fin.ext
          dsimp only [Fin.val_cast]
          rw [eY.symm_apply_apply]
    rw [hbij, Finset.card_fin]
  let GX := {α : Equiv.Perm (Fin N) // ∀ i, X.blockOf (α i) = X.blockOf i}
  let GY := {β : Equiv.Perm (Fin N) // ∀ j, Y.blockOf (β j) = Y.blockOf j}
  have hcard_block_perm : ∀ (Z : DiscreteGrid m N),
      Fintype.card {α : Equiv.Perm (Fin N) // ∀ i, Z.blockOf (α i) = Z.blockOf i} =
        ∏ a : Fin m, (Z.step a).factorial := fun Z ↦ by
    let e : {α : Equiv.Perm (Fin N) // ∀ i, Z.blockOf (α i) = Z.blockOf i} ≃
        ∀ a : Fin m, Equiv.Perm {i : Fin N // Z.blockOf i = a} :=
      { toFun := fun ⟨α, hα⟩ a ↦
          { toFun := fun ⟨i, hi⟩ ↦ ⟨α i, (hα i).trans hi⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨α.symm i, by rw [← hα (α.symm i), α.apply_symm_apply, hi]⟩
            left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (α.symm_apply_apply i)
            right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (α.apply_symm_apply i) }
        invFun := fun f ↦
          ⟨{ toFun := fun i ↦ (f (Z.blockOf i) ⟨i, rfl⟩).1
             invFun := fun i ↦ ((f (Z.blockOf i)).symm ⟨i, rfl⟩).1
             left_inv := fun i ↦ by
               have haux : ∀ (a : Fin m) (x : {r : Fin N // Z.blockOf r = a}),
                   ((f (Z.blockOf (f a x).1)).symm ⟨(f a x).1, rfl⟩).1 = x.1 := by
                 intro a x
                 rcases hv : f a x with ⟨i', hi'⟩
                 dsimp
                 subst hi'
                 exact congrArg Subtype.val
                   ((congrArg (f (Z.blockOf i')).symm hv.symm).trans
                     ((f (Z.blockOf i')).symm_apply_apply x))
               exact haux (Z.blockOf i) ⟨i, rfl⟩
             right_inv := fun i ↦ by
               have haux : ∀ (a : Fin m) (x : {r : Fin N // Z.blockOf r = a}),
                   (f (Z.blockOf ((f a).symm x).1) ⟨((f a).symm x).1, rfl⟩).1 = x.1 := by
                 intro a x
                 rcases hv : (f a).symm x with ⟨i', hi'⟩
                 dsimp
                 subst hi'
                 exact congrArg Subtype.val
                   ((congrArg (f (Z.blockOf i')) hv.symm).trans
                     ((f (Z.blockOf i')).apply_symm_apply x))
               exact haux (Z.blockOf i) ⟨i, rfl⟩ },
           fun i ↦ (f (Z.blockOf i) ⟨i, rfl⟩).2⟩
        left_inv := fun ⟨α, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun f ↦ funext fun a ↦ Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext (by
          cases hi; rfl) }
    rw [Fintype.card_congr e, Fintype.card_pi]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [Fintype.card_perm, card_block_subtype Z a]
  let Sc := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ contingencyMatrix X Y σ = c
  let Φ : GX × GY → Equiv.Perm (Fin N) := fun ⟨α, β⟩ ↦ α.1 * σ₀ * β.1⁻¹
  have hΦ_mem : ∀ p : GX × GY, Φ p ∈ Sc := fun ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hσ₀_c]
    ext a b; rw [contingencyMatrix_apply, contingencyMatrix_apply]
    refine Finset.card_bij (fun j _ ↦ β⁻¹ j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ β⁻¹.injective h)
      (fun k hk ↦ ⟨β k, ?_, by simp⟩)
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hα_eq := hα (σ₀ (β⁻¹ j))
        simpa [Φ, Equiv.Perm.mul_apply] using hα_eq.symm.trans h1
      · have hβ_eq := hβ (β⁻¹ j)
        rw [Equiv.Perm.inv_def, β.apply_symm_apply] at hβ_eq
        exact hβ_eq.symm.trans h2
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hβ k).trans h2⟩
      simpa [Φ, Equiv.Perm.mul_apply] using (hα (σ₀ k)).trans h1
  have hfiber : ∀ σ ∈ Sc,
      (Finset.univ.filter fun p : GX × GY ↦ Φ p = σ).card =
        ∏ a : Fin m, ∏ b : Fin m, (c a b).factorial := fun σ hσ ↦ by
    have hσ_c : contingencyMatrix X Y σ = c := (Finset.mem_filter.mp hσ).2
    let cellOf := fun (τ : Equiv.Perm (Fin N)) (k : Fin N) ↦ (X.blockOf (τ k), Y.blockOf k)
    have hcard_fib : (Finset.univ.filter fun p : GX × GY ↦ Φ p = σ).card =
        Fintype.card {β : Equiv.Perm (Fin N) // ∀ k, cellOf σ (β k) = cellOf σ₀ k} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨⟨α, hα⟩, ⟨β, hβ⟩⟩, hp⟩ ↦
            ⟨β, fun k ↦ by
              have hΦk : (α * σ₀ * β⁻¹) (β k) = σ (β k) :=
                congrFun (congrArg DFunLike.coe (Finset.mem_filter.mp hp).2) (β k)
              have hsimp : (α * σ₀ * β⁻¹) (β k) = α (σ₀ k) := by
                simp [Equiv.Perm.mul_apply]
              rw [hsimp] at hΦk
              exact Prod.ext (by dsimp [cellOf]; rw [← hΦk, hα (σ₀ k)]) (hβ k)⟩
          invFun := fun ⟨β, hcell⟩ ↦
            have hβ : ∀ j, Y.blockOf (β j) = Y.blockOf j := fun j ↦ congrArg Prod.snd (hcell j)
            have hα : ∀ i, X.blockOf ((σ * β * σ₀⁻¹) i) = X.blockOf i := fun i ↦ by
              have hc := congrArg Prod.fst (hcell (σ₀⁻¹ i))
              dsimp [cellOf] at hc
              simpa [Equiv.Perm.mul_apply] using hc
            ⟨⟨⟨σ * β * σ₀⁻¹, hα⟩, ⟨β, hβ⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp [Φ]; group⟩⟩
          left_inv := fun ⟨⟨⟨α, _⟩, ⟨β, _⟩⟩, hp⟩ ↦ by
            have heq : α * σ₀ * β⁻¹ = σ := (Finset.mem_filter.mp hp).2
            have hα_eq : σ * β * σ₀⁻¹ = α := by rw [← heq]; group
            ext1; refine Prod.ext (Subtype.ext hα_eq) rfl
          right_inv := fun ⟨β, _⟩ ↦ rfl }
    have hcard_cells : Fintype.card {β : Equiv.Perm (Fin N) // ∀ k, cellOf σ (β k) = cellOf σ₀ k} =
        ∏ p : Fin m × Fin m, (c p.1 p.2).factorial := by
      let e : {β : Equiv.Perm (Fin N) // ∀ k, cellOf σ (β k) = cellOf σ₀ k} ≃
          ∀ p : Fin m × Fin m, {k : Fin N // cellOf σ₀ k = p} ≃ {k : Fin N // cellOf σ k = p} :=
        { toFun := fun ⟨β, hβ⟩ p ↦
            { toFun := fun ⟨k, hk⟩ ↦ ⟨β k, (hβ k).trans hk⟩
              invFun := fun ⟨k', hk'⟩ ↦ ⟨β.symm k', by
                rw [← hβ (β.symm k'), β.apply_symm_apply, hk']⟩
              left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (β.symm_apply_apply k)
              right_inv := fun ⟨k', _⟩ ↦ Subtype.ext (β.apply_symm_apply k') }
          invFun := fun f ↦
            ⟨{ toFun := fun k ↦ (f (cellOf σ₀ k) ⟨k, rfl⟩).1
               invFun := fun k' ↦ ((f (cellOf σ k')).symm ⟨k', rfl⟩).1
               left_inv := fun k ↦ by
                 have haux : ∀ (p : Fin m × Fin m) (x : {r : Fin N // cellOf σ₀ r = p}),
                     ((f (cellOf σ (f p x).1)).symm ⟨(f p x).1, rfl⟩).1 = x.1 := by
                   intro p x
                   rcases hv : f p x with ⟨k', hk'⟩
                   dsimp
                   subst hk'
                   exact congrArg Subtype.val
                     ((congrArg (f (cellOf σ k')).symm hv.symm).trans
                       ((f (cellOf σ k')).symm_apply_apply x))
                 exact haux (cellOf σ₀ k) ⟨k, rfl⟩
               right_inv := fun k' ↦ by
                 have haux : ∀ (p : Fin m × Fin m) (x : {r : Fin N // cellOf σ r = p}),
                     (f (cellOf σ₀ ((f p).symm x).1) ⟨((f p).symm x).1, rfl⟩).1 = x.1 := by
                   intro p x
                   rcases hv : (f p).symm x with ⟨k, hk⟩
                   dsimp
                   subst hk
                   exact congrArg Subtype.val
                     ((congrArg (f (cellOf σ₀ k)) hv.symm).trans
                       ((f (cellOf σ₀ k)).apply_symm_apply x))
                 exact haux (cellOf σ k') ⟨k', rfl⟩ },
             fun k ↦ (f (cellOf σ₀ k) ⟨k, rfl⟩).2⟩
          left_inv := fun ⟨β, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
          right_inv := fun f ↦ funext fun p ↦ Equiv.ext fun ⟨k, hk⟩ ↦ Subtype.ext (by
            cases hk; rfl) }
      rw [Fintype.card_congr e, Fintype.card_pi]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hc0 : Fintype.card {k : Fin N // cellOf σ₀ k = p} = c p.1 p.2 := by
        rw [Fintype.card_subtype, ← hσ₀_c, contingencyMatrix_apply]
        congr 1
      have hc1 : Fintype.card {k : Fin N // cellOf σ k = p} = c p.1 p.2 := by
        rw [Fintype.card_subtype, ← hσ_c, contingencyMatrix_apply]
        congr 1
      let e0 : {k : Fin N // cellOf σ₀ k = p} ≃ Fin (c p.1 p.2) :=
        Fintype.equivOfCardEq (hc0.trans (Fintype.card_fin _).symm)
      let e1 : {k : Fin N // cellOf σ k = p} ≃ Fin (c p.1 p.2) :=
        Fintype.equivOfCardEq (hc1.trans (Fintype.card_fin _).symm)
      rw [Fintype.card_congr (Equiv.equivCongr e0 e1), Fintype.card_perm, Fintype.card_fin]
    rw [hcard_fib, hcard_cells, Fintype.prod_prod_type]
  have hfib_sum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Sc)
    (f := Φ) (fun p _ ↦ hΦ_mem p)
  rw [Finset.card_univ, Fintype.card_prod, hcard_block_perm X, hcard_block_perm Y,
    Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hfib_sum
  exact hfib_sum.symm

/-- Elementary lower Stirling bound `(k : ℝ) ^ k * exp(-k) ≤ k!`. -/
theorem pow_mul_exp_neg_le_factorial (k : ℕ) :
    (k : ℝ) ^ k * Real.exp (-(k : ℝ)) ≤ (k.factorial : ℝ) := by
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfac_pos] at h1
  calc (k : ℝ) ^ k * Real.exp (-(k : ℝ))
      ≤ (Real.exp (k : ℝ) * (k.factorial : ℝ)) * Real.exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = (k.factorial : ℝ) * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) := by ring
    _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Elementary upper Stirling bound `k! ≤ ((N + 1) * exp 1) * k^k * exp(-k)` for `k ≤ N`. -/
theorem factorial_le_pow_mul_exp {k N : ℕ} (hkN : k ≤ N) :
    (k.factorial : ℝ) ≤ ((N + 1 : ℝ) * Real.exp 1) * (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
  have hbase : ∀ n : ℕ, (n.factorial : ℝ) ≤ (n + 1 : ℝ) ^ (n + 1) * Real.exp (-(n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (n + 2) ≤ Real.exp (-1) := by
        have h1 : (n + 1 : ℝ) / (n + 2 : ℝ) = -1 / (n + 2 : ℝ) + 1 := by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          field_simp [hpos.ne']; ring
        have hle := Real.add_one_le_exp (-1 / (n + 2 : ℝ))
        rw [← h1] at hle
        have hpow := pow_le_pow_left₀ (by positivity) hle (n + 2)
        rw [← Real.exp_nat_mul] at hpow
        have hexp : ((n + 2 : ℕ) : ℝ) * (-1 / ((n : ℝ) + 2)) = -1 := by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          push_cast; field_simp [hpos.ne']
        rwa [hexp] at hpow
      have hpos2 : (0 : ℝ) < (n + 2 : ℝ) ^ (n + 2) := by positivity
      rw [div_pow, div_le_iff₀ hpos2] at hstep
      have hmul := mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg (-(n : ℝ)))
      have hrhs : (Real.exp (-1) * (n + 2 : ℝ) ^ (n + 2)) * Real.exp (-(n : ℝ)) =
          ((n + 1 : ℕ) + 1 : ℝ) ^ (n + 2) * Real.exp (-((n + 1 : ℕ) : ℝ)) := by
        have he : Real.exp (-1) * Real.exp (-(n : ℝ)) = Real.exp (-((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring
        have hp : (n + 2 : ℝ) = ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
        calc (Real.exp (-1) * (n + 2 : ℝ) ^ (n + 2)) * Real.exp (-(n : ℝ))
            = (n + 2 : ℝ) ^ (n + 2) * (Real.exp (-1) * Real.exp (-(n : ℝ))) := by ring
          _ = ((n + 1 : ℕ) + 1 : ℝ) ^ (n + 2) * Real.exp (-((n + 1 : ℕ) : ℝ)) := by rw [he, hp]
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)
          ≤ ((n + 1 : ℝ) * ((n + 1 : ℝ) ^ (n + 1) * Real.exp (-(n : ℝ)))) := by
            push_cast; exact mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (n + 1 : ℝ) ^ (n + 2) * Real.exp (-(n : ℝ)) := by ring
        _ ≤ (Real.exp (-1) * (n + 2 : ℝ) ^ (n + 2)) * Real.exp (-(n : ℝ)) := hmul
        _ = ((n + 1 : ℕ) + 1 : ℝ) ^ (n + 2) * Real.exp (-((n + 1 : ℕ) : ℝ)) := hrhs
  by_cases hk0 : k = 0
  · subst hk0; simp
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have h1k : (k + 1 : ℝ) ^ k ≤ (k : ℝ) ^ k * Real.exp 1 := by
      have heq : (k + 1 : ℝ) ^ k = (k : ℝ) ^ k * (1 / (k : ℝ) + 1) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hk_pos.ne']; ring
      have hpow : (1 / (k : ℝ) + 1) ^ k ≤ Real.exp 1 := by
        calc (1 / (k : ℝ) + 1) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hk_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hkN' : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkN
    calc (k.factorial : ℝ)
        ≤ (k + 1 : ℝ) ^ (k + 1) * Real.exp (-(k : ℝ)) := hbase k
      _ = (k + 1 : ℝ) * (k + 1 : ℝ) ^ k * Real.exp (-(k : ℝ)) := by ring
      _ ≤ ((N : ℝ) + 1) * ((k : ℝ) ^ k * Real.exp 1) * Real.exp (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hkN' h1k (by positivity) (by positivity)) (Real.exp_nonneg _)
      _ = ((N + 1 : ℝ) * Real.exp 1) * (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by ring

/-- Exact cancellation of `N log N` in the ratio of `k^k` Stirling factors for a contingency table
`c` with row sums `X.step` and column sums `Y.step`. -/
theorem contingency_energy_algebra {m N : ℕ} [NeZero N] (X Y : DiscreteGrid m N)
    (x y : UnitGrid m)
    (hx : ∀ w, x w = (X w : ℝ) / N) (hy : ∀ w, y w = (Y w : ℝ) / N)
    (c : Matrix (Fin m) (Fin m) ℕ)
    (hrow : ∀ a, ∑ b, c a b = X.step a) (hcol : ∀ b, ∑ a, c a b = Y.step b) :
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ (c a b : ℝ) / N
    ((∏ a : Fin m, (X.step a : ℝ) ^ X.step a) * (∏ b : Fin m, (Y.step b : ℝ) ^ Y.step b)) /
      (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b) =
      Real.exp (-(N : ℝ) * ∑ a : Fin m, ∑ b : Fin m,
        B a b * Real.log (B a b / (x.step a * y.step b))) := by
  intro B
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hx_step : ∀ a : Fin m, x.step a = (X.step a : ℝ) / N := fun a ↦ by
    rw [UnitGrid.step_def, hx, hx, ← sub_div,
      ← Nat.cast_sub (X.strictMono a.castSucc_lt_succ).le, ← DiscreteGrid.step_def]
  have hy_step : ∀ b : Fin m, y.step b = (Y.step b : ℝ) / N := fun b ↦ by
    rw [UnitGrid.step_def, hy, hy, ← sub_div,
      ← Nat.cast_sub (Y.strictMono b.castSucc_lt_succ).le, ← DiscreteGrid.step_def]
  have hpow_exp : ∀ k : ℕ, (k : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log k) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk_pos, mul_comm]
  simp_rw [hpow_exp, ← Real.exp_sum]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  have hsum_X : ∑ a : Fin m, (X.step a : ℝ) = N := by exact_mod_cast X.sum_step
  have hterm : ∀ (a b : Fin m),
      (N : ℝ) * (B a b * Real.log (B a b / (x.step a * y.step b))) =
        (c a b : ℝ) * Real.log (c a b) + (c a b : ℝ) * Real.log N -
          (c a b : ℝ) * Real.log (X.step a) - (c a b : ℝ) * Real.log (Y.step b) := fun a b ↦ by
    by_cases hc0 : c a b = 0
    · simp [B, hc0]
    · have hc_pos : (0 : ℝ) < c a b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have hXa_pos : (0 : ℝ) < X.step a := Nat.cast_pos.mpr (X.step_pos a)
      have hYb_pos : (0 : ℝ) < Y.step b := Nat.cast_pos.mpr (Y.step_pos b)
      have harg : B a b / (x.step a * y.step b) =
          ((c a b : ℝ) * (N : ℝ)) / ((X.step a : ℝ) * (Y.step b : ℝ)) := by
        dsimp [B]; rw [hx_step, hy_step]
        field_simp [hN_ne, hXa_pos.ne', hYb_pos.ne']
      have hNB : (N : ℝ) * B a b = (c a b : ℝ) := by dsimp [B]; field_simp [hN_ne]
      rw [← mul_assoc, hNB, harg,
        Real.log_div (mul_pos hc_pos hN_pos).ne' (mul_pos hXa_pos hYb_pos).ne',
        Real.log_mul hc_pos.ne' hN_pos.ne', Real.log_mul hXa_pos.ne' hYb_pos.ne']
      ring
  rw [neg_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul]
  have hrow_r : ∀ a, ∑ b : Fin m, (c a b : ℝ) = (X.step a : ℝ) := fun a ↦ by exact_mod_cast hrow a
  have hcol_r : ∀ b, ∑ a : Fin m, (c a b : ℝ) = (Y.step b : ℝ) := fun b ↦ by exact_mod_cast hcol b
  have hcol_sum : (∑ a : Fin m, ∑ b : Fin m, (c a b : ℝ) * Real.log (Y.step b)) =
      ∑ b : Fin m, (Y.step b : ℝ) * Real.log (Y.step b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hcol_r b]
  simp_rw [hrow_r]
  rw [hcol_sum, hsum_X]
  ring

/-! ### 2. Birkhoff–von Neumann Fractional Matrix Rounding -/

/-- **Birkhoff–von Neumann matrix rounding**: any nonnegative real `m × m` matrix `W` whose row sums
`s a` and column sums `t b` are natural numbers can be rounded to a natural-number matrix `c` with
the exact same row and column sums, preserving zero entries (`W a b = 0 → c a b = 0`), and
satisfying `|(c a b : ℝ) - W a b| ≤ m`. -/
theorem exists_nat_matrix_round_marginals {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (s t : Fin m → ℕ) (hW0 : ∀ a b, 0 ≤ W a b)
    (hrow : ∀ a, ∑ b, W a b = (s a : ℝ)) (hcol : ∀ b, ∑ a, W a b = (t b : ℝ)) :
    ∃ c : Matrix (Fin m) (Fin m) ℕ,
      (∀ a, ∑ b, c a b = s a) ∧ (∀ b, ∑ a, c a b = t b) ∧
      (∀ a b, W a b = 0 → c a b = 0) ∧
      (∀ a b, |(c a b : ℝ) - W a b| ≤ (m : ℝ)) := by
  let q : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun a b ↦ ⌊W a b⌋₊
  let F : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ W a b - (q a b : ℝ)
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b ↦ sub_nonneg.mpr (Nat.floor_le (hW0 a b))
  have hF1 : ∀ a b, F a b < 1 := fun a b ↦ sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (W a b))
  have hq_row_le : ∀ a, ∑ b, q a b ≤ s a := fun a ↦ by
    have hle : ((∑ b, q a b : ℕ) : ℝ) ≤ (s a : ℝ) := by
      rw [Nat.cast_sum, ← hrow a]
      exact Finset.sum_le_sum fun b _ ↦ Nat.floor_le (hW0 a b)
    exact_mod_cast hle
  have hq_col_le : ∀ b, ∑ a, q a b ≤ t b := fun b ↦ by
    have hle : ((∑ a, q a b : ℕ) : ℝ) ≤ (t b : ℝ) := by
      rw [Nat.cast_sum, ← hcol b]
      exact Finset.sum_le_sum fun a _ ↦ Nat.floor_le (hW0 a b)
    exact_mod_cast hle
  let r : Fin m → ℕ := fun a ↦ s a - ∑ b, q a b
  let d : Fin m → ℕ := fun b ↦ t b - ∑ a, q a b
  have hF_row : ∀ a, ∑ b, F a b = (r a : ℝ) := fun a ↦ by
    dsimp [F, r]
    rw [Finset.sum_sub_distrib, hrow a, ← Nat.cast_sum, Nat.cast_sub (hq_row_le a)]
  have hF_col : ∀ b, ∑ a, F a b = (d b : ℝ) := fun b ↦ by
    dsimp [F, d]
    rw [Finset.sum_sub_distrib, hcol b, ← Nat.cast_sum, Nat.cast_sub (hq_col_le b)]
  have hr_le_m : ∀ a, r a ≤ m := fun a ↦ by
    have : Nonempty (Fin m) := ⟨a⟩
    have hlt : (r a : ℝ) < (m : ℝ) := by
      rw [← hF_row a]
      calc ∑ b : Fin m, F a b < ∑ _ : Fin m, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hF1 a b
        _ = (m : ℝ) := by simp
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  have hsum_rd : ∑ a, r a = ∑ b, d b := by
    have hr_cast : ((∑ a, r a : ℕ) : ℝ) = ((∑ b, d b : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Nat.cast_sum]
      simp_rw [← hF_row, ← hF_col]
      exact Finset.sum_comm
    exact_mod_cast hr_cast
  let T := ∑ a, r a
  by_cases hT0 : T = 0
  · refine ⟨q, fun a ↦ ?_, fun b ↦ ?_, fun a b h0 ↦ by simp [q, h0], fun a b ↦ ?_⟩
    · have hra : r a = 0 := Finset.sum_eq_zero_iff.mp hT0 a (Finset.mem_univ a)
      dsimp [r] at hra; have := hq_row_le a; omega
    · have hdb : d b = 0 := Finset.sum_eq_zero_iff.mp (hsum_rd.symm.trans hT0) b (Finset.mem_univ b)
      dsimp [d] at hdb; have := hq_col_le b; omega
    · have hra : r a = 0 := Finset.sum_eq_zero_iff.mp hT0 a (Finset.mem_univ a)
      have hFa0 : F a b = 0 := le_antisymm
        ((Finset.single_le_sum (fun b' _ ↦ hF0 a b') (Finset.mem_univ b)).trans_eq
          (by rw [hF_row a, hra, Nat.cast_zero])) (hF0 a b)
      have heq : (q a b : ℝ) - W a b = -F a b := by dsimp [F]; ring
      rw [heq, hFa0, neg_zero, abs_zero]; exact Nat.cast_nonneg m
  · let RowIdx := Σ a : Fin m, Fin (r a)
    let ColIdx := Σ b : Fin m, Fin (d b)
    have hcard_R : Fintype.card RowIdx = T := by simp [RowIdx, T]
    have hcard_C : Fintype.card ColIdx = T := by simp [ColIdx, ← hsum_rd, T]
    let eR : RowIdx ≃ Fin T := Fintype.equivOfCardEq (hcard_R.trans (Fintype.card_fin T).symm)
    let eC : ColIdx ≃ Fin T := Fintype.equivOfCardEq (hcard_C.trans (Fintype.card_fin T).symm)
    let D : Matrix (Fin T) (Fin T) ℝ := Matrix.of fun i j ↦
      let ri := eR.symm i
      let cj := eC.symm j
      F ri.1 cj.1 / ((r ri.1 : ℝ) * (d cj.1 : ℝ))
    have hD_ds : D ∈ doublyStochastic ℝ (Fin T) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ div_nonneg (hF0 _ _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [← Equiv.sum_comp eC]
        set a := (eR.symm i).1
        have hra_pos : (0 : ℝ) < r a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
          Fin.elim0 (h0 ▸ (eR.symm i).2))
        have hd_eq : ∀ x : ColIdx, D i (eC x) = F a x.1 / ((r a : ℝ) * (d x.1 : ℝ)) := fun x ↦ by
          change F (eR.symm i).1 (eC.symm (eC x)).1 /
            ((r (eR.symm i).1 : ℝ) * (d (eC.symm (eC x)).1 : ℝ)) = _
          rw [eC.symm_apply_apply]
        simp_rw [hd_eq]
        rw [Fintype.sum_sigma]
        have hinner : ∀ b : Fin m,
            (∑ _ : Fin (d b), F a b / ((r a : ℝ) * (d b : ℝ))) = F a b / (r a : ℝ) := fun b ↦ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          by_cases hdb0 : d b = 0
          · have hFab0 : F a b = 0 := le_antisymm
              ((Finset.single_le_sum (fun a' _ ↦ hF0 a' b) (Finset.mem_univ a)).trans_eq
                (by rw [hF_col b, hdb0, Nat.cast_zero])) (hF0 a b)
            rw [hFab0, zero_div, mul_zero, zero_div]
          · have hdb_ne : (d b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdb0
            field_simp [hra_pos.ne', hdb_ne]
        simp_rw [hinner, ← Finset.sum_div, hF_row a, div_self hra_pos.ne']
      · rw [← Equiv.sum_comp eR]
        set b := (eC.symm j).1
        have hdb_pos : (0 : ℝ) < d b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
          Fin.elim0 (h0 ▸ (eC.symm j).2))
        have hd_eq : ∀ x : RowIdx, D (eR x) j = F x.1 b / ((r x.1 : ℝ) * (d b : ℝ)) := fun x ↦ by
          change F (eR.symm (eR x)).1 (eC.symm j).1 /
            ((r (eR.symm (eR x)).1 : ℝ) * (d (eC.symm j).1 : ℝ)) = _
          rw [eR.symm_apply_apply]
        simp_rw [hd_eq]
        rw [Fintype.sum_sigma]
        have hinner : ∀ a : Fin m,
            (∑ _ : Fin (r a), F a b / ((r a : ℝ) * (d b : ℝ))) = F a b / (d b : ℝ) := fun a ↦ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          by_cases hra0 : r a = 0
          · have hFab0 : F a b = 0 := le_antisymm
              ((Finset.single_le_sum (fun b' _ ↦ hF0 a b') (Finset.mem_univ b)).trans_eq
                (by rw [hF_row a, hra0, Nat.cast_zero])) (hF0 a b)
            rw [hFab0, zero_div, mul_zero, zero_div]
          · have hra_ne : (r a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hra0
            field_simp [hra_ne, hdb_pos.ne']
        simp_rw [hinner, ← Finset.sum_div, hF_col b, div_self hdb_pos.ne']
    obtain ⟨w, hw0, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD_ds
    obtain ⟨π₀, _, hπ₀_pos⟩ : ∃ π₀ ∈ (Finset.univ : Finset (Equiv.Perm (Fin T))), 0 < w π₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ π, w π = 0 := Finset.sum_eq_zero fun π _ ↦ le_antisymm (hall π (by simp)) (hw0 π)
      linarith
    let π : RowIdx ≃ ColIdx := eR.trans (π₀.trans eC.symm)
    have hπ_supp : ∀ x : RowIdx, 0 < F x.1 (π x).1 := fun x ↦ by
      have hentry := congrArg (fun M ↦ M (eR x) (π₀ (eR x))) hw_eq
      have hge : w π₀ ≤ D (eR x) (π₀ (eR x)) := by
        rw [← hentry, Matrix.sum_apply]
        refine (Finset.single_le_sum (fun σ _ ↦ ?_) (Finset.mem_univ π₀)).trans' ?_
        · rw [Matrix.smul_apply, smul_eq_mul]
          refine mul_nonneg (hw0 σ) ?_
          simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
          split_ifs <;> norm_num
        · rw [Matrix.smul_apply, smul_eq_mul]
          simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      have hD_pos : 0 < D (eR x) (π₀ (eR x)) := hπ₀_pos.trans_le hge
      have hD_val : D (eR x) (π₀ (eR x)) =
          F x.1 (eC.symm (π₀ (eR x))).1 /
            ((r x.1 : ℝ) * (d (eC.symm (π₀ (eR x))).1 : ℝ)) := by
        change F (eR.symm (eR x)).1 (eC.symm (π₀ (eR x))).1 /
          ((r (eR.symm (eR x)).1 : ℝ) * (d (eC.symm (π₀ (eR x))).1 : ℝ)) = _
        rw [eR.symm_apply_apply]
      rw [hD_val] at hD_pos
      dsimp [π]
      by_contra hle
      have hF_zero : F x.1 (eC.symm (π₀ (eR x))).1 = 0 := le_antisymm (le_of_not_gt hle) (hF0 _ _)
      rw [hF_zero, zero_div] at hD_pos
      exact lt_irrefl 0 hD_pos
    let Δ : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun a b ↦
      (Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card
    refine ⟨Matrix.of fun a b ↦ q a b + Δ a b, fun a ↦ ?_, fun b ↦ ?_, fun a b hW_zero ↦ ?_,
      fun a b ↦ ?_⟩
    · simp_rw [Matrix.of_apply, Finset.sum_add_distrib]
      have hΔ_row : ∑ b : Fin m, Δ a b = r a := by
        dsimp [Δ]
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
            (fun b ↦ Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b) :=
          fun b₁ _ b₂ _ hne ↦ Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ hne (h1.symm.trans h2)
        have hunion : (Finset.univ.biUnion fun b : Fin m ↦
            Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b) = Finset.univ := by
          ext u; simp
        rw [← Finset.card_biUnion hdisj, hunion, Finset.card_fin]
      rw [hΔ_row]; dsimp [r]; exact Nat.add_sub_of_le (hq_row_le a)
    · simp_rw [Matrix.of_apply, Finset.sum_add_distrib]
      have hΔ_col : ∑ a : Fin m, Δ a b = d b := by
        dsimp [Δ]
        have h1 : (∑ a : Fin m, (Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card) =
            (Finset.univ.filter fun x : RowIdx ↦ (π x).1 = b).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun ⟨a, u⟩ _ ↦ ⟨a, u⟩)
            (fun ⟨a, u⟩ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩)
            (fun _ _ _ _ h ↦ h)
            (fun ⟨a, u⟩ h ↦ ⟨⟨a, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩, rfl⟩)
        have h2 : (Finset.univ.filter fun x : RowIdx ↦ (π x).1 = b).card =
            (Finset.univ.filter fun y : ColIdx ↦ y.1 = b).card :=
          Finset.card_bij (fun x _ ↦ π x)
            (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h ↦ π.injective h)
            (fun y hy ↦ ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp hy).2⟩, π.apply_symm_apply y⟩)
        have h3 : (Finset.univ.filter fun y : ColIdx ↦ y.1 = b).card = d b := by
          have heq : {y : ColIdx // y.1 = b} ≃ Fin (d b) :=
            { toFun := fun ⟨⟨b', v⟩, hb'⟩ ↦ Fin.cast (congrArg d hb') v
              invFun := fun v ↦ ⟨⟨b, v⟩, rfl⟩
              left_inv := fun ⟨⟨_, _⟩, hb'⟩ ↦ by cases hb'; rfl
              right_inv := fun _ ↦ rfl }
          rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_fin]
        exact h1.trans (h2.trans h3)
      rw [hΔ_col]; dsimp [d]; exact Nat.add_sub_of_le (hq_col_le b)
    · dsimp [q, Δ]
      have hq0 : ⌊W a b⌋₊ = 0 := by rw [hW_zero]; simp
      have hF0' : F a b = 0 := by simp [F, q, hW_zero]
      have hΔ0 : (Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hπu
        have hpos := hπ_supp ⟨a, u⟩
        rw [hπu, hF0'] at hpos
        exact lt_irrefl 0 hpos
      rw [hq0, hΔ0]
    · dsimp [Δ]
      have hΔ_le : ((Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card : ℝ) ≤ m := by
        have hc : (Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card ≤ r a :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (r a))
        exact_mod_cast hc.trans (hr_le_m a)
      have hm1 : (1 : ℝ) ≤ m := by
        exact_mod_cast (Fin.pos a)
      have hc0 : (0 : ℝ) ≤ (Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card :=
        Nat.cast_nonneg _
      have heq : (((q a b + (Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card : ℕ) :
          ℝ) - W a b) =
          ((Finset.univ.filter fun u : Fin (r a) ↦ (π ⟨a, u⟩).1 = b).card : ℝ) - F a b := by
        dsimp [F]; push_cast; ring
      rw [heq, abs_le]
      exact ⟨by linarith [hF1 a b], by linarith [hF0 a b]⟩

/-! ### 3. `(M * L)`-Refinement Grids and Empirical-Height Vertex Identity -/

/-- `(M * L)`-piece discrete grid on `{0, …, M * n}` (`n ≥ L ≥ 1, M ≥ 1`) subdividing each block of
size `n` into `L` sub-blocks via `(w / L) * n + ((w % L) * n) / L`, so every multiple `u * n` is an
exact grid point. -/
def refineDiscreteGrid (M L n : ℕ) (_hM : 0 < M) (hL : 0 < L) (hnL : L ≤ n) :
    DiscreteGrid (M * L) (M * n) where
  pts w := (w.val / L) * n + ((w.val % L) * n) / L
  pts_zero := by simp
  pts_last := by
    dsimp
    rw [Nat.mul_div_cancel _ hL, Nat.mul_mod_left, zero_mul, Nat.zero_div, add_zero]
  strictMono w₁ w₂ hw := by
    dsimp
    have hw_lt : w₁.val < w₂.val := hw
    set q₁ := w₁.val / L; set r₁ := w₁.val % L
    set q₂ := w₂.val / L; set r₂ := w₂.val % L
    have hd₁ : L * q₁ + r₁ = w₁.val := Nat.div_add_mod w₁.val L
    have hd₂ : L * q₂ + r₂ = w₂.val := Nat.div_add_mod w₂.val L
    have hr₁_lt : r₁ < L := Nat.mod_lt _ hL
    have hq_le : q₁ ≤ q₂ := Nat.div_le_div_right hw_lt.le
    by_cases hq : q₁ = q₂
    · rw [hq] at hd₁ ⊢
      have hr_lt : r₁ < r₂ := by omega
      have hadd : r₁ * n + L ≤ r₂ * n := by
        calc r₁ * n + L ≤ r₁ * n + n := Nat.add_le_add_left hnL _
          _ = (r₁ + 1) * n := by ring
          _ ≤ r₂ * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr_lt)
      have hdiv : (r₁ * n) / L < (r₂ * n) / L := by
        calc (r₁ * n) / L < (r₁ * n) / L + 1 := Nat.lt_succ_self _
          _ = (r₁ * n + L) / L := (Nat.add_div_right _ hL).symm
          _ ≤ (r₂ * n) / L := Nat.div_le_div_right hadd
      exact Nat.add_lt_add_left hdiv (q₂ * n)
    · have hq_lt : q₁ + 1 ≤ q₂ := by omega
      have hr₁_div : (r₁ * n) / L < n := Nat.div_lt_of_lt_mul (by nlinarith)
      calc q₁ * n + (r₁ * n) / L < q₁ * n + n := Nat.add_lt_add_left hr₁_div (q₁ * n)
        _ = (q₁ + 1) * n := by ring
        _ ≤ q₂ * n := Nat.mul_le_mul_right n hq_lt
        _ ≤ q₂ * n + (r₂ * n) / L := Nat.le_add_right _ _

/-- Pointwise evaluation of `refineDiscreteGrid`. -/
@[simp]
theorem refineDiscreteGrid_apply (M L n : ℕ) (hM : 0 < M) (hL : 0 < L) (hnL : L ≤ n)
    (w : Fin (M * L + 1)) :
    refineDiscreteGrid M L n hM hL hnL w = (w.val / L) * n + ((w.val % L) * n) / L := rfl

/-- Associated normalized `UnitGrid (M * L)` of `refineDiscreteGrid M L n`. -/
def refineUnitGrid (M L n : ℕ) (hM : 0 < M) (hL : 0 < L) (hnL : L ≤ n) : UnitGrid (M * L) where
  toRealGrid :=
    { pts := fun w ↦ (refineDiscreteGrid M L n hM hL hnL w : ℝ) / ((M * n : ℕ) : ℝ)
      strictMono := fun w₁ w₂ hw ↦ div_lt_div_of_pos_right
        (Nat.cast_lt.mpr ((refineDiscreteGrid M L n hM hL hnL).strictMono hw))
        (Nat.cast_pos.mpr (Nat.mul_pos hM (hL.trans_le hnL))) }
  pts_zero := by
    change (refineDiscreteGrid M L n hM hL hnL 0 : ℝ) / ((M * n : ℕ) : ℝ) = 0
    rw [(refineDiscreteGrid M L n hM hL hnL).apply_zero, Nat.cast_zero, zero_div]
  pts_last := by
    have hpos : (0 : ℝ) < ((M * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM (hL.trans_le hnL))
    change (refineDiscreteGrid M L n hM hL hnL (Fin.last (M * L)) : ℝ) / ((M * n : ℕ) : ℝ) = 1
    rw [(refineDiscreteGrid M L n hM hL hnL).apply_last, div_self hpos.ne']

/-- Pointwise evaluation of `refineUnitGrid`. -/
@[simp]
theorem refineUnitGrid_apply (M L n : ℕ) (hM : 0 < M) (hL : 0 < L) (hnL : L ≤ n)
    (w : Fin (M * L + 1)) :
    refineUnitGrid M L n hM hL hnL w =
      (refineDiscreteGrid M L n hM hL hnL w : ℝ) / ((M * n : ℕ) : ℝ) := rfl

/-- Step-width bound `(refineUnitGrid M L n).step a ≤ 2 / (M * L)`. -/
theorem refineUnitGrid_step_le (M L n : ℕ) (hM : 0 < M) (hL : 0 < L) (hnL : L ≤ n)
    (a : Fin (M * L)) :
    (refineUnitGrid M L n hM hL hnL).step a ≤ 2 / ((M * L : ℕ) : ℝ) := by
  let G := refineDiscreteGrid M L n hM hL hnL
  have hMn_pos : (0 : ℝ) < ((M * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM (hL.trans_le hnL))
  have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hL)
  have hstep_nat : G.step a ≤ n / L + 1 := by
    rw [DiscreteGrid.step_def]
    set q := a.val / L; set r := a.val % L
    have hr_lt : r < L := Nat.mod_lt _ hL
    have hd : L * q + r = a.val := Nat.div_add_mod a.val L
    by_cases hr1 : r + 1 < L
    · have hq2 : (a.val + 1) / L = q := by
        have h1 : a.val + 1 = L * q + (r + 1) := by linarith
        rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hr1, add_zero]
      have hr2 : (a.val + 1) % L = r + 1 := by
        have h1 : a.val + 1 = L * q + (r + 1) := by linarith
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
      change (a.val + 1) / L * n + ((a.val + 1) % L * n) / L - (q * n + (r * n) / L) ≤ n / L + 1
      rw [hq2, hr2, Nat.add_sub_add_left]
      have hdiv_le : ((r + 1) * n) / L ≤ (n / L + 1) + (r * n) / L := by
        have h1 := Nat.div_add_mod (r * n) L
        have h2 := Nat.div_add_mod n L
        have hm1 : (r * n) % L < L := Nat.mod_lt _ hL
        have hm2 : n % L < L := Nat.mod_lt _ hL
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by nlinarith))
      exact Nat.sub_le_iff_le_add.mpr hdiv_le
    · have hr_eq : r + 1 = L := by omega
      have hq2 : (a.val + 1) / L = q + 1 := by
        have h1 : a.val + 1 = (q + 1) * L := by nlinarith
        rw [h1, Nat.mul_div_cancel _ hL]
      have hr2 : (a.val + 1) % L = 0 := by
        have h1 : a.val + 1 = L * (q + 1) := by nlinarith
        rw [h1, Nat.mul_mod_right]
      change (a.val + 1) / L * n + ((a.val + 1) % L * n) / L - (q * n + (r * n) / L) ≤ n / L + 1
      have hqn : (q + 1) * n = q * n + n := by ring
      rw [hq2, hr2, zero_mul, Nat.zero_div, add_zero, hqn, Nat.add_sub_add_left]
      have hge : n ≤ (n / L + 1) + (r * n) / L := by
        have h1 := Nat.div_add_mod (r * n) L
        have h2 := Nat.div_add_mod n L
        have hm1 : (r * n) % L < L := Nat.mod_lt _ hL
        have hm2 : n % L < L := Nat.mod_lt _ hL
        have hmul : L * n < L * ((n / L + 1) + (r * n) / L + 1) := by nlinarith
        exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left hmul (Nat.zero_le L))
      exact Nat.sub_le_iff_le_add.mpr hge
  have hcast : (refineUnitGrid M L n hM hL hnL).step a = (G.step a : ℝ) / ((M * n : ℕ) : ℝ) := by
    rw [UnitGrid.step_def, refineUnitGrid_apply, refineUnitGrid_apply, ← sub_div,
      ← Nat.cast_sub (G.strictMono a.castSucc_lt_succ).le, ← DiscreteGrid.step_def]
  rw [hcast, div_le_div_iff₀ hMn_pos hML_pos]
  have h1 : (G.step a : ℝ) ≤ (n / L : ℕ) + 1 := by exact_mod_cast hstep_nat
  have h2 : ((n / L : ℕ) : ℝ) * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n L
  have hnL_r : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnL
  push_cast at hMn_pos hML_pos ⊢
  calc (G.step a : ℝ) * ((M : ℝ) * (L : ℝ))
      ≤ ((n / L : ℕ) + 1 : ℝ) * ((M : ℝ) * (L : ℝ)) := by gcongr
    _ = (M : ℝ) * (((n / L : ℕ) : ℝ) * (L : ℝ)) + (M : ℝ) * (L : ℝ) := by ring
    _ ≤ (M : ℝ) * (n : ℝ) + (M : ℝ) * (n : ℝ) := by
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        nlinarith
    _ = 2 * ((M : ℝ) * (n : ℝ)) := by ring

/-- Every coarse grid point of `x : RationalUnitGrid k` (with denominator cleared by `M`) is an
exact vertex of `refineDiscreteGrid M L n` and `refineUnitGrid M L n`. -/
theorem refineDiscreteGrid_contains_coarse {k : ℕ} (x : RationalUnitGrid k) (M L n : ℕ)
    (hM : 0 < M) (hL : 0 < L) (hnL : L ≤ n)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m) (u : Fin (k + 1)) :
    ∃ w : Fin (M * L + 1),
      refineDiscreteGrid M L n hM hL hnL w =
        x.toDiscreteGrid M n (Nat.mul_pos hM (hL.trans_le hnL)) hx_div u ∧
      refineUnitGrid M L n hM hL hnL w = x.toUnitGrid u := by
  obtain ⟨mu, hmu⟩ := hx_div u
  have hmu_le : mu ≤ M := by
    have hle_one : x u ≤ 1 := by rw [← x.apply_last]; exact x.monotone (Fin.le_last u)
    have hle1 : (M : ℚ) * x u ≤ (M : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left hle_one (Nat.cast_nonneg M)
    rw [hmu, mul_one] at hle1
    exact_mod_cast hle1
  let w : Fin (M * L + 1) := ⟨mu * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right L hmu_le)⟩
  have hG : refineDiscreteGrid M L n hM hL hnL w = mu * n := by
    rw [refineDiscreteGrid_apply]
    dsimp [w]
    rw [Nat.mul_div_cancel _ hL, Nat.mul_mod_left, zero_mul, Nat.zero_div, add_zero]
  have hMn_pos : 0 < M * n := Nat.mul_pos hM (hL.trans_le hnL)
  have hX_real := x.coe_toDiscreteGrid_apply M n hMn_pos hx_div u
  have hmu_r : (M : ℝ) * x.toUnitGrid u = (mu : ℝ) := by
    rw [x.toUnitGrid_apply]; exact_mod_cast hmu
  have hX_eq : (x.toDiscreteGrid M n hMn_pos hx_div u : ℕ) = mu * n := by
    have hr : ((x.toDiscreteGrid M n hMn_pos hx_div u : ℕ) : ℝ) = ((mu * n : ℕ) : ℝ) := by
      rw [hX_real]; push_cast; linear_combination (n : ℝ) * hmu_r
    exact_mod_cast hr
  refine ⟨w, hG.trans hX_eq.symm, ?_⟩
  rw [refineUnitGrid_apply, hG, ← hX_eq, hX_real, Nat.cast_mul]
  have hMn_ne : (M : ℝ) * (n : ℝ) ≠ 0 := by
    exact_mod_cast hMn_pos.ne'
  exact mul_div_cancel_left₀ (x.toUnitGrid u) hMn_ne

/-- Every sub-cell of `refineUnitGrid M L n` lies inside a unique coarse cell `cellIcc x y u v`. -/
theorem refineDiscreteGrid_cell_sub_coarse {k l : ℕ} (x : RationalUnitGrid k)
    (y : RationalUnitGrid l) (M L n : ℕ) (hM : 0 < M) (hL : 0 < L) (hnL : L ≤ n)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    (a : Fin (M * L)) (b : Fin (M * L)) :
    ∃ (u : Fin k) (v : Fin l),
      cellIcc (refineUnitGrid M L n hM hL hnL) (refineUnitGrid M L n hM hL hnL) a b ⊆
        cellIcc x.toUnitGrid y.toUnitGrid u v := by
  let x' := refineUnitGrid M L n hM hL hnL
  have h1d : ∀ {r : ℕ} (z : RationalUnitGrid r) (hz_div : ∀ u, ∃ m : ℕ, (M : ℚ) * z.pts u = m)
      (c : Fin (M * L)), ∃ u : Fin r,
        Set.Icc (x' c.castSucc) (x' c.succ) ⊆
          Set.Icc (z.toUnitGrid u.castSucc) (z.toUnitGrid u.succ) := by
    intro r z hz_div c
    have hc_lt1 : x' c.castSucc < 1 :=
      (x'.strictMono c.castSucc_lt_succ).trans_le (x'.mem_Icc_zero_one c.succ).2
    let u := z.toUnitGrid.rightCellIdx (x' c.castSucc) (x'.mem_Icc_zero_one c.castSucc).1 hc_lt1
    obtain ⟨hu1, hu2⟩ :=
      z.toUnitGrid.mem_rightCellIdx (x'.mem_Icc_zero_one c.castSucc).1 hc_lt1
    obtain ⟨w, _, hw_eq⟩ := refineDiscreteGrid_contains_coarse z M L n hM hL hnL hz_div u.succ
    rw [← hw_eq] at hu2
    have hcw : c.castSucc < w := by
      by_contra hge; exact not_le_of_gt hu2 (x'.monotone (le_of_not_gt hge))
    have hc_succ_le : c.succ ≤ w := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hcw))
    exact ⟨u, Set.Icc_subset_Icc hu1 (hw_eq ▸ x'.monotone hc_succ_le)⟩
  obtain ⟨u, hu⟩ := h1d x hx_div a
  obtain ⟨v, hv⟩ := h1d y hy_div b
  exact ⟨u, v, Set.prod_mono hu hv⟩

/-- Exact vertex evaluation of `permHeightFun σ` on any normalized `UnitGrid m` `(x, y)` associated
to `(X, Y : DiscreteGrid m N)`: at `(x p, y q)`, `permHeightFun σ` equals `(1 / N) * ∑_{a ≥ p}
∑_{b < q} contingencyMatrix X Y σ a b`. -/
theorem permHeightFun_contingency_vertex {m N : ℕ} [NeZero N] (X Y : DiscreteGrid m N)
    (x y : UnitGrid m)
    (hx : ∀ w, x w = (X w : ℝ) / N) (hy : ∀ w, y w = (Y w : ℝ) / N)
    (σ : Equiv.Perm (Fin N)) (p q : Fin (m + 1)) :
    permHeightFun σ (x p) (y q) =
      ∑ a : Fin m, ∑ b : Fin m,
        if p.val ≤ a.val ∧ b.val < q.val then (contingencyMatrix X Y σ a b : ℝ) / N else 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [permHeightFun_apply_of_mem σ (x.mem_Icc_zero_one p) (y.mem_Icc_zero_one q),
    permPermuton_eq_empiricalPermuton_symm, toMeasure_empiricalPermuton]
  have hc_sum : (∑ a : Fin m, ∑ b : Fin m,
      if p.val ≤ a.val ∧ b.val < q.val then (contingencyMatrix X Y σ a b : ℝ) else 0) =
      ((Finset.univ.filter fun j : Fin N ↦ X p ≤ (σ j).val ∧ j.val < Y q).card : ℝ) := by
    simp_rw [contingencyMatrix_apply]
    norm_cast
    have h1 : (∑ a : Fin m, ∑ b : Fin m,
        if p.val ≤ a.val ∧ b.val < q.val then
          (Finset.univ.filter fun j : Fin N ↦
            X.blockOf (σ j) = a ∧ Y.blockOf j = b).card else 0) =
        ((Finset.univ.filter fun ab : Fin m × Fin m ↦
            p.val ≤ ab.1.val ∧ ab.2.val < q.val).biUnion
          fun ab ↦ Finset.univ.filter fun j : Fin N ↦
            X.blockOf (σ j) = ab.1 ∧ Y.blockOf j = ab.2).card := by
      rw [Finset.card_biUnion (fun ab₁ _ ab₂ _ hne ↦ Finset.disjoint_filter.mpr
        fun j _ h1 h2 ↦ hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))),
        ← Fintype.sum_prod_type']
      simp [Finset.sum_filter]
    rw [h1]; congr 1; ext j
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    refine ⟨fun ⟨a, b, ⟨hpa, hbq⟩, ha, hb⟩ ↦ ?_, fun ⟨hj1, hj2⟩ ↦ ?_⟩
    · obtain ⟨hx1, _⟩ := ha ▸ X.mem_blockOf (σ j)
      obtain ⟨_, hy2⟩ := hb ▸ Y.mem_blockOf j
      exact ⟨(X.monotone (Fin.le_def.mpr hpa)).trans hx1,
        hy2.trans_le (Y.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hbq)))⟩
    · refine ⟨X.blockOf (σ j), Y.blockOf j, ⟨?_, ?_⟩, rfl, rfl⟩
      · by_contra hlt
        have hle : X (X.blockOf (σ j)).succ ≤ X p :=
          X.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)))
        have := (X.mem_blockOf (σ j)).2; omega
      · by_contra hge
        have hle : Y q ≤ Y (Y.blockOf j).castSucc :=
          Y.monotone (Fin.le_def.mpr (Nat.le_of_not_lt hge))
        have := (Y.mem_blockOf j).1; omega
  have hemp : (empiricalPermutonMeasure σ.symm).real (Set.Icc (x p) 1 ×ˢ Set.Icc 0 (y q)) =
      ((Finset.univ.filter fun j : Fin N ↦ X p ≤ (σ j).val ∧ j.val < Y q).card : ℝ) / N := by
    have hsum_app : ∀ (s : Finset (Fin N)) (μ : Fin N → Measure (ℝ × ℝ)) (S : Set (ℝ × ℝ)),
        (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
      intro s μ S; induction s using Finset.induction with
      | empty => simp
      | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]
    have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N i (σ.symm i)))
          (Set.Icc (x p) 1 ×ˢ Set.Icc 0 (y q)) ≠ ⊤ := fun i _ ↦ by
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
      have hc' : volume (empiricalCell N i (σ.symm i)) ≠ ⊤ := by
        rw [volume_empiricalCell]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top hc' (measure_mono Set.inter_subset_right))
    rw [empiricalPermutonMeasure_def, measureReal_def, hsum_app, ENNReal.toReal_sum hfin,
      ← Equiv.sum_comp σ, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [σ.symm_apply_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
      Set.inter_comm, empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod,
      Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN_pos.le,
      ENNReal.toReal_mul, Set.Icc_inter_Icc, Set.Icc_inter_Icc,
      Real.volume_Icc, Real.volume_Icc, hx p, hy q]
    by_cases hcond : X p ≤ (σ j).val ∧ j.val < Y q
    · simp only [hcond, and_self, ↓reduceIte, Nat.cast_one]
      have hx_max : max ((σ j : ℝ) / N) ((X p : ℝ) / N) = (σ j : ℝ) / N :=
        max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hcond.1) hN_pos.le)
      have hx_min : min (((σ j : ℝ) + 1) / N) 1 = ((σ j : ℝ) + 1) / N :=
        min_eq_left ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (σ j).isLt))
      have hy_max : max ((j : ℝ) / N) 0 = (j : ℝ) / N :=
        max_eq_left (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
      have hy_min : min (((j : ℝ) + 1) / N) ((Y q : ℝ) / N) = ((j : ℝ) + 1) / N :=
        min_eq_left (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hcond.2) hN_pos.le)
      rw [hx_max, hx_min, hy_max, hy_min]
      have hs1 : ((σ j : ℝ) + 1) / N - (σ j : ℝ) / N = (N : ℝ)⁻¹ := by
        field_simp [hN_pos.ne']; ring
      have hs2 : ((j : ℝ) + 1) / N - (j : ℝ) / N = (N : ℝ)⁻¹ := by
        field_simp [hN_pos.ne']; ring
      rw [hs1, hs2, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
      field_simp [hN_pos.ne']
    · simp only [hcond, ↓reduceIte, Nat.cast_zero, zero_div]
      by_cases h1 : X p ≤ (σ j).val
      · have h2 : Y q ≤ j.val := Nat.le_of_not_lt fun hlt ↦ hcond ⟨h1, hlt⟩
        have hy0 : ENNReal.ofReal (min (((j : ℝ) + 1) / N) ((Y q : ℝ) / N) -
            max ((j : ℝ) / N) 0) = 0 := by
          rw [ENNReal.ofReal_eq_zero, sub_nonpos]
          exact (min_le_right _ _).trans
            ((div_le_div_of_nonneg_right (by exact_mod_cast h2) hN_pos.le).trans (le_max_left _ _))
        simp [hy0]
      · have h1' : (σ j).val + 1 ≤ X p := by omega
        have hx0 : ENNReal.ofReal (min (((σ j : ℝ) + 1) / N) 1 -
            max ((σ j : ℝ) / N) ((X p : ℝ) / N)) = 0 := by
          rw [ENNReal.ofReal_eq_zero, sub_nonpos]
          exact (min_le_left _ _).trans
            ((div_le_div_of_nonneg_right (by exact_mod_cast h1') hN_pos.le).trans
              (le_max_right _ _))
        simp [hx0]
  rw [hemp, ← hc_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp

end Papers.arxiv_2408_14446
end
