module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.DegreeAlgorithm
public import Papers.arxiv_2405_09089.Irreducibility

/-!
# Construction of Homogeneous Cones with Maximal Basic Relative Invariant Degree

This module formalizes Section 3 and Theorem 1.1 of
Hideto Nakashima (arXiv:2405.09089v1) under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

1. Horizontal block pairing `[Y | Z]` (`horizJoin`) and Nakashima's inductive rank-increasing
   construction `IshiSystem.doubleExt : IshiSystem (r + 1) → IshiSystem (r + 2)`, together with
   Lemma 3.1 (`IshiSystem.doubleExt_isHomogeneousCone`) and the doubling formulas for structure
   constants (`doubleExt_dim_succ_succ`, `doubleExt_dim_one_zero`,
   `doubleExt_dim_succ_zero_of_pos`).
2. Iterated construction `maximalDegSeq` and `maximalDegSystem` starting from `rankOneSystem`,
   satisfying `dim V_{kj} = 2^(k - j)` (equation (1.1)).
3. Theorem 1.1 (`maximalDegSystem_top_degree` and `exists_homogeneousCone_maximal_degree`): for
   every positive rank `r`, there exists an irreducible homogeneous open convex cone of rank `r`
   whose `r`-th basic relative invariant has degree `2^(r - 1)`.
4. Remark 3.2: explicit block-size, dimension, and degree characterizations for the first three
   generated cones `Ω_1`, `Ω_2`, and `Ω_3`.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Horizontal Block Pairing `[Y | Z]` -/

section HorizJoin

private lemma dite_true {α : Sort*} {c : Prop} [Decidable c] (hc : c)
    {t : c → α} {e : ¬ c → α} : dite c t e = t hc := by
  simp [hc]

private lemma dite_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬ c)
    {t : c → α} {e : ¬ c → α} : dite c t e = e hc := by
  simp [hc]

/-- Equivalence splitting `Fin (2 * m)` into left and right `Fin m` halves. -/
def finTwoMulEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl c => ⟨c.1, by omega⟩
    | Sum.inr c => ⟨m + c.1, by omega⟩
  invFun b :=
    if hb : b.1 < m then Sum.inl ⟨b.1, hb⟩ else Sum.inr ⟨b.1 - m, by omega⟩
  left_inv x := by
    rcases x with c | c
    · simp [c.2]
    · have hnot : ¬ (m + c.1 < m) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      ext
      simp
  right_inv b := by
    by_cases hb : b.1 < m
    · simp [hb]
    · ext
      simp only [hb, ↓reduceDIte]
      omega

/-- Horizontal block concatenation `[Y | Z] ∈ Mat(k, 2m; ℝ)`. -/
def horizJoin {m k : ℕ} (Y Z : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin k) (Fin (2 * m)) ℝ :=
  fun a b => if hb : b.1 < m then Y a ⟨b.1, hb⟩ else Z a ⟨b.1 - m, by omega⟩

/-- Left `k × m` block of `M ∈ Mat(k, 2m; ℝ)`. -/
def horizLeft {m k : ℕ} (M : Matrix (Fin k) (Fin (2 * m)) ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  fun a c => M a ⟨c.1, by omega⟩

/-- Right `k × m` block of `M ∈ Mat(k, 2m; ℝ)`. -/
def horizRight {m k : ℕ} (M : Matrix (Fin k) (Fin (2 * m)) ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  fun a c => M a ⟨m + c.1, by omega⟩

@[simp]
theorem horizLeft_horizJoin {m k : ℕ} (Y Z : Matrix (Fin k) (Fin m) ℝ) :
    horizLeft (horizJoin Y Z) = Y := by
  ext a c
  dsimp only [horizLeft, horizJoin]
  rw [dite_true c.2]

@[simp]
theorem horizRight_horizJoin {m k : ℕ} (Y Z : Matrix (Fin k) (Fin m) ℝ) :
    horizRight (horizJoin Y Z) = Z := by
  ext a c
  dsimp only [horizRight, horizJoin]
  have hnot : ¬ (m + c.1 < m) := by omega
  rw [dite_false hnot]
  congr 1
  ext
  simp

@[simp]
theorem horizJoin_horizLeft_horizRight {m k : ℕ} (M : Matrix (Fin k) (Fin (2 * m)) ℝ) :
    horizJoin (horizLeft M) (horizRight M) = M := by
  ext a b
  dsimp only [horizJoin, horizLeft, horizRight]
  split_ifs with hb
  · rfl
  · congr 1
    ext
    dsimp only
    omega

/-- Linear isomorphism `Mat(k, 2m; ℝ) ≃ₗ[ℝ] Mat(k, m; ℝ) × Mat(k, m; ℝ)` via left/right halves. -/
def horizSplitEquiv (m k : ℕ) :
    Matrix (Fin k) (Fin (2 * m)) ℝ ≃ₗ[ℝ]
      Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin m) ℝ where
  toFun M := (horizLeft M, horizRight M)
  invFun YZ := horizJoin YZ.1 YZ.2
  left_inv := horizJoin_horizLeft_horizRight
  right_inv YZ := Prod.ext (horizLeft_horizJoin YZ.1 YZ.2) (horizRight_horizJoin YZ.1 YZ.2)
  map_add' M₁ M₂ := by ext <;> rfl
  map_smul' c M := by ext <;> rfl

/-- Left multiplication distributes across `horizJoin`: `A * [Y | Z] = [A * Y | A * Z]`. -/
theorem mul_horizJoin {l k m : ℕ} (A : Matrix (Fin l) (Fin k) ℝ)
    (Y Z : Matrix (Fin k) (Fin m) ℝ) :
    A * horizJoin Y Z = horizJoin (A * Y) (A * Z) := by
  ext a b
  dsimp only [horizJoin, Matrix.mul_apply]
  split_ifs with hb <;> rfl

/-- Outer product identity `[Y₁ | Z₁] * [Y₂ | Z₂]ᵀ = Y₁ * Y₂ᵀ + Z₁ * Z₂ᵀ`. -/
theorem horizJoin_mul_transpose {l k m : ℕ}
    (Y₁ Z₁ : Matrix (Fin l) (Fin m) ℝ) (Y₂ Z₂ : Matrix (Fin k) (Fin m) ℝ) :
    horizJoin Y₁ Z₁ * (horizJoin Y₂ Z₂)ᵀ = Y₁ * Y₂ᵀ + Z₁ * Z₂ᵀ := by
  ext a d
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply]
  rw [← (finTwoMulEquiv m).sum_comp]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [finTwoMulEquiv, Equiv.coe_fn_mk, horizJoin]
    rw [dite_true c.2, dite_true c.2]
  · refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [finTwoMulEquiv, Equiv.coe_fn_mk, horizJoin]
    have hnot : ¬ (m + c.1 < m) := by omega
    rw [dite_false hnot, dite_false hnot]
    have hsub : (⟨m + c.1 - m, by omega⟩ : Fin m) = c := by ext; simp
    rw [hsub]

/-- Doubled submodule `{ [Y | Z] | Y, Z ∈ W } ⊆ Mat(k, 2m; ℝ)` associated to `W ⊆ Mat(k, m; ℝ)`. -/
def horizDoubleSubmodule {m k : ℕ} (W : Submodule ℝ (Matrix (Fin k) (Fin m) ℝ)) :
    Submodule ℝ (Matrix (Fin k) (Fin (2 * m)) ℝ) :=
  (W.prod W).comap (horizSplitEquiv m k).toLinearMap

@[simp]
theorem mem_horizDoubleSubmodule_iff {m k : ℕ}
    {W : Submodule ℝ (Matrix (Fin k) (Fin m) ℝ)} {X : Matrix (Fin k) (Fin (2 * m)) ℝ} :
    X ∈ horizDoubleSubmodule W ↔ horizLeft X ∈ W ∧ horizRight X ∈ W := by
  rfl

/-- `horizJoin Y Z` belongs to `horizDoubleSubmodule W` whenever `Y ∈ W` and `Z ∈ W`. -/
theorem horizJoin_mem_horizDoubleSubmodule {m k : ℕ}
    {W : Submodule ℝ (Matrix (Fin k) (Fin m) ℝ)}
    {Y Z : Matrix (Fin k) (Fin m) ℝ} (hY : Y ∈ W) (hZ : Z ∈ W) :
    horizJoin Y Z ∈ horizDoubleSubmodule W := by
  rw [mem_horizDoubleSubmodule_iff, horizLeft_horizJoin, horizRight_horizJoin]
  exact ⟨hY, hZ⟩

/-- Dimension doubling `finrank (horizDoubleSubmodule W) = 2 * finrank W`. -/
theorem finrank_horizDoubleSubmodule {m k : ℕ}
    (W : Submodule ℝ (Matrix (Fin k) (Fin m) ℝ)) :
    Module.finrank ℝ (horizDoubleSubmodule W) = 2 * Module.finrank ℝ W := by
  let e : horizDoubleSubmodule W ≃ₗ[ℝ] (W × W) :=
    { toFun := fun X => (⟨horizLeft X.1, X.2.1⟩, ⟨horizRight X.1, X.2.2⟩)
      invFun := fun YZ => ⟨horizJoin YZ.1.1 YZ.2.1,
        horizJoin_mem_horizDoubleSubmodule YZ.1.2 YZ.2.2⟩
      left_inv := fun X => Subtype.ext (horizJoin_horizLeft_horizRight X.1)
      right_inv := fun YZ => Prod.ext
        (Subtype.ext (horizLeft_horizJoin YZ.1.1 YZ.2.1))
        (Subtype.ext (horizRight_horizJoin YZ.1.1 YZ.2.1))
      map_add' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [e.finrank_eq, Module.finrank_prod, two_mul]

/-- The scalar-identity line `ℝ · I_m` in `Mat(m, m; ℝ)` has dimension `1` when `0 < m`. -/
theorem finrank_span_one_matrix {m : ℕ} (hm : 0 < m) :
    Module.finrank ℝ (ℝ ∙ (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
  have hone_ne : (1 : Matrix (Fin m) (Fin m) ℝ) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 ⟨0, hm⟩) ⟨0, hm⟩
    simp at this
  exact finrank_span_singleton hone_ne

end HorizJoin

namespace IshiSystem

/-! ### Section 2: Nakashima's Rank-Increasing Construction and Lemma 3.1 -/

section DoubleExt

variable {r : ℕ} (S : IshiSystem (r + 1))

/-- Block-size vector `(2 n_0, n_0, n_1, ..., n_r)` for Nakashima's rank-increasing extension. -/
@[expose] def doubleExtN : Fin (r + 2) → ℕ :=
  Fin.cases (2 * S.n 0) S.n

/-- Off-diagonal subspaces `V'_{kj}` (`0 ≤ j < k ≤ r + 1`) defined in Section 3 of Nakashima:
- `V'_{k+1, j+1} = V_{kj}`,
- `V'_{1, 0} = { [y I_{n_0} | z I_{n_0}] | y, z ∈ ℝ }`,
- `V'_{m+2, 0} = { [Y | Z] | Y, Z ∈ V_{m+1, 0} }`. -/
def doubleExtSpace :
    ∀ (k j : Fin (r + 2)), j < k →
      Submodule ℝ (Matrix (Fin (S.doubleExtN k)) (Fin (S.doubleExtN j)) ℝ) :=
  fun k j hjk =>
    Fin.cases
      (motive := fun k => ∀ (_h : j < k),
        Submodule ℝ (Matrix (Fin (S.doubleExtN k)) (Fin (S.doubleExtN j)) ℝ))
      (fun h => (Fin.not_lt_zero j h).elim)
      (fun k' hk' =>
        Fin.cases
          (motive := fun j => ∀ (_h : j < k'.succ),
            Submodule ℝ (Matrix (Fin (S.n k')) (Fin (S.doubleExtN j)) ℝ))
          (fun _ =>
            Fin.cases
              (motive := fun k' =>
                Submodule ℝ (Matrix (Fin (S.n k')) (Fin (2 * S.n 0)) ℝ))
              (horizDoubleSubmodule (ℝ ∙ (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ)))
              (fun m => horizDoubleSubmodule (S.space m.succ 0 (Fin.succ_pos m)))
              k')
          (fun j' hj' => S.space k' j' (Fin.succ_lt_succ_iff.mp hj'))
          j hk')
      k hjk

/-- Nakashima's rank-increasing construction `S ↦ S'` (`IshiSystem (r + 1) → IshiSystem (r + 2)`),
proving conditions (V1)–(V3) from the proof of Lemma 3.1 (`note_deg.tex`, lines 459–538). -/
def doubleExt : IshiSystem (r + 2) where
  n := S.doubleExtN
  hn i := by
    cases i using Fin.cases with
    | zero => exact Nat.mul_pos (by decide) (S.hn 0)
    | succ k => exact S.hn k
  space := S.doubleExtSpace
  v1 {i j k} hij hjk := by
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hjk).elim
    | succ k' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i hij).elim
      | succ j' =>
        have hjk' : j' < k' := Fin.succ_lt_succ_iff.mp hjk
        cases i using Fin.cases with
        | succ i' =>
          change ∀ {X : Matrix (Fin (S.n k')) (Fin (S.n j')) ℝ}
              {W : Matrix (Fin (S.n j')) (Fin (S.n i')) ℝ},
            X ∈ S.space k' j' hjk' →
            W ∈ S.space j' i' (Fin.succ_lt_succ_iff.mp hij) →
            X * W ∈ S.space k' i' ((Fin.succ_lt_succ_iff.mp hij).trans hjk')
          intro X W hX hW
          exact S.v1 (Fin.succ_lt_succ_iff.mp hij) hjk' hX hW
        | zero =>
          cases k' using Fin.cases with
          | zero => exact (Fin.not_lt_zero j' hjk').elim
          | succ m =>
            cases j' using Fin.cases with
            | zero =>
              change ∀ {X : Matrix (Fin (S.n m.succ)) (Fin (S.n 0)) ℝ}
                  {W : Matrix (Fin (S.n 0)) (Fin (2 * S.n 0)) ℝ},
                X ∈ S.space m.succ 0 (Fin.succ_pos m) →
                W ∈ horizDoubleSubmodule (ℝ ∙ (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ)) →
                X * W ∈ horizDoubleSubmodule (S.space m.succ 0 (Fin.succ_pos m))
              intro X W hX hW
              rw [mem_horizDoubleSubmodule_iff] at hW
              obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hW.1
              obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hW.2
              have hEq : X * W = horizJoin (y • X) (z • X) := by
                conv_lhs => rw [← horizJoin_horizLeft_horizRight W]
                rw [mul_horizJoin, ← hy, ← hz, Matrix.mul_smul, Matrix.mul_one,
                  Matrix.mul_smul, Matrix.mul_one]
              rw [hEq]
              exact horizJoin_mem_horizDoubleSubmodule
                ((S.space m.succ 0 (Fin.succ_pos m)).smul_mem y hX)
                ((S.space m.succ 0 (Fin.succ_pos m)).smul_mem z hX)
            | succ p =>
              change ∀ {X : Matrix (Fin (S.n m.succ)) (Fin (S.n p.succ)) ℝ}
                  {W : Matrix (Fin (S.n p.succ)) (Fin (2 * S.n 0)) ℝ},
                X ∈ S.space m.succ p.succ hjk' →
                W ∈ horizDoubleSubmodule (S.space p.succ 0 (Fin.succ_pos p)) →
                X * W ∈ horizDoubleSubmodule (S.space m.succ 0 (Fin.succ_pos m))
              intro X W hX hW
              rw [mem_horizDoubleSubmodule_iff] at hW
              have hEq : X * W = horizJoin (X * horizLeft W) (X * horizRight W) := by
                conv_lhs => rw [← horizJoin_horizLeft_horizRight W]
                exact mul_horizJoin X (horizLeft W) (horizRight W)
              rw [hEq]
              exact horizJoin_mem_horizDoubleSubmodule
                (S.v1 (Fin.succ_pos p) hjk' hX hW.1)
                (S.v1 (Fin.succ_pos p) hjk' hX hW.2)
  v2 {i j k} hij hjk := by
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hjk).elim
    | succ k' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i hij).elim
      | succ j' =>
        have hjk' : j' < k' := Fin.succ_lt_succ_iff.mp hjk
        cases i using Fin.cases with
        | succ i' =>
          change ∀ {X : Matrix (Fin (S.n k')) (Fin (S.n i')) ℝ}
              {W : Matrix (Fin (S.n j')) (Fin (S.n i')) ℝ},
            X ∈ S.space k' i' ((Fin.succ_lt_succ_iff.mp hij).trans hjk') →
            W ∈ S.space j' i' (Fin.succ_lt_succ_iff.mp hij) →
            X * Wᵀ ∈ S.space k' j' hjk'
          intro X W hX hW
          exact S.v2 (Fin.succ_lt_succ_iff.mp hij) hjk' hX hW
        | zero =>
          cases k' using Fin.cases with
          | zero => exact (Fin.not_lt_zero j' hjk').elim
          | succ m =>
            cases j' using Fin.cases with
            | zero =>
              change ∀ {X : Matrix (Fin (S.n m.succ)) (Fin (2 * S.n 0)) ℝ}
                  {W : Matrix (Fin (S.n 0)) (Fin (2 * S.n 0)) ℝ},
                X ∈ horizDoubleSubmodule (S.space m.succ 0 (Fin.succ_pos m)) →
                W ∈ horizDoubleSubmodule (ℝ ∙ (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ)) →
                X * Wᵀ ∈ S.space m.succ 0 (Fin.succ_pos m)
              intro X W hX hW
              rw [mem_horizDoubleSubmodule_iff] at hX hW
              obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hW.1
              obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hW.2
              have hEq : X * Wᵀ = y • horizLeft X + z • horizRight X := by
                conv_lhs => rw [← horizJoin_horizLeft_horizRight X,
                  ← horizJoin_horizLeft_horizRight W]
                rw [horizJoin_mul_transpose, ← hy, ← hz, Matrix.transpose_smul,
                  Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
                  Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
                  Matrix.mul_one]
              rw [hEq]
              exact (S.space m.succ 0 (Fin.succ_pos m)).add_mem
                ((S.space m.succ 0 (Fin.succ_pos m)).smul_mem y hX.1)
                ((S.space m.succ 0 (Fin.succ_pos m)).smul_mem z hX.2)
            | succ p =>
              change ∀ {X : Matrix (Fin (S.n m.succ)) (Fin (2 * S.n 0)) ℝ}
                  {W : Matrix (Fin (S.n p.succ)) (Fin (2 * S.n 0)) ℝ},
                X ∈ horizDoubleSubmodule (S.space m.succ 0 (Fin.succ_pos m)) →
                W ∈ horizDoubleSubmodule (S.space p.succ 0 (Fin.succ_pos p)) →
                X * Wᵀ ∈ S.space m.succ p.succ hjk'
              intro X W hX hW
              rw [mem_horizDoubleSubmodule_iff] at hX hW
              have hEq : X * Wᵀ =
                  horizLeft X * (horizLeft W)ᵀ + horizRight X * (horizRight W)ᵀ := by
                conv_lhs => rw [← horizJoin_horizLeft_horizRight X,
                  ← horizJoin_horizLeft_horizRight W]
                exact horizJoin_mul_transpose _ _ _ _
              rw [hEq]
              exact (S.space m.succ p.succ hjk').add_mem
                (S.v2 (Fin.succ_pos p) hjk' hX.1 hW.1)
                (S.v2 (Fin.succ_pos p) hjk' hX.2 hW.2)
  v3 {j k} hjk := by
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hjk).elim
    | succ k' =>
      cases j using Fin.cases with
      | succ j' =>
        change ∀ {X : Matrix (Fin (S.n k')) (Fin (S.n j')) ℝ},
          X ∈ S.space k' j' (Fin.succ_lt_succ_iff.mp hjk) →
          ∃ c : ℝ, X * Xᵀ = c • (1 : Matrix (Fin (S.n k')) (Fin (S.n k')) ℝ)
        intro X hX
        exact S.v3 (Fin.succ_lt_succ_iff.mp hjk) hX
      | zero =>
        cases k' using Fin.cases with
        | zero =>
          change ∀ {X : Matrix (Fin (S.n 0)) (Fin (2 * S.n 0)) ℝ},
            X ∈ horizDoubleSubmodule (ℝ ∙ (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ)) →
            ∃ c : ℝ, X * Xᵀ = c • (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ)
          intro X hX
          rw [mem_horizDoubleSubmodule_iff] at hX
          obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hX.1
          obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hX.2
          refine ⟨y * y + z * z, ?_⟩
          conv_lhs => rw [← horizJoin_horizLeft_horizRight X]
          rw [horizJoin_mul_transpose, ← hy, ← hz]
          simp [Matrix.transpose_smul, smul_smul, add_smul]
        | succ m =>
          change ∀ {X : Matrix (Fin (S.n m.succ)) (Fin (2 * S.n 0)) ℝ},
            X ∈ horizDoubleSubmodule (S.space m.succ 0 (Fin.succ_pos m)) →
            ∃ c : ℝ, X * Xᵀ = c • (1 : Matrix (Fin (S.n m.succ)) (Fin (S.n m.succ)) ℝ)
          intro X hX
          rw [mem_horizDoubleSubmodule_iff] at hX
          obtain ⟨c₁, hc₁⟩ := S.v3 (Fin.succ_pos m) hX.1
          obtain ⟨c₂, hc₂⟩ := S.v3 (Fin.succ_pos m) hX.2
          refine ⟨c₁ + c₂, ?_⟩
          conv_lhs => rw [← horizJoin_horizLeft_horizRight X]
          rw [horizJoin_mul_transpose, hc₁, hc₂, add_smul]

/-- Lemma 3.1 (`note_deg.tex`, line 456): the open convex cone `Ω' = S.doubleExt.cone` of positive
definite matrices in `V'` is a homogeneous cone of rank `r + 2`. -/
theorem doubleExt_isHomogeneousCone : IsHomogeneousCone S.doubleExt.cone :=
  S.doubleExt.isHomogeneousCone_cone (Nat.succ_pos (r + 1))

/-- Block sizes of `S.doubleExt`: `n'_0 = 2 n_0`. -/
@[simp]
theorem doubleExt_n_zero : S.doubleExt.n 0 = 2 * S.n 0 := by
  rfl

/-- Block sizes of `S.doubleExt`: `n'_{k+1} = n_k`. -/
@[simp]
theorem doubleExt_n_succ (k : Fin (r + 1)) : S.doubleExt.n k.succ = S.n k := by
  rfl

/-- Trailing subsystem of `S.doubleExt` recovers `S` identically. -/
theorem doubleExt_tail : S.doubleExt.tail = S := by
  rfl

/-- Off-diagonal dimensions of `S.doubleExt` for `1 ≤ j < k`: `dim V'_{k+1, j+1} = dim V_{kj}`. -/
theorem doubleExt_dim_succ_succ {k j : Fin (r + 1)} (hjk : j < k) :
    S.doubleExt.dim k.succ j.succ (Fin.succ_lt_succ_iff.mpr hjk) = S.dim k j hjk := by
  rw [S.doubleExt.dim_def, S.dim_def]
  rfl

/-- Dimension of the top-left off-diagonal subspace `V'_{1, 0}` equals `2`. -/
theorem doubleExt_dim_one_zero :
    S.doubleExt.dim (Fin.succ 0) 0 (Fin.succ_pos 0) = 2 := by
  rw [S.doubleExt.dim_def]
  change Module.finrank ℝ
    (horizDoubleSubmodule (ℝ ∙ (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ))) = 2
  rw [finrank_horizDoubleSubmodule, finrank_span_one_matrix (S.hn 0)]

/-- Doubling relation `dim V'_{k+1, 0} = 2 * dim V_{k, 0}` (`note_deg.tex`, line 546)
for `0 < k`. -/
theorem doubleExt_dim_succ_zero_of_pos {k : Fin (r + 1)} (hk : 0 < k) :
    S.doubleExt.dim k.succ 0 (Fin.succ_pos k) = 2 * S.dim k 0 hk := by
  cases k using Fin.cases with
  | zero => exact (lt_irrefl 0 hk).elim
  | succ m =>
    rw [S.doubleExt.dim_def, S.dim_def]
    exact finrank_horizDoubleSubmodule (S.space m.succ 0 (Fin.succ_pos m))

end DoubleExt

end IshiSystem

/-! ### Section 3: Iterated Maximal-Degree Sequence and Proof of Theorem 1.1 -/

/-- The rank-`1` Ishi system realizing `Ω_1 = ℝ_{>0}` as `1 × 1` positive definite matrices. -/
def rankOneSystem : IshiSystem 1 where
  n _ := 1
  hn _ := zero_lt_one
  space k j hjk := by exfalso; omega
  v1 hij _ := by exfalso; omega
  v2 hij _ := by exfalso; omega
  v3 hjk := by exfalso; omega

/-- Iterated sequence of Ishi systems `maximalDegSeq m : IshiSystem (m + 1)` generated by starting
from `Ω_1` (`rankOneSystem`) and repeatedly applying `IshiSystem.doubleExt`. -/
def maximalDegSeq : ∀ m : ℕ, IshiSystem (m + 1)
  | 0 => rankOneSystem
  | m + 1 => (maximalDegSeq m).doubleExt

/-- The maximal-degree Ishi system of arbitrary positive rank `r > 0`. -/
def maximalDegSystem : ∀ (r : ℕ), 0 < r → IshiSystem r
  | 0, hr => (lt_irrefl 0 hr).elim
  | m + 1, _ => maximalDegSeq m

/-- Diagonal block sizes of `maximalDegSeq m`: `n_i = 2^(m - i)`. -/
theorem maximalDegSeq_n : ∀ (m : ℕ) (i : Fin (m + 1)),
    (maximalDegSeq m).n i = 2 ^ (m - i.1)
  | 0, i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rfl
  | m + 1, i => by
    cases i using Fin.cases with
    | zero =>
      dsimp only [maximalDegSeq]
      rw [IshiSystem.doubleExt_n_zero, maximalDegSeq_n m 0]
      simp [pow_succ']
    | succ k =>
      dsimp only [maximalDegSeq]
      rw [IshiSystem.doubleExt_n_succ, maximalDegSeq_n m k]
      simp

/-- Equation (1.1) for `maximalDegSeq m`: every off-diagonal block subspace
satisfies `dim V_{kj} = 2^(k - j)` for `j < k`. -/
theorem maximalDegSeq_dim : ∀ (m : ℕ) {k j : Fin (m + 1)} (hjk : j < k),
    (maximalDegSeq m).dim k j hjk = 2 ^ (k.1 - j.1)
  | 0, k, j, hjk => by exfalso; omega
  | m + 1, k, j, hjk => by
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hjk).elim
    | succ k' =>
      cases j using Fin.cases with
      | succ j' =>
        have hjk' : j' < k' := Fin.succ_lt_succ_iff.mp hjk
        dsimp only [maximalDegSeq]
        rw [(maximalDegSeq m).doubleExt_dim_succ_succ hjk', maximalDegSeq_dim m hjk']
        simp
      | zero =>
        cases k' using Fin.cases with
        | zero =>
          dsimp only [maximalDegSeq]
          simpa using (maximalDegSeq m).doubleExt_dim_one_zero
        | succ p =>
          dsimp only [maximalDegSeq]
          rw [(maximalDegSeq m).doubleExt_dim_succ_zero_of_pos (Fin.succ_pos p),
            maximalDegSeq_dim m (Fin.succ_pos p)]
          change 2 * 2 ^ (p.1 + 1 - 0) = 2 ^ (p.1 + 1 + 1 - 0)
          simp [pow_succ']

/-- Equation (1.1) for `maximalDegSystem r hr` (`r > 0`). -/
theorem maximalDegSystem_dim {r : ℕ} (hr : 0 < r) {k j : Fin r} (hjk : j < k) :
    (maximalDegSystem r hr).dim k j hjk = 2 ^ (k.1 - j.1) := by
  rcases r with _ | m
  · exact (lt_irrefl 0 hr).elim
  · exact maximalDegSeq_dim m hjk

/-- Structure-constant matrix of `maximalDegSystem r hr` equals `powTwoDimMat r`. -/
theorem maximalDegSystem_dimMat {r : ℕ} (hr : 0 < r) :
    (maximalDegSystem r hr).dimMat = powTwoDimMat r := by
  ext k j
  by_cases hjk : j < k
  · rw [(maximalDegSystem r hr).dimMat_of_lt hjk, powTwoDimMat_of_lt hjk,
      maximalDegSystem_dim hr hjk]
  · have hkj : k ≤ j := not_lt.mp hjk
    rw [(maximalDegSystem r hr).dimMat_of_le hkj, powTwoDimMat_of_le hkj]

/-- `(maximalDegSystem r hr).cone` is an irreducible homogeneous open convex cone of rank `r`. -/
theorem isIrreducibleHomogeneousCone_maximalDegSystem {r : ℕ} (hr : 0 < r) :
    IsIrreducibleHomogeneousCone (maximalDegSystem r hr).cone := by
  apply (maximalDegSystem r hr).isIrreducibleHomogeneousCone_of_pos_dim hr
  intro k j hjk
  rw [maximalDegSystem_dim hr hjk]
  positivity

/-- Degree vector of any system of basic relative invariants of `maximalDegSystem r hr`:
`deg Δ_{j+1} = 2^j` for all `j : Fin r`. -/
theorem maximalDegSystem_basicRelInv_degrees {r : ℕ} (hr : 0 < r)
    {Δ : Fin r → MvPolynomial (maximalDegSystem r hr).CoordIdx ℝ}
    {σ : Matrix (Fin r) (Fin r) ℕ}
    (hΔ : (maximalDegSystem r hr).IsBasicRelativeInvariants Δ σ) (j : Fin r) :
    (Δ j).totalDegree = 2 ^ j.1 :=
  (maximalDegSystem r hr).remark_2_2_degrees (fun hjk => maximalDegSystem_dim hr hjk) hΔ j

/-- Top basic relative invariant degree on `maximalDegSystem r hr`: `deg Δ_r = 2^(r - 1)`. -/
theorem maximalDegSystem_top_degree {r : ℕ} (hr : 0 < r) :
    ((maximalDegSystem r hr).basicRelInv ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩).totalDegree =
      2 ^ (r - 1) := by
  exact maximalDegSystem_basicRelInv_degrees hr
    (maximalDegSystem r hr).isBasicRelativeInvariants_basicRelInv
    ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩

/-- **Theorem 1.1** (`\label{theo}`, Nakashima, arXiv:2405.09089v1): for any positive rank `r`,
there exists an irreducible homogeneous open convex cone of rank `r` (realized by an Ishi system
`S : IshiSystem r` satisfying `dim V_{kj} = 2^(k - j)`) one of whose basic relative invariants has
degree `2^(r - 1)`. -/
theorem exists_homogeneousCone_maximal_degree (r : ℕ) (hr : 0 < r) :
    ∃ (S : IshiSystem r) (Δ : Fin r → MvPolynomial S.CoordIdx ℝ) (σ : Matrix (Fin r) (Fin r) ℕ),
      IsIrreducibleHomogeneousCone S.cone ∧
      (∀ {k j : Fin r} (hjk : j < k), S.dim k j hjk = 2 ^ (k.1 - j.1)) ∧
      S.IsBasicRelativeInvariants Δ σ ∧
      ∃ j : Fin r, (Δ j).totalDegree = 2 ^ (r - 1) := by
  let S := maximalDegSystem r hr
  refine ⟨S, S.basicRelInv, S.basicSigma, isIrreducibleHomogeneousCone_maximalDegSystem hr,
    fun hjk => maximalDegSystem_dim hr hjk, S.isBasicRelativeInvariants_basicRelInv,
    ⟨⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, maximalDegSystem_top_degree hr⟩⟩

/-! ### Section 4: Remark 3.2 (First Three Examples `Ω_1`, `Ω_2`, `Ω_3`) -/

/-- Ambient space dimension of an Ishi system `S : IshiSystem r`:
`dim V = r + ∑_{j < k} dim V_{kj}`. -/
theorem IshiSystem.finrank_ambientSpace {r : ℕ} (S : IshiSystem r) :
    Module.finrank ℝ S.ambientSpace =
      r + ∑ p : IshiSystem.OffDiagIdx r, S.dim p.1.1 p.1.2 p.2 := by
  rw [Module.finrank_eq_card_basis S.coordBasis]
  change Fintype.card (Fin r ⊕ (Σ p : IshiSystem.OffDiagIdx r, Fin (S.dim p.1.1 p.1.2 p.2))) = _
  simp

/-- Every diagonal scalar `S.diagVal x i` of `x ∈ S.cone` is strictly positive. -/
theorem IshiSystem.diagVal_pos_of_mem_cone {r : ℕ} (S : IshiSystem r)
    {x : S.ambientSpace} (hx : x ∈ S.cone) (i : Fin r) :
    0 < S.diagVal x i := by
  have hx_pd : x.1.PosDef := S.mem_cone_iff.mp hx
  let ei : S.BlockIdx → ℝ := Pi.single ⟨i, ⟨0, S.hn i⟩⟩ 1
  have hei : ei ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨i, ⟨0, S.hn i⟩⟩
    simp [ei] at this
  simpa [ei, IshiSystem.diagVal_def, blockMat_apply, dotProduct, Matrix.mulVec,
    Pi.single_apply] using hx_pd.dotProduct_mulVec_pos hei

/-- Degree vector of the canonical basic relative invariants of `maximalDegSeq m`:
`deg Δ_{j+1} = 2^j`. -/
theorem maximalDegSeq_basicRelInv_degrees (m : ℕ) (j : Fin (m + 1)) :
    ((maximalDegSeq m).basicRelInv j).totalDegree = 2 ^ j.1 :=
  (maximalDegSeq m).remark_2_2_degrees (fun hjk => maximalDegSeq_dim m hjk)
    (maximalDegSeq m).isBasicRelativeInvariants_basicRelInv j

/-- Remark 3.2 (`Ω_1`): `maximalDegSeq 0` has single block size `n_0 = 1`, ambient dimension `1`,
and cone `Ω_1 = {x | x_{00} > 0} ≅ ℝ_{>0}`. -/
theorem remark_3_2_omega1 :
    (maximalDegSeq 0).n 0 = 1 ∧
    Module.finrank ℝ (maximalDegSeq 0).ambientSpace = 1 ∧
    (∀ x : (maximalDegSeq 0).ambientSpace,
      x ∈ (maximalDegSeq 0).cone ↔ 0 < (maximalDegSeq 0).diagVal x 0) := by
  refine ⟨rfl, ?_, fun x => ?_⟩
  · rw [(maximalDegSeq 0).finrank_ambientSpace]
    simp
  · constructor
    · intro hx
      exact (maximalDegSeq 0).diagVal_pos_of_mem_cone hx 0
    · intro hx0
      rw [(maximalDegSeq 0).mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact ((maximalDegSeq 0).mem_ambientSpace_iff.mp x.2).1
      · rw [star_trivial]
        let idx0 : (maximalDegSeq 0).BlockIdx := ⟨0, ⟨0, zero_lt_one⟩⟩
        have huniq : ∀ u : (maximalDegSeq 0).BlockIdx, u = idx0 := by
          rintro ⟨i, a⟩
          have hi : i = 0 := Fin.ext (by omega)
          subst hi
          have ha_lt : a.1 < 1 := a.2
          have ha : a = ⟨0, zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
          subst ha
          rfl
        have hw0 : w idx0 ≠ 0 := by
          intro h0
          apply hw
          ext u
          rw [huniq u, h0]
          rfl
        have hval : x.1 idx0 idx0 = (maximalDegSeq 0).diagVal x 0 := by
          rw [(maximalDegSeq 0).diagVal_def, blockMat_apply]
        have hquad : w ⬝ᵥ x.1 *ᵥ w = (maximalDegSeq 0).diagVal x 0 * (w idx0 * w idx0) := by
          simp only [dotProduct, Matrix.mulVec]
          rw [Finset.sum_eq_single idx0]
          · rw [Finset.sum_eq_single idx0]
            · rw [hval]; ring
            · intro b _ hb; exact absurd (huniq b) hb
            · intro habs; exact absurd (Finset.mem_univ idx0) habs
          · intro b _ hb; exact absurd (huniq b) hb
          · intro habs; exact absurd (Finset.mem_univ idx0) habs
        rw [hquad]
        exact mul_pos hx0 (mul_self_pos.mpr hw0)

/-- Remark 3.2 (`Ω_2`): `maximalDegSeq 1` realizes `3 × 3` symmetric matrices with block sizes
`(2, 1)`, off-diagonal dimension `dim V_{10} = 2`, ambient dimension `4`, and basic relative
invariant degrees `(1, 2)`. -/
theorem remark_3_2_omega2 :
    (maximalDegSeq 1).n 0 = 2 ∧
    (maximalDegSeq 1).n 1 = 1 ∧
    (maximalDegSeq 1).dim 1 0 (by decide) = 2 ∧
    Module.finrank ℝ (maximalDegSeq 1).ambientSpace = 4 ∧
    ((maximalDegSeq 1).basicRelInv 0).totalDegree = 1 ∧
    ((maximalDegSeq 1).basicRelInv 1).totalDegree = 2 := by
  refine ⟨by simpa using maximalDegSeq_n 1 0,
    by simpa using maximalDegSeq_n 1 1,
    by simpa using maximalDegSeq_dim 1 (k := 1) (j := 0) (by decide), ?_,
    maximalDegSeq_basicRelInv_degrees 1 0,
    maximalDegSeq_basicRelInv_degrees 1 1⟩
  rw [(maximalDegSeq 1).finrank_ambientSpace]
  have hsum : ∑ p : IshiSystem.OffDiagIdx 2, (maximalDegSeq 1).dim p.1.1 p.1.2 p.2 = 2 := by
    let p0 : IshiSystem.OffDiagIdx 2 := ⟨(1, 0), by decide⟩
    have huniq : ∀ p : IshiSystem.OffDiagIdx 2, p = p0 := by
      rintro ⟨⟨k, j⟩, hjk⟩
      apply Subtype.ext
      fin_cases k <;> fin_cases j <;> simp [p0] at hjk ⊢
    rw [Finset.sum_eq_single p0]
    · simpa [p0] using maximalDegSeq_dim 1 (k := 1) (j := 0) (by decide)
    · intro p _ hp; exact absurd (huniq p) hp
    · intro habs; exact absurd (Finset.mem_univ p0) habs
  change 2 + ∑ p : IshiSystem.OffDiagIdx 2, (maximalDegSeq 1).dim p.1.1 p.1.2 p.2 = 4
  rw [hsum]

/-- Remark 3.2 (`Ω_3`): `maximalDegSeq 2` realizes `7 × 7` symmetric matrices with block sizes
`(4, 2, 1)`, off-diagonal dimensions `(dim V_{10}, dim V_{21}, dim V_{20}) = (2, 2, 4)`, ambient
dimension `11`, and basic relative invariant degrees `(1, 2, 4)`. -/
theorem remark_3_2_omega3 :
    (maximalDegSeq 2).n 0 = 4 ∧
    (maximalDegSeq 2).n 1 = 2 ∧
    (maximalDegSeq 2).n 2 = 1 ∧
    (maximalDegSeq 2).dim 1 0 (by decide) = 2 ∧
    (maximalDegSeq 2).dim 2 1 (by decide) = 2 ∧
    (maximalDegSeq 2).dim 2 0 (by decide) = 4 ∧
    Module.finrank ℝ (maximalDegSeq 2).ambientSpace = 11 ∧
    ((maximalDegSeq 2).basicRelInv 0).totalDegree = 1 ∧
    ((maximalDegSeq 2).basicRelInv 1).totalDegree = 2 ∧
    ((maximalDegSeq 2).basicRelInv 2).totalDegree = 4 := by
  have h10 : (maximalDegSeq 2).dim 1 0 (by decide) = 2 := by
    simpa using maximalDegSeq_dim 2 (k := 1) (j := 0) (by decide)
  have h21 : (maximalDegSeq 2).dim 2 1 (by decide) = 2 := by
    simpa using maximalDegSeq_dim 2 (k := 2) (j := 1) (by decide)
  have h20 : (maximalDegSeq 2).dim 2 0 (by decide) = 4 := by
    simpa using maximalDegSeq_dim 2 (k := 2) (j := 0) (by decide)
  refine ⟨by simpa using maximalDegSeq_n 2 0,
    by simpa using maximalDegSeq_n 2 1,
    by simpa using maximalDegSeq_n 2 2,
    h10, h21, h20, ?_,
    maximalDegSeq_basicRelInv_degrees 2 0,
    maximalDegSeq_basicRelInv_degrees 2 1,
    maximalDegSeq_basicRelInv_degrees 2 2⟩
  rw [(maximalDegSeq 2).finrank_ambientSpace]
  have hsum : ∑ p : IshiSystem.OffDiagIdx 3, (maximalDegSeq 2).dim p.1.1 p.1.2 p.2 = 8 := by
    let p10 : IshiSystem.OffDiagIdx 3 := ⟨(1, 0), by decide⟩
    let p20 : IshiSystem.OffDiagIdx 3 := ⟨(2, 0), by decide⟩
    let p21 : IshiSystem.OffDiagIdx 3 := ⟨(2, 1), by decide⟩
    have huniv : (Finset.univ : Finset (IshiSystem.OffDiagIdx 3)) = {p10, p20, p21} := by
      ext ⟨⟨k, j⟩, hjk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases k <;> fin_cases j <;> simp [p10, p20, p21] at hjk ⊢
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [p10, p20, p21]
    rw [h10, h20, h21]
    rfl
  change 3 + ∑ p : IshiSystem.OffDiagIdx 3, (maximalDegSeq 2).dim p.1.1 p.1.2 p.2 = 11
  rw [hsum]

end Papers.arxiv_2405_09089
