module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, Maksym
   Kolisnyk, Svitlana Khalimova, Oleksandr Sievierinov, "SIGNLINE: Digital signature scheme
   based on linear equations cryptosystem", arXiv:2405.16227, https://arxiv.org/abs/2405.16227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16227.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Grid Equations, Rank Theorems, and the `k = 4, L = 8` System (`arXiv:2405.16227` §3.2 Step 3)

This module formalizes §3.2 Step 3 (`paper.md:199–258`) and §3.4 (`paper.md:344`):

* `card_linearSystem_solutions`: exact solution count `2 ^ ((K - L) * m)` for any full-rank
  `L`-equation binary linear system over `𝔽_{2^m}` (`paper.md:216`; also noting the omitted
  factor `m` in `paper.md:303` for the `τ`-kernel).
* `gridEquationMatrix`: the `4 * k` grid equations (rows, columns, and both wrapped diagonals)
  on a `k × k` array (`paper.md:204–207`).
* `grid_two_k_linearIndependent`: for every `k ≥ 3`, there exist `2 * k` linearly independent
  equations over `𝔽₂` inside `gridEquationMatrix k` (proving `paper.md:344`'s existence
  assertion for `L = 2 k`), whereas `grid2_rank_eq_three` shows `k = 2` has rank `3 < 4`.
* `grid4_rank_eq_nine`: for `k = 4`, the exact `𝔽₂`-rank of all `4 * 4 = 16` equations is `9`
  (confirming `L ≤ 11` in `paper.md:344` and establishing the sharp bound `L ≤ 9`).
* `grid4System8` and `grid4_system8_solution_iff`: the paper's concrete `k = 4, L = 8` linear
  system (`paper.md:228–240`) with dependent index set `I_L` (`paper.md:257`), its invertibility
  over `𝔽₂`, and exact equivalence with all eight closed-form formulas of `paper.md:245–253`.
-/

public section

namespace Papers.arxiv_2405_16227

open scoped Matrix

/-! ### Solution Space Cardinality (`paper.md:216, 303`) -/

/-- Exact bijection between solutions `{ x : I → F // A x = U }` and free-variable assignments
`spec.FreeIdx → F`. -/
noncomputable def linearSystemSolEquiv {I F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) (U : Fin L → F) :
    { x : I → F // linApply spec.eqMatrix x = U } ≃ (spec.FreeIdx → F) where
  toFun s := spec.freePart s.1
  invFun xF :=
    ⟨spec.combine (linApply spec.depMatrix⁻¹ (U + linApply spec.freeMatrix xF)) xF, by
      rw [spec.linApply_eq_iff, spec.depPart_combine, spec.freePart_combine]⟩
  left_inv s := by
    apply Subtype.ext
    dsimp only
    have hdep : spec.depPart s.1 =
        linApply spec.depMatrix⁻¹ (U + linApply spec.freeMatrix (spec.freePart s.1)) :=
      (spec.linApply_eq_iff s.1 U).mp s.2
    rw [← hdep, spec.combine_depPart_freePart]
  right_inv xF := by
    dsimp only
    exact spec.freePart_combine (α := fun _ ↦ F) _ xF

/-- **Solution uncertainty theorem (`paper.md:216`)**:
for any full-rank `L`-equation binary system on `K = |I|` unknowns over `𝔽_{2^m}` (`m ≠ 0`) and
any right-hand side `U`, the number of solutions is `2 ^ ((K - L) * m)`. -/
theorem card_linearSystem_solutions {I : Type*} [Fintype I] [DecidableEq I]
    {L m : ℕ} (hm : m ≠ 0) (spec : LinearSystemSpec I L) (U : Fin L → GaloisField 2 m) :
    Nat.card { x : I → GaloisField 2 m // linApply spec.eqMatrix x = U } =
      2 ^ ((Fintype.card I - L) * m) := by
  rw [Nat.card_congr (linearSystemSolEquiv spec U), Nat.card_fun, GaloisField.card 2 m hm,
    Nat.card_eq_fintype_card, spec.card_freeIdx, ← pow_mul, mul_comm]

/-- Specialization to the homogeneous `τ`-constraint `A 𝒯 = 0`: the exact number of solutions
over `𝔽_{2^m}` is `2 ^ ((K - L) * m)` (strictly exceeding `2 ^ (K - L)` written in
`paper.md:303` whenever `L < K` and `m ≥ 2`). -/
theorem card_tau_kernel_solutions {I : Type*} [Fintype I] [DecidableEq I]
    {L m : ℕ} (hm : m ≠ 0) (spec : LinearSystemSpec I L) :
    Nat.card { x : I → GaloisField 2 m // linApply spec.eqMatrix x = 0 } =
      2 ^ ((Fintype.card I - L) * m) :=
  card_linearSystem_solutions hm spec 0

/-! ### The `4 * k` Grid Equations (`paper.md:204–207`) -/

/-- The `4 * k` binary linear equations on a `k × k` array (`paper.md:204–207`):
rows `0..k-1`, columns `k..2k-1`, wrapped anti-diagonals `2k..3k-1`, and wrapped main diagonals
`3k..4k-1`. -/
def gridEquationMatrix (k : ℕ) : Matrix (Fin (4 * k)) (Fin k × Fin k) (ZMod 2) :=
  Matrix.of fun r p ↦
    if r.val < k then
      if p.1.val = r.val then 1 else 0
    else if r.val < 2 * k then
      if p.2.val = r.val - k then 1 else 0
    else if r.val < 3 * k then
      if p.2.val = (k - (p.1.val + 1) + (r.val - 2 * k + 1)) % k then 1 else 0
    else
      if p.1.val = (k - (r.val - 3 * k + 1) + (p.2.val + 1)) % k then 1 else 0

/-- Row equation entry formula (`U_i`, `paper.md:204`). -/
theorem gridEquationMatrix_row {k : ℕ} (i : Fin k) (p : Fin k × Fin k) :
    gridEquationMatrix k ⟨i.val, by omega⟩ p = if p.1 = i then 1 else 0 := by
  simp [gridEquationMatrix, i.isLt, Fin.ext_iff]

/-- Column equation entry formula (`U_{k + i}`, `paper.md:205`). -/
theorem gridEquationMatrix_col {k : ℕ} (i : Fin k) (p : Fin k × Fin k) :
    gridEquationMatrix k ⟨k + i.val, by omega⟩ p = if p.2 = i then 1 else 0 := by
  have h1 : ¬ (k + i.val < k) := by omega
  have h2 : k + i.val < 2 * k := by omega
  have hsub : k + i.val - k = i.val := by omega
  simp [gridEquationMatrix, h1, h2, hsub, Fin.ext_iff]

/-- Anti-diagonal equation entry formula (`U_{2k + i}`, `paper.md:206`). -/
theorem gridEquationMatrix_antiDiag {k : ℕ} (i : Fin k) (p : Fin k × Fin k) :
    gridEquationMatrix k ⟨2 * k + i.val, by omega⟩ p =
      if p.2.val = (k - (p.1.val + 1) + (i.val + 1)) % k then 1 else 0 := by
  have h1 : ¬ (2 * k + i.val < k) := by omega
  have h2 : ¬ (2 * k + i.val < 2 * k) := by omega
  have h3 : 2 * k + i.val < 3 * k := by omega
  have hsub : 2 * k + i.val - 2 * k = i.val := by omega
  simp [gridEquationMatrix, h1, h2, h3, hsub]

/-- Index injection selecting `2 * k` equations for `k ≥ 3`: all `k` rows, the first `k - 1`
columns, and the first wrapped anti-diagonal (`paper.md:344`). -/
def twoKSelection {k : ℕ} (hk : 3 ≤ k) : Fin (2 * k) → Fin (4 * k) :=
  fun r ↦
    if hr : r.val < k then ⟨r.val, by omega⟩
    else if hr2 : r.val < 2 * k - 1 then ⟨r.val, by omega⟩
    else ⟨2 * k, by omega⟩

/-- **Existence of `L = 2 k` linearly independent equations for all `k ≥ 3` (`paper.md:344`)**:
all `k` row equations, the first `k - 1` column equations, and the first wrapped anti-diagonal
equation are linearly independent over `ZMod 2`. -/
theorem grid_two_k_linearIndependent {k : ℕ} (hk : 3 ≤ k) :
    LinearIndependent (ZMod 2)
      (fun r : Fin (2 * k) ↦ gridEquationMatrix k (twoKSelection hk r)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have heval : ∀ p : Fin k × Fin k,
      g ⟨p.1.val, by omega⟩ +
        (if hcol : p.2.val < k - 1 then g ⟨k + p.2.val, by omega⟩ else 0) +
        (if p.2.val = (k - (p.1.val + 1) + 1) % k then g ⟨2 * k - 1, by omega⟩ else 0) = 0 := by
    intro p
    have hp := congrFun hg p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
    let rRow : Fin (2 * k) := ⟨p.1.val, by omega⟩
    let rDiag : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
    have hsum :
        ∑ r : Fin (2 * k), g r * gridEquationMatrix k (twoKSelection hk r) p =
          g rRow +
            (if hcol : p.2.val < k - 1 then g ⟨k + p.2.val, by omega⟩ else 0) +
            (if p.2.val = (k - (p.1.val + 1) + 1) % k then g rDiag else 0) := by
      have hpart :
          ∑ r : Fin (2 * k), g r * gridEquationMatrix k (twoKSelection hk r) p =
            (∑ i : Fin k, g ⟨i.val, by omega⟩ *
                gridEquationMatrix k (twoKSelection hk ⟨i.val, by omega⟩) p) +
              (∑ j : Fin (k - 1), g ⟨k + j.val, by omega⟩ *
                gridEquationMatrix k (twoKSelection hk ⟨k + j.val, by omega⟩) p) +
              g rDiag * gridEquationMatrix k (twoKSelection hk rDiag) p := by
        let e : Fin k ⊕ Fin (k - 1) ⊕ Unit ≃ Fin (2 * k) :=
          { toFun := fun x ↦ match x with
              | Sum.inl i => ⟨i.val, by omega⟩
              | Sum.inr (Sum.inl j) => ⟨k + j.val, by omega⟩
              | Sum.inr (Sum.inr ()) => rDiag
            invFun := fun r ↦
              if h1 : r.val < k then Sum.inl ⟨r.val, h1⟩
              else if h2 : r.val < 2 * k - 1 then Sum.inr (Sum.inl ⟨r.val - k, by omega⟩)
              else Sum.inr (Sum.inr ())
            left_inv := fun x ↦ by
              rcases x with i | (j | ⟨⟩)
              · simp [i.isLt]
              · have h1 : ¬ (k + j.val < k) := by omega
                have h2 : k + j.val < 2 * k - 1 := by omega
                simp only [h1, h2, ↓reduceDIte]
                congr 2; ext; dsimp; omega
              · have h1 : ¬ (2 * k - 1 < k) := by omega
                simp [rDiag, h1]
            right_inv := fun r ↦ by
              by_cases h1 : r.val < k
              · simp [h1]
              · by_cases h2 : r.val < 2 * k - 1
                · simp only [h1, h2, ↓reduceDIte]
                  ext; dsimp; omega
                · simp only [h1, h2, ↓reduceDIte]
                  ext; dsimp [rDiag]; omega }
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [e, Equiv.coe_fn_mk, Finset.univ_unique, Finset.sum_singleton, add_assoc]
      rw [hpart]
      have hrow :
          ∑ i : Fin k, g ⟨i.val, by omega⟩ *
              gridEquationMatrix k (twoKSelection hk ⟨i.val, by omega⟩) p = g rRow := by
        rw [Finset.sum_eq_single p.1]
        · have hsel : twoKSelection hk ⟨p.1.val, by omega⟩ = ⟨p.1.val, by omega⟩ := by
            simp [twoKSelection, p.1.isLt]
          rw [hsel, gridEquationMatrix_row]
          simp [rRow]
        · intro i _ hne
          have hsel : twoKSelection hk ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
            simp [twoKSelection, i.isLt]
          rw [hsel, gridEquationMatrix_row]
          simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ p.1) hnot
      have hcol :
          ∑ j : Fin (k - 1), g ⟨k + j.val, by omega⟩ *
              gridEquationMatrix k (twoKSelection hk ⟨k + j.val, by omega⟩) p =
            if hcol : p.2.val < k - 1 then g ⟨k + p.2.val, by omega⟩ else 0 := by
        by_cases hc : p.2.val < k - 1
        · rw [dite_eq_left hc, Finset.sum_eq_single ⟨p.2.val, hc⟩]
          · have h1 : ¬ (k + p.2.val < k) := by omega
            have h2 : k + p.2.val < 2 * k - 1 := by omega
            have hsel : twoKSelection hk ⟨k + p.2.val, by omega⟩ = ⟨k + p.2.val, by omega⟩ := by
              simp [twoKSelection, h1, h2]
            rw [hsel, gridEquationMatrix_col p.2 p]
            simp
          · intro j _ hne
            have h1 : ¬ (k + j.val < k) := by omega
            have h2 : k + j.val < 2 * k - 1 := by omega
            have hsel : twoKSelection hk ⟨k + j.val, by omega⟩ = ⟨k + j.val, by omega⟩ := by
              simp [twoKSelection, h1, h2]
            have hne' : p.2 ≠ ⟨j.val, by omega⟩ := by
              intro heq; apply hne; ext; exact (congrArg Fin.val heq).symm
            rw [hsel, gridEquationMatrix_col ⟨j.val, by omega⟩ p]
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [dite_eq_right hc]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hjlt : j.val < k - 1 := j.isLt
          have h1 : ¬ (k + j.val < k) := by omega
          have h2 : k + j.val < 2 * k - 1 := by omega
          have hsel : twoKSelection hk ⟨k + j.val, by omega⟩ = ⟨k + j.val, by omega⟩ := by
            simp [twoKSelection, h1, h2]
          have hne' : p.2 ≠ ⟨j.val, by omega⟩ := by
            intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
          rw [hsel, gridEquationMatrix_col ⟨j.val, by omega⟩ p]
          simp [hne']
      have hdiag :
          g rDiag * gridEquationMatrix k (twoKSelection hk rDiag) p =
            if p.2.val = (k - (p.1.val + 1) + 1) % k then g rDiag else 0 := by
        have h1 : ¬ (2 * k - 1 < k) := by omega
        have hsel : twoKSelection hk rDiag = ⟨2 * k + (⟨0, by omega⟩ : Fin k).val, by omega⟩ := by
          simp [twoKSelection, rDiag, h1]
        rw [hsel, gridEquationMatrix_antiDiag ⟨0, by omega⟩ p]
        split_ifs <;> simp
      rw [hrow, hcol, hdiag]
    exact hsum.symm.trans hp
  -- Step 1: prove the anti-diagonal coefficient `d = g ⟨2 * k - 1, _⟩` is `0`.
  have hd : g ⟨2 * k - 1, by omega⟩ = 0 := by
    have hm0 : (k - (0 + 1) + 1) % k = 0 := by
      have : k - (0 + 1) + 1 = k := by omega
      rw [this, Nat.mod_self]
    have hm1 : (k - (1 + 1) + 1) % k = k - 1 := by
      have : k - (1 + 1) + 1 = k - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h01 := heval (⟨0, by omega⟩, ⟨1, by omega⟩)
    have h11 := heval (⟨1, by omega⟩, ⟨1, by omega⟩)
    have h00 := heval (⟨0, by omega⟩, ⟨0, by omega⟩)
    have h10 := heval (⟨1, by omega⟩, ⟨0, by omega⟩)
    have h1lt : 1 < k - 1 := by omega
    have h0lt : 0 < k - 1 := by omega
    have h1ne0 : (1 : ℕ) ≠ 0 := by omega
    have h1nek : (1 : ℕ) ≠ k - 1 := by omega
    have h0nek : (0 : ℕ) ≠ k - 1 := by omega
    simp only [hm0, hm1, h1lt, h0lt, h1ne0, h1nek, h0nek, ↓reduceDIte, ↓reduceIte, add_zero]
      at h01 h11 h00 h10
    have hr01 : g ⟨0, by omega⟩ = g ⟨1, by omega⟩ := by
      have a := (add_eq_iff_eq_add_zmod2 (g ⟨0, by omega⟩) (g ⟨k + 1, by omega⟩) 0).mp h01
      have b := (add_eq_iff_eq_add_zmod2 (g ⟨1, by omega⟩) (g ⟨k + 1, by omega⟩) 0).mp h11
      simpa using a.trans b.symm
    rw [hr01, h10, zero_add] at h00
    exact h00
  -- Step 2: evaluate on the last column `j = k - 1` to kill every row coefficient `g i`.
  have hrows : ∀ i : Fin k, g ⟨i.val, by omega⟩ = 0 := by
    intro i
    have h := heval (i, ⟨k - 1, by omega⟩)
    have hnot : ¬ (k - 1 < k - 1) := by omega
    simpa [hd, hnot] using h
  -- Step 3: evaluate on row `0` to kill every column coefficient `g (k + j)`.
  have hcols : ∀ j : Fin (k - 1), g ⟨k + j.val, by omega⟩ = 0 := by
    intro j
    have h := heval (⟨0, by omega⟩, ⟨j.val, by omega⟩)
    have hr0 : g ⟨0, by omega⟩ = 0 := hrows ⟨0, by omega⟩
    simpa [hd, hr0, j.isLt] using h
  intro r
  by_cases h1 : r.val < k
  · exact hrows ⟨r.val, h1⟩
  · by_cases h2 : r.val < 2 * k - 1
    · have := hcols ⟨r.val - k, by omega⟩
      have heq : (⟨k + (r.val - k), by omega⟩ : Fin (2 * k)) = r := by ext; dsimp; omega
      rwa [heq] at this
    · have heq : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) = r := by ext; dsimp; omega
      rwa [← heq]

/-! ### Exact `𝔽₂`-Rank for `k = 2` and `k = 4` (`paper.md:344`) -/

private theorem rank_le_of_rows_in_span {m k : ℕ} {β : Type*} [Fintype β]
    (A : Matrix (Fin m) β (ZMod 2)) (sel : Fin k → Fin m)
    (hspan : ∀ r : Fin m, A r ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦ A (sel i))) :
    A.rank ≤ k := by
  classical
  rw [← Matrix.rank_transpose]
  change Module.finrank (ZMod 2) (LinearMap.range Aᵀ.mulVecLin) ≤ k
  have hle : LinearMap.range Aᵀ.mulVecLin ≤
      Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦ A (sel i)) := by
    rintro _ ⟨v, rfl⟩
    have hvec : Aᵀ.mulVecLin v = ∑ r : Fin m, v r • A r := by
      funext c
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hvec]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hspan r)
  calc
    Module.finrank (ZMod 2) (LinearMap.range Aᵀ.mulVecLin)
      ≤ Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦ A (sel i))) :=
        Submodule.finrank_mono hle
    _ ≤ (Set.range fun i : Fin k ↦ A (sel i)).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Fin k) := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
    _ = k := Fintype.card_fin k

private theorem le_rank_of_submatrix_right_inv {m k : ℕ} {β : Type*} [Fintype β]
    (A : Matrix (Fin m) β (ZMod 2))
    (rowSel : Fin k → Fin m) (colSel : Fin k → β) (B : Matrix (Fin k) (Fin k) (ZMod 2))
    (hinv : (A.submatrix rowSel colSel) * B = 1) : k ≤ A.rank := by
  classical
  rw [← Matrix.rank_transpose]
  have hli : LinearIndependent (ZMod 2) (fun i : Fin k ↦ A (rowSel i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : Matrix.vecMul g (A.submatrix rowSel colSel) = 0 := by
      funext j
      have h := congrFun hg (colSel j)
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using h
    have hmul : Matrix.vecMul (Matrix.vecMul g (A.submatrix rowSel colSel)) B = 0 := by
      rw [hvec, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one] at hmul
    intro i; exact congrFun hmul i
  have hsub : Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦ A (rowSel i)) ≤
      LinearMap.range Aᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single (rowSel i) 1, ?_⟩
    funext c
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  calc
    k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦ A (rowSel i))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range Aᵀ.mulVecLin) := Submodule.finrank_mono hsub

/-- Sharpness at `k = 2`: the `𝔽₂`-rank of all `8` grid equations on a `2 × 2` grid is `3 < 4`. -/
theorem grid2_rank_eq_three : (gridEquationMatrix 2).rank = 3 := by
  let A := gridEquationMatrix 2
  let rowSel : Fin 3 → Fin 8 := ![0, 1, 2]
  let colSel : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0)]
  let B : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
    | 2, 1 => 1
    | _, _ => 0
  have hge : 3 ≤ A.rank :=
    le_rank_of_submatrix_right_inv A rowSel colSel B (by decide)
  have hle : A.rank ≤ 3 := by
    refine rank_le_of_rows_in_span A rowSel fun r ↦ ?_
    have hmem : ∀ i : Fin 3, A (rowSel i) ∈
        Submodule.span (ZMod 2) (Set.range fun j : Fin 3 ↦ A (rowSel j)) :=
      fun i ↦ Submodule.subset_span ⟨i, rfl⟩
    fin_cases r
    · exact hmem 0
    · exact hmem 1
    · exact hmem 2
    · change A 3 ∈ _
      have : A 3 = A (rowSel 0) + A (rowSel 1) + A (rowSel 2) := by decide
      rw [this]; exact Submodule.add_mem _ (Submodule.add_mem _ (hmem 0) (hmem 1)) (hmem 2)
    · change A 4 ∈ _
      have : A 4 = A (rowSel 1) + A (rowSel 2) := by decide
      rw [this]; exact Submodule.add_mem _ (hmem 1) (hmem 2)
    · change A 5 ∈ _
      have : A 5 = A (rowSel 0) + A (rowSel 2) := by decide
      rw [this]; exact Submodule.add_mem _ (hmem 0) (hmem 2)
    · change A 6 ∈ _
      have : A 6 = A (rowSel 1) + A (rowSel 2) := by decide
      rw [this]; exact Submodule.add_mem _ (hmem 1) (hmem 2)
    · change A 7 ∈ _
      have : A 7 = A (rowSel 0) + A (rowSel 2) := by decide
      rw [this]; exact Submodule.add_mem _ (hmem 0) (hmem 2)
  exact le_antisymm hle hge

/-- **Exact `𝔽₂`-rank for `k = 4` (`paper.md:344`)**:
all `4 * 4 = 16` grid equations on a `4 × 4` array have exact `𝔽₂`-rank `9` (confirming the paper's
upper bound `L ≤ 11` and establishing the sharp maximum `L ≤ 9`). -/
theorem grid4_rank_eq_nine : (gridEquationMatrix 4).rank = 9 := by
  let A := gridEquationMatrix 4
  let rowSel : Fin 9 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 8, 9]
  let colSel : Fin 9 → Fin 4 × Fin 4 :=
    ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)]
  let B : Matrix (Fin 9) (Fin 9) (ZMod 2) := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 7 => 1
    | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 7 => 1 | 1, 8 => 1
    | 2, 1 => 1 | 2, 5 => 1 | 2, 6 => 1 | 2, 8 => 1
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 1 | 3, 6 => 1
    | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 1 | 4, 7 => 1
    | 5, 2 => 1 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => 1 | 5, 7 => 1 | 5, 8 => 1
    | 6, 1 => 1 | 6, 5 => 1 | 6, 8 => 1
    | 7, 2 => 1
    | 8, 3 => 1
    | _, _ => 0
  have hge : 9 ≤ A.rank :=
    le_rank_of_submatrix_right_inv A rowSel colSel B (by decide)
  have hle : A.rank ≤ 9 := by
    refine rank_le_of_rows_in_span A rowSel fun r ↦ ?_
    have hmem : ∀ i : Fin 9, A (rowSel i) ∈
        Submodule.span (ZMod 2) (Set.range fun j : Fin 9 ↦ A (rowSel j)) :=
      fun i ↦ Submodule.subset_span ⟨i, rfl⟩
    fin_cases r
    · exact hmem 0
    · exact hmem 1
    · exact hmem 2
    · exact hmem 3
    · exact hmem 4
    · exact hmem 5
    · exact hmem 6
    · change A 7 ∈ _
      have : A 7 = A (rowSel 0) + A (rowSel 1) + A (rowSel 2) + A (rowSel 3) +
          A (rowSel 4) + A (rowSel 5) + A (rowSel 6) := by decide
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (hmem 0) (hmem 1)) (hmem 2)) (hmem 3)) (hmem 4)) (hmem 5)) (hmem 6)
    · exact hmem 7
    · exact hmem 8
    · change A 10 ∈ _
      have : A 10 = A (rowSel 1) + A (rowSel 3) + A (rowSel 4) + A (rowSel 6) +
          A (rowSel 7) := by decide
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (hmem 1) (hmem 3)) (hmem 4)) (hmem 6)) (hmem 7)
    · change A 11 ∈ _
      have : A 11 = A (rowSel 0) + A (rowSel 2) + A (rowSel 4) + A (rowSel 6) +
          A (rowSel 8) := by decide
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (hmem 0) (hmem 2)) (hmem 4)) (hmem 6)) (hmem 8)
    · change A 12 ∈ _
      have : A 12 = A (rowSel 2) + A (rowSel 3) + A (rowSel 4) + A (rowSel 5) +
          A (rowSel 8) := by decide
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (hmem 2) (hmem 3)) (hmem 4)) (hmem 5)) (hmem 8)
    · change A 13 ∈ _
      have : A 13 = A (rowSel 1) + A (rowSel 2) + A (rowSel 4) + A (rowSel 5) +
          A (rowSel 7) := by decide
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (hmem 1) (hmem 2)) (hmem 4)) (hmem 5)) (hmem 7)
    · change A 14 ∈ _
      have : A 14 = A (rowSel 1) + A (rowSel 2) + A (rowSel 5) + A (rowSel 6) +
          A (rowSel 8) := by decide
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (hmem 1) (hmem 2)) (hmem 5)) (hmem 6)) (hmem 8)
    · change A 15 ∈ _
      have : A 15 = A (rowSel 0) + A (rowSel 1) + A (rowSel 5) + A (rowSel 6) +
          A (rowSel 7) := by decide
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (hmem 0) (hmem 1)) (hmem 5)) (hmem 6)) (hmem 7)
  exact le_antisymm hle hge

/-! ### The Paper's Concrete `k = 4, L = 8` System (`paper.md:228–257`) -/

/-- The eight selected equations `U_L = {U₁, U₂, U₃, U₅, U₉, U₁₀, U₁₁, U₁₂}` on the `4 × 4` grid
(`paper.md:228–240`, with `U₁, U₂, U₃` columns `0, 1, 2` and `U₅` row `0` as written verbatim in
`paper.md:231–238`). -/
def grid4Eq8Matrix : Matrix (Fin 8) (Fin 4 × Fin 4) (ZMod 2) :=
  Matrix.of fun l p ↦
    match l.val with
    | 0 => if p.2 = 0 then 1 else 0 -- U₁: x₁₁ + x₂₁ + x₃₁ + x₄₁
    | 1 => if p.2 = 1 then 1 else 0 -- U₂: x₁₂ + x₂₂ + x₃₂ + x₄₂
    | 2 => if p.2 = 2 then 1 else 0 -- U₃: x₁₃ + x₂₃ + x₃₃ + x₄₃
    | 3 => if p.1 = 0 then 1 else 0 -- U₅: x₁₁ + x₁₂ + x₁₃ + x₁₄
    | 4 => gridEquationMatrix 4 8 p  -- U₉: x₁₁ + x₂₄ + x₃₃ + x₄₂
    | 5 => gridEquationMatrix 4 9 p  -- U₁₀: x₁₂ + x₂₁ + x₃₄ + x₄₃
    | 6 => gridEquationMatrix 4 10 p -- U₁₁: x₁₃ + x₂₂ + x₃₁ + x₄₄
    | 7 => gridEquationMatrix 4 11 p -- U₁₂: x₁₄ + x₂₃ + x₃₂ + x₄₁
    | _ => 0

/-- The eight dependent indices `I_L = {(1,1), (1,2), (1,3), (1,4), (2,1), (2,2), (2,3), (3,1)}`
(0-indexed, `paper.md:257`). -/
def grid4DepIdx8 : Fin 8 ↪ Fin 4 × Fin 4 :=
  ⟨![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)], by decide⟩

/-- Explicit `8 × 8` inverse matrix of the dependent block over `ZMod 2`, read directly from the
coefficients of `(U₁, U₂, U₃, U₅, U₉, U₁₀, U₁₁, U₁₂)` in `paper.md:245–253`. -/
def grid4Dep8Inv : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 4 => 1 -- U₉
    | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 7 => 1 -- U₃ + U₅ + U₉ + U₁₂
    | 2, 0 => 1 | 2, 1 => 1 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 1 -- U₁ + U₂ + U₉ + U₁₀ + U₁₁
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 4 => 1 | 3, 5 => 1 | 3, 6 => 1 | 3, 7 => 1
    | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 1 | 4, 5 => 1 | 4, 7 => 1 -- U₃ + U₅ + U₉ + U₁₀ + U₁₂
    | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => 1 | 5, 4 => 1 | 5, 7 => 1 -- U₂ + U₃ + U₅ + U₉ + U₁₂
    | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1 | 6, 4 => 1 | 6, 5 => 1 | 6, 6 => 1
    | 7, 0 => 1 | 7, 2 => 1 | 7, 3 => 1 | 7, 5 => 1 | 7, 7 => 1 -- U₁ + U₃ + U₅ + U₁₀ + U₁₂
    | _, _ => 0

/-- The `8 × 8` dependent block of `grid4Eq8Matrix` is invertible over `ZMod 2`, with inverse
`grid4Dep8Inv`. -/
theorem grid4Dep8_mul_inv :
    (grid4Eq8Matrix.submatrix id grid4DepIdx8) * grid4Dep8Inv = 1 := by
  decide

/-- The paper's concrete `k = 4, L = 8` linear system (`paper.md:228–257`) as a valid
`LinearSystemSpec (Fin 4 × Fin 4) 8`. -/
def grid4System8 : LinearSystemSpec (Fin 4 × Fin 4) 8 where
  eqMatrix := grid4Eq8Matrix
  depIdx := grid4DepIdx8
  depMatrix_isUnit := by
    have hdet := congrArg Matrix.det grid4Dep8_mul_inv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact IsUnit.of_mul_eq_one _ hdet

private theorem zmod2_two_zsmul {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] (x : F) :
    (2 : ℤ) • x = 0 := by
  rw [two_zsmul, add_self_zmod2]

private theorem zmod2_four_zsmul {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] (x : F) :
    (4 : ℤ) • x = 0 := by
  rw [show (4 : ℤ) = 2 + 2 from rfl, add_zsmul, zmod2_two_zsmul, add_zero]

/-- **Verification of all eight explicit closed-form solution formulas (`paper.md:231–253`)**:
over any `ZMod 2`-module `F` (in particular `𝔽_{2^m}`), the eight linear equations of
`paper.md:231–238` hold if and only if all eight explicit expressions of `paper.md:245–253` hold. -/
theorem grid4_system8_solution_iff {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (x : Fin 4 × Fin 4 → F) (U : Fin 8 → F) :
    linApply grid4System8.eqMatrix x = U ↔
      (x (0, 0) = U 4 + x (1, 3) + x (2, 2) + x (3, 1)) ∧
      (x (0, 1) = (U 2 + U 3 + U 4 + U 7) + x (1, 3) + x (2, 1) + x (3, 0) + x (3, 1) + x (3, 2)) ∧
      (x (0, 2) = (U 0 + U 1 + U 4 + U 5 + U 6) + x (1, 3) + x (2, 1) + x (2, 2) + x (2, 3) +
        x (3, 0) + x (3, 2) + x (3, 3)) ∧
      (x (0, 3) = (U 0 + U 1 + U 2 + U 4 + U 5 + U 6 + U 7) + x (1, 3) + x (2, 3) + x (3, 3)) ∧
      (x (1, 0) = (U 2 + U 3 + U 4 + U 5 + U 7) + x (1, 3) + x (2, 1) + x (2, 3) + x (3, 0) +
        x (3, 1)) ∧
      (x (1, 1) = (U 1 + U 2 + U 3 + U 4 + U 7) + x (1, 3) + x (3, 0) + x (3, 2)) ∧
      (x (1, 2) = (U 0 + U 1 + U 2 + U 4 + U 5 + U 6) + x (1, 3) + x (2, 1) + x (2, 3) + x (3, 0) +
        x (3, 3)) ∧
      (x (2, 0) = (U 0 + U 2 + U 3 + U 5 + U 7) + x (2, 1) + x (2, 2) + x (2, 3)) := by
  have heq_iff :
      linApply grid4System8.eqMatrix x = U ↔
        (x (0, 0) + x (1, 0) + x (2, 0) + x (3, 0) = U 0) ∧
        (x (0, 1) + x (1, 1) + x (2, 1) + x (3, 1) = U 1) ∧
        (x (0, 2) + x (1, 2) + x (2, 2) + x (3, 2) = U 2) ∧
        (x (0, 0) + x (0, 1) + x (0, 2) + x (0, 3) = U 3) ∧
        (x (0, 0) + x (1, 3) + x (2, 2) + x (3, 1) = U 4) ∧
        (x (0, 1) + x (1, 0) + x (2, 3) + x (3, 2) = U 5) ∧
        (x (0, 2) + x (1, 1) + x (2, 0) + x (3, 3) = U 6) ∧
        (x (0, 3) + x (1, 2) + x (2, 1) + x (3, 0) = U 7) := by
    have hrow : ∀ l : Fin 8,
        linApply grid4System8.eqMatrix x l =
          match l.val with
          | 0 => x (0, 0) + x (1, 0) + x (2, 0) + x (3, 0)
          | 1 => x (0, 1) + x (1, 1) + x (2, 1) + x (3, 1)
          | 2 => x (0, 2) + x (1, 2) + x (2, 2) + x (3, 2)
          | 3 => x (0, 0) + x (0, 1) + x (0, 2) + x (0, 3)
          | 4 => x (0, 0) + x (1, 3) + x (2, 2) + x (3, 1)
          | 5 => x (0, 1) + x (1, 0) + x (2, 3) + x (3, 2)
          | 6 => x (0, 2) + x (1, 1) + x (2, 0) + x (3, 3)
          | _ => x (0, 3) + x (1, 2) + x (2, 1) + x (3, 0) := by
      intro l
      fin_cases l <;>
        simp [linApply_apply, grid4System8, grid4Eq8Matrix, gridEquationMatrix,
          Fintype.sum_prod_type, Fin.sum_univ_four, add_assoc]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hrow 0] using congrFun h 0
      · simpa [hrow 1] using congrFun h 1
      · simpa [hrow 2] using congrFun h 2
      · simpa [hrow 3] using congrFun h 3
      · simpa [hrow 4] using congrFun h 4
      · simpa [hrow 5] using congrFun h 5
      · simpa [hrow 6] using congrFun h 6
      · simpa [hrow 7] using congrFun h 7
    · rintro ⟨h0, h1, h2e, h3, h4, h5, h6, h7⟩
      funext l
      fin_cases l <;> rw [hrow]
      · exact h0
      · exact h1
      · exact h2e
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
  rw [heq_iff]
  constructor
  · rintro ⟨h0, h1, h2e, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h4]; abel_nf; simp only [zmod2_two_zsmul, add_zero]
    · rw [← h2e, ← h3, ← h4, ← h7]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
    · rw [← h0, ← h1, ← h4, ← h5, ← h6]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
    · rw [← h0, ← h1, ← h2e, ← h4, ← h5, ← h6, ← h7]
      abel_nf; simp only [zmod2_two_zsmul, zero_add]
    · rw [← h2e, ← h3, ← h4, ← h5, ← h7]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
    · rw [← h1, ← h2e, ← h3, ← h4, ← h7]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
    · rw [← h0, ← h1, ← h2e, ← h4, ← h5, ← h6]
      abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
    · rw [← h0, ← h2e, ← h3, ← h5, ← h7]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
  · rintro ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e0, e4, e7]; abel_nf; simp only [zmod2_two_zsmul, zero_add]
    · rw [e1, e5]; abel_nf; simp only [zmod2_two_zsmul, zero_add]
    · rw [e2, e6]; abel_nf; simp only [zmod2_two_zsmul, zero_add]
    · rw [e0, e1, e2, e3]; abel_nf
      simp only [zmod2_two_zsmul, zmod2_four_zsmul, add_zero, zero_add]
    · rw [e0]; abel_nf; simp only [zmod2_two_zsmul, add_zero]
    · rw [e1, e4]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
    · rw [e2, e5, e7]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]
    · rw [e3, e6]; abel_nf; simp only [zmod2_two_zsmul, add_zero, zero_add]

end Papers.arxiv_2405_16227
