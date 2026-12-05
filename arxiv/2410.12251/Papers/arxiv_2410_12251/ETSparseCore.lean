module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.AlgebraHelpers
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# NP-hardness of non-homogeneous $\mathrm{ETsparse}$ (Theorem 1(1))

This module formalizes the non-homogeneous reduction of Baraskar–Dewan–Saha–Sinha
(`ETSparse_NPhard.tex` §3.1–3.3, §3.5.1–3.5.2 and `Appendix.tex` §A.1), proving **Theorem 1(1)**
(`theorem_etSparse_npHard_nonHomog`) over **every field `F`** (characteristic `0`, odd prime `p`,
and characteristic `2`), including arbitrary affine translations `f(A z + b)`:

- **Variable layout & polynomials**: `etIdxX0`, `etIdxY`, `etIdxX`, `etAffQ`, `etAffR`, `etAffPoly`,
  and constructive sparse representation `etAffSparsePoly`.
- **Structural observations**: degree separation (`etAff_degreeSeparated`), total degree
  (`etAffPoly_totalDegree`), sparsity and support (`etAffPoly_sparsity_ne_two`,
  `etAffPoly_sparsity_charTwo`).
- **Forward direction**: `etAff_fwd_sparsity_le` (Propositions 3.1 / 3.5).
- **Reverse direction (with translations)**: `etAff_x0_fixed_or_large_sparsity` (Lemma A.1),
  `etAff_varDegreeSeparated` (Lemma A.2), `etAff_qi_sparsity_analysis` (Lemmas 3.2, 3.6, A.3, A.4),
  `etAff_qi_eq_of_le_s` (Lemma 3.3), and `etAff_bwd_satisfiable` (Propositions 3.2 / 3.6).
- **Headline theorem**: `theorem_etSparse_npHard_nonHomog` (`PolyTimeReducible` from `ThreeSAT`
  and `NPHard` for `ETsparseSet F Int.cast`, plus `theorem_etSparse_npHard_nonHomog_direct` for
  direct ring encodings) and an unconditional non-degenerate witness.
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

/-! ### Variable indexing for non-homogeneous $\mathrm{ETsparse}$ -/

section VarIndexing

/-- Index of the auxiliary variable $x_0$ in `Fin (2 * n + 1)`. -/
@[expose] def etIdxX0 (n : ℕ) : Fin (2 * n + 1) := ⟨0, by omega⟩

/-- Index of $y_i$ (`0 ≤ i < n`) in `Fin (2 * n + 1)` (placed before $x_i$ so `(y_i ± x_i)^d`
has strictly increasing variable indices). -/
@[expose] def etIdxY (n : ℕ) (i : Fin n) : Fin (2 * n + 1) := ⟨2 * i.1 + 1, by omega⟩

/-- Index of $x_i$ (`0 ≤ i < n`) in `Fin (2 * n + 1)`. -/
@[expose] def etIdxX (n : ℕ) (i : Fin n) : Fin (2 * n + 1) := ⟨2 * i.1 + 2, by omega⟩

theorem etIdxX0_val (n : ℕ) : (etIdxX0 n).1 = 0 := rfl

theorem etIdxY_val (n : ℕ) (i : Fin n) : (etIdxY n i).1 = 2 * i.1 + 1 := rfl

theorem etIdxX_val (n : ℕ) (i : Fin n) : (etIdxX n i).1 = 2 * i.1 + 2 := rfl

theorem etIdxX0_ne_etIdxY (n : ℕ) (i : Fin n) : etIdxX0 n ≠ etIdxY n i := by
  intro h; have := congrArg Fin.val h; dsimp only [etIdxX0, etIdxY] at this; omega

theorem etIdxX0_ne_etIdxX (n : ℕ) (i : Fin n) : etIdxX0 n ≠ etIdxX n i := by
  intro h; have := congrArg Fin.val h; dsimp only [etIdxX0, etIdxX] at this; omega

theorem etIdxY_ne_etIdxX (n : ℕ) (i j : Fin n) : etIdxY n i ≠ etIdxX n j := by
  intro h; have := congrArg Fin.val h; dsimp only [etIdxY, etIdxX] at this; omega

theorem etIdxY_injective (n : ℕ) : Function.Injective (etIdxY n) := by
  intro i j h
  have := congrArg Fin.val h; dsimp only [etIdxY] at this
  exact Fin.ext (by omega)

theorem etIdxX_injective (n : ℕ) : Function.Injective (etIdxX n) := by
  intro i j h
  have := congrArg Fin.val h; dsimp only [etIdxX] at this
  exact Fin.ext (by omega)

theorem etVarCases {n : ℕ} (v : Fin (2 * n + 1)) :
    v = etIdxX0 n ∨ (∃ i : Fin n, v = etIdxY n i) ∨ (∃ i : Fin n, v = etIdxX n i) := by
  rcases v with ⟨k, hk⟩
  by_cases h0 : k = 0
  · subst h0; left; rfl
  · by_cases hodd : k % 2 = 1
    · right; left; exact ⟨⟨(k - 1) / 2, by omega⟩, Fin.ext (by dsimp only [etIdxY]; omega)⟩
    · right; right; exact ⟨⟨(k - 2) / 2, by omega⟩, Fin.ext (by dsimp only [etIdxX]; omega)⟩

end VarIndexing

/-! ### Polynomial definitions (`Appendix.tex` §A.1, Equations (28) and (30)) -/

section PolyDefs

variable {R : Type*} [CommRing R]

/-- The clause literal linear form $y_j + (-1)^{a} x_j$ (when `isChar2 = false`) or
$y_j + a x_j$ (when `isChar2 = true`). -/
noncomputable def etLitForm (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    MvPolynomial (Fin (2 * n + 1)) R :=
  if isChar2 then
    X (etIdxY n j) + (if a then (1 : MvPolynomial (Fin (2 * n + 1)) R) else 0) * X (etIdxX n j)
  else
    X (etIdxY n j) + (if a then (-1 : MvPolynomial (Fin (2 * n + 1)) R) else 1) * X (etIdxX n j)

/-- First variable gadget summand $Q_{i,1}(\mathbf{z}) = x_0^{(3i+1)(d_2+1)} x_i^{d_2}$. -/
noncomputable def etAffQ1 (n d₂ : ℕ) (i : Fin n) : MvPolynomial (Fin (2 * n + 1)) R :=
  X (etIdxX0 n) ^ ((3 * i.1 + 1) * (d₂ + 1)) * X (etIdxX n i) ^ d₂

/-- Second variable gadget summand $Q_{i,2}(\mathbf{z}) = x_0^{(3i+2)(d_2+1)} (y_i + x_i)^{d_3}$. -/
noncomputable def etAffQ2 (n d₂ d₃ : ℕ) (i : Fin n) : MvPolynomial (Fin (2 * n + 1)) R :=
  X (etIdxX0 n) ^ ((3 * i.1 + 2) * (d₂ + 1)) * (X (etIdxY n i) + X (etIdxX n i)) ^ d₃

/-- Third variable gadget summand $Q_{i,3}(\mathbf{z})$:
$x_0^{(3i+3)(d_2+1)} (y_i - x_i)^{d_3}$ when `isChar2 = false`, and
$x_0^{(3i+3)(d_2+1)} y_i^{d_3}$ when `isChar2 = true`. -/
noncomputable def etAffQ3 (isChar2 : Bool) (n d₂ d₃ : ℕ) (i : Fin n) :
    MvPolynomial (Fin (2 * n + 1)) R :=
  X (etIdxX0 n) ^ ((3 * i.1 + 3) * (d₂ + 1)) *
    (if isChar2 then X (etIdxY n i) else X (etIdxY n i) - X (etIdxX n i)) ^ d₃

/-- Variable gadget $Q_i(\mathbf{z}) = Q_{i,1}(\mathbf{z}) + Q_{i,2}(\mathbf{z}) +
Q_{i,3}(\mathbf{z})$. -/
noncomputable def etAffQ (isChar2 : Bool) (n d₂ d₃ : ℕ) (i : Fin n) :
    MvPolynomial (Fin (2 * n + 1)) R :=
  etAffQ1 n d₂ i + etAffQ2 n d₂ d₃ i + etAffQ3 isChar2 n d₂ d₃ i

/-- Clause gadget $R_k(\mathbf{z}) = x_0^{(k+1)(3 d_4 + 1)} \prod_{j \in C_k} L_{k,j}^{d_4}$ for a
well-formed clause `c` at 0-based index `k`. -/
noncomputable def etAffR (isChar2 : Bool) (n d₄ : ℕ) (k : ℕ) (c : Norm3Clause)
    (hc : c.WellFormed n) : MvPolynomial (Fin (2 * n + 1)) R :=
  X (etIdxX0 n) ^ ((k + 1) * (3 * d₄ + 1)) *
    (etLitForm isChar2 n ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ c.l1.2 ^ d₄ *
     etLitForm isChar2 n ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ c.l2.2 ^ d₄ *
     etLitForm isChar2 n ⟨c.l3.1, hc.2.2⟩ c.l3.2 ^ d₄)

/-- Full non-homogeneous affine-hard polynomial $f(\mathbf{z}) = x_0^{d_1} + \sum_{i} Q_i +
\sum_{k} R_k$ (`Appendix.tex` §A.1, Eq. (28) / (30)). -/
noncomputable def etAffPoly (isChar2 : Bool) (d₁ d₂ d₃ d₄ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    MvPolynomial (Fin (2 * ψ.numVars + 1)) R :=
  X (etIdxX0 ψ.numVars) ^ d₁ +
    (∑ i : Fin ψ.numVars, etAffQ isChar2 ψ.numVars d₂ d₃ i) +
    (∑ k : Fin ψ.clauses.length,
      etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))

/-- Target sparsity threshold $s_0 = 1 + n(d_3 + 3) + m(d_4 + 1)^2$. -/
@[expose] def etTargetS (n m d₃ d₄ : ℕ) : ℕ :=
  1 + n * (d₃ + 3) + m * (d₄ + 1) ^ 2

theorem etTargetS_eq (n m d₃ d₄ : ℕ) :
    etTargetS n m d₃ d₄ = 1 + n * (d₃ + 3) + m * (d₄ + 1) ^ 2 := rfl

theorem etLitForm_eq (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    etLitForm (R := R) isChar2 n j a =
      if isChar2 then
        X (etIdxY n j) + (if a then (1 : MvPolynomial (Fin (2 * n + 1)) R) else 0) * X (etIdxX n j)
      else
        X (etIdxY n j) +
          (if a then (-1 : MvPolynomial (Fin (2 * n + 1)) R) else 1) * X (etIdxX n j) := by rfl

theorem etAffQ1_eq (n d₂ : ℕ) (i : Fin n) :
    etAffQ1 (R := R) n d₂ i =
      X (etIdxX0 n) ^ ((3 * i.1 + 1) * (d₂ + 1)) * X (etIdxX n i) ^ d₂ := by rfl

theorem etAffQ2_eq (n d₂ d₃ : ℕ) (i : Fin n) :
    etAffQ2 (R := R) n d₂ d₃ i =
      X (etIdxX0 n) ^ ((3 * i.1 + 2) * (d₂ + 1)) * (X (etIdxY n i) + X (etIdxX n i)) ^ d₃ := by rfl

theorem etAffQ3_eq (isChar2 : Bool) (n d₂ d₃ : ℕ) (i : Fin n) :
    etAffQ3 (R := R) isChar2 n d₂ d₃ i =
      X (etIdxX0 n) ^ ((3 * i.1 + 3) * (d₂ + 1)) *
        (if isChar2 then X (etIdxY n i) else X (etIdxY n i) - X (etIdxX n i)) ^ d₃ := by rfl

theorem etAffQ_eq (isChar2 : Bool) (n d₂ d₃ : ℕ) (i : Fin n) :
    etAffQ (R := R) isChar2 n d₂ d₃ i =
      etAffQ1 n d₂ i + etAffQ2 n d₂ d₃ i + etAffQ3 isChar2 n d₂ d₃ i := by rfl

theorem etAffR_eq (isChar2 : Bool) (n d₄ : ℕ) (k : ℕ) (c : Norm3Clause) (hc : c.WellFormed n) :
    etAffR (R := R) isChar2 n d₄ k c hc =
      X (etIdxX0 n) ^ ((k + 1) * (3 * d₄ + 1)) *
        (etLitForm isChar2 n ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ c.l1.2 ^ d₄ *
         etLitForm isChar2 n ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ c.l2.2 ^ d₄ *
         etLitForm isChar2 n ⟨c.l3.1, hc.2.2⟩ c.l3.2 ^ d₄) := by rfl

theorem etAffPoly_eq (isChar2 : Bool) (d₁ d₂ d₃ d₄ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    etAffPoly (R := R) isChar2 d₁ d₂ d₃ d₄ ψ hψ =
      X (etIdxX0 ψ.numVars) ^ d₁ +
        (∑ i : Fin ψ.numVars, etAffQ isChar2 ψ.numVars d₂ d₃ i) +
        (∑ k : Fin ψ.clauses.length,
          etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2))) := by
            rfl

end PolyDefs

/-! ### Pairwise distinctness of transformed variables -/

section TriangularDistinct

/-- For invertible `A` and any `v₀, v, w` where `A(x₀) ∈ span{X v₀}`,
`A(xᵢ) ∈ span{X (v i)}`, and `A(yᵢ) ∈ span{X (w i), X (v i)}`, all `2n + 1` variables
`v₀, v i, w i` are pairwise distinct. -/
theorem pairwise_distinct_of_linearSubst_triangular {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F} (hA : IsUnit A.det)
    {v₀ : Fin (2 * n + 1)} {v w : Fin n → Fin (2 * n + 1)}
    (hx0 : linearSubst A (X (etIdxX0 n)) ∈ Submodule.span F {X v₀})
    (hx : ∀ i : Fin n, linearSubst A (X (etIdxX n i)) ∈ Submodule.span F {X (v i)})
    (hy : ∀ i : Fin n, linearSubst A (X (etIdxY n i)) ∈ Submodule.span F {X (w i), X (v i)}) :
    (∀ i, v₀ ≠ v i) ∧ (∀ i, v₀ ≠ w i) ∧ (∀ i j, v i ≠ w j) ∧
    Function.Injective v ∧ Function.Injective w := by
  classical
  let g : Fin (2 * n + 1) → Fin (2 * n + 1) := fun idx =>
    if h0 : idx.1 = 0 then v₀
    else if h1 : idx.1 % 2 = 1 then w ⟨(idx.1 - 1) / 2, by omega⟩
    else v ⟨(idx.1 - 2) / 2, by omega⟩
  have hg_x0 : g (etIdxX0 n) = v₀ := by simp [g, etIdxX0]
  have hg_y : ∀ i : Fin n, g (etIdxY n i) = w i := by
    intro i
    have h1 : (etIdxY n i).1 ≠ 0 := by dsimp only [etIdxY]; omega
    have h2 : (etIdxY n i).1 % 2 = 1 := by dsimp only [etIdxY]; omega
    simp only [g, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only [etIdxY]; omega
  have hg_x : ∀ i : Fin n, g (etIdxX n i) = v i := by
    intro i
    have h1 : (etIdxX n i).1 ≠ 0 := by dsimp only [etIdxX]; omega
    have h2 : ¬ (etIdxX n i).1 % 2 = 1 := by dsimp only [etIdxX]; omega
    simp only [g, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only [etIdxX]; omega
  have hginj : Function.Injective g := injective_of_linearSubst_span hA g fun idx => by
    rcases etVarCases idx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine Submodule.span_mono ?_ hx0
      rw [Set.singleton_subset_iff]
      exact ⟨etIdxX0 n, congrArg X hg_x0⟩
    · refine Submodule.span_mono ?_ (hy i)
      intro p hp
      rcases hp with rfl | rfl
      · exact ⟨etIdxY n i, congrArg X (hg_y i)⟩
      · exact ⟨etIdxX n i, congrArg X (hg_x i)⟩
    · refine Submodule.span_mono ?_ (hx i)
      rw [Set.singleton_subset_iff]
      exact ⟨etIdxX n i, congrArg X (hg_x i)⟩
  refine ⟨fun i h => ?_, fun i h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · exact etIdxX0_ne_etIdxX n i (hginj (by rw [hg_x0, hg_x, h]))
  · exact etIdxX0_ne_etIdxY n i (hginj (by rw [hg_x0, hg_y, h]))
  · exact etIdxY_ne_etIdxX n j i (hginj (by rw [hg_y, hg_x, h]))
  · exact etIdxX_injective n (hginj (by rw [hg_x, hg_x, h]))
  · exact etIdxY_injective n (hginj (by rw [hg_y, hg_y, h]))

end TriangularDistinct

/-! ### Degree separation, forward direction, and reverse direction (`Appendix.tex` §A.1) -/

section AffineReductionAnalysis

variable {F : Type*} [Field F]

/-- **Lemma A.2 (`Appendix.tex:76-90`, `Lemma: degree separation affine case`)**: when
`affineSubst A b (X x₀) = C c₀ * X v₀` (`c₀ ≠ 0`) and `d₂ ≥ 2 d₃`, `d₃ ≥ m(d₄+1)^2 + 1`,
`d₁ ≥ 6 n (d₂ + 1) + 2 d₃ + 2`, all summands $x_0^{d_1}$, $Q_{i,1}$, $Q_{i,2}$, $Q_{i,3}$, and
$R_k$ after `affineSubst A b` are pairwise degree-separated with respect to `v₀`, hence their
sparsities add up exactly. -/
theorem etAff_sparsity_sum_of_x0_fixed {isChar2 : Bool} {d₁ d₂ d₃ d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hn : 1 ≤ ψ.numVars)
    (hd1 : 6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁)
    (hd2 : 2 * d₃ ≤ d₂)
    (hd3 : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃)
    {A : Matrix (Fin (2 * ψ.numVars + 1)) (Fin (2 * ψ.numVars + 1)) F}
    {b : Fin (2 * ψ.numVars + 1) → F}
    {v₀ : Fin (2 * ψ.numVars + 1)} {c₀ : F} (hc₀ : c₀ ≠ 0)
    (hx0 : affineSubst A b (X (etIdxX0 ψ.numVars)) = C c₀ * X v₀) :
    polySparsity (affineSubst A b (etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ hψ)) =
      1 +
      (∑ i : Fin ψ.numVars,
        (polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
         polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
         polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)))) +
      (∑ k : Fin ψ.clauses.length,
        polySparsity (affineSubst A b
          (etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
            (hψ _ (List.getElem_mem k.2))))) := by
  have hlit_deg : ∀ (j : Fin ψ.numVars) (a : Bool),
      (etLitForm (R := F) isChar2 ψ.numVars j a).totalDegree ≤ 1 := by
    intro j a
    unfold etLitForm
    split_ifs
    · refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one _) (by rw [one_mul]; exact totalDegree_X_le_one _))
    · simp only [zero_mul, add_zero]; exact totalDegree_X_le_one _
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ?_)
      rw [neg_one_mul, MvPolynomial.totalDegree_neg]
      exact totalDegree_X_le_one _
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ?_)
      rw [one_mul]
      exact totalDegree_X_le_one _
  have hq1_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 1) →₀ ℕ),
      mon ∈ (affineSubst A b (etAffQ1 ψ.numVars d₂ i)).support →
      (3 * i.1 + 1) * (d₂ + 1) ≤ mon v₀ ∧ mon v₀ ≤ (3 * i.1 + 1) * (d₂ + 1) + d₂ := by
    intro i mon hmon
    rw [etAffQ1, map_mul, map_pow, hx0] at hmon
    have hb := mem_support_X_pow_mul_varDeg_bounds v₀ c₀ ((3 * i.1 + 1) * (d₂ + 1))
      (affineSubst A b (X (etIdxX ψ.numVars i) ^ d₂)) hmon
    have htd : (affineSubst A b (X (etIdxX ψ.numVars i) ^ d₂)).totalDegree ≤ d₂ := by
      refine (totalDegree_affineSubst_le A b _).trans ?_
      have h1 := MvPolynomial.totalDegree_pow (X (etIdxX ψ.numVars i) :
        MvPolynomial (Fin (2 * ψ.numVars + 1)) F) d₂
      have h2 := totalDegree_X_le_one (R := F) (etIdxX ψ.numVars i)
      nlinarith
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  have hq2_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 1) →₀ ℕ),
      mon ∈ (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)).support →
      (3 * i.1 + 2) * (d₂ + 1) ≤ mon v₀ ∧ mon v₀ ≤ (3 * i.1 + 2) * (d₂ + 1) + d₃ := by
    intro i mon hmon
    rw [etAffQ2, map_mul, map_pow, hx0] at hmon
    have hb := mem_support_X_pow_mul_varDeg_bounds v₀ c₀ ((3 * i.1 + 2) * (d₂ + 1))
      (affineSubst A b ((X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i)) ^ d₃)) hmon
    have htd : (affineSubst A b
        ((X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i)) ^ d₃)).totalDegree ≤ d₃ := by
      refine (totalDegree_affineSubst_le A b _).trans ?_
      have h0 := MvPolynomial.totalDegree_pow
        (X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F) d₃
      have h1 : (X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      nlinarith
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  have hq3_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 1) →₀ ℕ),
      mon ∈ (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)).support →
      (3 * i.1 + 3) * (d₂ + 1) ≤ mon v₀ ∧ mon v₀ ≤ (3 * i.1 + 3) * (d₂ + 1) + d₃ := by
    intro i mon hmon
    rw [etAffQ3, map_mul, map_pow, hx0] at hmon
    have hb := mem_support_X_pow_mul_varDeg_bounds v₀ c₀ ((3 * i.1 + 3) * (d₂ + 1))
      (affineSubst A b ((if isChar2 then X (etIdxY ψ.numVars i)
        else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)) ^ d₃)) hmon
    have htd : (affineSubst A b ((if isChar2 then X (etIdxY ψ.numVars i)
        else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)) ^ d₃)).totalDegree ≤ d₃ := by
      refine (totalDegree_affineSubst_le A b _).trans ?_
      have h0 := MvPolynomial.totalDegree_pow
        (if isChar2 then (X (etIdxY ψ.numVars i) : MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
         else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)) d₃
      have h1 : (if isChar2 then (X (etIdxY ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
          else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)).totalDegree ≤ 1 := by
        split_ifs
        · exact totalDegree_X_le_one _
        · rw [sub_eq_add_neg]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ?_)
          rw [MvPolynomial.totalDegree_neg]
          exact totalDegree_X_le_one _
      nlinarith
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  have hr_deg : ∀ (k : Fin ψ.clauses.length) (mon : Fin (2 * ψ.numVars + 1) →₀ ℕ),
      mon ∈ (affineSubst A b (etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))).support →
      (k.1 + 1) * (3 * d₄ + 1) ≤ mon v₀ ∧ mon v₀ ≤ (k.1 + 1) * (3 * d₄ + 1) + 3 * d₄ := by
    intro k mon hmon
    rw [etAffR, map_mul, map_pow, hx0] at hmon
    have hck : (ψ.clauses[k.1]'k.2).WellFormed ψ.numVars := hψ _ (List.getElem_mem k.2)
    let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hck.1 (lt_trans hck.2.1 hck.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hck.2.1 hck.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l3.1, hck.2.2⟩
    let rest : MvPolynomial (Fin (2 * ψ.numVars + 1)) F :=
      etLitForm isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄ *
      etLitForm isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄ *
      etLitForm isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₄
    have hb := mem_support_X_pow_mul_varDeg_bounds v₀ c₀ ((k.1 + 1) * (3 * d₄ + 1))
      (affineSubst A b rest) hmon
    have htd : (affineSubst A b rest).totalDegree ≤ 3 * d₄ := by
      refine (totalDegree_affineSubst_le A b _).trans ?_
      dsimp only [rest]
      have h1 : (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄).totalDegree
          ≤ d₄ := by
        have := MvPolynomial.totalDegree_pow
          (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2) d₄
        have := hlit_deg j₁ (ψ.clauses[k.1]'k.2).l1.2; nlinarith
      have h2 : (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄).totalDegree
          ≤ d₄ := by
        have := MvPolynomial.totalDegree_pow
          (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2) d₄
        have := hlit_deg j₂ (ψ.clauses[k.1]'k.2).l2.2; nlinarith
      have h3 : (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₄).totalDegree
          ≤ d₄ := by
        have := MvPolynomial.totalDegree_pow
          (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2) d₄
        have := hlit_deg j₃ (ψ.clauses[k.1]'k.2).l3.2; nlinarith
      have hm1 := MvPolynomial.totalDegree_mul
        (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄)
        (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄)
      have hm2 := MvPolynomial.totalDegree_mul
        (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄ *
          etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄)
        (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₄)
      omega
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  have hx0_deg : ∀ mon : Fin (2 * ψ.numVars + 1) →₀ ℕ,
      mon ∈ (affineSubst A b (X (etIdxX0 ψ.numVars) ^ d₁)).support → mon v₀ = d₁ := by
    intro mon hmon
    rw [map_pow, hx0, mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one] at hmon
    have hmeq := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hmon)
    subst hmeq
    simp
  have hx0_sp : polySparsity (affineSubst A b (X (etIdxX0 ψ.numVars) ^ d₁)) = 1 := by
    rw [map_pow, hx0, mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, polySparsity_monomial_of_ne_zero _ (pow_ne_zero _ hc₀)]
  have hqi_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 1) →₀ ℕ),
      mon ∈ (affineSubst A b (etAffQ isChar2 ψ.numVars d₂ d₃ i)).support →
      (3 * i.1 + 1) * (d₂ + 1) ≤ mon v₀ ∧ mon v₀ ≤ (3 * i.1 + 3) * (d₂ + 1) + d₃ := by
    intro i mon hmon
    rw [etAffQ, map_add, map_add] at hmon
    rcases Finset.mem_union.1 (MvPolynomial.support_add hmon) with h12 | h3
    · rcases Finset.mem_union.1 (MvPolynomial.support_add h12) with h1 | h2
      · have h := hq1_deg i mon h1
        exact ⟨h.1, h.2.trans (by nlinarith)⟩
      · have h := hq2_deg i mon h2
        exact ⟨le_trans (by nlinarith) h.1, h.2.trans (by nlinarith)⟩
    · have h := hq3_deg i mon h3
      exact ⟨le_trans (by nlinarith) h.1, h.2⟩
  have hqi_sp : ∀ i : Fin ψ.numVars,
      polySparsity (affineSubst A b (etAffQ isChar2 ψ.numVars d₂ d₃ i)) =
        polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
        polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
        polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)) := by
    intro i
    rw [etAffQ, map_add, map_add]
    have hd12 : Disjoint (affineSubst A b (etAffQ1 ψ.numVars d₂ i)).support
        (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)).support := by
      rw [Finset.disjoint_left]
      intro mon h1 h2
      have := hq1_deg i mon h1; have := hq2_deg i mon h2; nlinarith
    have hd12_3 : Disjoint (affineSubst A b (etAffQ1 ψ.numVars d₂ i) +
        affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)).support
        (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)).support := by
      rw [Finset.disjoint_left]
      intro mon h12 h3
      have := hq3_deg i mon h3
      rcases Finset.mem_union.1 (MvPolynomial.support_add h12) with h1 | h2
      · have := hq1_deg i mon h1; nlinarith
      · have := hq2_deg i mon h2; nlinarith
    rw [polySparsity_add_of_disjoint_support hd12_3, polySparsity_add_of_disjoint_support hd12]
  have hQ_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ψ.numVars)))
      (fun i => (affineSubst A b (etAffQ isChar2 ψ.numVars d₂ d₃ i)).support) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro mon hi hj
    have := hqi_deg i mon hi; have := hqi_deg j mon hj
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 3 * i.1 + 3 < 3 * j.1 + 1 := by omega
      nlinarith
    · have : 3 * j.1 + 3 < 3 * i.1 + 1 := by omega
      nlinarith
  have hR_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ψ.clauses.length)))
      (fun k : Fin ψ.clauses.length =>
        (affineSubst A b (etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
          (hψ _ (List.getElem_mem k.2)))).support) := by
    intro k _ l _ hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro mon hk hl
    have := hr_deg k mon hk; have := hr_deg l mon hl
    have hne : k.1 ≠ l.1 := fun h => hkl (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  have hQ_deg_all : ∀ mon ∈
      (∑ i : Fin ψ.numVars, affineSubst A b (etAffQ isChar2 ψ.numVars d₂ d₃ i)).support,
      d₂ + 1 ≤ mon v₀ ∧ mon v₀ ≤ 3 * ψ.numVars * (d₂ + 1) + d₃ := by
    intro mon hmon
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hmon)
    have h := hqi_deg i mon hi
    have h1 : 1 ≤ 3 * i.1 + 1 := by omega
    have h2 : 3 * i.1 + 3 ≤ 3 * ψ.numVars := by omega
    exact ⟨le_trans (by nlinarith) h.1, h.2.trans (by nlinarith)⟩
  have hR_deg_all : ∀ mon ∈ (∑ k : Fin ψ.clauses.length, affineSubst A b
      (etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))).support,
      mon v₀ < d₂ + 1 := by
    intro mon hmon
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hmon)
    have h := hr_deg k mon hk
    have hk1 : k.1 + 1 ≤ ψ.clauses.length := k.2
    have hm1 : 1 ≤ ψ.clauses.length := by omega
    have h6 : 6 * d₄ + 1 ≤ 2 * (d₄ + 1) ^ 2 := by
      cases d₄ with
      | zero => simp
      | succ t => nlinarith
    have h3m : 3 * d₄ ≤ ψ.clauses.length * (3 * d₄) := Nat.le_mul_of_pos_left _ hm1
    have hmul : ψ.clauses.length * (6 * d₄ + 1) ≤ ψ.clauses.length * (2 * (d₄ + 1) ^ 2) :=
      Nat.mul_le_mul_left _ h6
    have hk_le : (k.1 + 1) * (3 * d₄ + 1) ≤ ψ.clauses.length * (3 * d₄ + 1) :=
      Nat.mul_le_mul_right _ hk1
    nlinarith
  have hd_x0_Q : Disjoint (affineSubst A b (X (etIdxX0 ψ.numVars) ^ d₁)).support
      (∑ i : Fin ψ.numVars, affineSubst A b (etAffQ isChar2 ψ.numVars d₂ d₃ i)).support := by
    rw [Finset.disjoint_left]
    intro mon h1 h2
    have := hx0_deg mon h1; have := hQ_deg_all mon h2; nlinarith
  have hd_x0Q_R : Disjoint
      (affineSubst A b (X (etIdxX0 ψ.numVars) ^ d₁) +
        ∑ i : Fin ψ.numVars, affineSubst A b (etAffQ isChar2 ψ.numVars d₂ d₃ i)).support
      (∑ k : Fin ψ.clauses.length, affineSubst A b
        (etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
          (hψ _ (List.getElem_mem k.2)))).support := by
    rw [Finset.disjoint_left]
    intro mon h12 h3
    have hR := hR_deg_all mon h3
    rcases Finset.mem_union.1 (MvPolynomial.support_add h12) with h1 | h2
    · have := hx0_deg mon h1; nlinarith
    · have := hQ_deg_all mon h2; omega
  rw [etAffPoly, map_add, map_add, map_sum, map_sum,
    polySparsity_add_of_disjoint_support hd_x0Q_R,
    polySparsity_add_of_disjoint_support hd_x0_Q, hx0_sp,
    polySparsity_sum_of_pairwise_disjoint Finset.univ _ hQ_disj,
    polySparsity_sum_of_pairwise_disjoint Finset.univ _ hR_disj]
  congr 2
  exact Finset.sum_congr rfl fun i _ => hqi_sp i

/-- Upper bound on the total degree of the non-$x_0^{d_1}$ part of `etAffPoly` under any affine
substitution. -/
theorem etAff_rest_totalDegree_le {isChar2 : Bool} {d₂ d₃ d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hn : 1 ≤ ψ.numVars) (hd2 : 2 * d₃ ≤ d₂) (hd3 : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃)
    (A : Matrix (Fin (2 * ψ.numVars + 1)) (Fin (2 * ψ.numVars + 1)) F)
    (b : Fin (2 * ψ.numVars + 1) → F) :
    (affineSubst A b
      ((∑ i : Fin ψ.numVars, etAffQ (R := F) isChar2 ψ.numVars d₂ d₃ i) +
       ∑ k : Fin ψ.clauses.length,
         etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
           (hψ _ (List.getElem_mem k.2)))).totalDegree ≤
      3 * ψ.numVars * (d₂ + 1) + d₃ := by
  have hpowX : ∀ (v : Fin (2 * ψ.numVars + 1)) (e : ℕ),
      (X v ^ e : MvPolynomial (Fin (2 * ψ.numVars + 1)) F).totalDegree ≤ e := by
    intro v e
    have h1 := MvPolynomial.totalDegree_pow (X v : MvPolynomial (Fin (2 * ψ.numVars + 1)) F) e
    have h2 := totalDegree_X_le_one (R := F) v
    nlinarith
  have hlit : ∀ (j : Fin ψ.numVars) (a : Bool),
      (etLitForm (R := F) isChar2 ψ.numVars j a).totalDegree ≤ 1 := by
    intro j a; unfold etLitForm
    split_ifs
    · refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one _) (by rw [one_mul]; exact totalDegree_X_le_one _))
    · simp only [zero_mul, add_zero]; exact totalDegree_X_le_one _
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ?_)
      rw [neg_one_mul, MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one _
    · refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one _) (by rw [one_mul]; exact totalDegree_X_le_one _))
  refine (totalDegree_affineSubst_le A b _).trans ?_
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    have hi : 3 * i.1 + 3 ≤ 3 * ψ.numVars := by omega
    rw [etAffQ]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [etAffQ1]
      have h0 := MvPolynomial.totalDegree_mul
        (X (etIdxX0 ψ.numVars) ^ ((3 * i.1 + 1) * (d₂ + 1)) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
        (X (etIdxX ψ.numVars i) ^ d₂)
      have h1 := hpowX (etIdxX0 ψ.numVars) ((3 * i.1 + 1) * (d₂ + 1))
      have h2 := hpowX (etIdxX ψ.numVars i) d₂
      nlinarith
    · rw [etAffQ2]
      have h0 := MvPolynomial.totalDegree_mul
        (X (etIdxX0 ψ.numVars) ^ ((3 * i.1 + 2) * (d₂ + 1)) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
        ((X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i)) ^ d₃)
      have h1 := hpowX (etIdxX0 ψ.numVars) ((3 * i.1 + 2) * (d₂ + 1))
      have h2a := MvPolynomial.totalDegree_pow
        (X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F) d₃
      have h2b : (X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      have h2 : ((X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F) ^ d₃).totalDegree ≤ d₃ := by nlinarith
      nlinarith
    · rw [etAffQ3]
      have h0 := MvPolynomial.totalDegree_mul
        (X (etIdxX0 ψ.numVars) ^ ((3 * i.1 + 3) * (d₂ + 1)) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
        ((if isChar2 then X (etIdxY ψ.numVars i)
          else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)) ^ d₃)
      have h1 := hpowX (etIdxX0 ψ.numVars) ((3 * i.1 + 3) * (d₂ + 1))
      have h2a := MvPolynomial.totalDegree_pow
        (if isChar2 then (X (etIdxY ψ.numVars i) : MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
         else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)) d₃
      have h2b : (if isChar2 then (X (etIdxY ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
          else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)).totalDegree ≤ 1 := by
        split_ifs
        · exact totalDegree_X_le_one _
        · rw [sub_eq_add_neg]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ?_)
          rw [MvPolynomial.totalDegree_neg]
          exact totalDegree_X_le_one _
      have h2 : ((if isChar2 then (X (etIdxY ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
          else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)) ^ d₃).totalDegree ≤ d₃ := by
        nlinarith
      nlinarith
  · refine (totalDegree_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro k _
    have hk : k.1 + 1 ≤ ψ.clauses.length := k.2
    have hck : (ψ.clauses[k.1]'k.2).WellFormed ψ.numVars := hψ _ (List.getElem_mem k.2)
    let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hck.1 (lt_trans hck.2.1 hck.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hck.2.1 hck.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l3.1, hck.2.2⟩
    rw [etAffR]
    have h0 := hpowX (etIdxX0 ψ.numVars) ((k.1 + 1) * (3 * d₄ + 1))
    have hmul0 := MvPolynomial.totalDegree_mul
      (X (etIdxX0 ψ.numVars) ^ ((k.1 + 1) * (3 * d₄ + 1)) :
        MvPolynomial (Fin (2 * ψ.numVars + 1)) F)
      (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄ *
        etLitForm isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄ *
        etLitForm isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₄)
    have h1 : (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄).totalDegree
        ≤ d₄ := by
      have := MvPolynomial.totalDegree_pow
        (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2) d₄
      have := hlit j₁ (ψ.clauses[k.1]'k.2).l1.2; nlinarith
    have h2 : (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄).totalDegree
        ≤ d₄ := by
      have := MvPolynomial.totalDegree_pow
        (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2) d₄
      have := hlit j₂ (ψ.clauses[k.1]'k.2).l2.2; nlinarith
    have h3 : (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₄).totalDegree
        ≤ d₄ := by
      have := MvPolynomial.totalDegree_pow
        (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2) d₄
      have := hlit j₃ (ψ.clauses[k.1]'k.2).l3.2; nlinarith
    have hprod : (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄ *
        etLitForm isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄ *
        etLitForm isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₄).totalDegree ≤ 3 * d₄ := by
      have hm1 := MvPolynomial.totalDegree_mul
        (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄)
        (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄)
      have hm2 := MvPolynomial.totalDegree_mul
        (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₄ *
          etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₄)
        (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₄)
      omega
    have hm_bound : ψ.clauses.length * (3 * d₄ + 1) + 3 * d₄ ≤ d₂ := by
      have hm1 : 1 ≤ ψ.clauses.length := by omega
      have h6 : 6 * d₄ + 1 ≤ 2 * (d₄ + 1) ^ 2 := by
        cases d₄ with
        | zero => simp
        | succ t => nlinarith
      have h3m : 3 * d₄ ≤ ψ.clauses.length * (3 * d₄) := Nat.le_mul_of_pos_left _ hm1
      have hmul : ψ.clauses.length * (6 * d₄ + 1) ≤ ψ.clauses.length * (2 * (d₄ + 1) ^ 2) :=
        Nat.mul_le_mul_left _ h6
      nlinarith
    have hk_le : (k.1 + 1) * (3 * d₄ + 1) ≤ ψ.clauses.length * (3 * d₄ + 1) :=
      Nat.mul_le_mul_right _ hk
    have hd2_le : d₂ ≤ 3 * ψ.numVars * (d₂ + 1) + d₃ := by nlinarith
    dsimp only [j₁, j₂, j₃] at hmul0 hprod
    omega

/-- **Lemma A.1 (`Appendix.tex:68-75`, `Lemma: affine x0 fixed`) & Lemma A.5(1)
(`Appendix.tex:189`)**: if `A(x₀) + b_{x₀}` is a non-trivial affine form (either `b_{x₀} ≠ 0` or
`S(A(x₀)) ≥ 2`), then `polySparsity (f(A z + b)) ≥
  d₁ - (3 n (d₂ + 1) + d₃)` (`≥ d₁ / 2 + 1 > s`). -/
theorem etAff_x0_fixed_or_large_sparsity {isChar2 : Bool} {d₁ d₂ d₃ d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hn : 1 ≤ ψ.numVars)
    (hd1 : 6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁)
    (hd2 : 2 * d₃ ≤ d₂)
    (hd3 : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃)
    (hg1 : GoodBinomDeg F d₁)
    {A : Matrix (Fin (2 * ψ.numVars + 1)) (Fin (2 * ψ.numVars + 1)) F} (hA : IsUnit A.det)
    (b : Fin (2 * ψ.numVars + 1) → F) :
    (b (etIdxX0 ψ.numVars) ≠ 0 ∨ 2 ≤ polySparsity (linearSubst A (X (etIdxX0 ψ.numVars)))) →
      d₁ - (3 * ψ.numVars * (d₂ + 1) + d₃) ≤
        polySparsity (affineSubst A b (etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ hψ)) := by
  intro hnt
  have hℓ : IsLinearForm (linearSubst A (X (etIdxX0 ψ.numVars))) :=
    isLinearForm_linearSubst_X A _
  have hℓne : linearSubst A (X (etIdxX0 ψ.numVars)) ≠ 0 :=
    (linearIndependent_linearSubst_X hA).ne_zero (etIdxX0 ψ.numVars)
  have hrest := etAff_rest_totalDegree_le (isChar2 := isChar2) hψ hn hd2 hd3 A b
  have hDlt : 3 * ψ.numVars * (d₂ + 1) + d₃ < d₁ := by nlinarith
  have hsplit : affineSubst A b (etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ hψ) =
      (linearSubst A (X (etIdxX0 ψ.numVars)) + C (b (etIdxX0 ψ.numVars))) ^ d₁ +
        affineSubst A b
          ((∑ i : Fin ψ.numVars, etAffQ (R := F) isChar2 ψ.numVars d₂ d₃ i) +
           ∑ k : Fin ψ.clauses.length,
             etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
               (hψ _ (List.getElem_mem k.2))) := by
    rw [etAffPoly, add_assoc, map_add, map_pow, affineSubst_X, linearSubst_X_eq]
  rw [hsplit]
  have hmain := polySparsity_affinePow_add_ge (b₀ := b (etIdxX0 ψ.numVars)) hℓ hℓne hg1 hrest hDlt
  rcases hnt with hb0 | hsp2
  · exact hmain.1 hb0
  · by_cases hb0 : b (etIdxX0 ψ.numVars) = 0
    · exact (by omega : d₁ - (3 * ψ.numVars * (d₂ + 1) + d₃) ≤ d₁ + 1).trans (hmain.2 hb0 hsp2)
    · exact hmain.1 hb0

/-- **Forward matrix `etFwdMatrix`** (`ETSparse_NPhard.tex:53-57` & `258-260`): maps
`x₀ ↦ x₀`, `xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ + cᵢ xᵢ` where `cᵢ = (-1)^{uᵢ}` (`isChar2 = false`) or
`cᵢ = 1 - uᵢ` (`isChar2 = true`). Upper-triangular with `1`s on the diagonal, hence `det = 1`. -/
def etFwdMatrix (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F :=
  Matrix.of fun r c =>
    if r = c then 1
    else if h : r.1 % 2 = 1 ∧ c.1 = r.1 + 1 then
      let i : Fin n := ⟨(r.1 - 1) / 2, by omega⟩
      if isChar2 then (if u i then 0 else 1) else (if u i then -1 else 1)
    else 0

theorem etFwdMatrix_det (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) :
    (etFwdMatrix (F := F) isChar2 u).det = 1 := by
  have htri : (etFwdMatrix (F := F) isChar2 u).BlockTriangular id := by
    intro r c hrc
    simp only [etFwdMatrix, Matrix.of_apply]
    have hne : r ≠ c := ne_of_gt hrc
    have hlt : c.1 < r.1 := hrc
    simp only [hne, ↓reduceIte]
    have hnot : ¬ (r.1 % 2 = 1 ∧ c.1 = r.1 + 1) := by omega
    simp [hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun r _ => ?_
  simp [etFwdMatrix]

theorem linearSubst_etFwdMatrix_X0 (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) :
    linearSubst (etFwdMatrix (F := F) isChar2 u) (X (etIdxX0 n)) = X (etIdxX0 n) := by
  rw [linearSubst_X_eq, Finset.sum_eq_single (etIdxX0 n)]
  · simp [etFwdMatrix]
  · intro j _ hne
    have h0 : ¬ (etIdxX0 n).1 % 2 = 1 := by simp [etIdxX0]
    simp [etFwdMatrix, hne.symm, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_etFwdMatrix_X (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    linearSubst (etFwdMatrix (F := F) isChar2 u) (X (etIdxX n i)) = X (etIdxX n i) := by
  rw [linearSubst_X_eq, Finset.sum_eq_single (etIdxX n i)]
  · simp [etFwdMatrix]
  · intro j _ hne
    have h0 : ¬ (etIdxX n i).1 % 2 = 1 := by dsimp only [etIdxX]; omega
    simp [etFwdMatrix, hne.symm, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_etFwdMatrix_Y (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    linearSubst (etFwdMatrix (F := F) isChar2 u) (X (etIdxY n i)) =
      X (etIdxY n i) +
        C (if isChar2 then (if u i then (0 : F) else 1) else (if u i then -1 else 1)) *
          X (etIdxX n i) := by
  rw [linearSubst_X_eq]
  have hne_yx : etIdxY n i ≠ etIdxX n i := etIdxY_ne_etIdxX n i i
  rw [← Finset.sum_subset (Finset.subset_univ ({etIdxY n i, etIdxX n i} : Finset _))]
  · rw [Finset.sum_pair hne_yx]
    have h1 : (etIdxY n i).1 % 2 = 1 := by dsimp only [etIdxY]; omega
    have h2 : (etIdxX n i).1 = (etIdxY n i).1 + 1 := rfl
    have hi : (⟨((etIdxY n i).1 - 1) / 2, by dsimp only [etIdxY]; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp only [etIdxY]; omega)
    simp [etFwdMatrix, hne_yx, h1, h2, hi]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hne1 : etIdxY n i ≠ j := Ne.symm hj.1
    have hne2 : j.1 ≠ (etIdxY n i).1 + 1 := by
      intro h
      apply hj.2
      apply Fin.ext
      dsimp only [etIdxY, etIdxX] at h ⊢
      omega
    simp [etFwdMatrix, hne1, hne2]

/-- **Forward direction (Propositions 3.1 & 3.5, `Appendix.tex:64` & `142`)**: if `ψ` is
satisfiable, then `polySparsity (affineSubst (etFwdMatrix isChar2 u) 0 f) ≤ s₀`. -/
theorem etAff_fwd_sparsity_le {isChar2 : Bool} {d₁ d₂ d₃ d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hn : 1 ≤ ψ.numVars)
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hd1 : 6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁)
    (hd2 : 2 * d₃ ≤ d₂)
    (hd3 : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃)
    (hg3 : GoodBinomDeg F d₃) (hg4 : GoodBinomDeg F d₄)
    {u : Fin ψ.numVars → Bool} (hu : ψ.eval u) :
    polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
      (etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ hψ)) ≤
      etTargetS ψ.numVars ψ.clauses.length d₃ d₄ := by
  classical
  have hx0 : affineSubst (etFwdMatrix (F := F) isChar2 u) 0 (X (etIdxX0 ψ.numVars)) =
      C (1 : F) * X (etIdxX0 ψ.numVars) := by
    rw [affineSubst_zero_eq_linearSubst, linearSubst_etFwdMatrix_X0, map_one, one_mul]
  rw [etAff_sparsity_sum_of_x0_fixed hψ hn hd1 hd2 hd3 one_ne_zero hx0]
  have hlin2_le : ∀ (v₁ v₂ : Fin (2 * ψ.numVars + 1)) (c₁ c₂ : F) (d : ℕ),
      v₁ ≠ v₂ → GoodBinomDeg F d →
      polySparsity ((C c₁ * X v₁ + C c₂ * X v₂) ^ d) ≤ d + 1 := by
    intro v₁ v₂ c₁ c₂ d hne hgd
    by_cases hc1 : c₁ = 0
    · subst hc1; simp only [map_zero, zero_mul, zero_add, mul_pow, ← map_pow]
      by_cases hc2 : c₂ = 0
      · subst hc2
        by_cases hd0 : d = 0
        · subst hd0; simp [polySparsity_one]
        · rw [zero_pow hd0, map_zero, zero_mul]; simp [polySparsity_zero]
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
          polySparsity_monomial_of_ne_zero _ (pow_ne_zero _ hc2)]
        omega
    · by_cases hc2 : c₂ = 0
      · subst hc2; simp only [map_zero, zero_mul, add_zero, mul_pow, ← map_pow,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
          polySparsity_monomial_of_ne_zero _ (pow_ne_zero _ hc1)]
        omega
      · have hℓ : IsLinearForm (C c₁ * X v₁ + C c₂ * X v₂) := by
          have : C c₁ * X v₁ + C c₂ * X v₂ =
              ∑ v ∈ ({v₁, v₂} : Finset _), C (if v = v₁ then c₁ else c₂) * X v := by
            rw [Finset.sum_pair hne]; simp [hne.symm]
          rw [this]; exact isLinearForm_sum_C_mul_X _ _
        have hsp : polySparsity (C c₁ * X v₁ + C c₂ * X v₂) = 2 := by
          have hdisj : Disjoint (C c₁ * X v₁ : MvPolynomial (Fin (2 * ψ.numVars + 1)) F).support
              (C c₂ * X v₂).support := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
              MvPolynomial.C_mul_monomial, mul_one, mul_one]
            simp only [MvPolynomial.support_monomial, hc1, hc2, ↓reduceIte,
              Finset.disjoint_singleton]
            intro h
            have := congrArg (fun f : Fin (2 * ψ.numVars + 1) →₀ ℕ => f v₁) h
            simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
          rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
            polySparsity_monomial_of_ne_zero _ hc1, polySparsity_monomial_of_ne_zero _ hc2]
        exact (polySparsity_linearForm_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp) hgd).le
  have hQ_le : ∀ i : Fin ψ.numVars,
      polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0 (etAffQ1 ψ.numVars d₂ i)) +
      polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0 (etAffQ2 ψ.numVars d₂ d₃ i)) +
      polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
        (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)) ≤ d₃ + 3 := by
    intro i
    have hq1 : polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
        (etAffQ1 ψ.numVars d₂ i)) = 1 := by
      rw [etAffQ1, affineSubst_zero_eq_linearSubst, map_mul, map_pow, map_pow,
        linearSubst_etFwdMatrix_X0, linearSubst_etFwdMatrix_X,
        polySparsity_X_pow_mul, MvPolynomial.X_pow_eq_monomial,
        polySparsity_monomial_of_ne_zero _ one_ne_zero]
    have hq2_eq : affineSubst (etFwdMatrix (F := F) isChar2 u) 0 (etAffQ2 ψ.numVars d₂ d₃ i) =
        X (etIdxX0 ψ.numVars) ^ ((3 * i.1 + 2) * (d₂ + 1)) *
          (C (1 : F) * X (etIdxY ψ.numVars i) +
            C ((if isChar2 then (if u i then (0 : F) else 1) else (if u i then -1 else 1)) + 1) *
              X (etIdxX ψ.numVars i)) ^ d₃ := by
      rw [etAffQ2, affineSubst_zero_eq_linearSubst, map_mul, map_pow, map_pow, map_add,
        linearSubst_etFwdMatrix_X0, linearSubst_etFwdMatrix_Y, linearSubst_etFwdMatrix_X]
      congr 2; rw [map_one, one_mul, map_add, map_one]; ring
    have hq3_eq : affineSubst (etFwdMatrix (F := F) isChar2 u) 0
        (etAffQ3 isChar2 ψ.numVars d₂ d₃ i) =
        X (etIdxX0 ψ.numVars) ^ ((3 * i.1 + 3) * (d₂ + 1)) *
          (C (1 : F) * X (etIdxY ψ.numVars i) +
            C ((if isChar2 then (if u i then (0 : F) else 1) else (if u i then -1 else 1)) -
              (if isChar2 then 0 else 1)) * X (etIdxX ψ.numVars i)) ^ d₃ := by
      rw [etAffQ3, affineSubst_zero_eq_linearSubst, map_mul, map_pow, map_pow,
        linearSubst_etFwdMatrix_X0]
      congr 2
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, linearSubst_etFwdMatrix_Y,
          linearSubst_etFwdMatrix_X, map_one, one_mul, map_sub]
        ring
      · simp only [↓reduceIte, linearSubst_etFwdMatrix_Y, map_one, one_mul, sub_zero]
    rw [hq1, hq2_eq, hq3_eq, polySparsity_X_pow_mul, polySparsity_X_pow_mul]
    have h1X : polySparsity ((C (1 : F) * X (etIdxY ψ.numVars i) +
        C (0 : F) * X (etIdxX ψ.numVars i)) ^ d₃) = 1 := by
      simp only [map_one, one_mul, map_zero, zero_mul, add_zero, MvPolynomial.X_pow_eq_monomial,
        polySparsity_monomial_of_ne_zero _ one_ne_zero]
    cases h2 : isChar2 <;> cases hui : u i
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self]
      rw [h1X]
      have := hlin2_le (etIdxY ψ.numVars i) (etIdxX ψ.numVars i) 1 (1 + 1) d₃
        (etIdxY_ne_etIdxX ψ.numVars i i) hg3
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_add_cancel]
      rw [h1X]
      have := hlin2_le (etIdxY ψ.numVars i) (etIdxX ψ.numVars i) 1 (-1 - 1) d₃
        (etIdxY_ne_etIdxX ψ.numVars i i) hg3
      omega
    · simp only [h2, ↓reduceIte] at hchar
      have h11 : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using hchar
      simp only [Bool.false_eq_true, ↓reduceIte, h11, sub_zero]
      rw [h1X]
      have := hlin2_le (etIdxY ψ.numVars i) (etIdxX ψ.numVars i) 1 1 d₃
        (etIdxY_ne_etIdxX ψ.numVars i i) hg3
      omega
    · simp only [↓reduceIte, sub_zero]
      rw [h1X]
      have := hlin2_le (etIdxY ψ.numVars i) (etIdxX ψ.numVars i) 1 (0 + 1) d₃
        (etIdxY_ne_etIdxX ψ.numVars i i) hg3
      omega
  have hR_le : ∀ k : Fin ψ.clauses.length,
      polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
        (etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
          (hψ _ (List.getElem_mem k.2)))) ≤ (d₄ + 1) ^ 2 := by
    intro k
    set c := ψ.clauses[k.1]'k.2
    have hc : c.WellFormed ψ.numVars := hψ c (List.getElem_mem k.2)
    let j₁ : Fin ψ.numVars := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨c.l3.1, hc.2.2⟩
    have hj12 : j₁ ≠ j₂ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hc.1; omega
    have hj13 : j₁ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₃] at this; have := hc.1; have := hc.2.1; omega
    have hj23 : j₂ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hc.2.1; omega
    have hlit_act : ∀ (j : Fin ψ.numVars) (a : Bool),
        affineSubst (etFwdMatrix (F := F) isChar2 u) 0 (etLitForm (R := F) isChar2 ψ.numVars j a) =
          C (1 : F) * X (etIdxY ψ.numVars j) +
            C ((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
                else (if u j then -1 else 1) + (if a then -1 else 1))) *
              X (etIdxX ψ.numVars j) := by
      intro j a
      rw [affineSubst_zero_eq_linearSubst, etLitForm]
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, linearSubst_etFwdMatrix_Y,
          linearSubst_etFwdMatrix_X, map_one, one_mul]
        cases a <;> simp [map_neg, map_one] <;> ring
      · simp only [↓reduceIte, map_add, map_mul, linearSubst_etFwdMatrix_Y,
          linearSubst_etFwdMatrix_X, map_one, one_mul]
        cases a <;> cases u j <;> simp [map_one]; ring
    have hlit_vars : ∀ (j : Fin ψ.numVars) (a : Bool),
        (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
          (etLitForm (R := F) isChar2 ψ.numVars j a ^ d₄)).vars ⊆
          {etIdxY ψ.numVars j, etIdxX ψ.numVars j} := by
      intro j a v hv
      rw [map_pow, hlit_act] at hv
      have hsub := (MvPolynomial.vars_pow _ _).trans (MvPolynomial.vars_add_subset _ _) hv
      rcases Finset.mem_union.1 hsub with h1 | h2
      · have := MvPolynomial.vars_mul _ _ h1
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this
        simp [this]
      · have := MvPolynomial.vars_mul _ _ h2
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this
        simp [this]
    have hlit_le : ∀ (j : Fin ψ.numVars) (a : Bool),
        polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
          (etLitForm (R := F) isChar2 ψ.numVars j a ^ d₄)) ≤ d₄ + 1 := by
      intro j a
      rw [map_pow, hlit_act]
      exact hlin2_le _ _ _ _ d₄ (etIdxY_ne_etIdxX ψ.numVars j j) hg4
    have hlit_one : ∀ (j : Fin ψ.numVars) (a : Bool), u j ≠ a →
        polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
          (etLitForm (R := F) isChar2 ψ.numVars j a ^ d₄)) = 1 := by
      intro j a hne
      rw [map_pow, hlit_act]
      have hcoeff0 : (if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
          else (if u j then -1 else 1) + (if a then -1 else 1)) = 0 := by
        cases h2 : isChar2 <;> cases huj : u j <;> cases ha : a
        · exact absurd (huj.trans ha.symm) hne
        · simp
        · simp
        · exact absurd (huj.trans ha.symm) hne
        · exact absurd (huj.trans ha.symm) hne
        · simp only [h2, ↓reduceIte] at hchar
          simpa [one_add_one_eq_two] using hchar
        · simp
        · exact absurd (huj.trans ha.symm) hne
      rw [hcoeff0, map_zero, zero_mul, add_zero, map_one, one_mul, MvPolynomial.X_pow_eq_monomial,
        polySparsity_monomial_of_ne_zero _ one_ne_zero]
    have hdisj12 : Disjoint
        (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
          (etLitForm (R := F) isChar2 ψ.numVars j₁ c.l1.2 ^ d₄)).vars
        (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
          (etLitForm (R := F) isChar2 ψ.numVars j₂ c.l2.2 ^ d₄)).vars := by
      refine Disjoint.mono (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2) ?_
      simp [Finset.disjoint_iff_ne, etIdxY_ne_etIdxX, (etIdxY_ne_etIdxX ψ.numVars _ _).symm,
        (etIdxY_injective ψ.numVars).ne hj12, (etIdxX_injective ψ.numVars).ne hj12]
    have hdisj12_3 : Disjoint
        (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
          (etLitForm (R := F) isChar2 ψ.numVars j₁ c.l1.2 ^ d₄) *
          affineSubst (etFwdMatrix (F := F) isChar2 u) 0
            (etLitForm (R := F) isChar2 ψ.numVars j₂ c.l2.2 ^ d₄)).vars
        (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
          (etLitForm (R := F) isChar2 ψ.numVars j₃ c.l3.2 ^ d₄)).vars := by
      refine Disjoint.mono
        ((MvPolynomial.vars_mul _ _).trans
          (Finset.union_subset_union (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2)))
        (hlit_vars j₃ c.l3.2) ?_
      simp [Finset.disjoint_iff_ne, etIdxY_ne_etIdxX, (etIdxY_ne_etIdxX ψ.numVars _ _).symm,
        (etIdxY_injective ψ.numVars).ne hj13, (etIdxX_injective ψ.numVars).ne hj13,
        (etIdxY_injective ψ.numVars).ne hj23, (etIdxX_injective ψ.numVars).ne hj23]
    rw [etAffR, affineSubst_zero_eq_linearSubst, map_mul, map_pow, linearSubst_etFwdMatrix_X0,
      polySparsity_X_pow_mul, map_mul, map_mul]
    rw [← affineSubst_zero_eq_linearSubst (etFwdMatrix (F := F) isChar2 u),
      ← affineSubst_zero_eq_linearSubst (etFwdMatrix (F := F) isChar2 u),
      ← affineSubst_zero_eq_linearSubst (etFwdMatrix (F := F) isChar2 u),
      polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12]
    have hev := hu c (List.getElem_mem k.2)
    have h1 := hlit_le j₁ c.l1.2
    have h2 := hlit_le j₂ c.l2.2
    have h3 := hlit_le j₃ c.l3.2
    rcases hev with ⟨_, hsat⟩ | ⟨_, hsat⟩ | ⟨_, hsat⟩
    · rw [hlit_one j₁ c.l1.2 hsat, one_mul]; nlinarith
    · rw [hlit_one j₂ c.l2.2 hsat, mul_one]; nlinarith
    · rw [hlit_one j₃ c.l3.2 hsat, mul_one]; nlinarith
  have hsumQ : ∑ i : Fin ψ.numVars,
      (polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0 (etAffQ1 ψ.numVars d₂ i)) +
       polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0 (etAffQ2 ψ.numVars d₂ d₃ i)) +
       polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
         (etAffQ3 isChar2 ψ.numVars d₂ d₃ i))) ≤ ψ.numVars * (d₃ + 3) := by
    calc _ ≤ ∑ _i : Fin ψ.numVars, (d₃ + 3) := Finset.sum_le_sum fun i _ => hQ_le i
      _ = ψ.numVars * (d₃ + 3) := by simp
  have hsumR : ∑ k : Fin ψ.clauses.length,
      polySparsity (affineSubst (etFwdMatrix (F := F) isChar2 u) 0
        (etAffR isChar2 ψ.numVars d₄ k.1 (ψ.clauses[k.1]'k.2)
          (hψ _ (List.getElem_mem k.2)))) ≤ ψ.clauses.length * (d₄ + 1) ^ 2 := by
    calc _ ≤ ∑ _k : Fin ψ.clauses.length, (d₄ + 1) ^ 2 := Finset.sum_le_sum fun k _ => hR_le k
      _ = ψ.clauses.length * (d₄ + 1) ^ 2 := by simp
  rw [etTargetS]
  omega

/-- **Variable-gadget sparsity analysis (Lemmas 3.2, 3.6, A.3, A.4)**: for any invertible `A`,
translation `b`, and `i : Fin n`,
`S(Q_{i,1}(Az+b)) + S(Q_{i,2}(Az+b)) + S(Q_{i,3}(Az+b)) ≥ d₃ + 3`.
Moreover, if the sum is `< 2 d₃ + 3`, then `b_{xᵢ} = 0`, `b_{yᵢ} = 0`, and there exist
variables `v, w`, nonzero scalars `α, β`, and a bit `uᵢ : Bool` such that
`A(xᵢ) = α X_v` and `A(yᵢ) = β X_w + c(uᵢ) · α X_v` (where `c(uᵢ) = (-1)^{uᵢ}` for `char ≠ 2`
and `c(uᵢ) = 1 - uᵢ` for `char = 2`). -/
theorem etAff_qi_sparsity_analysis {isChar2 : Bool} {n d₂ d₃ : ℕ}
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hd2 : 2 * d₃ ≤ d₂) (hg2 : GoodBinomDeg F d₂) (hg3 : GoodBinomDeg F d₃)
    {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F} (hA : IsUnit A.det)
    {b : Fin (2 * n + 1) → F}
    {v₀ : Fin (2 * n + 1)} {c₀ : F} (hc₀ : c₀ ≠ 0)
    (hx0 : affineSubst A b (X (etIdxX0 n)) = C c₀ * X v₀)
    (i : Fin n) :
    d₃ + 3 ≤
      polySparsity (affineSubst A b (etAffQ1 n d₂ i)) +
      polySparsity (affineSubst A b (etAffQ2 n d₂ d₃ i)) +
      polySparsity (affineSubst A b (etAffQ3 isChar2 n d₂ d₃ i)) ∧
    (polySparsity (affineSubst A b (etAffQ1 n d₂ i)) +
      polySparsity (affineSubst A b (etAffQ2 n d₂ d₃ i)) +
      polySparsity (affineSubst A b (etAffQ3 isChar2 n d₂ d₃ i)) < 2 * d₃ + 3 →
      b (etIdxX n i) = 0 ∧ b (etIdxY n i) = 0 ∧
      ∃ (v w : Fin (2 * n + 1)) (α β : F) (ui : Bool),
        α ≠ 0 ∧ β ≠ 0 ∧
        linearSubst A (X (etIdxX n i)) = C α * X v ∧
        linearSubst A (X (etIdxY n i)) =
          C β * X w +
            C (if isChar2 then (if ui then (0 : F) else 1) else (if ui then -1 else 1)) *
              (C α * X v)) := by
  classical
  have hstrip : ∀ (e : ℕ) (g : MvPolynomial (Fin (2 * n + 1)) F),
      polySparsity (affineSubst A b (X (etIdxX0 n) ^ e * g)) =
        polySparsity (affineSubst A b g) := by
    intro e g
    rw [map_mul, map_pow, hx0, mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one]
    exact polySparsity_monomial_mul _ (pow_ne_zero e hc₀) _
  have hq1_eq : polySparsity (affineSubst A b (etAffQ1 n d₂ i)) =
      polySparsity ((linearSubst A (X (etIdxX n i)) + C (b (etIdxX n i))) ^ d₂) := by
    rw [etAffQ1, hstrip, map_pow, affineSubst_X, linearSubst_X_eq]
  have hq2_eq : polySparsity (affineSubst A b (etAffQ2 n d₂ d₃ i)) =
      polySparsity ((linearSubst A (X (etIdxY n i) + X (etIdxX n i)) +
        C (b (etIdxY n i) + b (etIdxX n i))) ^ d₃) := by
    rw [etAffQ2, hstrip, map_pow, map_add, affineSubst_X, affineSubst_X, map_add,
      linearSubst_X_eq, linearSubst_X_eq, map_add]
    congr 2; ring
  have hq3_eq : polySparsity (affineSubst A b (etAffQ3 isChar2 n d₂ d₃ i)) =
      polySparsity ((linearSubst A (if isChar2 then X (etIdxY n i)
          else X (etIdxY n i) - X (etIdxX n i)) +
        C (if isChar2 then b (etIdxY n i) else b (etIdxY n i) - b (etIdxX n i))) ^ d₃) := by
    rw [etAffQ3, hstrip, map_pow]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, affineSubst_X, linearSubst_X_eq, map_sub]
      congr 2; ring
    · simp only [↓reduceIte, affineSubst_X, linearSubst_X_eq]
  set ℓx := linearSubst A (X (etIdxX n i))
  set ℓy := linearSubst A (X (etIdxY n i))
  set ℓ2 := linearSubst A (X (etIdxY n i) + X (etIdxX n i))
  set ℓ3 := linearSubst A (if isChar2 then X (etIdxY n i) else X (etIdxY n i) - X (etIdxX n i))
  set bx := b (etIdxX n i)
  set by_ := b (etIdxY n i)
  set b2 := by_ + bx
  set b3 := if isChar2 then by_ else by_ - bx
  have hℓx_lin : IsLinearForm ℓx := isLinearForm_linearSubst_X A _
  have hℓy_lin : IsLinearForm ℓy := isLinearForm_linearSubst_X A _
  have hℓ2_lin : IsLinearForm ℓ2 := by
    rw [show ℓ2 = ℓy + ℓx by simp [ℓ2, ℓy, ℓx]]
    exact (isLinearForm_iff_isHomogeneous _).2
      (((isLinearForm_iff_isHomogeneous _).1 hℓy_lin).add
        ((isLinearForm_iff_isHomogeneous _).1 hℓx_lin))
  have hℓ3_lin : IsLinearForm ℓ3 := by
    dsimp only [ℓ3]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
      exact (isLinearForm_iff_isHomogeneous _).2
        (((isLinearForm_iff_isHomogeneous _).1 hℓy_lin).sub
          ((isLinearForm_iff_isHomogeneous _).1 hℓx_lin))
    · simp only [↓reduceIte]; exact hℓy_lin
  have hli := linearIndependent_linearSubst_X hA
  have hℓx_ne : ℓx ≠ 0 := hli.ne_zero (etIdxX n i)
  have hℓy_ne : ℓy ≠ 0 := hli.ne_zero (etIdxY n i)
  have hℓ2_ne : ℓ2 ≠ 0 := by
    intro h0
    have heq : ℓy + ℓx = 0 := by simpa [ℓ2, ℓy, ℓx] using h0
    have := (Fintype.linearIndependent_iff.1 hli)
      (fun j => if j = etIdxY n i ∨ j = etIdxX n i then 1 else 0) (by
        rw [← Finset.sum_subset (Finset.subset_univ ({etIdxY n i, etIdxX n i} : Finset _))]
        · rw [Finset.sum_pair (etIdxY_ne_etIdxX n i i)]; simpa using heq
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]) (etIdxY n i)
    simp at this
  have hℓ3_ne : ℓ3 ≠ 0 := by
    dsimp only [ℓ3]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
      intro h0
      have := (Fintype.linearIndependent_iff.1 hli)
        (fun j => if j = etIdxY n i then 1 else if j = etIdxX n i then -1 else 0) (by
          rw [← Finset.sum_subset (Finset.subset_univ ({etIdxY n i, etIdxX n i} : Finset _))]
          · rw [Finset.sum_pair (etIdxY_ne_etIdxX n i i)]
            simp only [(etIdxY_ne_etIdxX n i i).symm, ↓reduceIte, one_smul, neg_smul]
            rw [← sub_eq_add_neg]; exact h0
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [hj.1, hj.2]) (etIdxY n i)
      simp at this
    · simp only [↓reduceIte]; exact hℓy_ne
  have hpow_ge1 : ∀ (ℓ : MvPolynomial (Fin (2 * n + 1)) F) (c : F) (d : ℕ),
      IsLinearForm ℓ → ℓ ≠ 0 → 1 ≤ polySparsity ((ℓ + C c) ^ d) := by
    intro ℓ c d hℓ hne
    have hne_aff : ℓ + C c ≠ 0 := by
      intro h0
      have hdeg := congrArg (MvPolynomial.homogeneousComponent 1) h0
      rw [map_add, map_zero, MvPolynomial.homogeneousComponent_of_mem
        ((isLinearForm_iff_isHomogeneous _).1 hℓ),
        MvPolynomial.homogeneousComponent_eq_zero' 1 (C c) (fun m hm => by
          rw [MvPolynomial.support_C] at hm
          split_ifs at hm with hc0
          · simp at hm
          · rw [Finset.mem_singleton.1 hm]; simp), add_zero] at hdeg
      exact hne hdeg
    rw [polySparsity_eq_card_support]
    exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (pow_ne_zero d hne_aff))
  have hpow_nontriv : ∀ (ℓ : MvPolynomial (Fin (2 * n + 1)) F) (c : F) (d : ℕ),
      IsLinearForm ℓ → ℓ ≠ 0 → GoodBinomDeg F d →
      (c ≠ 0 ∨ 2 ≤ polySparsity ℓ) → d + 1 ≤ polySparsity ((ℓ + C c) ^ d) := by
    intro ℓ c d hℓ hne hgd hnt
    rcases hnt with hc | hsp2
    · exact polySparsity_affineForm_pow_ge hℓ hne hc hgd
    · by_cases hc : c = 0
      · subst hc; rw [map_zero, add_zero]
        exact polySparsity_linearForm_ge_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp2) hgd
      · exact polySparsity_affineForm_pow_ge hℓ hne hc hgd
  have hq1_pos := hpow_ge1 ℓx bx d₂ hℓx_lin hℓx_ne
  have hq2_pos := hpow_ge1 ℓ2 b2 d₃ hℓ2_lin hℓ2_ne
  have hq3_pos := hpow_ge1 ℓ3 b3 d₃ hℓ3_lin hℓ3_ne
  rw [hq1_eq, hq2_eq, hq3_eq]
  -- Case split on whether `(ℓx, bx)` is nontrivial, then whether both `(ℓ2, b2)` & `(ℓ3, b3)` are.
  by_cases hx_nt : bx ≠ 0 ∨ 2 ≤ polySparsity ℓx
  · have h1 := hpow_nontriv ℓx bx d₂ hℓx_lin hℓx_ne hg2 hx_nt
    exact ⟨by omega, fun hlt => by omega⟩
  · push Not at hx_nt
    obtain ⟨hbx0, hℓx_le1⟩ := hx_nt
    have hℓx_sp1 : polySparsity ℓx = 1 := by
      have : 1 ≤ polySparsity ℓx := by
        rw [polySparsity_eq_card_support]
        exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓx_ne)
      omega
    obtain ⟨v, α, hα, hℓx_eq⟩ := hℓx_lin.eq_C_mul_X_of_polySparsity_eq_one hℓx_sp1
    by_cases h23_nt : (b2 ≠ 0 ∨ 2 ≤ polySparsity ℓ2) ∧ (b3 ≠ 0 ∨ 2 ≤ polySparsity ℓ3)
    · have h2 := hpow_nontriv ℓ2 b2 d₃ hℓ2_lin hℓ2_ne hg3 h23_nt.1
      have h3 := hpow_nontriv ℓ3 b3 d₃ hℓ3_lin hℓ3_ne hg3 h23_nt.2
      exact ⟨by omega, fun hlt => by omega⟩
    · -- At least one of `(ℓ2, b2)` or `(ℓ3, b3)` is trivial (constant = 0 and sparsity = 1).
      have h2_or_3 : (b2 = 0 ∧ polySparsity ℓ2 = 1) ∨ (b3 = 0 ∧ polySparsity ℓ3 = 1) := by
        rw [not_and_or] at h23_nt
        rcases h23_nt with h2 | h3
        · push Not at h2
          left
          have : 1 ≤ polySparsity ℓ2 := by
            rw [polySparsity_eq_card_support]
            exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓ2_ne)
          exact ⟨h2.1, by omega⟩
        · push Not at h3
          right
          have : 1 ≤ polySparsity ℓ3 := by
            rw [polySparsity_eq_card_support]
            exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓ3_ne)
          exact ⟨h3.1, by omega⟩
      -- In either case, `by_ = 0`, and the OTHER one has sparsity ≥ 2 (by linear independence).
      have hby0 : by_ = 0 := by
        rcases h2_or_3 with ⟨hb20, _⟩ | ⟨hb30, _⟩
        · dsimp only [b2] at hb20; rw [hbx0, add_zero] at hb20; exact hb20
        · dsimp only [b3] at hb30
          cases h2 : isChar2
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, hbx0, sub_zero] at hb30; exact hb30
          · simp only [h2, ↓reduceIte] at hb30; exact hb30
      -- Helper: if `ℓ = C β * X w + C γ * (C α * X v)` with `ℓ` and `C α * X v` linearly
      -- independent (`α, β, γ ≠ 0`), then `w ≠ v` and `polySparsity ℓ = 2`.
      have hsp_pair : ∀ (w : Fin (2 * n + 1)) (β γ : F), β ≠ 0 → γ ≠ 0 → w ≠ v →
          polySparsity (C β * X w + C γ * (C α * X v)) = 2 := by
        intro w β γ hβ hγ hwv
        rw [← mul_assoc, ← map_mul]
        have hdisj : Disjoint (C β * X w : MvPolynomial (Fin (2 * n + 1)) F).support
            (C (γ * α) * X v).support := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one,
            MvPolynomial.support_monomial, MvPolynomial.support_monomial]
          simp only [hβ, mul_ne_zero hγ hα, ↓reduceIte, Finset.disjoint_singleton]
          intro h
          have := congrArg (fun f : Fin (2 * n + 1) →₀ ℕ => f w) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hwv] at this
        rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          polySparsity_monomial_of_ne_zero _ hβ,
          polySparsity_monomial_of_ne_zero _ (mul_ne_zero hγ hα)]
      rcases h2_or_3 with ⟨_, hsp2⟩ | ⟨_, hsp3⟩
      · obtain ⟨w, β, hβ, hℓ2_eq⟩ := hℓ2_lin.eq_C_mul_X_of_polySparsity_eq_one hsp2
        have hℓy_eq : ℓy = C β * X w - C α * X v := by
          have : ℓy + ℓx = ℓ2 := by simp [ℓ2, ℓy, ℓx]
          rw [hℓx_eq, hℓ2_eq] at this
          exact eq_sub_of_add_eq this
        have hwv : w ≠ v := by
          intro heq; subst heq
          have hdep : (α : F) • ℓy + (α - β) • ℓx = 0 := by
            rw [hℓy_eq, hℓx_eq]
            simp only [Algebra.smul_def, algebraMap_eq, map_sub]; ring
          have := (Fintype.linearIndependent_iff.1 hli)
            (fun j => if j = etIdxY n i then α else if j = etIdxX n i then α - β else 0) (by
              rw [← Finset.sum_subset (Finset.subset_univ ({etIdxY n i, etIdxX n i} : Finset _))]
              · rw [Finset.sum_pair (etIdxY_ne_etIdxX n i i)]
                simpa [etIdxY_ne_etIdxX, (etIdxY_ne_etIdxX n i i).symm] using hdep
              · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                simp [hj.1, hj.2]) (etIdxY n i)
          simp [hα] at this
        have hℓ3_sp2 : 2 ≤ polySparsity ℓ3 := by
          cases h2 : isChar2
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar
            have hℓ3_form : ℓ3 = C β * X w + C (-2 : F) * (C α * X v) := by
              dsimp only [ℓ3]
              simp only [h2, Bool.false_eq_true, ↓reduceIte, map_sub]
              change ℓy - ℓx = _
              rw [hℓy_eq, hℓx_eq, map_neg, map_ofNat]; ring
            rw [hℓ3_form, hsp_pair w β (-2) hβ (neg_ne_zero.2 hchar) hwv]
          · have hℓ3_form : ℓ3 = C β * X w + C (-1 : F) * (C α * X v) := by
              dsimp only [ℓ3]
              simp only [h2, ↓reduceIte]
              change ℓy = _
              rw [hℓy_eq, map_neg, map_one]; ring
            rw [hℓ3_form, hsp_pair w β (-1) hβ (neg_ne_zero.2 one_ne_zero) hwv]
        have h3 := hpow_nontriv ℓ3 b3 d₃ hℓ3_lin hℓ3_ne hg3 (Or.inr hℓ3_sp2)
        refine ⟨by omega, fun _ => ⟨hbx0, hby0, v, w, α, β, ?_, hα, hβ, hℓx_eq, ?_⟩⟩
        · exact !isChar2
        · cases h2 : isChar2
          · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, map_neg, map_one]
            rw [hℓy_eq]; ring
          · simp only [h2, ↓reduceIte] at hchar
            have hneg1 : (-1 : F) = 1 := by
              have h11 : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using hchar
              exact eq_of_sub_eq_zero (by linear_combination -h11)
            have hneg1P : (-1 : MvPolynomial (Fin (2 * n + 1)) F) = 1 := by
              rw [← map_one C, ← map_neg C, hneg1, map_one]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_one, one_mul]
            rw [hℓy_eq, sub_eq_add_neg, ← neg_one_mul, hneg1P, one_mul]
      · obtain ⟨w, β, hβ, hℓ3_eq⟩ := hℓ3_lin.eq_C_mul_X_of_polySparsity_eq_one hsp3
        have hℓy_eq : ℓy = C β * X w +
            C (if isChar2 then (0 : F) else 1) * (C α * X v) := by
          dsimp only [ℓ3] at hℓ3_eq
          cases h2 : isChar2
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, map_sub] at hℓ3_eq ⊢
            change ℓy - ℓx = _ at hℓ3_eq
            rw [hℓx_eq] at hℓ3_eq
            rw [map_one, one_mul]
            exact eq_add_of_sub_eq hℓ3_eq
          · simp only [h2, ↓reduceIte] at hℓ3_eq ⊢
            rw [map_zero, zero_mul, add_zero]
            exact hℓ3_eq
        have hwv : w ≠ v := by
          intro heq; subst heq
          have hdep : (α : F) • ℓy - (β + (if isChar2 then (0 : F) else 1) * α) • ℓx = 0 := by
            rw [hℓy_eq, hℓx_eq]
            simp only [Algebra.smul_def, algebraMap_eq, map_add, map_mul]; ring
          have := (Fintype.linearIndependent_iff.1 hli)
            (fun j => if j = etIdxY n i then α
              else if j = etIdxX n i then -(β + (if isChar2 then (0 : F) else 1) * α) else 0) (by
              rw [← Finset.sum_subset (Finset.subset_univ ({etIdxY n i, etIdxX n i} : Finset _))]
              · rw [Finset.sum_pair (etIdxY_ne_etIdxX n i i)]
                simp only [(etIdxY_ne_etIdxX n i i).symm, ↓reduceIte, neg_smul]
                simpa [sub_eq_add_neg] using hdep
              · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                simp [hj.1, hj.2]) (etIdxY n i)
          simp [hα] at this
        have hℓ2_sp2 : 2 ≤ polySparsity ℓ2 := by
          have hℓ2_form : ℓ2 = C β * X w +
              C (if isChar2 then (1 : F) else 2) * (C α * X v) := by
            have h2add : ℓ2 = ℓy + ℓx := by simp [ℓ2, ℓy, ℓx]
            rw [h2add, hℓy_eq, hℓx_eq]
            cases isChar2 <;> simp [map_ofNat]; ring
          have hγ : (if isChar2 then (1 : F) else 2) ≠ 0 := by
            cases h2 : isChar2
            · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢; exact hchar
            · simp
          rw [hℓ2_form, hsp_pair w β _ hβ hγ hwv]
        have h2 := hpow_nontriv ℓ2 b2 d₃ hℓ2_lin hℓ2_ne hg3 (Or.inr hℓ2_sp2)
        refine ⟨by omega, fun _ => ⟨hbx0, hby0, v, w, α, β, isChar2, hα, hβ, hℓx_eq, ?_⟩⟩
        cases h2 : isChar2 <;> simp [h2, hℓy_eq]


end AffineReductionAnalysis

end Papers.arxiv_2410_12251
