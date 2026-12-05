module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10536.Defs
public import Papers.arxiv_2410_10536.ThreeDimAlgebras
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Independence

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Subalgebra Criterion and Projective Duality for 3-Dimensional Lie Algebras

Formalizes the quadratic criterion (equation `\eqref{xt1}`) and projective duality for
three-dimensional Lie algebras from Sections 2, 4, and 5 of:

* Zhikhareva Ekaterina Sergeevna,
  *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*,
  `arXiv:2410.10536` (2024).

For a three-dimensional Lie algebra `Bianchi3 K S hS` with structure matrix `S` (`⁅u, v⁆ =
S *ᵥ (u ⨯₃ v)`), two linearly independent vectors `α, β ∈ K³` span a two-dimensional Lie
subalgebra if and only if `det ![α, β, ⁅α, β⁆] = 0`, which equals the quadratic form
`subalgebraQuad S M := M ⬝ᵥ (S *ᵥ M)` evaluated on the normal vector `M = α ⨯₃ β` (equation
`\eqref{xt1}`).

Using the cofactor/cross-product duality on ordered triples of non-collinear points in
`ℙ K (Fin 3 → K)`, we prove:
1. `mem_span_pair_bracket_iff_subalgebraQuad`: for linearly independent `α, β`,
   `⁅α, β⁆ ∈ span {α, β}` iff `subalgebraQuad S (α.val ⨯₃ β.val) = 0`.
2. `admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad`: `Bianchi3 K S hS`
   admits a Nijenhuis eigenbasis if and only if there exist three linearly independent vectors
   `M₀, M₁, M₂ ∈ K³` satisfying `subalgebraQuad S (M i) = 0`.
3. `projDualEquiv`: the exact projective-duality bijection between rescaling-equivalence classes
   of Nijenhuis eigenbases of `Bianchi3 K S hS` and ordered triples of non-collinear points in
   `ℙ K (Fin 3 → K)` lying on the projective locus `{[M] | subalgebraQuad S M = 0}`.
4. Explicit formulas for `subalgebraQuad` on all real and complex Bianchi algebras
   ($\mathfrak{a}_{3,2}$–$\mathfrak{a}_{3,8}$ and $\mathfrak{b}_{3,2}$–$\mathfrak{b}_{3,6}$),
   matching the tables in Sections 4 and 5 verbatim.

## Main declarations

* `Papers.arxiv_2410_10536.subalgebraQuad`: the quadratic form `M ⬝ᵥ (S *ᵥ M)` of `\eqref{xt1}`.
* `Papers.arxiv_2410_10536.mem_span_pair_bracket_iff_subalgebraQuad`.
* `Papers.arxiv_2410_10536.admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad`.
* `Papers.arxiv_2410_10536.IsNonCollinearTriple`, `Papers.arxiv_2410_10536.projSubalgebraLocus`,
  `Papers.arxiv_2410_10536.ProjNijenhuisModuli`, `Papers.arxiv_2410_10536.projDualEquiv`.
* `Papers.arxiv_2410_10536.subalgebraQuad_matHeis`, `subalgebraQuad_matSO3`,
  `subalgebraQuad_matSL2`, `subalgebraQuad_matTypeV`, `subalgebraQuad_matTypeIV`,
  `subalgebraQuad_matTypeVII`, `subalgebraQuad_matTypeVI`.

## Source correspondence

* Section 4 (`\label{sec4}`, `main.tex:274-314`): `subalgebraQuad`,
  `mem_span_pair_bracket_iff_subalgebraQuad`,
  `admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad`, and the table of
  quadratic equations for `A32`–`A38`.
* Section 5 (`\label{sec5}`, `main.tex:348-360`): the table of quadratic equations for `B32`–`B36`.
* Section 2 (`main.tex:195-209`): projective moduli space bijection `projDualEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_10536

open Matrix
open scoped Matrix LinearAlgebra.Projectivization

/-! ### 1. The Quadratic Subalgebra Form (Equation (2)) -/

section QuadForm

variable {K : Type*} [CommRing K]

/-- The homogeneous quadratic form of equation `\eqref{xt1}` (`main.tex:290-295`):
`subalgebraQuad S M = M ⬝ᵥ (S *ᵥ M)`.
Writing `S i j` for the structure constants (`S i 0 = c^i_{23}`, `S i 1 = c^i_{31}`,
`S i 2 = c^i_{12}`), this expands verbatim to
`M₁² c¹₂₃ + M₂² c²₃₁ + M₃² c³₁₂ + M₁ M₂ (c¹₃₁ + c²₂₃) + M₂ M₃ (c²₁₂ + c³₃₁)`
`+ M₁ M₃ (c¹₁₂ + c³₂₃)`. -/
def subalgebraQuad (S : Matrix (Fin 3) (Fin 3) K) (M : Fin 3 → K) : K :=
  M ⬝ᵥ (S *ᵥ M)

/-- Definitional unfolding of `subalgebraQuad`. -/
theorem subalgebraQuad_def (S : Matrix (Fin 3) (Fin 3) K) (M : Fin 3 → K) :
    subalgebraQuad S M = M ⬝ᵥ (S *ᵥ M) := by
  rfl

/-- Expanded form of `subalgebraQuad` matching equation `\eqref{xt1}` (`main.tex:290-295`) term by
term. -/
theorem subalgebraQuad_expand (S : Matrix (Fin 3) (Fin 3) K) (M : Fin 3 → K) :
    subalgebraQuad S M =
      M 0 ^ 2 * S 0 0 + M 1 ^ 2 * S 1 1 + M 2 ^ 2 * S 2 2 +
      M 0 * M 1 * (S 0 1 + S 1 0) +
      M 1 * M 2 * (S 1 2 + S 2 1) +
      M 0 * M 2 * (S 0 2 + S 2 0) := by
  simp only [subalgebraQuad_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Homogeneity of degree `2` of `subalgebraQuad`: scaling `M` by `c` scales `subalgebraQuad`
by `c ^ 2`. -/
@[simp]
theorem subalgebraQuad_smul (S : Matrix (Fin 3) (Fin 3) K) (c : K) (M : Fin 3 → K) :
    subalgebraQuad S (c • M) = c ^ 2 * subalgebraQuad S M := by
  simp only [subalgebraQuad_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The triple product `det (Matrix.of ![α, β, S *ᵥ (α ⨯₃ β)])` equals
`subalgebraQuad S (α ⨯₃ β)`. -/
theorem det_bracket_eq_subalgebraQuad (S : Matrix (Fin 3) (Fin 3) K) (α β : Fin 3 → K) :
    Matrix.det (Matrix.of ![α, β, S *ᵥ (α ⨯₃ β)]) = subalgebraQuad S (α ⨯₃ β) := by
  have h : Matrix.det (Matrix.of ![α, β, S *ᵥ (α ⨯₃ β)]) =
      (α ⨯₃ β) ⬝ᵥ (S *ᵥ (α ⨯₃ β)) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, cross_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  exact h

/-! ### Explicit Table of Quadratic Forms for All Bianchi Algebras (Sections 4 & 5) -/

/-- For $\mathfrak{a}_{3,1}$ / $\mathfrak{b}_{3,1}$ (Abelian): `Q(M) = 0`. -/
@[simp] theorem subalgebraQuad_matAbelian (M : Fin 3 → K) :
    subalgebraQuad (matAbelian K) M = 0 := by
  simp [subalgebraQuad_def, matAbelian_def]

/-- For $\mathfrak{a}_{3,2}$ / $\mathfrak{b}_{3,2}$ (Heisenberg): `Q(M) = M₁²`. -/
@[simp] theorem subalgebraQuad_matHeis (M : Fin 3 → K) :
    subalgebraQuad (matHeis K) M = M 0 ^ 2 := by
  rw [subalgebraQuad_expand]; simp

/-- For $\mathfrak{a}_{3,3}$ / $\mathfrak{b}_{3,3}$ ($\mathfrak{so}(3)$):
`Q(M) = M₁² + M₂² + M₃²`. -/
@[simp] theorem subalgebraQuad_matSO3 (M : Fin 3 → K) :
    subalgebraQuad (matSO3 K) M = M 0 ^ 2 + M 1 ^ 2 + M 2 ^ 2 := by
  rw [subalgebraQuad_expand]; simp [matSO3_def]

/-- For $\mathfrak{a}_{3,4}$ ($\mathfrak{sl}(2, \mathbb{R})$): `Q(M) = M₁² + M₂² - M₃²`. -/
@[simp] theorem subalgebraQuad_matSL2 (M : Fin 3 → K) :
    subalgebraQuad (matSL2 K) M = M 0 ^ 2 + M 1 ^ 2 - M 2 ^ 2 := by
  rw [subalgebraQuad_expand]; simp; ring

/-- For $\mathfrak{a}_{3,5}$ / $\mathfrak{b}_{3,4}$ (Type V): `Q(M) = 0` (no condition). -/
@[simp] theorem subalgebraQuad_matTypeV (M : Fin 3 → K) :
    subalgebraQuad (matTypeV K) M = 0 := by
  rw [subalgebraQuad_expand]; simp

/-- For $\mathfrak{a}_{3,6}$ / $\mathfrak{b}_{3,5}$ (Type IV): `Q(M) = M₃²`. -/
@[simp] theorem subalgebraQuad_matTypeIV (M : Fin 3 → K) :
    subalgebraQuad (matTypeIV K) M = M 2 ^ 2 := by
  rw [subalgebraQuad_expand]; simp

/-- For $\mathfrak{a}_{3,7}(a)$ / $\mathfrak{b}_{3,6}(a)$ (Type VII): `Q(M) = M₂² + M₃²`. -/
@[simp] theorem subalgebraQuad_matTypeVII (a : K) (M : Fin 3 → K) :
    subalgebraQuad (matTypeVII a) M = M 1 ^ 2 + M 2 ^ 2 := by
  rw [subalgebraQuad_expand]; simp

/-- For $\mathfrak{a}_{3,8}(b)$ (Type VI): `Q(M) = M₂² - M₃²`. -/
@[simp] theorem subalgebraQuad_matTypeVI (b : K) (M : Fin 3 → K) :
    subalgebraQuad (matTypeVI b) M = M 1 ^ 2 - M 2 ^ 2 := by
  rw [subalgebraQuad_expand]; simp; ring

end QuadForm

/-! ### 2. Linear Independence, Cofactor Cross-Product Duality, and Criterion -/

section FieldCriterion

variable {K : Type*} [Field K]

/-- Linear independence of three vectors in `Fin 3 → K` is equivalent to nonvanishing
determinant. -/
theorem linearIndependent_fin3_iff_det_ne_zero (v : Fin 3 → Fin 3 → K) :
    LinearIndependent K v ↔ Matrix.det (Matrix.of v) ≠ 0 := by
  have h1 : LinearIndependent K v ↔ LinearIndependent K (Matrix.of v).row := Iff.rfl
  rw [h1, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- For linearly independent `u, v : Fin 3 → K` and any `w : Fin 3 → K`, `w ∈ span {u, v}` if
and only if `det (Matrix.of ![u, v, w]) = 0` (equivalently `(u ⨯₃ v) ⬝ᵥ w = 0`). -/
theorem mem_span_pair_iff_det_eq_zero {u v w : Fin 3 → K}
    (huv : LinearIndependent K ![u, v]) :
    w ∈ Submodule.span K ({u, v} : Set (Fin 3 → K)) ↔
      Matrix.det (Matrix.of ![u, v, w]) = 0 := by
  constructor
  · intro hw
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · intro hdet
    by_contra hnot
    have hli3 : LinearIndependent K ![u, v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        have hw_mem : w ∈ Submodule.span K ({u, v} : Set (Fin 3 → K)) := by
          have hw_eq : w = (-(g 2)⁻¹ * g 0) • u + (-(g 2)⁻¹ * g 1) • v := by
            have h1 : g 2 • w = -(g 0 • u + g 1 • v) := eq_neg_of_add_eq_zero_right hg
            calc
              w = (g 2)⁻¹ • (g 2 • w) := by rw [inv_smul_smul₀ h2]
              _ = (g 2)⁻¹ • -(g 0 • u + g 1 • v) := by rw [h1]
              _ = _ := by simp [smul_neg, smul_add, smul_smul]; abel
          rw [hw_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        exact hnot hw_mem
      rw [hg2, zero_smul, add_zero] at hg
      have h01 := (Fintype.linearIndependent_iff.mp huv) ![g 0, g 1] (by
        simpa [Fin.sum_univ_two] using hg)
      intro i; fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hg2
    have hne : Matrix.det (Matrix.of ![u, v, w]) ≠ 0 :=
      (linearIndependent_fin3_iff_det_ne_zero ![u, v, w]).mp hli3
    exact hne hdet

/-- **Equation (2) criterion** (`main.tex:285-298`): In `Bianchi3 K S hS`, for linearly
independent `α, β`, we have `⁅α, β⁆ ∈ span {α, β}` if and only if
`subalgebraQuad S (α.val ⨯₃ β.val) = 0`. -/
theorem mem_span_pair_bracket_iff_subalgebraQuad {S : Matrix (Fin 3) (Fin 3) K}
    {hS : IsJacobiMatrix S} {α β : Bianchi3 K S hS}
    (hαβ : LinearIndependent K ![α, β]) :
    ⁅α, β⁆ ∈ Submodule.span K ({α, β} : Set (Bianchi3 K S hS)) ↔
      subalgebraQuad S (α.val ⨯₃ β.val) = 0 := by
  have hli_val : LinearIndependent K ![α.val, β.val] := by
    have hcomp := hαβ.map' (Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap
      (LinearEquiv.ker (Bianchi3.equivFun (S := S) (hS := hS)))
    convert hcomp using 1
    ext i; fin_cases i <;> simp
  have hmem_iff : ⁅α, β⁆ ∈ Submodule.span K ({α, β} : Set (Bianchi3 K S hS)) ↔
      ⁅α, β⁆.val ∈ Submodule.span K ({α.val, β.val} : Set (Fin 3 → K)) := by
    simp only [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨a, b, congrArg Bianchi3.val hab⟩
    · rintro ⟨a, b, hab⟩
      exact ⟨a, b, Bianchi3.ext hab⟩
  rw [hmem_iff, mem_span_pair_iff_det_eq_zero hli_val, Bianchi3.val_bracket,
    det_bracket_eq_subalgebraQuad]

/-- The dual (cofactor) triple of vectors associated to `v : Fin 3 → Fin 3 → K`:
`(v 1 ⨯₃ v 2, v 2 ⨯₃ v 0, v 0 ⨯₃ v 1)`. -/
def dualTriple (v : Fin 3 → Fin 3 → K) : Fin 3 → Fin 3 → K :=
  ![v 1 ⨯₃ v 2, v 2 ⨯₃ v 0, v 0 ⨯₃ v 1]

/-- Evaluation of `dualTriple` at index `0`. -/
@[simp] theorem dualTriple_zero (v : Fin 3 → Fin 3 → K) : dualTriple v 0 = v 1 ⨯₃ v 2 := by rfl
/-- Evaluation of `dualTriple` at index `1`. -/
@[simp] theorem dualTriple_one (v : Fin 3 → Fin 3 → K) : dualTriple v 1 = v 2 ⨯₃ v 0 := by rfl
/-- Evaluation of `dualTriple` at index `2`. -/
@[simp] theorem dualTriple_two (v : Fin 3 → Fin 3 → K) : dualTriple v 2 = v 0 ⨯₃ v 1 := by rfl

/-- Double cofactor identity: `dualTriple (dualTriple v) i = det (of v) • v i`. -/
theorem dualTriple_dualTriple (v : Fin 3 → Fin 3 → K) (i : Fin 3) :
    dualTriple (dualTriple v) i = Matrix.det (Matrix.of v) • v i := by
  ext j
  rw [Pi.smul_apply, smul_eq_mul, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dualTriple_zero, dualTriple_one,
      dualTriple_two, cross_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Determinant of the cofactor triple: `det (of (dualTriple v)) = (det (of v)) ^ 2`. -/
theorem det_dualTriple (v : Fin 3 → Fin 3 → K) :
    Matrix.det (Matrix.of (dualTriple v)) = Matrix.det (Matrix.of v) ^ 2 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, dualTriple_zero, dualTriple_one, dualTriple_two, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `dualTriple` preserves linear independence of 3-tuples in `Fin 3 → K`. -/
theorem linearIndependent_dualTriple_iff (v : Fin 3 → Fin 3 → K) :
    LinearIndependent K (dualTriple v) ↔ LinearIndependent K v := by
  rw [linearIndependent_fin3_iff_det_ne_zero, linearIndependent_fin3_iff_det_ne_zero,
    det_dualTriple, ne_eq, sq_eq_zero_iff]

/-- A basis `b` of `Bianchi3 K S hS` is a Nijenhuis eigenbasis if and only if each of its three
cofactor normal vectors `dualTriple (fun i ↦ (b i).val) k` satisfies `subalgebraQuad S = 0`. -/
theorem isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad {S : Matrix (Fin 3) (Fin 3) K}
    {hS : IsJacobiMatrix S} (b : Module.Basis (Fin 3) K (Bianchi3 K S hS)) :
    IsNijenhuisEigenbasis b ↔
      ∀ k : Fin 3, subalgebraQuad S (dualTriple (fun i ↦ (b i).val) k) = 0 := by
  have hpair : ∀ i j : Fin 3, i ≠ j → LinearIndependent K ![b i, b j] := by
    intro i j hij
    have hinj : Function.Injective (fun m : Fin 2 ↦ if m = 0 then i else j) := by
      intro m₁ m₂ hm
      fin_cases m₁ <;> fin_cases m₂
      · rfl
      · exact absurd hm hij
      · exact absurd hm.symm hij
      · rfl
    convert b.linearIndependent.comp _ hinj using 1
    ext m; fin_cases m <;> rfl
  rw [isNijenhuisEigenbasis_def]
  constructor
  · intro hb k
    fin_cases k
    · exact (mem_span_pair_bracket_iff_subalgebraQuad (hpair 1 2 (by decide))).mp (hb 1 2)
    · exact (mem_span_pair_bracket_iff_subalgebraQuad (hpair 2 0 (by decide))).mp (hb 2 0)
    · exact (mem_span_pair_bracket_iff_subalgebraQuad (hpair 0 1 (by decide))).mp (hb 0 1)
  · intro hq i j
    fin_cases i <;> fin_cases j
    · rw [lie_self]; exact Submodule.zero_mem _
    · exact (mem_span_pair_bracket_iff_subalgebraQuad (hpair 0 1 (by decide))).mpr (hq 2)
    · have h20 := (mem_span_pair_bracket_iff_subalgebraQuad (hpair 2 0 (by decide))).mpr (hq 1)
      rw [← lie_skew, Set.pair_comm]
      exact Submodule.neg_mem _ h20
    · have h01 := (mem_span_pair_bracket_iff_subalgebraQuad (hpair 0 1 (by decide))).mpr (hq 2)
      rw [← lie_skew, Set.pair_comm]
      exact Submodule.neg_mem _ h01
    · rw [lie_self]; exact Submodule.zero_mem _
    · exact (mem_span_pair_bracket_iff_subalgebraQuad (hpair 1 2 (by decide))).mpr (hq 0)
    · exact (mem_span_pair_bracket_iff_subalgebraQuad (hpair 2 0 (by decide))).mpr (hq 1)
    · have h12 := (mem_span_pair_bracket_iff_subalgebraQuad (hpair 1 2 (by decide))).mpr (hq 0)
      rw [← lie_skew, Set.pair_comm]
      exact Submodule.neg_mem _ h12
    · rw [lie_self]; exact Submodule.zero_mem _

/-- **Main 3-dimensional existence criterion** (Section 4, `main.tex:300-301`; Section 5,
`main.tex:349`): `Bianchi3 K S hS` admits a Nijenhuis eigenbasis if and only if there exist three
linearly independent solutions `M : Fin 3 → Fin 3 → K` to `subalgebraQuad S (M k) = 0`. -/
theorem admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad
    {S : Matrix (Fin 3) (Fin 3) K} {hS : IsJacobiMatrix S} :
    AdmitsNijenhuisEigenbasis K (Bianchi3 K S hS) ↔
      ∃ M : Fin 3 → Fin 3 → K, LinearIndependent K M ∧ ∀ k : Fin 3, subalgebraQuad S (M k) = 0 := by
  have hdim : Module.finrank K (Bianchi3 K S hS) = 3 := Bianchi3.finrank_eq_three
  rw [admitsNijenhuisEigenbasis_def]
  constructor
  · rintro ⟨b0, hb0⟩
    let b : Module.Basis (Fin 3) K (Bianchi3 K S hS) := b0.reindex (finCongr hdim)
    have hb : IsNijenhuisEigenbasis b := by
      rw [isNijenhuisEigenbasis_def] at hb0 ⊢
      intro i j
      simpa [b, Module.Basis.reindex_apply] using
        hb0 ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    let v : Fin 3 → Fin 3 → K := fun i ↦ (b i).val
    have hv : LinearIndependent K v := by
      have hcomp := b.linearIndependent.map'
        (Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap
        (LinearEquiv.ker (Bianchi3.equivFun (S := S) (hS := hS)))
      have heq : (⇑(Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap ∘ ⇑b) = v :=
        funext fun i ↦ Bianchi3.equivFun_apply (b i)
      rwa [heq] at hcomp
    exact ⟨dualTriple v, (linearIndependent_dualTriple_iff v).mpr hv,
      (isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad b).mp hb⟩
  · rintro ⟨M, hMli, hMq⟩
    let v : Fin 3 → Fin 3 → K := dualTriple M
    have hv : LinearIndependent K v := (linearIndependent_dualTriple_iff M).mpr hMli
    let bFun : Module.Basis (Fin 3) K (Fin 3 → K) :=
      basisOfLinearIndependentOfCardEqFinrank hv
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    let b : Module.Basis (Fin 3) K (Bianchi3 K S hS) := bFun.map Bianchi3.equivFun.symm
    have hb_val : ∀ i, (b i).val = v i := fun i ↦ by
      simp [b, bFun]
    have hb_nij : IsNijenhuisEigenbasis b := by
      rw [isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad]
      intro k
      have hfun : (fun i ↦ (b i).val) = v := funext hb_val
      rw [hfun, show dualTriple v k = Matrix.det (Matrix.of M) • M k from
        dualTriple_dualTriple M k, subalgebraQuad_smul, hMq k, mul_zero]
    refine ⟨b.reindex (finCongr hdim.symm), ?_⟩
    rw [isNijenhuisEigenbasis_def] at hb_nij ⊢
    intro i j
    simpa [Module.Basis.reindex_apply] using hb_nij ((finCongr hdim.symm).symm i)
      ((finCongr hdim.symm).symm j)

/-! ### 3. Projective Moduli Space of Nijenhuis Eigenbases (Section 2, `main.tex:195-209`) -/

/-- Three points `p : Fin 3 → ℙ K (Fin 3 → K)` in the projective plane are *non-collinear*
if and only if they are projectively independent (equivalently `¬ Projectivization.IsCollinear
(Set.range p)`). -/
def IsNonCollinearTriple (p : Fin 3 → ℙ K (Fin 3 → K)) : Prop :=
  Projectivization.Independent p

/-- Equivalence between `IsNonCollinearTriple p` and `¬ Projectivization.IsCollinear (Set.range p)`
in `ℙ K (Fin 3 → K)`. -/
theorem isNonCollinearTriple_iff_not_isCollinear (p : Fin 3 → ℙ K (Fin 3 → K)) :
    IsNonCollinearTriple p ↔ ¬ Projectivization.IsCollinear (Set.range p) := by
  rw [IsNonCollinearTriple, Projectivization.independent_iff, Projectivization.IsCollinear_iff]
  constructor
  · intro hli ⟨M, _, hfin, hsub⟩
    have hmem : ∀ i : Fin 3, Projectivization.rep (p i) ∈ M.submodule := by
      intro i
      have hi : p i ∈ M := hsub ⟨i, rfl⟩
      have hmk : Projectivization.mk K (Projectivization.rep (p i))
          (Projectivization.rep_ne_zero (p i)) ∈ M.submodule.projectivization := by
        simpa [Projectivization.mk_rep, Projectivization.Subspace.submodule.symm_apply_apply] using
          hi
      exact (Submodule.mk_mem_projectivization_iff M.submodule _).mp hmk
    have hle : Submodule.span K (Set.range (Projectivization.rep ∘ p)) ≤ M.submodule :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    have h3 : Module.finrank K (Submodule.span K (Set.range (Projectivization.rep ∘ p))) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hle_fin := Submodule.finrank_mono hle
    omega
  · intro hnot
    by_contra hdep
    let W : Submodule K (Fin 3 → K) := Submodule.span K (Set.range (Projectivization.rep ∘ p))
    have hfin_lt : Module.finrank K W < 3 := by
      by_contra hge
      push Not at hge
      have hle : Module.finrank K W ≤ 3 :=
        (Submodule.finrank_le (W : Submodule K (Fin 3 → K))).trans_eq
          (Module.finrank_fin_fun K)
      have heq : Module.finrank K W = 3 := le_antisymm hle hge
      have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun])
      have hli : LinearIndependent K (Projectivization.rep ∘ p) :=
        linearIndependent_of_top_le_span_of_card_eq_finrank
          (by change ⊤ ≤ W; rw [htop]) (by rw [Fintype.card_fin, Module.finrank_fin_fun])
      exact hdep hli
    apply hnot
    refine ⟨W.projectivization, inferInstance, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      omega
    · rintro _ ⟨i, rfl⟩
      have hmem : Projectivization.rep (p i) ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hmk : Projectivization.mk K (Projectivization.rep (p i))
          (Projectivization.rep_ne_zero (p i)) ∈ W.projectivization :=
        (Submodule.mk_mem_projectivization_iff W _).mpr hmem
      simpa [Projectivization.mk_rep] using hmk

/-- Well-defined vanishing of the homogeneous quadratic form `subalgebraQuad S` on a projective
point `q ∈ ℙ K (Fin 3 → K)`. -/
def projQuadVanishes (S : Matrix (Fin 3) (Fin 3) K) (q : ℙ K (Fin 3 → K)) : Prop :=
  subalgebraQuad S (Projectivization.rep q) = 0

/-- `projQuadVanishes S (mk K v hv)` holds if and only if `subalgebraQuad S v = 0`. -/
@[simp]
theorem projQuadVanishes_mk (S : Matrix (Fin 3) (Fin 3) K) {v : Fin 3 → K} (hv : v ≠ 0) :
    projQuadVanishes S (Projectivization.mk K v hv) ↔ subalgebraQuad S v = 0 := by
  rw [projQuadVanishes]
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← hu, Units.smul_def, subalgebraQuad_smul]
  have hu0 : (u : K) ^ 2 ≠ 0 := pow_ne_zero 2 u.ne_zero
  exact mul_eq_zero_iff_left hu0

/-- The projective locus `{q : ℙ K (Fin 3 → K) | subalgebraQuad S q = 0}`. -/
def projSubalgebraLocus (S : Matrix (Fin 3) (Fin 3) K) : Set (ℙ K (Fin 3 → K)) :=
  {q | projQuadVanishes S q}

/-- Rescaling-equivalence classes of ordered bases of `Bianchi3 K S hS` that are Nijenhuis
eigenbases, represented concretely as ordered triples of non-collinear points
`p : Fin 3 → ℙ K (Fin 3 → K)` whose representatives form a Nijenhuis eigenbasis. -/
def ProjNijenhuisModuli {S : Matrix (Fin 3) (Fin 3) K} (_hS : IsJacobiMatrix S) : Type _ :=
  {p : Fin 3 → ℙ K (Fin 3 → K) //
    IsNonCollinearTriple p ∧
      ∀ k : Fin 3, subalgebraQuad S (dualTriple (Projectivization.rep ∘ p) k) = 0}

/-- Non-collinear triples of projective points lying on the quadratic locus
`projSubalgebraLocus S`. -/
def ProjQuadTriples (S : Matrix (Fin 3) (Fin 3) K) : Type _ :=
  {q : Fin 3 → ℙ K (Fin 3 → K) //
    IsNonCollinearTriple q ∧ ∀ k : Fin 3, q k ∈ projSubalgebraLocus S}

/-- Setoid of rescaling equivalence on Nijenhuis eigenbases of `Bianchi3 K S hS`. -/
def nijenhuisBasisRescaleSetoid {S : Matrix (Fin 3) (Fin 3) K} (hS : IsJacobiMatrix S) :
    Setoid {b : Module.Basis (Fin 3) K (Bianchi3 K S hS) // IsNijenhuisEigenbasis b} where
  r b₁ b₂ := RescaleEquiv b₁.1 b₂.1
  iseqv :=
    ⟨fun b ↦ (equivalence_rescaleEquiv 3).refl b.1,
     fun h ↦ (equivalence_rescaleEquiv 3).symm h,
     fun h₁ h₂ ↦ (equivalence_rescaleEquiv 3).trans h₁ h₂⟩

/-- Rescaling-equivalence classes of Nijenhuis eigenbases of `Bianchi3 K S hS` are in canonical
bijection with `ProjNijenhuisModuli hS`. -/
noncomputable def quotientRescaleEquivProjNijenhuisModuli {S : Matrix (Fin 3) (Fin 3) K}
    (hS : IsJacobiMatrix S) :
    Quotient (nijenhuisBasisRescaleSetoid hS) ≃ ProjNijenhuisModuli hS := by
  have hne : ∀ (b : Module.Basis (Fin 3) K (Bianchi3 K S hS)) (i : Fin 3), (b i).val ≠ 0 := by
    intro b i h0
    exact b.ne_zero i (Bianchi3.ext h0)
  let toFun_aux : {b : Module.Basis (Fin 3) K (Bianchi3 K S hS) // IsNijenhuisEigenbasis b} →
      ProjNijenhuisModuli hS := fun ⟨b, hb⟩ ↦
    ⟨fun i ↦ Projectivization.mk K (b i).val (hne b i),
      by
        have hli : LinearIndependent K (fun i ↦ (b i).val) := by
          have hcomp := b.linearIndependent.map'
            (Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap
            (LinearEquiv.ker (Bianchi3.equivFun (S := S) (hS := hS)))
          have heq : (⇑(Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap ∘ ⇑b) =
              fun i ↦ (b i).val :=
            funext fun i ↦ Bianchi3.equivFun_apply (b i)
          rwa [heq] at hcomp
        exact Projectivization.Independent.mk _ (hne b) hli,
      by
        intro k
        have hq := (isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad b).mp hb k
        choose u hu using fun i : Fin 3 ↦
          Projectivization.exists_smul_eq_mk_rep K (b i).val (hne b i)
        have hdual_scale : ∀ m : Fin 3,
            ∃ c : K, dualTriple (Projectivization.rep ∘ fun i ↦
              Projectivization.mk K (b i).val (hne b i)) m =
              c • dualTriple (fun i ↦ (b i).val) m := by
          intro m
          fin_cases m
          · refine ⟨(u 1 : K) * (u 2 : K), ?_⟩
            change (Projectivization.rep (Projectivization.mk K (b 1).val (hne b 1))) ⨯₃
              (Projectivization.rep (Projectivization.mk K (b 2).val (hne b 2))) = _
            rw [← hu 1, ← hu 2, Units.smul_def, Units.smul_def, LinearMap.map_smul₂, map_smul,
              smul_smul]
            rfl
          · refine ⟨(u 2 : K) * (u 0 : K), ?_⟩
            change (Projectivization.rep (Projectivization.mk K (b 2).val (hne b 2))) ⨯₃
              (Projectivization.rep (Projectivization.mk K (b 0).val (hne b 0))) = _
            rw [← hu 2, ← hu 0, Units.smul_def, Units.smul_def, LinearMap.map_smul₂, map_smul,
              smul_smul]
            rfl
          · refine ⟨(u 0 : K) * (u 1 : K), ?_⟩
            change (Projectivization.rep (Projectivization.mk K (b 0).val (hne b 0))) ⨯₃
              (Projectivization.rep (Projectivization.mk K (b 1).val (hne b 1))) = _
            rw [← hu 0, ← hu 1, Units.smul_def, Units.smul_def, LinearMap.map_smul₂, map_smul,
              smul_smul]
            rfl
        obtain ⟨c, hc⟩ := hdual_scale k
        rw [hc, subalgebraQuad_smul, hq, mul_zero]⟩
  let invFun_aux : ProjNijenhuisModuli hS → Quotient (nijenhuisBasisRescaleSetoid hS) :=
    fun ⟨p, hp_ind, hp_q⟩ ↦
      let hli : LinearIndependent K (Projectivization.rep ∘ p) :=
        Projectivization.independent_iff.mp hp_ind
      let bFun : Module.Basis (Fin 3) K (Fin 3 → K) :=
        basisOfLinearIndependentOfCardEqFinrank hli
          (by rw [Fintype.card_fin, Module.finrank_fin_fun])
      let b : Module.Basis (Fin 3) K (Bianchi3 K S hS) := bFun.map Bianchi3.equivFun.symm
      have hb : IsNijenhuisEigenbasis b := by
        rw [isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad]
        intro k
        have hfun : (fun i ↦ (b i).val) = Projectivization.rep ∘ p := by
          ext i j; simp [b, bFun]
        rw [hfun]
        exact hp_q k
      Quotient.mk (nijenhuisBasisRescaleSetoid hS) ⟨b, hb⟩
  refine
    { toFun := Quotient.lift toFun_aux ?_
      invFun := invFun_aux
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hrel
    change RescaleEquiv b₁ b₂ at hrel
    rw [rescaleEquiv_def] at hrel
    obtain ⟨c, hc⟩ := hrel
    apply Subtype.ext
    funext i
    simp only [toFun_aux]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨(c i)⁻¹, ?_⟩
    have hci : (b₂ i).val = (c i : K) • (b₁ i).val := by
      have h1 := congrArg Bianchi3.val (hc i)
      exact h1.trans (Bianchi3.val_smul (c i : K) (b₁ i))
    change (((c i)⁻¹ : Kˣ) : K) • (b₂ i).val = (b₁ i).val
    rw [hci, smul_smul, Units.inv_mul, one_smul]
  · intro q
    refine Quotient.inductionOn q fun ⟨b, hb⟩ ↦ ?_
    apply Quotient.sound
    change RescaleEquiv _ b
    rw [rescaleEquiv_def]
    choose u hu using fun i : Fin 3 ↦
      Projectivization.exists_smul_eq_mk_rep K (b i).val (hne b i)
    refine ⟨fun i ↦ (u i)⁻¹, fun i ↦ ?_⟩
    apply Bianchi3.ext
    let p_b : Fin 3 → ℙ K (Fin 3 → K) := fun j ↦ Projectivization.mk K (b j).val (hne b j)
    have hp_ind : IsNonCollinearTriple p_b := by
      have hli : LinearIndependent K (fun j ↦ (b j).val) := by
        have hcomp := b.linearIndependent.map'
          (Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap
          (LinearEquiv.ker (Bianchi3.equivFun (S := S) (hS := hS)))
        have heq : (⇑(Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap ∘ ⇑b) =
            fun j ↦ (b j).val :=
          funext fun j ↦ Bianchi3.equivFun_apply (b j)
        rwa [heq] at hcomp
      exact Projectivization.Independent.mk _ (hne b) hli
    let bFun' : Module.Basis (Fin 3) K (Fin 3 → K) :=
      basisOfLinearIndependentOfCardEqFinrank (Projectivization.independent_iff.mp hp_ind)
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    let b' : Module.Basis (Fin 3) K (Bianchi3 K S hS) :=
      bFun'.map (Bianchi3.equivFun (S := S) (hS := hS)).symm
    have hbv : (b' i).val = Projectivization.rep (p_b i) := by
      simp [b', bFun']
    have hsmul_val : (b i).val = (((u i)⁻¹ : Kˣ) : K) • (b' i).val := by
      rw [hbv, ← hu i, ← Units.smul_def, inv_smul_smul]
    exact hsmul_val.trans (Bianchi3.val_smul _ _).symm
  · rintro ⟨p, hp_ind, hp_q⟩
    apply Subtype.ext
    funext i
    let bFun' : Module.Basis (Fin 3) K (Fin 3 → K) :=
      basisOfLinearIndependentOfCardEqFinrank (Projectivization.independent_iff.mp hp_ind)
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    let b' : Module.Basis (Fin 3) K (Bianchi3 K S hS) :=
      bFun'.map (Bianchi3.equivFun (S := S) (hS := hS)).symm
    change Projectivization.mk K (b' i).val (hne b' i) = p i
    have hval : (b' i).val = Projectivization.rep (p i) := by
      simp [b', bFun']
    have hmk_eq : Projectivization.mk K (b' i).val (hne b' i) =
        Projectivization.mk K (Projectivization.rep (p i))
          (Projectivization.rep_ne_zero (p i)) := by
      congr 1
    rw [hmk_eq, Projectivization.mk_rep]

/-- **Projective duality bijection** (Sections 2 & 4, `main.tex:199-209`, `main.tex:296-302`):
for any 3-dimensional Lie algebra `Bianchi3 K S hS`, the projective moduli space
`ProjNijenhuisModuli hS` of Nijenhuis eigenbases (up to rescaling) is in canonical one-to-one
correspondence with `ProjQuadTriples S`, the ordered triples of non-collinear points in
`ℙ K (Fin 3 → K)` lying on the projective locus `{[M] | subalgebraQuad S M = 0}`. -/
noncomputable def projDualEquiv {S : Matrix (Fin 3) (Fin 3) K} (hS : IsJacobiMatrix S) :
    ProjNijenhuisModuli hS ≃ ProjQuadTriples S := by
  have hdual_ne : ∀ (p : Fin 3 → ℙ K (Fin 3 → K)), IsNonCollinearTriple p →
      ∀ k : Fin 3, dualTriple (Projectivization.rep ∘ p) k ≠ 0 := by
    intro p hp k
    have hli : LinearIndependent K (dualTriple (Projectivization.rep ∘ p)) :=
      (linearIndependent_dualTriple_iff _).mpr (Projectivization.independent_iff.mp hp)
    exact hli.ne_zero k
  let dualMap : ∀ (p : Fin 3 → ℙ K (Fin 3 → K)), IsNonCollinearTriple p →
      Fin 3 → ℙ K (Fin 3 → K) :=
    fun p hp k ↦ Projectivization.mk K (dualTriple (Projectivization.rep ∘ p) k) (hdual_ne p hp k)
  have hdual_ind : ∀ (p : Fin 3 → ℙ K (Fin 3 → K)) (hp : IsNonCollinearTriple p),
      IsNonCollinearTriple (dualMap p hp) := by
    intro p hp
    have hli : LinearIndependent K (dualTriple (Projectivization.rep ∘ p)) :=
      (linearIndependent_dualTriple_iff _).mpr (Projectivization.independent_iff.mp hp)
    exact Projectivization.Independent.mk _ (hdual_ne p hp) hli
  have hdual_invol : ∀ (p : Fin 3 → ℙ K (Fin 3 → K)) (hp : IsNonCollinearTriple p),
      dualMap (dualMap p hp) (hdual_ind p hp) = p := by
    intro p hp
    funext k
    have hli : LinearIndependent K (Projectivization.rep ∘ p) :=
      Projectivization.independent_iff.mp hp
    have hdet_ne : Matrix.det (Matrix.of (Projectivization.rep ∘ p)) ≠ 0 :=
      (linearIndependent_fin3_iff_det_ne_zero _).mp hli
    choose u hu using fun i : Fin 3 ↦
      Projectivization.exists_smul_eq_mk_rep K
        (dualTriple (Projectivization.rep ∘ p) i) (hdual_ne p hp i)
    have hrep_eq : ∀ i : Fin 3,
        Projectivization.rep (dualMap p hp i) =
          (u i : K) • dualTriple (Projectivization.rep ∘ p) i :=
      fun i ↦ (hu i).symm
    have hscale : ∃ c : Kˣ,
        dualTriple (Projectivization.rep ∘ dualMap p hp) k =
          (c : K) • Projectivization.rep (p k) := by
      have hdetu : IsUnit (Matrix.det (Matrix.of (Projectivization.rep ∘ p))) :=
        isUnit_iff_ne_zero.mpr hdet_ne
      fin_cases k
      · refine ⟨u 1 * u 2 * hdetu.unit, ?_⟩
        change (Projectivization.rep (dualMap p hp 1)) ⨯₃
            (Projectivization.rep (dualMap p hp 2)) =
          ((u 1 * u 2 * hdetu.unit : Kˣ) : K) • Projectivization.rep (p 0)
        rw [hrep_eq 1, hrep_eq 2, LinearMap.map_smul₂, map_smul, smul_smul]
        have hdd := dualTriple_dualTriple (Projectivization.rep ∘ p) 0
        rw [dualTriple_zero] at hdd
        rw [hdd, smul_smul]
        simp [Units.val_mul]
      · refine ⟨u 2 * u 0 * hdetu.unit, ?_⟩
        change (Projectivization.rep (dualMap p hp 2)) ⨯₃
            (Projectivization.rep (dualMap p hp 0)) =
          ((u 2 * u 0 * hdetu.unit : Kˣ) : K) • Projectivization.rep (p 1)
        rw [hrep_eq 2, hrep_eq 0, LinearMap.map_smul₂, map_smul, smul_smul]
        have hdd := dualTriple_dualTriple (Projectivization.rep ∘ p) 1
        rw [dualTriple_one] at hdd
        rw [hdd, smul_smul]
        simp [Units.val_mul, mul_comm]
      · refine ⟨u 0 * u 1 * hdetu.unit, ?_⟩
        change (Projectivization.rep (dualMap p hp 0)) ⨯₃
            (Projectivization.rep (dualMap p hp 1)) =
          ((u 0 * u 1 * hdetu.unit : Kˣ) : K) • Projectivization.rep (p 2)
        rw [hrep_eq 0, hrep_eq 1, LinearMap.map_smul₂, map_smul, smul_smul]
        have hdd := dualTriple_dualTriple (Projectivization.rep ∘ p) 2
        rw [dualTriple_two] at hdd
        rw [hdd, smul_smul]
        simp [Units.val_mul]
    obtain ⟨c, hc⟩ := hscale
    rw [← Projectivization.mk_rep (p k)]
    change Projectivization.mk K (dualTriple (Projectivization.rep ∘ dualMap p hp) k) _ =
      Projectivization.mk K (Projectivization.rep (p k)) _
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨c, by simpa [Units.smul_def] using hc.symm⟩
  refine
    { toFun := fun ⟨p, hp, hq⟩ ↦
        ⟨dualMap p hp, hdual_ind p hp, fun k ↦ by
          change projQuadVanishes S (Projectivization.mk K _ _)
          rw [projQuadVanishes_mk]
          exact hq k⟩
      invFun := fun ⟨q, hq_ind, hq_loc⟩ ↦
        ⟨dualMap q hq_ind, hdual_ind q hq_ind, fun k ↦ by
          have hinv := congrFun (hdual_invol q hq_ind) k
          have hloc : projQuadVanishes S (q k) := hq_loc k
          rw [← hinv] at hloc
          exact (projQuadVanishes_mk S _).mp hloc⟩
      left_inv := fun ⟨p, hp, _⟩ ↦ Subtype.ext (hdual_invol p hp)
      right_inv := fun ⟨q, hq, _⟩ ↦ Subtype.ext (hdual_invol q hq) }

end FieldCriterion

end Papers.arxiv_2410_10536
