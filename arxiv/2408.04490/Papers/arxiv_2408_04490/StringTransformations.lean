module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Kumar, Harshdeep Singh, Indivar
   Gupta, Ashok Ji Gupta, "Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of
   Operation", arXiv:2408.04490 (v1), https://arxiv.org/abs/2408.04490. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.Enumeration
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Quasigroup Preliminaries and String Transformations

Formalization of Section `\ref{sec:prelims}` of Kumar, Singh, Gupta, and Gupta,
*"Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation"*
(`arXiv:2408.04490v1`):

1. **Quasigroups and Parastrophe (`\ref{eq:parastropheofQ}`)**: quasigroup operation
   `quasigroupOp`, left-division parastrophe `quasigroupParastrophe`, left/right cancellation
   identities, and the bundled parastrophe `parastropheLatinSquare` via
   `LatinSquare.ofIsLatinRectangle`.
2. **Order-5 Example (`\ref{table:quasigroup}`)**: explicit order-`5` quasigroup
   `table1Quasigroup` and its parastrophe `table1Parastrophe` on `Fin 5` (shifting `{1, …, 5}`
   to `Fin 5`), verification that `table1Parastrophe` coincides with `table1Quasigroup.ldiv`,
   and proof that `table1Quasigroup` is non-associative.
3. **Latin Square Enumeration and Bounds (`\ref{eq:latinsquare}`, `\ref{eq:lainsquare1}`,
   `\ref{eq:boundsonlatinsquare}`, `\ref{table:latinsquare}`)**: specializations of the Shao–Wei
   inclusion–exclusion formulas, Dénes–Keedwell lower bound, Brégman–Minc upper bound, and
   exact small-order counts `L(1) = 1`, `L(2) = 2`, `L(3) = 12`, `L(4) = 576` from
   `PaperLib.Combinatorics.LatinSquare.Enumeration`.
4. **The $\mathfrak{e}$- and $\mathfrak{d}$-Transformations (`\ref{def:e-transformation}`,
   `\ref{def:d-transformation}`)**: definitions of `eStep`, `xorTail` (with explicit equivalence
   `xorTailEquiv` over any `[AddCommGroup Q]` and involutivity `xorTail_involutive` in
   characteristic `2`, instantiated on `Fin k → ZMod 2`), `eFold`, `eVecAux`, `eVec`, `eTransform`,
   `eTransformText`, `gStep`, `dFold`, the literal `dTransformLit`, and the repaired `gVecAux`,
   `dVec`, `dTransform`, `dTransformText`.
5. **Inversion and Permutation Theorem (`\ref{thm:useofstringtrans}`)**: proof in Lean with
   standard Lean axioms that `dTransform` and `eTransform` are mutual inverses (both on the text
   component and on the chained state vector) for every `L : LatinSquare Q`, `n > 0`, `l : ℕ`,
   `α γ : Fin l → Q`, and `β : Fin n → Q`, inducing mutually inverse permutations
   `eTransformTextPerm` and `dTransformTextPerm` of `Fin l → Q`.

## Main declarations

- `quasigroupOp`, `quasigroupParastrophe`, `quasigroup_parastrophe_iff`,
  `quasigroup_parastrophe_left_inv`, `quasigroup_parastrophe_right_inv`,
  `parastropheLatinSquare`.
- `table1Quasigroup`, `table1Parastrophe`, `table1Parastrophe_eq_ldiv`,
  `table1Quasigroup_not_associative`.
- `shaoWei_latinSquare_count`, `shaoWei_latinRectangle_count`, `denesKeedwell_latinSquare_lower`,
  `bregman_latinSquare_upper`, `bregman_latinSquare_upper_rpow`, `latinSquare_count_one`,
  `latinSquare_count_two`, `latinSquare_count_three`, `latinSquare_count_four`.
- `eStep`, `xorTail`, `xorTailEquiv`, `xorTail_involutive`, `xorTail_involutive_fin_zmod2`,
  `eFold`, `eVecAux`, `eVec`, `eTransform`, `eTransformText`.
- `gStep`, `dFold`, `gVecAuxLit`, `dVecLit`, `dTransformLit`, `dTransformLit_counterexample`,
  `gVecAux`, `dVec`, `dTransform`, `dTransformText`.
- `dTransform_eTransform`, `eTransform_dTransform`, `dTransform_eTransform_pair`,
  `eTransform_dTransform_pair`, `dTransformText_eTransformText`, `eTransformText_dTransformText`,
  `eTransformTextPerm`, `dTransformTextPerm`, `dTransformTextPerm_eq_symm`.

## Source correspondence

Section `\label{sec:prelims}` (`interactnlmsample.tex`):
- `\label{eq:parastropheofQ}`: `quasigroupOp`, `quasigroupParastrophe`,
  `quasigroup_parastrophe_iff`, `quasigroup_parastrophe_left_inv`,
  `quasigroup_parastrophe_right_inv`, `parastropheLatinSquare`.
- `\label{table:quasigroup}`: `table1Quasigroup`, `table1Parastrophe`,
  `table1Parastrophe_eq_ldiv`, `table1Quasigroup_not_associative`.
- `\label{eq:latinsquare}`, `\label{eq:lainsquare1}`: `shaoWei_latinSquare_count`,
  `shaoWei_latinRectangle_count`.
- `\label{eq:boundsonlatinsquare}`: `denesKeedwell_latinSquare_lower`, `bregman_latinSquare_upper`,
  `bregman_latinSquare_upper_rpow`.
- `\label{table:latinsquare}`: `latinSquare_count_one`, `latinSquare_count_two`,
  `latinSquare_count_three`, `latinSquare_count_four` (covering orders `1` through `4`; orders
  `5` through `10` are tabulated literature values in the source).
- `\label{def:e-transformation}`: `eStep`, `xorTail`,
  `xorTailEquiv`, `xorTail_involutive`, `eFold`, `eVecAux`, `eVec`, `eTransform`,
  `eTransformText`.
- `\label{def:d-transformation}`: `gStep`, `dFold`, `gVecAuxLit`,
  `dVecLit`, `dTransformLit`, `gVecAux`, `dVec`, `dTransform`, `dTransformText`.
- `\label{thm:useofstringtrans}`: `dTransform_eTransform`, `eTransform_dTransform`,
  `dTransform_eTransform_pair`, `eTransform_dTransform_pair`, `dTransformText_eTransformText`,
  `eTransformText_dTransformText`, `eTransformTextPerm`, `dTransformTextPerm`,
  `dTransformTextPerm_eq_symm`.

## Formalization Notes

- **Erratum 1 (`\label{def:d-transformation}`, Eq. `\ref{eq:d-stringtrans}`)**: In
  `arXiv:2408.04490v1` (`interactnlmsample.tex`, line 544), item `(ii)` of Definition
  `\ref{def:d-transformation}` prints the component formula for $g_c^n(b_1 b_2 \dots b_n)$ as
  $d_{n-i+1} = G_{b_n} \circ G_{b_{n-1}} \circ \dots \circ G_{b_{n-i+1}}(c)$ for
  $i = \overline{1, n}$ (and writes $d_1 d_2 \dots d_m$ in place of $d_1 d_2 \dots d_n$).
  Under that literal formula (`gVecAuxLit` / `dTransformLit`), $d_n = G_{b_n}(c)$ rather than $c$
  and the composition order of $G_{b_j}$ is reversed, so `dTransformLit` fails to invert
  `eTransform` on multi-block messages (`dTransformLit_counterexample` exhibits a concrete
  counterexample on `Q = Fin 1 → ZMod 2` with `L = LatinSquare.add Q`, `l = 2`, `n = 2`,
  `β = ![0, 1]`, and `α = ![0, 0]`). In Section `\ref{dec_sub}` (Decryption algorithm, lines
  791–798), the paper's own decryption pseudocode computes $u_n = c$ and
  $u_{i-1} = b_i \backslash u_i$ for $i = n$ down to $2$, i.e.
  $u_{n-i+1} = (G_{b_{n-i+2}} \circ \dots \circ G_{b_n})(c)$, which `gVecAux` formalizes and
  under which `\label{thm:useofstringtrans}` holds unconditionally for all `n > 0`.
-/

namespace Papers.arxiv_2408_04490

@[expose] public section

/-! ### Quasigroup Operations and Parastrophy -/

section QuasigroupParastrophe

/-- The quasigroup binary operation `x * y = L x y` induced by a `LatinSquare Q`. -/
def quasigroupOp {Q : Type*} (L : LatinSquare Q) (x y : Q) : Q :=
  L x y

/-- Definitional unfolding of `quasigroupOp`. -/
lemma quasigroupOp_def {Q : Type*} (L : LatinSquare Q) (x y : Q) :
    quasigroupOp L x y = L x y :=
  rfl

/-- Evaluating `quasigroupOp L` at `(x, y)` returns `L x y`. -/
@[simp, grind =]
lemma quasigroupOp_apply {Q : Type*} (L : LatinSquare Q) (x y : Q) :
    quasigroupOp L x y = L x y :=
  rfl

/-- The parastrophe (adjoint) quasigroup operation `x \ z = L.ldiv x z` of `L`. -/
noncomputable def quasigroupParastrophe {Q : Type*} (L : LatinSquare Q) (x z : Q) : Q :=
  L.ldiv x z

/-- Definitional unfolding of `quasigroupParastrophe`. -/
lemma quasigroupParastrophe_def {Q : Type*} (L : LatinSquare Q) (x z : Q) :
    quasigroupParastrophe L x z = L.ldiv x z :=
  rfl

/-- Evaluating `quasigroupParastrophe L` at `(x, z)` returns `L.ldiv x z`. -/
@[simp, grind =]
lemma quasigroupParastrophe_apply {Q : Type*} (L : LatinSquare Q) (x z : Q) :
    quasigroupParastrophe L x z = L.ldiv x z :=
  rfl

/-- Defining equivalence `x * y = z ↔ x \ z = y` of the quasigroup parastrophe. -/
theorem quasigroup_parastrophe_iff {Q : Type*} (L : LatinSquare Q) (x y z : Q) :
    quasigroupOp L x y = z ↔ quasigroupParastrophe L x z = y :=
  L.ldiv_eq_iff.symm

/-- Left cancellation identity `x \ (x * y) = y` for a quasigroup and its parastrophe. -/
theorem quasigroup_parastrophe_left_inv {Q : Type*} (L : LatinSquare Q) (x y : Q) :
    quasigroupParastrophe L x (quasigroupOp L x y) = y :=
  L.ldiv_apply x y

/-- Right cancellation identity `x * (x \ y) = y` for a quasigroup and its parastrophe. -/
theorem quasigroup_parastrophe_right_inv {Q : Type*} (L : LatinSquare Q) (x y : Q) :
    quasigroupOp L x (quasigroupParastrophe L x y) = y :=
  L.apply_ldiv x y

/-- Unique right-solvability in a quasigroup: for all `a, b : Q`, there exists a unique `x : Q`
with `quasigroupOp L a x = b`. -/
theorem quasigroup_existsUnique_right {Q : Type*} (L : LatinSquare Q) (a b : Q) :
    ∃! x : Q, quasigroupOp L a x = b :=
  (L.row_bijective a).existsUnique b

/-- Unique left-solvability in a quasigroup: for all `a, b : Q`, there exists a unique `y : Q`
with `quasigroupOp L y a = b`. -/
theorem quasigroup_existsUnique_left {Q : Type*} (L : LatinSquare Q) (a b : Q) :
    ∃! y : Q, quasigroupOp L y a = b :=
  (L.col_bijective a).existsUnique b

/-- Every row and column of the left-division parastrophe table `L.ldiv` is injective. -/
theorem isLatinRectangle_quasigroupParastrophe {Q : Type*} (L : LatinSquare Q) :
    IsLatinRectangle (quasigroupParastrophe L) := by
  refine ⟨fun x ↦ (L.ldiv_bijective x).injective, fun z x₁ x₂ h ↦ ?_⟩
  have h₁ : L x₁ (L.ldiv x₁ z) = z := L.apply_ldiv x₁ z
  have h₂ : L x₂ (L.ldiv x₂ z) = z := L.apply_ldiv x₂ z
  change L.ldiv x₁ z = L.ldiv x₂ z at h
  rw [h] at h₁
  exact L.col_injective (L.ldiv x₂ z) (h₁.trans h₂.symm)

/-- The parastrophe `(Q, \)` of a finite quasigroup `(Q, *)` packaged as a `LatinSquare Q`. -/
noncomputable def parastropheLatinSquare {Q : Type*} [Finite Q] (L : LatinSquare Q) :
    LatinSquare Q :=
  LatinSquare.ofIsLatinRectangle (isLatinRectangle_quasigroupParastrophe L)

/-- Definitional unfolding of `parastropheLatinSquare`. -/
lemma parastropheLatinSquare_def {Q : Type*} [Finite Q] (L : LatinSquare Q) :
    parastropheLatinSquare L =
      LatinSquare.ofIsLatinRectangle (isLatinRectangle_quasigroupParastrophe L) :=
  rfl

/-- Evaluating `parastropheLatinSquare L` at `(x, z)` returns `L.ldiv x z`. -/
@[simp, grind =]
lemma parastropheLatinSquare_apply {Q : Type*} [Finite Q] (L : LatinSquare Q) (x z : Q) :
    parastropheLatinSquare L x z = L.ldiv x z :=
  rfl

/-- `parastropheLatinSquare L` coincides with the `(1 2)`-parastrophe `LatinSquare.parastrophy`
from `PaperLib.Combinatorics.LatinSquare.Basic`. -/
theorem parastropheLatinSquare_eq_parastrophy {Q : Type*} [Finite Q] (L : LatinSquare Q) :
    parastropheLatinSquare L = LatinSquare.parastrophy (Equiv.swap 1 2) L := by
  ext x z
  rw [parastropheLatinSquare_apply, LatinSquare.parastrophy_swap_one_two_apply]

end QuasigroupParastrophe

/-! ### Order-5 Quasigroup and Parastrophe Example -/

section OrderFiveExample

/-- Explicit `5 × 5` Cayley table for the order-`5` quasigroup `(Q, *)` shifted to `Fin 5`. -/
def table1QuasigroupTable : Fin 5 → Fin 5 → Fin 5 :=
  ![ ![0, 1, 2, 3, 4],
     ![1, 0, 3, 4, 2],
     ![2, 4, 0, 1, 3],
     ![3, 2, 4, 0, 1],
     ![4, 3, 1, 2, 0] ]

/-- Explicit `5 × 5` Cayley table for the order-`5` parastrophe `(Q, \)` shifted to `Fin 5`. -/
def table1ParastropheTable : Fin 5 → Fin 5 → Fin 5 :=
  ![ ![0, 1, 2, 3, 4],
     ![1, 0, 4, 2, 3],
     ![2, 3, 0, 4, 1],
     ![3, 4, 1, 0, 2],
     ![4, 2, 3, 1, 0] ]

/-- The order-`5` quasigroup `(Q, *)` on `Fin 5` (obtained by shifting `{1, …, 5}` to
`{0, …, 4}`). -/
def table1Quasigroup : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩ :
    IsLatinRectangle table1QuasigroupTable)

/-- Definitional unfolding of `table1Quasigroup`. -/
lemma table1Quasigroup_def :
    table1Quasigroup =
      LatinSquare.ofIsLatinRectangle (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩ :
        IsLatinRectangle table1QuasigroupTable) :=
  rfl

/-- Evaluating `table1Quasigroup` at `(i, j)` returns `table1QuasigroupTable i j`. -/
@[simp, grind =]
lemma table1Quasigroup_apply (i j : Fin 5) :
    table1Quasigroup i j = table1QuasigroupTable i j :=
  rfl

/-- The parastrophe `(Q, \)` of `table1Quasigroup` on `Fin 5`. -/
def table1Parastrophe : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩ :
    IsLatinRectangle table1ParastropheTable)

/-- Definitional unfolding of `table1Parastrophe`. -/
lemma table1Parastrophe_def :
    table1Parastrophe =
      LatinSquare.ofIsLatinRectangle (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩ :
        IsLatinRectangle table1ParastropheTable) :=
  rfl

/-- Evaluating `table1Parastrophe` at `(i, j)` returns `table1ParastropheTable i j`. -/
@[simp, grind =]
lemma table1Parastrophe_apply (i j : Fin 5) :
    table1Parastrophe i j = table1ParastropheTable i j :=
  rfl

/-- The explicit parastrophe table `table1Parastrophe` coincides with `table1Quasigroup.ldiv`
at every entry `(x, z) : Fin 5 × Fin 5`. -/
theorem table1Parastrophe_eq_ldiv :
    ∀ x z : Fin 5, table1Parastrophe x z = table1Quasigroup.ldiv x z := by
  intro x z
  rw [eq_comm, LatinSquare.ldiv_eq_iff]
  revert x z
  decide

/-- As a bundled `LatinSquare (Fin 5)`, `table1Parastrophe` equals
`parastropheLatinSquare table1Quasigroup`. -/
theorem table1Parastrophe_eq_parastropheLatinSquare :
    table1Parastrophe = parastropheLatinSquare table1Quasigroup := by
  refine LatinSquare.ext fun x z ↦ ?_
  rw [table1Parastrophe_eq_ldiv, parastropheLatinSquare_apply]

/-- `table1Quasigroup` is reduced (normalized) at `0 : Fin 5`. -/
theorem table1Quasigroup_isReducedAt_zero : table1Quasigroup.IsReducedAt 0 :=
  (LatinSquare.isReducedAt_iff).mpr ⟨by decide, by decide⟩

/-- The quasigroup `table1Quasigroup` is non-associative:
`(1 * 2) * 4 = 1 ≠ 4 = 1 * (2 * 4)` in `Fin 5`. -/
theorem table1Quasigroup_not_associative :
    ∃ a b c : Fin 5,
      table1Quasigroup (table1Quasigroup a b) c ≠
        table1Quasigroup a (table1Quasigroup b c) :=
  ⟨1, 2, 4, by decide⟩

end OrderFiveExample

/-! ### Latin Square Enumeration and Bounds Specialization -/

section EnumerationAndBounds

/-- **Shao–Wei Formula for Latin Squares**: for every `n : ℕ`,
`L(n) = n! ∑_{A ∈ {0, 1}^{n × n}} (-1)^{τ_0(A)} choose(perm(A), n)`. -/
theorem shaoWei_latinSquare_count (n : ℕ) :
    (LatinSquare.squareCount (Fin n) : ℤ) =
      (n.factorial : ℤ) * ∑ A : Matrix (Fin n) (Fin n) (Fin 2),
        (-1 : ℤ) ^ A.zeroEntryCount *
          (Nat.choose (A.map fun x ↦ (x : ℕ)).permanent n : ℤ) :=
  LatinSquare.shaoWei_squareCount n

/-- **Shao–Wei Formula for Latin Rectangles**: for `0 < k` (in particular `0 < k ≤ n`),
`L(k × n) = n! ∑_{A ∈ {0, 1}^{k × n}} (-1)^{τ_0(A)} choose(perm(A), n)`. -/
theorem shaoWei_latinRectangle_count {k n : ℕ} (hk : 0 < k) :
    (LatinSquare.rectCount k n : ℤ) =
      (n.factorial : ℤ) * ∑ A : Matrix (Fin k) (Fin n) (Fin 2),
        (-1 : ℤ) ^ A.zeroEntryCount *
          (Nat.choose (A.map fun x ↦ (x : ℕ)).rectPermanent n : ℤ) :=
  LatinSquare.shaoWei_rectCount hk

/-- **Dénes–Keedwell Lower Bound**: `(n!)^{2n} / n^{n^2} ≤ L(n)` for all `n ≥ 1`. -/
theorem denesKeedwell_latinSquare_lower {n : ℕ} (hn : 0 < n) :
    ((n.factorial : ℝ) ^ (2 * n)) / (n : ℝ) ^ (n ^ 2) ≤ (LatinSquare.squareCount (Fin n) : ℝ) :=
  LatinSquare.denesKeedwell_lower_bound hn

/-- **Brégman–Minc Upper Bound**: `L(n) ≤ ∏_{j=1}^n (j!)^{n/j}` for all `n : ℕ`,
expressed via `Real.bregmanWeight j = (j!)^{1/j}`. -/
theorem bregman_latinSquare_upper (n : ℕ) :
    (LatinSquare.squareCount (Fin n) : ℝ) ≤ ∏ j ∈ Finset.Icc 1 n, (Real.bregmanWeight j) ^ n :=
  LatinSquare.bregman_upper_bound n

/-- **Brégman–Minc Upper Bound** written directly with real powers `(j!)^{(n : ℝ) / j}`. -/
theorem bregman_latinSquare_upper_rpow (n : ℕ) :
    (LatinSquare.squareCount (Fin n) : ℝ) ≤
      ∏ j ∈ Finset.Icc 1 n, (j.factorial : ℝ) ^ ((n : ℝ) / (j : ℝ)) := by
  refine (bregman_latinSquare_upper n).trans_eq (Finset.prod_congr rfl fun j hj ↦ ?_)
  have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
  rw [Real.bregmanWeight_of_pos hj_pos, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]

/-- Exact count of Latin squares of order `1`: `L(1) = 1`. -/
theorem latinSquare_count_one : LatinSquare.squareCount (Fin 1) = 1 :=
  LatinSquare.squareCount_fin_one

/-- Exact count of Latin squares of order `2`: `L(2) = 2`. -/
theorem latinSquare_count_two : LatinSquare.squareCount (Fin 2) = 2 :=
  LatinSquare.squareCount_fin_two

/-- Exact count of Latin squares of order `3`: `L(3) = 12`. -/
theorem latinSquare_count_three : LatinSquare.squareCount (Fin 3) = 12 :=
  LatinSquare.squareCount_fin_three

/-- Exact count of Latin squares of order `4`: `L(4) = 576`. -/
theorem latinSquare_count_four : LatinSquare.squareCount (Fin 4) = 576 :=
  LatinSquare.squareCount_fin_four

end EnumerationAndBounds

/-! ### The $\mathfrak{e}$-Transformation -/

section ETransformation

/-- Elementary left-multiplication map `F_b(a) = b * a` for a quasigroup `L`. -/
def eStep {Q : Type*} (L : LatinSquare Q) (b a : Q) : Q :=
  L b a

/-- Definitional unfolding of `eStep`. -/
lemma eStep_def {Q : Type*} (L : LatinSquare Q) (b a : Q) :
    eStep L b a = L b a :=
  rfl

/-- Evaluating `eStep L b a` returns `L b a`. -/
@[simp, grind =]
lemma eStep_apply {Q : Type*} (L : LatinSquare Q) (b a : Q) :
    eStep L b a = L b a :=
  rfl

/-- Tail-sum mixing map `f : (Fin n → Q) → (Fin n → Q)` fixing indices `i < n - 1` and replacing
the last coordinate with `∑ j, b j`. -/
def xorTail {Q : Type*} [AddCommGroup Q] {n : ℕ} (b : Fin n → Q) : Fin n → Q :=
  fun i ↦ if i.val + 1 < n then b i else ∑ j : Fin n, b j

/-- Definitional unfolding of `xorTail`. -/
lemma xorTail_def {Q : Type*} [AddCommGroup Q] {n : ℕ} (b : Fin n → Q) :
    xorTail b = fun i ↦ if i.val + 1 < n then b i else ∑ j : Fin n, b j :=
  rfl

/-- Evaluating `xorTail b` at `i : Fin n`. -/
lemma xorTail_apply {Q : Type*} [AddCommGroup Q] {n : ℕ} (b : Fin n → Q) (i : Fin n) :
    xorTail b i = if i.val + 1 < n then b i else ∑ j : Fin n, b j :=
  rfl

/-- `xorTail b` preserves every proper prefix coordinate `Fin.castSucc j`. -/
@[simp]
theorem xorTail_castSucc {Q : Type*} [AddCommGroup Q] {m : ℕ} (b : Fin (m + 1) → Q) (j : Fin m) :
    xorTail b (Fin.castSucc j) = b (Fin.castSucc j) := by
  simp [xorTail_def, j.isLt]

/-- At the final coordinate `Fin.last m`, `xorTail b` equals `(∑ j : Fin m, b j.castSucc) + b m`. -/
theorem xorTail_last {Q : Type*} [AddCommGroup Q] {m : ℕ} (b : Fin (m + 1) → Q) :
    xorTail b (Fin.last m) = (∑ j : Fin m, b (Fin.castSucc j)) + b (Fin.last m) := by
  simp [xorTail_def, Fin.sum_univ_castSucc]

/-- Explicit inverse of `xorTail` over any `[AddCommGroup Q]`, recovering the final coordinate as
`d_{n-1} - ∑_{j < n-1} d_j`. -/
def xorTailInv {Q : Type*} [AddCommGroup Q] {n : ℕ} (d : Fin n → Q) : Fin n → Q :=
  fun i ↦ if i.val + 1 < n then d i else d i - ∑ j : Fin n, if j.val + 1 < n then d j else 0

/-- Definitional unfolding of `xorTailInv`. -/
lemma xorTailInv_def {Q : Type*} [AddCommGroup Q] {n : ℕ} (d : Fin n → Q) :
    xorTailInv d =
      fun i ↦ if i.val + 1 < n then d i else d i - ∑ j : Fin n, if j.val + 1 < n then d j else 0 :=
  rfl

private lemma sum_prefix_eq_sum_erase {Q : Type*} [AddCommGroup Q] {n : ℕ} (g : Fin n → Q)
    {i : Fin n} (hi : ¬ (i.val + 1 < n)) :
    (∑ j : Fin n, if j.val + 1 < n then g j else 0) = ∑ j ∈ Finset.univ.erase i, g j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j.val + 1 < n then g j else 0)
    (Finset.mem_univ i)]
  simp only [hi, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : j ≠ i := Finset.ne_of_mem_erase hj
  have hj_lt : j.val + 1 < n := by
    have hval : j.val ≠ i.val := Fin.val_ne_of_ne hij
    omega
  simp [hj_lt]

private lemma xorTailInv_xorTail {Q : Type*} [AddCommGroup Q] {n : ℕ} (b : Fin n → Q) :
    xorTailInv (xorTail b) = b := by
  ext i
  by_cases hi : i.val + 1 < n
  · simp [xorTailInv_def, xorTail_def, hi]
  · simp only [xorTailInv_def, hi, ↓reduceIte]
    have hpref : (∑ j : Fin n, if j.val + 1 < n then xorTail b j else 0) =
        ∑ j ∈ Finset.univ.erase i, b j := by
      rw [sum_prefix_eq_sum_erase (xorTail b) hi]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_lt : j.val + 1 < n := by
        have hval : j.val ≠ i.val := Fin.val_ne_of_ne hij
        omega
      simp [xorTail_def, hj_lt]
    have htot : xorTail b i = b i + ∑ j ∈ Finset.univ.erase i, b j := by
      rw [xorTail_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)]
    rw [hpref, htot, add_sub_cancel_right]

private lemma xorTail_xorTailInv {Q : Type*} [AddCommGroup Q] {n : ℕ} (d : Fin n → Q) :
    xorTail (xorTailInv d) = d := by
  ext i
  by_cases hi : i.val + 1 < n
  · simp [xorTail_def, xorTailInv_def, hi]
  · simp only [xorTail_apply, hi, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ (xorTailInv d) (Finset.mem_univ i)]
    have hrest : (∑ j ∈ Finset.univ.erase i, xorTailInv d j) =
        ∑ j ∈ Finset.univ.erase i, d j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_lt : j.val + 1 < n := by
        have hval : j.val ≠ i.val := Fin.val_ne_of_ne hij
        omega
      simp [xorTailInv_def, hj_lt]
    rw [hrest]
    simp only [xorTailInv_def, hi, ↓reduceIte, sum_prefix_eq_sum_erase d hi, sub_add_cancel]

/-- Equivalence `xorTailEquiv n : (Fin n → Q) ≃ (Fin n → Q)` over any `[AddCommGroup Q]`, whose
inverse recovers `b_{n-1} = d_{n-1} - ∑_{j < n-1} d_j`. -/
def xorTailEquiv {Q : Type*} [AddCommGroup Q] (n : ℕ) : (Fin n → Q) ≃ (Fin n → Q) where
  toFun := xorTail
  invFun := xorTailInv
  left_inv := by exact xorTailInv_xorTail
  right_inv := by exact xorTail_xorTailInv

/-- Definitional unfolding of `xorTailEquiv`. -/
lemma xorTailEquiv_def {Q : Type*} [AddCommGroup Q] (n : ℕ) :
    xorTailEquiv (Q := Q) n =
      ⟨xorTail, xorTailInv, (xorTailEquiv (Q := Q) n).left_inv,
        (xorTailEquiv (Q := Q) n).right_inv⟩ :=
  rfl

/-- Applying `xorTailEquiv n` equals `xorTail`. -/
@[simp, grind =]
lemma xorTailEquiv_apply {Q : Type*} [AddCommGroup Q] (n : ℕ) (b : Fin n → Q) :
    xorTailEquiv n b = xorTail b :=
  rfl

/-- Applying `(xorTailEquiv n).symm` equals `xorTailInv`. -/
@[simp, grind =]
lemma xorTailEquiv_symm_apply {Q : Type*} [AddCommGroup Q] (n : ℕ) (d : Fin n → Q) :
    (xorTailEquiv n).symm d = xorTailInv d :=
  rfl

/-- At `Fin.last m`, `(xorTailEquiv (m + 1)).symm d` recovers
`d (Fin.last m) - ∑ j : Fin m, d (Fin.castSucc j)`. -/
theorem xorTailEquiv_symm_last {Q : Type*} [AddCommGroup Q] (m : ℕ) (d : Fin (m + 1) → Q) :
    (xorTailEquiv (m + 1)).symm d (Fin.last m) =
      d (Fin.last m) - ∑ j : Fin m, d (Fin.castSucc j) := by
  rw [xorTailEquiv_symm_apply, xorTailInv_def]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp

/-- In characteristic `2` (`∀ x : Q, x + x = 0`), `xorTail` is an involution on `Fin n → Q`. -/
theorem xorTail_involutive {Q : Type*} [AddCommGroup Q]
    (hchar : ∀ x : Q, x + x = 0) (n : ℕ) :
    Function.Involutive (xorTail (Q := Q) (n := n)) := by
  intro b
  ext i
  by_cases hi : i.val + 1 < n
  · simp [xorTail_def, hi]
  · conv_lhs => rw [xorTail_apply]
    simp only [hi, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ (xorTail b) (Finset.mem_univ i)]
    have hrest : (∑ j ∈ Finset.univ.erase i, xorTail b j) =
        ∑ j ∈ Finset.univ.erase i, b j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_lt : j.val + 1 < n := by
        have hval : j.val ≠ i.val := Fin.val_ne_of_ne hij
        omega
      simp [xorTail_def, hj_lt]
    rw [hrest, xorTail_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i), add_assoc, hchar, add_zero]

/-- On `Fin k → ZMod 2`, `xorTail` is an involution for every `n : ℕ`. -/
theorem xorTail_involutive_fin_zmod2 (k n : ℕ) :
    Function.Involutive (xorTail (Q := Fin k → ZMod 2) (n := n)) :=
  xorTail_involutive (fun x ↦ funext fun i ↦ by
    have h2 : ∀ v : ZMod 2, v + v = 0 := by decide
    exact h2 (x i)) n

/-- Iterated $\mathfrak{e}$-step $F_\beta(a) = (F_{b_n} \circ \dots \circ F_{b_1})(a)$. -/
def eFold {Q : Type*} (L : LatinSquare Q) : {n : ℕ} → (Fin n → Q) → Q → Q
  | 0, _, a => a
  | _ + 1, β, a => eFold L (Fin.tail β) (L (β 0) a)

/-- `eFold` on an empty key vector `Fin 0 → Q` is the identity on `a`. -/
@[simp, grind =]
lemma eFold_zero {Q : Type*} (L : LatinSquare Q) (β : Fin 0 → Q) (a : Q) :
    eFold L β a = a :=
  rfl

/-- `eFold` on `Fin (n + 1) → Q` applies `L (β 0)` first and folds over `Fin.tail β`. -/
@[simp, grind =]
lemma eFold_succ {Q : Type*} (L : LatinSquare Q) {n : ℕ} (β : Fin (n + 1) → Q) (a : Q) :
    eFold L β a = eFold L (Fin.tail β) (L (β 0) a) :=
  rfl

/-- Appending `b` at the end of `β` via `Fin.snoc` applies `L b` on the outside of `eFold L β a`. -/
theorem eFold_snoc {Q : Type*} (L : LatinSquare Q) :
    ∀ {n : ℕ} (β : Fin n → Q) (b a : Q), eFold L (Fin.snoc β b) a = L b (eFold L β a)
  | 0, β, b, a => by
    have h0 : (Fin.snoc β b : Fin 1 → Q) 0 = b := congrFun (Fin.snoc_zero β b) 0
    rw [eFold_succ, h0, eFold_zero, eFold_zero]
  | n + 1, β, b, a => by
    have h0 : (Fin.snoc β b : Fin (n + 2) → Q) 0 = β 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    have htail : Fin.tail (Fin.snoc β b : Fin (n + 2) → Q) = Fin.snoc (Fin.tail β) b := by
      ext k
      induction k using Fin.lastCases with
      | last =>
        change (Fin.snoc β b : Fin (n + 2) → Q) (Fin.last (n + 1)) =
          (Fin.snoc (Fin.tail β) b : Fin (n + 1) → Q) (Fin.last n)
        simp
      | cast j =>
        change (Fin.snoc β b : Fin (n + 2) → Q) j.castSucc.succ =
          (Fin.snoc (Fin.tail β) b : Fin (n + 1) → Q) (Fin.castSucc j)
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl
    rw [eFold_succ, h0, htail, eFold_snoc L (Fin.tail β) b (L (β 0) a), eFold_succ]

/-- Auxiliary vector `f_a^n(β)_i = (F_{b_i} ∘ … ∘ F_{b_1})(a)` of the
$\mathfrak{e}$-transformation. -/
def eVecAux {Q : Type*} (L : LatinSquare Q) : {n : ℕ} → Q → (Fin n → Q) → Fin n → Q
  | 0, _, _, i => i.elim0
  | _ + 1, a, β, ⟨0, _⟩ => L (β 0) a
  | _ + 1, a, β, ⟨k + 1, hk⟩ =>
    eVecAux L (L (β 0) a) (Fin.tail β) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- First coordinate of `eVecAux L a β` is `L (β 0) a`. -/
@[simp, grind =]
lemma eVecAux_zero_idx {Q : Type*} (L : LatinSquare Q) {n : ℕ} (a : Q) (β : Fin (n + 1) → Q) :
    eVecAux L a β 0 = L (β 0) a :=
  rfl

/-- Successor coordinate `k.succ` of `eVecAux L a β` shifts to `Fin.tail β` starting at
`L (β 0) a`. -/
@[simp, grind =]
lemma eVecAux_succ_idx {Q : Type*} (L : LatinSquare Q) {n : ℕ} (a : Q) (β : Fin (n + 1) → Q)
    (k : Fin n) :
    eVecAux L a β k.succ = eVecAux L (L (β 0) a) (Fin.tail β) k :=
  rfl

/-- The final entry `Fin.last n` of `eVecAux L a β` equals `eFold L β a`. -/
theorem eVecAux_last {Q : Type*} (L : LatinSquare Q) :
    ∀ (n : ℕ) (a : Q) (β : Fin (n + 1) → Q), eVecAux L a β (Fin.last n) = eFold L β a
  | 0, _, _ => rfl
  | n + 1, a, β => eVecAux_last L n (L (β 0) a) (Fin.tail β)

/-- Running recurrence `eVecAux L a β k.succ = L (β k.succ) (eVecAux L a β k.castSucc)`. -/
theorem eVecAux_castSucc_succ {Q : Type*} (L : LatinSquare Q) :
    ∀ (n : ℕ) (a : Q) (β : Fin (n + 1) → Q) (k : Fin n),
      eVecAux L a β k.succ = L (β k.succ) (eVecAux L a β (Fin.castSucc k))
  | 0, _, _, k => k.elim0
  | n + 1, a, β, k => by
    induction k using Fin.induction with
    | zero => rfl
    | succ j _ => exact eVecAux_castSucc_succ L n (L (β 0) a) (Fin.tail β) j

/-- Vector update map `F_a^n = f ∘ f_a^n` of the $\mathfrak{e}$-transformation. -/
def eVec {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (a : Q)
    (β : Fin n → Q) : Fin n → Q :=
  xorTail (eVecAux L a β)

/-- Definitional unfolding of `eVec`. -/
lemma eVec_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (a : Q)
    (β : Fin n → Q) :
    eVec L a β = xorTail (eVecAux L a β) :=
  rfl

/-- Evaluating `eVec L a β` at `i : Fin n` returns `xorTail (eVecAux L a β) i`. -/
@[simp, grind =]
lemma eVec_apply {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (a : Q)
    (β : Fin n → Q) (i : Fin n) :
    eVec L a β i = xorTail (eVecAux L a β) i :=
  rfl

/-- The $\mathfrak{e}$-transformation `F^{l,n} : (Fin l → Q) × (Fin n → Q) →
(Fin l → Q) × (Fin n → Q)`. -/
def eTransform {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    {l n : ℕ} → (Fin l → Q) → (Fin n → Q) → (Fin l → Q) × (Fin n → Q)
  | 0, _, _, β => (Fin.elim0, β)
  | _ + 1, _, α, β =>
    let c₀ := eFold L β (α 0)
    let δ₁ := eVec L (α 0) β
    let rest := eTransform L (Fin.tail α) δ₁
    (Fin.cons c₀ rest.1, rest.2)

/-- `eTransform` on an empty plaintext `Fin 0 → Q` returns `(Fin.elim0, β)`. -/
@[simp, grind =]
lemma eTransform_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (α : Fin 0 → Q) (β : Fin n → Q) :
    eTransform L α β = (Fin.elim0, β) :=
  rfl

/-- `eTransform` on `Fin (l + 1) → Q` encrypts `α 0` under `β`, updates the state via `eVec`,
and recurses on `Fin.tail α`. -/
@[simp, grind =]
lemma eTransform_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (α : Fin (l + 1) → Q) (β : Fin n → Q) :
    eTransform L α β =
      let rest := eTransform L (Fin.tail α) (eVec L (α 0) β)
      (Fin.cons (eFold L β (α 0)) rest.1, rest.2) :=
  rfl

/-- The ciphertext component `F_β^l(α) = (eTransform L α β).1`. -/
def eTransformText {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (β : Fin n → Q) (α : Fin l → Q) : Fin l → Q :=
  (eTransform L α β).1

/-- Definitional unfolding of `eTransformText`. -/
lemma eTransformText_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (β : Fin n → Q) (α : Fin l → Q) :
    eTransformText L β α = (eTransform L α β).1 :=
  rfl

/-- Evaluating `eTransformText L β α` at `i : Fin l`. -/
@[simp, grind =]
lemma eTransformText_apply {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (β : Fin n → Q) (α : Fin l → Q) (i : Fin l) :
    eTransformText L β α i = (eTransform L α β).1 i :=
  rfl

end ETransformation

/-! ### The $\mathfrak{d}$-Transformation and Literal-Formula Counterexample -/

section DTransformation

/-- Elementary left-division map `G_b(c) = b \ c = L.ldiv b c` for a quasigroup `L`. -/
noncomputable def gStep {Q : Type*} (L : LatinSquare Q) (b c : Q) : Q :=
  L.ldiv b c

/-- Definitional unfolding of `gStep`. -/
lemma gStep_def {Q : Type*} (L : LatinSquare Q) (b c : Q) :
    gStep L b c = L.ldiv b c :=
  rfl

/-- Evaluating `gStep L b c` returns `L.ldiv b c`. -/
@[simp, grind =]
lemma gStep_apply {Q : Type*} (L : LatinSquare Q) (b c : Q) :
    gStep L b c = L.ldiv b c :=
  rfl

/-- Iterated $\mathfrak{d}$-step `G_β(c) = (G_{b_1} ∘ G_{b_2} ∘ … ∘ G_{b_n})(c)`. -/
noncomputable def dFold {Q : Type*} (L : LatinSquare Q) : {n : ℕ} → (Fin n → Q) → Q → Q
  | 0, _, c => c
  | _ + 1, β, c => L.ldiv (β 0) (dFold L (Fin.tail β) c)

/-- `dFold` on an empty key vector `Fin 0 → Q` is the identity on `c`. -/
@[simp, grind =]
lemma dFold_zero {Q : Type*} (L : LatinSquare Q) (β : Fin 0 → Q) (c : Q) :
    dFold L β c = c :=
  rfl

/-- `dFold` on `Fin (n + 1) → Q` applies `L.ldiv (β 0)` outside `dFold L (Fin.tail β) c`. -/
@[simp, grind =]
lemma dFold_succ {Q : Type*} (L : LatinSquare Q) {n : ℕ} (β : Fin (n + 1) → Q) (c : Q) :
    dFold L β c = L.ldiv (β 0) (dFold L (Fin.tail β) c) :=
  rfl

/-- `dFold L β` is a left inverse to `eFold L β` for every `β : Fin n → Q`. -/
@[simp]
theorem dFold_eFold {Q : Type*} (L : LatinSquare Q) :
    ∀ {n : ℕ} (β : Fin n → Q) (a : Q), dFold L β (eFold L β a) = a
  | 0, _, a => rfl
  | _ + 1, β, a => by
    rw [eFold_succ, dFold_succ, dFold_eFold L (Fin.tail β) (L (β 0) a), L.ldiv_apply]

/-- `dFold L β` is a right inverse to `eFold L β` for every `β : Fin n → Q`. -/
@[simp]
theorem eFold_dFold {Q : Type*} (L : LatinSquare Q) :
    ∀ {n : ℕ} (β : Fin n → Q) (c : Q), eFold L β (dFold L β c) = c
  | 0, _, c => rfl
  | _ + 1, β, c => by
    rw [dFold_succ, eFold_succ, L.apply_ldiv, eFold_dFold L (Fin.tail β) c]

/-- Literal auxiliary vector `g_c^n(β)` as printed in the source's $\mathfrak{d}$-transformation
definition: entry `r` (corresponding to `n - i + 1`) computes
`(G_{b_n} ∘ G_{b_{n-1}} ∘ … ∘ G_{b_{n-i+1}})(c)`. -/
noncomputable def gVecAuxLit {Q : Type*} (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) : Fin n → Q :=
  fun r ↦ Fin.foldl (n - r.val)
    (fun acc (j : Fin (n - r.val)) ↦ L.ldiv (β ⟨r.val + j.val, by omega⟩) acc) c

/-- Definitional unfolding of `gVecAuxLit`. -/
lemma gVecAuxLit_def {Q : Type*} (L : LatinSquare Q) {n : ℕ} (c : Q) (β : Fin n → Q) :
    gVecAuxLit L c β = fun r ↦ Fin.foldl (n - r.val)
      (fun acc (j : Fin (n - r.val)) ↦ L.ldiv (β ⟨r.val + j.val, by omega⟩) acc) c :=
  rfl

/-- Evaluating `gVecAuxLit L c β` at `r : Fin n`. -/
@[simp, grind =]
lemma gVecAuxLit_apply {Q : Type*} (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) (r : Fin n) :
    gVecAuxLit L c β r = Fin.foldl (n - r.val)
      (fun acc (j : Fin (n - r.val)) ↦ L.ldiv (β ⟨r.val + j.val, by omega⟩) acc) c :=
  rfl

/-- Literal state update map `xorTail (gVecAuxLit L c β)` from the printed formula. -/
noncomputable def dVecLit {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) : Fin n → Q :=
  xorTail (gVecAuxLit L c β)

/-- Definitional unfolding of `dVecLit`. -/
lemma dVecLit_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) :
    dVecLit L c β = xorTail (gVecAuxLit L c β) :=
  rfl

/-- Evaluating `dVecLit L c β` at `i : Fin n`. -/
@[simp, grind =]
lemma dVecLit_apply {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) (i : Fin n) :
    dVecLit L c β i = xorTail (gVecAuxLit L c β) i :=
  rfl

/-- Literal $\mathfrak{d}$-transformation using `dVecLit`. -/
noncomputable def dTransformLit {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    {l n : ℕ} → (Fin l → Q) → (Fin n → Q) → (Fin l → Q) × (Fin n → Q)
  | 0, _, _, β => (Fin.elim0, β)
  | _ + 1, _, γ, β =>
    let a₀ := dFold L β (γ 0)
    let δ₁ := dVecLit L (γ 0) β
    let rest := dTransformLit L (Fin.tail γ) δ₁
    (Fin.cons a₀ rest.1, rest.2)

/-- `dTransformLit` on an empty ciphertext `Fin 0 → Q` returns `(Fin.elim0, β)`. -/
@[simp, grind =]
lemma dTransformLit_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (γ : Fin 0 → Q) (β : Fin n → Q) :
    dTransformLit L γ β = (Fin.elim0, β) :=
  rfl

/-- `dTransformLit` on `Fin (l + 1) → Q` decrypts `γ 0` under `β`, updates the state via
`dVecLit`, and recurses on `Fin.tail γ`. -/
@[simp, grind =]
lemma dTransformLit_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (γ : Fin (l + 1) → Q) (β : Fin n → Q) :
    dTransformLit L γ β =
      let rest := dTransformLit L (Fin.tail γ) (dVecLit L (γ 0) β)
      (Fin.cons (dFold L β (γ 0)) rest.1, rest.2) :=
  rfl

/-- Counterexample showing that the literal formula `dTransformLit` fails to invert `eTransform` on
`Q = Fin 1 → ZMod 2` with `L = LatinSquare.add Q`, `l = 2`, `n = 2`, `β = ![0, 1]`, and
`α = ![0, 0]`, differing at block index `1`. -/
theorem dTransformLit_counterexample :
    let Q := Fin 1 → ZMod 2
    let L := LatinSquare.add Q
    let β : Fin 2 → Q := ![0, 1]
    let α : Fin 2 → Q := ![0, 0]
    (dTransformLit L (eTransform L α β).1 β).1 1 ≠ α 1 := by
  dsimp only
  simp only [eTransform_succ, eTransform_zero, eFold_succ, eFold_zero, eVec_def, eVecAux_zero_idx,
    dTransformLit_succ, dTransformLit_zero, dFold_succ, dFold_zero, dVecLit_def, gVecAuxLit_def,
    xorTail_def, LatinSquare.add_apply, LatinSquare.ldiv_add]
  decide

/-- Repaired auxiliary vector `g_c^n(β)` matching the source's decryption algorithm: entry `n - 1`
is `c`, and entry `r < n - 1` is `(G_{b_{r+1}} ∘ … ∘ G_{b_{n-1}})(c)`. -/
noncomputable def gVecAux {Q : Type*} (L : LatinSquare Q) :
    {n : ℕ} → Q → (Fin n → Q) → Fin n → Q
  | 0, _, _, i => i.elim0
  | 1, c, _, _ => c
  | _ + 2, c, β, ⟨0, _⟩ => L.ldiv (β 1) (gVecAux L c (Fin.tail β) 0)
  | _ + 2, c, β, ⟨k + 1, hk⟩ =>
    gVecAux L c (Fin.tail β) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- On `Fin 1 → Q`, `gVecAux L c β` is constantly `c`. -/
@[simp, grind =]
lemma gVecAux_one {Q : Type*} (L : LatinSquare Q) (c : Q) (β : Fin 1 → Q) (i : Fin 1) :
    gVecAux L c β i = c :=
  rfl

/-- On `Fin (m + 2) → Q`, entry `0` of `gVecAux L c β` is
`L.ldiv (β 1) (gVecAux L c (Fin.tail β) 0)`. -/
@[simp, grind =]
lemma gVecAux_succ_succ_zero {Q : Type*} (L : LatinSquare Q) {m : ℕ} (c : Q)
    (β : Fin (m + 2) → Q) :
    gVecAux L c β 0 = L.ldiv (β 1) (gVecAux L c (Fin.tail β) 0) :=
  rfl

/-- On `Fin (m + 2) → Q`, entry `k.succ` of `gVecAux L c β` is `gVecAux L c (Fin.tail β) k`. -/
@[simp, grind =]
lemma gVecAux_succ_succ_succ {Q : Type*} (L : LatinSquare Q) {m : ℕ} (c : Q)
    (β : Fin (m + 2) → Q) (k : Fin (m + 1)) :
    gVecAux L c β k.succ = gVecAux L c (Fin.tail β) k :=
  rfl

/-- At the final coordinate `Fin.last m`, `gVecAux L c β` equals `c`. -/
theorem gVecAux_last {Q : Type*} (L : LatinSquare Q) :
    ∀ (m : ℕ) (c : Q) (β : Fin (m + 1) → Q), gVecAux L c β (Fin.last m) = c
  | 0, _, _ => rfl
  | m + 1, c, β => gVecAux_last L m c (Fin.tail β)

/-- Backward recurrence
`gVecAux L c β (Fin.castSucc k) = L.ldiv (β k.succ) (gVecAux L c β k.succ)`. -/
theorem gVecAux_castSucc {Q : Type*} (L : LatinSquare Q) :
    ∀ (m : ℕ) (c : Q) (β : Fin (m + 2) → Q) (k : Fin (m + 1)),
      gVecAux L c β (Fin.castSucc k) = L.ldiv (β k.succ) (gVecAux L c β k.succ)
  | 0, c, β, k => by
    fin_cases k
    rfl
  | m + 1, c, β, k => by
    induction k using Fin.induction with
    | zero => rfl
    | succ j _ => exact gVecAux_castSucc L m c (Fin.tail β) j

/-- Repaired state update map `G_c^n = f ∘ g_c^n` of the $\mathfrak{d}$-transformation. -/
noncomputable def dVec {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) : Fin n → Q :=
  xorTail (gVecAux L c β)

/-- Definitional unfolding of `dVec`. -/
lemma dVec_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) :
    dVec L c β = xorTail (gVecAux L c β) :=
  rfl

/-- Evaluating `dVec L c β` at `i : Fin n` returns `xorTail (gVecAux L c β) i`. -/
@[simp, grind =]
lemma dVec_apply {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ} (c : Q)
    (β : Fin n → Q) (i : Fin n) :
    dVec L c β i = xorTail (gVecAux L c β) i :=
  rfl

/-- The repaired $\mathfrak{d}$-transformation `G^{l,n} : (Fin l → Q) × (Fin n → Q) →
(Fin l → Q) × (Fin n → Q)`. -/
noncomputable def dTransform {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    {l n : ℕ} → (Fin l → Q) → (Fin n → Q) → (Fin l → Q) × (Fin n → Q)
  | 0, _, _, β => (Fin.elim0, β)
  | _ + 1, _, γ, β =>
    let a₀ := dFold L β (γ 0)
    let δ₁ := dVec L (γ 0) β
    let rest := dTransform L (Fin.tail γ) δ₁
    (Fin.cons a₀ rest.1, rest.2)

/-- `dTransform` on an empty ciphertext `Fin 0 → Q` returns `(Fin.elim0, β)`. -/
@[simp, grind =]
lemma dTransform_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (γ : Fin 0 → Q) (β : Fin n → Q) :
    dTransform L γ β = (Fin.elim0, β) :=
  rfl

/-- `dTransform` on `Fin (l + 1) → Q` decrypts `γ 0` under `β`, updates the state via `dVec`,
and recurses on `Fin.tail γ`. -/
@[simp, grind =]
lemma dTransform_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (γ : Fin (l + 1) → Q) (β : Fin n → Q) :
    dTransform L γ β =
      let rest := dTransform L (Fin.tail γ) (dVec L (γ 0) β)
      (Fin.cons (dFold L β (γ 0)) rest.1, rest.2) :=
  rfl

/-- The recovered plaintext component `G_β^l(γ) = (dTransform L γ β).1`. -/
noncomputable def dTransformText {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (β : Fin n → Q) (γ : Fin l → Q) : Fin l → Q :=
  (dTransform L γ β).1

/-- Definitional unfolding of `dTransformText`. -/
lemma dTransformText_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (β : Fin n → Q) (γ : Fin l → Q) :
    dTransformText L β γ = (dTransform L γ β).1 :=
  rfl

/-- Evaluating `dTransformText L β γ` at `i : Fin l`. -/
@[simp, grind =]
lemma dTransformText_apply {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (β : Fin n → Q) (γ : Fin l → Q) (i : Fin l) :
    dTransformText L β γ i = (dTransform L γ β).1 i :=
  rfl

end DTransformation

/-! ### Inversion and Permutation Theorems -/

section InversionTheorems

/-- Single-block auxiliary vector inversion: `gVecAux L (eFold L β a) β = eVecAux L a β`. -/
@[simp]
theorem gVecAux_eFold {Q : Type*} (L : LatinSquare Q) :
    ∀ {n : ℕ} (β : Fin n → Q) (a : Q), gVecAux L (eFold L β a) β = eVecAux L a β
  | 0, _, _ => funext fun i ↦ i.elim0
  | 1, _, _ => funext fun i ↦ by fin_cases i; rfl
  | m + 2, β, a => by
    have ih := gVecAux_eFold L (Fin.tail β) (L (β 0) a)
    ext ⟨i, hi⟩
    rcases i with _ | k
    · have ih0 := congrFun ih 0
      change L.ldiv (β 1) (gVecAux L (eFold L (Fin.tail β) (L (β 0) a)) (Fin.tail β) 0) =
        L (β 0) a
      rw [ih0]
      change L.ldiv (β 1) (L ((Fin.tail β) 0) (L (β 0) a)) = L (β 0) a
      exact L.ldiv_apply (β 1) (L (β 0) a)
    · exact congrFun ih ⟨k, Nat.lt_of_succ_lt_succ hi⟩

/-- Single-block state update inversion: `dVec L (eFold L β a) β = eVec L a β`. -/
@[simp]
theorem dVec_eFold {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (β : Fin n → Q) (a : Q) :
    dVec L (eFold L β a) β = eVec L a β := by
  rw [dVec_def, eVec_def, gVecAux_eFold]

private lemma dFold_eq_ldiv_gVecAux_zero {Q : Type*} (L : LatinSquare Q) :
    ∀ (m : ℕ) (β : Fin (m + 1) → Q) (c : Q),
      dFold L β c = L.ldiv (β 0) (gVecAux L c β 0)
  | 0, _, _ => rfl
  | m + 1, β, c => by
    have ih := dFold_eq_ldiv_gVecAux_zero L m (Fin.tail β) c
    change L.ldiv (β 0) (dFold L (Fin.tail β) c) =
      L.ldiv (β 0) (L.ldiv (β 1) (gVecAux L c (Fin.tail β) 0))
    rw [ih]
    rfl

/-- Single-block reverse auxiliary vector inversion: `eVecAux L (dFold L β c) β = gVecAux L c β`. -/
@[simp]
theorem eVecAux_dFold {Q : Type*} (L : LatinSquare Q) :
    ∀ {n : ℕ} (β : Fin n → Q) (c : Q), eVecAux L (dFold L β c) β = gVecAux L c β
  | 0, _, _ => funext fun i ↦ i.elim0
  | 1, β, c => funext fun i ↦ by
    fin_cases i
    exact L.apply_ldiv (β 0) c
  | m + 2, β, c => by
    have hhead : L (β 0) (dFold L β c) = dFold L (Fin.tail β) c := by
      rw [dFold_succ, L.apply_ldiv]
    have ih := eVecAux_dFold L (Fin.tail β) c
    ext ⟨i, hi⟩
    rcases i with _ | k
    · change L (β 0) (dFold L β c) = L.ldiv (β 1) (gVecAux L c (Fin.tail β) 0)
      rw [hhead, dFold_eq_ldiv_gVecAux_zero L m (Fin.tail β) c]
      rfl
    · change eVecAux L (L (β 0) (dFold L β c)) (Fin.tail β) ⟨k, Nat.lt_of_succ_lt_succ hi⟩ =
        gVecAux L c (Fin.tail β) ⟨k, Nat.lt_of_succ_lt_succ hi⟩
      rw [hhead]
      exact congrFun ih ⟨k, Nat.lt_of_succ_lt_succ hi⟩

/-- Single-block reverse state update inversion: `eVec L (dFold L β c) β = dVec L c β`. -/
@[simp]
theorem eVec_dFold {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (β : Fin n → Q) (c : Q) :
    eVec L (dFold L β c) β = dVec L c β := by
  rw [eVec_def, dVec_def, eVecAux_dFold]

/-- Multi-block decryption inverts multi-block encryption on both the plaintext and the final
chained state vector for every `n > 0`. -/
theorem dTransform_eTransform {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (α : Fin l → Q) (β : Fin n → Q) :
    dTransform L (eTransform L α β).1 β = (α, (eTransform L α β).2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction l generalizing β with
  | zero =>
    ext i
    · exact i.elim0
    · rfl
  | succ k ih =>
    rw [eTransform_succ]
    dsimp only
    rw [dTransform_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, dFold_eFold, dVec_eFold]
    have ihk := ih (Fin.tail α) (eVec L (α 0) β)
    ext i
    · rw [ihk]
      simp
    · exact congrFun (congrArg Prod.snd ihk) i

/-- Multi-block encryption inverts multi-block decryption on both the ciphertext and the final
chained state vector for every `n > 0`. -/
theorem eTransform_dTransform {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (γ : Fin l → Q) (β : Fin n → Q) :
    eTransform L (dTransform L γ β).1 β = (γ, (dTransform L γ β).2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction l generalizing β with
  | zero =>
    ext i
    · exact i.elim0
    · rfl
  | succ k ih =>
    rw [dTransform_succ]
    dsimp only
    rw [eTransform_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, eFold_dFold, eVec_dFold]
    have ihk := ih (Fin.tail γ) (dVec L (γ 0) β)
    ext i
    · rw [ihk]
      simp
    · exact congrFun (congrArg Prod.snd ihk) i

/-- Pair-form alias for `dTransform_eTransform`. -/
theorem dTransform_eTransform_pair {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (α : Fin l → Q) (β : Fin n → Q) :
    dTransform L (eTransform L α β).1 β = (α, (eTransform L α β).2) :=
  dTransform_eTransform L hn α β

/-- Pair-form alias for `eTransform_dTransform`. -/
theorem eTransform_dTransform_pair {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (γ : Fin l → Q) (β : Fin n → Q) :
    eTransform L (dTransform L γ β).1 β = (γ, (dTransform L γ β).2) :=
  eTransform_dTransform L hn γ β

/-- Text-component inversion: `G_β^l(F_β^l(α)) = α` for all `n > 0`. -/
theorem dTransformText_eTransformText {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) (α : Fin l → Q) :
    dTransformText L β (eTransformText L β α) = α := by
  rw [dTransformText_def, eTransformText_def, dTransform_eTransform L hn α β]

/-- Reverse text-component inversion: `F_β^l(G_β^l(γ)) = γ` for all `n > 0`. -/
theorem eTransformText_dTransformText {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) (γ : Fin l → Q) :
    eTransformText L β (dTransformText L β γ) = γ := by
  rw [eTransformText_def, dTransformText_def, eTransform_dTransform L hn γ β]

/-- The $\mathfrak{e}$-transformation text map `F_β^l` packaged as a permutation of `Fin l → Q`
for `n > 0`. -/
noncomputable def eTransformTextPerm {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) : Equiv.Perm (Fin l → Q) where
  toFun := eTransformText (l := l) L β
  invFun := dTransformText (l := l) L β
  left_inv := dTransformText_eTransformText L hn β
  right_inv := eTransformText_dTransformText L hn β

/-- Definitional unfolding of `eTransformTextPerm`. -/
lemma eTransformTextPerm_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) :
    eTransformTextPerm (l := l) L hn β =
      ⟨eTransformText (l := l) L β, dTransformText (l := l) L β,
        dTransformText_eTransformText L hn β, eTransformText_dTransformText L hn β⟩ :=
  rfl

/-- Applying `eTransformTextPerm L hn β` returns `eTransformText L β`. -/
@[simp, grind =]
lemma eTransformTextPerm_apply {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) (α : Fin l → Q) :
    eTransformTextPerm L hn β α = eTransformText L β α :=
  rfl

/-- The $\mathfrak{d}$-transformation text map `G_β^l` packaged as a permutation of `Fin l → Q`
for `n > 0`. -/
noncomputable def dTransformTextPerm {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) : Equiv.Perm (Fin l → Q) where
  toFun := dTransformText (l := l) L β
  invFun := eTransformText (l := l) L β
  left_inv := eTransformText_dTransformText L hn β
  right_inv := dTransformText_eTransformText L hn β

/-- Definitional unfolding of `dTransformTextPerm`. -/
lemma dTransformTextPerm_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) :
    dTransformTextPerm (l := l) L hn β =
      ⟨dTransformText (l := l) L β, eTransformText (l := l) L β,
        eTransformText_dTransformText L hn β, dTransformText_eTransformText L hn β⟩ :=
  rfl

/-- Applying `dTransformTextPerm L hn β` returns `dTransformText L β`. -/
@[simp, grind =]
lemma dTransformTextPerm_apply {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) (γ : Fin l → Q) :
    dTransformTextPerm L hn β γ = dTransformText L β γ :=
  rfl

/-- The $\mathfrak{d}$-transformation permutation `dTransformTextPerm L hn β` is the group/equiv
inverse `(eTransformTextPerm L hn β).symm`. -/
theorem dTransformTextPerm_eq_symm {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (β : Fin n → Q) :
    dTransformTextPerm (l := l) L hn β = (eTransformTextPerm (l := l) L hn β).symm :=
  Equiv.ext fun _ ↦ rfl

/-- Benchmark instantiation of `dTransform_eTransform` on the non-associative order-`5`
quasigroup `table1Quasigroup` over `Fin 5`. -/
theorem table1_transform_roundtrip (α : Fin 3 → Fin 5) (β : Fin 2 → Fin 5) :
    dTransform table1Quasigroup (eTransform table1Quasigroup α β).1 β =
      (α, (eTransform table1Quasigroup α β).2) :=
  dTransform_eTransform table1Quasigroup (by decide) α β

end InversionTheorems

end

end Papers.arxiv_2408_04490
