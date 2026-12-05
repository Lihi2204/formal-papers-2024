module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Word maps, polynomial maps
and image ratios", arXiv:2405.17026 (v1), https://arxiv.org/abs/2405.17026v1. Original paper
copyright (c) 2024 Saikat Panja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2405_17026/README.md.
-/

public import PaperLib.GroupTheory.Nilpotent.Engel
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups

/-!
# Engel Word Images in $\mathrm{SL}(2, F)$ over Finite Fields of Characteristic $2$

This module formalizes the group-theoretic analysis of left-normed Engel word maps
$(x, y) \mapsto [x, {}_i y]$ (`engelCommutator x y i`) on arbitrary groups and on
$\mathrm{SL}(2, F)$ over finite fields $F$ of characteristic $2$, corresponding to the Engel-word
discussion in Section 2 of Panja (`arXiv:2405.17026v1`):

1. **Identity membership in every Engel image**: for every group $G$ and every $i \in \mathbb{N}$,
   the identity element $1 = [1, {}_i 1]$ belongs to the image of the $i$-th Engel word, so that
   image is never equal to $G \setminus \{1\}$.
2. **Fricke's commutator trace identity and characteristic-$2$ Engel trace recurrence**: for all
   $A, B \in \mathrm{SL}(2, R)$ over any commutative ring $R$,
   $$\mathrm{tr}([A, B]) = (\mathrm{tr}\, A)^2 + (\mathrm{tr}\, B)^2 + (\mathrm{tr}(AB))^2
     - (\mathrm{tr}\, A)(\mathrm{tr}\, B)(\mathrm{tr}(AB)) - 2.$$
   When $\mathrm{char}(R) = 2$, combining this identity with
   $\mathrm{tr}([A, B]B) = \mathrm{tr}\, B$ yields
   $\mathrm{tr}([[A, B], B]) = \mathrm{tr}([A, B])(\mathrm{tr}([A, B]) + (\mathrm{tr}\, B)^2)$.
   Evaluating on explicit upper-shear and companion matrices gives Engel commutators of trace $a^2$
   at length $i = 1$ and trace $1 + \gamma^2$ at every length $i \ge 2$.
3. **Conjugacy of nonzero-trace matrices and Engel image lower bound in characteristic $2$**: over
   any finite field $F$ of characteristic $2$, Frobenius $x \mapsto x^2$ is surjective, every
   $g \in \mathrm{SL}(2, F)$ with $\mathrm{tr}(g) \ne 0$ is conjugate in $\mathrm{SL}(2, F)$ to
   `charTwoCompanion (Matrix.trace g)` and hence lies in the $i$-th Engel image for every $i \ge 1$,
   the trace-zero locus in $\mathrm{SL}(2, F)$ has cardinality $|F|^2$, and therefore
   $$|F|(|F|^2 - 1) - (|F|^2 - 1) \le |e_i(\mathrm{SL}(2, F))|.$$

## Main declarations

* `one_mem_range_engelCommutator`, `range_engelCommutator_ne_univ_diff_one`,
  `conj_mem_range_engelCommutator`.
* `CharP.surjective_sq_of_two`.
* `Matrix.SpecialLinearGroup.trace_commutatorElement`,
  `Matrix.SpecialLinearGroup.trace_commutatorElement_commutatorElement_charTwo`.
* `Matrix.SpecialLinearGroup.upperShear`, `Matrix.SpecialLinearGroup.charTwoCompanion`,
  `Matrix.SpecialLinearGroup.trace_commutatorElement_upperShear_charTwoCompanion`,
  `Matrix.SpecialLinearGroup.trace_engelCommutator_upperShear_one`,
  `Matrix.SpecialLinearGroup.trace_engelCommutator_upperShear_of_two_le`.
* `Matrix.SpecialLinearGroup.exists_conj_eq_charTwoCompanion_of_trace_ne_zero`,
  `Matrix.SpecialLinearGroup.mem_range_engelCommutator_of_trace_ne_zero`,
  `Matrix.SpecialLinearGroup.natCard_trace_eq_zero_charTwo`,
  `Matrix.SpecialLinearGroup.natCard_range_engelCommutator_ge_charTwo`.

## Source correspondence

* `sec-power-group.tex` (`\label{sec:finite-groups}`, lines 13–23):
  Engel words $e_1 = [x, y]$, $e_i = [e_{i-1}, y]$ (`engelCommutator`), identity membership
  (`one_mem_range_engelCommutator`), and unconditional lower bound on $|e_i(\mathrm{SL}_2(q))|$
  for $q = 2^r$ (`natCard_range_engelCommutator_ge_charTwo`).
-/

public section

open scoped MatrixGroups commutatorElement

namespace Papers.arxiv_2405_17026

/-! ### 1. Identity Membership and Conjugation Invariance of Engel Images -/

/-- The identity element `1` belongs to the image of the `i`-th Engel word `(x, y) ↦ [x, _i y]`
on every group `G`, witnessed by `(1, 1)`. -/
theorem one_mem_range_engelCommutator {G : Type*} [Group G] (i : ℕ) :
    (1 : G) ∈ Set.range fun p : G × G ↦ engelCommutator p.1 p.2 i :=
  ⟨(1, 1), engelCommutator_one_left 1 i⟩

/-- For every group `G` and every `i : ℕ`, the image of the `i`-th Engel word `(x, y) ↦ [x, _i y]`
is never equal to `Set.univ \ {1}`, because `1` always lies in the Engel image. -/
theorem range_engelCommutator_ne_univ_diff_one {G : Type*} [Group G] (i : ℕ) :
    Set.range (fun p : G × G ↦ engelCommutator p.1 p.2 i) ≠ Set.univ \ {1} := by
  intro h
  have h1 : (1 : G) ∈ (Set.univ \ {1} : Set G) := h ▸ one_mem_range_engelCommutator i
  exact h1.2 (Set.mem_singleton 1)

/-- The image of the `i`-th Engel word `(x, y) ↦ [x, _i y]` in any group `G` is invariant under
conjugation. -/
theorem conj_mem_range_engelCommutator {G : Type*} [Group G] {g : G} (P : G) {i : ℕ}
    (hg : g ∈ Set.range fun p : G × G ↦ engelCommutator p.1 p.2 i) :
    P * g * P⁻¹ ∈ Set.range fun p : G × G ↦ engelCommutator p.1 p.2 i := by
  rcases hg with ⟨⟨x, y⟩, rfl⟩
  exact ⟨(MulAut.conj P x, MulAut.conj P y),
    (map_engelCommutator (MulAut.conj P) x y i).symm⟩

/-- Over any finite field `F` of characteristic `2`, the Frobenius squaring map `x ↦ x ^ 2` is
surjective. -/
theorem CharP.surjective_sq_of_two {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.Surjective fun x : F ↦ x ^ 2 := by
  refine Finite.surjective_of_injective fun x y hxy ↦ ?_
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsub : (x - y) ^ 2 = 0 := by
    linear_combination hxy + (y ^ 2 - x * y) * h2
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

/-! ### 2. Fricke's Trace Identity and Characteristic-$2$ Engel Trace Recurrence -/

namespace Matrix.SpecialLinearGroup

open _root_.Matrix.SpecialLinearGroup

section CommRing

variable {R : Type*} [CommRing R]

private lemma trace_conj_sl2 (P B : SL(2, R)) :
    Matrix.trace ((P * B * P⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (B : Matrix (Fin 2) (Fin 2) R) := by
  rw [coe_mul, coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← coe_mul,
    inv_mul_cancel, coe_one, Matrix.one_mul]

/-- **Fricke's commutator trace identity** in `SL(2, R)`: for any `A, B : SL(2, R)` over a
commutative ring `R`,
`tr [A, B] = (tr A)^2 + (tr B)^2 + (tr (A * B))^2 - (tr A) * (tr B) * (tr (A * B)) - 2`. -/
theorem trace_commutatorElement (A B : SL(2, R)) :
    Matrix.trace ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) R) ^ 2 +
        Matrix.trace (B : Matrix (Fin 2) (Fin 2) R) ^ 2 +
        Matrix.trace ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) ^ 2 -
        Matrix.trace (A : Matrix (Fin 2) (Fin 2) R) *
          Matrix.trace (B : Matrix (Fin 2) (Fin 2) R) *
          Matrix.trace ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) - 2 := by
  have hA : (A : Matrix (Fin 2) (Fin 2) R).det = 1 := A.prop
  have hB : (B : Matrix (Fin 2) (Fin 2) R).det = 1 := B.prop
  rw [Matrix.det_fin_two] at hA hB
  simp only [commutatorElement_def, coe_mul, coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination ((B 0 0 + B 1 1) ^ 2 - 2) * hA +
    (A 0 0 ^ 2 + 2 * A 0 1 * A 1 0 + A 1 1 ^ 2) * hB

/-- The upper unitriangular shear matrix `[[1, a], [0, 1]]` in `SL(2, R)`. -/
def upperShear (a : R) : SL(2, R) :=
  ⟨Matrix.of ![![1, a], ![0, 1]], by
    rw [Matrix.det_fin_two]
    simp⟩

/-- Explicit underlying `2 × 2` matrix of `Matrix.SpecialLinearGroup.upperShear`. -/
theorem upperShear_def (a : R) :
    (upperShear a : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, a], ![0, 1]] := by
  rfl

@[simp, grind =]
theorem upperShear_apply_zero_zero (a : R) :
    (upperShear a : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
  rfl

@[simp, grind =]
theorem upperShear_apply_zero_one (a : R) :
    (upperShear a : Matrix (Fin 2) (Fin 2) R) 0 1 = a := by
  rfl

@[simp, grind =]
theorem upperShear_apply_one_zero (a : R) :
    (upperShear a : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  rfl

@[simp, grind =]
theorem upperShear_apply_one_one (a : R) :
    (upperShear a : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
  rfl

@[simp, grind =]
theorem trace_upperShear (a : R) :
    Matrix.trace ((upperShear a : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = 2 := by
  rw [Matrix.trace_fin_two, upperShear_apply_zero_zero, upperShear_apply_one_one,
    one_add_one_eq_two]

end CommRing

section CharTwoRing

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Over a commutative ring `R` of characteristic `2`, iterating right commutation with `B` in
`SL(2, R)` satisfies `tr [[A, B], B] = (tr [A, B]) * (tr [A, B] + (tr B)^2)`. -/
theorem trace_commutatorElement_commutatorElement_charTwo (A B : SL(2, R)) :
    Matrix.trace ((⁅⁅A, B⁆, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *
        (Matrix.trace ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) +
          Matrix.trace (B : Matrix (Fin 2) (Fin 2) R) ^ 2) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hprod : (⁅A, B⁆ * B : SL(2, R)) = A * B * A⁻¹ := by
    rw [commutatorElement_def, inv_mul_cancel_right]
  rw [trace_commutatorElement ⁅A, B⁆ B, hprod, trace_conj_sl2 A B]
  set t1 := Matrix.trace ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)
  set tB := Matrix.trace (B : Matrix (Fin 2) (Fin 2) R)
  linear_combination (tB ^ 2 - t1 * tB ^ 2 - 1) * h2

/-- Over a commutative ring `R` of characteristic `2`, the companion matrix `[[0, 1], [1, γ]]`
in `SL(2, R)` of trace `γ` and determinant `1`. -/
def charTwoCompanion (γ : R) : SL(2, R) :=
  ⟨Matrix.of ![![0, 1], ![1, γ]], by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -h2⟩

/-- Explicit underlying `2 × 2` matrix of `Matrix.SpecialLinearGroup.charTwoCompanion`. -/
theorem charTwoCompanion_def (γ : R) :
    (charTwoCompanion γ : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![0, 1], ![1, γ]] := by
  rfl

@[simp, grind =]
theorem charTwoCompanion_apply_zero_zero (γ : R) :
    (charTwoCompanion γ : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := by
  rfl

@[simp, grind =]
theorem charTwoCompanion_apply_zero_one (γ : R) :
    (charTwoCompanion γ : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := by
  rfl

@[simp, grind =]
theorem charTwoCompanion_apply_one_zero (γ : R) :
    (charTwoCompanion γ : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
  rfl

@[simp, grind =]
theorem charTwoCompanion_apply_one_one (γ : R) :
    (charTwoCompanion γ : Matrix (Fin 2) (Fin 2) R) 1 1 = γ := by
  rfl

@[simp, grind =]
theorem trace_charTwoCompanion (γ : R) :
    Matrix.trace ((charTwoCompanion γ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = γ := by
  rw [Matrix.trace_fin_two, charTwoCompanion_apply_zero_zero, charTwoCompanion_apply_one_one,
    zero_add]

/-- Over a commutative ring `R` of characteristic `2`, the commutator of `upperShear a` and
`charTwoCompanion γ` has trace `a ^ 2`. -/
theorem trace_commutatorElement_upperShear_charTwoCompanion (a γ : R) :
    Matrix.trace ((⁅upperShear a, charTwoCompanion γ⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      a ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have htrAB : Matrix.trace
      (((upperShear a * charTwoCompanion γ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) = a + γ := by
    rw [coe_mul, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [upperShear_apply_zero_zero, upperShear_apply_zero_one,
      upperShear_apply_one_zero, upperShear_apply_one_one, charTwoCompanion_apply_zero_zero,
      charTwoCompanion_apply_zero_one, charTwoCompanion_apply_one_zero,
      charTwoCompanion_apply_one_one]
    ring
  rw [trace_commutatorElement, trace_upperShear, trace_charTwoCompanion, htrAB, h2]
  linear_combination (a * γ + γ ^ 2) * h2

/-- Over a commutative ring `R` of characteristic `2`, the length-`1` Engel commutator
`[upperShear a, _1 charTwoCompanion 0]` has trace `a ^ 2`. -/
theorem trace_engelCommutator_upperShear_one (a : R) :
    Matrix.trace ((engelCommutator (upperShear a) (charTwoCompanion 0) 1 : SL(2, R)) :
      Matrix (Fin 2) (Fin 2) R) = a ^ 2 := by
  rw [engelCommutator_succ, engelCommutator_zero]
  exact trace_commutatorElement_upperShear_charTwoCompanion a 0

/-- Over a commutative ring `R` of characteristic `2`, for every `i ≥ 2`, the length-`i` Engel
commutator `[upperShear 1, _i charTwoCompanion γ]` has trace `1 + γ ^ 2`. -/
theorem trace_engelCommutator_upperShear_of_two_le {i : ℕ} (hi : 2 ≤ i) (γ : R) :
    Matrix.trace ((engelCommutator (upperShear 1) (charTwoCompanion γ) i : SL(2, R)) :
      Matrix (Fin 2) (Fin 2) R) = 1 + γ ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction k with
  | zero =>
    rw [Nat.add_zero, engelCommutator_succ, engelCommutator_succ, engelCommutator_zero,
      trace_commutatorElement_commutatorElement_charTwo,
      trace_commutatorElement_upperShear_charTwoCompanion, trace_charTwoCompanion, one_pow,
      one_mul]
  | succ k ih =>
    have hstep : 2 + (k + 1) = (1 + k) + 1 + 1 := by omega
    have hprev : 2 + k = (1 + k) + 1 := by omega
    rw [hstep, engelCommutator_succ, engelCommutator_succ,
      trace_commutatorElement_commutatorElement_charTwo, ← engelCommutator_succ, ← hprev, ih,
      trace_charTwoCompanion]
    linear_combination (1 + γ ^ 2) * γ ^ 2 * h2

end CharTwoRing

/-! ### 3. Conjugacy of Nonzero-Trace Matrices and Engel Image Lower Bound in `SL(2, F)` -/

section CharTwoFiniteField

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

/-- Over a finite field `F` of characteristic `2`, every `g : SL(2, F)` with nonzero trace is
conjugate in `SL(2, F)` to `charTwoCompanion (Matrix.trace g)`. -/
theorem exists_conj_eq_charTwoCompanion_of_trace_ne_zero (g : SL(2, F))
    (htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) ≠ 0) :
    ∃ P : SL(2, F),
      P * charTwoCompanion (Matrix.trace (g : Matrix (Fin 2) (Fin 2) F)) * P⁻¹ = g := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  set M : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
  set a : F := M 0 0
  set b : F := M 0 1
  set c : F := M 1 0
  set d : F := M 1 1
  have hdet : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using g.prop
  have htr_ad : Matrix.trace M = a + d := Matrix.trace_fin_two M
  obtain ⟨x, y, hQdet⟩ : ∃ x y : F, x * (c * x + d * y) - y * (a * x + b * y) ≠ 0 := by
    by_cases hc : c ≠ 0
    · refine ⟨1, 0, ?_⟩
      simpa using hc
    · push Not at hc
      by_cases hb : b ≠ 0
      · refine ⟨0, 1, ?_⟩
        simpa using hb
      · push Not at hb
        refine ⟨1, 1, ?_⟩
        rw [hc, hb]
        intro hda
        apply htr
        rw [htr_ad]
        linear_combination -hda + d * h2
  set Q : Matrix (Fin 2) (Fin 2) F :=
    Matrix.of ![![x, a * x + b * y], ![y, c * x + d * y]]
  have hQ_det_eq : Q.det = x * (c * x + d * y) - y * (a * x + b * y) := by
    simp only [Q, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  obtain ⟨s, hs⟩ : ∃ s : F, s ^ 2 = Q.det := CharP.surjective_sq_of_two Q.det
  have hs0 : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow two_ne_zero, hQ_det_eq] at hs
    exact hQdet hs.symm
  have hP_det : (s⁻¹ • Q).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, ← hs, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs0)]
  let P : SL(2, F) := ⟨s⁻¹ • Q, hP_det⟩
  have hMQ : M * Q = Q * (charTwoCompanion (Matrix.trace M) : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, htr_ad]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Q, charTwoCompanion_apply_zero_zero,
        charTwoCompanion_apply_zero_one, charTwoCompanion_apply_one_zero,
        charTwoCompanion_apply_one_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · ring
    · linear_combination -x * hdet - x * h2
    · ring
    · linear_combination -y * hdet - y * h2
  refine ⟨P, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (s⁻¹ • Q) * (charTwoCompanion (Matrix.trace M) : Matrix (Fin 2) (Fin 2) F) =
    M * (s⁻¹ • Q)
  rw [Matrix.smul_mul, Matrix.mul_smul, hMQ]

/-- Over a finite field `F` of characteristic `2`, every `g : SL(2, F)` with nonzero trace belongs
to the image of the `i`-th Engel word for every `i ≥ 1`. -/
theorem mem_range_engelCommutator_of_trace_ne_zero {i : ℕ} (hi : 1 ≤ i) {g : SL(2, F)}
    (htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) ≠ 0) :
    g ∈ Set.range fun p : SL(2, F) × SL(2, F) ↦ engelCommutator p.1 p.2 i := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  set t : F := Matrix.trace (g : Matrix (Fin 2) (Fin 2) F)
  obtain ⟨h, hh_mem, hh_tr⟩ : ∃ h : SL(2, F),
      (h ∈ Set.range fun p : SL(2, F) × SL(2, F) ↦ engelCommutator p.1 p.2 i) ∧
        Matrix.trace (h : Matrix (Fin 2) (Fin 2) F) = t := by
    rcases eq_or_lt_of_le hi with rfl | hi2
    · obtain ⟨a, ha⟩ : ∃ a : F, a ^ 2 = t := CharP.surjective_sq_of_two t
      exact ⟨engelCommutator (upperShear a) (charTwoCompanion 0) 1,
        ⟨(upperShear a, charTwoCompanion 0), rfl⟩,
        (trace_engelCommutator_upperShear_one a).trans ha⟩
    · obtain ⟨γ, hγ⟩ : ∃ γ : F, γ ^ 2 = 1 + t := CharP.surjective_sq_of_two (1 + t)
      refine ⟨engelCommutator (upperShear 1) (charTwoCompanion γ) i,
        ⟨(upperShear 1, charTwoCompanion γ), rfl⟩, ?_⟩
      rw [trace_engelCommutator_upperShear_of_two_le hi2 γ, hγ]
      linear_combination h2
  obtain ⟨P₁, hP₁⟩ := exists_conj_eq_charTwoCompanion_of_trace_ne_zero g htr
  obtain ⟨P₂, hP₂⟩ := exists_conj_eq_charTwoCompanion_of_trace_ne_zero h (hh_tr ▸ htr)
  have hP₁' : P₁ * charTwoCompanion t * P₁⁻¹ = g := hP₁
  have hconj : (P₁ * P₂⁻¹) * h * (P₁ * P₂⁻¹)⁻¹ = g := by
    calc (P₁ * P₂⁻¹) * h * (P₁ * P₂⁻¹)⁻¹
      _ = P₁ * (P₂⁻¹ * (P₂ * charTwoCompanion t * P₂⁻¹) * P₂) * P₁⁻¹ := by
        rw [← hP₂, hh_tr]; group
      _ = P₁ * charTwoCompanion t * P₁⁻¹ := by group
      _ = g := hP₁'
  exact hconj ▸ conj_mem_range_engelCommutator (P₁ * P₂⁻¹) hh_mem

end CharTwoFiniteField

/-- Over any finite field `F` of characteristic `2`, the set of trace-zero matrices in `SL(2, F)`
has cardinality `Nat.card F ^ 2`. -/
theorem natCard_trace_eq_zero_charTwo (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Nat.card {g : SL(2, F) // Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) = 0} =
      Nat.card F ^ 2 := by
  classical
  cases nonempty_fintype F
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let ψ : F ⊕ (Fˣ × F) → {g : SL(2, F) // Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) = 0} :=
    fun s ↦ match s with
    | Sum.inl c =>
      ⟨⟨Matrix.of ![![1, 0], ![c, 1]], by rw [Matrix.det_fin_two]; simp⟩, by
        rw [Matrix.trace_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact one_add_one_eq_two.trans h2⟩
    | Sum.inr (b, a) =>
      ⟨⟨Matrix.of ![![a, (b : F)], ![(1 + a ^ 2) * (↑b⁻¹ : F), a]], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have hb_inv : (b : F) * (↑b⁻¹ : F) = 1 := Units.mul_inv b
          linear_combination -(1 + a ^ 2) * hb_inv - h2⟩, by
        rw [Matrix.trace_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination a * h2⟩
  have hinj : Function.Injective ψ := by
    rintro (c₁ | ⟨b₁, a₁⟩) (c₂ | ⟨b₂, a₂⟩) hEq
    · have h10 := congrArg (fun u ↦ (u.1 : Matrix (Fin 2) (Fin 2) F) 1 0) hEq
      simpa [ψ] using h10
    · have h01 := congrArg (fun u ↦ (u.1 : Matrix (Fin 2) (Fin 2) F) 0 1) hEq
      simp only [ψ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h01
      exact absurd h01.symm b₂.ne_zero
    · have h01 := congrArg (fun u ↦ (u.1 : Matrix (Fin 2) (Fin 2) F) 0 1) hEq
      simp only [ψ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h01
      exact absurd h01 b₁.ne_zero
    · have h01 := congrArg (fun u ↦ (u.1 : Matrix (Fin 2) (Fin 2) F) 0 1) hEq
      have h00 := congrArg (fun u ↦ (u.1 : Matrix (Fin 2) (Fin 2) F) 0 0) hEq
      simp only [ψ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h01 h00
      exact congrArg Sum.inr (Prod.ext (Units.ext h01) h00)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨g, htr⟩
    set M : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
    set a : F := M 0 0
    set b : F := M 0 1
    set c : F := M 1 0
    set d : F := M 1 1
    have htr' : a + d = 0 := by simpa only [Matrix.trace_fin_two] using htr
    have hdet : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using g.prop
    have hda : d = a := by linear_combination htr' - a * h2
    by_cases hb : b = 0
    · have hdet1 : a * a = 1 := by simpa [hda, hb] using hdet
      have ha_sq : (a - 1) ^ 2 = 0 := by linear_combination hdet1 + (1 - a) * h2
      have ha1 : a = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ha_sq)
      have hd1 : d = 1 := hda.trans ha1
      refine ⟨Sum.inl c, Subtype.ext (Subtype.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ψ, a, b, c, d, M, ha1, hb, hd1]
    · let bu : Fˣ := Units.mk0 b hb
      have hbu_val : (bu : F) = b := rfl
      have hbc : b * c = 1 + a ^ 2 := by
        have h1 : a * a - b * c = 1 := by rwa [hda] at hdet
        linear_combination -h1 - h2
      have hc_eq : (1 + a ^ 2) * (↑bu⁻¹ : F) = c := by
        have hbu_inv : b * (↑bu⁻¹ : F) = 1 := Units.mul_inv bu
        calc (1 + a ^ 2) * (↑bu⁻¹ : F) = (b * c) * (↑bu⁻¹ : F) := by rw [hbc]
          _ = c * (b * (↑bu⁻¹ : F)) := by ring
          _ = c := by rw [hbu_inv, mul_one]
      refine ⟨Sum.inr (bu, a), Subtype.ext (Subtype.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, ψ, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hbu_val, hc_eq, hda, a, b, c, d, M]
  rw [Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩).symm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hq]
  ring

/-- Over any finite field `F` of characteristic `2` and every `i ≥ 1`, the image of the `i`-th
Engel word on `SL(2, F)` has cardinality at least
`Nat.card F * (Nat.card F ^ 2 - 1) - (Nat.card F ^ 2 - 1)`. -/
theorem natCard_range_engelCommutator_ge_charTwo {F : Type*} [Field F] [Finite F] [CharP F 2]
    {i : ℕ} (hi : 1 ≤ i) :
    Nat.card F * (Nat.card F ^ 2 - 1) - (Nat.card F ^ 2 - 1) ≤
      Nat.card (Set.range fun p : SL(2, F) × SL(2, F) ↦ engelCommutator p.1 p.2 i) := by
  classical
  let _ : Fintype SL(2, F) := Fintype.ofFinite SL(2, F)
  set E : Set SL(2, F) := Set.range fun p : SL(2, F) × SL(2, F) ↦ engelCommutator p.1 p.2 i
  let E_fin : Finset SL(2, F) := Finset.univ.filter (· ∈ E)
  let Z_fin : Finset SL(2, F) :=
    Finset.univ.filter fun g : SL(2, F) ↦ Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) = 0
  have h1_mem_Z : (1 : SL(2, F)) ∈ Z_fin := by
    simp only [Z_fin, Finset.mem_filter, Finset.mem_univ, true_and, coe_one, Matrix.trace_one,
      Fintype.card_fin]
    exact CharP.cast_eq_zero F 2
  have huniv_sub : (Finset.univ : Finset SL(2, F)) ⊆ E_fin ∪ Z_fin.erase 1 := by
    intro g _
    rw [Finset.mem_union]
    by_cases hg1 : g = 1
    · left
      subst hg1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem_range_engelCommutator i⟩
    · by_cases htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) = 0
      · right
        exact Finset.mem_erase.mpr ⟨hg1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩⟩
      · left
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_range_engelCommutator_of_trace_ne_zero hi htr⟩
  have huniv_card : (Finset.univ : Finset SL(2, F)).card =
      Nat.card F * (Nat.card F ^ 2 - 1) := by
    rw [← Fintype.card, ← Nat.card_eq_fintype_card, natCard_fin_two F]
  have hE_card : E_fin.card = Nat.card E := by
    let eE : ↥E_fin ≃ ↥E :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr eE, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hZ_card : Z_fin.card = Nat.card F ^ 2 := by
    let eZ : ↥Z_fin ≃ {g : SL(2, F) // Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) = 0} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← natCard_trace_eq_zero_charTwo F, ← Nat.card_congr eZ, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have hZ_erase : (Z_fin.erase 1).card = Nat.card F ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem h1_mem_Z, hZ_card]
  have hle : (Finset.univ : Finset SL(2, F)).card ≤ E_fin.card + (Z_fin.erase 1).card :=
    (Finset.card_le_card huniv_sub).trans (Finset.card_union_le _ _)
  rw [huniv_card, hE_card, hZ_erase] at hle
  omega

end Matrix.SpecialLinearGroup

end Papers.arxiv_2405_17026

end
