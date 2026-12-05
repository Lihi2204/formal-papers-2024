module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.SpinorRepEngine

/-!
# Explicit Real Spinor Data Table Construction for $Cl_{2,2}$

This module formalizes every step and display formula of the worked real spinor table construction
for $Cl_{2,2} \cong M_4(\mathbb{R})$ in Section IV.A of A. Acus and A. Dargys,
`arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.cl22CommutingPairs`, `mem_cl22CommutingPairs_iff`,
  `cl22CommutingPairs_pairwise_invDegLex`,
  `completeOrthogonalIdempotents_of_mem_cl22CommutingPairs`: `InvDeg[Lex]`-sorted list of all 18
  pairs of commuting $+1$-squaring blades in $Cl_{2,2}$.
* `Papers.arxiv_2412_14677.cl22P`, `cl22P_expansion`, `cl22BasisBlades`, `cl22S`,
  `cl22BasisBlades_revLex`, `cl22S_zero`, `cl22S_one`, `cl22S_two`, `cl22S_three`,
  `cl22_blade_mul_P_orbit`: primitive idempotent $P$, `RevLex` spinor basis $S$, and $\pm S$ orbit.
* `Papers.arxiv_2412_14677.cl22_reciprocal_gens`, `cl22S_zero_sharp`, `cl22S_dagger_mul_cl22S`,
  `cl22GenMat`, `cl22_entry_formula_gen`, `cl22_entry_formula_spinorBasis`, `cl22AlgEquiv`,
  `isPrimitiveIdempotent_cl22P`, `cl22CornerRingEquiv`: reciprocal frame, sandwich matrix formulas,
  $Cl_{2,2} \simeq_{\mathbb{R}} M_4(\mathbb{R})$, and corner isomorphism $P Cl_{2,2} P \simeq
  \mathbb{R}$.
* `Papers.arxiv_2412_14677.cl22Spinor`, `cl22Spinor_factored`, `cl22Spinor_expansion`,
  `cl22AlgEquiv_spinor`, `cl22Spinor_normSq`: general spinor, column matrix, and squared norm.

## Source correspondence

* `AlgebraicSpinors.tex` Section IV.A (`\label{CL22exampleB}`, lines 433–613) and Table VI
  (`\label{spt4}`, $Cl_{2,2}[\mathbb{R}(4)]$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix symmDiff

/-! ### Decidable blade-sign and blade-ordering helpers -/

private def bladeSignInt (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma realBlade_mul_eq_signInt (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t =
      (bladeSignInt p q s t : ℝ) • realBlade p q (s ∆ t) := by
  rw [realBlade_mul_realBlade]
  congr 1; rw [bladeSignInt, bladeMulSign_def]; push_cast; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, TauCeti.realCliffordWeight_of_lt hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma smul_realBlade_eq_iff {p q : ℕ} {a b : ℝ} {s : Finset (Fin (p + q))} :
    a • realBlade p q s = b • realBlade p q s ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [← realBasis_apply] at h
  have hrepr := congrArg (fun x ↦ (realBasis p q).repr x s) h
  rw [map_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hrepr
  exact hrepr

private lemma realBlade_sq_eq_one_iff (p q : ℕ) (s : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q s = 1 ↔ bladeSignInt p q s s = 1 := by
  rw [realBlade_mul_eq_signInt, symmDiff_self, Finset.bot_eq_empty]
  conv_lhs => rhs; rw [← realBlade_empty p q, ← one_smul ℝ (realBlade p q ∅)]
  rw [smul_realBlade_eq_iff, ← Int.cast_one, Int.cast_inj]

private lemma commute_realBlade_iff (p q : ℕ) (s t : Finset (Fin (p + q))) :
    Commute (realBlade p q s) (realBlade p q t) ↔
      bladeSignInt p q s t = bladeSignInt p q t s := by
  rw [Commute, SemiconjBy, realBlade_mul_eq_signInt, realBlade_mul_eq_signInt, symmDiff_comm t s,
    smul_realBlade_eq_iff, Int.cast_inj]

private lemma cl22Blade_mul_eq {s t u : Finset (Fin 4)} {c : ℤ}
    (h : bladeSignInt 2 2 s t = c ∧ s ∆ t = u) :
    realBlade 2 2 s * realBlade 2 2 t = (c : ℝ) • realBlade 2 2 u := by
  rw [realBlade_mul_eq_signInt, h.1, h.2]

private def maskFin4 (b₀ b₁ b₂ b₃ : Bool) : Finset (Fin 4) :=
  (if b₀ then {0} else ∅) ∪ (if b₁ then {1} else ∅) ∪
    (if b₂ then {2} else ∅) ∪ (if b₃ then {3} else ∅)

private lemma eq_maskFin4 (s : Finset (Fin 4)) :
    s = maskFin4 (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) (decide (3 ∈ s)) := by
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    (ext x; fin_cases x <;> simp [maskFin4, h0, h1, h2, h3])

private def bladeIndexVecAux {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ s then ((i : ℕ) + 1 : ℤ) else 0

private def baseVecGtBool {n : ℕ} (mode : BaseBladeOrder) (u v : Fin n → ℤ) : Bool :=
  let nz := ((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)
  match mode with
  | .lex => match nz.head? with | some d => decide (0 < d) | none => false
  | .invLex => match nz.getLast? with | some d => decide (0 < d) | none => false
  | .revLex => match nz.getLast? with | some d => decide (d < 0) | none => false
  | .invRevLex => match nz.head? with | some d => d < 0 | none => false

private def bladeGtBool {n : ℕ} (ord : BladeOrder) (α β : Finset (Fin n)) : Bool :=
  match ord.1 with
  | .plain => baseVecGtBool ord.2 (bladeIndexVecAux α) (bladeIndexVecAux β)
  | .deg => decide (β.card < α.card) ||
      (decide (α.card = β.card) && baseVecGtBool ord.2 (bladeIndexVecAux α) (bladeIndexVecAux β))
  | .invDeg => decide (α.card < β.card) ||
      (decide (α.card = β.card) && baseVecGtBool ord.2 (bladeIndexVecAux α) (bladeIndexVecAux β))

private lemma baseVecGt_iff_bool {n : ℕ} (mode : BaseBladeOrder) (u v : Fin n → ℤ) :
    baseVecGt mode u v ↔ baseVecGtBool mode u v = true := by
  rw [baseVecGt_def, baseVecGtBool.eq_def]; dsimp only
  cases mode <;>
    [rcases h : (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).head? with _ | d;
     rcases h : (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).getLast? with _ | d;
     rcases h : (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).getLast? with _ | d;
     rcases h : (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).head? with _ | d] <;>
    (rw [h]; simp)

private lemma bladeGt_iff_bool {n : ℕ} (ord : BladeOrder) (α β : Finset (Fin n)) :
    bladeGt ord α β ↔ bladeGtBool ord α β = true := by
  have hvec : ∀ s : Finset (Fin n), bladeIndexVec s = bladeIndexVecAux s := fun s ↦ by
    ext i; exact bladeIndexVec_def s i
  rw [bladeGt_def, bladeGtBool.eq_def, hvec α, hvec β]
  rcases ord with ⟨_ | _ | _, mode⟩ <;> simp [baseVecGt_iff_bool]

/-! ### All 18 `InvDeg[Lex]`-ordered commuting $+1$ blade pairs -/

/-- Complete `InvDeg[Lex]`-sorted list of all 18 pairs `(A, B)` of nonempty canonical basis blades
in $Cl_{2,2}$ with $A >_{\mathrm{InvDeg[Lex]}} B$, $\mathbf{e}_A^2 = \mathbf{e}_B^2 = 1$, and
$\mathbf{e}_A \mathbf{e}_B = \mathbf{e}_B \mathbf{e}_A$. -/
def cl22CommutingPairs : List (Finset (Fin 4) × Finset (Fin 4)) :=
  [({0}, {1, 2}), ({0}, {1, 3}), ({0}, {0, 1, 2}), ({0}, {0, 1, 3}),
   ({1}, {0, 2}), ({1}, {0, 3}), ({1}, {0, 1, 2}), ({1}, {0, 1, 3}),
   ({0, 2}, {1, 3}), ({0, 2}, {0, 1, 2}), ({0, 2}, {0, 1, 2, 3}),
   ({0, 3}, {1, 2}), ({0, 3}, {0, 1, 3}), ({0, 3}, {0, 1, 2, 3}),
   ({1, 2}, {0, 1, 2}), ({1, 2}, {0, 1, 2, 3}), ({1, 3}, {0, 1, 3}), ({1, 3}, {0, 1, 2, 3})]

private def cl22PosSqVec : Fin 9 → Finset (Fin 4) :=
  ![{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}]

private lemma exists_cl22PosSqVec_mask (b₀ b₁ b₂ b₃ : Bool) :
    let s := maskFin4 b₀ b₁ b₂ b₃
    (∃ i : Fin 9, cl22PosSqVec i = s) ↔ s ≠ ∅ ∧ bladeSignInt 2 2 s s = 1 := by
  revert b₀ b₁ b₂ b₃; decide

private lemma exists_cl22PosSqVec_iff (s : Finset (Fin 4)) :
    (∃ i : Fin 9, cl22PosSqVec i = s) ↔ s ≠ ∅ ∧ bladeSignInt 2 2 s s = 1 := by
  rw [eq_maskFin4 s]; exact exists_cl22PosSqVec_mask _ _ _ _

private lemma cl22CommutingPairs_mem_posSq :
    (cl22CommutingPairs.all fun p ↦
      decide (∃ i : Fin 9, cl22PosSqVec i = p.1) &&
        decide (∃ j : Fin 9, cl22PosSqVec j = p.2)) = true := by decide

private lemma cl22CommutingPairs_on_posSq (i j : Fin 9) :
    (cl22PosSqVec i, cl22PosSqVec j) ∈ cl22CommutingPairs ↔
      bladeGtBool (.invDeg, .lex) (cl22PosSqVec i) (cl22PosSqVec j) = true ∧
        bladeSignInt 2 2 (cl22PosSqVec i) (cl22PosSqVec j) =
          bladeSignInt 2 2 (cl22PosSqVec j) (cl22PosSqVec i) := by
  revert i j; decide

/-- Exact characterization of `cl22CommutingPairs`: `(A, B)` belongs to `cl22CommutingPairs` iff
both blades are nonempty, $A >_{\mathrm{InvDeg[Lex]}} B$, both square to $+1$, and they commute. -/
theorem mem_cl22CommutingPairs_iff (A B : Finset (Fin 4)) :
    (A, B) ∈ cl22CommutingPairs ↔
      A ≠ ∅ ∧ B ≠ ∅ ∧ bladeGt (.invDeg, .lex) A B ∧
        realBlade 2 2 A * realBlade 2 2 A = 1 ∧
        realBlade 2 2 B * realBlade 2 2 B = 1 ∧
        Commute (realBlade 2 2 A) (realBlade 2 2 B) := by
  rw [bladeGt_iff_bool, realBlade_sq_eq_one_iff, realBlade_sq_eq_one_iff, commute_realBlade_iff]
  refine ⟨fun hmem ↦ ?_, fun ⟨hA0, hB0, hgt, hAsq, hBsq, hcomm⟩ ↦ ?_⟩
  · have hall := List.all_eq_true.mp cl22CommutingPairs_mem_posSq (A, B) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hall
    obtain ⟨hgt, hcomm⟩ := (cl22CommutingPairs_on_posSq i j).mp hmem
    exact ⟨((exists_cl22PosSqVec_iff _).mp ⟨i, rfl⟩).1,
      ((exists_cl22PosSqVec_iff _).mp ⟨j, rfl⟩).1, hgt,
      ((exists_cl22PosSqVec_iff _).mp ⟨i, rfl⟩).2,
      ((exists_cl22PosSqVec_iff _).mp ⟨j, rfl⟩).2, hcomm⟩
  · obtain ⟨i, rfl⟩ := (exists_cl22PosSqVec_iff A).mpr ⟨hA0, hAsq⟩
    obtain ⟨j, rfl⟩ := (exists_cl22PosSqVec_iff B).mpr ⟨hB0, hBsq⟩
    exact (cl22CommutingPairs_on_posSq i j).mpr ⟨hgt, hcomm⟩

/-- `cl22CommutingPairs` is strictly sorted in lexicographic `InvDeg[Lex]` pair order, and every
pair in `cl22CommutingPairs` generates four mutually annihilating idempotents summing to $1$. -/
theorem cl22CommutingPairs_pairwise_invDegLex :
    (cl22CommutingPairs.Pairwise fun p q ↦
        bladeGt (.invDeg, .lex) p.1 q.1 ∨ (p.1 = q.1 ∧ bladeGt (.invDeg, .lex) p.2 q.2)) ∧
      ∀ p ∈ cl22CommutingPairs,
        CompleteOrthogonalIdempotents (involutionCube ![realBlade 2 2 p.1, realBlade 2 2 p.2]) := by
  refine ⟨by simp_rw [bladeGt_iff_bool]; decide, fun ⟨A, B⟩ hmem ↦ ?_⟩
  obtain ⟨_, _, _, hAsq, hBsq, hAB⟩ := (mem_cl22CommutingPairs_iff A B).mp hmem
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;>
    [exact absurd rfl hij; exact hAB; exact hAB.symm; exact absurd rfl hij]

/-- Every pair `(A, B) ∈ cl22CommutingPairs` generates a complete orthogonal idempotent cube. -/
theorem completeOrthogonalIdempotents_of_mem_cl22CommutingPairs
    {A B : Finset (Fin 4)} (h : (A, B) ∈ cl22CommutingPairs) :
    CompleteOrthogonalIdempotents (involutionCube ![realBlade 2 2 A, realBlade 2 2 B]) :=
  cl22CommutingPairs_pairwise_invDegLex.2 (A, B) h

/-! ### Initial primitive idempotent $P$ and `RevLex` spinor basis $S$ -/

/-- Starting idempotent $P = \frac{1}{2}(1 + \mathbf{e}_1)\frac{1}{2}(1 + \mathbf{e}_{23})$ in
$Cl_{2,2}$. -/
noncomputable def cl22P : RealCl 2 2 :=
  involutionCube ![realGen 2 2 0, realBlade 2 2 {1, 2}] ![true, true]

theorem cl22P_def :
    cl22P = involutionCube ![realGen 2 2 0, realBlade 2 2 {1, 2}] ![true, true] := by rfl

/-- Explicit expansion $P = \frac{1}{4}(1 + \mathbf{e}_1 + \mathbf{e}_{23} + \mathbf{e}_{123})$. -/
theorem cl22P_expansion :
    cl22P = (4⁻¹ : ℝ) •
      (1 + realBlade 2 2 {0} + realBlade 2 2 {1, 2} + realBlade 2 2 {0, 1, 2}) := by
  have hfac : ∀ u : RealCl 2 2, involutionFactor u true = (2⁻¹ : ℝ) • (1 + u) := fun u ↦ by
    rw [involutionFactor_true, invOf_two_realCl, Algebra.smul_def]
  have hcube : cl22P =
      involutionFactor (realBlade 2 2 {0}) true * involutionFactor (realBlade 2 2 {1, 2}) true := by
    rw [cl22P_def, involutionCube_def]
    change involutionFactor (realGen 2 2 0) true *
      (involutionFactor (realBlade 2 2 {1, 2}) true * 1) = _
    rw [mul_one, ← realBlade_singleton]
  have h012 : realBlade 2 2 {0} * realBlade 2 2 {1, 2} = realBlade 2 2 {0, 1, 2} := by
    simpa using cl22Blade_mul_eq (c := 1) (u := {0, 1, 2}) (by decide)
  rw [hcube, hfac, hfac, smul_mul_smul_comm, show (2⁻¹ : ℝ) * 2⁻¹ = 4⁻¹ by norm_num]; congr 1
  calc (1 + realBlade 2 2 {0}) * (1 + realBlade 2 2 {1, 2})
      = 1 + realBlade 2 2 {0} + realBlade 2 2 {1, 2} +
          realBlade 2 2 {0} * realBlade 2 2 {1, 2} := by noncomm_ring
    _ = 1 + realBlade 2 2 {0} + realBlade 2 2 {1, 2} + realBlade 2 2 {0, 1, 2} := by rw [h012]

private lemma realBlade_mul_cl22P_eq {s u₁ u₂ u₃ : Finset (Fin 4)} {c₁ c₂ c₃ : ℤ}
    (h1 : bladeSignInt 2 2 s {0} = c₁ ∧ s ∆ {0} = u₁)
    (h2 : bladeSignInt 2 2 s {1, 2} = c₂ ∧ s ∆ {1, 2} = u₂)
    (h3 : bladeSignInt 2 2 s {0, 1, 2} = c₃ ∧ s ∆ {0, 1, 2} = u₃) :
    realBlade 2 2 s * cl22P =
      (4⁻¹ : ℝ) • (realBlade 2 2 s + (c₁ : ℝ) • realBlade 2 2 u₁ +
        (c₂ : ℝ) • realBlade 2 2 u₂ + (c₃ : ℝ) • realBlade 2 2 u₃) := by
  rw [cl22P_expansion, mul_smul_comm]; congr 1; simp only [mul_add, mul_one]
  rw [cl22Blade_mul_eq h1, cl22Blade_mul_eq h2, cl22Blade_mul_eq h3]

/-- Multi-indices $\emptyset, \{1\}, \{3\}, \{1, 3\}$ generating the spinor basis $S$ of $Cl_{2,2}$.
-/
def cl22BasisBlades : Fin 4 → Finset (Fin 4) := ![∅, {1}, {3}, {1, 3}]

theorem cl22BasisBlades_def : cl22BasisBlades = ![∅, {1}, {3}, {1, 3}] := by rfl

/-- The 4-element algebraic spinor basis $S_i = \mathbf{e}_{\mathrm{cl22BasisBlades}(i)} P$. -/
noncomputable def cl22S (i : Fin 4) : RealCl 2 2 :=
  realBlade 2 2 (cl22BasisBlades i) * cl22P

theorem cl22S_def (i : Fin 4) : cl22S i = realBlade 2 2 (cl22BasisBlades i) * cl22P := by rfl

/-- Strict `RevLex` ordering $1 >_{\mathrm{RevLex}} \mathbf{e}_2 >_{\mathrm{RevLex}} \mathbf{e}_4
>_{\mathrm{RevLex}} \mathbf{e}_{24}$ of the spinor-basis blade factors. -/
theorem cl22BasisBlades_revLex :
    bladeGt (.plain, .revLex) (cl22BasisBlades 0) (cl22BasisBlades 1) ∧
      bladeGt (.plain, .revLex) (cl22BasisBlades 1) (cl22BasisBlades 2) ∧
      bladeGt (.plain, .revLex) (cl22BasisBlades 2) (cl22BasisBlades 3) := by
  simp_rw [bladeGt_iff_bool, cl22BasisBlades_def]; decide

/-- Expansion $S_0 = \frac{1}{4}(1 + \mathbf{e}_1 + \mathbf{e}_{23} + \mathbf{e}_{123})$. -/
theorem cl22S_zero :
    cl22S 0 = (4⁻¹ : ℝ) •
      (1 + realBlade 2 2 {0} + realBlade 2 2 {1, 2} + realBlade 2 2 {0, 1, 2}) := by
  rw [cl22S_def, cl22BasisBlades_def, Matrix.cons_val_zero, realBlade_empty, one_mul,
    cl22P_expansion]

/-- Expansion $S_1 = \frac{1}{4}(\mathbf{e}_2 + \mathbf{e}_3 - \mathbf{e}_{12} - \mathbf{e}_{13})$.
-/
theorem cl22S_one :
    cl22S 1 = (4⁻¹ : ℝ) •
      (realBlade 2 2 {1} + realBlade 2 2 {2} - realBlade 2 2 {0, 1} - realBlade 2 2 {0, 2}) := by
  rw [cl22S_def, show cl22BasisBlades 1 = {1} from rfl,
    realBlade_mul_cl22P_eq (u₁ := {0, 1}) (u₂ := {2}) (u₃ := {0, 2}) (c₁ := -1) (c₂ := 1)
      (c₃ := -1) (by decide) (by decide) (by decide)]
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_one_smul]; congr 1; abel

/-- Expansion $S_2 = \frac{1}{4}(\mathbf{e}_4 - \mathbf{e}_{14} + \mathbf{e}_{234} -
\mathbf{e}_{1234})$. -/
theorem cl22S_two :
    cl22S 2 = (4⁻¹ : ℝ) • (realBlade 2 2 {3} - realBlade 2 2 {0, 3} +
      realBlade 2 2 {1, 2, 3} - realBlade 2 2 {0, 1, 2, 3}) := by
  rw [cl22S_def, show cl22BasisBlades 2 = {3} from rfl,
    realBlade_mul_cl22P_eq (u₁ := {0, 3}) (u₂ := {1, 2, 3}) (u₃ := {0, 1, 2, 3}) (c₁ := -1)
      (c₂ := 1) (c₃ := -1) (by decide) (by decide) (by decide)]
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_one_smul]; congr 1; abel

/-- Expansion $S_3 = \frac{1}{4}(\mathbf{e}_{24} + \mathbf{e}_{34} + \mathbf{e}_{124} +
\mathbf{e}_{134})$. -/
theorem cl22S_three :
    cl22S 3 = (4⁻¹ : ℝ) • (realBlade 2 2 {1, 3} + realBlade 2 2 {2, 3} +
      realBlade 2 2 {0, 1, 3} + realBlade 2 2 {0, 2, 3}) := by
  rw [cl22S_def, show cl22BasisBlades 3 = {1, 3} from rfl,
    realBlade_mul_cl22P_eq (u₁ := {0, 1, 3}) (u₂ := {2, 3}) (u₃ := {0, 2, 3}) (c₁ := 1)
      (c₂ := 1) (c₃ := 1) (by decide) (by decide) (by decide)]
  simp only [Int.cast_one, one_smul]; congr 1; abel

private lemma cl22_stabilizer_mul_P :
    ∀ U ∈ ([∅, {0}, {1, 2}, {0, 1, 2}] : List (Finset (Fin 4))),
      realBlade 2 2 U * cl22P = cl22P := by
  have h0 : realBlade 2 2 {0} * cl22P = cl22P := by
    rw [realBlade_mul_cl22P_eq (u₁ := ∅) (u₂ := {0, 1, 2}) (u₃ := {1, 2}) (c₁ := 1) (c₂ := 1)
      (c₃ := 1) (by decide) (by decide) (by decide), realBlade_empty, cl22P_expansion]
    simp only [Int.cast_one, one_smul]; congr 1; abel
  have h12 : realBlade 2 2 {1, 2} * cl22P = cl22P := by
    rw [realBlade_mul_cl22P_eq (u₁ := {0, 1, 2}) (u₂ := ∅) (u₃ := {0}) (c₁ := 1) (c₂ := 1)
      (c₃ := 1) (by decide) (by decide) (by decide), realBlade_empty, cl22P_expansion]
    simp only [Int.cast_one, one_smul]; congr 1; abel
  have h012 : realBlade 2 2 {0, 1, 2} * cl22P = cl22P := by
    have hf : realBlade 2 2 {0, 1, 2} = realBlade 2 2 {0} * realBlade 2 2 {1, 2} := by
      simpa using (cl22Blade_mul_eq (s := {0}) (t := {1, 2}) (u := {0, 1, 2}) (c := 1)
        (by decide)).symm
    rw [hf, mul_assoc, h12, h0]
  simp only [List.forall_mem_cons]
  exact ⟨by rw [realBlade_empty, one_mul], h0, h12, h012,
    fun _ h ↦ False.elim (List.not_mem_nil h)⟩

private lemma cl22_coset_decomp_mask (b₀ b₁ b₂ b₃ : Bool) :
    ∃ j : Fin 4, ∃ U ∈ ([∅, {0}, {1, 2}, {0, 1, 2}] : List (Finset (Fin 4))),
      (![∅, {1}, {3}, {1, 3}] : Fin 4 → Finset (Fin 4)) j ∆ U = maskFin4 b₀ b₁ b₂ b₃ ∧
        (bladeSignInt 2 2 ((![∅, {1}, {3}, {1, 3}] : Fin 4 → Finset (Fin 4)) j) U = 1 ∨
          bladeSignInt 2 2 ((![∅, {1}, {3}, {1, 3}] : Fin 4 → Finset (Fin 4)) j) U = -1) := by
  revert b₀ b₁ b₂ b₃; decide

/-- Multiplying any canonical basis blade of $Cl_{2,2}$ on the right by $P$ yields $\pm S_j$. -/
theorem cl22_blade_mul_P_orbit (T : Finset (Fin 4)) :
    ∃ j : Fin 4, realBlade 2 2 T * cl22P = cl22S j ∨ realBlade 2 2 T * cl22P = -cl22S j := by
  obtain ⟨j, U, hU, hsymm, hsign⟩ := cl22_coset_decomp_mask
    (decide (0 ∈ T)) (decide (1 ∈ T)) (decide (2 ∈ T)) (decide (3 ∈ T))
  rw [← eq_maskFin4 T, ← cl22BasisBlades_def] at hsymm; rw [← cl22BasisBlades_def] at hsign
  have hprod : cl22S j =
      (bladeSignInt 2 2 (cl22BasisBlades j) U : ℝ) • (realBlade 2 2 T * cl22P) := by
    calc cl22S j = realBlade 2 2 (cl22BasisBlades j) * (realBlade 2 2 U * cl22P) := by
            rw [cl22_stabilizer_mul_P U hU, cl22S_def]
      _ = (bladeSignInt 2 2 (cl22BasisBlades j) U : ℝ) • (realBlade 2 2 T * cl22P) := by
            rw [← mul_assoc, realBlade_mul_eq_signInt, hsymm, smul_mul_assoc]
  refine ⟨j, ?_⟩
  rcases hsign with h1 | hm1
  · rw [h1, Int.cast_one, one_smul] at hprod; exact Or.inl hprod.symm
  · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_smul] at hprod
    exact Or.inr (neg_eq_iff_eq_neg.mp hprod.symm)

/-! ### Reciprocal basis, generator matrices, sandwich formulas, and corner -/

/-- Reciprocal vector generators in $Cl_{2,2}$: $\mathbf{e}^1 = \mathbf{e}_1$,
$\mathbf{e}^2 = \mathbf{e}_2$, $\mathbf{e}^3 = -\mathbf{e}_3$, $\mathbf{e}^4 = -\mathbf{e}_4$. -/
theorem cl22_reciprocal_gens :
    realSharp 2 2 (realGen 2 2 0) = realGen 2 2 0 ∧
      realSharp 2 2 (realGen 2 2 1) = realGen 2 2 1 ∧
      realSharp 2 2 (realGen 2 2 2) = -realGen 2 2 2 ∧
      realSharp 2 2 (realGen 2 2 3) = -realGen 2 2 3 :=
  ⟨by rw [realSharp_gen, TauCeti.realCliffordWeight_of_lt (by decide), one_smul],
   by rw [realSharp_gen, TauCeti.realCliffordWeight_of_lt (by decide), one_smul],
   by rw [realSharp_gen, TauCeti.realCliffordWeight_of_le (by decide), neg_one_smul],
   by rw [realSharp_gen, TauCeti.realCliffordWeight_of_le (by decide), neg_one_smul]⟩

/-- Reciprocal-basis image $S_0^\sharp = \frac{1}{4}(1 + \mathbf{e}_1 - \mathbf{e}_{23} -
\mathbf{e}_{123})$. -/
theorem cl22S_zero_sharp :
    realSharp 2 2 (cl22S 0) = (4⁻¹ : ℝ) •
      (1 + realBlade 2 2 {0} - realBlade 2 2 {1, 2} - realBlade 2 2 {0, 1, 2}) := by
  rw [cl22S_zero, map_smul]; congr 1; simp only [map_add, map_one, realSharp_realBlade]
  have hw0 : (∏ i ∈ ({0} : Finset (Fin 4)), TauCeti.realCliffordWeight 2 2 i) = 1 := by
    simp [TauCeti.realCliffordWeight_of_lt]
  have hw12 : (∏ i ∈ ({1, 2} : Finset (Fin 4)), TauCeti.realCliffordWeight 2 2 i) = -1 := by
    rw [Finset.prod_pair (by decide), TauCeti.realCliffordWeight_of_lt (by decide),
      TauCeti.realCliffordWeight_of_le (by decide)]; norm_num
  have hw012 : (∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), TauCeti.realCliffordWeight 2 2 i) = -1 := by
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      TauCeti.realCliffordWeight_of_lt (by decide), TauCeti.realCliffordWeight_of_lt (by decide),
      TauCeti.realCliffordWeight_of_le (by decide)]; norm_num
  rw [hw0, hw12, hw012, one_smul, neg_one_smul, neg_one_smul]; abel

/-- Row-monomial $4 \times 4$ real generator matrices $\hat{e}_1, \hat{e}_2, \hat{e}_3, \hat{e}_4$
of $Cl_{2,2}$. -/
def cl22GenMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1], monoMat ![1, 0, 3, 2] ![1, 1, 1, 1],
    monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1], monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1]]

theorem cl22GenMat_def :
    cl22GenMat = ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1], monoMat ![1, 0, 3, 2] ![1, 1, 1, 1],
      monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1], monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1]] := by rfl

theorem cl22GenMat_zero : cl22GenMat 0 = monoMat ![0, 1, 2, 3] ![1, -1, -1, 1] := by rfl
theorem cl22GenMat_one : cl22GenMat 1 = monoMat ![1, 0, 3, 2] ![1, 1, 1, 1] := by rfl
theorem cl22GenMat_two : cl22GenMat 2 = monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1] := by rfl
theorem cl22GenMat_three : cl22GenMat 3 = monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1] := by rfl

/-- Standard matrix-unit expansion of the four $Cl_{2,2}$ vector generator matrices. -/
theorem cl22GenMat_matE_expansions :
    cl22GenMat 0 = matE 0 0 - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl22GenMat 1 = matE 0 1 + matE 1 0 + matE 2 3 + matE 3 2 ∧
      cl22GenMat 2 = -matE 0 1 + matE 1 0 - matE 2 3 + matE 3 2 ∧
      cl22GenMat 3 = -matE 0 2 + matE 1 3 + matE 2 0 - matE 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext r c; fin_cases r <;> fin_cases c <;> simp [cl22GenMat_def, monoMat_apply, matE_apply])

private lemma cl22GenMat_sq (i : Fin 4) :
    cl22GenMat i * cl22GenMat i =
      algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) (TauCeti.realCliffordWeight 2 2 i) := by
  rw [Algebra.algebraMap_eq_smul_one, cl22GenMat_def]
  fin_cases i <;>
    [rw [TauCeti.realCliffordWeight_of_lt (by decide)];
     rw [TauCeti.realCliffordWeight_of_lt (by decide)];
     rw [TauCeti.realCliffordWeight_of_le (by decide)];
     rw [TauCeti.realCliffordWeight_of_le (by decide)]] <;>
    exact monoMat_sq_eq_smul_one (fun r ↦ by fin_cases r <;> rfl) (fun r ↦ by fin_cases r <;> simp)

private lemma cl22GenMat_anticomm (i j : Fin 4) (hij : i < j) :
    cl22GenMat i * cl22GenMat j + cl22GenMat j * cl22GenMat i = 0 := by
  rw [cl22GenMat_def]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact monoMat_anticomm (fun r ↦ by fin_cases r <;> rfl)
        (fun r ↦ by fin_cases r <;> norm_num)

private lemma cl22GenMat_conjTranspose (i : Fin 4) :
    (cl22GenMat i)ᴴ = TauCeti.realCliffordWeight 2 2 i • cl22GenMat i := by
  rw [cl22GenMat_def]
  fin_cases i <;>
    [rw [TauCeti.realCliffordWeight_of_lt (by decide)];
     rw [TauCeti.realCliffordWeight_of_lt (by decide)];
     rw [TauCeti.realCliffordWeight_of_le (by decide)];
     rw [TauCeti.realCliffordWeight_of_le (by decide)]] <;>
    exact monoMat_conjTranspose_eq (fun r ↦ by fin_cases r <;> rfl)
      (fun r ↦ by fin_cases r <;> simp)

private noncomputable def cl22Lift : RealCl 2 2 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  realClLiftAlgHom (p := 2) (q := 2) cl22GenMat cl22GenMat_sq cl22GenMat_anticomm

private lemma cl22Lift_gen (i : Fin 4) : cl22Lift (realGen 2 2 i) = cl22GenMat i :=
  realClLiftAlgHom_gen (p := 2) (q := 2) cl22GenMat cl22GenMat_sq cl22GenMat_anticomm i

private lemma cl22Lift_cl22P : cl22Lift cl22P = matE 0 0 := by
  rw [cl22P_expansion, map_smul, map_add, map_add, map_add, map_one,
    realBlade_singleton, realBlade_pair (by decide : (1 : Fin 4) < 2),
    realBlade_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2),
    map_mul, map_mul, map_mul, cl22Lift_gen 0, cl22Lift_gen 1, cl22Lift_gen 2,
    cl22GenMat_zero, cl22GenMat_one, cl22GenMat_two, monoMat_mul_monoMat, monoMat_mul_monoMat]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, monoMat_apply, matE_apply,
      Function.comp_apply, smul_eq_mul] <;> norm_num

private lemma cl22Lift_cl22S (i : Fin 4) : cl22Lift (cl22S i) = matE i 0 := by
  rw [cl22S_def, map_mul, cl22Lift_cl22P, matE_eq_colMat 0 0]
  fin_cases i
  · change cl22Lift (realBlade 2 2 ∅) * colMat 0 (Pi.single 0 1) = matE 0 0
    rw [realBlade_empty, map_one, one_mul, ← matE_eq_colMat]
  · change cl22Lift (realBlade 2 2 {1}) * colMat 0 (Pi.single 0 1) = matE 1 0
    rw [realBlade_singleton, cl22Lift_gen 1, cl22GenMat_one, monoMat_mul_colMat, matE_eq_colMat]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  · change cl22Lift (realBlade 2 2 {3}) * colMat 0 (Pi.single 0 1) = matE 2 0
    rw [realBlade_singleton, cl22Lift_gen 3, cl22GenMat_three, monoMat_mul_colMat, matE_eq_colMat]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  · change cl22Lift (realBlade 2 2 {1, 3}) * colMat 0 (Pi.single 0 1) = matE 3 0
    rw [realBlade_pair (by decide : (1 : Fin 4) < 3), map_mul, cl22Lift_gen 1, cl22Lift_gen 3,
      cl22GenMat_one, cl22GenMat_three, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
      matE_eq_colMat]
    ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma cl22Lift_sum_cl22S (v : Fin 4 → ℝ) :
    cl22Lift (∑ i : Fin 4, v i • cl22S i) = colMat 0 v := by
  rw [map_sum]; ext r c
  simp only [Matrix.sum_apply, map_smul, cl22Lift_cl22S, Matrix.smul_apply, matE_apply,
    colMat_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases r <;> fin_cases c <;> simp

private lemma cl22Lift_realDagger (x : RealCl 2 2) :
    cl22Lift (realDagger 2 2 x) = (cl22Lift x)ᴴ :=
  realClLift_realDagger cl22Lift
    (fun i ↦ by rw [cl22Lift_gen]; exact cl22GenMat_conjTranspose i) x

private lemma conjTranspose_matE_real (i j : Fin 4) :
    ((matE i j : Matrix (Fin 4) (Fin 4) ℝ))ᴴ = matE j i := by
  rw [matE_def, matE_def, Matrix.conjTranspose_single, star_one]

private lemma cl22Lift_bijective : Function.Bijective cl22Lift := by
  have hsurj : Function.Surjective cl22Lift.toLinearMap := fun M ↦ by
    refine ⟨∑ r : Fin 4, ∑ c : Fin 4, M r c • (cl22S r * realDagger 2 2 (cl22S c)), ?_⟩
    change cl22Lift _ = M
    have hunit : ∀ r c : Fin 4,
        (matE r 0 : Matrix (Fin 4) (Fin 4) ℝ) * (matE c 0)ᴴ = matE r c := fun r c ↦ by
      rw [conjTranspose_matE_real, matE_def, matE_def, matE_def, Matrix.single_mul_single_same,
        mul_one]
    simp only [map_sum, map_smul, map_mul, cl22Lift_realDagger, cl22Lift_cl22S, hunit]
    ext u w; rw [Matrix.sum_apply, Finset.sum_eq_single u]
    · rw [Matrix.sum_apply, Finset.sum_eq_single w]
      · simp [matE_apply]
      · intro k _ hkw; simp [matE_apply, hkw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    · intro k _ hku; rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [matE_apply, hku]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hfin : Module.finrank ℝ (RealCl 2 2) = Module.finrank ℝ (Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm, finrank_matrix_over, Module.finrank_self]
    norm_num
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{2,2} \simeq_{\mathbb{R}} M_4(\mathbb{R})$. -/
noncomputable def cl22AlgEquiv : RealCl 2 2 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  AlgEquiv.ofBijective cl22Lift cl22Lift_bijective

private lemma cl22AlgEquiv_apply_eq_lift (x : RealCl 2 2) : cl22AlgEquiv x = cl22Lift x := by rfl

@[simp] theorem cl22AlgEquiv_gen (i : Fin 4) : cl22AlgEquiv (realGen 2 2 i) = cl22GenMat i := by
  rw [cl22AlgEquiv_apply_eq_lift, cl22Lift_gen]

/-- Under `cl22AlgEquiv`, the initial idempotent $P$ maps to $E_{11}$ (`matE 0 0`). -/
@[simp] theorem cl22AlgEquiv_cl22P : cl22AlgEquiv cl22P = matE 0 0 := by
  rw [cl22AlgEquiv_apply_eq_lift, cl22Lift_cl22P]

/-- Under `cl22AlgEquiv`, the $k$-th spinor basis element $S_k$ maps to $E_{k+1, 1}$ (`matE k 0`).
-/
@[simp] theorem cl22AlgEquiv_cl22S (k : Fin 4) : cl22AlgEquiv (cl22S k) = matE k 0 := by
  rw [cl22AlgEquiv_apply_eq_lift, cl22Lift_cl22S]

private lemma cl22AlgEquiv_realDagger (x : RealCl 2 2) :
    cl22AlgEquiv (realDagger 2 2 x) = (cl22AlgEquiv x)ᴴ := by
  rw [cl22AlgEquiv_apply_eq_lift, cl22AlgEquiv_apply_eq_lift, cl22Lift_realDagger]

private lemma matE_zero_mul_mul_matE_zero (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (matE 0 i : Matrix (Fin 4) (Fin 4) ℝ) * M * matE j 0 = M i j • matE 0 0 := by
  ext r c
  have hleft : ∀ k : Fin 4, ((matE 0 i : Matrix (Fin 4) (Fin 4) ℝ) * M) r k =
      if r = 0 then M i k else 0 := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hr : r = 0
      · subst hr; simp [matE_apply]
      · simp [matE_apply, Ne.symm hr, hr]
    · intro l _ hli; simp [matE_apply, hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hleft j, Matrix.smul_apply, matE_apply]
    by_cases hr : r = 0 <;> by_cases hc : c = 0 <;> simp [hr, hc, eq_comm]
  · intro k _ hkj; simp [matE_apply, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Spinor-basis Gram orthogonality $S_i^\dagger S_j = \delta_{ij} P$ in $Cl_{2,2}$. -/
theorem cl22S_dagger_mul_cl22S (i j : Fin 4) :
    realDagger 2 2 (cl22S i) * cl22S j = if i = j then cl22P else 0 := by
  apply cl22AlgEquiv.injective
  have h1 : (matE 0 i : Matrix (Fin 4) (Fin 4) ℝ) * matE j 0 =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • matE 0 0 := by
    simpa using matE_zero_mul_mul_matE_zero (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  rw [map_mul, cl22AlgEquiv_realDagger, cl22AlgEquiv_cl22S, cl22AlgEquiv_cl22S,
    conjTranspose_matE_real, h1]
  by_cases hij : i = j
  · subst hij; simp [cl22AlgEquiv_cl22P]
  · simp [hij]

/-- Sandwich entry formula $E_{ij}(\mathbf{e}_k) = \widetilde{S_i^\sharp} \mathbf{e}_k S_j =
(\hat{e}_k)_{ij} P$ for the $Cl_{2,2}$ vector generators. -/
theorem cl22_entry_formula_gen (k i j : Fin 4) :
    realDagger 2 2 (cl22S i) * realGen 2 2 k * cl22S j = cl22GenMat k i j • cl22P := by
  apply cl22AlgEquiv.injective
  rw [map_mul, map_mul, cl22AlgEquiv_realDagger, cl22AlgEquiv_cl22S, cl22AlgEquiv_gen,
    cl22AlgEquiv_cl22S, conjTranspose_matE_real, matE_zero_mul_mul_matE_zero, map_smul,
    cl22AlgEquiv_cl22P]

/-- Sandwich entry formula $E_{ij}(S_k) = \widetilde{S_i^\sharp} S_k S_j = (E_{k+1, 1})_{ij} P$. -/
theorem cl22_entry_formula_spinorBasis (k i j : Fin 4) :
    realDagger 2 2 (cl22S i) * cl22S k * cl22S j =
      (matE k 0 : Matrix (Fin 4) (Fin 4) ℝ) i j • cl22P := by
  apply cl22AlgEquiv.injective
  rw [map_mul, map_mul, cl22AlgEquiv_realDagger, cl22AlgEquiv_cl22S, cl22AlgEquiv_cl22S,
    cl22AlgEquiv_cl22S, conjTranspose_matE_real, matE_zero_mul_mul_matE_zero, map_smul,
    cl22AlgEquiv_cl22P]

/-- `cl22P` is an idempotent element ($P^2 = P$) in $Cl_{2,2}$. -/
theorem isIdempotentElem_cl22P : IsIdempotentElem cl22P := by
  rw [IsIdempotentElem]; apply cl22AlgEquiv.injective
  rw [map_mul, cl22AlgEquiv_cl22P, (isIdempotentElem_matE (0 : Fin 4)).eq]

/-- `cl22P` is a primitive idempotent in $Cl_{2,2}$. -/
theorem isPrimitiveIdempotent_cl22P : TauCeti.IsPrimitiveIdempotent cl22P := by
  have hmat := isPrimitiveIdempotent_matE (0 : Fin 4) (D := ℝ)
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq isIdempotentElem_cl22P
    (fun h0 ↦ hmat.ne_zero (by rw [← cl22AlgEquiv_cl22P, h0, map_zero])) (fun f hf hef hfe ↦ ?_)
  have hf' : IsIdempotentElem (cl22AlgEquiv f) := by rw [IsIdempotentElem, ← map_mul, hf.eq]
  have hef' : matE 0 0 * cl22AlgEquiv f = cl22AlgEquiv f := by
    rw [← cl22AlgEquiv_cl22P, ← map_mul, hef]
  have hfe' : cl22AlgEquiv f * matE 0 0 = cl22AlgEquiv f := by
    rw [← cl22AlgEquiv_cl22P, ← map_mul, hfe]
  rcases hmat.eq_zero_or_eq hf' hef' hfe' with h0 | heq
  · exact Or.inl (cl22AlgEquiv.injective (h0.trans (map_zero _).symm))
  · exact Or.inr (cl22AlgEquiv.injective (heq.trans cl22AlgEquiv_cl22P.symm))

/-- Two-sided corner collapse $P x P = (\hat{x})_{00} P$ in $Cl_{2,2}$. -/
theorem cl22_P_mul_mul_P (x : RealCl 2 2) :
    cl22P * x * cl22P = (cl22AlgEquiv x 0 0) • cl22P := by
  apply cl22AlgEquiv.injective
  rw [map_mul, map_mul, cl22AlgEquiv_cl22P, matE_zero_mul_mul_matE_zero, map_smul,
    cl22AlgEquiv_cl22P]

/-- Left multiplication by $P$ projects the spinor basis $S$ onto $K(1) = P$. -/
theorem cl22_P_mul_cl22S (i : Fin 4) :
    cl22P * cl22S i = if i = 0 then cl22P else 0 := by
  have hPdag : realDagger 2 2 (cl22S 0) = cl22P := by
    apply cl22AlgEquiv.injective
    rw [cl22AlgEquiv_realDagger, cl22AlgEquiv_cl22S, cl22AlgEquiv_cl22P, conjTranspose_matE_real]
  simpa [hPdag, eq_comm] using cl22S_dagger_mul_cl22S 0 i

/-- Canonical ring isomorphism identifying the corner division ring $P Cl_{2,2} P$ with
$\mathbb{R}$. -/
noncomputable def cl22CornerRingEquiv : isIdempotentElem_cl22P.Corner ≃+* ℝ :=
  cornerRingEquivOfMapMatE (0 : Fin 4) cl22AlgEquiv.toRingEquiv isIdempotentElem_cl22P
    cl22AlgEquiv_cl22P

@[simp]
theorem cl22CornerRingEquiv_apply (x : isIdempotentElem_cl22P.Corner) :
    cl22CornerRingEquiv x = cl22AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply (0 : Fin 4) cl22AlgEquiv.toRingEquiv isIdempotentElem_cl22P
    cl22AlgEquiv_cl22P x

/-- The corner ring $P Cl_{2,2} P$ of `cl22P` is ring-isomorphic to $\mathbb{R}$. -/
theorem nonempty_cl22Corner_ringEquiv_real :
    Nonempty (isIdempotentElem_cl22P.Corner ≃+* ℝ) := ⟨cl22CornerRingEquiv⟩

/-- $S_0, S_1, S_2, S_3$ form an $\mathbb{R}$-linearly independent spanning set of $Cl_{2,2} P$. -/
theorem linearIndependent_and_span_cl22S :
    LinearIndependent ℝ cl22S ∧
      Submodule.span ℝ (Set.range cl22S) =
        (Ideal.span {cl22P} : Ideal (RealCl 2 2)).restrictScalars ℝ := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_, le_antisymm ?_ ?_⟩
  · have hmat : colMat (0 : Fin 4) g = colMat 0 0 := by
      rw [← cl22Lift_sum_cl22S, ← cl22AlgEquiv_apply_eq_lift, hg, map_zero, colMat_zero]
    exact fun i ↦ congrFun (colMat_injective 0 hmat) i
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [Submodule.coe_restrictScalars, SetLike.mem_coe, cl22S_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · intro x hx
    have hxP : x * cl22P = x :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self isIdempotentElem_cl22P).mp hx
    let v : Fin 4 → ℝ := fun r ↦ cl22AlgEquiv x r 0
    have hx_eq : x = ∑ i : Fin 4, v i • cl22S i := by
      apply cl22AlgEquiv.injective
      rw [cl22AlgEquiv_apply_eq_lift (∑ i : Fin 4, v i • cl22S i), cl22Lift_sum_cl22S]
      have hmat : cl22AlgEquiv x * matE 0 0 = cl22AlgEquiv x := by
        rw [← cl22AlgEquiv_cl22P, ← map_mul, hxP]
      ext r c; rw [← hmat, Matrix.mul_apply, Finset.sum_eq_single 0]
      · by_cases hc : c = 0
        · subst hc; simp [v, matE_apply]
        · simp [matE_apply, Ne.symm hc, hc]
      · intro k _ hk; simp [matE_apply, hk.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ### General spinor, matrix form, and squared spinor norm -/

/-- General algebraic spinor $\Psi(s) = \sum_{i=0}^3 s_i S_i$ in $Cl_{2,2} P$. -/
noncomputable def cl22Spinor (s : Fin 4 → ℝ) : RealCl 2 2 := ∑ i : Fin 4, s i • cl22S i

theorem cl22Spinor_def (s : Fin 4 → ℝ) : cl22Spinor s = ∑ i : Fin 4, s i • cl22S i := by rfl

/-- Factored presentation $\Psi = (s_0 + s_1 \mathbf{e}_2 + s_2 \mathbf{e}_4 +
s_3 \mathbf{e}_{24}) P$. -/
theorem cl22Spinor_factored (s : Fin 4 → ℝ) :
    cl22Spinor s =
      (s 0 • 1 + s 1 • realGen 2 2 1 + s 2 • realGen 2 2 3 +
          s 3 • realBlade 2 2 {1, 3}) * cl22P := by
  rw [cl22Spinor_def, Fin.sum_univ_four]
  simp only [cl22S_def, cl22BasisBlades_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [realBlade_empty, realBlade_singleton, realBlade_singleton]
  simp only [← smul_mul_assoc, ← add_mul]

/-- Full 16-blade grouped multivector expansion of a general $Cl_{2,2}$ spinor. -/
theorem cl22Spinor_expansion (s : Fin 4 → ℝ) :
    cl22Spinor s =
      (s 0 * 4⁻¹) • (1 + realBlade 2 2 {0} + realBlade 2 2 {1, 2} + realBlade 2 2 {0, 1, 2}) +
        (s 1 * 4⁻¹) •
          (realBlade 2 2 {1} + realBlade 2 2 {2} - realBlade 2 2 {0, 1} - realBlade 2 2 {0, 2}) +
        (s 2 * 4⁻¹) • (realBlade 2 2 {3} - realBlade 2 2 {0, 3} +
          realBlade 2 2 {1, 2, 3} - realBlade 2 2 {0, 1, 2, 3}) +
        (s 3 * 4⁻¹) • (realBlade 2 2 {1, 3} + realBlade 2 2 {2, 3} +
          realBlade 2 2 {0, 1, 3} + realBlade 2 2 {0, 2, 3}) := by
  rw [cl22Spinor_def, Fin.sum_univ_four, cl22S_zero, cl22S_one, cl22S_two, cl22S_three]
  simp only [smul_smul]

/-- Matrix representation $\hat{\Psi} = \mathrm{colMat}\, 0\, s = s_0 E_{11} + s_1 E_{21} +
s_2 E_{31} + s_3 E_{41}$. -/
theorem cl22AlgEquiv_spinor (s : Fin 4 → ℝ) :
    cl22AlgEquiv (cl22Spinor s) = colMat 0 s ∧
      colMat 0 s = s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℝ) + s 1 • matE 1 0 +
        s 2 • matE 2 0 + s 3 • matE 3 0 := by
  refine ⟨by rw [cl22Spinor_def, cl22AlgEquiv_apply_eq_lift, cl22Lift_sum_cl22S], ?_⟩
  ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]

private lemma negIndexFinset_mask (b₀ b₁ b₂ b₃ : Bool) :
    let S := maskFin4 b₀ b₁ b₂ b₃
    S.card = 2 →
      (∀ i : Fin 4,
        -(bladeSignInt 2 2 S {i} * bladeSignInt 2 2 (S ∆ {i}) S) =
          if (i : ℕ) < 2 then 1 else -1) →
      S = {2, 3} := by revert b₀ b₁ b₂ b₃; decide

private lemma negIndexFinset_two_two : negIndexFinset 2 2 = {2, 3} := by
  have hcard : (negIndexFinset 2 2).card = 2 := card_negIndexFinset 2 2
  have hgen : ∀ i : Fin 4,
      -(bladeSignInt 2 2 (negIndexFinset 2 2) {i} *
          bladeSignInt 2 2 (negIndexFinset 2 2 ∆ {i}) (negIndexFinset 2 2)) =
        if (i : ℕ) < 2 then 1 else -1 := fun i ↦ by
    have hdag := realDagger_eq_negBlade_reverse (p := 2) (q := 2) ⟨1, rfl⟩ (realGen 2 2 i)
    have hrev : CliffordAlgebra.reverse (realGen 2 2 i) = realGen 2 2 i := by
      rw [realGen_def, CliffordAlgebra.reverse_ι]
    have hpow : (-1 : ℝ) ^ (2 * (2 + 1) / 2) = -1 := by norm_num
    have hsymm : (negIndexFinset 2 2 ∆ {i}) ∆ negIndexFinset 2 2 = {i} := by ext x; simp
    rw [realDagger_gen, hrev, hpow, neg_one_smul, ← realBlade_singleton 2 2 i,
      realBlade_mul_eq_signInt, smul_mul_assoc, realBlade_mul_eq_signInt, hsymm, smul_smul,
      ← neg_smul, smul_realBlade_eq_iff, ← Int.cast_mul, ← Int.cast_neg] at hdag
    by_cases hi : (i : ℕ) < 2
    · rw [TauCeti.realCliffordWeight_of_lt hi] at hdag
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      exact Int.cast_injective (hdag.symm.trans Int.cast_one.symm)
    · rw [TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)] at hdag
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Int.cast_injective (hdag.symm.trans (by norm_num))
  rw [eq_maskFin4 (negIndexFinset 2 2)] at hcard hgen ⊢
  exact negIndexFinset_mask _ _ _ _ hcard hgen

private lemma scalarTrace_cl22P :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 2) cl22P = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl22P_expansion, map_smul, map_add, map_add, map_add, ← realBlade_empty 2 2]
  simp only [scalarTrace_realBlade]
  have h0 : ({0} : Finset (Fin 4)) ≠ ∅ := by decide
  have h12 : ({1, 2} : Finset (Fin 4)) ≠ ∅ := by decide
  have h012 : ({0, 1, 2} : Finset (Fin 4)) ≠ ∅ := by decide
  simp [h0, h12, h012]; norm_num

/-- Squared Hermitian spinor norm in $Cl_{2,2}$:
$\|\Psi\|^2 = -\langle \mathbf{e}_{34} \widetilde{\Psi} \mathbf{e}_{34} \Psi \rangle_0 =
\frac{1}{4}(s_0^2 + s_1^2 + s_2^2 + s_3^2)$. -/
theorem cl22Spinor_normSq (s : Fin 4 → ℝ) :
    realSpinorNormSq 2 2 (cl22Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 2)
          (realBlade 2 2 {2, 3} * CliffordAlgebra.reverse (cl22Spinor s) *
            realBlade 2 2 {2, 3} * cl22Spinor s) ∧
      realSpinorNormSq 2 2 (cl22Spinor s) =
        (4⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_negBlade_reverse (p := 2) (q := 2) ⟨1, rfl⟩ (cl22Spinor s)
    have hpow : (-1 : ℝ) ^ (2 * (2 + 1) / 2) = -1 := by norm_num
    rw [negIndexFinset_two_two, hpow, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hv : ∑ r : Fin 4, star (s r) * s r =
        algebraMap ℝ ℝ (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
      rw [Fin.sum_univ_four]
      simp only [star_trivial, Algebra.algebraMap_self, RingHom.id_apply]; ring
    have hadj : ∀ i : Fin 4,
        (cl22AlgEquiv.toAlgHom (realGen 2 2 i))ᴴ =
          TauCeti.realCliffordWeight 2 2 i • cl22AlgEquiv.toAlgHom (realGen 2 2 i) := fun i ↦ by
      change (cl22AlgEquiv (realGen 2 2 i))ᴴ =
        TauCeti.realCliffordWeight 2 2 i • cl22AlgEquiv (realGen 2 2 i)
      rw [cl22AlgEquiv_gen]; exact cl22GenMat_conjTranspose i
    have htr := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl22AlgEquiv.toAlgHom
      cl22AlgEquiv.injective hadj cl22AlgEquiv_cl22P scalarTrace_cl22P
      (cl22AlgEquiv_spinor s).1 hv).1
    rw [htr, show ((2 : ℝ)⁻¹) ^ 2 = 4⁻¹ by norm_num]

end Papers.arxiv_2412_14677
