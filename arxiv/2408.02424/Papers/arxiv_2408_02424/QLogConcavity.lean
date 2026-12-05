module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2408_02424.QMahonianTypeB

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strong $q$-Log-Concavity, Log-Concavity, and Unimodality of Type-$B$ Mahonian Numbers

Formalizes Section 5 of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`), proving
strong $q$-log-concavity of $(i_{B_q}(n, k))_{0 \le k \le n^2}$ via Sagan's weight-preserving
path-switching involution, verifying the worked example at $(n, k) = (2, 2)$, and deducing
log-concavity and unimodality of $(i_B(n, k))_{0 \le k \le n^2}$ at $q = 1$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 1232–1532):
- Coefficientwise nonnegativity, $q$-log-concavity, and strong $q$-log-concavity (lines 1233–1255):
  `IsQNonneg`, `IsQLogConcave`, `IsStronglyQLogConcave`, `IsStronglyQLogConcave.isQLogConcave`,
  `exists_isQLogConcave_not_isStronglyQLogConcave`, `IsQLogConcave.isLogConcaveSeq_eval`,
  `IsQLogConcave.isUnimodalFin_eval`.
- Path products (`\label{RRGH}`, lines 1267–1281): `ShiftedTypeBPath`,
  `shiftedTypeBPathEquiv`, `qTypeBMahonian_mul_eq_sum_shiftedTypeBPath`,
  `qTypeBMahonian_sq_eq_sum_shiftedTypeBPath`.
- Sagan's path-switching involution (`\label{dfinv}`, lines 1287–1396):
  `GridPath.verticalStepSet`, `IsValidSwitchCol`, `isValidSwitchCol_iff_vertices_and_union_card`,
  `isValidSwitchCol_iff_switched_bounds`, `lastValidSwitchCol`, `saganSwitchVertex`,
  `saganSwitch`, `exists_validSwitchCol_of_minusPair`, `saganInjection`, `saganSignedInvolution`.
- Strong $q$-log-concavity (`\label{tmr}`, lines 1400–1434):
  `unmatchedPlusPairs`, `qTypeBMahonian_mul_sub_eq_signed_sum`,
  `qTypeBMahonian_mul_eq_add_unmatched`, `natPolyQTypeBMahonian_exists_add`,
  `qTypeBMahonian_strongly_qLogConcave`, `coeff_polyQTypeBMahonian_mul_sub_nonneg`,
  `qTypeBMahonian_qLogConcave`, `qTypeBMahonian_mul_le`, `qTypeBMahonian_isLogConcaveSeq`.
- Worked example (`\label{Fig3}`, lines 1436–1524): `example_fig3_polynomials`,
  `fig3MinusPath1`, `fig3MinusPath2`, `fig3PlusPath1`, `fig3PlusPath2`, `fig3_saganSwitch_spec`.
- Specialization at $q = 1$ (Corollary at lines 1529–1531): `typeBMahonian_mul_le`,
  `typeBMahonian_isLogConcaveSeq_nat`, `typeBMahonian_isLogConcaveSeq`,
  `typeBMahonian_isLogConcaveSeq_real`, `typeBMahonian_isLogConcaveFin`,
  `typeBMahonian_hasNoInternalZerosFin`, `typeBMahonian_isUnimodalFin`,
  `typeBMahonian_isUnimodalFin_nat`, `typeBMahonian_isUnimodalFin_real`.

## Formalization Notes

In Definition `\label{dfinv}` (`paper.tex:1294–1295`), the phrasing requiring the number of vertical
steps *"of $P_1$ and $P_2$ all together"* at the vertical level $m$ of $v_0$ not to exceed $2m - 1$
must count the cardinality of the **union** of vertical unit segments of $P_1$ and $P_2$ at level
$m$ (`#(P₁.1.verticalStepSet m ∪ P₂.1.verticalStepSet m) ≤ 2 * m - 1`, matching Sagan's criterion
that both switched paths remain bounded by $2m - 1$, proved equivalent in
`isValidSwitchCol_iff_vertices_and_union_card` and `isValidSwitchCol_iff_switched_bounds`),
together with fixing unmatched plus pairs so $\varphi_I$ is an involution on the whole signed union;
requiring the literal sum $a_m + b_m \le 2m - 1$ fails on valid minus pairs (refuted in
`Errata.lean`).
-/

public section

namespace Papers.arxiv_2408_02424

open scoped Finset Polynomial

/-! ### 1. Coefficientwise Nonnegativity, $q$-Log-Concavity, and Strong $q$-Log-Concavity -/

/-- Coefficientwise polynomial nonnegativity $p(q) \ge_q 0$. -/
def IsQNonneg {R : Type*} [Semiring R] [Preorder R] (p : R[X]) : Prop := ∀ d : ℕ, 0 ≤ p.coeff d
@[simp, grind =] theorem isQNonneg_iff {R : Type*} [Semiring R] [Preorder R] {p : R[X]} :
    IsQNonneg p ↔ ∀ d : ℕ, 0 ≤ p.coeff d := by rfl
/-- The zero polynomial is coefficientwise nonnegative. -/
theorem isQNonneg_zero {R : Type*} [Semiring R] [Preorder R] :
    IsQNonneg (0 : R[X]) := fun _ ↦ by simp
/-- A finite sum of coefficientwise nonnegative polynomials is coefficientwise nonnegative. -/
theorem isQNonneg_sum {R ι : Type*} [Semiring R] [Preorder R] [AddLeftMono R] (s : Finset ι)
    (f : ι → R[X]) (hf : ∀ i ∈ s, IsQNonneg (f i)) : IsQNonneg (∑ i ∈ s, f i) := fun d ↦ by
  rw [← Polynomial.lcoeff_apply, map_sum]; exact Finset.sum_nonneg fun i hi ↦ hf i hi d
/-- Every monomial `X ^ m` is coefficientwise nonnegative. -/
theorem isQNonneg_X_pow {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] (m : ℕ) :
    IsQNonneg ((Polynomial.X : R[X]) ^ m) := fun d ↦ by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
/-- Products of coefficientwise nonnegative polynomials remain coefficientwise nonnegative. -/
theorem IsQNonneg.mul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {p q : R[X]}
    (hp : IsQNonneg p) (hq : IsQNonneg q) : IsQNonneg (p * q) := fun d ↦ by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hp ij.1) (hq ij.2)
/-- Evaluating a coefficientwise nonnegative polynomial at `q ≥ 0` yields a nonnegative value. -/
theorem IsQNonneg.eval_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {p : R[X]} (hp : IsQNonneg p) {q : R} (hq : 0 ≤ q) : 0 ≤ p.eval q := by
  rw [Polynomial.eval_eq_sum]; exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hp e) (pow_nonneg hq e)
/-- Evaluating a nonzero coefficientwise nonnegative polynomial at `q > 0` yields a positive
value. -/
theorem IsQNonneg.eval_pos_of_ne_zero {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : R[X]} (hp : IsQNonneg p) (hp0 : p ≠ 0) {q : R} (hq : 0 < q) :
    0 < p.eval q := by
  obtain ⟨d, hd⟩ := Polynomial.support_nonempty.mpr hp0
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact lt_of_lt_of_le
    (mul_pos (lt_of_le_of_ne (hp d) (Ne.symm (Polynomial.mem_support_iff.mp hd))) (pow_pos hq d))
    (Finset.single_le_sum (fun e _ ↦ mul_nonneg (hp e) (pow_nonneg hq.le e)) hd)
/-- Evaluating an integer polynomial with nonnegative coefficients at `q ≥ 0` is nonnegative. -/
theorem IsQNonneg.aeval_int_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {p : ℤ[X]} (hp : IsQNonneg p) {q : R} (hq : 0 ≤ q) : 0 ≤ Polynomial.aeval q p := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]; refine IsQNonneg.eval_nonneg (fun d ↦ ?_) hq
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hp d)
  rw [Polynomial.coeff_map, hm, map_natCast]; exact Nat.cast_nonneg m

/-- Polynomial $q$-log-concavity $A_k(q)^2 - A_{k-1}(q) A_{k+1}(q) \ge_q 0$. -/
def IsQLogConcave {R : Type*} [CommRing R] [Preorder R] (A : ℕ → R[X]) : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsQNonneg (A k ^ 2 - A (k - 1) * A (k + 1))
@[simp, grind =] theorem isQLogConcave_iff {R : Type*} [CommRing R] [Preorder R] {A : ℕ → R[X]} :
    IsQLogConcave A ↔ ∀ k : ℕ, 1 ≤ k → IsQNonneg (A k ^ 2 - A (k - 1) * A (k + 1)) := by rfl
/-- Strong $q$-log-concavity $A_l(q) A_k(q) - A_{l-1}(q) A_{k+1}(q) \ge_q 0$. -/
def IsStronglyQLogConcave {R : Type*} [CommRing R] [Preorder R] (A : ℕ → R[X]) : Prop :=
  ∀ l k : ℕ, 1 ≤ l → l ≤ k → IsQNonneg (A l * A k - A (l - 1) * A (k + 1))
@[simp, grind =] theorem isStronglyQLogConcave_iff {R : Type*} [CommRing R] [Preorder R]
    {A : ℕ → R[X]} : IsStronglyQLogConcave A ↔
      ∀ l k : ℕ, 1 ≤ l → l ≤ k → IsQNonneg (A l * A k - A (l - 1) * A (k + 1)) := by rfl
/-- Every strongly $q$-log-concave polynomial sequence is $q$-log-concave. -/
theorem IsStronglyQLogConcave.isQLogConcave {R : Type*} [CommRing R] [Preorder R] {A : ℕ → R[X]}
    (hA : IsStronglyQLogConcave A) : IsQLogConcave A := fun k hk ↦ by
  simpa only [sq] using hA k k hk le_rfl
/-- Explicit sequence of coefficientwise nonnegative polynomials that is $q$-log-concave without
being strongly $q$-log-concave. -/
theorem exists_isQLogConcave_not_isStronglyQLogConcave :
    ∃ A : ℕ → ℤ[X], (∀ k, IsQNonneg (A k)) ∧ IsQLogConcave A ∧ ¬ IsStronglyQLogConcave A := by
  let p₀ : ℤ[X] := 1 + 5 * Polynomial.X + Polynomial.X ^ 2
  let p₁ : ℤ[X] := 2 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2
  let A : ℕ → ℤ[X] := fun | 0 => p₀ | 1 => p₁ | 2 => p₁ | 3 => p₀ | _ + 4 => 0
  have hp₀ : IsQNonneg p₀ := fun d ↦ by
    dsimp [p₀]; rcases d with _ | _ | _ | d <;> norm_num [Polynomial.coeff_one, Polynomial.coeff_X]
  have hp₁ : IsQNonneg p₁ := fun d ↦ by
    dsimp [p₁]; rcases d with _ | _ | _ | d <;> norm_num [Polynomial.coeff_one, Polynomial.coeff_X]
  have hdiff : IsQNonneg (p₁ ^ 2 - p₀ * p₁) := by
    rw [isQNonneg_iff, show p₁ ^ 2 - p₀ * p₁ =
      2 + 2 * Polynomial.X + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 by dsimp [p₀, p₁]; ring]
    intro d; rcases d with _ | _ | _ | _ | _ | d <;>
      norm_num [Polynomial.coeff_one, Polynomial.coeff_X]
  refine ⟨A, fun k ↦ ?_, fun k hk ↦ ?_, fun hstrong ↦ ?_⟩
  · rcases k with _ | _ | _ | _ | k <;> [exact hp₀; exact hp₁; exact hp₁; exact hp₀; simp [A]]
  · rcases k with _ | _ | _ | _ | k <;> [omega; simpa [A] using hdiff;
      simpa [A, mul_comm] using hdiff; simpa [A, sq] using hp₀.mul hp₀; simp [A]]
  · have h12 : 0 ≤ (A 1 * A 2 - A 0 * A 3).coeff 2 := hstrong 1 2 le_rfl (by decide) 2
    have hc : (A 1 * A 2 - A 0 * A 3).coeff 2 = -3 := by
      rw [show A 1 * A 2 - A 0 * A 3 = 3 + 6 * Polynomial.X - 3 * Polynomial.X ^ 2 +
        6 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 by dsimp [A, p₀, p₁]; ring]
      norm_num [Polynomial.coeff_one, Polynomial.coeff_X]
    linarith
/-- Evaluating a $q$-log-concave polynomial sequence at `q ≥ 0` produces a log-concave sequence. -/
theorem IsQLogConcave.isLogConcaveSeq_eval {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {A : ℕ → R[X]} (hA : IsQLogConcave A) {q : R} (hq : 0 ≤ q) :
    IsLogConcaveSeq (fun k ↦ (A k).eval q) := fun k hk ↦
  ⟨hk, sub_nonneg.mp (by simpa using (hA k hk).eval_nonneg hq)⟩
/-- Evaluating an integer $q$-log-concave polynomial sequence at `q ≥ 0` produces a log-concave
sequence. -/
theorem IsQLogConcave.isLogConcaveSeq_aeval_int {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {A : ℕ → ℤ[X]} (hA : IsQLogConcave A) {q : R} (hq : 0 ≤ q) :
    IsLogConcaveSeq (fun k ↦ Polynomial.aeval q (A k)) := fun k hk ↦
  ⟨hk, sub_nonneg.mp (by simpa using (hA k hk).aeval_int_nonneg hq)⟩
/-- Evaluating a $q$-log-concave sequence of nonzero nonnegative polynomials at `q > 0` produces a
finite unimodal sequence. -/
theorem IsQLogConcave.isUnimodalFin_eval {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : ℕ → R[X]} (hA : IsQLogConcave A) {m : ℕ} (hm : 0 < m)
    (hnonneg : ∀ i : Fin m, IsQNonneg (A i)) (hne : ∀ i : Fin m, A i ≠ 0) {q : R} (hq : 0 < q) :
    IsUnimodalFin (fun i : Fin m ↦ (A i).eval q) := by
  have hpos : ∀ i : Fin m, 0 < (A i).eval q := fun i ↦ (hnonneg i).eval_pos_of_ne_zero (hne i) hq
  exact ((hA.isLogConcaveSeq_eval hq.le).isLogConcaveFin m).isUnimodalFin hm
    (fun i ↦ (hpos i).le) (hasNoInternalZerosFin_of_pos hpos)

/-! ### 2. Shifted Type-$B$ Lattice Paths and Geometric Vertex/Step Overlap -/

/-- A type-$B$ bounded North–East lattice path from `(0, y₀)` to `(n, y₀ + k)`. -/
abbrev ShiftedTypeBPath (y₀ n k : ℕ) := {P : GridPath y₀ n k // P.IsTypeBBounded}
/-- Vertical-shift equivalence between `ShiftedTypeBPath y₀ n k` and `TypeBLatticePath n k`. -/
def shiftedTypeBPathEquiv (y₀ n k : ℕ) : ShiftedTypeBPath y₀ n k ≃ TypeBLatticePath n k :=
  ⟨fun P ↦ ⟨⟨P.1.steps, P.1.count_east, P.1.count_north⟩, P.2⟩,
   fun P ↦ ⟨⟨P.1.steps, P.1.count_east, P.1.count_north⟩, P.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem weight_shiftedTypeBPathEquiv {y₀ n k : ℕ} (P : ShiftedTypeBPath y₀ n k) :
    (shiftedTypeBPathEquiv y₀ n k P).1.weight = P.1.weight := by
  rw [GridPath.weight_eq_sum, GridPath.weight_eq_sum]; rfl
/-- Weighted path sum interpretation of $i_{B_q}(n, k)$ over shifted type-$B$ paths starting at
height `y₀`. -/
theorem qTypeBMahonian_eq_sum_shiftedTypeBPath {R : Type*} [CommSemiring R] (q : R) (y₀ n k : ℕ) :
    qTypeBMahonian q n k = ∑ P : ShiftedTypeBPath y₀ n k, q ^ P.1.weight := by
  rw [qTypeBMahonian_eq_sum_latticePath, ← Equiv.sum_comp (shiftedTypeBPathEquiv y₀ n k)]
  simp_rw [weight_shiftedTypeBPathEquiv]
/-- Product $i_{B_q}(n, k₁) i_{B_q}(n, k₂)$ as a sum over pairs of shifted type-$B$ paths. -/
theorem qTypeBMahonian_mul_eq_sum_shiftedTypeBPath {R : Type*} [CommSemiring R] (q : R)
    (y₁ y₂ n k₁ k₂ : ℕ) : qTypeBMahonian q n k₁ * qTypeBMahonian q n k₂ =
      ∑ p : ShiftedTypeBPath y₁ n k₁ × ShiftedTypeBPath y₂ n k₂,
        q ^ (p.1.1.weight + p.2.1.weight) := by
  rw [qTypeBMahonian_eq_sum_shiftedTypeBPath q y₁ n k₁,
    qTypeBMahonian_eq_sum_shiftedTypeBPath q y₂ n k₂, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (pow_add _ _ _).symm

/-- Square $i_{B_q}(n, k)^2$ as a sum over pairs of shifted type-$B$ paths starting at `(0, 0)` and
`(0, 1)`. -/
theorem qTypeBMahonian_sq_eq_sum_shiftedTypeBPath {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    qTypeBMahonian q n k ^ 2 = ∑ p : ShiftedTypeBPath 0 n k × ShiftedTypeBPath 1 n k,
      q ^ (p.1.1.weight + p.2.1.weight) := by
  rw [sq, qTypeBMahonian_mul_eq_sum_shiftedTypeBPath q 0 1 n k k]

private lemma GridPath.heightAfterEast_add_two {y₀ n k : ℕ} (P : GridPath y₀ n k) (m : ℕ) :
    P.heightAfterEast (m + 2) = P.heightAfterEast (m + 1) + P.northCountAt (m + 1) :=
  P.heightAfterEast_succ (m + 1)
private lemma mem_scanVertices_iff :
    ∀ (l : List NEStep) (x y : ℕ) (v : ℕ × ℕ), v ∈ NEStep.scanVertices (x, y) l ↔
      x ≤ v.1 ∧ v.1 ≤ x + l.count .east ∧
        y + (∑ i ∈ Finset.range (v.1 - x), NEStep.northCountAt l i) ≤ v.2 ∧
        v.2 ≤ y + ∑ i ∈ Finset.range (v.1 - x + 1), NEStep.northCountAt l i
  | [], x, y, (vx, vy) => by change (vx, vy) ∈ [(x, y)] ↔ _; simp; omega
  | .north :: s, x, y, (vx, vy) => by
    have hsum (m : ℕ) : (∑ i ∈ Finset.range (m + 1), NEStep.northCountAt (.north :: s) i) =
        (∑ i ∈ Finset.range (m + 1), NEStep.northCountAt s i) + 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [Nat.add_assoc]
    change (vx, vy) ∈ (x, y) :: NEStep.scanVertices (x, y + 1) s ↔ _
    rw [List.mem_cons, mem_scanVertices_iff s x (y + 1) (vx, vy),
      List.count_cons_of_ne (by decide : NEStep.north ≠ .east)]
    rcases lt_trichotomy vx x with hlt | rfl | hgt
    · simp [show ¬ x ≤ vx by omega, show vx ≠ x by omega]
    · simp only [Prod.mk.injEq, true_and, le_rfl, Nat.le_add_right, Nat.sub_self,
        Finset.range_zero, Finset.sum_empty, Nat.add_zero, hsum 0]; omega
    · simp only [Prod.mk.injEq, show vx ≠ x by omega, false_and, false_or, show x ≤ vx by omega,
        true_and]
      rw [show vx - x = vx - x - 1 + 1 by omega, hsum (vx - x - 1), hsum (vx - x - 1 + 1)]; omega
  | .east :: s, x, y, (vx, vy) => by
    have hsum (m : ℕ) : (∑ i ∈ Finset.range (m + 1), NEStep.northCountAt (.east :: s) i) =
        ∑ i ∈ Finset.range m, NEStep.northCountAt s i := by rw [Finset.sum_range_succ']; simp
    change (vx, vy) ∈ (x, y) :: NEStep.scanVertices (x + 1, y) s ↔ _
    rw [List.mem_cons, mem_scanVertices_iff s (x + 1) y (vx, vy), List.count_cons_self]
    rcases lt_trichotomy vx x with hlt | rfl | hgt
    · simp [show ¬ x ≤ vx by omega, show ¬ x + 1 ≤ vx by omega, show vx ≠ x by omega]
    · simp only [Prod.mk.injEq, true_and, show ¬ vx + 1 ≤ vx by omega, false_and, or_false,
        le_rfl, Nat.le_add_right, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
        Nat.add_zero, hsum 0]; omega
    · simp only [Prod.mk.injEq, show vx ≠ x by omega, false_and, false_or, show x ≤ vx by omega,
        show x + 1 ≤ vx by omega, true_and]
      rw [show vx - x = vx - (x + 1) + 1 by omega, show vx - (x + 1) + 1 + 1 =
        (vx - (x + 1) + 1) + 1 from rfl, hsum (vx - (x + 1)), hsum (vx - (x + 1) + 1)]; omega
/-- Characterization of lattice vertices visited by `P : GridPath y₀ n k` in terms of column
entry and exit heights. -/
theorem GridPath.mem_vertices_iff {y₀ n k : ℕ} (P : GridPath y₀ n k) (v : ℕ × ℕ) :
    v ∈ P.vertices ↔ v.1 ≤ n ∧ P.heightAfterEast v.1 ≤ v.2 ∧ v.2 ≤ P.heightAfterEast (v.1 + 1) := by
  rw [GridPath.vertices_def, mem_scanVertices_iff, P.count_east]
  simp only [zero_le, true_and, zero_add, Nat.sub_zero,
    GridPath.heightAfterEast_def, GridPath.northCountAt_def]
/-- Lower `y`-coordinates of vertical steps `(m, y) → (m, y + 1)` of `P` on `x = m`. -/
def GridPath.verticalStepSet {y₀ n k : ℕ} (P : GridPath y₀ n k) (m : ℕ) : Finset ℕ :=
  Finset.Ico (P.heightAfterEast m) (P.heightAfterEast (m + 1))

section SwitchAPI
variable {y₁ y₂ n k₁ k₂ k₁' k₂' : ℕ}

/-- Valid path-switching column `j : Fin n` (vertical level `m = j + 1`) of `(P₁, P₂)`. -/
def IsValidSwitchCol (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (j : Fin n) : Prop :=
  max (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)) ≤
      min (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2)) ∧
    max (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2)) -
      min (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)) ≤ 2 * j.1 + 1
@[simp, grind =] theorem isValidSwitchCol_iff {P₁ : ShiftedTypeBPath y₁ n k₁}
    {P₂ : ShiftedTypeBPath y₂ n k₂} {j : Fin n} : IsValidSwitchCol P₁ P₂ j ↔
      max (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)) ≤
          min (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2)) ∧
        max (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2)) -
          min (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)) ≤
            2 * j.1 + 1 := by rfl
/-- Decidability of `IsValidSwitchCol`. -/
instance instDecidableIsValidSwitchCol (P₁ : ShiftedTypeBPath y₁ n k₁)
    (P₂ : ShiftedTypeBPath y₂ n k₂) (j : Fin n) : Decidable (IsValidSwitchCol P₁ P₂ j) :=
  decidable_of_iff _ isValidSwitchCol_iff.symm
/-- Equivalence between `IsValidSwitchCol P₁ P₂ j` and having a shared vertex at column `j + 1`
whose vertical-segment union has cardinality at most `2 * (j + 1) - 1`. -/
theorem isValidSwitchCol_iff_vertices_and_union_card (P₁ : ShiftedTypeBPath y₁ n k₁)
    (P₂ : ShiftedTypeBPath y₂ n k₂) (j : Fin n) : IsValidSwitchCol P₁ P₂ j ↔
      (∃ y : ℕ, (j.1 + 1, y) ∈ P₁.1.vertices ∧ (j.1 + 1, y) ∈ P₂.1.vertices) ∧
        #(P₁.1.verticalStepSet (j.1 + 1) ∪ P₂.1.verticalStepSet (j.1 + 1)) ≤ 2 * (j.1 + 1) - 1 := by
  have hm : j.1 + 1 ≤ n := j.2
  have h1 := P₁.1.heightAfterEast_add_two j.1; have h2 := P₂.1.heightAfterEast_add_two j.1
  have hover : (∃ y : ℕ, (j.1 + 1, y) ∈ P₁.1.vertices ∧ (j.1 + 1, y) ∈ P₂.1.vertices) ↔
      max (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)) ≤
        min (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2)) := by
    simp only [GridPath.mem_vertices_iff, hm, true_and, show j.1 + 1 + 1 = j.1 + 2 from rfl]
    exact ⟨fun ⟨_, _, _⟩ ↦ by omega,
      fun _ ↦ ⟨max (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)), by omega⟩⟩
  rw [isValidSwitchCol_iff, hover]; refine and_congr_right fun hov ↦ ?_
  have hunion : P₁.1.verticalStepSet (j.1 + 1) ∪ P₂.1.verticalStepSet (j.1 + 1) =
      Finset.Ico (min (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)))
        (max (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2))) := by
    ext y; simp only [GridPath.verticalStepSet, Finset.mem_union, Finset.mem_Ico,
      show j.1 + 1 + 1 = j.1 + 2 from rfl]; omega
  rw [hunion, Nat.card_Ico, show 2 * (j.1 + 1) - 1 = 2 * j.1 + 1 by omega]
/-- Equivalence between `IsValidSwitchCol P₁ P₂ j` and both switched paths obeying the type-$B$
vertical-step bound at column `j + 1`. -/
theorem isValidSwitchCol_iff_switched_bounds (P₁ : ShiftedTypeBPath y₁ n k₁)
    (P₂ : ShiftedTypeBPath y₂ n k₂) (j : Fin n) : IsValidSwitchCol P₁ P₂ j ↔
      max (P₁.1.heightAfterEast (j.1 + 1)) (P₂.1.heightAfterEast (j.1 + 1)) ≤
          min (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2)) ∧
        P₂.1.heightAfterEast (j.1 + 2) - P₁.1.heightAfterEast (j.1 + 1) ≤ 2 * j.1 + 1 ∧
        P₁.1.heightAfterEast (j.1 + 2) - P₂.1.heightAfterEast (j.1 + 1) ≤ 2 * j.1 + 1 := by
  have ha := P₁.2.2 j; have hb := P₂.2.2 j
  have h1 := P₁.1.heightAfterEast_add_two j.1; have h2 := P₂.1.heightAfterEast_add_two j.1
  rw [isValidSwitchCol_iff]; omega

/-! ### 3. Sagan's Path-Switching Involution -/

/-- Existence of at least one valid path-switching column for `(P₁, P₂)`. -/
def HasValidSwitchCol (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂) : Prop :=
  ∃ j : Fin n, IsValidSwitchCol P₁ P₂ j
@[simp, grind =] theorem hasValidSwitchCol_iff {P₁ : ShiftedTypeBPath y₁ n k₁}
    {P₂ : ShiftedTypeBPath y₂ n k₂} :
    HasValidSwitchCol P₁ P₂ ↔ ∃ j : Fin n, IsValidSwitchCol P₁ P₂ j := by rfl
/-- Decidability of `HasValidSwitchCol`. -/
instance instDecidableHasValidSwitchCol (P₁ : ShiftedTypeBPath y₁ n k₁)
    (P₂ : ShiftedTypeBPath y₂ n k₂) : Decidable (HasValidSwitchCol P₁ P₂) :=
  decidable_of_iff _ hasValidSwitchCol_iff.symm
/-- Pairs of shifted type-$B$ paths admitting at least one valid switching column. -/
abbrev ValidSwitchPair (y₁ y₂ n k₁ k₂ : ℕ) :=
  {p : ShiftedTypeBPath y₁ n k₁ × ShiftedTypeBPath y₂ n k₂ // HasValidSwitchCol p.1 p.2}
/-- The last (largest-index) valid switching column of `(P₁, P₂)`. -/
def lastValidSwitchCol (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (h : HasValidSwitchCol P₁ P₂) : Fin n :=
  (Finset.univ.filter (IsValidSwitchCol P₁ P₂)).max'
    (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
/-- `lastValidSwitchCol` satisfies `IsValidSwitchCol`. -/
theorem lastValidSwitchCol_isValid (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (h : HasValidSwitchCol P₁ P₂) : IsValidSwitchCol P₁ P₂ (lastValidSwitchCol P₁ P₂ h) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
/-- Every valid switching column is bounded above by `lastValidSwitchCol`. -/
theorem le_lastValidSwitchCol {P₁ : ShiftedTypeBPath y₁ n k₁} {P₂ : ShiftedTypeBPath y₂ n k₂}
    (h : HasValidSwitchCol P₁ P₂) {j : Fin n} (hj : IsValidSwitchCol P₁ P₂ j) :
    j ≤ lastValidSwitchCol P₁ P₂ h :=
  Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
/-- The last admissible switching vertex $v_0 \in P_1 \cap P_2$. -/
def saganSwitchVertex (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (h : HasValidSwitchCol P₁ P₂) : ℕ × ℕ :=
  let j := lastValidSwitchCol P₁ P₂ h
  (j.1 + 1, min (P₁.1.heightAfterEast (j.1 + 2)) (P₂.1.heightAfterEast (j.1 + 2)))
/-- `saganSwitchVertex` lies on both `P₁` and `P₂` and is lexicographically maximal among all
shared vertices in valid switching columns. -/
theorem saganSwitchVertex_mem_and_max (P₁ : ShiftedTypeBPath y₁ n k₁)
    (P₂ : ShiftedTypeBPath y₂ n k₂) (h : HasValidSwitchCol P₁ P₂) :
    saganSwitchVertex P₁ P₂ h ∈ P₁.1.vertices ∧ saganSwitchVertex P₁ P₂ h ∈ P₂.1.vertices ∧
      ∀ (j : Fin n) (y : ℕ), IsValidSwitchCol P₁ P₂ j →
        (j.1 + 1, y) ∈ P₁.1.vertices → (j.1 + 1, y) ∈ P₂.1.vertices →
        j.1 + 1 ≤ (saganSwitchVertex P₁ P₂ h).1 ∧
          (j.1 + 1 = (saganSwitchVertex P₁ P₂ h).1 → y ≤ (saganSwitchVertex P₁ P₂ h).2) := by
  unfold saganSwitchVertex; dsimp only; set j₀ := lastValidSwitchCol P₁ P₂ h
  have hj : max (P₁.1.heightAfterEast (j₀.1 + 1)) (P₂.1.heightAfterEast (j₀.1 + 1)) ≤
      min (P₁.1.heightAfterEast (j₀.1 + 2)) (P₂.1.heightAfterEast (j₀.1 + 2)) :=
    (isValidSwitchCol_iff.mp (lastValidSwitchCol_isValid P₁ P₂ h)).1
  have h1 := P₁.1.heightAfterEast_add_two j₀.1; have h2 := P₂.1.heightAfterEast_add_two j₀.1
  refine ⟨?_, ?_, fun j y hjv hm1 hm2 ↦ ?_⟩
  · rw [GridPath.mem_vertices_iff]; dsimp only; rw [show j₀.1 + 1 + 1 = j₀.1 + 2 from rfl]
    exact ⟨j₀.2, by omega, by omega⟩
  · rw [GridPath.mem_vertices_iff]; dsimp only; rw [show j₀.1 + 1 + 1 = j₀.1 + 2 from rfl]
    exact ⟨j₀.2, by omega, by omega⟩
  · have hle : j.1 ≤ j₀.1 := Fin.le_iff_val_le_val.mp (le_lastValidSwitchCol h hjv)
    rw [GridPath.mem_vertices_iff] at hm1 hm2; refine ⟨by omega, fun _ ↦ ?_⟩
    rw [show j.1 + 1 + 1 = j₀.1 + 2 by omega, show j.1 + 1 = j₀.1 + 1 by omega] at hm1 hm2; omega
private def switchedCount (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (j : Fin n) (r : ℕ) : ℕ :=
  if r < j.1 then P₁.1.northCountAt (r + 1)
  else if r = j.1 then P₂.1.heightAfterEast (j.1 + 2) - P₁.1.heightAfterEast (j.1 + 1)
  else P₂.1.northCountAt (r + 1)
private def switchedHeight (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (j : Fin n) (r : ℕ) : ℕ :=
  if r ≤ j.1 then P₁.1.heightAfterEast (r + 1) else P₂.1.heightAfterEast (r + 1)
private lemma switchedHeight_step (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    {j : Fin n} (hov : P₁.1.heightAfterEast (j.1 + 1) ≤ P₂.1.heightAfterEast (j.1 + 2)) (r : ℕ) :
    switchedHeight P₁ P₂ j r + switchedCount P₁ P₂ j r = switchedHeight P₁ P₂ j (r + 1) := by
  dsimp [switchedHeight, switchedCount]
  by_cases hlt : r < j.1
  · simp only [hlt, show r ≤ j.1 by omega, show r + 1 ≤ j.1 by omega, ↓reduceIte,
      P₁.1.heightAfterEast_succ (r + 1)]
  · by_cases heq : r = j.1
    · rw [heq]; simp only [lt_irrefl, le_rfl, show ¬ j.1 + 1 ≤ j.1 by omega, ↓reduceIte,
        show j.1 + 1 + 1 = j.1 + 2 from rfl]; omega
    · simp only [hlt, heq, show ¬ r ≤ j.1 by omega, show ¬ r + 1 ≤ j.1 by omega, ↓reduceIte,
        P₂.1.heightAfterEast_succ (r + 1)]
private lemma sum_switchedCount (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    {j : Fin n} (hov : P₁.1.heightAfterEast (j.1 + 1) ≤ P₂.1.heightAfterEast (j.1 + 2))
    (hy₁ : y₁ + k₁' = y₂ + k₂) : ∑ i : Fin n, switchedCount P₁ P₂ j i.1 = k₁' := by
  have htele (m : ℕ) : switchedHeight P₁ P₂ j 0 +
      ∑ r ∈ Finset.range m, switchedCount P₁ P₂ j r = switchedHeight P₁ P₂ j m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← Nat.add_assoc, ih, switchedHeight_step P₁ P₂ hov]
  have ht := htele n; have h0 : switchedHeight P₁ P₂ j 0 = y₁ := by simp [switchedHeight, P₁.2.1]
  have hn : switchedHeight P₁ P₂ j n = y₂ + k₂ := by
    simp only [switchedHeight, show ¬ n ≤ j.1 by omega, ↓reduceIte, P₂.1.heightAfterEast_succ_last]
  rw [Fin.sum_univ_eq_sum_range (switchedCount P₁ P₂ j) n]; rw [h0, hn, ← hy₁] at ht; omega
private def switchedPath (hy₁ : y₁ + k₁' = y₂ + k₂) (P₁ : ShiftedTypeBPath y₁ n k₁)
    (P₂ : ShiftedTypeBPath y₂ n k₂) (j : Fin n)
    (hov : P₁.1.heightAfterEast (j.1 + 1) ≤ P₂.1.heightAfterEast (j.1 + 2))
    (hbd : P₂.1.heightAfterEast (j.1 + 2) - P₁.1.heightAfterEast (j.1 + 1) ≤ 2 * j.1 + 1) :
    ShiftedTypeBPath y₁ n k₁' :=
  ⟨ofNorthCounts y₁ (fun i ↦ switchedCount P₁ P₂ j i.1) (sum_switchedCount P₁ P₂ hov hy₁), by
    rw [isTypeBBounded_ofNorthCounts]; intro i; dsimp [switchedCount]
    split_ifs with hlt heq <;> [exact P₁.2.2 i; (rw [heq]; exact hbd); exact P₂.2.2 i]⟩
private lemma heightAfterEast_switchedPath (hy₁ : y₁ + k₁' = y₂ + k₂)
    (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂) (j : Fin n)
    (hov : P₁.1.heightAfterEast (j.1 + 1) ≤ P₂.1.heightAfterEast (j.1 + 2))
    (hbd : P₂.1.heightAfterEast (j.1 + 2) - P₁.1.heightAfterEast (j.1 + 1) ≤ 2 * j.1 + 1) :
    ∀ r ≤ n, (switchedPath hy₁ P₁ P₂ j hov hbd).1.heightAfterEast (r + 1) =
      switchedHeight P₁ P₂ j r
  | 0, _ => by simp [switchedPath, switchedHeight, P₁.2.1]
  | r + 1, hr => by
    rw [GridPath.heightAfterEast_succ,
      heightAfterEast_switchedPath hy₁ P₁ P₂ j hov hbd r (by omega)]
    dsimp only [switchedPath]
    rw [northCountAt_ofNorthCounts_succ y₁ _ _ ⟨r, hr⟩, switchedHeight_step P₁ P₂ hov r]
private def switchAtCol (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (j : Fin n) (hj : IsValidSwitchCol P₁ P₂ j) :
    ShiftedTypeBPath y₁ n k₁' × ShiftedTypeBPath y₂ n k₂' :=
  have hb := (isValidSwitchCol_iff_switched_bounds P₁ P₂ j).mp hj
  (switchedPath hy₁ P₁ P₂ j (by omega) hb.2.1, switchedPath hy₂ P₂ P₁ j (by omega) hb.2.2)
private lemma isValidSwitchCol_switchAtCol_iff (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (j : Fin n) (hj : IsValidSwitchCol P₁ P₂ j) (i : Fin n) :
    IsValidSwitchCol (switchAtCol hy₁ hy₂ P₁ P₂ j hj).1
      (switchAtCol hy₁ hy₂ P₁ P₂ j hj).2 i ↔ IsValidSwitchCol P₁ P₂ i := by
  dsimp only [switchAtCol]; simp only [isValidSwitchCol_iff,
    heightAfterEast_switchedPath _ P₁ P₂ j _ _ _ (Nat.le_of_lt i.2),
    heightAfterEast_switchedPath _ P₁ P₂ j _ _ _ i.2,
    heightAfterEast_switchedPath _ P₂ P₁ j _ _ _ (Nat.le_of_lt i.2),
    heightAfterEast_switchedPath _ P₂ P₁ j _ _ _ i.2, switchedHeight]
  split_ifs <;> simp [max_comm, min_comm]
private lemma ext_shiftedTypeBPath {y m : ℕ} {Q R : ShiftedTypeBPath y n m}
    (hQR : ∀ r ≤ n, Q.1.heightAfterEast (r + 1) = R.1.heightAfterEast (r + 1)) : Q = R := by
  ext1; rw [← Q.1.ofLevelCounts_northCountAt, ← R.1.ofLevelCounts_northCountAt]
  congr 1; funext i; refine Fin.cases (by simp [Q.2.1, R.2.1]) (fun r ↦ ?_) i
  have h1 := hQR r.1 (Nat.le_of_lt r.2); have h2 := hQR (r.1 + 1) r.2
  rw [Q.1.heightAfterEast_succ (r.1 + 1), R.1.heightAfterEast_succ (r.1 + 1)] at h2; dsimp; omega
private lemma switchAtCol_switchAtCol (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (j : Fin n) (hj : IsValidSwitchCol P₁ P₂ j) :
    switchAtCol hy₂.symm hy₁.symm
      (switchAtCol hy₁ hy₂ P₁ P₂ j hj).1 (switchAtCol hy₁ hy₂ P₁ P₂ j hj).2 j
      ((isValidSwitchCol_switchAtCol_iff hy₁ hy₂ P₁ P₂ j hj j).mpr hj) = (P₁, P₂) := by
  ext1 <;> refine ext_shiftedTypeBPath fun r hr ↦ ?_ <;> dsimp only [switchAtCol] <;>
    rw [heightAfterEast_switchedPath _ _ _ j _ _ r hr] <;> dsimp only [switchedHeight] <;>
    rw [heightAfterEast_switchedPath _ P₁ P₂ j _ _ r hr,
      heightAfterEast_switchedPath _ P₂ P₁ j _ _ r hr] <;> dsimp only [switchedHeight] <;>
    (split_ifs <;> rfl)
private lemma switchAtCol_eq_of_col_eq (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂) {j₁ j₂ : Fin n}
    (hjeq : j₁ = j₂) (hj₁ : IsValidSwitchCol P₁ P₂ j₁) (hj₂ : IsValidSwitchCol P₁ P₂ j₂) :
    switchAtCol hy₁ hy₂ P₁ P₂ j₁ hj₁ = switchAtCol hy₁ hy₂ P₁ P₂ j₂ hj₂ := by subst hjeq; rfl
private lemma weight_switchAtCol (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (P₁ : ShiftedTypeBPath y₁ n k₁) (P₂ : ShiftedTypeBPath y₂ n k₂)
    (j : Fin n) (hj : IsValidSwitchCol P₁ P₂ j) :
    (switchAtCol hy₁ hy₂ P₁ P₂ j hj).1.1.weight + (switchAtCol hy₁ hy₂ P₁ P₂ j hj).2.1.weight =
      P₁.1.weight + P₂.1.weight := by
  simp only [GridPath.weight_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; dsimp only [switchAtCol, switchedPath]
  rw [northCountAt_ofNorthCounts_succ, northCountAt_ofNorthCounts_succ]; dsimp only [switchedCount]
  split_ifs with hlt heq
  · rfl
  · obtain rfl : i = j := Fin.ext heq; have hov := (isValidSwitchCol_iff.mp hj).1
    have h1 := P₁.1.heightAfterEast_add_two i.1; have h2 := P₂.1.heightAfterEast_add_two i.1; omega
  · exact Nat.add_comm _ _
/-- Sagan's path-switching map $\varphi_I$ switching path tails at the last valid switching
column. -/
def saganSwitch (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (p : ValidSwitchPair y₁ y₂ n k₁ k₂) : ValidSwitchPair y₁ y₂ n k₁' k₂' :=
  let j := lastValidSwitchCol p.1.1 p.1.2 p.2; let hj := lastValidSwitchCol_isValid p.1.1 p.1.2 p.2
  ⟨switchAtCol hy₁ hy₂ p.1.1 p.1.2 j hj,
    ⟨j, (isValidSwitchCol_switchAtCol_iff hy₁ hy₂ p.1.1 p.1.2 j hj j).mpr hj⟩⟩
@[simp] theorem lastValidSwitchCol_saganSwitch (hy₁ : y₁ + k₁' = y₂ + k₂)
    (hy₂ : y₂ + k₂' = y₁ + k₁) (p : ValidSwitchPair y₁ y₂ n k₁ k₂) :
    lastValidSwitchCol (saganSwitch hy₁ hy₂ p).1.1 (saganSwitch hy₁ hy₂ p).1.2
      (saganSwitch hy₁ hy₂ p).2 = lastValidSwitchCol p.1.1 p.1.2 p.2 := by
  let j := lastValidSwitchCol p.1.1 p.1.2 p.2; let hj := lastValidSwitchCol_isValid p.1.1 p.1.2 p.2
  exact le_antisymm
    (le_lastValidSwitchCol p.2 ((isValidSwitchCol_switchAtCol_iff hy₁ hy₂ p.1.1 p.1.2 j hj _).mp
      (lastValidSwitchCol_isValid _ _ (saganSwitch hy₁ hy₂ p).2)))
    (le_lastValidSwitchCol (saganSwitch hy₁ hy₂ p).2
      ((isValidSwitchCol_switchAtCol_iff hy₁ hy₂ p.1.1 p.1.2 j hj j).mpr hj))
@[simp] theorem saganSwitch_saganSwitch (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (p : ValidSwitchPair y₁ y₂ n k₁ k₂) :
    saganSwitch hy₂.symm hy₁.symm (saganSwitch hy₁ hy₂ p) = p := by
  let j := lastValidSwitchCol p.1.1 p.1.2 p.2; let hj := lastValidSwitchCol_isValid p.1.1 p.1.2 p.2
  ext1; exact (switchAtCol_eq_of_col_eq hy₂.symm hy₁.symm
    (saganSwitch hy₁ hy₂ p).1.1 (saganSwitch hy₁ hy₂ p).1.2
    (lastValidSwitchCol_saganSwitch hy₁ hy₂ p) (lastValidSwitchCol_isValid _ _ _)
    ((isValidSwitchCol_switchAtCol_iff hy₁ hy₂ p.1.1 p.1.2 j hj j).mpr hj)).trans
    (switchAtCol_switchAtCol hy₁ hy₂ p.1.1 p.1.2 j hj)
@[simp] theorem weight_saganSwitch (hy₁ : y₁ + k₁' = y₂ + k₂) (hy₂ : y₂ + k₂' = y₁ + k₁)
    (p : ValidSwitchPair y₁ y₂ n k₁ k₂) :
    (saganSwitch hy₁ hy₂ p).1.1.1.weight + (saganSwitch hy₁ hy₂ p).1.2.1.weight =
      p.1.1.1.weight + p.1.2.1.weight :=
  weight_switchAtCol hy₁ hy₂ p.1.1 p.1.2 _ (lastValidSwitchCol_isValid p.1.1 p.1.2 p.2)

/-- Every minus pair `(P₁, P₂)` with `1 ≤ l ≤ k` admits a valid switching column. -/
theorem exists_validSwitchCol_of_minusPair {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (P₁ : ShiftedTypeBPath 0 n (k + 1)) (P₂ : ShiftedTypeBPath (k - l + 1) n (l - 1)) :
    HasValidSwitchCol P₁ P₂ := by
  have hn : 1 ≤ n := by
    have hsq := (shiftedTypeBPathEquiv 0 n (k + 1) P₁).le_sq
    rcases n with _ | n <;> [simp at hsq; omega]
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦
    P₁.1.heightAfterEast (j.1 + 1) ≤ P₂.1.heightAfterEast (j.1 + 1)
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ S := by simp [S, P₁.2.1, P₂.2.1]
  set j₀ : Fin n := S.max' ⟨⟨0, hn⟩, h0_mem⟩
  have hj₀_le : P₁.1.heightAfterEast (j₀.1 + 1) ≤ P₂.1.heightAfterEast (j₀.1 + 1) :=
    (Finset.mem_filter.mp (Finset.max'_mem S ⟨⟨0, hn⟩, h0_mem⟩)).2
  have hj₀_gt : P₂.1.heightAfterEast (j₀.1 + 2) < P₁.1.heightAfterEast (j₀.1 + 2) := by
    by_cases hnext : j₀.1 + 1 < n
    · by_contra hle; have hmax : j₀.1 + 1 ≤ j₀.1 := Fin.le_iff_val_le_val.mp
        (Finset.le_max' S ⟨j₀.1 + 1, hnext⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          not_lt.mp hle⟩)); omega
    · rw [show j₀.1 + 2 = n + 1 by omega, P₁.1.heightAfterEast_succ_last,
        P₂.1.heightAfterEast_succ_last]; omega
  refine ⟨j₀, isValidSwitchCol_iff.mpr ?_⟩
  have h1 := P₁.1.heightAfterEast_add_two j₀.1; have h2 := P₂.1.heightAfterEast_add_two j₀.1
  have hb : P₁.1.northCountAt (j₀.1 + 1) ≤ 2 * j₀.1 + 1 := P₁.2.2 j₀; omega
/-- Plus-sign path pairs `(P₁, P₂)` from `(0, 0)` to `(n, k)` and `(0, k - l + 1)` to `(n, k + 1)`.
-/
abbrev SaganPlusPair (n l k : ℕ) := ShiftedTypeBPath 0 n k × ShiftedTypeBPath (k - l + 1) n l
/-- Minus-sign path pairs `(P₁, P₂)` from `(0, 0)` to `(n, k + 1)` and `(0, k - l + 1)` to
`(n, k)`. -/
abbrev SaganMinusPair (n l k : ℕ) :=
  ShiftedTypeBPath 0 n (k + 1) × ShiftedTypeBPath (k - l + 1) n (l - 1)
/-- Weight-preserving Sagan injection from minus pairs into plus pairs. -/
def saganInjection {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (p : SaganMinusPair n l k) :
    SaganPlusPair n l k :=
  (saganSwitch (k₁' := k) (k₂' := l) (by omega) (by omega)
    ⟨p, exists_validSwitchCol_of_minusPair hl hlk p.1 p.2⟩).1
/-- The image of every minus pair under `saganInjection` admits a valid switching column. -/
theorem hasValidSwitchCol_saganInjection {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (p : SaganMinusPair n l k) :
    HasValidSwitchCol (saganInjection hl hlk p).1 (saganInjection hl hlk p).2 :=
  (saganSwitch (k₁' := k) (k₂' := l) (by omega) (by omega)
    ⟨p, exists_validSwitchCol_of_minusPair hl hlk p.1 p.2⟩).2
/-- `saganInjection` is injective on `SaganMinusPair n l k`. -/
theorem saganInjection_injective {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    Function.Injective (saganInjection (n := n) hl hlk) := fun p₁ p₂ heq ↦ by
  have hinv := congrArg (saganSwitch (k₁' := k + 1) (k₂' := l - 1) (by omega) (by omega))
    (Subtype.ext heq :
      saganSwitch (k₁' := k) (k₂' := l) (by omega) (by omega)
        ⟨p₁, exists_validSwitchCol_of_minusPair hl hlk p₁.1 p₁.2⟩ =
      saganSwitch (k₁' := k) (k₂' := l) (by omega) (by omega)
        ⟨p₂, exists_validSwitchCol_of_minusPair hl hlk p₂.1 p₂.2⟩)
  rw [saganSwitch_saganSwitch, saganSwitch_saganSwitch] at hinv; exact congrArg Subtype.val hinv
@[simp] theorem weight_saganInjection {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (p : SaganMinusPair n l k) :
    (saganInjection hl hlk p).1.1.weight + (saganInjection hl hlk p).2.1.weight =
      p.1.1.weight + p.2.1.weight := weight_saganSwitch _ _ _
/-- Full involution $\varphi_I$ on `SaganPlusPair n l k ⊕ SaganMinusPair n l k`, switching valid
pairs and fixing unmatched plus pairs. -/
def saganSignedInvolution {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    SaganPlusPair n l k ⊕ SaganMinusPair n l k → SaganPlusPair n l k ⊕ SaganMinusPair n l k
  | .inl q => if hq : HasValidSwitchCol q.1 q.2 then
      .inr (saganSwitch (k₁' := k + 1) (k₂' := l - 1) (by omega) (by omega) ⟨q, hq⟩).1 else .inl q
  | .inr p => .inl (saganInjection hl hlk p)
/-- `saganSignedInvolution` is an involution on `SaganPlusPair n l k ⊕ SaganMinusPair n l k`. -/
theorem saganSignedInvolution_involutive {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    Function.Involutive (saganSignedInvolution (n := n) hl hlk)
  | .inl q => by
    dsimp only [saganSignedInvolution]
    by_cases hq : HasValidSwitchCol q.1 q.2 <;> simp only [hq, ↓reduceDIte]
    exact congrArg Sum.inl (congrArg Subtype.val (saganSwitch_saganSwitch (y₁ := 0)
      (y₂ := k - l + 1) (k₁ := k) (k₂ := l) (k₁' := k + 1) (k₂' := l - 1) (by omega) (by omega)
      ⟨q, hq⟩))
  | .inr p => by
    simp only [saganSignedInvolution, hasValidSwitchCol_saganInjection hl hlk p, ↓reduceDIte]
    exact congrArg Sum.inr (congrArg Subtype.val (saganSwitch_saganSwitch (y₁ := 0)
      (y₂ := k - l + 1) (k₁ := k + 1) (k₂ := l - 1) (k₁' := k) (k₂' := l) (by omega) (by omega)
      ⟨p, exists_validSwitchCol_of_minusPair hl hlk p.1 p.2⟩))

/-! ### 4. Strong $q$-Log-Concavity and Worked Example at $(n, k) = (2, 2)$ -/

/-- Unmatched plus pairs without a valid switching column. -/
def unmatchedPlusPairs (n l k : ℕ) : Finset (SaganPlusPair n l k) :=
  Finset.univ.filter fun q ↦ ¬ HasValidSwitchCol q.1 q.2
/-- Signed lattice-path expansion of $i_{B_q}(n, l) i_{B_q}(n, k) - i_{B_q}(n, l - 1)
i_{B_q}(n, k + 1)$ over `SaganPlusPair n l k ⊕ SaganMinusPair n l k` (`1 ≤ l ≤ k`). -/
theorem qTypeBMahonian_mul_sub_eq_signed_sum {R : Type*} [CommRing R] (q : R)
    {l k : ℕ} (_hl : 1 ≤ l) (_hlk : l ≤ k) :
    qTypeBMahonian q n l * qTypeBMahonian q n k -
        qTypeBMahonian q n (l - 1 : ℕ) * qTypeBMahonian q n (k + 1 : ℕ) =
      ∑ s : SaganPlusPair n l k ⊕ SaganMinusPair n l k,
        Sum.elim (fun p ↦ q ^ (p.1.1.weight + p.2.1.weight))
          (fun p ↦ -(q ^ (p.1.1.weight + p.2.1.weight))) s := by
  rw [Fintype.sum_sum_type]; dsimp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg,
    mul_comm (qTypeBMahonian q n l), mul_comm (qTypeBMahonian q n (l - 1 : ℕ)),
    qTypeBMahonian_mul_eq_sum_shiftedTypeBPath q 0 (k - l + 1) n k l,
    qTypeBMahonian_mul_eq_sum_shiftedTypeBPath q 0 (k - l + 1) n (k + 1) (l - 1)]
/-- Subtraction-free cancellation identity over any commutative semiring (`1 ≤ l ≤ k`). -/
theorem qTypeBMahonian_mul_eq_add_unmatched {R : Type*} [CommSemiring R] (q : R)
    {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    qTypeBMahonian q n l * qTypeBMahonian q n k =
      qTypeBMahonian q n (l - 1 : ℕ) * qTypeBMahonian q n (k + 1 : ℕ) +
        ∑ p ∈ unmatchedPlusPairs n l k, q ^ (p.1.1.weight + p.2.1.weight) := by
  rw [mul_comm (qTypeBMahonian q n l), mul_comm (qTypeBMahonian q n (l - 1 : ℕ)),
    qTypeBMahonian_mul_eq_sum_shiftedTypeBPath q 0 (k - l + 1) n k l,
    qTypeBMahonian_mul_eq_sum_shiftedTypeBPath q 0 (k - l + 1) n (k + 1) (l - 1),
    unmatchedPlusPairs,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : SaganPlusPair n l k ↦
      HasValidSwitchCol p.1 p.2)]
  congr 1; symm
  refine Finset.sum_nbij (saganInjection hl hlk)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasValidSwitchCol_saganInjection hl hlk p⟩)
    (fun _ _ _ _ h ↦ saganInjection_injective hl hlk h)
    (fun q hq ↦ ⟨(saganSwitch (k₁' := k + 1) (k₂' := l - 1) (by omega) (by omega)
      ⟨q, (Finset.mem_filter.mp hq).2⟩).1, Finset.mem_coe.mpr (Finset.mem_univ _),
      congrArg Subtype.val (saganSwitch_saganSwitch (y₁ := 0) (y₂ := k - l + 1)
        (k₁ := k) (k₂ := l) (k₁' := k + 1) (k₂' := l - 1) (by omega) (by omega)
        ⟨q, (Finset.mem_filter.mp hq).2⟩)⟩)
    (fun p _ ↦ by rw [weight_saganInjection])
/-- Additive witness in `ℕ[X]` showing `i_{B_X}(n, l - 1) * i_{B_X}(n, k + 1)` is bounded
coefficientwise by `i_{B_X}(n, l) * i_{B_X}(n, k)` for `1 ≤ l ≤ k`. -/
theorem natPolyQTypeBMahonian_exists_add (n : ℕ) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    ∃ R : ℕ[X], polyQTypeBMahonian ℕ n l * polyQTypeBMahonian ℕ n k =
      polyQTypeBMahonian ℕ n (l - 1 : ℕ) * polyQTypeBMahonian ℕ n (k + 1 : ℕ) + R :=
  ⟨∑ p ∈ unmatchedPlusPairs n l k, (Polynomial.X : ℕ[X]) ^ (p.1.1.weight + p.2.1.weight), by
    simp_rw [polyQTypeBMahonian_def]
    exact qTypeBMahonian_mul_eq_add_unmatched (Polynomial.X : ℕ[X]) (n := n) hl hlk⟩
/-- Strong $q$-log-concavity of $(i_{B_q}(n, k))_{k \ge 0}$ in $k$. -/
theorem qTypeBMahonian_strongly_qLogConcave (n : ℕ) :
    IsStronglyQLogConcave (fun k : ℕ ↦ polyQTypeBMahonian ℤ n k) := fun l k hl hlk ↦ by
  have hadd := qTypeBMahonian_mul_eq_add_unmatched (Polynomial.X : ℤ[X]) (n := n) hl hlk
  simp_rw [← polyQTypeBMahonian_def ℤ] at hadd
  rw [show polyQTypeBMahonian ℤ n l * polyQTypeBMahonian ℤ n k -
    polyQTypeBMahonian ℤ n (l - 1 : ℕ) * polyQTypeBMahonian ℤ n (k + 1 : ℕ) =
    ∑ p ∈ unmatchedPlusPairs n l k, (Polynomial.X : ℤ[X]) ^ (p.1.1.weight + p.2.1.weight) by
      rw [hadd]; ring]
  exact isQNonneg_sum _ _ fun _ _ ↦ isQNonneg_X_pow _
/-- Coefficientwise nonnegativity of `i_{B_X}(n, l) * i_{B_X}(n, k) -
i_{B_X}(n, l - 1) * i_{B_X}(n, k + 1)` at every degree `d` for `1 ≤ l ≤ k`. -/
theorem coeff_polyQTypeBMahonian_mul_sub_nonneg (n : ℕ) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (d : ℕ) : 0 ≤ (polyQTypeBMahonian ℤ n l * polyQTypeBMahonian ℤ n k -
      polyQTypeBMahonian ℤ n ((l : ℤ) - 1) * polyQTypeBMahonian ℤ n ((k : ℤ) + 1)).coeff d := by
  rw [show (l : ℤ) - 1 = ((l - 1 : ℕ) : ℤ) by omega, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
  exact qTypeBMahonian_strongly_qLogConcave n l k hl hlk d
/-- Polynomial $q$-log-concavity of $(i_{B_q}(n, k))_{k \ge 0}$ in $k$. -/
theorem qTypeBMahonian_qLogConcave (n : ℕ) :
    IsQLogConcave (fun k : ℕ ↦ polyQTypeBMahonian ℤ n k) :=
  (qTypeBMahonian_strongly_qLogConcave n).isQLogConcave
/-- Strong $q$-log-concavity inequality in any ordered commutative semiring at `0 ≤ q`. -/
theorem qTypeBMahonian_mul_le {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {q : R} (hq : 0 ≤ q) (n : ℕ) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    qTypeBMahonian q n (l - 1 : ℕ) * qTypeBMahonian q n (k + 1 : ℕ) ≤
      qTypeBMahonian q n l * qTypeBMahonian q n k := by
  rw [qTypeBMahonian_mul_eq_add_unmatched q hl hlk]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq _)
/-- Numerical log-concavity of $k \mapsto i_{B_q}(n, k)$ at any `0 ≤ q` in an ordered
commutative semiring. -/
theorem qTypeBMahonian_isLogConcaveSeq {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {q : R} (hq : 0 ≤ q) (n : ℕ) :
    IsLogConcaveSeq (fun k : ℕ ↦ qTypeBMahonian q n k) := fun k hk ↦
  ⟨hk, by simpa only [sq] using qTypeBMahonian_mul_le hq n hk le_rfl⟩
/-- Polynomial identity $(i_{B_q}(2, 2))^2 = i_{B_q}(2, 1) i_{B_q}(2, 3) = q^8 + 2q^7 + q^6$. -/
theorem example_fig3_polynomials :
    polyQTypeBMahonian ℤ 2 2 ^ 2 = Polynomial.X ^ 8 + 2 * Polynomial.X ^ 7 + Polynomial.X ^ 6 ∧
      polyQTypeBMahonian ℤ 2 1 * polyQTypeBMahonian ℤ 2 3 =
        Polynomial.X ^ 8 + 2 * Polynomial.X ^ 7 + Polynomial.X ^ 6 := by
  rcases table2_row2 (Polynomial.X : ℤ[X]) with ⟨_, h21, h22, h23, _⟩
  rw [polyQTypeBMahonian_def, polyQTypeBMahonian_def, polyQTypeBMahonian_def, h21, h22, h23]
  constructor <;> ring
/-- Solid minus path $P_1 \in \mathcal{P}^B_{2, 3}(0)$ (`E E N N N`). -/
def fig3MinusPath1 : ShiftedTypeBPath 0 2 3 :=
  ⟨⟨[.east, .east, .north, .north, .north], by decide, by decide⟩, by decide⟩
/-- Dashed minus path $P_2 \in \mathcal{P}^B_{2, 1}(1)$ (`E N E`). -/
def fig3MinusPath2 : ShiftedTypeBPath 1 2 1 :=
  ⟨⟨[.east, .north, .east], by decide, by decide⟩, by decide⟩
/-- Switched solid path $P'_1 \in \mathcal{P}^B_{2, 2}(0)$ (`E E N N`). -/
def fig3PlusPath1 : ShiftedTypeBPath 0 2 2 :=
  ⟨⟨[.east, .east, .north, .north], by decide, by decide⟩, by decide⟩
/-- Switched dashed path $P'_2 \in \mathcal{P}^B_{2, 2}(1)$ (`E N E N`). -/
def fig3PlusPath2 : ShiftedTypeBPath 1 2 2 :=
  ⟨⟨[.east, .north, .east, .north], by decide, by decide⟩, by decide⟩
/-- Verification of Sagan's path switch at $(n, l, k) = (2, 2, 2)$ sending `(fig3MinusPath1,
fig3MinusPath2)` of weights `(6, 1)` to `(fig3PlusPath1, fig3PlusPath2)` of weights `(4, 3)`
via switching vertex `(2, 2)`. -/
theorem fig3_saganSwitch_spec :
    let hv := exists_validSwitchCol_of_minusPair (n := 2) (l := 2) (k := 2) (by decide) le_rfl
      fig3MinusPath1 fig3MinusPath2
    fig3MinusPath1.1.weight = 6 ∧ fig3MinusPath2.1.weight = 1 ∧
      fig3PlusPath1.1.weight = 4 ∧ fig3PlusPath2.1.weight = 3 ∧
      lastValidSwitchCol fig3MinusPath1 fig3MinusPath2 hv = ⟨1, by decide⟩ ∧
      saganSwitchVertex fig3MinusPath1 fig3MinusPath2 hv = (2, 2) ∧
      saganInjection (n := 2) (l := 2) (k := 2) (by decide) le_rfl
        (fig3MinusPath1, fig3MinusPath2) = (fig3PlusPath1, fig3PlusPath2) := by
  intro hv
  have hv1 : IsValidSwitchCol fig3MinusPath1 fig3MinusPath2 ⟨1, by decide⟩ := by
    rw [isValidSwitchCol_iff]; unfold fig3MinusPath1 fig3MinusPath2; decide
  have hlast : lastValidSwitchCol fig3MinusPath1 fig3MinusPath2 hv = ⟨1, by decide⟩ := by
    have hle := Fin.le_iff_val_le_val.mp (le_lastValidSwitchCol hv hv1)
    have hlt := (lastValidSwitchCol fig3MinusPath1 fig3MinusPath2 hv).2; ext; dsimp at hle ⊢; omega
  refine ⟨by unfold fig3MinusPath1; decide, by unfold fig3MinusPath2; decide,
    by unfold fig3PlusPath1; decide, by unfold fig3PlusPath2; decide, hlast,
    by unfold saganSwitchVertex; rw [hlast]; unfold fig3MinusPath1 fig3MinusPath2; decide, ?_⟩
  unfold saganInjection saganSwitch; dsimp only
  rw [switchAtCol_eq_of_col_eq _ _ fig3MinusPath1 fig3MinusPath2 hlast _ hv1]
  ext1 <;> refine ext_shiftedTypeBPath fun r hr ↦ ?_ <;> dsimp only [switchAtCol] <;>
    rw [heightAfterEast_switchedPath _ _ _ _ _ _ r hr] <;>
    dsimp only [switchedHeight, fig3MinusPath1, fig3MinusPath2, fig3PlusPath1, fig3PlusPath2] <;>
    (rcases r with _ | _ | _ | r <;> [decide; decide; decide; omega])
end SwitchAPI

/-! ### 5. Log-Concavity and Unimodality of Type-$B$ Mahonian Numbers -/

/-- Strong log-concavity of Mahonian numbers of type $B$ in $k$. -/
theorem typeBMahonian_mul_le (n : ℕ) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    typeBMahonian n (l - 1 : ℕ) * typeBMahonian n (k + 1 : ℕ) ≤
      typeBMahonian n l * typeBMahonian n k := by
  simpa only [qTypeBMahonian_at_one, Nat.cast_id] using
    qTypeBMahonian_mul_le (q := (1 : ℕ)) (Nat.zero_le 1) n hl hlk
/-- Log-concavity of $(i_B(n, k))_{k \ge 0}$ valued in `ℕ`. -/
theorem typeBMahonian_isLogConcaveSeq_nat (n : ℕ) :
    IsLogConcaveSeq (fun k : ℕ ↦ typeBMahonian n k) := by
  simpa only [qTypeBMahonian_at_one, Nat.cast_id] using
    qTypeBMahonian_isLogConcaveSeq (q := (1 : ℕ)) (Nat.zero_le 1) n
/-- Log-concavity of $(i_B(n, k))_{k \ge 0}$ valued in `ℤ`. -/
theorem typeBMahonian_isLogConcaveSeq (n : ℕ) :
    IsLogConcaveSeq (fun k : ℕ ↦ (typeBMahonian n k : ℤ)) :=
  (isLogConcaveSeq_natCast_iff _).mpr (typeBMahonian_isLogConcaveSeq_nat n)
/-- Log-concavity of $(i_B(n, k))_{k \ge 0}$ valued in `ℝ`. -/
theorem typeBMahonian_isLogConcaveSeq_real (n : ℕ) :
    IsLogConcaveSeq (fun k : ℕ ↦ (typeBMahonian n k : ℝ)) :=
  (isLogConcaveSeq_natCast_iff _).mpr (typeBMahonian_isLogConcaveSeq_nat n)
/-- Finite log-concavity of $(i_B(n, k))_{0 \le k \le n^2}$ valued in `ℤ`. -/
theorem typeBMahonian_isLogConcaveFin (n : ℕ) :
    IsLogConcaveFin (fun k : Fin (n ^ 2 + 1) ↦ (typeBMahonian n k : ℤ)) :=
  (typeBMahonian_isLogConcaveSeq n).isLogConcaveFin (n ^ 2 + 1)
/-- Absence of internal zeros in $(i_B(n, k))_{0 \le k \le n^2}$. -/
theorem typeBMahonian_hasNoInternalZerosFin (n : ℕ) :
    HasNoInternalZerosFin (fun k : Fin (n ^ 2 + 1) ↦ (typeBMahonian n k : ℤ)) :=
  hasNoInternalZerosFin_of_pos fun k ↦ by
    exact_mod_cast typeBMahonian_pos_of_le_sq (Nat.lt_succ_iff.mp k.2)
/-- Unimodality of $(i_B(n, k))_{0 \le k \le n^2}$ valued in `ℤ`. -/
theorem typeBMahonian_isUnimodalFin (n : ℕ) :
    IsUnimodalFin (fun k : Fin (n ^ 2 + 1) ↦ (typeBMahonian n k : ℤ)) :=
  (typeBMahonian_isLogConcaveFin n).isUnimodalFin (Nat.succ_pos (n ^ 2))
    (fun _ ↦ Int.natCast_nonneg _) (typeBMahonian_hasNoInternalZerosFin n)
/-- Unimodality of $(i_B(n, k))_{0 \le k \le n^2}$ valued in `ℕ`. -/
theorem typeBMahonian_isUnimodalFin_nat (n : ℕ) :
    IsUnimodalFin (fun k : Fin (n ^ 2 + 1) ↦ typeBMahonian n k) := by
  obtain ⟨m, hm⟩ := typeBMahonian_isUnimodalFin n
  exact ⟨m, fun i j hij hjm ↦ Int.ofNat_le.mp (hm.1 i j hij hjm),
    fun i j hmi hij ↦ Int.ofNat_le.mp (hm.2 i j hmi hij)⟩
/-- Unimodality of $(i_B(n, k))_{0 \le k \le n^2}$ valued in `ℝ`. -/
theorem typeBMahonian_isUnimodalFin_real (n : ℕ) :
    IsUnimodalFin (fun k : Fin (n ^ 2 + 1) ↦ (typeBMahonian n k : ℝ)) :=
  ((typeBMahonian_isLogConcaveSeq_real n).isLogConcaveFin (n ^ 2 + 1)).isUnimodalFin
    (Nat.succ_pos (n ^ 2)) (fun _ ↦ Nat.cast_nonneg _) (hasNoInternalZerosFin_of_pos fun k ↦ by
      exact_mod_cast typeBMahonian_pos_of_le_sq (Nat.lt_succ_iff.mp k.2))
end Papers.arxiv_2408_02424
