module

public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2410_02032.CassaigneTree
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.EquivalenceClasses
public import Papers.arxiv_2410_02032.SturmianTwoLetter
public import Papers.arxiv_2410_02032.TriangleComplexity

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Section 8: Equivalence Bridges, Cassaigne Class, and Degenerate TRIP Maps

Formalization of Section 8 results of Garrity–Osterman (`arXiv:2410.02032`):
* Equivalence-class reduction and factor complexity bounds `2 * n + 1 ≤ p_L(n) ≤ 3 * n` for the
  12-element `(e, e, e)` class (`L2027`–`L2035`).
* Exact complexity `p_L(n) = 2 * n + 1` for all 6 triples in the Cassaigne class `(e, 23, 23)`
  on rationally independent points in `△` (Theorem `Cassaigne`, `L2046`–`L2052`).
* Complete reduction of all 24 triples in the three degenerate classes `(e, 12, e)`, `(e, 12, 13)`,
  and `(e, 132, e)` on rationally independent points in `△` to `{[c]} ∪ L_u` for a recurrent
  Sturmian word `u` over the remaining two letters, yielding `p_L(1) = 3` and `p_L(n) = n + 1`
  for `n ≠ 1` (Theorem `th:degenerate`, `L2061`–`L2067`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2410_02032

open scoped Matrix

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

/-! ### 1. Equivalence Class Bridges for `(e, e, e)` and `(e, 23, 23)` -/

section EquivalenceBridges

/-- The 12 TRIP parameter triples in the `(e, e, e)` equivalence class (`L2030`–`L2032`). -/
@[expose] def eeeEquivTriples : Finset TripTriple :=
  {(1, 1, 1), (perm12, perm12, perm12), (perm13, perm13, perm13), (perm23, perm23, perm23),
   (perm123, perm132, perm132), (perm132, perm123, perm123), (perm13, perm12, perm12),
   (perm132, 1, 1), (1, perm132, perm132), (perm123, perm123, perm123),
   (perm23, perm13, perm13), (perm12, perm23, perm23)}
theorem eeeEquivTriples_def : eeeEquivTriples =
    {(1, 1, 1), (perm12, perm12, perm12), (perm13, perm13, perm13), (perm23, perm23, perm23),
     (perm123, perm132, perm132), (perm132, perm123, perm123), (perm13, perm12, perm12),
     (perm132, 1, 1), (1, perm132, perm132), (perm123, perm123, perm123),
     (perm23, perm13, perm13), (perm12, perm23, perm23)} := rfl

private lemma perm6_exhaustive (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = perm12 ∨ σ = perm13 ∨ σ = perm23 ∨ σ = perm123 ∨ σ = perm132 := by
  have huniv : ({1, perm12, perm13, perm23, perm123, perm132} :
      Finset (Equiv.Perm (Fin 3))) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [show ({1, perm12, perm13, perm23, perm123, perm132} :
      Finset (Equiv.Perm (Fin 3))).card = 6 from by decide, Fintype.card_perm, Fintype.card_fin]
    decide
  have hmem : σ ∈ ({1, perm12, perm13, perm23, perm123, perm132} :
      Finset (Equiv.Perm (Fin 3))) := by rw [huniv]; exact Finset.mem_univ σ
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

theorem card_eeeEquivTriples : eeeEquivTriples.card = 12 := by decide

@[simp, grind =] theorem mem_eeeEquivTriples_iff (t : TripTriple) :
    t ∈ eeeEquivTriples ↔ TripEquiv (1, 1, 1) t := by
  constructor
  · intro ht; simp only [eeeEquivTriples, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨1, Or.inl (by decide)⟩; exact ⟨perm12, Or.inl (by decide)⟩;
       exact ⟨perm13, Or.inl (by decide)⟩; exact ⟨perm23, Or.inl (by decide)⟩;
       exact ⟨perm123, Or.inl (by decide)⟩; exact ⟨perm132, Or.inl (by decide)⟩;
       exact ⟨1, Or.inr (by decide)⟩; exact ⟨perm12, Or.inr (by decide)⟩;
       exact ⟨perm13, Or.inr (by decide)⟩; exact ⟨perm23, Or.inr (by decide)⟩;
       exact ⟨perm123, Or.inr (by decide)⟩; exact ⟨perm132, Or.inr (by decide)⟩]
  · rintro ⟨ρ, rfl | rfl⟩ <;> rcases perm6_exhaustive ρ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-- Equivalence-class reduction for Theorem `L2027` (`(e, e, e)` class, 12 triples) with Farey
coding sequences on rationally independent points in `△`. -/
theorem exists_eq_factorComplexity_isFareySeq_eeeEquiv {t : TripTriple}
    (ht : t ∈ eeeEquivTriples) {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle)
    (hli : LinearIndependent ℚ x) {seq : ℕ → Fin 2}
    (hseq : IsFareySeq t.1 t.2.1 t.2.2 x seq) :
    ∃ (x₁ : Fin 3 → ℝ) (seq₁ : ℕ → Fin 2),
      x₁ ∈ projectiveTriangle ∧ LinearIndependent ℚ x₁ ∧ IsFareySeq 1 1 1 x₁ seq₁ ∧
      ∀ n : ℕ,
        factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n =
          factorComplexity (codingLanguage (fun m ↦ tripSubst 1 1 1 (seq₁ m))) n :=
  exists_eq_factorComplexity_isFareySeq_of_tripEquiv
    ((mem_eeeEquivTriples_iff t).1 ht) htri hli hseq

/-- Factor complexity bounds for Theorem `L2027`–`L2035` (`(e, e, e)` class, 12 triples): any
coding language associated to a rationally independent point in `△` satisfies
`2 * n + 1 ≤ p_L(n) ≤ 3 * n` for all `n ≥ 1`. -/
theorem factorComplexity_eeeClass_bounds {t : TripTriple} (ht : t ∈ eeeEquivTriples)
    {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x)
    {seq : ℕ → Fin 2} (hseq : IsFareySeq t.1 t.2.1 t.2.2 x seq)
    {n : ℕ} (hn : 1 ≤ n) :
    let L := codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))
    2 * n + 1 ≤ factorComplexity L n ∧ factorComplexity L n ≤ 3 * n := by
  obtain ⟨x₁, seq₁, htri₁, hli₁, hseq₁, heq⟩ :=
    exists_eq_factorComplexity_isFareySeq_eeeEquiv ht htri hx hseq
  dsimp only; rw [heq n]
  exact factorComplexity_tripEEE_of_isFareySeq htri₁ hli₁ hseq₁ hn

/-- Sequence-level complexity transfer for the 12 triples in `eeeEquivTriples`. -/
theorem exists_eq_factorComplexity_eeeEquiv {t : TripTriple} (ht : t ∈ eeeEquivTriples)
    (seq : ℕ → Fin 2) : ∃ seq₁ : ℕ → Fin 2, ∀ n : ℕ,
      factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n =
        factorComplexity (codingLanguage (fun m ↦ tripSubst 1 1 1 (seq₁ m))) n := by
  obtain ⟨seq₁, h⟩ :=
    exists_eq_factorComplexity_of_tripEquiv ((mem_eeeEquivTriples_iff t).1 ht).symm seq
  exact ⟨seq₁, fun n ↦ (h n).symm⟩

/-- The 6 TRIP parameter triples in the `(e, 23, 23)` Cassaigne equivalence class (`L2049`). -/
@[expose] def cassaigneEquivTriples : Finset TripTriple :=
  {(1, perm23, perm23), (perm12, perm132, perm132), (perm13, perm123, perm123),
   (perm23, 1, 1), (perm123, perm12, perm12), (perm132, perm13, perm13)}
theorem cassaigneEquivTriples_def : cassaigneEquivTriples =
    {(1, perm23, perm23), (perm12, perm132, perm132), (perm13, perm123, perm123),
     (perm23, 1, 1), (perm123, perm12, perm12), (perm132, perm13, perm13)} := rfl

theorem card_cassaigneEquivTriples : cassaigneEquivTriples.card = 6 := by decide

@[simp, grind =] theorem mem_cassaigneEquivTriples_iff (t : TripTriple) :
    t ∈ cassaigneEquivTriples ↔ TripEquiv (1, perm23, perm23) t := by
  constructor
  · intro ht; simp only [cassaigneEquivTriples, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨1, Or.inl (by decide)⟩; exact ⟨perm12, Or.inl (by decide)⟩;
       exact ⟨perm13, Or.inl (by decide)⟩; exact ⟨perm23, Or.inl (by decide)⟩;
       exact ⟨perm123, Or.inl (by decide)⟩; exact ⟨perm132, Or.inl (by decide)⟩]
  · rintro ⟨ρ, rfl | rfl⟩ <;> rcases perm6_exhaustive ρ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

end EquivalenceBridges

/-! ### 2. Orbit Rational Independence and Non-Constant Farey Sequences -/

section OrbitDynamics

private lemma linearIndependent_smul_ne {c : ℝ} (hc : c ≠ 0) {x : Fin 3 → ℝ}
    (hx : LinearIndependent ℚ x) : LinearIndependent ℚ (c • x) := by
  rw [Fintype.linearIndependent_iff] at hx ⊢; intro g hg i
  exact hx g (mul_eq_zero.mp (by rw [Finset.mul_sum]; simpa only [Pi.smul_apply, smul_eq_mul,
    Rat.smul_def, mul_left_comm] using hg) |>.resolve_left hc) i

private lemma linearIndependent_ratMat {A B : Matrix (Fin 3) (Fin 3) ℚ} (hAB : A * B = 1)
    {y : Fin 3 → ℝ} (hy : LinearIndependent ℚ y) :
    LinearIndependent ℚ (A.map (Rat.cast : ℚ → ℝ) *ᵥ y) := by
  rw [Fintype.linearIndependent_iff] at hy ⊢; intro g hg i
  have hsum : ∑ j : Fin 3, (Aᵀ *ᵥ g) j • y j = 0 := by
    rw [show ∑ j : Fin 3, (Aᵀ *ᵥ g) j • y j =
        ∑ k : Fin 3, g k • ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ y) k by
      simp only [Matrix.mulVec_apply, Matrix.transpose_apply, dotProduct, Matrix.row_apply,
        Matrix.map_apply, Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact hg
  have hmul : Bᵀ *ᵥ (Aᵀ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAB, Matrix.transpose_one, Matrix.one_mulVec]
  rw [← hmul, show Aᵀ *ᵥ g = 0 from funext fun j ↦ hy (Aᵀ *ᵥ g) hsum j,
    Matrix.mulVec_zero, Pi.zero_apply]

private def fm0Q : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 1; 1, 0, 0; 0, 1, 1]
private def fm0InvQ : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; -1, 0, 1; 1, 0, 0]
private def fm1Q : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
private def fm1InvQ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, -1; 0, 1, 0; 0, 0, 1]

private lemma fm0Q_mul : fm0InvQ * fm0Q = 1 ∧ fm0Q * fm0InvQ = 1 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fm0InvQ, fm0Q]

private lemma fm1Q_mul : fm1InvQ * fm1Q = 1 ∧ fm1Q * fm1InvQ = 1 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fm1InvQ, fm1Q]

private lemma map_rat_mul (A B : Matrix (Fin 3) (Fin 3) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]

private lemma permMatrix_mulVec_cancel_self (ρ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    permMatrix ρ *ᵥ (permMatrix (ρ⁻¹) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← permMatrix_mul, mul_inv_cancel, permMatrix_one, Matrix.one_mulVec]

private lemma fareyMatrix0_eq : fareyMatrix0 = fm0Q.map (Rat.cast : ℚ → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fm0Q]

private lemma fareyMatrix1_eq : fareyMatrix1 = fm1Q.map (Rat.cast : ℚ → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fm1Q]

private lemma perm_rat_mul_inv {A B : Matrix (Fin 3) (Fin 3) ℚ} (hAB : A * B = 1)
    (α β : Equiv.Perm (Fin 3)) :
    (permMatrix α * A.map (Rat.cast : ℚ → ℝ) * permMatrix β) *
      (permMatrix β⁻¹ * B.map (Rat.cast : ℚ → ℝ) * permMatrix α⁻¹) = 1 := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℚ).map (Rat.cast : ℚ → ℝ) = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (permMatrix β), ← permMatrix_mul, mul_inv_cancel, permMatrix_one,
    Matrix.one_mul, ← Matrix.mul_assoc (A.map _), ← map_rat_mul, hAB, h1, Matrix.one_mul,
    ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private lemma tripMatrix0_inv_eq (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    (tripMatrix0 σ τ₀ τ₁)⁻¹ =
      permMatrix (τ₀⁻¹) * fm0InvQ.map (Rat.cast : ℚ → ℝ) * permMatrix (σ⁻¹) :=
  Matrix.inv_eq_right_inv
    (by rw [tripMatrix0_def, fareyMatrix0_eq]; exact perm_rat_mul_inv fm0Q_mul.2 σ τ₀)

private lemma tripMatrix1_inv_eq (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    (tripMatrix1 σ τ₀ τ₁)⁻¹ =
      permMatrix (τ₁⁻¹) * fm1InvQ.map (Rat.cast : ℚ → ℝ) * permMatrix (σ⁻¹) :=
  Matrix.inv_eq_right_inv
    (by rw [tripMatrix1_def, fareyMatrix1_eq]; exact perm_rat_mul_inv fm1Q_mul.2 σ τ₁)

private lemma tripMatrix_mul_inv (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    tripMatrix σ τ₀ τ₁ i * (tripMatrix σ τ₀ τ₁ i)⁻¹ = 1 := by
  rcases fin2_cases i with rfl | rfl
  · rw [tripMatrix_zero, tripMatrix0_inv_eq, tripMatrix0_def, fareyMatrix0_eq]
    exact perm_rat_mul_inv fm0Q_mul.2 σ τ₀
  · rw [tripMatrix_one, tripMatrix1_inv_eq, tripMatrix1_def, fareyMatrix1_eq]
    exact perm_rat_mul_inv fm1Q_mul.2 σ τ₁

private lemma tripMatrix_inv_mul (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    (tripMatrix σ τ₀ τ₁ i)⁻¹ * tripMatrix σ τ₀ τ₁ i = 1 := by
  rcases fin2_cases i with rfl | rfl
  · rw [tripMatrix_zero, tripMatrix0_inv_eq, tripMatrix0_def, fareyMatrix0_eq]
    simpa only [inv_inv] using perm_rat_mul_inv fm0Q_mul.1 τ₀⁻¹ σ⁻¹
  · rw [tripMatrix_one, tripMatrix1_inv_eq, tripMatrix1_def, fareyMatrix1_eq]
    simpa only [inv_inv] using perm_rat_mul_inv fm1Q_mul.1 τ₁⁻¹ σ⁻¹

private lemma orbit_projectiveTriangle_and_li (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
    (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x) (n : ℕ) :
    (tripMap σ τ₀ τ₁)^[n] x ∈ projectiveTriangle ∧
      LinearIndependent ℚ ((tripMap σ τ₀ τ₁)^[n] x) := by
  induction n with | zero => exact ⟨htri, hx⟩ | succ n ih =>
    rw [Function.iterate_succ_apply']
    have htri' := tripMap_mem_projectiveTriangle σ τ₀ τ₁ ih.1
    refine ⟨htri', ?_⟩
    have hy_li : LinearIndependent ℚ (tripConeMap σ τ₀ τ₁ ((tripMap σ τ₀ τ₁)^[n] x)) := by
      rw [tripConeMap_apply]; split_ifs
      · rw [tripMatrix0_inv_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          linearIndependent_permMatrix_iff]
        exact linearIndependent_ratMat fm0Q_mul.1 ((linearIndependent_permMatrix_iff _ _).2 ih.2)
      · rw [tripMatrix1_inv_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          linearIndependent_permMatrix_iff]
        exact linearIndependent_ratMat fm1Q_mul.1 ((linearIndependent_permMatrix_iff _ _).2 ih.2)
    have hsum_ne : ∑ j : Fin 3, tripConeMap σ τ₀ τ₁ ((tripMap σ τ₀ τ₁)^[n] x) j ≠ 0 := by
      have hs := htri'.2; rw [tripMap_apply] at hs; dsimp only at hs; intro h0
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, inv_zero, mul_zero] at hs
      exact one_ne_zero hs.symm
    rw [tripMap_apply]; exact linearIndependent_smul_ne (inv_ne_zero hsum_ne) hy_li

private lemma pos_of_li_projectiveTriangle {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle)
    (hx : LinearIndependent ℚ x) (j : Fin 3) : 0 < x j := by
  refine lt_of_le_of_ne (htri.1 j) (fun h0 ↦ ?_)
  rw [Fintype.linearIndependent_iff] at hx
  have h := hx (fun k ↦ if k = j then (1 : ℚ) else 0) (Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k = j
    · subst hk; simp [← h0]
    · simp [hk]) j
  simp at h

private lemma tripMap_step_inv (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {z : Fin 3 → ℝ}
    (htri : z ∈ projectiveTriangle) (hli : LinearIndependent ℚ z) {i : Fin 2}
    (hz : z ∈ tripCylinderCone σ τ₀ τ₁ [i]) :
    ∃ c : ℝ, 0 < c ∧ tripMap σ τ₀ τ₁ z = c • ((tripMatrix σ τ₀ τ₁ i)⁻¹ *ᵥ z) := by
  rw [tripCylinderCone_def, tripCylinderMatrix_def, List.map_singleton, List.prod_singleton] at hz
  have hstep : tripConeMap σ τ₀ τ₁ z = (tripMatrix σ τ₀ τ₁ i)⁻¹ *ᵥ z := by
    rw [tripConeMap_apply]
    rcases fin2_cases i with rfl | rfl
    · rw [tripMatrix_zero] at hz ⊢; split_ifs with h0
      · rfl
      · exact absurd hz (by simpa [tripCone0_def] using h0)
    · rw [tripMatrix_one] at hz
      have hnot : z ∉ tripCone0 σ τ₀ τ₁ := fun h0 ↦
        not_mem_tripCone_inter_of_linearIndependent σ τ₀ τ₁ hli ⟨h0, hz⟩
      simp [hnot]
  have htri' := tripMap_mem_projectiveTriangle σ τ₀ τ₁ htri
  have hsum_ne : ∑ j : Fin 3, tripConeMap σ τ₀ τ₁ z j ≠ 0 := by
    have hs := htri'.2; rw [tripMap_apply] at hs; dsimp only at hs; intro h0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, inv_zero, mul_zero] at hs
    exact one_ne_zero hs.symm
  have hnn : ∀ j, 0 ≤ tripConeMap σ τ₀ τ₁ z j := by
    rw [mem_coneOfMatrix_iff] at hz; rcases hz with ⟨a, ha, rfl⟩
    intro j; rw [hstep, Matrix.mulVec_mulVec, tripMatrix_inv_mul, Matrix.one_mulVec]; exact ha j
  refine ⟨(∑ j : Fin 3, tripConeMap σ τ₀ τ₁ z j)⁻¹,
    inv_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn j) hsum_ne.symm), ?_⟩
  rw [tripMap_apply, hstep]

private lemma nonneg_pow_inv_of_eventually_const (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x)
    {seq : ℕ → Fin 2} (hseq : IsFareySeq σ τ₀ τ₁ x seq) {N : ℕ} (i : Fin 2)
    (hconst : ∀ m ≥ N, seq m = i) (k : ℕ) :
    ∀ j : Fin 3, 0 ≤ (((tripMatrix σ τ₀ τ₁ i)⁻¹ ^ k) *ᵥ ((tripMap σ τ₀ τ₁)^[N] x)) j := by
  set M_inv := (tripMatrix σ τ₀ τ₁ i)⁻¹
  have hmain : ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧
      (tripMap σ τ₀ τ₁)^[N + m] x = c • (M_inv ^ m *ᵥ (tripMap σ τ₀ τ₁)^[N] x) := by
    intro m; induction m with | zero => exact ⟨1, one_pos, by simp⟩ | succ m ih =>
      rcases ih with ⟨c, hc, hzm⟩
      have horb := orbit_projectiveTriangle_and_li σ τ₀ τ₁ htri hx (N + m)
      obtain ⟨d, hd, hstep⟩ := tripMap_step_inv σ τ₀ τ₁ horb.1 horb.2
        ((hseq (N + m) i).2 (hconst _ (by omega)))
      refine ⟨d * c, mul_pos hd hc, ?_⟩
      rw [← Nat.add_assoc, Function.iterate_succ_apply', hstep, hzm, Matrix.mulVec_smul,
        smul_smul, Matrix.mulVec_mulVec, ← pow_succ']
  rcases hmain k with ⟨c, hc, hzk⟩
  have hnn := (orbit_projectiveTriangle_and_li σ τ₀ τ₁ htri hx (N + k)).1.1
  intro j; have hj := hnn j; rw [hzk, Pi.smul_apply, smul_eq_mul] at hj
  exact nonneg_of_mul_nonneg_right hj hc

end OrbitDynamics

/-! ### 3. Theorem `Cassaigne` (`L2046`) for `(e, 23, 23)` Class -/

section CassaigneClass

private lemma cassaigne_mat0_inv_apply (y : Fin 3 → ℝ) :
    (tripMatrix 1 perm23 perm23 0)⁻¹ *ᵥ y = ![y 1, y 0, y 2 - y 0] := by
  rw [tripMatrix_zero, tripMatrix0_inv_eq, inv_one, permMatrix_one, Matrix.mul_one,
    show perm23⁻¹ = perm23 from by decide]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec_apply, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, fm0InvQ,
      permMatrix_apply, perm23_def, Equiv.swap_apply_def, sub_eq_add_neg]
  ring

private lemma cassaigne_mat1_inv_apply (y : Fin 3 → ℝ) :
    (tripMatrix 1 perm23 perm23 1)⁻¹ *ᵥ y = ![y 0 - y 2, y 2, y 1] := by
  rw [tripMatrix_one, tripMatrix1_inv_eq, inv_one, permMatrix_one, Matrix.mul_one,
    show perm23⁻¹ = perm23 from by decide]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec_apply, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, fm1InvQ,
      permMatrix_apply, perm23_def, Equiv.swap_apply_def, sub_eq_add_neg]

private lemma cassaigne_mat0_inv_even (y : Fin 3 → ℝ) (m : ℕ) :
    ((tripMatrix 1 perm23 perm23 0)⁻¹ ^ (2 * m)) *ᵥ y =
      ![y 0, y 1, y 2 - (m : ℝ) * (y 0 + y 1)] := by
  induction m with | zero => ext i; fin_cases i <;> simp | succ m ih =>
    rw [show 2 * (m + 1) = 1 + 1 + 2 * m by omega, pow_add, pow_add, pow_one, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, cassaigne_mat0_inv_apply,
      cassaigne_mat0_inv_apply]
    ext i; fin_cases i <;> simp; ring

private lemma cassaigne_mat1_inv_even (y : Fin 3 → ℝ) (m : ℕ) :
    ((tripMatrix 1 perm23 perm23 1)⁻¹ ^ (2 * m)) *ᵥ y =
      ![y 0 - (m : ℝ) * (y 1 + y 2), y 1, y 2] := by
  induction m with | zero => ext i; fin_cases i <;> simp | succ m ih =>
    rw [show 2 * (m + 1) = 1 + 1 + 2 * m by omega, pow_add, pow_add, pow_one, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, cassaigne_mat1_inv_apply,
      cassaigne_mat1_inv_apply]
    ext i; fin_cases i <;> simp; ring

/-- For any rationally independent point `x ∈ △`, any Farey sequence of `T(e, 23, 23)` at `x`
contains infinitely many `0`s and infinitely many `1`s. -/
theorem cassaigne_infinitelyManyZeros_and_ones {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle)
    (hx : LinearIndependent ℚ x) {seq : ℕ → Fin 2}
    (hseq : IsFareySeq 1 perm23 perm23 x seq) :
    HasInfinitelyManyZeros seq ∧ HasInfinitelyManyOnes seq := by
  rw [hasInfinitelyManyZeros_iff, hasInfinitelyManyOnes_iff]
  refine ⟨fun N ↦ ?_, fun N ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hconst : ∀ m ≥ N, seq m = 1 := fun m hm ↦ by
      rcases fin2_cases (seq m) with h0 | h1 <;> [exact absurd h0 (hno m hm); exact h1]
    have horb := orbit_projectiveTriangle_and_li 1 perm23 perm23 htri hx N
    have hpos : 0 < ((tripMap 1 perm23 perm23)^[N] x) 1 + ((tripMap 1 perm23 perm23)^[N] x) 2 :=
      add_pos (pos_of_li_projectiveTriangle horb.1 horb.2 1)
        (pos_of_li_projectiveTriangle horb.1 horb.2 2)
    obtain ⟨m, hm⟩ := exists_nat_gt (((tripMap 1 perm23 perm23)^[N] x) 0 /
      (((tripMap 1 perm23 perm23)^[N] x) 1 + ((tripMap 1 perm23 perm23)^[N] x) 2))
    have hnn := nonneg_pow_inv_of_eventually_const 1 perm23 perm23 htri hx hseq 1 hconst (2 * m) 0
    rw [cassaigne_mat1_inv_even] at hnn; simp only [Matrix.cons_val_zero] at hnn
    have hm' := (div_lt_iff₀ hpos).1 hm; linarith
  · by_contra hno; push Not at hno
    have hconst : ∀ m ≥ N, seq m = 0 := fun m hm ↦ by
      rcases fin2_cases (seq m) with h0 | h1 <;> [exact h0; exact absurd h1 (hno m hm)]
    have horb := orbit_projectiveTriangle_and_li 1 perm23 perm23 htri hx N
    have hpos : 0 < ((tripMap 1 perm23 perm23)^[N] x) 0 + ((tripMap 1 perm23 perm23)^[N] x) 1 :=
      add_pos (pos_of_li_projectiveTriangle horb.1 horb.2 0)
        (pos_of_li_projectiveTriangle horb.1 horb.2 1)
    obtain ⟨m, hm⟩ := exists_nat_gt (((tripMap 1 perm23 perm23)^[N] x) 2 /
      (((tripMap 1 perm23 perm23)^[N] x) 0 + ((tripMap 1 perm23 perm23)^[N] x) 1))
    have hnn := nonneg_pow_inv_of_eventually_const 1 perm23 perm23 htri hx hseq 0 hconst (2 * m) 2
    rw [cassaigne_mat0_inv_even] at hnn
    change 0 ≤ ((tripMap 1 perm23 perm23)^[N] x) 2 - (m : ℝ) *
      (((tripMap 1 perm23 perm23)^[N] x) 0 + ((tripMap 1 perm23 perm23)^[N] x) 1) at hnn
    have hm' := (div_lt_iff₀ hpos).1 hm; linarith

/-- Theorem `Cassaigne` (`L2046`–`L2052`) for all 6 triples in the `(e, 23, 23)` equivalence class:
any coding language associated to a rationally independent point in `△` has exact factor complexity
`p_L(n) = 2 * n + 1` for all `n : ℕ`. -/
theorem factorComplexity_cassaigneClass_eq {t : TripTriple} (ht : t ∈ cassaigneEquivTriples)
    {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x)
    {seq : ℕ → Fin 2} (hseq : IsFareySeq t.1 t.2.1 t.2.2 x seq) (n : ℕ) :
    factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n =
      2 * n + 1 := by
  obtain ⟨x₁, seq₁, htri₁, hli₁, hseq₁, heq⟩ :=
    exists_eq_factorComplexity_isFareySeq_of_tripEquiv ((mem_cassaigneEquivTriples_iff t).1 ht)
      htri hx hseq
  rw [heq n, ← cassaigneLang_eq_codingLanguage]
  obtain ⟨hz, ho⟩ := cassaigne_infinitelyManyZeros_and_ones htri₁ hli₁ hseq₁
  exact factorComplexity_cassaigneLang hz ho n

end CassaigneClass

/-! ### 5. Theorem `th:degenerate` (`L2061`–`L2067`) for All 24 Degenerate Triples -/

section DegenerateClass

/-- The 3 canonical base degenerate TRIP triples `(e, 12, e)`, `(e, 12, 13)`, and `(e, 132, e)`
(`L2062`). -/
@[expose] def degenerateBaseTriples : Finset TripTriple :=
  {(1, perm12, 1), (1, perm12, perm13), (1, perm132, 1)}
theorem degenerateBaseTriples_def : degenerateBaseTriples =
    {(1, perm12, 1), (1, perm12, perm13), (1, perm132, 1)} := rfl

/-- The 24 TRIP parameter triples in the equivalence classes of `(e, 12, e)`, `(e, 12, 13)`, and
`(e, 132, e)` (`L2062`). -/
@[expose] def degenerateEquivTriples : Finset TripTriple :=
  degenerateBaseTriples.biUnion fun b ↦
    Finset.univ.image (fun ρ : Equiv.Perm (Fin 3) ↦ tripConjugate ρ b) ∪
    Finset.univ.image (fun ρ : Equiv.Perm (Fin 3) ↦ tripConjugate ρ (tripTwin b))
theorem degenerateEquivTriples_def : degenerateEquivTriples =
    degenerateBaseTriples.biUnion fun b ↦
      Finset.univ.image (fun ρ : Equiv.Perm (Fin 3) ↦ tripConjugate ρ b) ∪
      Finset.univ.image (fun ρ : Equiv.Perm (Fin 3) ↦ tripConjugate ρ (tripTwin b)) := rfl

@[simp, grind =] theorem mem_degenerateEquivTriples_iff (t : TripTriple) :
    t ∈ degenerateEquivTriples ↔ ∃ b ∈ degenerateBaseTriples, TripEquiv b t := by
  simp only [degenerateEquivTriples, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, tripEquiv_iff]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h.elim (fun ⟨ρ, e⟩ ↦ ⟨ρ, Or.inl e.symm⟩)
      (fun ⟨ρ, e⟩ ↦ ⟨ρ, Or.inr e.symm⟩)⟩,
    fun ⟨b, hb, ρ, h⟩ ↦ ⟨b, hb, h.elim (fun e ↦ Or.inl ⟨ρ, e.symm⟩) (fun e ↦ Or.inr ⟨ρ, e.symm⟩)⟩⟩

theorem card_degenerateEquivTriples : degenerateEquivTriples.card = 24 := by
  classical
  let cls (i : Fin 21) : Finset TripTriple := Finset.univ.filter (TripEquiv (tripRep21 i) ·)
  have h1 : (1, perm12, 1) = tripRep21 1 := by decide
  have h12 : (1, perm12, perm13) = tripRep21 12 := by decide
  have h5 : (1, perm132, 1) = tripRep21 5 := by decide
  have hunion : degenerateEquivTriples = cls 1 ∪ cls 12 ∪ cls 5 := by
    ext t; simp only [mem_degenerateEquivTriples_iff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, cls, degenerateBaseTriples, Finset.mem_insert,
      Finset.mem_singleton, h1, h12, h5]
    constructor
    · rintro ⟨b, rfl | rfl | rfl, h⟩; exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    · rintro ((h | h) | h); exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr (Or.inl rfl), h⟩,
        ⟨_, Or.inr (Or.inr rfl), h⟩]
  have hdisj : ∀ i j : Fin 21, i ≠ j → Disjoint (cls i) (cls j) := fun i j hij ↦
    Finset.disjoint_left.2 fun t hi hj ↦ by
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hij ((existsUnique_tripRep21 t).unique hi hj)
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
      ⟨hdisj 1 5 (by decide), hdisj 12 5 (by decide)⟩),
    Finset.card_union_of_disjoint (hdisj 1 12 (by decide))]
  have hc1 := card_tripEquiv_class 1; have hc12 := card_tripEquiv_class 12
  have hc5 := card_tripEquiv_class 5
  have hd1 : (1 : Fin 21) ∉ starredTripIndices := by decide
  have hd12 : (12 : Fin 21) ∈ starredTripIndices := by decide
  have hd5 : (5 : Fin 21) ∈ starredTripIndices := by decide
  simp only [hd1, ↓reduceIte, hd12, hd5] at hc1 hc12 hc5
  have hce : ∀ i : Fin 21, (cls i).card = @Finset.card TripTriple
      (@Finset.filter TripTriple (TripEquiv (tripRep21 i) ·) (Classical.decPred _) Finset.univ) :=
    fun i ↦ congrArg Finset.card (by ext t; simp only [cls, Finset.mem_filter])
  rw [hce 1, hce 12, hce 5, hc1, hc12, hc5]

private def degenOpOfBase (t : TripTriple) (i : Fin 2) : DegenOp :=
  if t.2.1 = perm12 then
    (if t.2.2 = 1 then (if i = 0 then .op0 else .op1) else (if i = 0 then .op0 else .op2))
  else (if i = 0 then .op3 else .op1)

private def embed02 : Fin 2 ↪ Fin 3 where
  toFun i := if i = 0 then 0 else 2
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

private lemma tripSubst_base_one {t : TripTriple} (ht : t ∈ degenerateBaseTriples) (i : Fin 2) :
    tripSubst t.1 t.2.1 t.2.2 i 1 = [1] := by
  simp only [degenerateBaseTriples, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> fin_cases i <;> decide

private lemma tripSubst_base_embed02 {t : TripTriple} (ht : t ∈ degenerateBaseTriples)
    (i a : Fin 2) :
    tripSubst t.1 t.2.1 t.2.2 i (embed02 a) = (degenSubst (degenOpOfBase t i) a).map embed02 := by
  simp only [degenerateBaseTriples, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> fin_cases i <;> fin_cases a <;> decide

private lemma codingSubst_base_one {t : TripTriple} (ht : t ∈ degenerateBaseTriples)
    (seq : ℕ → Fin 2) (m : ℕ) :
    codingSubst (fun r ↦ tripSubst t.1 t.2.1 t.2.2 (seq r)) m 1 = [1] := by
  induction m with | zero => rfl | succ _ ih =>
    rw [codingSubst_succ, compSubst_apply, tripSubst_base_one ht, substWord_singleton, ih]

private lemma codingSubst_base_embed02 {t : TripTriple} (ht : t ∈ degenerateBaseTriples)
    (seq : ℕ → Fin 2) (m : ℕ) (a : Fin 2) :
    codingSubst (fun r ↦ tripSubst t.1 t.2.1 t.2.2 (seq r)) m (embed02 a) =
      (codingSubst (fun r ↦ degenSubst (degenOpOfBase t (seq r))) m a).map embed02 := by
  have hmap : ∀ (τ : Substitution (Fin 3)) (τ₂ : Substitution (Fin 2)),
      (∀ x, τ (embed02 x) = (τ₂ x).map embed02) →
      ∀ v : List (Fin 2), substWord τ (v.map embed02) = (substWord τ₂ v).map embed02 := by
    intro τ τ₂ hτ v; induction v with | nil => rfl | cons x _ ih =>
      rw [List.map_cons, substWord_cons, substWord_cons, List.map_append, hτ x, ih]
  induction m generalizing a with | zero => rfl | succ _ ih =>
    rw [codingSubst_succ, compSubst_apply, tripSubst_base_embed02 ht, codingSubst_succ,
      compSubst_apply]
    exact hmap _ _ ih _

private lemma degen_base_language_eq {t : TripTriple} (ht : t ∈ degenerateBaseTriples)
    (seq : ℕ → Fin 2) (w : List (Fin 3)) :
    w ∈ codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m)) ↔
      w = [1] ∨ ∃ u ∈ degenLangSeq (fun m ↦ degenOpOfBase t (seq m)) 0, w = u.map embed02 := by
  constructor
  · rintro ⟨m, c, hwc⟩; rcases fin3_cases c with rfl | rfl | rfl
    · rw [show (0 : Fin 3) = embed02 0 from rfl, codingSubst_base_embed02 ht seq m 0] at hwc
      obtain ⟨u, hu, rfl⟩ := List.infix_map_iff.1 hwc
      exact Or.inr ⟨u, ⟨m, 0, by simpa using hu⟩, rfl⟩
    · rw [codingSubst_base_one ht seq m] at hwc
      rcases w with _ | ⟨x, _ | ⟨y, _⟩⟩
      · exact Or.inr ⟨[], nil_mem_degenLangSeq _ 0, rfl⟩
      · obtain rfl : x = 1 := List.mem_singleton.1 (hwc.subset List.mem_cons_self); exact Or.inl rfl
      · have hl := hwc.length_le; simp at hl
    · rw [show (2 : Fin 3) = embed02 1 from rfl, codingSubst_base_embed02 ht seq m 1] at hwc
      obtain ⟨u, hu, rfl⟩ := List.infix_map_iff.1 hwc
      exact Or.inr ⟨u, ⟨m, 1, by simpa using hu⟩, rfl⟩
  · rintro (rfl | ⟨u, ⟨m, a, hu⟩, rfl⟩)
    · exact ⟨0, 1, List.infix_rfl⟩
    · refine ⟨m, embed02 a, ?_⟩; rw [codingSubst_base_embed02 ht seq m a]
      exact (by simpa using hu : u <:+: _).map ⇑embed02

private lemma substWord_count_fin2 (τ : Substitution (Fin 2)) (w : List (Fin 2)) (i : Fin 2) :
    (substWord τ w).count i = (τ 0).count i * w.count 0 + (τ 1).count i * w.count 1 := by
  induction w with | nil => simp | cons a _ ih =>
    rw [substWord_cons, List.count_append, ih, List.count_cons, List.count_cons]
    rcases fin2_cases a with rfl | rfl <;> simp <;> ring

private lemma degenOp_col_sum_ge (op : DegenOp) (c0 c1 : ℕ) (h0 : 1 ≤ c0) (h1 : 1 ≤ c1) :
    c0 + c1 + 1 ≤
      (c0 * (degenSubst op 0).count 0 + c1 * (degenSubst op 0).count 1) +
      (c0 * (degenSubst op 1).count 0 + c1 * (degenSubst op 1).count 1) := by
  cases op <;> simp [degenSubst_op0, degenSubst_op1, degenSubst_op2, degenSubst_op3] <;> omega

private lemma degen_base_primitive_of_li {t : TripTriple} (ht : t ∈ degenerateBaseTriples)
    {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x)
    {seq : ℕ → Fin 2} (hseq : IsFareySeq t.1 t.2.1 t.2.2 x seq) :
    DegenSeqPrimitive (fun m ↦ degenOpOfBase t (seq m)) := by
  intro n; let σ : ℕ → DegenOp := fun m ↦ degenOpOfBase t (seq m)
  let y := (tripMap t.1 t.2.1 t.2.2)^[n] x
  have hy_orb := orbit_projectiveTriangle_and_li t.1 t.2.1 t.2.2 htri hx n
  have hy0 : 0 < y 0 := pos_of_li_projectiveTriangle hy_orb.1 hy_orb.2 0
  have hy2 : 0 < y 2 := pos_of_li_projectiveTriangle hy_orb.1 hy_orb.2 2
  obtain ⟨K, hK⟩ := exists_nat_gt (max (y 0 / y 2) (y 2 / y 0))
  let B : ℕ → Fin 2 → Fin 2 → ℕ := fun k i j ↦
    (codingSubst (fun r ↦ degenSubst (σ (n + r))) k j).count i
  have hB_rec : ∀ k i j, B (k + 1) i j = B k i 0 * (degenSubst (σ (n + k)) j).count 0 +
      B k i 1 * (degenSubst (σ (n + k)) j).count 1 := fun k i j ↦ by
    simp only [B, codingSubst_succ, compSubst_apply]; exact substWord_count_fin2 _ _ i
  have hB_det : ∀ k : ℕ, Int.natAbs ((B k 0 0 : ℤ) * B k 1 1 - B k 0 1 * B k 1 0) = 1 := by
    intro k; induction k with
    | zero => simp only [B, codingSubst_zero]; decide
    | succ k ih =>
      have heq : ((B (k + 1) 0 0 : ℤ) * B (k + 1) 1 1 - B (k + 1) 0 1 * B (k + 1) 1 0) =
          ((B k 0 0 : ℤ) * B k 1 1 - B k 0 1 * B k 1 0) *
            (((degenSubst (σ (n + k)) 0).count 0 : ℤ) * (degenSubst (σ (n + k)) 1).count 1 -
              (degenSubst (σ (n + k)) 1).count 0 * (degenSubst (σ (n + k)) 0).count 1) := by
        simp only [hB_rec]; push_cast; ring
      have hadet : Int.natAbs (((degenSubst (σ (n + k)) 0).count 0 : ℤ) *
          (degenSubst (σ (n + k)) 1).count 1 -
          (degenSubst (σ (n + k)) 1).count 0 * (degenSubst (σ (n + k)) 0).count 1) = 1 := by
        cases σ (n + k) <;> decide
      rw [heq, Int.natAbs_mul, ih, hadet, mul_one]
  have hB_sum : ∀ k : ℕ, k + 2 ≤ B k 0 0 + B k 0 1 + B k 1 0 + B k 1 1 := by
    intro k; induction k with
    | zero => simp only [B, codingSubst_zero]; decide
    | succ k ih =>
      have hcol : 1 ≤ B k 0 0 + B k 1 0 ∧ 1 ≤ B k 0 1 + B k 1 1 := by
        have hd := hB_det k
        refine ⟨?_, ?_⟩
        · by_contra hc; have h0 : B k 0 0 = 0 ∧ B k 1 0 = 0 := by omega
          rw [h0.1, h0.2] at hd; simp at hd
        · by_contra hc; have h0 : B k 0 1 = 0 ∧ B k 1 1 = 0 := by omega
          rw [h0.1, h0.2] at hd; simp at hd
      have hge := degenOp_col_sum_ge (σ (n + k)) (B k 0 0 + B k 1 0) (B k 0 1 + B k 1 1)
        hcol.1 hcol.2
      have hsum_eq : B (k + 1) 0 0 + B (k + 1) 0 1 + B (k + 1) 1 0 + B (k + 1) 1 1 =
          ((B k 0 0 + B k 1 0) * (degenSubst (σ (n + k)) 0).count 0 +
            (B k 0 1 + B k 1 1) * (degenSubst (σ (n + k)) 0).count 1) +
          ((B k 0 0 + B k 1 0) * (degenSubst (σ (n + k)) 1).count 0 +
            (B k 0 1 + B k 1 1) * (degenSubst (σ (n + k)) 1).count 1) := by
        simp only [hB_rec]; ring
      omega
  have hB_vec : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧
      y 0 = c * (B k 0 0 * ((tripMap t.1 t.2.1 t.2.2)^[n + k] x 0) +
        B k 0 1 * ((tripMap t.1 t.2.1 t.2.2)^[n + k] x 2)) ∧
      y 2 = c * (B k 1 0 * ((tripMap t.1 t.2.1 t.2.2)^[n + k] x 0) +
        B k 1 1 * ((tripMap t.1 t.2.1 t.2.2)^[n + k] x 2)) := by
    intro k; induction k with
    | zero => exact ⟨1, one_pos, by simp [B, codingSubst_zero, y, List.singleton]⟩
    | succ k ih =>
      rcases ih with ⟨c, hc, hy0', hy2'⟩
      have horb := orbit_projectiveTriangle_and_li t.1 t.2.1 t.2.2 htri hx (n + k)
      obtain ⟨d, hd, hstep⟩ := tripMap_step_inv t.1 t.2.1 t.2.2 horb.1 horb.2
        ((hseq (n + k) (seq (n + k))).2 rfl)
      set z := (tripMap t.1 t.2.1 t.2.2)^[n + k] x
      set z' := (tripMap t.1 t.2.1 t.2.2)^[n + (k + 1)] x
      have hz_eq : z = d⁻¹ • (tripMatrix t.1 t.2.1 t.2.2 (seq (n + k)) *ᵥ z') := by
        have h1 := congrArg (tripMatrix t.1 t.2.1 t.2.2 (seq (n + k)) *ᵥ ·)
          (by simpa [z', z, ← Nat.add_assoc, Function.iterate_succ_apply'] using hstep :
            z' = d • ((tripMatrix t.1 t.2.1 t.2.2 (seq (n + k)))⁻¹ *ᵥ z))
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, tripMatrix_mul_inv, Matrix.one_mulVec] at h1
        rw [h1, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      have hmat : ∀ i j : Fin 2,
          tripMatrix t.1 t.2.1 t.2.2 (seq (n + k)) (embed02 i) (embed02 j) =
            ((degenSubst (σ (n + k)) j).count i : ℝ) ∧
          tripMatrix t.1 t.2.1 t.2.2 (seq (n + k)) (embed02 i) 1 = 0 := by
        have he0 : embed02 0 = 0 := rfl; have he1 : embed02 1 = 2 := rfl
        simp only [degenerateBaseTriples, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> rcases fin2_cases (seq (n + k)) with hs | hs <;>
          intro i j <;> rcases fin2_cases i with rfl | rfl <;>
          rcases fin2_cases j with rfl | rfl <;>
          simp [σ, degenOpOfBase, degenSubst_op0, degenSubst_op1, degenSubst_op2,
            degenSubst_op3, hs, he0, he1, tripMatrix_zero, tripMatrix_one,
            tripMatrix0_apply, tripMatrix1_apply, Matrix.mul_apply, Fin.sum_univ_three,
            permMatrix_apply, perm12_def, perm13_def, perm132_def, Equiv.swap_apply_def]
      have hz_coord : ∀ i : Fin 2, z (embed02 i) = d⁻¹ *
          ((degenSubst (σ (n + k)) 0).count i * z' 0 +
            (degenSubst (σ (n + k)) 1).count i * z' 2) := fun i ↦ by
        have := congrArg (· (embed02 i)) hz_eq
        rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] at this
        have hi0 := (hmat i 0).1; have hi1 := (hmat i 1).1; have him := (hmat i 0).2
        change tripMatrix t.1 t.2.1 t.2.2 (seq (n + k)) (embed02 i) 0 = _ at hi0
        change tripMatrix t.1 t.2.1 t.2.2 (seq (n + k)) (embed02 i) 2 = _ at hi1
        simpa [hi0, hi1, him] using this
      refine ⟨c * d⁻¹, mul_pos hc (inv_pos.2 hd), ?_, ?_⟩
      · rw [hy0']; change c * (B k 0 0 * z (embed02 0) + B k 0 1 * z (embed02 1)) = _
        rw [hz_coord 0, hz_coord 1]; simp only [hB_rec]; push_cast; ring
      · rw [hy2']; change c * (B k 1 0 * z (embed02 0) + B k 1 1 * z (embed02 1)) = _
        rw [hz_coord 0, hz_coord 1]; simp only [hB_rec]; push_cast; ring
  refine ⟨K, by exact_mod_cast lt_of_le_of_lt (le_max_of_le_left (div_pos hy0 hy2).le) hK,
    fun a b ↦ ?_⟩
  rw [← List.count_pos_iff]; by_contra hzero; have hB0 : B K a b = 0 := Nat.eq_zero_of_not_pos hzero
  rcases hB_vec K with ⟨c, hc, hy0', hy2'⟩
  have horbK := orbit_projectiveTriangle_and_li t.1 t.2.1 t.2.2 htri hx (n + K)
  have hzK0 := horbK.1.1 0; have hzK2 := horbK.1.1 2; have hd := hB_det K; have hs := hB_sum K
  have hle_b : ∀ M : ℕ, ((B K 0 0 = 1 ∧ B K 1 1 = 1 ∧ B K 0 1 = 0 ∧ B K 1 0 = M) ∨
      (B K 0 0 = 1 ∧ B K 1 1 = 1 ∧ B K 1 0 = 0 ∧ B K 0 1 = M) ∨
      (B K 0 1 = 1 ∧ B K 1 0 = 1 ∧ B K 0 0 = 0 ∧ B K 1 1 = M) ∨
      (B K 0 1 = 1 ∧ B K 1 0 = 1 ∧ B K 1 1 = 0 ∧ B K 0 0 = M)) → False := fun M hc0 ↦ by
    have hMK : (K : ℝ) ≤ M := by
      rcases hc0 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        exact_mod_cast (by omega : K ≤ M)
    rcases hc0 with ⟨h00, h11, h01, h10⟩ | ⟨h00, h11, h10, h01⟩ |
        ⟨h01, h10, h00, h11⟩ | ⟨h01, h10, h11, h00⟩
    · rw [h00, h01, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hy0'
      rw [h10, h11] at hy2'
      have hmy : (M : ℝ) * y 0 ≤ y 2 := by rw [hy0', hy2']; nlinarith [mul_nonneg hc.le hzK2]
      linarith [(le_div_iff₀ hy0).2 hmy, le_max_right (y 0 / y 2) (y 2 / y 0)]
    · rw [h00, h01] at hy0'
      rw [h10, h11, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add] at hy2'
      have hmy : (M : ℝ) * y 2 ≤ y 0 := by rw [hy0', hy2']; nlinarith [mul_nonneg hc.le hzK0]
      linarith [(le_div_iff₀ hy2).2 hmy, le_max_left (y 0 / y 2) (y 2 / y 0)]
    · rw [h00, h01, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add] at hy0'
      rw [h10, h11] at hy2'
      have hmy : (M : ℝ) * y 0 ≤ y 2 := by rw [hy0', hy2']; nlinarith [mul_nonneg hc.le hzK0]
      linarith [(le_div_iff₀ hy0).2 hmy, le_max_right (y 0 / y 2) (y 2 / y 0)]
    · rw [h00, h01] at hy0'
      rw [h10, h11, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hy2'
      have hmy : (M : ℝ) * y 2 ≤ y 0 := by rw [hy0', hy2']; nlinarith [mul_nonneg hc.le hzK2]
      linarith [(le_div_iff₀ hy2).2 hmy, le_max_left (y 0 / y 2) (y 2 / y 0)]
  have mul1 : ∀ {u v : ℕ}, u * v = 1 → u = 1 ∧ v = 1 := fun {u v} h ↦ match u, v with
    | 1, 1 => ⟨rfl, rfl⟩ | 0, _ => by simp at h | _, 0 => by simp at h
    | u + 2, v + 1 => by have := Nat.mul_le_mul_right (v + 1) (by omega : 2 ≤ u + 2); omega
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · have hm : B K 0 1 * B K 1 0 = 1 := by
      rw [hB0] at hd; simpa [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using hd
    obtain ⟨h1, h2⟩ := mul1 hm; exact hle_b _ (Or.inr (Or.inr (Or.inl ⟨h1, h2, hB0, rfl⟩)))
  · have hm : B K 0 0 * B K 1 1 = 1 := by
      rw [hB0] at hd; simpa [Int.natAbs_mul, Int.natAbs_natCast] using hd
    obtain ⟨h1, h2⟩ := mul1 hm; exact hle_b _ (Or.inl ⟨h1, h2, hB0, rfl⟩)
  · have hm : B K 0 0 * B K 1 1 = 1 := by
      rw [hB0] at hd; simpa [Int.natAbs_mul, Int.natAbs_natCast] using hd
    obtain ⟨h1, h2⟩ := mul1 hm; exact hle_b _ (Or.inr (Or.inl ⟨h1, h2, hB0, rfl⟩))
  · have hm : B K 0 1 * B K 1 0 = 1 := by
      rw [hB0] at hd; simpa [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using hd
    obtain ⟨h1, h2⟩ := mul1 hm; exact hle_b _ (Or.inr (Or.inr (Or.inr ⟨h1, h2, hB0, rfl⟩)))

/-- Theorem `th:degenerate` (`L2061`–`L2064`): for all 24 triples in the equivalence classes of
`(e, 12, e)`, `(e, 12, 13)`, and `(e, 132, e)`, any coding language associated to a rationally
independent point in `△` is the union of a singleton letter `[c]` and the embedded language of a
recurrent Sturmian infinite word `u : ℕ → Fin 2` (with `wordComplexity u k = k + 1`). -/
theorem degenerate_eq_singleton_union_sturmian {t : TripTriple} (ht : t ∈ degenerateEquivTriples)
    {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x)
    {seq : ℕ → Fin 2} (hseq : IsFareySeq t.1 t.2.1 t.2.2 x seq) :
    ∃ (c : Fin 3) (f : Fin 2 ↪ Fin 3) (u : ℕ → Fin 2),
      c ∉ Set.range f ∧ IsRecurrentInfWord u ∧ (∀ k : ℕ, wordComplexity u k = k + 1) ∧
      ∀ w : List (Fin 3),
        w ∈ codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m)) ↔
          w = [c] ∨ ∃ v ∈ wordLanguage u, w = v.map f := by
  obtain ⟨b, hb, hEq⟩ := (mem_degenerateEquivTriples_iff t).1 ht
  rcases hEq with ⟨ρ, rfl | rfl⟩
  · have htri₁ := (permMatrix_mulVec_mem_projectiveTriangle_iff ρ⁻¹ x).2 htri
    have hli₁ := (linearIndependent_permMatrix_iff ρ⁻¹ x).2 hx
    have hseq₁ : IsFareySeq b.1 b.2.1 b.2.2 (permMatrix ρ⁻¹ *ᵥ x) seq := by
      rw [← isFareySeq_tripConjugate_iff ρ, permMatrix_mulVec_cancel_self]
      simpa only [tripConjugate_apply] using hseq
    have hp := degen_base_primitive_of_li hb htri₁ hli₁ hseq₁
    obtain ⟨u, hu_rec, hu_comp, hu_lang⟩ := exists_sturmian_of_extendable_ur
      (nil_mem_degenLangSeq _ 0) (degenLangSeq_isExtendable hp 0)
      (fun w hw ↦ degenLangSeq_uniformRecurrent hp 0 hw) (factorComplexity_degenLangSeq hp 0)
    refine ⟨ρ 1, embed02.trans ρ.toEmbedding, u,
      fun ⟨a, ha⟩ ↦ absurd (ρ.injective ha) (by fin_cases a <;> decide),
      hu_rec, hu_comp, fun w ↦ ?_⟩
    rw [tripConjugate_apply, ← permLanguage_codingLanguage_trip, mem_permLanguage_iff_exists]
    refine ⟨fun ⟨v, hv, e⟩ ↦ by
        subst e
        exact ((degen_base_language_eq hb seq v).1 hv).elim
          (fun e1 ↦ Or.inl (by subst e1; rfl))
          (fun ⟨u', hu', e2⟩ ↦ Or.inr ⟨u', hu_lang ▸ hu', by simp [e2, List.map_map]⟩),
      fun h ↦ h.elim (fun e ↦ ⟨[1], (degen_base_language_eq hb seq [1]).2 (Or.inl rfl), e.symm⟩)
        (fun ⟨v, hv, e⟩ ↦ ⟨v.map embed02, (degen_base_language_eq hb seq _).2
          (Or.inr ⟨v, hu_lang ▸ hv, rfl⟩), by simp [e, List.map_map]⟩)⟩
  · have htri₁ := (permMatrix_mulVec_mem_projectiveTriangle_iff ρ⁻¹ x).2 htri
    have hli₁ := (linearIndependent_permMatrix_iff ρ⁻¹ x).2 hx
    have hsub : ∀ i : Fin 2, 1 - (1 - i) = i := fun i ↦ by fin_cases i <;> decide
    have hseq₁ : IsFareySeq b.1 b.2.1 b.2.2 (permMatrix ρ⁻¹ *ᵥ x) (fun m ↦ 1 - seq m) := by
      have h1 : IsFareySeq (b.1 * perm13) (perm12 * b.2.2) (perm12 * b.2.1)
          (permMatrix ρ⁻¹ *ᵥ x) seq := by
        rw [← isFareySeq_tripConjugate_iff ρ, permMatrix_mulVec_cancel_self]
        simpa only [tripConjugate_apply, tripTwin_apply] using hseq
      rw [← isFareySeq_tripTwin_iff b.1 b.2.1 b.2.2 htri₁]; simpa only [hsub] using h1
    have hp := degen_base_primitive_of_li hb htri₁ hli₁ hseq₁
    let L₀ := degenLangSeq (fun m ↦ degenOpOfBase b (1 - seq m)) 0
    obtain ⟨u, hu_rec, hu_comp, hu_lang⟩ := exists_sturmian_of_extendable_ur
      (by simpa [mem_revLanguage_iff] using
          nil_mem_degenLangSeq (fun m ↦ degenOpOfBase b (1 - seq m)) 0 :
        ([] : List (Fin 2)) ∈ revLanguage L₀)
      ((revLanguage_isExtendable_iff L₀).2 (degenLangSeq_isExtendable hp 0))
      (revLanguage_ur (fun w hw ↦ degenLangSeq_uniformRecurrent hp 0 hw))
      (fun k ↦ by rw [factorComplexity_revLanguage]; exact factorComplexity_degenLangSeq hp 0 k)
    refine ⟨ρ 1, embed02.trans ρ.toEmbedding, u,
      fun ⟨a, ha⟩ ↦ absurd (ρ.injective ha) (by fin_cases a <;> decide),
      hu_rec, hu_comp, fun w ↦ ?_⟩
    have hrev_trip : codingLanguage (fun m ↦ tripSubst (tripConjugate ρ (tripTwin b)).1
          (tripConjugate ρ (tripTwin b)).2.1 (tripConjugate ρ (tripTwin b)).2.2 (seq m)) =
        permLanguage ρ (revLanguage (codingLanguage (fun m ↦
          tripSubst b.1 b.2.1 b.2.2 (1 - seq m)))) := by
      rw [tripConjugate_apply, tripTwin_apply, ← permLanguage_codingLanguage_trip]
      dsimp only; rw [revLanguage_codingLanguage_trip b.1 b.2.1 b.2.2 (fun m ↦ 1 - seq m)]
      simp [hsub]
    rw [hrev_trip, mem_permLanguage_iff_exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases (degen_base_language_eq hb (fun m ↦ 1 - seq m) v.reverse).1 hv with
          hv1 | ⟨u', hu', hu'_eq⟩
      · have hv' := congrArg List.reverse hv1
        rw [List.reverse_reverse] at hv'; rw [hv']; exact Or.inl rfl
      · have hv' := congrArg List.reverse hu'_eq
        rw [List.reverse_reverse, ← List.map_reverse] at hv'
        exact Or.inr ⟨u'.reverse, by rwa [hu_lang, mem_revLanguage_iff, List.reverse_reverse],
          by rw [hv', List.map_map]; rfl⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨[1], (degen_base_language_eq hb (fun m ↦ 1 - seq m) _).2 (Or.inl rfl), rfl⟩
      · refine ⟨(v.reverse.map embed02).reverse, ?_, by simp [List.map_reverse, List.map_map]⟩
        rw [mem_revLanguage_iff, List.reverse_reverse]
        exact (degen_base_language_eq hb (fun m ↦ 1 - seq m) _).2
          (Or.inr ⟨v.reverse, by rwa [← mem_revLanguage_iff, ← hu_lang], rfl⟩)

/-- Exact factor complexity for all 24 degenerate TRIP triples (`L2066`–`L2067`): `p_L(1) = 3`
and `p_L(n) = n + 1` for all `n ≠ 1`. -/
theorem factorComplexity_degenerate_eq {t : TripTriple} (ht : t ∈ degenerateEquivTriples)
    {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x)
    {seq : ℕ → Fin 2} (hseq : IsFareySeq t.1 t.2.1 t.2.2 x seq) (n : ℕ) :
    factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n =
      if n = 1 then 3 else n + 1 := by
  obtain ⟨c, f, u, hc, _, hu_comp, hlang⟩ := degenerate_eq_singleton_union_sturmian ht htri hx hseq
  set L := codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))
  have himg : ∀ k : ℕ, (·.map ⇑f) '' languageOfLength (wordLanguage u) k =
      languageOfLength L k \ {[c]} := fun k ↦ by
    ext w
    simp only [Set.mem_image, mem_languageOfLength_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      hlang]
    constructor
    · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩; refine ⟨⟨Or.inr ⟨v, hv, rfl⟩, by simp⟩, fun hwc ↦ ?_⟩
      cases v with | nil => simp at hwc | cons a _ =>
        simp only [List.map_cons, List.cons.injEq] at hwc; exact hc ⟨a, hwc.1⟩
    · rintro ⟨⟨rfl | ⟨v, hv, rfl⟩, hlen⟩, hne⟩
      · exact absurd rfl hne
      · exact ⟨v, ⟨hv, by simpa using hlen⟩, rfl⟩
  have hcard_img : ∀ k : ℕ, (languageOfLength L k \ {[c]}).ncard = k + 1 := fun k ↦ by
    rw [← himg k, Set.ncard_image_of_injective _ (List.map_injective_iff.2 f.injective),
      ← factorComplexity_def, ← wordComplexity_eq_factorComplexity, hu_comp k]
  rw [factorComplexity_def]; by_cases hn1 : n = 1
  · subst hn1; simp only [↓reduceIte]
    have hcmem : [c] ∈ languageOfLength L 1 := ⟨(hlang [c]).2 (Or.inl rfl), rfl⟩
    have hunion : languageOfLength L 1 = insert [c] (languageOfLength L 1 \ {[c]}) := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ if hw : w = [c] then Or.inl hw else Or.inr ⟨h, hw⟩,
        fun h ↦ h.elim (· ▸ hcmem) (·.1)⟩
    rw [hunion, Set.ncard_insert_of_notMem (by simp)
      (by rw [← himg 1]; exact (languageOfLength_finite (wordLanguage u) 1).image _), hcard_img 1]
  · simp only [hn1, ↓reduceIte]
    have heq : languageOfLength L n = languageOfLength L n \ {[c]} := by
      ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hw ↦ ⟨hw, fun hwc ↦
        hn1 (by have := hw.2; rw [hwc] at this; exact this.symm)⟩, (·.1)⟩
    rw [heq, hcard_img n]

end DegenerateClass

end Papers.arxiv_2410_02032
