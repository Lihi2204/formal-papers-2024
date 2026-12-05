module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2403_03732.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Papers.arxiv_2403_03732.QuadraticAlgDep

/-!
# Niceness Criteria for Ternary Quadratic Polynomials

Niceness criteria for homogeneous ternary quadratic forms and general ternary quadratic
polynomials over fields with `(2 : F) ≠ 0` and finite fields of odd cardinality, from Nuno Arala
and Sam Chow, *Expansion properties of polynomials over finite fields* (`arXiv:2403.03732v1`),
proved under standard Lean axioms.

## Main declarations & source correspondence

* Diagonal forms & odd-card helper (`main.tex`, lines 625–659): `IsDiagonalQuadForm`,
  `isDiagonalQuadForm_def`, `isDiagonalQuadForm_iff_coeff_mixed_eq_zero`,
  `two_ne_zero_of_odd_card`.
* Homogeneous ternary quadratics (`main.tex`, lines 625–659): `isNice_iff_of_isHomogeneous_two`,
  `isNice_iff_of_isHomogeneous_two_odd_card`.
* General ternary quadratics (`main.tex`, lines 393–396, 673–698):
  `isNice_iff_of_totalDegree_eq_two`, `isNice_iff_of_totalDegree_eq_two_odd_card`,
  `isNice_iff_forall_univariate_sum_comp_ne`, `isNice_iff_forall_univariate_sum_comp_ne_odd_card`.
* Benchmark witnesses over `ZMod 5`: `isNice_X_zero_mul_X_one_add_X_two_sq_zmod5`,
  `not_isNice_sum_sq_zmod5`, `not_isNice_sum_X_sq_zmod5`.

-/

public section

namespace Papers.arxiv_2403_03732

open MvPolynomial

/-! ### Ternary quadratic monomials and diagonal quadratic forms -/

private lemma fin3_sum_le_two_cases (d : Fin 3 →₀ ℕ) (hd : (d.sum fun _ e ↦ e) ≤ 2) :
    d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1 ∨
      d = Finsupp.single 0 2 ∨ d = Finsupp.single 1 2 ∨ d = Finsupp.single 2 2 ∨
      d = Finsupp.single 1 1 + Finsupp.single 2 1 ∨ d = Finsupp.single 0 1 + Finsupp.single 2 1 ∨
      d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [Finsupp.sum_fintype (h := fun _ ↦ rfl), Fin.sum_univ_three] at hd
  have h0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
  have h1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
  have h2 : d 2 = 0 ∨ d 2 = 1 ∨ d 2 = 2 := by omega
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> try omega
  all_goals simp [Finsupp.ext_iff, Fin.forall_fin_succ, h0, h1, h2]

private noncomputable def ternaryQuad {F : Type*} [CommSemiring F]
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ : F) : MvPolynomial (Fin 3) F :=
  C a₁ * X 0 ^ 2 + C a₂ * X 1 ^ 2 + C a₃ * X 2 ^ 2 + C b₁ * X 1 * X 2 +
    C b₂ * X 0 * X 2 + C b₃ * X 0 * X 1 + C c₁ * X 0 + C c₂ * X 1 + C c₃ * X 2 + C c₀

private lemma C_mul_ternaryQuad {F : Type*} [CommSemiring F]
    (u a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ : F) :
    C u * ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ = ternaryQuad (u * a₁) (u * a₂) (u * a₃)
      (u * b₁) (u * b₂) (u * b₃) (u * c₁) (u * c₂) (u * c₃) (u * c₀) := by
  simp only [ternaryQuad, map_mul]; ring

private lemma ternaryQuad_eq_monomials {F : Type*} [CommSemiring F]
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ : F) :
    ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ =
      monomial (Finsupp.single 0 2) a₁ + monomial (Finsupp.single 1 2) a₂ +
      monomial (Finsupp.single 2 2) a₃ + monomial (Finsupp.single 1 1 + Finsupp.single 2 1) b₁ +
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) b₂ +
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) b₃ + monomial (Finsupp.single 0 1) c₁ +
      monomial (Finsupp.single 1 1) c₂ + monomial (Finsupp.single 2 1) c₃ + monomial 0 c₀ := by
  dsimp only [ternaryQuad]
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
    C_mul_X_eq_monomial (s := 1) (a := b₁), C_mul_X_eq_monomial (s := 0) (a := b₂),
    C_mul_X_eq_monomial (s := 0) (a := b₃), C_mul_X_eq_monomial (s := 0) (a := c₁),
    C_mul_X_eq_monomial (s := 1) (a := c₂), C_mul_X_eq_monomial (s := 2) (a := c₃),
    ← pow_one (X 2), ← monomial_add_single, ← monomial_add_single, ← pow_one (X 1),
    ← monomial_add_single, C_eq_smul_one, one_def, smul_monomial, smul_eq_mul, mul_one]

private lemma coeff_ternaryQuad {F : Type*} [CommSemiring F]
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ : F) :
    let Q := ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀
    Q.coeff (Finsupp.single 0 2) = a₁ ∧ Q.coeff (Finsupp.single 1 2) = a₂ ∧
    Q.coeff (Finsupp.single 2 2) = a₃ ∧ Q.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = b₁ ∧
    Q.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = b₂ ∧
    Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = b₃ ∧ Q.coeff (Finsupp.single 0 1) = c₁ ∧
    Q.coeff (Finsupp.single 1 1) = c₂ ∧ Q.coeff (Finsupp.single 2 1) = c₃ ∧ Q.coeff 0 = c₀ := by
  dsimp only; rw [ternaryQuad_eq_monomials]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]

private lemma totalDegree_ternaryQuad_le {F : Type*} [CommSemiring F]
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ : F) :
    (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀).totalDegree ≤ 2 := by
  rw [ternaryQuad_eq_monomials]
  have hm (d : Fin 3 →₀ ℕ) (r : F) (hd : (d.sum fun _ e ↦ e) ≤ 2) :
      (monomial d r).totalDegree ≤ 2 := Finset.sup_le fun u hu ↦
    (show u = d by by_contra h; exact mem_support_iff.mp hu (by simp [Ne.symm h])) ▸ hd
  have st {p q : MvPolynomial (Fin 3) F} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
      (p + q).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le hp hq)
  refine st (st (st (st (st (st (st (st (st ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals
    refine hm _ _ ?_; rw [Finsupp.sum_fintype (h := fun _ ↦ rfl), Fin.sum_univ_three]; simp

private lemma eq_ternaryQuad_of_totalDegree_le_two {F : Type*} [CommSemiring F]
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree ≤ 2) :
    Q = ternaryQuad (Q.coeff (Finsupp.single 0 2)) (Q.coeff (Finsupp.single 1 2))
      (Q.coeff (Finsupp.single 2 2)) (Q.coeff (Finsupp.single 1 1 + Finsupp.single 2 1))
      (Q.coeff (Finsupp.single 0 1 + Finsupp.single 2 1))
      (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (Q.coeff (Finsupp.single 0 1))
      (Q.coeff (Finsupp.single 1 1)) (Q.coeff (Finsupp.single 2 1)) (Q.coeff 0) := by
  ext d; by_cases hsup : (d.sum fun _ e ↦ e) ≤ 2
  · rw [ternaryQuad_eq_monomials]; rcases fin3_sum_le_two_cases d hsup with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
  · have : (d.sum fun _ e ↦ e) = ∑ i ∈ d.support, d i := rfl
    rw [coeff_eq_zero_of_totalDegree_lt (by omega), coeff_eq_zero_of_totalDegree_lt
      ((totalDegree_ternaryQuad_le _ _ _ _ _ _ _ _ _ _).trans_lt (by omega))]

private lemma eq_linear_of_totalDegree_le_one {F : Type*} [CommSemiring F]
    {T : MvPolynomial (Fin 3) F} (hT : T.totalDegree ≤ 1) :
    T = C (T.coeff (Finsupp.single 0 1)) * X 0 + C (T.coeff (Finsupp.single 1 1)) * X 1 +
      C (T.coeff (Finsupp.single 2 1)) * X 2 + C (T.coeff 0) := by
  have hk (d : Fin 3 →₀ ℕ) (hd : d 0 + d 1 + d 2 = 2) : T.coeff d = 0 := by
    have hs : (d.sum fun _ e ↦ e) = d 0 + d 1 + d 2 := by
      rw [Finsupp.sum_fintype (h := fun _ ↦ rfl), Fin.sum_univ_three]
    exact coeff_eq_zero_of_totalDegree_lt (by change _ < d.sum fun _ e ↦ e; omega)
  have hT_eq := eq_ternaryQuad_of_totalDegree_le_two (Q := T) (by omega)
  rw [hk (Finsupp.single 0 2) (by simp), hk (Finsupp.single 1 2) (by simp),
    hk (Finsupp.single 2 2) (by simp), hk (Finsupp.single 1 1 + Finsupp.single 2 1) (by simp),
    hk (Finsupp.single 0 1 + Finsupp.single 2 1) (by simp),
    hk (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp)] at hT_eq
  simpa [ternaryQuad] using hT_eq

private lemma split_last_of_totalDegree_le_one {F : Type*} [CommRing F]
    {T : MvPolynomial (Fin 3) F} (hT : T.totalDegree ≤ 1) :
    T = C (T.coeff (Finsupp.single 2 1)) * X 2 +
      rename Fin.castSucc (C (T.coeff (Finsupp.single 0 1)) * X 0 +
        C (T.coeff (Finsupp.single 1 1)) * X 1 + C (T.coeff 0)) := by
  have hc0 : (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 := rfl
  have hc1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
  conv_lhs => rw [eq_linear_of_totalDegree_le_one hT]
  simp only [map_add, map_mul, rename_C, rename_X, hc0, hc1]; ring

private lemma eq_ternaryQuad_of_isHomogeneous_two {F : Type*} [CommSemiring F]
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.IsHomogeneous 2) :
    Q = ternaryQuad (Q.coeff (Finsupp.single 0 2)) (Q.coeff (Finsupp.single 1 2))
      (Q.coeff (Finsupp.single 2 2)) (Q.coeff (Finsupp.single 1 1 + Finsupp.single 2 1))
      (Q.coeff (Finsupp.single 0 1 + Finsupp.single 2 1))
      (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) 0 0 0 0 := by
  simpa [hQ.coeff_eq_zero (d := Finsupp.single 0 1) (by simp),
    hQ.coeff_eq_zero (d := Finsupp.single 1 1) (by simp),
    hQ.coeff_eq_zero (d := Finsupp.single 2 1) (by simp), hQ.coeff_eq_zero (d := 0) (by simp)]
    using eq_ternaryQuad_of_totalDegree_le_two hQ.totalDegree_le

/-- A ternary polynomial $Q \in F[x_0, x_1, x_2]$ is a **diagonal quadratic form** if
$Q = a x_0^2 + b x_1^2 + c x_2^2$ for some scalars $a, b, c \in F$. -/
def IsDiagonalQuadForm {F : Type*} [CommSemiring F] (Q : MvPolynomial (Fin 3) F) : Prop :=
  ∃ a b c : F, Q = C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2

/-- Unfolding `IsDiagonalQuadForm`. -/
theorem isDiagonalQuadForm_def {F : Type*} [CommSemiring F] (Q : MvPolynomial (Fin 3) F) :
    IsDiagonalQuadForm Q ↔
      ∃ a b c : F, Q = C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2 := by rfl

/-- A homogeneous ternary quadratic form is diagonal if and only if all three mixed quadratic
monomials $x_1 x_2, x_0 x_2, x_0 x_1$ have zero coefficient. -/
theorem isDiagonalQuadForm_iff_coeff_mixed_eq_zero {F : Type*} [CommSemiring F]
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.IsHomogeneous 2) :
    IsDiagonalQuadForm Q ↔ Q.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = 0 ∧
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = 0 ∧
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
  rw [isDiagonalQuadForm_def]
  refine ⟨fun ⟨a, b, c, h⟩ ↦ ?_, fun ⟨hd, he, hf⟩ ↦ ⟨Q.coeff (Finsupp.single 0 2),
    Q.coeff (Finsupp.single 1 2), Q.coeff (Finsupp.single 2 2), ?_⟩⟩
  · subst h; have hc := coeff_ternaryQuad a b c 0 0 0 0 0 0 0
    rw [show C a * X (0 : Fin 3) ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2 =
      ternaryQuad a b c 0 0 0 0 0 0 0 by simp [ternaryQuad]]
    exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  · have hQ_eq := eq_ternaryQuad_of_isHomogeneous_two hQ
    rw [hd, he, hf] at hQ_eq; simpa [ternaryQuad] using hQ_eq

/-- In any finite field of odd cardinality, `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2; obtain ⟨k, hk⟩ := hq
  have h0 : (Fintype.card F : F) = 0 := Nat.cast_card_eq_zero F
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul, zero_add] at h0
  exact one_ne_zero h0

/-! ### Cyclic permutations and three-choice characterization of `IsNice` -/

private def cycPerm : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
private lemma cycPerm_zero : cycPerm 0 = 2 := rfl
private lemma cycPerm_one : cycPerm 1 = 0 := rfl
private lemma cycPerm_two : cycPerm 2 = 1 := rfl

private def HasNiceLastExpansion {F : Type*} [CommRing F] (R : MvPolynomial (Fin 3) F) : Prop :=
  ∃ (a : F) (P₁ P₂ : MvPolynomial (Fin 2) F),
    R = C a * X 2 ^ 2 + rename Fin.castSucc P₁ * X 2 + rename Fin.castSucc P₂ ∧
      AlgebraicIndependent F ![P₁, P₂]

private lemma last_two_sum_eq {F : Type*} [CommRing F] (b : F) (U₁ U₂ : MvPolynomial (Fin 2) F) :
    C b * X (2 : Fin 3) ^ 2 + rename Fin.castSucc U₁ * X 2 + rename Fin.castSucc U₂ =
      C b * X (Fin.last 2) ^ 2 +
        ∑ k : Fin 2, rename Fin.castSucc (![U₁, U₂] k) * X (Fin.last 2) ^ (2 - 1 - k.1) := by
  rw [Fin.sum_univ_two]
  change C b * X 2 ^ 2 + rename Fin.castSucc U₁ * X 2 + rename Fin.castSucc U₂ =
    C b * X 2 ^ 2 + (rename Fin.castSucc U₁ * X 2 ^ 1 + rename Fin.castSucc U₂ * X 2 ^ 0)
  ring

private lemma last_quad_unique {F : Type*} [CommRing F] {a a' : F}
    {P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin 2) F}
    (h : C a * X (2 : Fin 3) ^ 2 + rename Fin.castSucc P₁ * X 2 + rename Fin.castSucc P₂ =
      C a' * X 2 ^ 2 + rename Fin.castSucc Q₁ * X 2 + rename Fin.castSucc Q₂) :
    a = a' ∧ P₁ = Q₁ ∧ P₂ = Q₂ := by
  obtain ⟨ha, hc⟩ := last_expansion_unique ((last_two_sum_eq a P₁ P₂).symm.trans
    (h.trans (last_two_sum_eq a' Q₁ Q₂)))
  exact ⟨ha, congr_fun hc 0, congr_fun hc 1⟩

private lemma hasNiceLastExpansion_iff_of_eq {F : Type*} [CommRing F]
    {R : MvPolynomial (Fin 3) F} {a : F} {P₁ P₂ : MvPolynomial (Fin 2) F}
    (hR : R = C a * X 2 ^ 2 + rename Fin.castSucc P₁ * X 2 + rename Fin.castSucc P₂) :
    HasNiceLastExpansion R ↔ AlgebraicIndependent F ![P₁, P₂] := by
  refine ⟨fun ⟨a', Q₁, Q₂, hR', hind⟩ ↦ ?_, fun hind ↦ ⟨a, P₁, P₂, hR, hind⟩⟩
  obtain ⟨_, rfl, rfl⟩ := last_quad_unique (hR'.symm.trans hR); exact hind

private lemma hasNiceLastExpansion_swap01 {F : Type*} [CommRing F]
    {S : MvPolynomial (Fin 3) F} (hS : HasNiceLastExpansion S) :
    HasNiceLastExpansion (rename (Equiv.swap (0 : Fin 3) 1) S) := by
  obtain ⟨a, P₁, P₂, rfl, hind⟩ := hS
  have hfn : (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) ∘ Fin.castSucc =
      Fin.castSucc ∘ Equiv.swap (0 : Fin 2) 1 := by ext i; fin_cases i <;> rfl
  have hv : (![rename (Equiv.swap (0 : Fin 2) 1) P₁, rename (Equiv.swap (0 : Fin 2) 1) P₂] :
      Fin 2 → _) = fun k ↦ rename (Equiv.swap (0 : Fin 2) 1) (![P₁, P₂] k) := by
    ext k; fin_cases k <;> rfl
  refine ⟨a, _, _, ?_, hv ▸ (algebraicIndependent_rename_iff_of_injective _
    (Equiv.swap (0 : Fin 2) 1).injective _).mpr hind⟩
  simp only [map_add, map_mul, map_pow, rename_C, rename_X, rename_rename, hfn]; rfl

private lemma isNice_iff_exists_hasNiceLastExpansion {F : Type*} [CommRing F]
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree = 2) :
    IsNice Q ↔ ∃ σ : Equiv.Perm (Fin 3), HasNiceLastExpansion (rename σ Q) := by
  have cast_sum (b : F) (c : Fin Q.totalDegree → MvPolynomial (Fin 2) F) :
      C b * X (2 : Fin 3) ^ Q.totalDegree +
        ∑ k : Fin Q.totalDegree, rename Fin.castSucc (c k) * X 2 ^ (Q.totalDegree - 1 - k.1) =
      C b * X (Fin.last 2) ^ 2 + ∑ k : Fin 2, rename Fin.castSucc ((c ∘ Fin.cast hQ.symm) k) *
        X (Fin.last 2) ^ (2 - 1 - k.1) := by
    congr 1; · rw [hQ]; rfl
    · rw [← Equiv.sum_comp (Fin.castOrderIso hQ.symm).toEquiv]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [hQ]; rfl
  rw [isNice_iff_forall_decomp]; constructor
  · rintro ⟨_, _, σ, hforall⟩
    obtain ⟨⟨a, coeff⟩, ⟨hdecomp, _⟩, _⟩ :=
      existsUnique_last_expansion (rename σ Q) ((totalDegree_rename_le σ Q).trans hQ.le)
    have hc : coeff = (![coeff 0, coeff 1] : Fin 2 → _) := by ext k; fin_cases k <;> rfl
    refine ⟨σ, a, coeff 0, coeff 1, (hc ▸ hdecomp).trans (last_two_sum_eq a _ _).symm, ?_⟩
    rw [← hc]; exact (algebraicIndependent_equiv (Fin.castOrderIso hQ).toEquiv).mp
      (hforall a (coeff ∘ Fin.cast hQ) (hdecomp.trans (cast_sum a (coeff ∘ Fin.cast hQ)).symm))
  · rintro ⟨σ, a, P₁, P₂, hdecomp, hind⟩
    refine ⟨by omega, by omega, σ, fun a' coeff' hdecomp' ↦ ?_⟩
    have heq := (last_expansion_unique ((hdecomp'.trans (cast_sum a' coeff')).symm.trans
      (hdecomp.trans (last_two_sum_eq a P₁ P₂)))).2
    exact (algebraicIndependent_equiv (Fin.castOrderIso hQ.symm).toEquiv).mp (heq ▸ hind)

private lemma rename_cycPerm_ternaryQuad {F : Type*} [CommSemiring F]
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ : F) :
    rename cycPerm (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀) =
      ternaryQuad a₂ a₃ a₁ b₂ b₃ b₁ c₂ c₃ c₁ c₀ := by
  simp only [ternaryQuad, map_add, map_mul, map_pow, rename_C, rename_X,
    cycPerm_zero, cycPerm_one, cycPerm_two]; ring

private noncomputable def quadPair {F : Type*} [CommRing F]
    (b₂ b₁ c₃ a₁ a₂ b₃ c₁ c₂ c₀ : F) : Fin 2 → MvPolynomial (Fin 2) F :=
  ![C b₂ * X 0 + C b₁ * X 1 + C c₃,
    C a₁ * X 0 ^ 2 + C a₂ * X 1 ^ 2 + C b₃ * X 0 * X 1 + C c₁ * X 0 + C c₂ * X 1 + C c₀]

private lemma isNice_ternaryQuad_iff {F : Type*} [CommRing F]
    {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀ : F}
    (hQ : (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀).totalDegree = 2) :
    IsNice (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀) ↔
      AlgebraicIndependent F (quadPair b₂ b₁ c₃ a₁ a₂ b₃ c₁ c₂ c₀) ∨
      AlgebraicIndependent F (quadPair b₃ b₂ c₁ a₂ a₃ b₁ c₂ c₃ c₀) ∨
      AlgebraicIndependent F (quadPair b₁ b₃ c₂ a₃ a₁ b₂ c₃ c₁ c₀) := by
  have last_iff (u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ w₀ : F) :
      HasNiceLastExpansion (ternaryQuad u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ w₀) ↔
        AlgebraicIndependent F (quadPair v₂ v₁ w₃ u₁ u₂ v₃ w₁ w₂ w₀) :=
    hasNiceLastExpansion_iff_of_eq (a := u₃) (by
      have hc0 : (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 := rfl
      have hc1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
      simp only [ternaryQuad, map_add, map_mul, map_pow, rename_C, rename_X, hc0, hc1]; ring)
  have h1 := rename_cycPerm_ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀
  have h2 : rename (cycPerm.trans cycPerm) (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ c₀) =
      ternaryQuad a₃ a₁ a₂ b₃ b₁ b₂ c₃ c₁ c₂ c₀ := by
    rw [Equiv.coe_trans, ← rename_rename, h1, rename_cycPerm_ternaryQuad]
  rw [isNice_iff_exists_hasNiceLastExpansion hQ, ← last_iff a₁ a₂ a₃, ← last_iff a₂ a₃ a₁,
    ← last_iff a₃ a₁ a₂, ← h1, ← h2]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, ?_⟩
  · have h6 : (σ = 1 ∨ σ = cycPerm ∨ σ = cycPerm.trans cycPerm) ∨
        (σ.trans (Equiv.swap 0 1) = 1 ∨ σ.trans (Equiv.swap 0 1) = cycPerm ∨
          σ.trans (Equiv.swap 0 1) = cycPerm.trans cycPerm) := by fin_cases σ <;> decide
    obtain ⟨π, hπ, rfl | rfl | rfl⟩ : ∃ π : Equiv.Perm (Fin 3),
        HasNiceLastExpansion (rename π _) ∧ (π = 1 ∨ π = cycPerm ∨ π = cycPerm.trans cycPerm) :=
      h6.elim (⟨σ, hσ, ·⟩) fun h ↦ ⟨_, by
        rw [Equiv.coe_trans, ← rename_rename]; exact hasNiceLastExpansion_swap01 hσ, h⟩
    · exact Or.inl (by simpa [Equiv.Perm.coe_one, rename_id] using hπ)
    · exact Or.inr (Or.inl hπ)
    · exact Or.inr (Or.inr hπ)
  · rintro (h0 | h1 | h2)
    · exact ⟨1, by simpa [Equiv.Perm.coe_one, rename_id] using h0⟩
    · exact ⟨cycPerm, h1⟩
    · exact ⟨cycPerm.trans cycPerm, h2⟩

/-! ### Shared variable-dependence and mixed-coefficient lemmas -/

private lemma not_algebraicIndependent_const_left {F : Type*} [CommRing F] [Nontrivial F]
    (c : F) (P : MvPolynomial (Fin 2) F) :
    ¬ AlgebraicIndependent F ![(C c : MvPolynomial (Fin 2) F), P] := by
  rw [algebraicIndependent_iff]; push Not
  refine ⟨X 0 - C c, by simp, fun h ↦ ?_⟩
  have hc := congr_arg (·.coeff (Finsupp.single (0 : Fin 2) 1)) h
  simp [coeff_X, coeff_C, Finsupp.ext_iff, Fin.forall_fin_two] at hc

private lemma not_isNice_ternaryQuad_of_mixed_eq_zero {F : Type*} [CommRing F] [Nontrivial F]
    {a₁ a₂ a₃ c₁ c₂ c₃ c₀ : F}
    (hdeg : (ternaryQuad a₁ a₂ a₃ 0 0 0 c₁ c₂ c₃ c₀).totalDegree = 2) :
    ¬ IsNice (ternaryQuad a₁ a₂ a₃ 0 0 0 c₁ c₂ c₃ c₀) := by
  intro hNice; rcases (isNice_ternaryQuad_iff hdeg).mp hNice with h | h | h
  all_goals exact not_algebraicIndependent_const_left _ _ (by simpa [quadPair] using h)

private lemma not_algebraicIndependent_of_quad_rel {F : Type*} [CommRing F]
    {P₁ P₂ : MvPolynomial (Fin 2) F} {a b d c : F} (hab : a ≠ 0 ∨ b ≠ 0)
    (hrel : C a * P₂ + C b * P₁ ^ 2 + C d * P₁ + C c = 0) :
    ¬ AlgebraicIndependent F ![P₁, P₂] := by
  rw [algebraicIndependent_iff]; push Not
  refine ⟨C a * X 1 + C b * X 0 ^ 2 + C d * X 0 + C c,
    by simpa [aeval_X, aeval_C, algebraMap_eq] using hrel, fun h0 ↦ ?_⟩
  rcases hab with ha | hb
  · have hk := congr_arg (·.coeff (Finsupp.single (1 : Fin 2) 1)) h0
    exact ha (by simpa [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C,
      Finsupp.ext_iff, Fin.forall_fin_two] using hk)
  · have hk := congr_arg (·.coeff (Finsupp.single (0 : Fin 2) 2)) h0
    exact hb (by simpa [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C,
      Finsupp.ext_iff, Fin.forall_fin_two] using hk)

private lemma not_algebraicIndependent_single_var {F : Type*} [Field F]
    (i : Fin 2) (α β γ δ ε : F) :
    ¬ AlgebraicIndependent F
      ![(C α * X i + C β : MvPolynomial (Fin 2) F), C γ * X i ^ 2 + C δ * X i + C ε] := by
  by_cases hα : α = 0
  · subst hα; simpa using not_algebraicIndependent_const_left β _
  · refine not_algebraicIndependent_of_quad_rel
      (a := α ^ 2) (b := -γ) (d := 2 * γ * β - δ * α) (c := -(γ * β ^ 2) + δ * α * β - ε * α ^ 2)
      (Or.inl (pow_ne_zero 2 hα)) ?_
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

private lemma two_notMem_vars_ternaryQuad {F : Type*} [CommSemiring F] (a₁ a₂ b₃ c₁ c₂ c₀ : F) :
    (2 : Fin 3) ∉ (ternaryQuad a₁ a₂ 0 0 0 b₃ c₁ c₂ 0 c₀).vars := by
  classical
  rw [mem_vars_iff_mem_support]; rintro ⟨d, hd, hd2⟩
  have hle := (le_totalDegree hd).trans (totalDegree_ternaryQuad_le _ _ _ _ _ _ _ _ _ _)
  have hc := coeff_ternaryQuad a₁ a₂ (0 : F) 0 0 b₃ c₁ c₂ 0 c₀
  have hne := mem_support_iff.mp hd; have hd2_ne := Finsupp.mem_support_iff.mp hd2
  rcases fin3_sum_le_two_cases d hle with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma dependsOnAllVars_of_isNice_of_totalDegree_eq_two {F : Type*} [Field F]
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree = 2) (hNice : IsNice Q) :
    DependsOnAllVars Q := by
  classical
  rw [dependsOnAllVars_iff]; intro i; by_contra hi
  let e : Equiv.Perm (Fin 3) := Equiv.swap i 2; let R := rename e Q
  have hR_deg : R.totalDegree = 2 := (totalDegree_rename_equiv e Q).trans hQ
  have hR_nice : IsNice R := (isNice_rename_perm e Q).mpr hNice
  have vanish (d : Fin 3 →₀ ℕ) (hd2 : d 2 ≠ 0) : R.coeff d = 0 := by
    by_contra hne
    obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp (vars_rename e Q ((mem_vars_iff_mem_support 2).mpr
      ⟨d, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hd2⟩))
    exact hi (e.injective (hej.trans (Equiv.swap_apply_left i 2).symm) ▸ hj)
  have hR_eq := eq_ternaryQuad_of_totalDegree_le_two hR_deg.le
  rw [vanish (Finsupp.single 2 2) (by simp),
    vanish (Finsupp.single 1 1 + Finsupp.single 2 1) (by simp),
    vanish (Finsupp.single 0 1 + Finsupp.single 2 1) (by simp),
    vanish (Finsupp.single 2 1) (by simp)] at hR_eq
  rw [hR_eq] at hR_deg hR_nice
  rcases (isNice_ternaryQuad_iff hR_deg).mp hR_nice with h0 | h1 | h2
  · exact not_algebraicIndependent_const_left (0 : F) _ (by simpa [quadPair] using h0)
  · exact not_algebraicIndependent_single_var 0 _ _ _ _ _ (by simpa [quadPair] using h1)
  · exact not_algebraicIndependent_single_var 1 _ _ _ _ _ (by simpa [quadPair] using h2)

private lemma mixed_all_zero_or_all_ne_zero {F : Type*} [Field F]
    {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : F}
    (hdeg : (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0).totalDegree = 2)
    (hnotNice : ¬ IsNice (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0))
    (hdepVars : DependsOnAllVars (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0)) :
    (b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨ (b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0) := by
  let P (u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ : F) : Prop :=
    (ternaryQuad u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ 0).totalDegree = 2 ∧
    ¬ IsNice (ternaryQuad u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ 0) ∧
    DependsOnAllVars (ternaryQuad u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ 0)
  have kill {u₁ u₂ u₃ v₁ v₃ w₁ w₂ w₃ : F} (h : P u₁ u₂ u₃ v₁ 0 v₃ w₁ w₂ w₃) (hv₃ : v₃ ≠ 0) :
      False := by
    obtain ⟨hd, hn, hv⟩ := h
    have hnot1 : ¬ AlgebraicIndependent F
        ![(C v₃ * X 0 + C 0 * X 1 + C w₁ : MvPolynomial (Fin 2) F),
          C u₂ * X 0 ^ 2 + C u₃ * X 1 ^ 2 + C v₁ * X 0 * X 1 + C w₂ * X 0 + C w₃ * X 1] :=
      fun hi ↦ hn ((isNice_ternaryQuad_iff hd).mpr
        (Or.inr (Or.inl (by simpa [quadPair] using hi))))
    by_cases hv₁ : v₁ = 0
    · subst hv₁
      obtain ⟨_, _, _, hu₃, _, _, hw₃⟩ :=
        (not_algebraicIndependent_bivariate_quad_iff (Or.inl hv₃)).mp hnot1
      rw [sq, zero_mul, mul_zero] at hu₃; rw [mul_zero] at hw₃; subst hu₃; subst hw₃
      exact two_notMem_vars_ternaryQuad u₁ u₂ v₃ w₁ w₂ 0 (dependsOnAllVars_iff _ |>.mp hv 2)
    · exact hnot1 (by simpa using algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero' hv₃ hv₁)
  have cyc {u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ : F} (h : P u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃) :
      P u₂ u₃ u₁ v₂ v₃ v₁ w₂ w₃ w₁ := by
    obtain ⟨hd, hn, hv⟩ := h; dsimp only [P]; rw [← rename_cycPerm_ternaryQuad]
    exact ⟨(totalDegree_rename_equiv _ _).trans hd, (isNice_rename_perm _ _).not.mpr hn,
      (dependsOnAllVars_rename_equiv _ _).mpr hv⟩
  have h0 : P a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ := ⟨hdeg, hnotNice, hdepVars⟩
  have h1 := cyc h0; have h2 := cyc h1
  have s0 : b₃ ≠ 0 → b₂ ≠ 0 := fun h3 e ↦ kill (e ▸ h0) h3
  have s1 : b₁ ≠ 0 → b₃ ≠ 0 := fun h1' e ↦ kill (e ▸ h1) h1'
  have s2 : b₂ ≠ 0 → b₁ ≠ 0 := fun h2' e ↦ kill (e ▸ h2) h2'
  by_cases hb₁ : b₁ = 0
  · have hb₂ : b₂ = 0 := by by_contra h; exact s2 h hb₁
    exact Or.inl ⟨hb₁, hb₂, by by_contra h; exact s0 h hb₂⟩
  · exact Or.inr ⟨hb₁, s0 (s1 hb₁), s1 hb₁⟩

private lemma eq_sq_add_linear_of_mixed_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : F} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdeg : (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0).totalDegree = 2)
    (hnot : ¬ IsNice (ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0)) :
    let u := 2 * b₁ * b₂ * b₃
    let L : MvPolynomial (Fin 3) F := C (b₂ * b₃) * X 0 + C (b₁ * b₃) * X 1 + C (b₁ * b₂) * X 2
    ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0 =
      C u⁻¹ * L ^ 2 + C (2 * u⁻¹ * (b₁ * c₁)) * L := by
  intro u L; rw [isNice_ternaryQuad_iff hdeg] at hnot; push Not at hnot
  obtain ⟨hdep0, hdep1, hdep2⟩ := hnot
  have qeq {u₁ u₂ v₁ v₂ v₃ w₁ w₂ w₃ : F} (hv : v₂ ≠ 0)
      (h : ¬ AlgebraicIndependent F (quadPair v₂ v₁ w₃ u₁ u₂ v₃ w₁ w₂ 0)) := And.intro
    (quad_coeff_eq_of_not_algebraicIndependent (Or.inl hv) (by simpa [quadPair] using h))
    (linear_coeff_eq_of_not_algebraicIndependent (Or.inl hv) (by simpa [quadPair] using h))
  obtain ⟨heq3, hlin0⟩ := qeq hb₂ hdep0
  obtain ⟨heq1, hlin1⟩ := qeq hb₃ hdep1
  obtain ⟨heq2, _⟩ := qeq hb₁ hdep2
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hb₁) hb₂) hb₃
  have hua₁ : u * a₁ = (b₂ * b₃) ^ 2 :=
    mul_left_cancel₀ hb₁ (by dsimp [u]; linear_combination b₂ * b₃ * (heq2 + heq3 - heq1))
  have hua₂ : u * a₂ = (b₁ * b₃) ^ 2 :=
    mul_left_cancel₀ hb₂ (by dsimp [u]; linear_combination b₁ * b₃ * (heq1 + heq3 - heq2))
  have hua₃ : u * a₃ = (b₁ * b₂) ^ 2 :=
    mul_left_cancel₀ hb₃ (by dsimp [u]; linear_combination b₁ * b₂ * (heq1 + heq2 - heq3))
  have huc₂ : u * c₂ = 2 * (b₁ * c₁) * (b₁ * b₃) := by
    dsimp [u]; linear_combination 2 * b₁ * b₃ * hlin0
  have huc₃ : u * c₃ = 2 * (b₁ * c₁) * (b₁ * b₂) := by
    dsimp [u]; linear_combination 2 * b₁ * b₂ * (hlin1 + hlin0)
  have huQ : C u * ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0 = L ^ 2 + C (2 * (b₁ * c₁)) * L := by
    rw [C_mul_ternaryQuad, hua₁, hua₂, hua₃, huc₂, huc₃]; dsimp only [ternaryQuad, L, u]
    simp only [map_mul, map_pow, map_ofNat, mul_zero, map_zero, add_zero]; ring
  rw [show ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0 =
      C u⁻¹ * (C u * ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0) by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul], huQ]
  simp only [map_mul, map_ofNat]; ring

/-! ### Niceness criterion for homogeneous ternary quadratic forms -/

private lemma deg_and_eval_of_sq_eq_isHomogeneous_two {K : Type*} [Field K]
    {P R : MvPolynomial (Fin 3) K} (hP : P.IsHomogeneous 2) (hP0 : P ≠ 0) (hsq : P = R * R) :
    R.totalDegree ≤ 1 ∧ constantCoeff R = 0 := by
  have hR0 : R ≠ 0 := fun h0 ↦ hP0 (by simp [hsq, h0])
  have hmul : 2 = R.totalDegree + R.totalDegree := by
    rw [← hP.totalDegree hP0, hsq, totalDegree_mul_of_isDomain hR0 hR0]
  have hev : constantCoeff P = 0 := by rw [constantCoeff_eq]; exact hP.coeff_eq_zero (by simp)
  rw [hsq, map_mul] at hev; exact ⟨by omega, mul_self_eq_zero.mp hev⟩

private lemma not_isNice_of_isSquare_map {F : Type*} [Field F]
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.IsHomogeneous 2)
    (hsq : IsSquare (Q.map (algebraMap F (AlgebraicClosure F)))) : ¬ IsNice Q := by
  by_cases hQ0 : Q = 0
  · subst hQ0; exact not_isNice_zero
  intro hNice; let K := AlgebraicClosure F; let φ : F →+* K := algebraMap F K
  obtain ⟨σ, w, P₁, P₂, hdecomp, hind⟩ :=
    (isNice_iff_exists_hasNiceLastExpansion (hQ.totalDegree hQ0)).mp hNice
  obtain ⟨R, hR⟩ := hsq
  have hQK_ne : Q.map φ ≠ 0 := fun h0 ↦
    hQ0 (MvPolynomial.map_injective φ φ.injective (h0.trans (_root_.map_zero _).symm))
  obtain ⟨hR_deg, hR0⟩ := deg_and_eval_of_sq_eq_isHomogeneous_two (hQ.map φ) hQK_ne hR
  set S := rename σ R with hS_def; set ζ := S.coeff (Finsupp.single 2 1)
  let M : MvPolynomial (Fin 2) K :=
    C (S.coeff (Finsupp.single 0 1)) * X 0 + C (S.coeff (Finsupp.single 1 1)) * X 1
  have hS_deg : S.totalDegree ≤ 1 := (totalDegree_rename_le σ R).trans hR_deg
  have hS0 : S.coeff 0 = 0 := by rw [← constantCoeff_eq, ← eval_zero, hS_def, eval_rename]; simpa
  have hS_split : S = C ζ * X 2 + rename Fin.castSucc M := by
    simpa [M, ζ, hS0] using split_last_of_totalDegree_le_one hS_deg
  have hboth : C (φ w) * X (2 : Fin 3) ^ 2 + rename Fin.castSucc (P₁.map φ) * X 2 +
        rename Fin.castSucc (P₂.map φ) = C (ζ ^ 2) * X 2 ^ 2 +
        rename Fin.castSucc (C (2 * ζ) * M) * X 2 + rename Fin.castSucc (M ^ 2) := by
    calc _ = (rename σ Q).map φ := by
          rw [hdecomp]
          simp [_root_.map_add, _root_.map_mul, _root_.map_pow, map_C, map_X, map_rename]
      _ = _ := by
          rw [map_rename, hR, _root_.map_mul, ← hS_def, hS_split]
          simp only [map_mul, map_pow, map_ofNat, rename_C]; ring
  obtain ⟨hw, hP1, hP2⟩ := last_quad_unique hboth
  refine not_algebraicIndependent_of_quad_rel (a := -(4 * w)) (b := 1) (d := 0) (c := 0)
    (Or.inr one_ne_zero) ?_ hind
  apply MvPolynomial.map_injective φ φ.injective
  simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, _root_.map_zero, map_C,
    map_neg, map_one, map_ofNat, hw, hP1, hP2]; ring

/-- **Niceness criterion for homogeneous ternary quadratic forms**: over any field `F` with
`(2 : F) ≠ 0`, a homogeneous ternary quadratic form `Q : MvPolynomial (Fin 3) F` is nice iff `Q`
is non-diagonal, depends on all three variables, and is not a square over `AlgebraicClosure F`. -/
theorem isNice_iff_of_isHomogeneous_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.IsHomogeneous 2) :
    IsNice Q ↔ ¬ IsDiagonalQuadForm Q ∧ DependsOnAllVars Q ∧
      ¬ IsSquare (Q.map (algebraMap F (AlgebraicClosure F))) := by
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [not_isNice_zero, show IsDiagonalQuadForm (0 : MvPolynomial (Fin 3) F) from
      ⟨0, 0, 0, by simp⟩]
  have hQ_deg : Q.totalDegree = 2 := hQ.totalDegree hQ0
  constructor
  · refine fun hNice ↦ ⟨?_, dependsOnAllVars_of_isNice_of_totalDegree_eq_two hQ_deg hNice,
      fun hsq ↦ not_isNice_of_isSquare_map hQ hsq hNice⟩
    rintro ⟨a, b, c, rfl⟩
    have htr : C a * X (0 : Fin 3) ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2 =
        ternaryQuad a b c 0 0 0 0 0 0 0 := by simp [ternaryQuad]
    exact not_isNice_ternaryQuad_of_mixed_eq_zero (htr ▸ hQ_deg) (htr ▸ hNice)
  · rintro ⟨hNotDiag, hVars, hNotSq⟩; by_contra hNotNice
    obtain ⟨a, b, c, d, e, f, rfl⟩ : ∃ a b c d e f, Q = ternaryQuad a b c d e f 0 0 0 0 :=
      ⟨_, _, _, _, _, _, eq_ternaryQuad_of_isHomogeneous_two hQ⟩
    rcases mixed_all_zero_or_all_ne_zero hQ_deg hNotNice hVars with ⟨rfl, rfl, rfl⟩ | ⟨hd, he, hf⟩
    · exact hNotDiag ⟨a, b, c, by simp [ternaryQuad]⟩
    · have hsol := eq_sq_add_linear_of_mixed_ne_zero h2 hd he hf hQ_deg hNotNice
      dsimp only at hsol; rw [mul_zero, mul_zero, map_zero, zero_mul, add_zero] at hsol
      let φ := algebraMap F (AlgebraicClosure F)
      let L : MvPolynomial (Fin 3) F := C (e * f) * X 0 + C (d * f) * X 1 + C (d * e) * X 2
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (φ (2 * d * e * f)⁻¹) (by omega : 0 < 2)
      refine hNotSq ⟨C r * L.map φ, ?_⟩
      change (ternaryQuad a b c d e f 0 0 0 0).map φ = (C r * L.map φ) * (C r * L.map φ)
      rw [hsol, _root_.map_mul, _root_.map_pow, map_C, ← hr, C_pow, sq]; ring

/-- Specialization of `isNice_iff_of_isHomogeneous_two` to finite fields of odd cardinality. -/
theorem isNice_iff_of_isHomogeneous_two_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {Q : MvPolynomial (Fin 3) F} (hQ : Q.IsHomogeneous 2) :
    IsNice Q ↔ ¬ IsDiagonalQuadForm Q ∧ DependsOnAllVars Q ∧
      ¬ IsSquare (Q.map (algebraMap F (AlgebraicClosure F))) :=
  isNice_iff_of_isHomogeneous_two (two_ne_zero_of_odd_card hq) hQ

/-! ### Niceness criterion for general ternary quadratic polynomials -/

private lemma totalDegree_aeval_eq_mul {σ F : Type*} [Field F]
    {S : MvPolynomial σ F} (hS : 1 ≤ S.totalDegree) {g : Polynomial F} (hg : g ≠ 0) :
    (Polynomial.aeval S g).totalDegree = g.natDegree * S.totalDegree := by
  have hpow (hS0 : S ≠ 0) (m : ℕ) : (S ^ m).totalDegree = m * S.totalDegree := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero m hS0) hS0, ih, Nat.succ_mul]
  have hle_mul (p : Polynomial F) :
      (Polynomial.aeval S p).totalDegree ≤ p.natDegree * S.totalDegree := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine totalDegree_finsetSum_le fun k hk ↦ (totalDegree_mul _ _).trans ?_
    rw [algebraMap_eq, totalDegree_C, zero_add]
    exact (totalDegree_pow S k).trans
      (Nat.mul_le_mul_right S.totalDegree (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hS_ne : S ≠ 0 := fun h0 ↦ by simp [h0] at hS
  by_cases hd0 : g.natDegree = 0
  · conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    rw [Polynomial.aeval_C, algebraMap_eq, totalDegree_C, hd0, zero_mul]
  have hC_ne : (C g.leadingCoeff : MvPolynomial σ F) ≠ 0 := fun h0 ↦
    Polynomial.leadingCoeff_ne_zero.mpr hg (by simpa using congr_arg constantCoeff h0)
  have hlead : (C g.leadingCoeff * S ^ g.natDegree).totalDegree =
      g.natDegree * S.totalDegree := by
    rw [totalDegree_mul_of_isDomain hC_ne (pow_ne_zero _ hS_ne), totalDegree_C, zero_add,
      hpow hS_ne]
  have hdecomp : Polynomial.aeval S g =
      Polynomial.aeval S g.eraseLead + C g.leadingCoeff * S ^ g.natDegree := by
    conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  by_cases her : g.eraseLead = 0
  · rw [hdecomp, her, map_zero, zero_add, hlead]
  · have hlt := g.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right her
    rw [hdecomp, totalDegree_add_eq_right_of_totalDegree_lt
      (hlead ▸ (hle_mul _).trans_lt (Nat.mul_lt_mul_of_pos_right hlt hS)), hlead]

private lemma not_isNice_of_isUnivariateSumComp {F : Type*} [Field F]
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree = 2) (hComp : IsUnivariateSumComp Q) :
    ¬ IsNice Q := by
  intro hNice; obtain ⟨g, f, hQ_eq⟩ := isUnivariateSumComp_def Q |>.mp hComp
  set S : MvPolynomial (Fin 3) F := ∑ i : Fin 3, Polynomial.aeval (X i) (f i)
  have hg_ne : g ≠ 0 := by rintro rfl; simp [hQ_eq] at hQ
  have hS_pos : 1 ≤ S.totalDegree := by
    by_contra hlt
    have hS0 : S = C (S.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hQ_C : Q = C (Polynomial.aeval (S.coeff 0) g) := by
      conv_lhs => rw [hQ_eq, hS0]
      rw [← algebraMap_eq, Polynomial.aeval_algebraMap_apply, algebraMap_eq]
    rw [hQ_C, totalDegree_C] at hQ; omega
  have hmul : g.natDegree * S.totalDegree = 2 := by
    rw [← totalDegree_aeval_eq_mul hS_pos hg_ne, ← hQ_eq, hQ]
  have hg_le2 : g.natDegree ≤ 2 := (Nat.le_mul_of_pos_right _ hS_pos).trans hmul.le
  by_cases hg1 : g.natDegree ≤ 1
  · have hQ_sum : Q = C (g.coeff 1) * S + C (g.coeff 0) := by
      rw [hQ_eq]; conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hg1]
      simp [Polynomial.aeval_C, algebraMap_eq]
    have hmix {j k : Fin 3} (hjk : j ≠ k) :
        Q.coeff (Finsupp.single j 1 + Finsupp.single k 1) = 0 := by
      have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 + Finsupp.single k 1 := fun h ↦ by
        simpa [hjk] using Finsupp.ext_iff.mp h j
      rw [hQ_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_right h0,
        add_zero, coeff_C_mul, MvPolynomial.coeff_sum, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : Finsupp.single i m ≠ Finsupp.single j 1 + Finsupp.single k 1 := fun heq ↦ by
        by_cases hij : j = i
        · simpa [Ne.symm hjk, Ne.symm (hij ▸ hjk)] using Finsupp.ext_iff.mp heq.symm k
        · simpa [hjk, hij] using Finsupp.ext_iff.mp heq.symm j
      simp [algebraMap_eq, coeff_C_mul, coeff_X_pow, hne]
    have hQ_ter := eq_ternaryQuad_of_totalDegree_le_two hQ.le
    rw [hmix (by decide), hmix (by decide), hmix (by decide)] at hQ_ter
    exact not_isNice_ternaryQuad_of_mixed_eq_zero (hQ_ter ▸ hQ) (hQ_ter ▸ hNice)
  · have hg2 : g.natDegree = 2 := by omega
    have hS1 : S.totalDegree = 1 := by rw [hg2] at hmul; omega
    obtain ⟨σ, hσ⟩ := (isNice_iff_exists_hasNiceLastExpansion hQ).mp hNice
    let α := g.coeff 2; let β := g.coeff 1; let γ := g.coeff 0
    have hg_quad : g = Polynomial.C α * Polynomial.X ^ 2 +
        Polynomial.C β * Polynomial.X + Polynomial.C γ := by
      conv_lhs => rw [Polynomial.as_sum_range' g 3 (by omega)]
      simp only [α, β, γ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one]; ring
    let T := rename σ S; set v₂ := T.coeff (Finsupp.single 2 1)
    let L : MvPolynomial (Fin 2) F := C (T.coeff (Finsupp.single 0 1)) * X 0 +
      C (T.coeff (Finsupp.single 1 1)) * X 1 + C (T.coeff 0)
    have hT_split : T = C v₂ * X 2 + rename Fin.castSucc L :=
      split_last_of_totalDegree_le_one ((totalDegree_rename_equiv σ S).trans hS1).le
    have hrenQ : rename σ Q = C (α * v₂ ^ 2) * X 2 ^ 2 +
        rename Fin.castSucc (C (2 * α * v₂) * L + C (β * v₂)) * X 2 +
        rename Fin.castSucc (C α * L ^ 2 + C β * L + C γ) := by
      rw [hQ_eq, ← Polynomial.aeval_algHom_apply (rename σ)]
      change Polynomial.aeval T g = _; rw [hg_quad, Polynomial.aeval_def]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.eval₂_X_pow, algebraMap_eq, hT_split, map_add, map_mul,
        map_pow, map_ofNat, rename_C]; ring
    refine not_algebraicIndependent_of_quad_rel
      (a := 4 * α * v₂ ^ 2) (b := -1) (d := 0) (c := -((4 * α * γ - β ^ 2) * v₂ ^ 2))
      (Or.inr (neg_ne_zero.mpr one_ne_zero)) ?_ ((hasNiceLastExpansion_iff_of_eq hrenQ).mp hσ)
    simp only [map_neg, map_one, map_sub, map_mul, map_pow, map_ofNat, map_zero]; ring

/-- **Niceness criterion for ternary quadratic polynomials**: over any field `F` with
`(2 : F) ≠ 0`, a polynomial `Q : MvPolynomial (Fin 3) F` of total degree `2` is nice iff `Q`
depends on all three variables and does not have univariate-sum-composition form
$g(h(x_0) + k(x_1) + \ell(x_2))$. -/
theorem isNice_iff_of_totalDegree_eq_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree = 2) :
    IsNice Q ↔ DependsOnAllVars Q ∧ ¬ IsUnivariateSumComp Q := by
  refine ⟨fun hNice ↦ ⟨dependsOnAllVars_of_isNice_of_totalDegree_eq_two hQ hNice,
    fun hComp ↦ not_isNice_of_isUnivariateSumComp hQ hComp hNice⟩, ?_⟩
  rintro ⟨hVars, hNotComp⟩
  let Q₀ : MvPolynomial (Fin 3) F := Q + C (-eval 0 Q)
  have hQ₀_deg : Q₀.totalDegree = 2 :=
    (totalDegree_add_C_of_one_le (by omega) (-eval 0 Q)).trans hQ
  have hQ₀_vars : DependsOnAllVars Q₀ := (dependsOnAllVars_add_C_iff Q (-eval 0 Q)).mpr hVars
  have hQ₀_notComp : ¬ IsUnivariateSumComp Q₀ := by rwa [isUnivariateSumComp_add_C_iff]
  suffices hQ₀_nice : IsNice Q₀ by rwa [isNice_add_C_iff] at hQ₀_nice
  by_contra hNotNice
  have hQ₀_c0 : Q₀.coeff 0 = 0 := by rw [← constantCoeff_eq, ← eval_zero]; simp [Q₀]
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, hQ₀_eq⟩ :
      ∃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃, Q₀ = ternaryQuad a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 0 :=
    ⟨_, _, _, _, _, _, _, _, _,
      by simpa [hQ₀_c0] using eq_ternaryQuad_of_totalDegree_le_two hQ₀_deg.le⟩
  rw [hQ₀_eq] at hQ₀_deg hQ₀_vars hQ₀_notComp hNotNice
  rcases mixed_all_zero_or_all_ne_zero hQ₀_deg hNotNice hQ₀_vars with
    ⟨rfl, rfl, rfl⟩ | ⟨hb₁, hb₂, hb₃⟩
  · refine hQ₀_notComp (isUnivariateSumComp_fin_three_iff _ |>.mpr
      ⟨Polynomial.X, Polynomial.C a₁ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X,
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C c₂ * Polynomial.X,
        Polynomial.C a₃ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X, ?_⟩)
    simp only [ternaryQuad, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_eq, map_zero, zero_mul, add_zero]; ring
  · have hsol := eq_sq_add_linear_of_mixed_ne_zero h2 hb₁ hb₂ hb₃ hQ₀_deg hNotNice
    dsimp only at hsol; let u : F := 2 * b₁ * b₂ * b₃
    refine hQ₀_notComp (isUnivariateSumComp_fin_three_iff _ |>.mpr
      ⟨Polynomial.C u⁻¹ * Polynomial.X ^ 2 + Polynomial.C (2 * u⁻¹ * (b₁ * c₁)) * Polynomial.X,
        Polynomial.C (b₂ * b₃) * Polynomial.X, Polynomial.C (b₁ * b₃) * Polynomial.X,
        Polynomial.C (b₁ * b₂) * Polynomial.X, ?_⟩)
    rw [hsol]; simp only [u, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_eq]

/-- Specialization of `isNice_iff_of_totalDegree_eq_two` to finite fields of odd cardinality. -/
theorem isNice_iff_of_totalDegree_eq_two_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree = 2) :
    IsNice Q ↔ DependsOnAllVars Q ∧ ¬ IsUnivariateSumComp Q :=
  isNice_iff_of_totalDegree_eq_two (two_ne_zero_of_odd_card hq) hQ

/-- Explicit four-univariate-polynomial form of `isNice_iff_of_totalDegree_eq_two`. -/
theorem isNice_iff_forall_univariate_sum_comp_ne {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree = 2) :
    IsNice Q ↔ DependsOnAllVars Q ∧ ¬ ∃ g h k ℓ : Polynomial F,
      Q = Polynomial.aeval
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) F) h +
          Polynomial.aeval (X 1 : MvPolynomial (Fin 3) F) k +
          Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F) ℓ) g := by
  rw [isNice_iff_of_totalDegree_eq_two h2 hQ, isUnivariateSumComp_fin_three_iff]

/-- Specialization of `isNice_iff_forall_univariate_sum_comp_ne` to odd-card finite fields. -/
theorem isNice_iff_forall_univariate_sum_comp_ne_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {Q : MvPolynomial (Fin 3) F} (hQ : Q.totalDegree = 2) :
    IsNice Q ↔ DependsOnAllVars Q ∧ ¬ ∃ g h k ℓ : Polynomial F,
      Q = Polynomial.aeval
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) F) h +
          Polynomial.aeval (X 1 : MvPolynomial (Fin 3) F) k +
          Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F) ℓ) g :=
  isNice_iff_forall_univariate_sum_comp_ne (two_ne_zero_of_odd_card hq) hQ

/-! ### Concrete positive and negative benchmark witnesses over `ZMod 5` -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma odd_card_zmod5 : Odd (Fintype.card (ZMod 5)) := by rw [ZMod.card 5]; exact ⟨2, rfl⟩

/-- Over `ZMod 5`, the non-diagonal non-degenerate quadratic form $x_0 x_1 + x_2^2$ is nice. -/
theorem isNice_X_zero_mul_X_one_add_X_two_sq_zmod5 :
    IsNice (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)) := by
  let Q : MvPolynomial (Fin 3) (ZMod 5) := X 0 * X 1 + X 2 ^ 2
  have hQ_ter : Q = ternaryQuad 0 0 1 0 0 1 0 0 0 0 := by simp [Q, ternaryQuad]; ring
  have hQ_hom : Q.IsHomogeneous 2 :=
    ((isHomogeneous_X (ZMod 5) 0).mul (isHomogeneous_X (ZMod 5) 1)).add (isHomogeneous_X_pow 2 2)
  have hc := coeff_ternaryQuad (0 : ZMod 5) 0 1 0 0 1 0 0 0 0
  have h01 : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 :=
    (hQ_ter ▸ hc.2.2.2.2.2.1).symm ▸ one_ne_zero
  have h22 : Q.coeff (Finsupp.single 2 2) ≠ 0 := (hQ_ter ▸ hc.2.2.1).symm ▸ one_ne_zero
  rw [isNice_iff_of_isHomogeneous_two_odd_card odd_card_zmod5 hQ_hom]
  refine ⟨fun hD ↦ h01 ((isDiagonalQuadForm_iff_coeff_mixed_eq_zero hQ_hom).mp hD).2.2, ?_, ?_⟩
  · classical
    rw [dependsOnAllVars_iff]; intro i; rw [mem_vars_iff_mem_support]
    fin_cases i <;> [exact ⟨_, mem_support_iff.mpr h01, by simp⟩;
      exact ⟨_, mem_support_iff.mpr h01, by simp⟩; exact ⟨_, mem_support_iff.mpr h22, by simp⟩]
  · rintro ⟨R, hR⟩
    let K := AlgebraicClosure (ZMod 5); let φ := algebraMap (ZMod 5) K
    have hQK_ne : Q.map φ ≠ 0 := fun h0 ↦ h22 (by
      rw [MvPolynomial.map_injective φ φ.injective (h0.trans (_root_.map_zero _).symm)]; simp)
    obtain ⟨hR_deg, hR0⟩ := deg_and_eval_of_sq_eq_isHomogeneous_two (hQ_hom.map φ) hQK_ne hR
    have hRc0 : R.coeff 0 = 0 := constantCoeff_eq R ▸ hR0
    obtain ⟨α, β, γ, hR_lin⟩ : ∃ α β γ : K, R = C α * X 0 + C β * X 1 + C γ * X 2 :=
      ⟨_, _, _, by simpa [hRc0] using eq_linear_of_totalDegree_le_one hR_deg⟩
    have hev (x : Fin 3 → K) : eval x (Q.map φ) = eval x (R * R) := by rw [hR]
    have h100 := hev ![1, 0, 0]; have h010 := hev ![0, 1, 0]; have h110 := hev ![1, 1, 0]
    simp only [Q, hR_lin, _root_.map_add, _root_.map_mul, _root_.map_pow, map_X, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h100 h010 h110
    have hα0 : α = 0 := mul_self_eq_zero.mp (by linear_combination -h100)
    have hβ0 : β = 0 := mul_self_eq_zero.mp (by linear_combination -h010)
    exact one_ne_zero (by rw [hα0, hβ0] at h110; linear_combination h110 : (1 : K) = 0)

/-- Over `ZMod 5`, the diagonal quadratic form $x_0^2 + x_1^2 + x_2^2$ is not nice. -/
theorem not_isNice_sum_sq_zmod5 :
    ¬ IsNice (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)) := by
  have hhom : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)).IsHomogeneous 2 :=
    ((isHomogeneous_X_pow (R := ZMod 5) 0 2).add (isHomogeneous_X_pow 1 2)).add
      (isHomogeneous_X_pow 2 2)
  rw [isNice_iff_of_isHomogeneous_two_odd_card odd_card_zmod5 hhom]
  exact fun ⟨hNotDiag, _, _⟩ ↦ hNotDiag ⟨1, 1, 1, by simp⟩

/-- Over `ZMod 5`, the rank-one quadratic form $(x_0 + x_1 + x_2)^2$ is not nice. -/
theorem not_isNice_sum_X_sq_zmod5 :
    ¬ IsNice ((X 0 + X 1 + X 2) ^ 2 : MvPolynomial (Fin 3) (ZMod 5)) := by
  have hlin : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) (ZMod 5)).IsHomogeneous 1 :=
    ((isHomogeneous_X (ZMod 5) 0).add (isHomogeneous_X (ZMod 5) 1)).add
      (isHomogeneous_X (ZMod 5) 2)
  rw [isNice_iff_of_isHomogeneous_two_odd_card odd_card_zmod5 (by simpa using hlin.pow 2)]
  exact fun ⟨_, _, hNotSq⟩ ↦ hNotSq ⟨(X 0 + X 1 + X 2 : MvPolynomial (Fin 3) (ZMod 5)).map
    (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))), by rw [_root_.map_pow, sq]⟩

end Papers.arxiv_2403_03732
