module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Algebraic Dependence of Bivariate Linear and Quadratic Polynomials

This module characterizes algebraic dependence over an arbitrary field `F` between a nonzero
linear (or affine-linear) bivariate polynomial and a bivariate polynomial of total degree at
most `2`.

## Main declarations

- `Papers.«arxiv-2403.03732».exists_eq_C_mul_sq_add_C_mul_of_not_algebraicIndependent`:
  if `L` is a nonzero homogeneous linear form in `MvPolynomial (Fin 2) F` and `Q` has total
  degree at most `2` with `eval 0 Q = 0`, then `¬ AlgebraicIndependent F ![L, Q]` implies
  `∃ a b : F, Q = C a * L ^ 2 + C b * L`.
- `Papers.«arxiv-2403.03732».not_algebraicIndependent_of_eq_C_mul_sq_add_C_mul`:
  for any `L` and scalars `a, b`, `![L, C a * L ^ 2 + C b * L]` is not algebraically independent
  over `F`.
- `Papers.«arxiv-2403.03732».not_algebraicIndependent_linearForm_iff`:
  equivalence characterizing algebraic dependence of `![L, Q]` for a nonzero linear form `L` and
  `Q` of total degree at most `2` vanishing at the origin.
- `Papers.«arxiv-2403.03732».exists_eq_C_mul_sq_add_C_mul_of_totalDegree_eq_two`:
  specialization to `Q.totalDegree = 2`.
- `Papers.«arxiv-2403.03732».not_algebraicIndependent_affineLinear_iff`:
  invariance of the criterion under adding a constant `C c₀` to the linear form `L`.
- `Papers.«arxiv-2403.03732».not_algebraicIndependent_linearForm_homogeneous_two_iff`:
  specialization to homogeneous quadratic forms `Q`, where `Q = C a * L ^ 2`.
- `Papers.«arxiv-2403.03732».not_algebraicIndependent_bivariate_quad_iff`:
  explicit coefficient criterion for algebraic dependence of `C α * X 0 + C β * X 1 + C c₁` and
  `C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1`.
- `Papers.«arxiv-2403.03732».quad_coeff_eq_of_not_algebraicIndependent`:
  the quadratic cross-relation `a₂ * β ^ 2 + a₃ * α ^ 2 = α * β * b₁` under algebraic dependence.
- `Papers.«arxiv-2403.03732».linear_coeff_eq_of_not_algebraicIndependent`:
  the linear cross-relation `α * c₃ = β * c₂` under algebraic dependence.
- `Papers.«arxiv-2403.03732».exists_quadPart_eq_C_mul_sq_of_not_algebraicIndependent`:
  proportionality of the homogeneous quadratic part to `(C α * X 0 + C β * X 1) ^ 2` under
  algebraic dependence.
- `Papers.«arxiv-2403.03732».algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero`:
  algebraic independence of `C f * X 0 + C c₁` and
  `C b * X 0 ^ 2 + C c * X 1 ^ 2 + C d * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1`
  when `f ≠ 0`, `c = 0`, and `d ≠ 0` (and
  `Papers.«arxiv-2403.03732».algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero'`
  without `c = 0`).

## Source correspondence

- Lemma (`\label{algdepcri}`):
  `Papers.«arxiv-2403.03732».exists_eq_C_mul_sq_add_C_mul_of_not_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».not_algebraicIndependent_linearForm_iff`,
  `Papers.«arxiv-2403.03732».exists_eq_C_mul_sq_add_C_mul_of_totalDegree_eq_two`.
- Proof steps for ternary quadratic niceness (`\label{homcase}`, `\label{nicequad}`):
  `Papers.«arxiv-2403.03732».not_algebraicIndependent_affineLinear_iff`,
  `Papers.«arxiv-2403.03732».not_algebraicIndependent_linearForm_homogeneous_two_iff`,
  `Papers.«arxiv-2403.03732».not_algebraicIndependent_bivariate_quad_iff`,
  `Papers.«arxiv-2403.03732».quad_coeff_eq_of_not_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».linear_coeff_eq_of_not_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».exists_quadPart_eq_C_mul_sq_of_not_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero`,
  `Papers.«arxiv-2403.03732».algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero'`.

-/

public section

namespace Papers.arxiv_2403_03732

open MvPolynomial

section Field

variable {F : Type*} [Field F]

/-! ### Helper lemmas on bivariate monomials and algebra automorphisms -/

private lemma fin2_degree_eq_one_iff (d : Fin 2 →₀ ℕ) :
    d.degree = 1 ↔ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
  have hd : d.degree = d 0 + d 1 := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro i; simp
  rw [hd]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
  · exact Or.inr (by ext i; fin_cases i <;> simp <;> omega)
  · exact Or.inl (by ext i; fin_cases i <;> simp <;> omega)

private lemma fin2_degree_le_two_cases (d : Fin 2 →₀ ℕ) (hd : (d.sum fun _ e ↦ e) ≤ 2) :
    d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 0 2 ∨
      d = Finsupp.single 0 1 + Finsupp.single 1 1 ∨ d = Finsupp.single 1 2 := by
  have hsum : (d.sum fun _ e ↦ e) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype (h := fun _ ↦ rfl), Fin.sum_univ_two]
  rw [hsum] at hd
  have hd0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
  have hd1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
  rcases hd0 with h0 | h0 | h0 <;> rcases hd1 with h1 | h1 | h1
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · omega
  · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · omega
  · omega

private lemma isHomogeneous_one_fin2_eq {L : MvPolynomial (Fin 2) F} (hL : L.IsHomogeneous 1) :
    L = C (L.coeff (Finsupp.single 0 1)) * X 0 + C (L.coeff (Finsupp.single 1 1)) * X 1 := by
  ext d
  by_cases hd0 : d = Finsupp.single 0 1
  · subst hd0
    simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_two]
  · by_cases hd1 : d = Finsupp.single 1 1
    · subst hd1
      simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_two]
    · have hdeg : d.degree ≠ 1 := by
        rw [ne_eq, fin2_degree_eq_one_iff]; push Not; exact ⟨hd0, hd1⟩
      rw [hL.coeff_eq_zero hdeg]
      simp [coeff_X, Ne.symm hd0, Ne.symm hd1]

private lemma coeff_bivariate_quad (a₂ a₃ b₁ c₂ c₃ : F) :
    let Q : MvPolynomial (Fin 2) F :=
      C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1
    Q.coeff (Finsupp.single 0 2) = a₂ ∧
    Q.coeff (Finsupp.single 1 2) = a₃ ∧
    Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = b₁ ∧
    Q.coeff (Finsupp.single 0 1) = c₂ ∧
    Q.coeff (Finsupp.single 1 1) = c₃ := by
  intro Q
  let s01 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let s11 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let s02 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let s12 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hQ : Q = monomial s02 a₂ + monomial s12 a₃ + monomial (s01 + s11) b₁ +
      monomial s01 c₂ + monomial s11 c₃ := by
    dsimp only [Q, s01, s11, s02, s12]
    rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      C_mul_X_eq_monomial (s := 0) (a := b₁), C_mul_X_eq_monomial (s := 0) (a := c₂),
      C_mul_X_eq_monomial (s := 1) (a := c₃), ← pow_one (X 1), ← monomial_add_single]
  change Q.coeff s02 = a₂ ∧ Q.coeff s12 = a₃ ∧ Q.coeff (s01 + s11) = b₁ ∧
    Q.coeff s01 = c₂ ∧ Q.coeff s11 = c₃
  rw [hQ]
  simp [s01, s11, s02, s12, Finsupp.ext_iff, Fin.forall_fin_two]

private lemma totalDegree_bivariate_quad_le (a₂ a₃ b₁ c₂ c₃ : F) :
    (C a₂ * X (0 : Fin 2) ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 +
      C c₂ * X 0 + C c₃ * X 1).totalDegree ≤ 2 := by
  have hm1 : (C a₂ * X (0 : Fin 2) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow])
  have hm2 : (C a₃ * X (1 : Fin 2) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow])
  have hm3 : (C b₁ * X (0 : Fin 2) * X 1).totalDegree ≤ 2 := by
    have h10 : (C b₁ * X (0 : Fin 2)).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    have h11 : (X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by rw [totalDegree_X]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add h10 h11)
  have hm4 : (C c₂ * X (0 : Fin 2)).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; omega)
  have hm5 : (C c₃ * X (1 : Fin 2)).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; omega)
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le hm1 hm2)) hm3)) hm4)) hm5)

private lemma totalDegree_le_two_eq_of_eval_zero {Q : MvPolynomial (Fin 2) F}
    (hQ : Q.totalDegree ≤ 2) (hQ0 : eval 0 Q = 0) :
    ∃ a₀ b₀ c₁ c₂ c₃ : F,
      Q = C a₀ * X 0 ^ 2 + C b₀ * X 0 + (C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2 + C c₃ * X 1) := by
  set a₀ : F := Q.coeff (Finsupp.single 0 2)
  set b₀ : F := Q.coeff (Finsupp.single 0 1)
  set c₁ : F := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c₂ : F := Q.coeff (Finsupp.single 1 2)
  set c₃ : F := Q.coeff (Finsupp.single 1 1)
  refine ⟨a₀, b₀, c₁, c₂, c₃, ?_⟩
  have h0 : Q.coeff 0 = 0 := by rwa [eval_zero, constantCoeff_eq] at hQ0
  let R0 : MvPolynomial (Fin 2) F :=
    C a₀ * X 0 ^ 2 + C c₂ * X 1 ^ 2 + C c₁ * X 0 * X 1 + C b₀ * X 0 + C c₃ * X 1
  suffices hQR : Q = R0 by
    exact hQR.trans (by dsimp only [R0]; ring)
  have hc := coeff_bivariate_quad a₀ c₂ c₁ b₀ c₃
  have hR0_0 : R0.coeff 0 = 0 := by
    have hr : eval 0 R0 = 0 := by simp [R0]
    rwa [eval_zero, constantCoeff_eq] at hr
  have hR0_deg : R0.totalDegree ≤ 2 := totalDegree_bivariate_quad_le a₀ c₂ c₁ b₀ c₃
  ext d
  by_cases hsup : (d.sum fun _ e ↦ e) ≤ 2
  · rcases fin2_degree_le_two_cases d hsup with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0, hR0_0]
    · exact hc.2.2.2.1.symm
    · exact hc.2.2.2.2.symm
    · exact hc.1.symm
    · exact hc.2.2.1.symm
    · exact hc.2.1.symm
  · have hsum_eq : (d.sum fun _ e ↦ e) = ∑ i ∈ d.support, d i := rfl
    rw [coeff_eq_zero_of_totalDegree_lt (by omega), coeff_eq_zero_of_totalDegree_lt (by omega)]

private lemma totalDegree_aeval_le {σ τ : Type*} (g : σ → MvPolynomial τ F) {k : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ k) (p : MvPolynomial σ F) :
    (aeval g p).totalDegree ≤ k * p.totalDegree := by
  classical
  have hsum : aeval g p = ∑ d ∈ p.support, aeval g (monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ x ∈ d.support, ((g x) ^ d x).totalDegree
      ≤ ∑ x ∈ d.support, d x * (g x).totalDegree :=
        Finset.sum_le_sum fun x _ ↦ totalDegree_pow (g x) (d x)
    _ ≤ ∑ x ∈ d.support, d x * k :=
        Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_left (d x) (hg x)
    _ = k * (d.sum fun _ e ↦ e) := by rw [← Finset.sum_mul, mul_comm]; rfl
    _ ≤ k * p.totalDegree := Nat.mul_le_mul_left k (le_totalDegree hd)

private noncomputable def linearNormEquiv {α β : F} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F := by
  classical
  exact if hα : α ≠ 0 then
    AlgEquiv.ofAlgHom
      (aeval ![C α⁻¹ * (X 0 - C β * X 1), X 1])
      (aeval ![C α * X 0 + C β * X 1, X 1])
      (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, hα])
      (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, inv_mul_cancel₀ hα])
  else
    have hβ : β ≠ 0 := hαβ.resolve_left hα
    AlgEquiv.ofAlgHom
      (aeval ![X 1, C β⁻¹ * X 0])
      (aeval ![C β * X 1, X 0])
      (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, hβ])
      (by ext i; fin_cases i <;> simp [← mul_assoc, ← C_mul, inv_mul_cancel₀ hβ])

private lemma linearNormEquiv_apply_linear {α β : F} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    linearNormEquiv hαβ (C α * X 0 + C β * X 1) = X 0 := by
  unfold linearNormEquiv
  split_ifs with hα
  · simp [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα]
  · push Not at hα
    have hβ : β ≠ 0 := hαβ.resolve_left (not_not.mpr hα)
    simp [hα, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hβ]

private lemma totalDegree_linearNormEquiv_le {α β : F} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (p : MvPolynomial (Fin 2) F) :
    (linearNormEquiv hαβ p).totalDegree ≤ p.totalDegree := by
  unfold linearNormEquiv
  split_ifs with hα
  · simpa only [AlgEquiv.ofAlgHom_apply, one_mul] using
      totalDegree_aeval_le (k := 1) ![C α⁻¹ * (X 0 - C β * X 1), X 1] (fun i ↦ by
        fin_cases i
        · change (C α⁻¹ * (X (0 : Fin 2) - C β * X 1)).totalDegree ≤ 1
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, zero_add]
          have hsub : X (0 : Fin 2) - C β * X 1 = X 0 + C (-β) * X 1 := by rw [map_neg]; ring
          rw [hsub]
          refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]) ?_)
          exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
        · change (X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1
          rw [totalDegree_X]) p
  · simpa only [AlgEquiv.ofAlgHom_apply, one_mul] using
      totalDegree_aeval_le (k := 1) ![X 1, C β⁻¹ * X 0] (fun i ↦ by
        fin_cases i
        · change (X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1
          rw [totalDegree_X]
        · change (C β⁻¹ * X (0 : Fin 2)).totalDegree ≤ 1
          exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])) p

private lemma eval_zero_linearNormEquiv {α β : F} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (p : MvPolynomial (Fin 2) F) :
    eval 0 (linearNormEquiv hαβ p) = eval 0 p := by
  unfold linearNormEquiv
  split_ifs with hα
  · change eval 0 (aeval ![C α⁻¹ * (X 0 - C β * X 1), X 1] p) = eval 0 p
    have hcomp : (eval (0 : Fin 2 → F)).comp
        (aeval ![C α⁻¹ * (X 0 - C β * X 1), X 1]).toRingHom = eval 0 := by
      ext x
      · simp
      · fin_cases x <;> simp
    exact RingHom.congr_fun hcomp p
  · change eval 0 (aeval ![X 1, C β⁻¹ * X 0] p) = eval 0 p
    have hcomp : (eval (0 : Fin 2 → F)).comp
        (aeval ![X 1, C β⁻¹ * X 0]).toRingHom = eval 0 := by
      ext x
      · simp
      · fin_cases x <;> simp
    exact RingHom.congr_fun hcomp p

private noncomputable def quadShearEquiv (a b : F) :
    MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
  AlgEquiv.ofAlgHom
    (aeval ![X 0, X 1 + C a * X 0 ^ 2 + C b * X 0])
    (aeval ![X 0, X 1 - C a * X 0 ^ 2 - C b * X 0])
    (by
      apply algHom_ext; intro i; fin_cases i
      · simp
      · change aeval ![X 0, X 1 + C a * X 0 ^ 2 + C b * X 0]
            (aeval ![X 0, X 1 - C a * X 0 ^ 2 - C b * X 0] (X 1)) = X 1
        simp only [aeval_X, Matrix.cons_val_one, map_sub, map_mul, map_pow, aeval_C,
          algebraMap_eq, Matrix.cons_val_zero]
        ring)
    (by
      apply algHom_ext; intro i; fin_cases i
      · simp
      · change aeval ![X 0, X 1 - C a * X 0 ^ 2 - C b * X 0]
            (aeval ![X 0, X 1 + C a * X 0 ^ 2 + C b * X 0] (X 1)) = X 1
        simp only [aeval_X, Matrix.cons_val_one, map_add, map_mul, map_pow, aeval_C,
          algebraMap_eq, Matrix.cons_val_zero]
        ring)

private noncomputable def shiftZeroEquiv (c₀ : F) :
    MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
  AlgEquiv.ofAlgHom
    (aeval ![X 0 + C c₀, X 1])
    (aeval ![X 0 - C c₀, X 1])
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)

private lemma algebraicIndependent_X_zero_and_rem {c₁ c₂ c₃ : F}
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    AlgebraicIndependent F
      ![(X 0 : MvPolynomial (Fin 2) F), C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2 + C c₃ * X 1] := by
  let R : MvPolynomial (Fin 2) F := C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2 + C c₃ * X 1
  let φ : MvPolynomial (Fin 2) F ≃ₐ[F] Polynomial (MvPolynomial (Fin 1) F) :=
    (renameEquiv F (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv F 1)
  have hφ0 : φ (X 0) = Polynomial.C (X 0) := by
    have hs : Equiv.swap (0 : Fin 2) 1 0 = (0 : Fin 1).succ := rfl
    rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hs, finSuccEquiv_X_succ]
  have hφ1 : φ (X 1) = Polynomial.X := by
    have hs : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
    rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hs, finSuccEquiv_X_zero]
  have hφC : ∀ a : F, φ (C a) = Polynomial.C (C a) := fun a ↦ by
    simp [φ, renameEquiv_apply, finSuccEquiv_apply]
  let r : Polynomial (MvPolynomial (Fin 1) F) := φ R
  have hr_eq : r = Polynomial.C (C c₂) * Polynomial.X ^ 2 +
      Polynomial.C (C c₁ * X 0 + C c₃) * Polynomial.X := by
    simp only [r, R, map_add, map_mul, map_pow, hφ0, hφ1, hφC]
    ring
  have hr_pos : 1 ≤ r.natDegree := by
    by_cases hc₂ : c₂ ≠ 0
    · have hC2 : (C c₂ : MvPolynomial (Fin 1) F) ≠ 0 := fun h ↦
        hc₂ (by simpa using congr_arg constantCoeff h)
      have hdeg2 : (Polynomial.C (C c₂) * Polynomial.X ^ 2 :
          Polynomial (MvPolynomial (Fin 1) F)).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul hC2, Polynomial.natDegree_X_pow]
      have hdeg1 : (Polynomial.C (C c₁ * X 0 + C c₃) * Polynomial.X :
          Polynomial (MvPolynomial (Fin 1) F)).natDegree ≤ 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      rw [hr_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg2]
      omega
    · have hc₂0 : c₂ = 0 := not_not.mp hc₂
      have hc13 : c₁ ≠ 0 ∨ c₃ ≠ 0 := by
        rcases hc with h1 | h2 | h3
        · exact Or.inl h1
        · exact absurd h2 hc₂
        · exact Or.inr h3
      have hlin_ne : (C c₁ * X 0 + C c₃ : MvPolynomial (Fin 1) F) ≠ 0 := by
        intro h
        rcases hc13 with h1 | h3
        · apply h1
          have hcoeff := congr_arg (fun p ↦ p.coeff (Finsupp.single (0 : Fin 1) 1)) h
          have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun heq ↦ by
            have := Finsupp.ext_iff.mp heq 0; simp at this
          simpa [coeff_X, coeff_C, h01] using hcoeff
        · apply h3
          have h00 : eval (0 : Fin 1 → F) (C c₁ * X 0 + C c₃) = 0 := by rw [h, map_zero]
          simpa using h00
      rw [hr_eq, hc₂0, map_zero, map_zero, zero_mul, zero_add,
        Polynomial.natDegree_C_mul hlin_ne, Polynomial.natDegree_X]
  rw [algebraicIndependent_iff]
  intro P hP
  let p : Polynomial (MvPolynomial (Fin 1) F) := φ P
  have hp_comp_zero : p.comp r = 0 := by
    let ψ : Polynomial (MvPolynomial (Fin 1) F) →+* Polynomial (MvPolynomial (Fin 1) F) :=
      Polynomial.eval₂RingHom Polynomial.C r
    have hψ_comp : ∀ q : Polynomial (MvPolynomial (Fin 1) F), ψ q = q.comp r := fun _ ↦ rfl
    have hring : φ.toAlgHom.toRingHom.comp (aeval ![X 0, R]).toRingHom =
        ψ.comp φ.toAlgHom.toRingHom := by
      apply ringHom_ext
      · intro a
        simp [ψ, hφC]
      · intro i
        fin_cases i
        · simp [ψ, hφ0]
        · simp [ψ, hφ1, r]
    have h1 := RingHom.congr_fun hring P
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_comp] at h1
    rw [hP, map_zero] at h1
    exact h1.symm
  rcases Polynomial.comp_eq_zero_iff.mp hp_comp_zero with hp0 | ⟨_, hrC⟩
  · exact φ.injective (by simpa [p] using hp0)
  · exfalso
    have hd0 : r.natDegree = 0 := by
      rw [hrC, Polynomial.natDegree_C]
    omega

/-! ### Main criterion and reusable corollaries -/

/-- **Algebraic dependence criterion for a linear form and a quadratic polynomial**: over any
field `F`, if `L` is a nonzero homogeneous linear form in `MvPolynomial (Fin 2) F` and `Q` has
total degree at most `2` with `eval 0 Q = 0`, then algebraic dependence of `L` and `Q` implies
`Q = C a * L ^ 2 + C b * L` for some scalars `a, b : F`. -/
theorem exists_eq_C_mul_sq_add_C_mul_of_not_algebraicIndependent
    {L Q : MvPolynomial (Fin 2) F} (hL : L.IsHomogeneous 1) (hL_ne : L ≠ 0)
    (hQ : Q.totalDegree ≤ 2) (hQ0 : eval 0 Q = 0)
    (hdep : ¬ AlgebraicIndependent F ![L, Q]) :
    ∃ a b : F, Q = C a * L ^ 2 + C b * L := by
  let α : F := L.coeff (Finsupp.single 0 1)
  let β : F := L.coeff (Finsupp.single 1 1)
  have hL_eq : L = C α * X 0 + C β * X 1 := isHomogeneous_one_fin2_eq hL
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra! h
    apply hL_ne
    rw [hL_eq, h.1, h.2]
    simp
  let e := linearNormEquiv hαβ
  have heL : e L = X 0 := by
    rw [hL_eq, linearNormEquiv_apply_linear]
  have heQ_deg : (e Q).totalDegree ≤ 2 :=
    (totalDegree_linearNormEquiv_le hαβ Q).trans hQ
  have heQ0 : eval 0 (e Q) = 0 := by
    rw [eval_zero_linearNormEquiv, hQ0]
  obtain ⟨a₀, b₀, c₁, c₂, c₃, heQ_eq⟩ := totalDegree_le_two_eq_of_eval_zero heQ_deg heQ0
  set R : MvPolynomial (Fin 2) F := C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2 + C c₃ * X 1
  have hdep' : ¬ AlgebraicIndependent F ![X 0, e Q] := by
    intro hind
    apply hdep
    have hcomp : (e.toAlgHom ∘ ![L, Q]) = ![X 0, e Q] := by
      ext i
      fin_cases i <;> simp [heL]
    exact (AlgHom.algebraicIndependent_iff e.toAlgHom e.injective).mp (hcomp ▸ hind)
  have hdepR : ¬ AlgebraicIndependent F ![X 0, R] := by
    intro hindR
    apply hdep'
    let s := quadShearEquiv a₀ b₀
    let g : Fin 2 → MvPolynomial (Fin 2) F := s.toAlgHom ∘ ![X 0, X 1]
    have hval : ![X 0, e Q] = fun i ↦ aeval ![X 0, R] (g i) := by
      funext i
      fin_cases i
      · simp [g, s, quadShearEquiv]
      · change e Q = aeval ![X 0, R]
            (aeval ![X 0, X 1 + C a₀ * X 0 ^ 2 + C b₀ * X 0]
              (X (1 : Fin 2) : MvPolynomial (Fin 2) F))
        simp only [aeval_X, Matrix.cons_val_one, map_add, map_mul, map_pow, aeval_C,
          algebraMap_eq, Matrix.cons_val_zero]
        rw [heQ_eq]
        ring
    have hsX : AlgebraicIndependent F g := by
      dsimp only [g]
      rw [AlgHom.algebraicIndependent_iff s.toAlgHom s.injective]
      have hX_eq : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) F) = X := by
        ext i; fin_cases i <;> rfl
      rw [hX_eq]
      exact algebraicIndependent_X (Fin 2) F
    rw [hval]
    exact hindR.aeval_of_algebraicIndependent hsX
  have hc : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    by_contra h
    have hor : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 := by
      by_contra! hall
      exact h ⟨hall.1, hall.2.1, hall.2.2⟩
    exact hdepR (algebraicIndependent_X_zero_and_rem hor)
  have hR0 : R = 0 := by simp [R, hc.1, hc.2.1, hc.2.2]
  have heQ_red : e Q = C a₀ * X 0 ^ 2 + C b₀ * X 0 := by
    rw [heQ_eq, hR0, add_zero]
  refine ⟨a₀, b₀, ?_⟩
  apply e.injective
  have heC : ∀ r : F, e (C r) = C r := fun r ↦ by
    rw [← algebraMap_eq]
    exact e.commutes r
  rw [heQ_red, map_add, map_mul, map_mul, map_pow, heC, heC, heL]

/-- Any polynomial of the form `C a * L ^ 2 + C b * L` is algebraically dependent with `L` over
`F`, witnessed by the nonzero relation `X 1 - C a * X 0 ^ 2 - C b * X 0`. -/
theorem not_algebraicIndependent_of_eq_C_mul_sq_add_C_mul
    (L : MvPolynomial (Fin 2) F) (a b : F) :
    ¬ AlgebraicIndependent F ![L, C a * L ^ 2 + C b * L] := by
  rw [algebraicIndependent_iff]
  push Not
  refine ⟨X 1 - C a * X 0 ^ 2 - C b * X 0, ?_, ?_⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro h
    have hc := congr_arg (fun p ↦ p.coeff (Finsupp.single (1 : Fin 2) 1)) h
    have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun heq ↦ by
      have := Finsupp.ext_iff.mp heq 0; simp at this
    have h02 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun heq ↦ by
      have := Finsupp.ext_iff.mp heq 0; simp at this
    simp [coeff_X, coeff_X_pow, h01, h02] at hc

/-- **Equivalence form of the bivariate linear-quadratic algebraic dependence criterion**: for a
nonzero homogeneous linear form `L : MvPolynomial (Fin 2) F` and `Q : MvPolynomial (Fin 2) F` with
`Q.totalDegree ≤ 2` and `eval 0 Q = 0`, `L` and `Q` are algebraically dependent over `F` if and
only if `Q = C a * L ^ 2 + C b * L` for some `a, b : F`. -/
theorem not_algebraicIndependent_linearForm_iff
    {L Q : MvPolynomial (Fin 2) F} (hL : L.IsHomogeneous 1) (hL_ne : L ≠ 0)
    (hQ : Q.totalDegree ≤ 2) (hQ0 : eval 0 Q = 0) :
    ¬ AlgebraicIndependent F ![L, Q] ↔ ∃ a b : F, Q = C a * L ^ 2 + C b * L := by
  refine ⟨exists_eq_C_mul_sq_add_C_mul_of_not_algebraicIndependent hL hL_ne hQ hQ0, ?_⟩
  rintro ⟨a, b, rfl⟩
  exact not_algebraicIndependent_of_eq_C_mul_sq_add_C_mul L a b

/-- Specialization of `exists_eq_C_mul_sq_add_C_mul_of_not_algebraicIndependent` when `Q` has
exact total degree `2`. -/
theorem exists_eq_C_mul_sq_add_C_mul_of_totalDegree_eq_two
    {L Q : MvPolynomial (Fin 2) F} (hL : L.IsHomogeneous 1) (hL_ne : L ≠ 0)
    (hQ : Q.totalDegree = 2) (hQ0 : eval 0 Q = 0)
    (hdep : ¬ AlgebraicIndependent F ![L, Q]) :
    ∃ a b : F, Q = C a * L ^ 2 + C b * L :=
  exists_eq_C_mul_sq_add_C_mul_of_not_algebraicIndependent hL hL_ne hQ.le hQ0 hdep

/-- Adding a constant `C c₀` to a nonzero homogeneous linear form `L` does not alter algebraic
dependence with a polynomial `Q` of total degree at most `2` vanishing at the origin. -/
theorem not_algebraicIndependent_affineLinear_iff
    {L Q : MvPolynomial (Fin 2) F} (hL : L.IsHomogeneous 1) (hL_ne : L ≠ 0) (c₀ : F)
    (hQ : Q.totalDegree ≤ 2) (hQ0 : eval 0 Q = 0) :
    ¬ AlgebraicIndependent F ![L + C c₀, Q] ↔ ∃ a b : F, Q = C a * L ^ 2 + C b * L := by
  suffices hshift : AlgebraicIndependent F ![L + C c₀, Q] ↔ AlgebraicIndependent F ![L, Q] by
    rw [hshift]
    exact not_algebraicIndependent_linearForm_iff hL hL_ne hQ hQ0
  let s := shiftZeroEquiv c₀
  have hX : AlgebraicIndependent F (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) F) := by
    have hX_eq : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) F) = X := by
      ext i; fin_cases i <;> rfl
    rw [hX_eq]
    exact algebraicIndependent_X (Fin 2) F
  constructor
  · intro h
    have hs : AlgebraicIndependent F (s.symm ∘ ![X 0, X 1]) :=
      (AlgHom.algebraicIndependent_iff s.symm.toAlgHom s.symm.injective).mpr hX
    convert h.aeval_of_algebraicIndependent hs using 1
    ext i
    fin_cases i <;> simp [s, shiftZeroEquiv]
  · intro h
    have hs : AlgebraicIndependent F (s ∘ ![X 0, X 1]) :=
      (AlgHom.algebraicIndependent_iff s.toAlgHom s.injective).mpr hX
    convert h.aeval_of_algebraicIndependent hs using 1
    ext i
    fin_cases i <;> simp [s, shiftZeroEquiv]

/-- For a nonzero homogeneous linear form `L` and a homogeneous quadratic form `Q` in two
variables over a field `F`, `L` and `Q` are algebraically dependent if and only if `Q` is a scalar
multiple of `L ^ 2`. -/
theorem not_algebraicIndependent_linearForm_homogeneous_two_iff
    {L Q : MvPolynomial (Fin 2) F} (hL : L.IsHomogeneous 1) (hL_ne : L ≠ 0)
    (hQ : Q.IsHomogeneous 2) :
    ¬ AlgebraicIndependent F ![L, Q] ↔ ∃ a : F, Q = C a * L ^ 2 := by
  have hQ_deg : Q.totalDegree ≤ 2 := hQ.totalDegree_le
  have hQ0 : eval 0 Q = 0 := by
    rw [eval_zero, constantCoeff_eq]
    exact hQ.coeff_eq_zero (by simp)
  rw [not_algebraicIndependent_linearForm_iff hL hL_ne hQ_deg hQ0]
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨a, 0, by simp [ha]⟩⟩
  rintro ⟨a, b, hQ_eq⟩
  refine ⟨a, ?_⟩
  have hL2 : (C a * L ^ 2).IsHomogeneous 2 := by
    simpa using (hL.pow 2).C_mul a
  have hbL_hom2 : (C b * L).IsHomogeneous 2 := by
    have hsub : C b * L = Q - C a * L ^ 2 := by rw [hQ_eq]; ring
    rw [hsub]
    exact hQ.sub hL2
  have hbL_hom1 : (C b * L).IsHomogeneous 1 := hL.C_mul b
  have hbL_zero : C b * L = 0 := by
    by_contra hne
    have := hbL_hom1.inj_right hbL_hom2 hne
    omega
  rw [hQ_eq, hbL_zero, add_zero]

/-- Explicit coefficient characterization of algebraic dependence between an affine-linear
polynomial `C α * X 0 + C β * X 1 + C c₁` (with `α ≠ 0 ∨ β ≠ 0`) and a homogeneous-quadratic-plus-
linear polynomial `C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1`
in `MvPolynomial (Fin 2) F`. -/
theorem not_algebraicIndependent_bivariate_quad_iff
    {α β c₁ a₂ a₃ b₁ c₂ c₃ : F} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    ¬ AlgebraicIndependent F
        ![(C α * X 0 + C β * X 1 + C c₁ : MvPolynomial (Fin 2) F),
          C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1] ↔
      ∃ u v : F,
        a₂ = u * α ^ 2 ∧ a₃ = u * β ^ 2 ∧ b₁ = 2 * u * α * β ∧ c₂ = v * α ∧ c₃ = v * β := by
  let L : MvPolynomial (Fin 2) F := C α * X 0 + C β * X 1
  let Q : MvPolynomial (Fin 2) F :=
    C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1
  have hL_hom : L.IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X α 0).add (isHomogeneous_C_mul_X β 1)
  have hL_ne : L ≠ 0 := by
    intro h0
    rcases hαβ with hα | hβ
    · apply hα
      have hc := congr_arg (fun p ↦ p.coeff (Finsupp.single (0 : Fin 2) 1)) h0
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := Finsupp.ext_iff.mp h 0; simp at this
      simpa [L, coeff_X, hne] using hc
    · apply hβ
      have hc := congr_arg (fun p ↦ p.coeff (Finsupp.single (1 : Fin 2) 1)) h0
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := Finsupp.ext_iff.mp h 0; simp at this
      simpa [L, coeff_X, hne] using hc
  have hQ_deg : Q.totalDegree ≤ 2 := totalDegree_bivariate_quad_le a₂ a₃ b₁ c₂ c₃
  have hQ0 : eval 0 Q = 0 := by simp [Q]
  refine (not_algebraicIndependent_affineLinear_iff hL_hom hL_ne c₁ hQ_deg hQ0).trans ?_
  constructor
  · rintro ⟨u, v, hQ_eq⟩
    refine ⟨u, v, ?_⟩
    have hexp : C u * L ^ 2 + C v * L =
        C (u * α ^ 2) * X 0 ^ 2 + C (u * β ^ 2) * X 1 ^ 2 + C (2 * u * α * β) * X 0 * X 1 +
          C (v * α) * X 0 + C (v * β) * X 1 := by
      simp only [L, map_mul, map_pow, map_ofNat]
      ring
    rw [hexp] at hQ_eq
    have hcQ := coeff_bivariate_quad a₂ a₃ b₁ c₂ c₃
    have hcR := coeff_bivariate_quad (u * α ^ 2) (u * β ^ 2) (2 * u * α * β) (v * α) (v * β)
    refine ⟨hcQ.1.symm.trans ((congr_arg (·.coeff (Finsupp.single 0 2)) hQ_eq).trans hcR.1),
      hcQ.2.1.symm.trans ((congr_arg (·.coeff (Finsupp.single 1 2)) hQ_eq).trans hcR.2.1),
      hcQ.2.2.1.symm.trans
        ((congr_arg (·.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hQ_eq).trans hcR.2.2.1),
      hcQ.2.2.2.1.symm.trans ((congr_arg (·.coeff (Finsupp.single 0 1)) hQ_eq).trans hcR.2.2.2.1),
      hcQ.2.2.2.2.symm.trans ((congr_arg (·.coeff (Finsupp.single 1 1)) hQ_eq).trans hcR.2.2.2.2)⟩
  · rintro ⟨u, v, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    simp only [Q, L, map_mul, map_pow, map_ofNat]
    ring

/-- If `C α * X 0 + C β * X 1 + C c₁` (with `α ≠ 0 ∨ β ≠ 0`) and
`C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1` are algebraically
dependent over `F`, then their quadratic coefficients satisfy
`a₂ * β ^ 2 + a₃ * α ^ 2 = α * β * b₁`. -/
theorem quad_coeff_eq_of_not_algebraicIndependent
    {α β c₁ a₂ a₃ b₁ c₂ c₃ : F} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hdep : ¬ AlgebraicIndependent F
      ![(C α * X 0 + C β * X 1 + C c₁ : MvPolynomial (Fin 2) F),
        C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1]) :
    a₂ * β ^ 2 + a₃ * α ^ 2 = α * β * b₁ := by
  obtain ⟨u, _, rfl, rfl, rfl, _, _⟩ :=
    (not_algebraicIndependent_bivariate_quad_iff hαβ).mp hdep
  ring

/-- If `C α * X 0 + C β * X 1 + C c₁` (with `α ≠ 0 ∨ β ≠ 0`) and
`C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1` are algebraically
dependent over `F`, then their linear coefficients satisfy `α * c₃ = β * c₂`. -/
theorem linear_coeff_eq_of_not_algebraicIndependent
    {α β c₁ a₂ a₃ b₁ c₂ c₃ : F} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hdep : ¬ AlgebraicIndependent F
      ![(C α * X 0 + C β * X 1 + C c₁ : MvPolynomial (Fin 2) F),
        C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1]) :
    α * c₃ = β * c₂ := by
  obtain ⟨_, v, _, _, _, rfl, rfl⟩ :=
    (not_algebraicIndependent_bivariate_quad_iff hαβ).mp hdep
  ring

/-- If `C α * X 0 + C β * X 1 + C c₁` (with `α ≠ 0 ∨ β ≠ 0`) and
`C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1` are algebraically
dependent over `F`, then the homogeneous quadratic part
`C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1` is a scalar multiple of
`(C α * X 0 + C β * X 1) ^ 2`. -/
theorem exists_quadPart_eq_C_mul_sq_of_not_algebraicIndependent
    {α β c₁ a₂ a₃ b₁ c₂ c₃ : F} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hdep : ¬ AlgebraicIndependent F
      ![(C α * X 0 + C β * X 1 + C c₁ : MvPolynomial (Fin 2) F),
        C a₂ * X 0 ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1]) :
    ∃ u : F,
      C a₂ * X (0 : Fin 2) ^ 2 + C a₃ * X 1 ^ 2 + C b₁ * X 0 * X 1 =
        C u * (C α * X 0 + C β * X 1) ^ 2 := by
  obtain ⟨u, _, rfl, rfl, rfl, _, _⟩ :=
    (not_algebraicIndependent_bivariate_quad_iff hαβ).mp hdep
  refine ⟨u, ?_⟩
  simp only [map_mul, map_pow, map_ofNat]
  ring

/-- Over any field `F`, if `f ≠ 0` and `d ≠ 0`, then for any `b, c, c₁, c₂, c₃ : F` the
polynomials `C f * X 0 + C c₁` and
`C b * X 0 ^ 2 + C c * X 1 ^ 2 + C d * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1` are algebraically
independent in `MvPolynomial (Fin 2) F`. -/
theorem algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero'
    {f c₁ b c d c₂ c₃ : F} (hf : f ≠ 0) (hd : d ≠ 0) :
    AlgebraicIndependent F
      ![(C f * X 0 + C c₁ : MvPolynomial (Fin 2) F),
        C b * X 0 ^ 2 + C c * X 1 ^ 2 + C d * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1] := by
  by_contra hdep
  have hdep' : ¬ AlgebraicIndependent F
      ![(C f * X 0 + C 0 * X 1 + C c₁ : MvPolynomial (Fin 2) F),
        C b * X 0 ^ 2 + C c * X 1 ^ 2 + C d * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1] := by
    simpa using hdep
  obtain ⟨u, _, _, _, hd_eq, _, _⟩ :=
    (not_algebraicIndependent_bivariate_quad_iff (Or.inl hf)).mp hdep'
  rw [mul_zero] at hd_eq
  exact hd hd_eq

/-- Over any field `F`, if `f ≠ 0`, `c = 0`, and `d ≠ 0`, then `C f * X 0 + C c₁` and
`C b * X 0 ^ 2 + C c * X 1 ^ 2 + C d * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1` are algebraically
independent in `MvPolynomial (Fin 2) F`. -/
theorem algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero
    {f c₁ b c d c₂ c₃ : F} (hf : f ≠ 0) (hc : c = 0) (hd : d ≠ 0) :
    AlgebraicIndependent F
      ![(C f * X 0 + C c₁ : MvPolynomial (Fin 2) F),
        C b * X 0 ^ 2 + C c * X 1 ^ 2 + C d * X 0 * X 1 + C c₂ * X 0 + C c₃ * X 1] := by
  rw [hc, map_zero, zero_mul, add_zero]
  simpa using algebraicIndependent_X_zero_and_quad_of_mixed_ne_zero'
    (c := 0) (c₁ := c₁) (b := b) (c₂ := c₂) (c₃ := c₃) hf hd

end Field

end Papers.arxiv_2403_03732
