module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "WEAK
   $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$", arXiv:2402.13986,
   https://arxiv.org/abs/2402.13986, DOI: https://doi.org/10.1007/s10468-024-10309-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13986.PolyhedralBasis
public import Papers.arxiv_2402_13986.Preliminaries

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Weak $G$-Identities for $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$: Polyhedral Groups

This module completes the formalization of Section 4 ("The groups $A_4$, $A_5$ and $S_4$") of
`arXiv:2402.13986`, proving linear independence of normal-form monomials (Lemma 19),
formalizing the explicit reconstruction examples, and establishing Theorem 20 for simple
$\mathfrak{sl}_2(\mathbb{C})$-actions and faithful actions of $A_4$, $S_4$, and $A_5$:

1. **Generic traceless matrices and linear independence (`genericSl2Mat`,
   `finsupp_polyhedralNormalWord_eq_zero_of_mem`)**: proves Lemma 19 via evaluation
   at generic traceless matrices $X_k = \begin{pmatrix} a_k & b_k \\ c_k & -a_k \end{pmatrix}$ over
   `MvPolynomial (Fin 3 × ℕ) ℂ`.
2. **Explicit reconstruction examples (`polyhedralNormalWord_reconstruct_example_one`,
   `polyhedralNormalWord_reconstruct_example_two`)**: reconstructs the unique normal-form
   monomials evaluating to $a_1^2 b_{10} c_2 c_7 e_{12}$ and $a_1^2 b_{10} c_2 c_7 e_{11}$.
3. **Main basis theorems (`weakGTIdeal_eq_polyhedralBasis_of_isSimpleModule`,
   `weakGTIdeal_eq_polyhedralBasis_of_faithful_polyhedral`)**: proves Theorem 20, showing
   that `polyhedralBasis G ε` generates the weak $G$-ideal of
   $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ both in the general simple-module setting and
   for faithful actions of $A_4$, $S_4$, and $A_5$.

## Main declarations

- `sl2BasisMv`, `PolyhedralNormalWord.genericEval`.
- `finsupp_polyhedralNormalWord_eq_zero_of_mem`.
- `polyhedralNormalWord_reconstruct_example_one`,
  `polyhedralNormalWord_reconstruct_example_two`.
- `weakGTIdeal_eq_polyhedralBasis_of_isSimpleModule`,
  `weakGTIdeal_eq_polyhedralBasis_of_faithful_polyhedral`.

## Source correspondence

- Lemma 19 (`main.tex`):
  `finsupp_polyhedralNormalWord_eq_zero_of_mem`.
- Section 4 examples and Theorem 20 (`main.tex`):
  `polyhedralNormalWord_reconstruct_example_one`,
  `polyhedralNormalWord_reconstruct_example_two`,
  `weakGTIdeal_eq_polyhedralBasis_of_isSimpleModule`,
  `weakGTIdeal_eq_polyhedralBasis_of_faithful_polyhedral`.
-/

@[expose] public section

open scoped MatrixGroups MonoidAlgebra

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Generic Matrices, Linear Independence (`\label{Lema15}`), and Examples -/

section LinearIndependence

/-- Embedding of `sl2StdBasis i` into $M_2(\mathbb{C}[a_k, b_k, c_k])$. -/
noncomputable abbrev sl2BasisMv (i : Fin 3) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) :=
  (sl2StdBasis i : Matrix (Fin 2) (Fin 2) ℂ).map MvPolynomial.C

/-- Generic evaluation of `PolyhedralNormalWord` in `Matrix (Fin 2) (Fin 2)
(MvPolynomial (Fin 3 × ℕ) ℂ)`. -/
noncomputable def PolyhedralNormalWord.genericEval (w : PolyhedralNormalWord) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) :=
  (w.u1.map fun p ↦ (MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0).prod *
  match w.u2 with
  | .one => 1
  | .eps1 j α => (MvPolynomial.X (j, α) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 1
  | .eps2 j α => (MvPolynomial.X (j, α) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 2
  | .eps12 i α j β =>
      ((MvPolynomial.X (i, α) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 1) *
      ((MvPolynomial.X (j, β) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 2)

private theorem genericLeft_eval (l : List (Fin 3 × ℕ)) :
    (l.map fun p ↦ (MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0).prod 0 0 =
      MvPolynomial.monomial (pairListMultideg l) 1 ∧
    (l.map fun p ↦ (MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0).prod 1 1 =
      MvPolynomial.monomial (pairListMultideg l) ((-1 : ℂ) ^ l.length) ∧
    (l.map fun p ↦ (MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0).prod 0 1 = 0 ∧
    (l.map fun p ↦
        (MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0).prod 1 0 = 0 := by
  induction l with
  | nil => simp [MvPolynomial.monomial_zero']
  | cons p ps ih =>
    rcases ih with ⟨h00, h11, h01, h10⟩
    simp only [List.map_cons, List.prod_cons, pairListMultideg_cons, List.length_cons]
    have hE0_00 : ((MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0) 0 0 =
        MvPolynomial.X p := by simp [sl2BasisMv]
    have hE0_11 : ((MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0) 1 1 =
        -MvPolynomial.X p := by simp [sl2BasisMv]
    have hE0_01 : ((MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0) 0 1 = 0 := by
      simp [sl2BasisMv]
    have hE0_10 : ((MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0) 1 0 = 0 := by
      simp [sl2BasisMv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hE0_00, hE0_01, zero_mul, add_zero, h00]
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hE0_10, hE0_11, zero_mul, zero_add, h11]
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, pow_succ]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hE0_01, h01, mul_zero, zero_mul, add_zero]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hE0_10, h10, mul_zero, zero_mul, add_zero]

private theorem genericEval_one {w : PolyhedralNormalWord} (hu : w.u2 = .one) :
    w.genericEval 0 0 = MvPolynomial.monomial w.multideg 1 ∧
    w.genericEval 1 1 = MvPolynomial.monomial w.multideg ((-1 : ℂ) ^ w.u1.length) ∧
    w.genericEval 0 1 = 0 ∧ w.genericEval 1 0 = 0 := by
  obtain ⟨h00, h11, h01, h10⟩ := genericLeft_eval w.u1
  have hm : w.multideg = pairListMultideg w.u1 := by simp [hu]
  simpa [PolyhedralNormalWord.genericEval, hu, hm] using ⟨h00, h11, h01, h10⟩

private theorem genericEval_eps1 {w : PolyhedralNormalWord} {j : Fin 3} {α : ℕ}
    (hu : w.u2 = .eps1 j α) :
    w.genericEval 0 0 = 0 ∧ w.genericEval 1 1 = 0 ∧
    w.genericEval 0 1 = MvPolynomial.monomial w.multideg 1 ∧ w.genericEval 1 0 = 0 := by
  obtain ⟨h00, h11, h01, h10⟩ := genericLeft_eval w.u1
  have hm : w.multideg = pairListMultideg w.u1 + Finsupp.single (j, α) 1 := by simp [hu]
  have hM : ((MvPolynomial.X (j, α) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 1) =
      Matrix.of ![![0, MvPolynomial.X (j, α)], ![0, 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sl2BasisMv]
  rw [PolyhedralNormalWord.genericEval, hu]; dsimp only; rw [hM]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h01]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h10]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, zero_mul, add_zero]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hm]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h10]

private theorem genericEval_eps2 {w : PolyhedralNormalWord} {j : Fin 3} {α : ℕ}
    (hu : w.u2 = .eps2 j α) :
    w.genericEval 0 0 = 0 ∧ w.genericEval 1 1 = 0 ∧ w.genericEval 0 1 = 0 ∧
    w.genericEval 1 0 = MvPolynomial.monomial w.multideg ((-1 : ℂ) ^ w.u1.length) := by
  obtain ⟨h00, h11, h01, h10⟩ := genericLeft_eval w.u1
  have hm : w.multideg = pairListMultideg w.u1 + Finsupp.single (j, α) 1 := by simp [hu]
  have hM : ((MvPolynomial.X (j, α) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 2) =
      Matrix.of ![![0, 0], ![MvPolynomial.X (j, α), 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sl2BasisMv]
  rw [PolyhedralNormalWord.genericEval, hu]; dsimp only; rw [hM]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h01]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h10]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h01]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, h10, h11, zero_mul, zero_add]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hm]

private theorem genericEval_eps12 {w : PolyhedralNormalWord} {i : Fin 3} {α : ℕ} {j : Fin 3} {β : ℕ}
    (hu : w.u2 = .eps12 i α j β) :
    w.genericEval 0 0 = MvPolynomial.monomial w.multideg 1 ∧
    w.genericEval 1 1 = 0 ∧ w.genericEval 0 1 = 0 ∧ w.genericEval 1 0 = 0 := by
  obtain ⟨h00, h11, h01, h10⟩ := genericLeft_eval w.u1
  have hm : w.multideg =
      pairListMultideg w.u1 + (Finsupp.single (i, α) 1 + Finsupp.single (j, β) 1) := by
    simp [hu]
  have h12 :
      ((MvPolynomial.X (i, α) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 1) *
        ((MvPolynomial.X (j, β) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 2) =
        Matrix.of ![![MvPolynomial.X (i, α) * MvPolynomial.X (j, β), 0], ![0, 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2BasisMv]
  rw [PolyhedralNormalWord.genericEval, hu]; dsimp only; rw [h12]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, mul_zero, add_zero]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hm]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h10]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h01]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h10]

private theorem liftG_point_polyhedralNormalWord {G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    {ε : Fin 3 → Fin 3 → ℂ[G]}
    (hact : ∀ i j k : Fin 3,
      (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
        if j = k then sl2StdBasis i else 0)
    (x : Fin 3 × ℕ → ℂ) (w : PolyhedralNormalWord) :
    let ev : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) →ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ := (MvPolynomial.aeval x).mapMatrix
    let vx : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ev (genericSl2Mat k)
    FreeAlgebra.liftG ℂ (pglConjHom.comp φ) vx (w.toPoly ε) = ev w.genericEval := by
  intro ev vx
  have hvx_sl : ∀ k : ℕ, vx k ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := fun k ↦ by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff]
    simp [vx, ev, Matrix.trace, Fin.sum_univ_two]
  have heval_eps : ∀ (i j : Fin 3) (k : ℕ),
      FreeAlgebra.liftG ℂ (pglConjHom.comp φ) vx (polyhedralEpsVar ε i j k) =
        ev ((MvPolynomial.X (j, k) : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv i) := by
    intro i j k
    rw [liftG_polyhedralEpsOp_sl2 φ hact vx hvx_sl i j k]
    have hcoord : ![vx k 0 0, vx k 0 1, vx k 1 0] j = x (j, k) := by
      fin_cases j <;> simp [vx, ev]
    rw [hcoord]; ext a b; simp [ev, sl2BasisMv]
  have hleft :
      FreeAlgebra.liftG ℂ (pglConjHom.comp φ) vx (polyhedralLeftProd ε w.u1) =
        ev (w.u1.map fun p ↦
          (MvPolynomial.X p : MvPolynomial (Fin 3 × ℕ) ℂ) • sl2BasisMv 0).prod := by
    induction w.u1 with
    | nil => simp
    | cons p ps ih =>
      simp only [polyhedralLeftProd_cons, List.map_cons, List.prod_cons, map_mul, heval_eps, ih]
  rw [PolyhedralNormalWord.toPoly_def, PolyhedralNormalWord.genericEval, map_mul, map_mul, hleft]
  congr 1
  cases w.u2 with
  | one => simp
  | eps1 j α => simp [heval_eps]
  | eps2 j α => simp [heval_eps]
  | eps12 i α j β => simp only [PolyhedralTail.toPoly_eps12, map_mul, heval_eps]

private theorem genericEval_linearComb_eq_zero {G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    {ε : Fin 3 → Fin 3 → ℂ[G]}
    (hact : ∀ i j k : Fin 3,
      (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
        if j = k then sl2StdBasis i else 0)
    {c : PolyhedralNormalWord →₀ ℂ}
    (hc : c.sum (fun w r ↦ r • w.toPoly ε) ∈
      Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    ∑ w ∈ c.support, c w • w.genericEval = 0 := by
  rw [Algebra.mem_weakGTIdeal_iff, Algebra.satisfiesWeakGPoly_iff] at hc
  refine Matrix.ext fun i j ↦ ?_
  apply MvPolynomial.funext; intro x
  let ev : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ := (MvPolynomial.aeval x).mapMatrix
  let vx : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ev (genericSl2Mat k)
  have hvx_sl : ∀ k : ℕ, vx k ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := fun k ↦ by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff]
    simp [vx, ev, Matrix.trace, Fin.sum_univ_two]
  have h0 := hc vx hvx_sl
  have hsum_eval :
      FreeAlgebra.liftG ℂ (pglConjHom.comp φ) vx (c.sum fun w r ↦ r • w.toPoly ε) =
        ev (∑ w ∈ c.support, c w • w.genericEval) := by
    simp only [Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun w _ ↦
      congrArg (c w • ·) (liftG_point_polyhedralNormalWord φ hact x w)
  rw [hsum_eval] at h0
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h0
  change (MvPolynomial.eval x) ((∑ w ∈ c.support, c w • w.genericEval) i j) = 0
  simpa [ev, Matrix.sum_apply, Matrix.smul_apply] using hij

private theorem extract_polyhedral_coeff_eq_zero {c : PolyhedralNormalWord →₀ ℂ}
    (hgen : ∑ w ∈ c.support, c w • w.genericEval = 0) (i j : Fin 2)
    (w₀ : PolyhedralNormalWord) (hw₀ : w₀ ∈ c.support) (s : ℂ) (hs : s ≠ 0)
    (hterm : ∀ w ∈ c.support, (c w • w.genericEval i j).coeff w₀.multideg =
      if w = w₀ then c w * s else 0) : c w₀ = 0 := by
  classical
  have hc0 : (∑ w ∈ c.support, c w • w.genericEval i j).coeff w₀.multideg = 0 := by
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) ↦ M i j) hgen
    simpa [Matrix.sum_apply, Matrix.smul_apply] using
      congrArg (fun p : MvPolynomial (Fin 3 × ℕ) ℂ ↦ p.coeff w₀.multideg) hij
  rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc0
  simp only [hw₀, ↓reduceIte] at hc0
  exact (mul_eq_zero.mp hc0).resolve_right hs

private theorem genericEval_coeff_single {w w₀ : PolyhedralNormalWord} (i j : Fin 2)
    (hi : (i = 1 ∧ j = 1 ∧ w₀.u2 = .one) ∨
      (∃ j₀ α₀, i = 0 ∧ j = 1 ∧ w₀.u2 = .eps1 j₀ α₀) ∨
      (∃ j₀ α₀, i = 1 ∧ j = 0 ∧ w₀.u2 = .eps2 j₀ α₀))
    (s : ℂ) (hs : s = if i = 1 then (-1 : ℂ) ^ w₀.u1.length else 1) :
    (w.genericEval i j).coeff w₀.multideg = if w = w₀ then s else 0 := by
  classical
  have hneq : ∀ {a b}, w.u2 = a → w₀.u2 = b → a ≠ b → w ≠ w₀ := by
    intro a b ha hb hne heq; subst heq; exact hne (ha.symm.trans hb)
  rcases hi with ⟨rfl, rfl, hu₀⟩ | ⟨j₀, α₀, rfl, rfl, hu₀⟩ | ⟨j₀, α₀, rfl, rfl, hu₀⟩
  · cases hwu : w.u2 with
    | one =>
      rw [(genericEval_one hwu).2.1, MvPolynomial.coeff_monomial]
      by_cases hww : w = w₀
      · subst hww; simp [hs]
      · have hne : w.multideg ≠ w₀.multideg := fun hm ↦
          hww (PolyhedralNormalWord.eq_of_u2_tag_of_multideg_eq hm (Or.inl ⟨hwu, hu₀⟩))
        simp only [hww, hne, ↓reduceIte]
    | eps1 j α => rw [(genericEval_eps1 hwu).2.1]; simp [hneq hwu hu₀ (by simp)]
    | eps2 j α => rw [(genericEval_eps2 hwu).2.1]; simp [hneq hwu hu₀ (by simp)]
    | eps12 a α b β => rw [(genericEval_eps12 hwu).2.1]; simp [hneq hwu hu₀ (by simp)]
  · cases hwu : w.u2 with
    | one => rw [(genericEval_one hwu).2.2.1]; simp [hneq hwu hu₀ (by simp)]
    | eps1 j α =>
      rw [(genericEval_eps1 hwu).2.2.1, MvPolynomial.coeff_monomial]
      by_cases hww : w = w₀
      · subst hww; simp [hs]
      · have hne : w.multideg ≠ w₀.multideg := fun hm ↦
          hww (PolyhedralNormalWord.eq_of_u2_tag_of_multideg_eq hm
            (Or.inr (Or.inl ⟨j, α, j₀, α₀, hwu, hu₀⟩)))
        simp only [hww, hne, ↓reduceIte]
    | eps2 j α => rw [(genericEval_eps2 hwu).2.2.1]; simp [hneq hwu hu₀ (by simp)]
    | eps12 a α b β => rw [(genericEval_eps12 hwu).2.2.1]; simp [hneq hwu hu₀ (by simp)]
  · cases hwu : w.u2 with
    | one => rw [(genericEval_one hwu).2.2.2]; simp [hneq hwu hu₀ (by simp)]
    | eps1 j α => rw [(genericEval_eps1 hwu).2.2.2]; simp [hneq hwu hu₀ (by simp)]
    | eps2 j α =>
      rw [(genericEval_eps2 hwu).2.2.2, MvPolynomial.coeff_monomial]
      by_cases hww : w = w₀
      · subst hww; simp [hs]
      · have hne : w.multideg ≠ w₀.multideg := fun hm ↦
          hww (PolyhedralNormalWord.eq_of_u2_tag_of_multideg_eq hm
            (Or.inr (Or.inr (Or.inl ⟨j, α, j₀, α₀, hwu, hu₀⟩))))
        simp only [hww, hne, ↓reduceIte]
    | eps12 a α b β => rw [(genericEval_eps12 hwu).2.2.2]; simp [hneq hwu hu₀ (by simp)]

/-- **Linear independence of normal-form monomials (`\label{Lema15}`)**: no non-trivial
$\mathbb{C}$-linear combination of normal-form monomials in $B$ is a weak $G$-identity of
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$. -/
theorem finsupp_polyhedralNormalWord_eq_zero_of_mem {G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    {ε : Fin 3 → Fin 3 → ℂ[G]}
    (hact : ∀ i j k : Fin 3,
      (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
        if j = k then sl2StdBasis i else 0)
    {c : PolyhedralNormalWord →₀ ℂ}
    (hc : c.sum (fun w r ↦ r • w.toPoly ε) ∈
      Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    c = 0 := by
  classical
  have hgen := genericEval_linearComb_eq_zero φ hact hc
  have hone : ∀ w ∈ c.support, w.u2 = .one → c w = 0 := fun w₀ hw₀ hu₀ ↦
    extract_polyhedral_coeff_eq_zero hgen 1 1 w₀ hw₀ ((-1 : ℂ) ^ w₀.u1.length)
      (pow_ne_zero _ (by norm_num)) fun w _ ↦ by
      rw [MvPolynomial.coeff_smul, smul_eq_mul,
        genericEval_coeff_single 1 1 (Or.inl ⟨rfl, rfl, hu₀⟩) ((-1 : ℂ) ^ w₀.u1.length) (by simp)]
      split_ifs <;> simp
  ext w₀; rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hw₀ : w₀ ∈ c.support
  swap; · exact Finsupp.notMem_support_iff.mp hw₀
  cases hu₀ : w₀.u2 with
  | one => exact hone w₀ hw₀ hu₀
  | eps1 j₀ α₀ =>
    refine extract_polyhedral_coeff_eq_zero hgen 0 1 w₀ hw₀ 1 one_ne_zero fun w _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul,
      genericEval_coeff_single 0 1 (Or.inr (Or.inl ⟨j₀, α₀, rfl, rfl, hu₀⟩)) 1 (by simp)]
    split_ifs <;> simp
  | eps2 j₀ α₀ =>
    refine extract_polyhedral_coeff_eq_zero hgen 1 0 w₀ hw₀ ((-1 : ℂ) ^ w₀.u1.length)
      (pow_ne_zero _ (by norm_num)) fun w _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul,
      genericEval_coeff_single 1 0 (Or.inr (Or.inr ⟨j₀, α₀, rfl, rfl, hu₀⟩))
        ((-1 : ℂ) ^ w₀.u1.length) (by simp)]
    split_ifs <;> simp
  | eps12 i₀ α₀ j₀ β₀ =>
    refine extract_polyhedral_coeff_eq_zero hgen 0 0 w₀ hw₀ 1 one_ne_zero fun w hw ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_one]
    cases hwu : w.u2 with
    | one => simp [hone w hw hwu, show w ≠ w₀ from fun h ↦ by subst h; simp_all]
    | eps1 j α =>
      rw [(genericEval_eps1 hwu).1]; simp [show w ≠ w₀ from fun h ↦ by subst h; simp_all]
    | eps2 j α =>
      rw [(genericEval_eps2 hwu).1]; simp [show w ≠ w₀ from fun h ↦ by subst h; simp_all]
    | eps12 a α b β =>
      rw [(genericEval_eps12 hwu).1, MvPolynomial.coeff_monomial]
      by_cases hww : w = w₀
      · subst hww; simp
      · have hne : w.multideg ≠ w₀.multideg := fun hm ↦
          hww (PolyhedralNormalWord.eq_of_u2_tag_of_multideg_eq hm
            (Or.inr (Or.inr (Or.inr ⟨a, α, b, β, i₀, α₀, j₀, β₀, hwu, hu₀⟩))))
        simp only [hww, hne, ↓reduceIte, mul_zero]

private theorem multideg_eq_of_monomial_eq {d₁ d₂ : (Fin 3 × ℕ) →₀ ℕ}
    (h : MvPolynomial.monomial d₁ (1 : ℂ) = MvPolynomial.monomial d₂ 1) : d₁ = d₂ := by
  have hc := congrArg (fun p : MvPolynomial (Fin 3 × ℕ) ℂ ↦ p.coeff d₁) h
  rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
    MvPolynomial.coeff_monomial] at hc
  by_contra hne; rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hne)] at hc
  exact one_ne_zero hc

/-- **Explicit reconstruction Example 1 (Section 4)**: if a normal-form monomial
`w : PolyhedralNormalWord` evaluates at generic traceless matrices to
$\begin{pmatrix} 0 & a_1^2 b_{10} c_2 c_7 \\ 0 & 0 \end{pmatrix}$, then necessarily
$u_1 = \varepsilon_{00}(x_1)^2 \varepsilon_{01}(x_{10}) \varepsilon_{02}(x_2)$ and
$u_2 = \varepsilon_{12}(x_7)$. -/
theorem polyhedralNormalWord_reconstruct_example_one (w : PolyhedralNormalWord)
    (heval : w.genericEval = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then
        MvPolynomial.X ((0 : Fin 3), 1) ^ 2 * MvPolynomial.X ((1 : Fin 3), 10) *
          MvPolynomial.X ((2 : Fin 3), 2) * MvPolynomial.X ((2 : Fin 3), 7)
      else 0) :
    w.u1 = [((0 : Fin 3), 1), ((0 : Fin 3), 1), ((1 : Fin 3), 10), ((2 : Fin 3), 2)] ∧
    w.u2 = .eps1 2 7 := by
  let wExp : PolyhedralNormalWord :=
    { u1 := [((0 : Fin 3), 1), ((0 : Fin 3), 1), ((1 : Fin 3), 10), ((2 : Fin 3), 2)]
      u2 := .eps1 2 7, u1_sorted := by decide, u2_valid := by decide }
  have h01_eq : w.genericEval 0 1 = MvPolynomial.monomial wExp.multideg 1 := by
    rw [heval]; simp only [Matrix.of_apply, and_self, ↓reduceIte, wExp,
      PolyhedralNormalWord.multideg_def, PolyhedralTail.toList_eps1, pairListMultideg_cons,
      pairListMultideg_nil, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, pow_two, one_mul,
      add_zero, add_assoc]
  have h01_ne : w.genericEval 0 1 ≠ 0 := by
    rw [h01_eq]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  cases hu : w.u2 with
  | one => exact absurd (genericEval_one hu).2.2.1 h01_ne
  | eps2 j α => exact absurd (genericEval_eps2 hu).2.2.1 h01_ne
  | eps12 i α j β => exact absurd (genericEval_eps12 hu).2.2.1 h01_ne
  | eps1 j α =>
    have hdeg := multideg_eq_of_monomial_eq ((genericEval_eps1 hu).2.2.1.symm.trans h01_eq)
    have heq := PolyhedralNormalWord.eq_of_u2_tag_of_multideg_eq hdeg
      (Or.inr (Or.inl ⟨j, α, 2, 7, hu, rfl⟩))
    exact ⟨congrArg PolyhedralNormalWord.u1 heq,
      by rw [← hu]; exact congrArg PolyhedralNormalWord.u2 heq⟩

/-- **Explicit reconstruction Example 2 (Section 4)**: if a normal-form monomial
`w : PolyhedralNormalWord` evaluates at generic traceless matrices to
$\begin{pmatrix} a_1^2 b_{10} c_2 c_7 & 0 \\ 0 & 0 \end{pmatrix}$, then necessarily
$u_1 = \varepsilon_{00}(x_1)^2 \varepsilon_{01}(x_{10})$ and
$u_2 = \varepsilon_{12}(x_2)\varepsilon_{22}(x_7)$. -/
theorem polyhedralNormalWord_reconstruct_example_two (w : PolyhedralNormalWord)
    (heval : w.genericEval = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then
        MvPolynomial.X ((0 : Fin 3), 1) ^ 2 * MvPolynomial.X ((1 : Fin 3), 10) *
          MvPolynomial.X ((2 : Fin 3), 2) * MvPolynomial.X ((2 : Fin 3), 7)
      else 0) :
    w.u1 = [((0 : Fin 3), 1), ((0 : Fin 3), 1), ((1 : Fin 3), 10)] ∧
    w.u2 = .eps12 2 2 2 7 := by
  let wExp : PolyhedralNormalWord :=
    { u1 := [((0 : Fin 3), 1), ((0 : Fin 3), 1), ((1 : Fin 3), 10)]
      u2 := .eps12 2 2 2 7, u1_sorted := by decide, u2_valid := by decide }
  have h00_eq : w.genericEval 0 0 = MvPolynomial.monomial wExp.multideg 1 := by
    rw [heval]; simp only [Matrix.of_apply, and_self, ↓reduceIte, wExp,
      PolyhedralNormalWord.multideg_def, PolyhedralTail.toList_eps12, pairListMultideg_cons,
      pairListMultideg_nil, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, pow_two, one_mul,
      add_zero, add_assoc]
  have h00_ne : w.genericEval 0 0 ≠ 0 := by
    rw [h00_eq]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have h11_zero : w.genericEval 1 1 = 0 := by rw [heval]; simp
  cases hu : w.u2 with
  | one =>
    exact absurd h11_zero (by
      rw [(genericEval_one hu).2.1]
      exact MvPolynomial.monomial_eq_zero.not.mpr (pow_ne_zero _ (by norm_num)))
  | eps1 j α => exact absurd (genericEval_eps1 hu).1 h00_ne
  | eps2 j α => exact absurd (genericEval_eps2 hu).1 h00_ne
  | eps12 i α j β =>
    have hdeg := multideg_eq_of_monomial_eq ((genericEval_eps12 hu).1.symm.trans h00_eq)
    have heq := PolyhedralNormalWord.eq_of_u2_tag_of_multideg_eq hdeg
      (Or.inr (Or.inr (Or.inr ⟨i, α, j, β, 2, 2, 2, 7, hu, rfl⟩)))
    exact ⟨congrArg PolyhedralNormalWord.u1 heq,
      by rw [← hu]; exact congrArg PolyhedralNormalWord.u2 heq⟩

end LinearIndependence

/-! ### 2. Main Basis Theorems (Theorem 20) -/

section MainTheorems

/-- **Basis of weak $G$-identities for simple $\mathfrak{sl}_2(\mathbb{C})$-actions**: for any
finite group $G$ acting via $\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$ such that
$\mathfrak{sl}_2(\mathbb{C})$ is an irreducible $\mathbb{C}G$-module, there exist matrix units
$\varepsilon_{ij} \in \mathbb{C}G$ ($i, j \in \mathrm{Fin}\,3$) acting on
$\mathfrak{sl}_2(\mathbb{C})$ as the canonical basis matrix units in
`sl2StdBasis` such that `polyhedralBasis G ε` is a basis of the
weak $G$-identities of $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$. -/
theorem weakGTIdeal_eq_polyhedralBasis_of_isSimpleModule {G : Type*} [Group G] [Finite G]
    (φ : G →* PGL(2, ℂ)) [IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule] :
    ∃ ε : Fin 3 → Fin 3 → ℂ[G],
      (∀ i j k : Fin 3,
        (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
          if j = k then sl2StdBasis i else 0) ∧
      Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
        FreeAlgebra.weakGTIdealSpan ℂ (polyhedralBasis G ε) := by
  obtain ⟨e, ε, _, _, _, _, hact, _, hsum, _, hideal⟩ := exists_wedderburn_matrixUnits_sl2 φ
  refine ⟨ε, hact, Algebra.weakGTIdeal_eq_weakGTIdealSpan_of_span_quotient
    (pglConjHom_mem_sl2_isGInvariant φ) (polyhedralBasis_subset_weakGTIdeal φ hact)
    (B := polyhedralNormalSet ε) ?_ ?_⟩
  · intro f
    obtain ⟨c, hc⟩ := exists_sub_finsupp_polyhedralNormalWord_mem e ε hsum hideal f
    let cB : polyhedralNormalSet ε →₀ ℂ := c.sum fun w r ↦ Finsupp.single ⟨w.toPoly ε, w, rfl⟩ r
    have hsum_eq : ∑ b ∈ cB.support, cB b • b.1 = c.sum fun w r ↦ r • w.toPoly ε := by
      let evalLin : (polyhedralNormalSet ε →₀ ℂ) →ₗ[ℂ] FreeAlgebra ℂ (ℕ × G) :=
        Finsupp.linearCombination ℂ Subtype.val
      change evalLin cB = _
      simp only [cB, Finsupp.sum, map_sum, evalLin, Finsupp.linearCombination_single]
    exact ⟨cB, hsum_eq ▸ hc⟩
  · intro cB hcB
    classical
    let pre : polyhedralNormalSet ε → PolyhedralNormalWord := fun b ↦ Classical.choose b.2
    have hpre : ∀ b : polyhedralNormalSet ε, (pre b).toPoly ε = b.1 :=
      fun b ↦ Classical.choose_spec b.2
    let c : PolyhedralNormalWord →₀ ℂ := cB.sum fun b r ↦ Finsupp.single (pre b) r
    have hsum_eq : c.sum (fun w r ↦ r • w.toPoly ε) = ∑ b ∈ cB.support, cB b • b.1 := by
      let evalLin : (PolyhedralNormalWord →₀ ℂ) →ₗ[ℂ] FreeAlgebra ℂ (ℕ × G) :=
        Finsupp.linearCombination ℂ (PolyhedralNormalWord.toPoly ε)
      change evalLin c = _
      simp only [c, Finsupp.sum, map_sum, evalLin, Finsupp.linearCombination_single]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hpre b]
    have hc0 := finsupp_polyhedralNormalWord_eq_zero_of_mem φ hact (hsum_eq ▸ hcB)
    ext ⟨p, hp⟩
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have hinj : Function.Injective pre := fun b₁ b₂ h ↦
      Subtype.ext (by rw [← hpre b₁, ← hpre b₂, h])
    have hcoeff : c (pre ⟨p, hp⟩) = cB ⟨p, hp⟩ := by
      simp only [c, Finsupp.sum]
      rw [Finset.sum_apply']
      simp only [Finsupp.single_apply]
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun b _ hne ↦ by
        split_ifs with heq
        · exact absurd (hinj heq) hne
        · rfl) (fun hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot])]
      simp
    rw [← hcoeff, hc0, Finsupp.coe_zero, Pi.zero_apply]

/-- **Theorem 20 (Basis of weak $G$-identities for $A_4$, $S_4$, and $A_5$)**: whenever $G$ is
isomorphic to $A_4$, $S_4$, or $A_5$ and acts faithfully via
$\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$, there exist matrix units
$\varepsilon_{ij} \in \mathbb{C}G$ ($i, j \in \mathrm{Fin}\,3$) acting on
$\mathfrak{sl}_2(\mathbb{C})$ as the canonical basis matrix units in
`sl2StdBasis` such that the eight families in
`polyhedralBasis G ε` form a basis of the weak $G$-identities of
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$. -/
theorem weakGTIdeal_eq_polyhedralBasis_of_faithful_polyhedral {G : Type*} [Group G]
    (φ : G →* PGL(2, ℂ)) (hφ : Function.Injective φ)
    (hG : Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
          Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
          Nonempty (G ≃* alternatingGroup (Fin 5))) :
    ∃ ε : Fin 3 → Fin 3 → ℂ[G],
      (∀ i j k : Fin 3,
        (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
          if j = k then sl2StdBasis i else 0) ∧
      Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
        FreeAlgebra.weakGTIdealSpan ℂ (polyhedralBasis G ε) := by
  have hfin : Finite G := by
    rcases hG with ⟨e⟩ | ⟨e⟩ | ⟨e⟩
    · rcases e with ⟨f⟩; exact Finite.of_equiv _ f.symm.toEquiv
    · rcases e with ⟨f⟩; exact Finite.of_equiv _ f.symm.toEquiv
    · rcases e with ⟨f⟩; exact Finite.of_equiv _ f.symm.toEquiv
  have hsimple : IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule :=
    sl2_isSimpleModule_of_faithful_polyhedral hφ hG
  exact weakGTIdeal_eq_polyhedralBasis_of_isSimpleModule φ

end MainTheorems

end Papers.arxiv_2402_13986
