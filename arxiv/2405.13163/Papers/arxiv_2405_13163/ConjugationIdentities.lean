module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Işıl Arda Kösal, Murat
   Tosun, "Padovan and Perrin Hyperbolic Spinors", arXiv:2405.13163 (v1),
   https://arxiv.org/abs/2405.13163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_13163.Basic

/-!
# Conjugation and Mate Identities for Padovan and Perrin Hyperbolic Spinors

This module formalizes Theorems 2 through 12 (`th-2` through `th-8`) from Section 3 of
İşbilir, Kösal, and Tosun (*Padovan and Perrin Hyperbolic Spinors*, `arXiv:2405.13163v1`),
governing linear combinations of Padovan and Perrin hyperbolic spinors (`ψₙ`, `φₙ`) with their
split-quaternion conjugates (`ψₙ*`, `φₙ*`), ordinary hyperbolic conjugates (`ψ̄ₙ`, `φ̄ₙ`),
Cartan hyperbolic conjugates (`ψ̃ₙ`, `φ̃ₙ`), and hyperbolic mates (`ψ̌ₙ`, `φ̌ₙ`).

Where the source preprint contains sign or index misprints (documented with counterexamples in
`README.md#formalization-notes`), the exact mathematically valid identities are proved here.
-/

public section

namespace Papers.arxiv_2405_13163

open Matrix

section ConjugationIdentities

variable (R : Type*) [CommRing R]

private lemma rec_sub_two_eq_neg_prev {u : ℤ → ℤ}
    (hu : ∀ k : ℤ, u (k + 3) = u (k + 1) + u k) (n : ℤ) :
    (u n : R) - (u (n + 2) : R) = -(u (n - 1) : R) := by
  have h := hu (n - 1)
  have e3 : n - 1 + 3 = n + 2 := by omega
  have e1 : n - 1 + 1 = n := by omega
  rw [e3, e1] at h
  have h' : (u (n + 2) : R) = (u n : R) + (u (n - 1) : R) := by
    rw [h]; push_cast; rfl
  linear_combination -h'

private lemma rec_three_sub_one_eq {u : ℤ → ℤ}
    (hu : ∀ k : ℤ, u (k + 3) = u (k + 1) + u k) (n : ℤ) :
    (u (n + 3) : R) - (u (n + 1) : R) = (u n : R) := by
  have h' : (u (n + 3) : R) = (u (n + 1) : R) + (u n : R) := by
    rw [hu n]; push_cast; rfl
  linear_combination h'

private lemma rec_zero_add_one_eq_three {u : ℤ → ℤ}
    (hu : ∀ k : ℤ, u (k + 3) = u (k + 1) + u k) (n : ℤ) :
    (u n : R) + (u (n + 1) : R) = (u (n + 3) : R) := by
  have h' : (u (n + 3) : R) = (u (n + 1) : R) + (u n : R) := by
    rw [hu n]; push_cast; rfl
  linear_combination -h'

private lemma rec_two_add_three_eq_five {u : ℤ → ℤ}
    (hu : ∀ k : ℤ, u (k + 3) = u (k + 1) + u k) (n : ℤ) :
    (u (n + 2) : R) + (u (n + 3) : R) = (u (n + 5) : R) := by
  have h := hu (n + 2)
  have e5 : n + 2 + 3 = n + 5 := by omega
  have e3 : n + 2 + 1 = n + 3 := by omega
  rw [e5, e3] at h
  have h' : (u (n + 5) : R) = (u (n + 3) : R) + (u (n + 2) : R) := by
    rw [h]; push_cast; rfl
  linear_combination -h'

private lemma rec_one_add_two_eq_four {u : ℤ → ℤ}
    (hu : ∀ k : ℤ, u (k + 3) = u (k + 1) + u k) (n : ℤ) :
    (u (n + 1) : R) + (u (n + 2) : R) = (u (n + 4) : R) := by
  have h := hu (n + 1)
  have e4 : n + 1 + 3 = n + 4 := by omega
  have e2 : n + 1 + 1 = n + 2 := by omega
  rw [e4, e2] at h
  have h' : (u (n + 4) : R) = (u (n + 2) : R) + (u (n + 1) : R) := by
    rw [h]; push_cast; rfl
  linear_combination -h'

/-! ### Theorem 2 (`th-2`) -/

/-- General structural relations between ordinary conjugate, mate, and Cartan conjugate
for any hyperbolic spinor $\psi \in \mathbb{S}$ (Theorem 2). -/
theorem conjSpinor_eq_spinorC_mulVec_mateSpinor (ψ : HyperbolicSpinor R) :
    conjSpinor ψ = (spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R)).mulVec (mateSpinor ψ) := by
  funext i; fin_cases i <;> simp

theorem mateSpinor_eq_neg_hypJ_smul_cartanConjSpinor (ψ : HyperbolicSpinor R) :
    mateSpinor ψ = (-(hypJ : SplitComplex R)) • cartanConjSpinor ψ := by
  funext i; fin_cases i <;> simp [← mul_assoc]

theorem conjSpinor_eq_neg_hypJ_smul_spinorC_mulVec_cartanConjSpinor (ψ : HyperbolicSpinor R) :
    conjSpinor ψ =
      (-(hypJ : SplitComplex R)) •
        ((spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R)).mulVec (cartanConjSpinor ψ)) := by
  rw [conjSpinor_eq_spinorC_mulVec_mateSpinor, mateSpinor_eq_neg_hypJ_smul_cartanConjSpinor,
    Matrix.mulVec_smul]

/-- Theorem 2 (a)–(f) specialized to $\psi_n$ and $\phi_n$. -/
theorem padovanSpinor_th2 (n : ℤ) :
    conjSpinor (padovanSpinorZ R n) =
      (spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R)).mulVec
        (mateSpinor (padovanSpinorZ R n)) ∧
    mateSpinor (padovanSpinorZ R n) =
      (-(hypJ : SplitComplex R)) • cartanConjSpinor (padovanSpinorZ R n) ∧
    conjSpinor (padovanSpinorZ R n) =
      (-(hypJ : SplitComplex R)) •
        ((spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R)).mulVec
          (cartanConjSpinor (padovanSpinorZ R n))) :=
  ⟨conjSpinor_eq_spinorC_mulVec_mateSpinor R _,
   mateSpinor_eq_neg_hypJ_smul_cartanConjSpinor R _,
   conjSpinor_eq_neg_hypJ_smul_spinorC_mulVec_cartanConjSpinor R _⟩

theorem perrinSpinor_th2 (n : ℤ) :
    conjSpinor (perrinSpinorZ R n) =
      (spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R)).mulVec
        (mateSpinor (perrinSpinorZ R n)) ∧
    mateSpinor (perrinSpinorZ R n) =
      (-(hypJ : SplitComplex R)) • cartanConjSpinor (perrinSpinorZ R n) ∧
    conjSpinor (perrinSpinorZ R n) =
      (-(hypJ : SplitComplex R)) •
        ((spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R)).mulVec
          (cartanConjSpinor (perrinSpinorZ R n))) :=
  ⟨conjSpinor_eq_spinorC_mulVec_mateSpinor R _,
   mateSpinor_eq_neg_hypJ_smul_cartanConjSpinor R _,
   conjSpinor_eq_neg_hypJ_smul_spinorC_mulVec_cartanConjSpinor R _⟩

/-! ### Theorem 3 (`th-3`) -/

/-- Theorem 3 (a), (c) for Padovan hyperbolic spinors. -/
theorem padovanSpinor_add_quatConj (n : ℤ) :
    padovanSpinorZ R n + padovanSpinorQuatConjZ R n =
      mkSpinor (mkHyp (2 * (padovanZ n : R)) 0) 0 := by
  rw [padovanSpinorZ_eq, padovanSpinorQuatConjZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add,
    ← mkHyp_zero]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem padovanSpinor_sub_quatConj (n : ℤ) :
    padovanSpinorZ R n - padovanSpinorQuatConjZ R n =
      (2 : R) • mkSpinor (mkHyp 0 (padovanZ (n + 3) : R))
        (mkHyp (-(padovanZ (n + 1) : R)) (padovanZ (n + 2) : R)) := by
  rw [padovanSpinorZ_eq, padovanSpinorQuatConjZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub,
    rsmul_mkSpinor, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-- Theorem 3 (b), (d) for Perrin hyperbolic spinors. -/
theorem perrinSpinor_add_quatConj (n : ℤ) :
    perrinSpinorZ R n + perrinSpinorQuatConjZ R n =
      mkSpinor (mkHyp (2 * (perrinZ n : R)) 0) 0 := by
  rw [perrinSpinorZ_eq, perrinSpinorQuatConjZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add,
    ← mkHyp_zero]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem perrinSpinor_sub_quatConj (n : ℤ) :
    perrinSpinorZ R n - perrinSpinorQuatConjZ R n =
      (2 : R) • mkSpinor (mkHyp 0 (perrinZ (n + 3) : R))
        (mkHyp (-(perrinZ (n + 1) : R)) (perrinZ (n + 2) : R)) := by
  rw [perrinSpinorZ_eq, perrinSpinorQuatConjZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub,
    rsmul_mkSpinor, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-! ### Theorem 4 (`th-4`) -/

/-- Theorem 4 (a), (c) for Padovan hyperbolic spinors. -/
theorem padovanSpinor_add_conj (n : ℤ) :
    padovanSpinorZ R n + conjSpinor (padovanSpinorZ R n) =
      (2 : R) • mkSpinor (mkHyp (padovanZ n : R) 0) (mkHyp (-(padovanZ (n + 1) : R)) 0) := by
  rw [conjSpinor_padovanSpinorZ, padovanSpinorZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add,
    rsmul_mkSpinor, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem padovanSpinor_sub_conj (n : ℤ) :
    padovanSpinorZ R n - conjSpinor (padovanSpinorZ R n) =
      ((2 : SplitComplex R) * hypJ) •
        mkSpinor (mkHyp (padovanZ (n + 3) : R) 0) (mkHyp (padovanZ (n + 2) : R) 0) := by
  rw [conjSpinor_padovanSpinorZ, padovanSpinorZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub,
    smul_mkSpinor]
  have hmul : ∀ a : R, ((2 : SplitComplex R) * hypJ) * mkHyp a 0 = mkHyp 0 (2 * a) := fun a => by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp [two_mul]
    · simp [two_mul]; ring
  rw [hmul, hmul]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-- Theorem 4 (b), (d) for Perrin hyperbolic spinors. -/
theorem perrinSpinor_add_conj (n : ℤ) :
    perrinSpinorZ R n + conjSpinor (perrinSpinorZ R n) =
      (2 : R) • mkSpinor (mkHyp (perrinZ n : R) 0) (mkHyp (-(perrinZ (n + 1) : R)) 0) := by
  rw [conjSpinor_perrinSpinorZ, perrinSpinorZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add,
    rsmul_mkSpinor, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem perrinSpinor_sub_conj (n : ℤ) :
    perrinSpinorZ R n - conjSpinor (perrinSpinorZ R n) =
      ((2 : SplitComplex R) * hypJ) •
        mkSpinor (mkHyp (perrinZ (n + 3) : R) 0) (mkHyp (perrinZ (n + 2) : R) 0) := by
  rw [conjSpinor_perrinSpinorZ, perrinSpinorZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub,
    smul_mkSpinor]
  have hmul : ∀ a : R, ((2 : SplitComplex R) * hypJ) * mkHyp a 0 = mkHyp 0 (2 * a) := fun a => by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp [two_mul]
    · simp [two_mul]; ring
  rw [hmul, hmul]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-! ### Theorem 5 (`th-5-1`) -/

/-- Theorem 5 (a), (c) for Padovan hyperbolic spinors. -/
theorem padovanSpinor_add_cartanConj (n : ℤ) :
    padovanSpinorZ R n + cartanConjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (-(padovanZ (n - 1) : R)) (padovanZ n : R))
        (mkHyp (padovanZ n : R) (padovanZ (n - 1) : R)) := by
  rw [cartanConjSpinor_padovanSpinorZ, padovanSpinorZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_sub_two_eq_neg_prev R padovanZ_recurrence n
  have h2 := rec_three_sub_one_eq R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by linear_combination h2))
    (mkHyp_ext (by linear_combination h2) (by linear_combination -h1))

theorem padovanSpinor_sub_cartanConj (n : ℤ) :
    padovanSpinorZ R n - cartanConjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ n : R) + padovanZ (n + 2))
        ((padovanZ (n + 3) : R) + padovanZ (n + 1)))
        (mkHyp (-(padovanZ (n + 1) : R) - padovanZ (n + 3))
          ((padovanZ (n + 2) : R) + padovanZ n)) := by
  rw [cartanConjSpinor_padovanSpinorZ, padovanSpinorZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-- Theorem 5 (b), (d) for Perrin hyperbolic spinors. -/
theorem perrinSpinor_add_cartanConj (n : ℤ) :
    perrinSpinorZ R n + cartanConjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (-(perrinZ (n - 1) : R)) (perrinZ n : R))
        (mkHyp (perrinZ n : R) (perrinZ (n - 1) : R)) := by
  rw [cartanConjSpinor_perrinSpinorZ, perrinSpinorZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_sub_two_eq_neg_prev R perrinZ_recurrence n
  have h2 := rec_three_sub_one_eq R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by linear_combination h2))
    (mkHyp_ext (by linear_combination h2) (by linear_combination -h1))

theorem perrinSpinor_sub_cartanConj (n : ℤ) :
    perrinSpinorZ R n - cartanConjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ n : R) + perrinZ (n + 2))
        ((perrinZ (n + 3) : R) + perrinZ (n + 1)))
        (mkHyp (-(perrinZ (n + 1) : R) - perrinZ (n + 3))
          ((perrinZ (n + 2) : R) + perrinZ n)) := by
  rw [cartanConjSpinor_perrinSpinorZ, perrinSpinorZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-! ### Theorem 6 (`th-5`) -/

/-- Theorem 6 (a), (c) for Padovan hyperbolic spinors. -/
theorem padovanSpinor_add_mate (n : ℤ) :
    padovanSpinorZ R n + mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (padovanZ (n + 3) : R) (padovanZ (n + 5) : R))
        (mkHyp (-(padovanZ (n + 1) : R) + padovanZ n)
          ((padovanZ (n + 2) : R) - padovanZ (n + 3))) := by
  rw [mateSpinor_padovanSpinorZ, padovanSpinorZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_zero_add_one_eq_three R padovanZ_recurrence n
  have h2 := rec_two_add_three_eq_five R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by linear_combination h2))
    (mkHyp_ext (by ring) (by ring))

theorem padovanSpinor_sub_mate (n : ℤ) :
    padovanSpinorZ R n - mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ n : R) - padovanZ (n + 1))
        ((padovanZ (n + 3) : R) - padovanZ (n + 2)))
        (mkHyp (-(padovanZ (n + 3) : R)) (padovanZ (n + 5) : R)) := by
  rw [mateSpinor_padovanSpinorZ, padovanSpinorZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  have h1 := rec_zero_add_one_eq_three R padovanZ_recurrence n
  have h2 := rec_two_add_three_eq_five R padovanZ_recurrence n
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring))
    (mkHyp_ext (by linear_combination -h1) (by linear_combination h2))

/-- Theorem 6 (b), (d) for Perrin hyperbolic spinors. -/
theorem perrinSpinor_add_mate (n : ℤ) :
    perrinSpinorZ R n + mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (perrinZ (n + 3) : R) (perrinZ (n + 5) : R))
        (mkHyp (-(perrinZ (n + 1) : R) + perrinZ n)
          ((perrinZ (n + 2) : R) - perrinZ (n + 3))) := by
  rw [mateSpinor_perrinSpinorZ, perrinSpinorZ_eq, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_zero_add_one_eq_three R perrinZ_recurrence n
  have h2 := rec_two_add_three_eq_five R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by linear_combination h2))
    (mkHyp_ext (by ring) (by ring))

theorem perrinSpinor_sub_mate (n : ℤ) :
    perrinSpinorZ R n - mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ n : R) - perrinZ (n + 1))
        ((perrinZ (n + 3) : R) - perrinZ (n + 2)))
        (mkHyp (-(perrinZ (n + 3) : R)) (perrinZ (n + 5) : R)) := by
  rw [mateSpinor_perrinSpinorZ, perrinSpinorZ_eq, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  have h1 := rec_zero_add_one_eq_three R perrinZ_recurrence n
  have h2 := rec_two_add_three_eq_five R perrinZ_recurrence n
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring))
    (mkHyp_ext (by linear_combination -h1) (by linear_combination h2))

/-! ### Theorem 7 (`th-6`) -/

/-- Theorem 7 (a), (c) for Padovan hyperbolic spinors (with exact sign `-P_{n+2} j`). -/
theorem padovanSpinor_quatConj_add_conj (n : ℤ) :
    padovanSpinorQuatConjZ R n + conjSpinor (padovanSpinorZ R n) =
      (2 : R) • mkSpinor (mkHyp (padovanZ n : R) (-(padovanZ (n + 3) : R)))
        (mkHyp 0 (-(padovanZ (n + 2) : R))) := by
  rw [padovanSpinorQuatConjZ_eq, conjSpinor_padovanSpinorZ, mkSpinor_add, mkHyp_add, mkHyp_add,
    rsmul_mkSpinor, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem padovanSpinor_quatConj_sub_conj (n : ℤ) :
    padovanSpinorQuatConjZ R n - conjSpinor (padovanSpinorZ R n) =
      (2 : R) • mkSpinor 0 (mkHyp (padovanZ (n + 1) : R) 0) := by
  rw [padovanSpinorQuatConjZ_eq, conjSpinor_padovanSpinorZ, mkSpinor_sub, mkHyp_sub, mkHyp_sub,
    rsmul_mkSpinor, ← mkHyp_zero, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-- Theorem 7 (b), (d) for Perrin hyperbolic spinors (with exact sign `-R_{n+2} j`). -/
theorem perrinSpinor_quatConj_add_conj (n : ℤ) :
    perrinSpinorQuatConjZ R n + conjSpinor (perrinSpinorZ R n) =
      (2 : R) • mkSpinor (mkHyp (perrinZ n : R) (-(perrinZ (n + 3) : R)))
        (mkHyp 0 (-(perrinZ (n + 2) : R))) := by
  rw [perrinSpinorQuatConjZ_eq, conjSpinor_perrinSpinorZ, mkSpinor_add, mkHyp_add, mkHyp_add,
    rsmul_mkSpinor, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem perrinSpinor_quatConj_sub_conj (n : ℤ) :
    perrinSpinorQuatConjZ R n - conjSpinor (perrinSpinorZ R n) =
      (2 : R) • mkSpinor 0 (mkHyp (perrinZ (n + 1) : R) 0) := by
  rw [perrinSpinorQuatConjZ_eq, conjSpinor_perrinSpinorZ, mkSpinor_sub, mkHyp_sub, mkHyp_sub,
    rsmul_mkSpinor, ← mkHyp_zero, rsmul_mkHyp, rsmul_mkHyp]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-! ### Theorem 8 (`th-6-1`) -/

/-- Theorem 8 (a), (c) for Padovan hyperbolic spinors. -/
theorem padovanSpinor_quatConj_add_cartanConj (n : ℤ) :
    padovanSpinorQuatConjZ R n + cartanConjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ n : R) - padovanZ (n + 2))
        (-((padovanZ (n + 3) : R) + padovanZ (n + 1))))
        (mkHyp ((padovanZ (n + 1) : R) + padovanZ (n + 3))
          (-((padovanZ (n + 2) : R) + padovanZ n))) := by
  rw [padovanSpinorQuatConjZ_eq, cartanConjSpinor_padovanSpinorZ, mkSpinor_add, mkHyp_add,
    mkHyp_add]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem padovanSpinor_quatConj_sub_cartanConj (n : ℤ) :
    padovanSpinorQuatConjZ R n - cartanConjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ n : R) + padovanZ (n + 2))
        (-((padovanZ (n + 3) : R) - padovanZ (n + 1))))
        (mkHyp ((padovanZ (n + 1) : R) - padovanZ (n + 3))
          (-((padovanZ (n + 2) : R) - padovanZ n))) := by
  rw [padovanSpinorQuatConjZ_eq, cartanConjSpinor_padovanSpinorZ, mkSpinor_sub, mkHyp_sub,
    mkHyp_sub]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-- Theorem 8 (b), (d) for Perrin hyperbolic spinors. -/
theorem perrinSpinor_quatConj_add_cartanConj (n : ℤ) :
    perrinSpinorQuatConjZ R n + cartanConjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ n : R) - perrinZ (n + 2))
        (-((perrinZ (n + 3) : R) + perrinZ (n + 1))))
        (mkHyp ((perrinZ (n + 1) : R) + perrinZ (n + 3))
          (-((perrinZ (n + 2) : R) + perrinZ n))) := by
  rw [perrinSpinorQuatConjZ_eq, cartanConjSpinor_perrinSpinorZ, mkSpinor_add, mkHyp_add,
    mkHyp_add]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem perrinSpinor_quatConj_sub_cartanConj (n : ℤ) :
    perrinSpinorQuatConjZ R n - cartanConjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ n : R) + perrinZ (n + 2))
        (-((perrinZ (n + 3) : R) - perrinZ (n + 1))))
        (mkHyp ((perrinZ (n + 1) : R) - perrinZ (n + 3))
          (-((perrinZ (n + 2) : R) - perrinZ n))) := by
  rw [perrinSpinorQuatConjZ_eq, cartanConjSpinor_perrinSpinorZ, mkSpinor_sub, mkHyp_sub,
    mkHyp_sub]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-! ### Theorem 9 (`th-7`) -/

/-- Theorem 9 (a), (c) for Padovan hyperbolic spinors (exact component identities, amending
`+P_{n+5} j` in (a) and `+(P_{n+3} - P_{n+2}) j` in (c)). -/
theorem padovanSpinor_quatConj_add_mate (n : ℤ) :
    padovanSpinorQuatConjZ R n + mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (padovanZ (n + 3) : R) ((padovanZ (n + 2) : R) - padovanZ (n + 3)))
        (mkHyp (padovanZ (n + 3) : R) (-(padovanZ (n + 5) : R))) := by
  rw [padovanSpinorQuatConjZ_eq, mateSpinor_padovanSpinorZ, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_zero_add_one_eq_three R padovanZ_recurrence n
  have h2 := rec_two_add_three_eq_five R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by ring))
    (mkHyp_ext (by linear_combination h1) (by linear_combination -h2))

theorem padovanSpinor_quatConj_sub_mate (n : ℤ) :
    padovanSpinorQuatConjZ R n - mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ n : R) - padovanZ (n + 1))
        (-((padovanZ (n + 3) : R) + padovanZ (n + 2))))
        (mkHyp ((padovanZ (n + 1) : R) - padovanZ n)
          ((padovanZ (n + 3) : R) - padovanZ (n + 2))) := by
  rw [padovanSpinorQuatConjZ_eq, mateSpinor_padovanSpinorZ, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-- Theorem 9 (b), (d) for Perrin hyperbolic spinors (exact component identities, amending
`+R_{n+5} j` in (b) and `+(R_{n+3} - R_{n+2}) j` in (d)). -/
theorem perrinSpinor_quatConj_add_mate (n : ℤ) :
    perrinSpinorQuatConjZ R n + mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (perrinZ (n + 3) : R) ((perrinZ (n + 2) : R) - perrinZ (n + 3)))
        (mkHyp (perrinZ (n + 3) : R) (-(perrinZ (n + 5) : R))) := by
  rw [perrinSpinorQuatConjZ_eq, mateSpinor_perrinSpinorZ, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_zero_add_one_eq_three R perrinZ_recurrence n
  have h2 := rec_two_add_three_eq_five R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by ring))
    (mkHyp_ext (by linear_combination h1) (by linear_combination -h2))

theorem perrinSpinor_quatConj_sub_mate (n : ℤ) :
    perrinSpinorQuatConjZ R n - mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ n : R) - perrinZ (n + 1))
        (-((perrinZ (n + 3) : R) + perrinZ (n + 2))))
        (mkHyp ((perrinZ (n + 1) : R) - perrinZ n)
          ((perrinZ (n + 3) : R) - perrinZ (n + 2))) := by
  rw [perrinSpinorQuatConjZ_eq, mateSpinor_perrinSpinorZ, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-! ### Theorem 10 (`th-8-1`) -/

/-- Theorem 10 (a), (c) for Padovan hyperbolic spinors. -/
theorem padovanSpinor_conj_add_cartanConj (n : ℤ) :
    conjSpinor (padovanSpinorZ R n) + cartanConjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (-(padovanZ (n - 1) : R))
        (-((padovanZ (n + 3) : R) + padovanZ (n + 1))))
        (mkHyp (padovanZ n : R) (-((padovanZ (n + 2) : R) + padovanZ n))) := by
  rw [conjSpinor_padovanSpinorZ, cartanConjSpinor_padovanSpinorZ, mkSpinor_add, mkHyp_add,
    mkHyp_add]
  have h1 := rec_sub_two_eq_neg_prev R padovanZ_recurrence n
  have h2 := rec_three_sub_one_eq R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by ring))
    (mkHyp_ext (by linear_combination h2) (by ring))

theorem padovanSpinor_conj_sub_cartanConj (n : ℤ) :
    conjSpinor (padovanSpinorZ R n) - cartanConjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ n : R) + padovanZ (n + 2)) (-(padovanZ n : R)))
        (mkHyp (-(padovanZ (n + 1) : R) - padovanZ (n + 3)) (-(padovanZ (n - 1) : R))) := by
  rw [conjSpinor_padovanSpinorZ, cartanConjSpinor_padovanSpinorZ, mkSpinor_sub, mkHyp_sub,
    mkHyp_sub]
  have h1 := rec_three_sub_one_eq R padovanZ_recurrence n
  have h2 := rec_sub_two_eq_neg_prev R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by ring) (by linear_combination -h1))
    (mkHyp_ext (by ring) (by linear_combination h2))

/-- Theorem 10 (b), (d) for Perrin hyperbolic spinors. -/
theorem perrinSpinor_conj_add_cartanConj (n : ℤ) :
    conjSpinor (perrinSpinorZ R n) + cartanConjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (-(perrinZ (n - 1) : R))
        (-((perrinZ (n + 3) : R) + perrinZ (n + 1))))
        (mkHyp (perrinZ n : R) (-((perrinZ (n + 2) : R) + perrinZ n))) := by
  rw [conjSpinor_perrinSpinorZ, cartanConjSpinor_perrinSpinorZ, mkSpinor_add, mkHyp_add,
    mkHyp_add]
  have h1 := rec_sub_two_eq_neg_prev R perrinZ_recurrence n
  have h2 := rec_three_sub_one_eq R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by ring))
    (mkHyp_ext (by linear_combination h2) (by ring))

theorem perrinSpinor_conj_sub_cartanConj (n : ℤ) :
    conjSpinor (perrinSpinorZ R n) - cartanConjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ n : R) + perrinZ (n + 2)) (-(perrinZ n : R)))
        (mkHyp (-(perrinZ (n + 1) : R) - perrinZ (n + 3)) (-(perrinZ (n - 1) : R))) := by
  rw [conjSpinor_perrinSpinorZ, cartanConjSpinor_perrinSpinorZ, mkSpinor_sub, mkHyp_sub,
    mkHyp_sub]
  have h1 := rec_three_sub_one_eq R perrinZ_recurrence n
  have h2 := rec_sub_two_eq_neg_prev R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by ring) (by linear_combination -h1))
    (mkHyp_ext (by ring) (by linear_combination h2))

/-! ### Theorem 11 (`th-8-2`) -/

/-- Theorem 11 (a), (c) for Padovan hyperbolic spinors (amending `-(P_n + P_{n+3}) j` in (a)
and `P_{n+1} + P_{n+1} j` on `\widetilde{\psi}_n - \check{\psi}_n` in (c)). -/
theorem padovanSpinor_cartanConj_add_mate (n : ℤ) :
    cartanConjSpinor (padovanSpinorZ R n) + mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ (n + 1) : R) - padovanZ (n + 2))
        ((padovanZ (n + 2) : R) - padovanZ (n + 1)))
        (mkHyp ((padovanZ (n + 3) : R) + padovanZ n)
          (-((padovanZ n : R) + padovanZ (n + 3)))) := by
  rw [cartanConjSpinor_padovanSpinorZ, mateSpinor_padovanSpinorZ, mkSpinor_add, mkHyp_add,
    mkHyp_add]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem padovanSpinor_cartanConj_sub_mate (n : ℤ) :
    cartanConjSpinor (padovanSpinorZ R n) - mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (-(padovanZ (n + 4) : R)) (-(padovanZ (n + 4) : R)))
        (mkHyp (padovanZ (n + 1) : R) (padovanZ (n + 1) : R)) := by
  rw [cartanConjSpinor_padovanSpinorZ, mateSpinor_padovanSpinorZ, mkSpinor_sub, mkHyp_sub,
    mkHyp_sub]
  have h1 := rec_one_add_two_eq_four R padovanZ_recurrence n
  have h2 := rec_three_sub_one_eq R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination -h1) (by linear_combination -h1))
    (mkHyp_ext (by linear_combination h2) (by linear_combination h2))

/-- Theorem 11 (b), (d) for Perrin hyperbolic spinors (amending `-(R_n + R_{n+3}) j` in (b)
and `R_{n+1} + R_{n+1} j` on `\widetilde{\phi}_n - \check{\phi}_n` in (d)). -/
theorem perrinSpinor_cartanConj_add_mate (n : ℤ) :
    cartanConjSpinor (perrinSpinorZ R n) + mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ (n + 1) : R) - perrinZ (n + 2))
        ((perrinZ (n + 2) : R) - perrinZ (n + 1)))
        (mkHyp ((perrinZ (n + 3) : R) + perrinZ n)
          (-((perrinZ n : R) + perrinZ (n + 3)))) := by
  rw [cartanConjSpinor_perrinSpinorZ, mateSpinor_perrinSpinorZ, mkSpinor_add, mkHyp_add,
    mkHyp_add]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

theorem perrinSpinor_cartanConj_sub_mate (n : ℤ) :
    cartanConjSpinor (perrinSpinorZ R n) - mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (-(perrinZ (n + 4) : R)) (-(perrinZ (n + 4) : R)))
        (mkHyp (perrinZ (n + 1) : R) (perrinZ (n + 1) : R)) := by
  rw [cartanConjSpinor_perrinSpinorZ, mateSpinor_perrinSpinorZ, mkSpinor_sub, mkHyp_sub,
    mkHyp_sub]
  have h1 := rec_one_add_two_eq_four R perrinZ_recurrence n
  have h2 := rec_three_sub_one_eq R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination -h1) (by linear_combination -h1))
    (mkHyp_ext (by linear_combination h2) (by linear_combination h2))

/-! ### Theorem 12 (`th-8`) -/

/-- Theorem 12 (a), (c) for Padovan hyperbolic spinors (exact component identities). -/
theorem padovanSpinor_conj_sub_mate (n : ℤ) :
    conjSpinor (padovanSpinorZ R n) - mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp ((padovanZ n : R) - padovanZ (n + 1)) (-(padovanZ (n + 5) : R)))
        (mkHyp (-(padovanZ (n + 3) : R)) ((padovanZ (n + 3) : R) - padovanZ (n + 2))) := by
  rw [conjSpinor_padovanSpinorZ, mateSpinor_padovanSpinorZ, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  have h2 := rec_two_add_three_eq_five R padovanZ_recurrence n
  have h3 := rec_zero_add_one_eq_three R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by ring) (by linear_combination -h2))
    (mkHyp_ext (by linear_combination -h3) (by ring))

theorem padovanSpinor_conj_add_mate (n : ℤ) :
    conjSpinor (padovanSpinorZ R n) + mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (padovanZ (n + 3) : R) ((padovanZ (n + 2) : R) - padovanZ (n + 3)))
        (mkHyp ((padovanZ n : R) - padovanZ (n + 1)) (-(padovanZ (n + 5) : R))) := by
  rw [conjSpinor_padovanSpinorZ, mateSpinor_padovanSpinorZ, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_zero_add_one_eq_three R padovanZ_recurrence n
  have h4 := rec_two_add_three_eq_five R padovanZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by ring))
    (mkHyp_ext (by ring) (by linear_combination -h4))

/-- Theorem 12 (b), (d) for Perrin hyperbolic spinors (exact component identities). -/
theorem perrinSpinor_conj_sub_mate (n : ℤ) :
    conjSpinor (perrinSpinorZ R n) - mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp ((perrinZ n : R) - perrinZ (n + 1)) (-(perrinZ (n + 5) : R)))
        (mkHyp (-(perrinZ (n + 3) : R)) ((perrinZ (n + 3) : R) - perrinZ (n + 2))) := by
  rw [conjSpinor_perrinSpinorZ, mateSpinor_perrinSpinorZ, mkSpinor_sub, mkHyp_sub, mkHyp_sub]
  have h2 := rec_two_add_three_eq_five R perrinZ_recurrence n
  have h3 := rec_zero_add_one_eq_three R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by ring) (by linear_combination -h2))
    (mkHyp_ext (by linear_combination -h3) (by ring))

theorem perrinSpinor_conj_add_mate (n : ℤ) :
    conjSpinor (perrinSpinorZ R n) + mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (perrinZ (n + 3) : R) ((perrinZ (n + 2) : R) - perrinZ (n + 3)))
        (mkHyp ((perrinZ n : R) - perrinZ (n + 1)) (-(perrinZ (n + 5) : R))) := by
  rw [conjSpinor_perrinSpinorZ, mateSpinor_perrinSpinorZ, mkSpinor_add, mkHyp_add, mkHyp_add]
  have h1 := rec_zero_add_one_eq_three R perrinZ_recurrence n
  have h4 := rec_two_add_three_eq_five R perrinZ_recurrence n
  exact mkSpinor_ext
    (mkHyp_ext (by linear_combination h1) (by ring))
    (mkHyp_ext (by ring) (by linear_combination -h4))

end ConjugationIdentities

end Papers.arxiv_2405_13163
