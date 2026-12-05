module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.SDPICodes

/-!
# Concrete Non-Sparse Codes `C₁` and `C₄`

Formalization of the concrete code examples `C₁` (`d = 3`, `N = 13`, `ms.tex:482–501`) and
`C₄` (`d = 7`, `N = 20`, `η = 6`, `ms.tex:536–550`) of Uy and Gangloff (`arXiv:2410.02407v1`)
under standard Lean axioms:

- `codeC1`: verbatim construction of `C₁`, proofs of `IsQuditCode`, `IsDPI`, `QF1`, `QF2`, `QF3`,
  `CondC3`, and `CondC4`, together with disproofs of `IsSparse`, `IsSDPI`, `CondC2`, and `IsQECC`
  via the exact nonzero matrix element `⟪S̃^{(0,1)} |0̄⟩, S̃^{(0,1)} |1̄⟩⟫ = 104 / 9`.
- `codeC4`: verbatim construction of `C₄`, proofs of `IsQuditCode`, the `η = 6` phase eigenrelation
  `codeC4_opZ_eta`, `IsDPI`, `QF1`, `QF2`, `QF3`, `CondC3`, and `CondC4`, together with disproofs
  of `IsSparse`, `IsSDPI`, `CondC1`, and `IsQECC` via the exact nonzero matrix element
  `⟪|0̄⟩, S̃^{(0,1)} |1̄⟩⟫ = 120 / 49`.

## Formalization Notes

- Section V.A (`ms.tex:483–501`) presents `C₁` as an error-correcting SDPI code, but `(3, 5, 5)`
  and its shift `(5, 3, 5)` have `ℓ¹`-distance `4 ≤ 4`, violating sparsity (`codeC1_not_isSparse`)
  and yielding `⟪S̃^{(0,1)} |0̄⟩, S̃^{(0,1)} |1̄⟩⟫ = 104 / 9 ≠ 0` (`codeC1_not_isQECC`).
- Section V.C (`ms.tex:545–550`) presents `C₄` as an error-correcting SDPI code, but
  `(2, 3, 3, 3, 3, 3, 3)` and its shift `(3, 2, 3, 3, 3, 3, 3)` have `ℓ¹`-distance `2 ≤ 4`,
  violating sparsity (`codeC4_not_isSparse`) and yielding `⟪|0̄⟩, S̃^{(0,1)} |1̄⟩⟫ = 120 / 49 ≠ 0`
  (`codeC4_not_isQECC`).
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Section 1: Private arithmetic and orbit helpers -/

private theorem sum_zmod3 {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ ξ : ZMod 3, f ξ = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private theorem prod_zmod3 {α : Type*} [CommMonoid α] (f : ZMod 3 → α) :
    ∏ ξ : ZMod 3, f ξ = f 0 * f 1 * f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc]

private theorem sum_zmod7 {α : Type*} [AddCommMonoid α] (f : ZMod 7 → α) :
    ∑ ξ : ZMod 7, f ξ = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

private theorem prod_zmod7 {α : Type*} [CommMonoid α] (f : ZMod 7 → α) :
    ∏ ξ : ZMod 7, f ξ = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 := by
  rw [show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

private theorem multinomial_permWeight {d N : ℕ} [NeZero d] (σ : Equiv.Perm (ZMod d))
    (u : WeightVec d N) :
    Nat.multinomial Finset.univ (permWeight σ u).1 = Nat.multinomial Finset.univ u.1 := by
  have h1 := Nat.multinomial_spec Finset.univ (permWeight σ u).1
  have h2 := Nat.multinomial_spec Finset.univ u.1
  rw [(permWeight σ u).2] at h1
  rw [u.2] at h2
  have hprod : ∏ ξ : ZMod d, ((permWeight σ u).1 ξ).factorial =
      ∏ ξ : ZMod d, (u.1 ξ).factorial := by
    simp_rw [permWeight_apply]
    exact Equiv.prod_comp σ (fun ξ => (u.1 ξ).factorial)
  rw [hprod] at h1
  exact Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos fun ξ _ => Nat.factorial_pos (u.1 ξ)) (h1.trans h2.symm)

private theorem multinomial_eq_of_mem_orbitR {d N : ℕ} [NeZero d] {u w : WeightVec d N}
    (hw : w ∈ orbitR u) :
    Nat.multinomial Finset.univ w.1 = Nat.multinomial Finset.univ u.1 := by
  obtain ⟨σ, _, rfl⟩ := (permRel_iff u w).mp (mem_orbitR_iff.mp hw)
  exact multinomial_permWeight σ u

private theorem orbitR_eq_singleton_of_const_nz {d N : ℕ} [NeZero d] (u : WeightVec d N)
    (hconst : ∀ i j : ZMod d, i ≠ 0 → j ≠ 0 → u.1 i = u.1 j) :
    orbitR u = {u} := by
  ext w
  rw [mem_orbitR_iff, permRel_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ0, rfl⟩
    ext ξ; rw [permWeight_apply]
    by_cases hξ : ξ = 0
    · subst hξ; rw [hσ0]
    · exact hconst (σ ξ) ξ (fun h => hξ (σ.injective (h.trans hσ0.symm))) hξ
  · intro h; subst h; exact ⟨1, rfl, (permWeight_one w).symm⟩

private theorem smul_dpiVec_eq_sum_symUnitVec {d N : ℕ} [NeZero d] (α : ℂ) (u : WeightVec d N) :
    α • dpiVec u = ∑ w ∈ orbitR u,
      (α * (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)) • symUnitVec w := by
  rw [dpiVec_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [symBasisVec_eq_smul_symUnitVec, multinomial_eq_of_mem_orbitR hw, smul_smul]

private theorem normSq_real_mul_sqrt (r : ℝ) {m : ℕ} :
    Complex.normSq (((r : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ)) = r ^ 2 * (m : ℝ) := by
  rw [← Complex.ofReal_mul, Complex.normSq_ofReal]
  have hm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg m)
  calc
    (r * Real.sqrt (m : ℝ)) * (r * Real.sqrt (m : ℝ))
        = r ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
    _ = r ^ 2 * (m : ℝ) := by rw [hm]

private theorem l1Dist_ge_coord {d N : ℕ} [NeZero d] (u v : WeightVec d N) (ξ : ZMod d) :
    Int.natAbs ((u.1 ξ : ℤ) - (v.1 ξ : ℤ)) ≤ l1Dist u v := by
  rw [l1Dist_def]
  exact Finset.single_le_sum (f := fun x => Int.natAbs ((u.1 x : ℤ) - (v.1 x : ℤ)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ξ)

/-! ### Section 2: Concrete qutrit code `C₁` (`d = 3`, `N = 13`) -/

/-- Weight vector `(13, 0, 0)` for the qutrit code `C₁`. -/
def weightC1_13_0_0 : WeightVec 3 13 :=
  ⟨fun ξ => if ξ = 0 then 13 else 0, by rw [sum_zmod3]; decide⟩

/-- Coordinate evaluation of `weightC1_13_0_0`. -/
@[simp]
theorem weightC1_13_0_0_apply (ξ : ZMod 3) :
    weightC1_13_0_0.1 ξ = if ξ = 0 then 13 else 0 := by rfl

/-- Weight vector `(4, 0, 9)` for the qutrit code `C₁`. -/
def weightC1_4_0_9 : WeightVec 3 13 :=
  ⟨fun ξ => if ξ = 0 then 4 else if ξ = 1 then 0 else 9, by rw [sum_zmod3]; decide⟩

/-- Coordinate evaluation of `weightC1_4_0_9`. -/
@[simp]
theorem weightC1_4_0_9_apply (ξ : ZMod 3) :
    weightC1_4_0_9.1 ξ = if ξ = 0 then 4 else if ξ = 1 then 0 else 9 := by rfl

/-- Weight vector `(3, 5, 5)` for the qutrit code `C₁`. -/
def weightC1_3_5_5 : WeightVec 3 13 :=
  ⟨fun ξ => if ξ = 0 then 3 else 5, by rw [sum_zmod3]; decide⟩

/-- Coordinate evaluation of `weightC1_3_5_5`. -/
@[simp]
theorem weightC1_3_5_5_apply (ξ : ZMod 3) :
    weightC1_3_5_5.1 ξ = if ξ = 0 then 3 else 5 := by rfl

private def weightC1_4_9_0 : WeightVec 3 13 :=
  ⟨fun ξ => if ξ = 0 then 4 else if ξ = 1 then 9 else 0, by rw [sum_zmod3]; decide⟩

private theorem weightC1_4_9_0_apply (ξ : ZMod 3) :
    weightC1_4_9_0.1 ξ = if ξ = 0 then 4 else if ξ = 1 then 9 else 0 := rfl

private theorem multinomial_weightC1_13_0_0 :
    Nat.multinomial Finset.univ weightC1_13_0_0.1 = 1 := by
  have h := Nat.multinomial_spec Finset.univ weightC1_13_0_0.1
  rw [weightC1_13_0_0.2, prod_zmod3, show weightC1_13_0_0.1 0 = 13 by decide,
    show weightC1_13_0_0.1 1 = 0 by decide, show weightC1_13_0_0.1 2 = 0 by decide,
    Nat.factorial_zero, mul_one, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 13) (h.trans (mul_one _).symm)

private theorem multinomial_weightC1_4_0_9 :
    Nat.multinomial Finset.univ weightC1_4_0_9.1 = 715 := by
  have h := Nat.multinomial_spec Finset.univ weightC1_4_0_9.1
  rw [weightC1_4_0_9.2, prod_zmod3, show weightC1_4_0_9.1 0 = 4 by decide,
    show weightC1_4_0_9.1 1 = 0 by decide, show weightC1_4_0_9.1 2 = 9 by decide] at h
  have hfac : Nat.factorial 4 * Nat.factorial 0 * Nat.factorial 9 * 715 = Nat.factorial 13 := by
    norm_num [Nat.factorial]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) (h.trans hfac.symm)

private theorem multinomial_weightC1_3_5_5 :
    Nat.multinomial Finset.univ weightC1_3_5_5.1 = 72072 := by
  have h := Nat.multinomial_spec Finset.univ weightC1_3_5_5.1
  rw [weightC1_3_5_5.2, prod_zmod3, show weightC1_3_5_5.1 0 = 3 by decide,
    show weightC1_3_5_5.1 1 = 5 by decide, show weightC1_3_5_5.1 2 = 5 by decide] at h
  have hfac : Nat.factorial 3 * Nat.factorial 5 * Nat.factorial 5 * 72072 = Nat.factorial 13 := by
    norm_num [Nat.factorial]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) (h.trans hfac.symm)

private theorem orbitR_weightC1_13_0_0 : orbitR weightC1_13_0_0 = {weightC1_13_0_0} :=
  orbitR_eq_singleton_of_const_nz _ fun i j hi hj => by simp [hi, hj]

private theorem orbitR_weightC1_3_5_5 : orbitR weightC1_3_5_5 = {weightC1_3_5_5} :=
  orbitR_eq_singleton_of_const_nz _ fun i j hi hj => by simp [hi, hj]

private theorem orbitR_weightC1_4_0_9 :
    orbitR weightC1_4_0_9 = {weightC1_4_0_9, weightC1_4_9_0} := by
  ext w
  rw [mem_orbitR_iff, permRel_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ0, rfl⟩
    have hσ1 : σ 1 = 1 ∨ σ 1 = 2 := by
      have hne : σ 1 ≠ 0 := fun h => by
        have := σ.injective (h.trans hσ0.symm); revert this; decide
      have hall : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hall (σ 1) with h0 | h1 | h2
      · exact absurd h0 hne
      · exact Or.inl h1
      · exact Or.inr h2
    have hall : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hσ1 with h1 | h1
    · left; ext ξ; rw [permWeight_apply]
      have h2 : σ 2 = 2 := by
        rcases hall (σ 2) with h20 | h21 | h22
        · exfalso; have := σ.injective (h20.trans hσ0.symm); revert this; decide
        · exfalso; have := σ.injective (h21.trans h1.symm); revert this; decide
        · exact h22
      rcases hall ξ with rfl | rfl | rfl <;> simp [hσ0, h1, h2]
    · right; ext ξ; rw [permWeight_apply]
      have h2 : σ 2 = 1 := by
        rcases hall (σ 2) with h20 | h21 | h22
        · exfalso; have := σ.injective (h20.trans hσ0.symm); revert this; decide
        · exact h21
        · exfalso; have := σ.injective (h22.trans h1.symm); revert this; decide
      rcases hall ξ with rfl | rfl | rfl <;>
        simp only [weightC1_4_0_9_apply, weightC1_4_9_0_apply, hσ0, h1, h2] <;> decide
  · rintro (rfl | rfl)
    · exact ⟨1, rfl, (permWeight_one _).symm⟩
    · refine ⟨Equiv.swap (1 : ZMod 3) 2, by decide, ?_⟩
      ext ξ; rw [permWeight_apply]; fin_cases ξ <;> decide

private noncomputable def psi0C1 : symSpace 3 13 :=
  (((1 / 9 : ℝ) * Real.sqrt (41 / 5) : ℝ) : ℂ) • dpiVec weightC1_13_0_0 +
    ((1 / (9 * Real.sqrt 55) : ℝ) : ℂ) • dpiVec weightC1_4_0_9 +
    ((1 / (18 * Real.sqrt 385) : ℝ) : ℂ) • dpiVec weightC1_3_5_5

private def suppC1 : Finset (WeightVec 3 13) :=
  {weightC1_13_0_0, weightC1_4_0_9, weightC1_4_9_0, weightC1_3_5_5}

private noncomputable def coeffC1 (w : WeightVec 3 13) : ℂ :=
  if w = weightC1_13_0_0 then
    (((1 / 9 : ℝ) * Real.sqrt (41 / 5) : ℝ) : ℂ) * (Real.sqrt (1 : ℝ) : ℂ)
  else if w = weightC1_4_0_9 ∨ w = weightC1_4_9_0 then
    ((1 / (9 * Real.sqrt 55) : ℝ) : ℂ) * (Real.sqrt (715 : ℝ) : ℂ)
  else if w = weightC1_3_5_5 then
    ((1 / (18 * Real.sqrt 385) : ℝ) : ℂ) * (Real.sqrt (72072 : ℝ) : ℂ)
  else 0

private theorem wC1_ne_12 : weightC1_13_0_0 ≠ weightC1_4_0_9 := fun h => by
  have := congrArg (fun w : WeightVec 3 13 => w.1 0) h; simp at this

private theorem wC1_ne_13 : weightC1_13_0_0 ≠ weightC1_4_9_0 := fun h => by
  have := congrArg (fun w : WeightVec 3 13 => w.1 0) h; simp [weightC1_4_9_0_apply] at this

private theorem wC1_ne_14 : weightC1_13_0_0 ≠ weightC1_3_5_5 := fun h => by
  have := congrArg (fun w : WeightVec 3 13 => w.1 0) h; simp at this

private theorem wC1_ne_23 : weightC1_4_0_9 ≠ weightC1_4_9_0 := fun h => by
  have := congrArg (fun w : WeightVec 3 13 => w.1 1) h; simp [weightC1_4_9_0_apply] at this

private theorem wC1_ne_24 : weightC1_4_0_9 ≠ weightC1_3_5_5 := fun h => by
  have := congrArg (fun w : WeightVec 3 13 => w.1 0) h; simp at this

private theorem wC1_ne_34 : weightC1_4_9_0 ≠ weightC1_3_5_5 := fun h => by
  have := congrArg (fun w : WeightVec 3 13 => w.1 0) h; simp [weightC1_4_9_0_apply] at this

private theorem sum_suppC1 {α : Type*} [AddCommMonoid α] (f : WeightVec 3 13 → α) :
    ∑ w ∈ suppC1, f w =
      f weightC1_13_0_0 + f weightC1_4_0_9 + f weightC1_4_9_0 + f weightC1_3_5_5 := by
  dsimp only [suppC1]
  rw [Finset.sum_insert (by simp [wC1_ne_12, wC1_ne_13, wC1_ne_14]),
    Finset.sum_insert (by simp [wC1_ne_23, wC1_ne_24]),
    Finset.sum_insert (by simp [wC1_ne_34]), Finset.sum_singleton]
  simp only [add_assoc]

private theorem psi0C1_eq_sum : psi0C1 = ∑ w ∈ suppC1, coeffC1 w • symUnitVec w := by
  rw [sum_suppC1]; dsimp only [psi0C1]
  rw [smul_dpiVec_eq_sum_symUnitVec, smul_dpiVec_eq_sum_symUnitVec,
    smul_dpiVec_eq_sum_symUnitVec, orbitR_weightC1_13_0_0, orbitR_weightC1_4_0_9,
    orbitR_weightC1_3_5_5, multinomial_weightC1_13_0_0, multinomial_weightC1_4_0_9,
    multinomial_weightC1_3_5_5, Finset.sum_singleton, Finset.sum_pair wC1_ne_23,
    Finset.sum_singleton]
  simp only [coeffC1, ↓reduceIte, wC1_ne_12.symm, wC1_ne_13.symm, wC1_ne_14.symm,
    wC1_ne_24.symm, wC1_ne_34.symm, true_or, or_true, or_self, Nat.cast_one, Nat.cast_ofNat]
  abel

private theorem normSq_coeffC1_13_0_0 : Complex.normSq (coeffC1 weightC1_13_0_0) = 41 / 405 := by
  simp only [coeffC1, ↓reduceIte]
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, normSq_real_mul_sqrt,
    mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem normSq_coeffC1_4_0_9 : Complex.normSq (coeffC1 weightC1_4_0_9) = 13 / 81 := by
  simp only [coeffC1, wC1_ne_12.symm, ↓reduceIte, true_or]
  rw [show (715 : ℝ) = ((715 : ℕ) : ℝ) by norm_num, normSq_real_mul_sqrt,
    div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem normSq_coeffC1_4_9_0 : Complex.normSq (coeffC1 weightC1_4_9_0) = 13 / 81 := by
  simp only [coeffC1, wC1_ne_13.symm, ↓reduceIte, or_true]
  rw [show (715 : ℝ) = ((715 : ℕ) : ℝ) by norm_num, normSq_real_mul_sqrt,
    div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem normSq_coeffC1_3_5_5 : Complex.normSq (coeffC1 weightC1_3_5_5) = 26 / 45 := by
  simp only [coeffC1, wC1_ne_14.symm, wC1_ne_24.symm, wC1_ne_34.symm, ↓reduceIte, or_self]
  rw [show (72072 : ℝ) = ((72072 : ℕ) : ℝ) by norm_num, normSq_real_mul_sqrt,
    div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem norm_psi0C1 : ‖psi0C1‖ = 1 := by
  rw [psi0C1_eq_sum, norm_sum_symUnitVec_eq_one_iff, sum_suppC1,
    normSq_coeffC1_13_0_0, normSq_coeffC1_4_0_9, normSq_coeffC1_4_9_0, normSq_coeffC1_3_5_5]
  norm_num

private theorem wC1_mem_Uset (w : WeightVec 3 13) (hw : w ∈ suppC1) : w ∈ Uset 3 13 0 := by
  simp only [suppC1, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    rw [mem_Uset_iff, weightedSum_def, sum_zmod3] <;>
    simp only [weightC1_13_0_0_apply, weightC1_4_0_9_apply, weightC1_4_9_0_apply,
      weightC1_3_5_5_apply] <;>
    decide

private theorem opZ_psi0C1 : opZ 3 13 psi0C1 = psi0C1 := by
  rw [psi0C1_eq_sum]
  exact opZ_sum_symUnitVec_eq_self suppC1 coeffC1 wC1_mem_Uset

private theorem coprime_13_3 : Nat.Coprime 13 3 := by decide

/-- Concrete qutrit code `C₁ : QuditSpace 3 →ₗᵢ[ℂ] symSpace 3 13` encoding `d = 3` into `N = 13`
physical qutrits. -/
noncomputable def codeC1 : QuditSpace 3 →ₗᵢ[ℂ] symSpace 3 13 :=
  mkCodeFromZero coprime_13_3 psi0C1 norm_psi0C1 opZ_psi0C1

/-- Verbatim logical `|0̄⟩` codeword of `codeC1`. -/
theorem codeC1_logicalKet_zero :
    codeC1 (logicalKet 0) =
      (((1 / 9 : ℝ) * Real.sqrt (41 / 5) : ℝ) : ℂ) • dpiVec weightC1_13_0_0 +
        ((1 / (9 * Real.sqrt 55) : ℝ) : ℂ) • dpiVec weightC1_4_0_9 +
        ((1 / (18 * Real.sqrt 385) : ℝ) : ℂ) • dpiVec weightC1_3_5_5 := by
  dsimp only [codeC1]
  rw [mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero, one_apply_eq_self]
  rfl

private theorem codeC1_eq_sumCode :
    codeC1 = mkCodeFromZero coprime_13_3 (∑ w ∈ suppC1, coeffC1 w • symUnitVec w)
      (psi0C1_eq_sum ▸ norm_psi0C1) (psi0C1_eq_sum ▸ opZ_psi0C1) := by
  apply codeWord_eq_of_zero_eq (mkCodeFromZero_isQuditCode _ _ _ _)
    (mkCodeFromZero_isQuditCode _ _ _ _)
  simp only [mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero, one_apply_eq_self]
  exact psi0C1_eq_sum

/-- `codeC1` is a Heisenberg–Weyl covariant qudit code. -/
theorem codeC1_isQuditCode : IsQuditCode codeC1 :=
  mkCodeFromZero_isQuditCode coprime_13_3 psi0C1 norm_psi0C1 opZ_psi0C1

/-- `codeC1` is a DPI code. -/
theorem codeC1_isDPI : IsDPI codeC1 := by
  rw [isDPI_iff_codeWord_zero_mem_dsymSpace codeC1_isQuditCode, codeC1_logicalKet_zero,
    dsymSpace_def]
  have hmem : ∀ w : WeightVec 3 13, w ∈ Vset 3 13 →
      dpiVec w ∈ Submodule.span ℂ (dpiVec '' Vset 3 13) :=
    fun w hw => Submodule.subset_span ⟨w, hw, rfl⟩
  have h1 : weightC1_13_0_0 ∈ Vset 3 13 := mem_Vset_iff.mpr fun i j hi hj => by simp [hi, hj]
  have h2 : weightC1_4_0_9 ∈ Vset 3 13 := mem_Vset_iff.mpr fun i j hi hj => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj | decide
  have h3 : weightC1_3_5_5 ∈ Vset 3 13 := mem_Vset_iff.mpr fun i j hi hj => by simp [hi, hj]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem _ h1))
    (Submodule.smul_mem _ _ (hmem _ h2))) (Submodule.smul_mem _ _ (hmem _ h3))

/-- `codeC1` satisfies the first quadratic form condition `(QF1)`. -/
theorem codeC1_qf1 : QF1 codeC1 := by
  rw [qf1_iff, codeC1_eq_sumCode, inner_mkCodeFromZero_opD_sum, sum_suppC1,
    normSq_coeffC1_13_0_0, normSq_coeffC1_4_0_9, normSq_coeffC1_4_9_0, normSq_coeffC1_3_5_5,
    show ((3 - 2 : ℕ) : ZMod 3) - ((3 - 1 : ℕ) : ZMod 3) = 2 by decide,
    show ((3 - 2 : ℕ) : ZMod 3) + 1 - ((3 - 1 : ℕ) : ZMod 3) = 0 by decide,
    show weightC1_13_0_0.1 2 = 0 by decide, show weightC1_13_0_0.1 0 = 13 by decide,
    show weightC1_4_0_9.1 2 = 9 by decide, show weightC1_4_0_9.1 0 = 4 by decide,
    show weightC1_4_9_0.1 2 = 0 by decide, show weightC1_4_9_0.1 0 = 4 by decide,
    show weightC1_3_5_5.1 2 = 5 by decide, show weightC1_3_5_5.1 0 = 3 by decide]
  norm_num

/-- `codeC1` satisfies the second quadratic form condition `(QF2)`. -/
theorem codeC1_qf2 : QF2 codeC1 := by
  rw [qf2_iff, codeC1_eq_sumCode, inner_opD_opD_mkCodeFromZero_sum,
    inner_opD_opD_mkCodeFromZero_sum, sum_suppC1, sum_suppC1,
    normSq_coeffC1_13_0_0, normSq_coeffC1_4_0_9, normSq_coeffC1_4_9_0, normSq_coeffC1_3_5_5,
    show ((3 - 2 : ℕ) : ZMod 3) - 0 = 1 by decide,
    show ((3 - 2 : ℕ) : ZMod 3) + 1 - 0 = 2 by decide,
    show ((3 - 2 : ℕ) : ZMod 3) - ((3 - 1 : ℕ) : ZMod 3) = 2 by decide,
    show ((3 - 2 : ℕ) : ZMod 3) + 1 - ((3 - 1 : ℕ) : ZMod 3) = 0 by decide,
    show weightC1_13_0_0.1 0 = 13 by decide, show weightC1_13_0_0.1 1 = 0 by decide,
    show weightC1_13_0_0.1 2 = 0 by decide, show weightC1_4_0_9.1 0 = 4 by decide,
    show weightC1_4_0_9.1 1 = 0 by decide, show weightC1_4_0_9.1 2 = 9 by decide,
    show weightC1_4_9_0.1 0 = 4 by decide, show weightC1_4_9_0.1 1 = 9 by decide,
    show weightC1_4_9_0.1 2 = 0 by decide, show weightC1_3_5_5.1 0 = 3 by decide,
    show weightC1_3_5_5.1 1 = 5 by decide, show weightC1_3_5_5.1 2 = 5 by decide]
  norm_num

private theorem suppC1_dist_gt_four :
    ∀ u ∈ suppC1, ∀ v ∈ suppC1, u ≠ v → 4 < l1Dist u v := by
  intro u hu v hv huv
  simp only [suppC1, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl huv
    | (rw [l1Dist_def, sum_zmod3];
       simp only [weightC1_13_0_0_apply, weightC1_4_0_9_apply, weightC1_4_9_0_apply,
         weightC1_3_5_5_apply];
       decide)

/-- `codeC1` satisfies the third quadratic form condition `(QF3)`. -/
theorem codeC1_qf3 : QF3 codeC1 := by
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  rw [qf3_iff, codeC1_eq_sumCode]
  have hL := inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist coprime_13_3 suppC1 coeffC1
    (psi0C1_eq_sum ▸ norm_psi0C1) (psi0C1_eq_sum ▸ opZ_psi0C1) suppC1_dist_gt_four
    .sym .sym h01 h01 0
  have hR := inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist coprime_13_3 suppC1 coeffC1
    (psi0C1_eq_sum ▸ norm_psi0C1) (psi0C1_eq_sum ▸ opZ_psi0C1) suppC1_dist_gt_four
    .sym .sym h01 h01 ((3 - 1 : ℕ) : ZMod 3)
  simp only [flipOp_sym] at hL hR
  rw [hL, hR]
  simp only [inner_opS_opS_symUnitVec_self h01, shiftWeight_apply, sum_suppC1,
    normSq_coeffC1_13_0_0, normSq_coeffC1_4_0_9, normSq_coeffC1_4_9_0, normSq_coeffC1_3_5_5]
  rw [show (0 : ZMod 3) - 0 = 0 by decide, show (1 : ZMod 3) - 0 = 1 by decide,
    show (0 : ZMod 3) - ((3 - 1 : ℕ) : ZMod 3) = 1 by decide,
    show (1 : ZMod 3) - ((3 - 1 : ℕ) : ZMod 3) = 2 by decide,
    show weightC1_13_0_0.1 0 = 13 by decide, show weightC1_13_0_0.1 1 = 0 by decide,
    show weightC1_13_0_0.1 2 = 0 by decide, show weightC1_4_0_9.1 0 = 4 by decide,
    show weightC1_4_0_9.1 1 = 0 by decide, show weightC1_4_0_9.1 2 = 9 by decide,
    show weightC1_4_9_0.1 0 = 4 by decide, show weightC1_4_9_0.1 1 = 9 by decide,
    show weightC1_4_9_0.1 2 = 0 by decide, show weightC1_3_5_5.1 0 = 3 by decide,
    show weightC1_3_5_5.1 1 = 5 by decide, show weightC1_3_5_5.1 2 = 5 by decide]
  norm_num

/-- `codeC1` satisfies reduced Knill–Laflamme condition `(C3)`. -/
theorem codeC1_condC3 : CondC3 codeC1 :=
  dpi_condC3 codeC1_isQuditCode codeC1_isDPI codeC1_qf1

/-- `codeC1` satisfies reduced Knill–Laflamme condition `(C4)`. -/
theorem codeC1_condC4 : CondC4 codeC1 :=
  dpi_condC4 (by omega) codeC1_isQuditCode codeC1_isDPI codeC1_qf2

/-- `codeC1` is not sparse: `(3, 5, 5)` lies in the support and has `ℓ¹`-distance `4` to its
cyclic shift `(5, 3, 5)`. -/
theorem codeC1_not_isSparse : ¬ IsSparse codeC1 := by
  intro hsp
  have hmem : weightC1_3_5_5 ∈ symSupport (codeC1 (logicalKet 0)) := by
    rw [codeC1_eq_sumCode, mem_symSupport_mkCodeFromZero_iff]
    refine ⟨by simp [suppC1], fun hzero => ?_⟩
    have hns : Complex.normSq (coeffC1 weightC1_3_5_5) = 0 := by rw [hzero, map_zero]
    rw [normSq_coeffC1_3_5_5] at hns
    norm_num at hns
  have hdist := ((isSparse_iff codeC1).mp hsp).2 weightC1_3_5_5 hmem weightC1_3_5_5 hmem 1
    (Or.inr (by decide))
  have hval : l1Dist weightC1_3_5_5 (shiftWeight weightC1_3_5_5 1) = 4 := by
    rw [l1Dist_def, sum_zmod3]; simp only [shiftWeight_apply, weightC1_3_5_5_apply]; decide
  omega

/-- `codeC1` is not an SDPI code. -/
theorem codeC1_not_isSDPI : ¬ IsSDPI codeC1 :=
  fun h => codeC1_not_isSparse ((isSDPI_iff codeC1).mp h).1

/-- Exact off-diagonal matrix element
`⟪S̃^{(0,1)} |0̄⟩, S̃^{(0,1)} |1̄⟩⟫ = 104 / 9` for `codeC1`. -/
theorem codeC1_inner_opS01_sq_0_1 :
    ⟪opS 0 1 (codeC1 (logicalKet 0)), opS 0 1 (codeC1 (logicalKet 1))⟫_ℂ = (104 / 9 : ℂ) := by
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  rw [codeC1_eq_sumCode, mkCodeFromZero_logicalKet_sum, mkCodeFromZero_logicalKet_sum,
    map_sum, map_sum, sum_inner]
  have hdist_other : ∀ u ∈ suppC1, ∀ v ∈ suppC1,
      (u ≠ weightC1_3_5_5 ∨ v ≠ weightC1_3_5_5) → 4 < l1Dist u (shiftWeight v 1) := by
    intro u hu v hv hne
    simp only [suppC1, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | (rcases hne with h | h <;> exact absurd rfl h)
      | (rw [l1Dist_def, sum_zmod3];
         simp only [shiftWeight_apply, weightC1_13_0_0_apply, weightC1_4_0_9_apply,
           weightC1_4_9_0_apply, weightC1_3_5_5_apply];
         decide)
  rw [Finset.sum_eq_single weightC1_3_5_5]
  · rw [inner_sum, Finset.sum_eq_single weightC1_3_5_5]
    · simp only [map_smul, inner_smul_left, inner_smul_right, shiftWeight_zero]
      rw [← mul_assoc, Complex.mul_conj, normSq_coeffC1_3_5_5]
      have hu : opS (0 : ZMod 3) 1 (symUnitVec weightC1_3_5_5) =
          (Real.sqrt (20 : ℝ) : ℂ) • symUnitVec (stepWeight weightC1_3_5_5 0 1 h01 (by decide)) +
          (Real.sqrt (18 : ℝ) : ℂ) •
            symUnitVec (stepWeight weightC1_3_5_5 1 0 h01.symm (by decide)) := by
        rw [opS_symUnitVec h01]
        have h1 : 0 < weightC1_3_5_5.1 1 := by decide
        have h0 : 0 < weightC1_3_5_5.1 0 := by decide
        simp only [h1, h0, ↓reduceDIte]
        rw [show ((weightC1_3_5_5.1 0 + 1) * weightC1_3_5_5.1 1 : ℕ) = 20 by decide,
          show ((weightC1_3_5_5.1 1 + 1) * weightC1_3_5_5.1 0 : ℕ) = 18 by decide]
        norm_num
      have hsh1 : 0 < (shiftWeight weightC1_3_5_5 1).1 1 := by rw [shiftWeight_apply]; decide
      have hsh0 : 0 < (shiftWeight weightC1_3_5_5 1).1 0 := by rw [shiftWeight_apply]; decide
      have hv : opS (0 : ZMod 3) 1 (symUnitVec (shiftWeight weightC1_3_5_5 1)) =
          (Real.sqrt (18 : ℝ) : ℂ) •
            symUnitVec (stepWeight (shiftWeight weightC1_3_5_5 1) 0 1 h01 hsh1) +
          (Real.sqrt (20 : ℝ) : ℂ) •
            symUnitVec (stepWeight (shiftWeight weightC1_3_5_5 1) 1 0 h01.symm hsh0) := by
        rw [opS_symUnitVec h01]
        simp only [hsh1, hsh0, ↓reduceDIte]
        rw [show (((shiftWeight weightC1_3_5_5 1).1 0 + 1) *
            (shiftWeight weightC1_3_5_5 1).1 1 : ℕ) = 18 by simp only [shiftWeight_apply]; decide,
          show (((shiftWeight weightC1_3_5_5 1).1 1 + 1) *
            (shiftWeight weightC1_3_5_5 1).1 0 : ℕ) = 20 by simp only [shiftWeight_apply]; decide]
        norm_num
      have heq_mid : stepWeight weightC1_3_5_5 0 1 h01 (by decide) =
          stepWeight (shiftWeight weightC1_3_5_5 1) 1 0 h01.symm hsh0 := by
        ext ξ; simp only [stepWeight_apply, shiftWeight_apply, weightC1_3_5_5_apply]
        fin_cases ξ <;> decide
      have hne_swap : stepWeight (shiftWeight weightC1_3_5_5 1) 1 0 h01.symm hsh0 ≠
          stepWeight (shiftWeight weightC1_3_5_5 1) 0 1 h01 hsh1 :=
        (stepWeight_ne_swap _ h01 hsh1 hsh0).symm
      have hne_21 : stepWeight weightC1_3_5_5 1 0 h01.symm (by decide) ≠
          stepWeight (shiftWeight weightC1_3_5_5 1) 0 1 h01 hsh1 := fun h => by
        have := congrArg (fun w : WeightVec 3 13 => w.1 0) h
        simp only [stepWeight_apply, shiftWeight_apply, weightC1_3_5_5_apply] at this
        revert this; decide
      have hne_22 : stepWeight weightC1_3_5_5 1 0 h01.symm (by decide) ≠
          stepWeight (shiftWeight weightC1_3_5_5 1) 1 0 h01.symm hsh0 := fun h => by
        have := congrArg (fun w : WeightVec 3 13 => w.1 0) h
        simp only [stepWeight_apply, shiftWeight_apply, weightC1_3_5_5_apply] at this
        revert this; decide
      rw [hu, hv, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, inner_symUnitVec, heq_mid, hne_swap, hne_21,
        hne_22, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · intro v hv hne
      simp only [map_smul, inner_smul_left, inner_smul_right, shiftWeight_zero]
      have hz := inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt .sym .sym h01 h01
        (hdist_other weightC1_3_5_5 (by simp [suppC1]) v hv (Or.inr hne))
      simp only [flipOp_sym] at hz
      rw [hz, mul_zero, mul_zero]
    · intro h; exact absurd (by simp [suppC1]) h
  · intro u hu hne
    rw [inner_sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    simp only [map_smul, inner_smul_left, inner_smul_right, shiftWeight_zero]
    have hz := inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt .sym .sym h01 h01
      (hdist_other u hu v hv (Or.inl hne))
    simp only [flipOp_sym] at hz
    rw [hz, mul_zero, mul_zero]
  · intro h; exact absurd (by simp [suppC1]) h

/-- `codeC1` fails reduced Knill–Laflamme condition `(C2)`. -/
theorem codeC1_not_condC2 : ¬ CondC2 codeC1 := by
  intro hc2
  obtain ⟨c, hc⟩ := (condC2Pair_iff codeC1 .sym .sym 0 1 0 1).mp
    ((condC2_iff codeC1).mp hc2 .sym .sym 0 1 0 1 (by omega) (by omega) (by omega) (by omega))
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h := hc 0 1
  simp only [flipOp_sym, Nat.cast_zero, Nat.cast_one, h01, ↓reduceIte,
    codeC1_inner_opS01_sq_0_1] at h
  norm_num at h

/-- `codeC1` is not a quantum error-correcting code. -/
theorem codeC1_not_isQECC : ¬ IsQECC codeC1 := by
  intro hq
  have hmem : opS (d := 3) (N := 13) (0 : ZMod 3) (1 : ZMod 3) ∈ errorBasis 3 13 := by
    simpa using opS_mem_errorBasis (d := 3) (N := 13) (p := 0) (q := 1) (by omega) (by omega)
  obtain ⟨c, hc⟩ := (isQECC_iff codeC1).mp hq _ hmem _ hmem
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h := hc 0 1
  simp only [h01, ↓reduceIte, mul_zero, codeC1_inner_opS01_sq_0_1] at h
  norm_num at h

/-! ### Section 3: Concrete 7-level qudit code `C₄` (`d = 7`, `N = 20`, `η = 6`) -/

/-- Weight vector `(20, 0, 0, 0, 0, 0, 0)` for the 7-level qudit code `C₄`. -/
def weightC4_20_0 : WeightVec 7 20 :=
  ⟨fun ξ => if ξ = 0 then 20 else 0, by rw [sum_zmod7]; decide⟩

/-- Coordinate evaluation of `weightC4_20_0`. -/
@[simp]
theorem weightC4_20_0_apply (ξ : ZMod 7) :
    weightC4_20_0.1 ξ = if ξ = 0 then 20 else 0 := by rfl

/-- Weight vector `(6, 14, 0, 0, 0, 0, 0)` for the 7-level qudit code `C₄`. -/
def weightC4_6_14 : WeightVec 7 20 :=
  ⟨fun ξ => if ξ = 0 then 6 else if ξ = 1 then 14 else 0, by rw [sum_zmod7]; decide⟩

/-- Coordinate evaluation of `weightC4_6_14`. -/
@[simp]
theorem weightC4_6_14_apply (ξ : ZMod 7) :
    weightC4_6_14.1 ξ = if ξ = 0 then 6 else if ξ = 1 then 14 else 0 := by rfl

/-- Weight vector `(2, 3, 3, 3, 3, 3, 3)` for the 7-level qudit code `C₄`. -/
def weightC4_2_3 : WeightVec 7 20 :=
  ⟨fun ξ => if ξ = 0 then 2 else 3, by rw [sum_zmod7]; decide⟩

/-- Coordinate evaluation of `weightC4_2_3`. -/
@[simp]
theorem weightC4_2_3_apply (ξ : ZMod 7) :
    weightC4_2_3.1 ξ = if ξ = 0 then 2 else 3 := by rfl

private def weightC4_6_14_at (a : ZMod 7) : WeightVec 7 20 :=
  if ha : a = 0 then weightC4_6_14
  else ⟨fun ξ => if ξ = 0 then 6 else if ξ = a then 14 else 0, by
    rw [sum_zmod7]; fin_cases a <;> first | exact absurd rfl ha | decide⟩

private theorem weightC4_6_14_at_apply {a : ZMod 7} (ha : a ≠ 0) (ξ : ZMod 7) :
    (weightC4_6_14_at a).1 ξ = if ξ = 0 then 6 else if ξ = a then 14 else 0 := by
  simp only [weightC4_6_14_at, ha, ↓reduceDIte]

private theorem weightC4_6_14_at_inj {a b : ZMod 7} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : weightC4_6_14_at a = weightC4_6_14_at b) : a = b := by
  have hval := congrArg (fun w : WeightVec 7 20 => w.1 a) h
  rw [weightC4_6_14_at_apply ha, weightC4_6_14_at_apply hb] at hval
  simp only [ha, ↓reduceIte] at hval
  by_contra hab
  simp [hab] at hval

private theorem multinomial_weightC4_20_0 :
    Nat.multinomial Finset.univ weightC4_20_0.1 = 1 := by
  have h := Nat.multinomial_spec Finset.univ weightC4_20_0.1
  rw [weightC4_20_0.2, prod_zmod7, show weightC4_20_0.1 0 = 20 by decide,
    show weightC4_20_0.1 1 = 0 by decide, show weightC4_20_0.1 2 = 0 by decide,
    show weightC4_20_0.1 3 = 0 by decide, show weightC4_20_0.1 4 = 0 by decide,
    show weightC4_20_0.1 5 = 0 by decide, show weightC4_20_0.1 6 = 0 by decide,
    Nat.factorial_zero] at h
  simp only [mul_one] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 20) (h.trans (mul_one _).symm)

private theorem multinomial_weightC4_6_14 :
    Nat.multinomial Finset.univ weightC4_6_14.1 = 38760 := by
  have h := Nat.multinomial_spec Finset.univ weightC4_6_14.1
  rw [weightC4_6_14.2, prod_zmod7, show weightC4_6_14.1 0 = 6 by decide,
    show weightC4_6_14.1 1 = 14 by decide, show weightC4_6_14.1 2 = 0 by decide,
    show weightC4_6_14.1 3 = 0 by decide, show weightC4_6_14.1 4 = 0 by decide,
    show weightC4_6_14.1 5 = 0 by decide, show weightC4_6_14.1 6 = 0 by decide,
    Nat.factorial_zero] at h
  simp only [mul_one] at h
  have hfac : Nat.factorial 6 * Nat.factorial 14 * 38760 = Nat.factorial 20 := by
    norm_num [Nat.factorial]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) (h.trans hfac.symm)

private theorem multinomial_weightC4_2_3 :
    Nat.multinomial Finset.univ weightC4_2_3.1 = 26072766720000 := by
  have h := Nat.multinomial_spec Finset.univ weightC4_2_3.1
  rw [weightC4_2_3.2, prod_zmod7, show weightC4_2_3.1 0 = 2 by decide,
    show weightC4_2_3.1 1 = 3 by decide, show weightC4_2_3.1 2 = 3 by decide,
    show weightC4_2_3.1 3 = 3 by decide, show weightC4_2_3.1 4 = 3 by decide,
    show weightC4_2_3.1 5 = 3 by decide, show weightC4_2_3.1 6 = 3 by decide] at h
  have hfac : Nat.factorial 2 * Nat.factorial 3 * Nat.factorial 3 * Nat.factorial 3 *
      Nat.factorial 3 * Nat.factorial 3 * Nat.factorial 3 * 26072766720000 = Nat.factorial 20 := by
    norm_num [Nat.factorial]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num [Nat.factorial]) (h.trans hfac.symm)

private theorem orbitR_weightC4_20_0 : orbitR weightC4_20_0 = {weightC4_20_0} :=
  orbitR_eq_singleton_of_const_nz _ fun i j hi hj => by simp [hi, hj]

private theorem orbitR_weightC4_2_3 : orbitR weightC4_2_3 = {weightC4_2_3} :=
  orbitR_eq_singleton_of_const_nz _ fun i j hi hj => by simp [hi, hj]

private def nzZMod7 : Finset (ZMod 7) := Finset.univ.erase 0

private theorem sum_nzZMod7 {α : Type*} [AddCommMonoid α] (f : ZMod 7 → α) :
    ∑ a ∈ nzZMod7, f a = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show nzZMod7 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private theorem orbitR_weightC4_6_14 :
    orbitR weightC4_6_14 = nzZMod7.image weightC4_6_14_at := by
  ext w
  rw [mem_orbitR_iff, permRel_iff, Finset.mem_image]
  constructor
  · rintro ⟨σ, hσ0, rfl⟩
    have ha : σ.symm 1 ≠ 0 := fun h => by
      have h1 := congrArg σ h
      rw [Equiv.apply_symm_apply, hσ0] at h1
      exact absurd h1 (by decide)
    refine ⟨σ.symm 1, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
    ext ξ
    rw [weightC4_6_14_at_apply ha, permWeight_apply, weightC4_6_14_apply]
    have h0 : σ ξ = 0 ↔ ξ = 0 := ⟨fun h => σ.injective (h.trans hσ0.symm), fun h => h ▸ hσ0⟩
    have h1 : σ ξ = 1 ↔ ξ = σ.symm 1 := (Equiv.eq_symm_apply σ).symm
    simp only [h0, h1]
  · rintro ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hswap0 : Equiv.swap (1 : ZMod 7) a 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) ha0.symm
    refine ⟨Equiv.swap (1 : ZMod 7) a, hswap0, ?_⟩
    ext ξ
    rw [weightC4_6_14_at_apply ha0, permWeight_apply, weightC4_6_14_apply]
    have h0 : Equiv.swap (1 : ZMod 7) a ξ = 0 ↔ ξ = 0 :=
      ⟨fun h => (Equiv.swap (1 : ZMod 7) a).injective (h.trans hswap0.symm), fun h => h ▸ hswap0⟩
    have h1 : Equiv.swap (1 : ZMod 7) a ξ = 1 ↔ ξ = a := by
      constructor
      · intro h
        have h' := congrArg (Equiv.swap (1 : ZMod 7) a) h
        simpa [Equiv.swap_apply_left] using h'
      · intro h; rw [h, Equiv.swap_apply_right]
    simp only [h0, h1]

private noncomputable def psi0C4 : symSpace 7 20 :=
  (((1 / 7 : ℝ) * Real.sqrt (3 / 7) : ℝ) : ℂ) • dpiVec weightC4_20_0 +
    ((1 / (14 * Real.sqrt 6783) : ℝ) : ℂ) • dpiVec weightC4_6_14 +
    ((1 / (11760 * Real.sqrt 230945) : ℝ) : ℂ) • dpiVec weightC4_2_3

private def suppC4 : Finset (WeightVec 7 20) :=
  insert weightC4_20_0 (insert weightC4_2_3 (nzZMod7.image weightC4_6_14_at))

private noncomputable def coeffC4 (w : WeightVec 7 20) : ℂ :=
  if w = weightC4_20_0 then
    (((1 / 7 : ℝ) * Real.sqrt (3 / 7) : ℝ) : ℂ) * (Real.sqrt (1 : ℝ) : ℂ)
  else if w = weightC4_2_3 then
    ((1 / (11760 * Real.sqrt 230945) : ℝ) : ℂ) * (Real.sqrt (26072766720000 : ℝ) : ℂ)
  else if w ∈ nzZMod7.image weightC4_6_14_at then
    ((1 / (14 * Real.sqrt 6783) : ℝ) : ℂ) * (Real.sqrt (38760 : ℝ) : ℂ)
  else 0

private theorem wC4_20_ne_23 : weightC4_20_0 ≠ weightC4_2_3 := fun h => by
  have := congrArg (fun w : WeightVec 7 20 => w.1 0) h; simp at this

private theorem wC4_20_ne_b {a : ZMod 7} (ha : a ≠ 0) : weightC4_20_0 ≠ weightC4_6_14_at a :=
  fun h => by
    have := congrArg (fun w : WeightVec 7 20 => w.1 0) h
    simp [weightC4_6_14_at_apply ha] at this

private theorem wC4_23_ne_b {a : ZMod 7} (ha : a ≠ 0) : weightC4_2_3 ≠ weightC4_6_14_at a :=
  fun h => by
    have := congrArg (fun w : WeightVec 7 20 => w.1 0) h
    simp [weightC4_6_14_at_apply ha] at this

private theorem sum_suppC4 {α : Type*} [AddCommMonoid α] (f : WeightVec 7 20 → α) :
    ∑ w ∈ suppC4, f w =
      f weightC4_20_0 + f weightC4_2_3 + ∑ a ∈ nzZMod7, f (weightC4_6_14_at a) := by
  dsimp only [suppC4]
  have h1 : weightC4_20_0 ∉ insert weightC4_2_3 (nzZMod7.image weightC4_6_14_at) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨wC4_20_ne_23, fun a ha heq => wC4_20_ne_b (Finset.mem_erase.mp ha).1 heq.symm⟩
  have h2 : weightC4_2_3 ∉ nzZMod7.image weightC4_6_14_at := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun a ha heq => wC4_23_ne_b (Finset.mem_erase.mp ha).1 heq.symm
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_image]
  · ac_rfl
  · intro a ha b hb hab
    exact weightC4_6_14_at_inj (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 hab

private theorem psi0C4_eq_sum : psi0C4 = ∑ w ∈ suppC4, coeffC4 w • symUnitVec w := by
  rw [sum_suppC4]; dsimp only [psi0C4]
  rw [smul_dpiVec_eq_sum_symUnitVec, smul_dpiVec_eq_sum_symUnitVec,
    smul_dpiVec_eq_sum_symUnitVec, orbitR_weightC4_20_0, orbitR_weightC4_6_14,
    orbitR_weightC4_2_3, multinomial_weightC4_20_0, multinomial_weightC4_6_14,
    multinomial_weightC4_2_3, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_image]
  · have hb : ∑ a ∈ nzZMod7, coeffC4 (weightC4_6_14_at a) • symUnitVec (weightC4_6_14_at a) =
        ∑ a ∈ nzZMod7, (((1 / (14 * Real.sqrt 6783) : ℝ) : ℂ) *
          (Real.sqrt (38760 : ℝ) : ℂ)) • symUnitVec (weightC4_6_14_at a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hmem : weightC4_6_14_at a ∈ nzZMod7.image weightC4_6_14_at :=
        Finset.mem_image_of_mem _ ha
      simp only [coeffC4, (wC4_20_ne_b ha0).symm, (wC4_23_ne_b ha0).symm, hmem, ↓reduceIte]
    rw [hb]
    simp only [coeffC4, ↓reduceIte, wC4_20_ne_23.symm, Nat.cast_one, Nat.cast_ofNat]
    abel
  · intro a ha b hb hab
    exact weightC4_6_14_at_inj (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 hab

private theorem normSq_coeffC4_20_0 : Complex.normSq (coeffC4 weightC4_20_0) = 3 / 343 := by
  simp only [coeffC4, ↓reduceIte]
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, normSq_real_mul_sqrt,
    mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem normSq_coeffC4_2_3 : Complex.normSq (coeffC4 weightC4_2_3) = 40 / 49 := by
  simp only [coeffC4, wC4_20_ne_23.symm, ↓reduceIte]
  rw [show (26072766720000 : ℝ) = ((26072766720000 : ℕ) : ℝ) by norm_num, normSq_real_mul_sqrt,
    div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem normSq_coeffC4_b {a : ZMod 7} (ha : a ∈ nzZMod7) :
    Complex.normSq (coeffC4 (weightC4_6_14_at a)) = 10 / 343 := by
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have hmem : weightC4_6_14_at a ∈ nzZMod7.image weightC4_6_14_at := Finset.mem_image_of_mem _ ha
  simp only [coeffC4, (wC4_20_ne_b ha0).symm, (wC4_23_ne_b ha0).symm, hmem, ↓reduceIte]
  rw [show (38760 : ℝ) = ((38760 : ℕ) : ℝ) by norm_num, normSq_real_mul_sqrt,
    div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem norm_psi0C4 : ‖psi0C4‖ = 1 := by
  rw [psi0C4_eq_sum, norm_sum_symUnitVec_eq_one_iff, sum_suppC4,
    normSq_coeffC4_20_0, normSq_coeffC4_2_3,
    Finset.sum_congr rfl fun a ha => normSq_coeffC4_b ha, sum_nzZMod7]
  norm_num

private theorem wC4_mem_Uset (w : WeightVec 7 20) (hw : w ∈ suppC4) : w ∈ Uset 7 20 0 := by
  simp only [suppC4, Finset.mem_insert, Finset.mem_image] at hw
  rcases hw with rfl | rfl | ⟨a, ha, rfl⟩
  · rw [mem_Uset_iff, weightedSum_def, sum_zmod7]; simp only [weightC4_20_0_apply]; decide
  · rw [mem_Uset_iff, weightedSum_def, sum_zmod7]; simp only [weightC4_2_3_apply]; decide
  · have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [mem_Uset_iff, weightedSum_def, sum_zmod7]
    simp only [weightC4_6_14_at_apply ha0]
    fin_cases a <;> first | exact absurd rfl ha0 | decide

private theorem opZ_psi0C4 : opZ 7 20 psi0C4 = psi0C4 := by
  rw [psi0C4_eq_sum]
  exact opZ_sum_symUnitVec_eq_self suppC4 coeffC4 wC4_mem_Uset

private theorem coprime_20_7 : Nat.Coprime 20 7 := by decide

/-- Concrete 7-level qudit code `C₄ : QuditSpace 7 →ₗᵢ[ℂ] symSpace 7 20` encoding `d = 7` into
`N = 20` physical qudits with phase parameter `η = 6`. -/
noncomputable def codeC4 : QuditSpace 7 →ₗᵢ[ℂ] symSpace 7 20 :=
  mkCodeFromZero coprime_20_7 psi0C4 norm_psi0C4 opZ_psi0C4

/-- Verbatim logical `|0̄⟩` codeword of `codeC4`. -/
theorem codeC4_logicalKet_zero :
    codeC4 (logicalKet 0) =
      (((1 / 7 : ℝ) * Real.sqrt (3 / 7) : ℝ) : ℂ) • dpiVec weightC4_20_0 +
        ((1 / (14 * Real.sqrt 6783) : ℝ) : ℂ) • dpiVec weightC4_6_14 +
        ((1 / (11760 * Real.sqrt 230945) : ℝ) : ℂ) • dpiVec weightC4_2_3 := by
  dsimp only [codeC4]
  rw [mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero, one_apply_eq_self]
  rfl

private theorem codeC4_eq_sumCode :
    codeC4 = mkCodeFromZero coprime_20_7 (∑ w ∈ suppC4, coeffC4 w • symUnitVec w)
      (psi0C4_eq_sum ▸ norm_psi0C4) (psi0C4_eq_sum ▸ opZ_psi0C4) := by
  apply codeWord_eq_of_zero_eq (mkCodeFromZero_isQuditCode _ _ _ _)
    (mkCodeFromZero_isQuditCode _ _ _ _)
  simp only [mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero, one_apply_eq_self]
  exact psi0C4_eq_sum

/-- `codeC4` is a Heisenberg–Weyl covariant qudit code. -/
theorem codeC4_isQuditCode : IsQuditCode codeC4 :=
  mkCodeFromZero_isQuditCode coprime_20_7 psi0C4 norm_psi0C4 opZ_psi0C4

/-- Logical `Z` phase eigenrelation for `codeC4` with unit parameter `η = 6 ∈ (ZMod 7)ˣ`. -/
theorem codeC4_opZ_eta (k : ZMod 7) :
    opZ 7 20 (codeC4 (logicalKet k)) =
      WeylHeisenberg.rootOfUnity (k * 6) • codeC4 (logicalKet k) :=
  opZ_codeWord_of_unit codeC4_isQuditCode ⟨6, 6, by decide, by decide⟩ (by decide) k

/-- `codeC4` is a DPI code. -/
theorem codeC4_isDPI : IsDPI codeC4 := by
  rw [isDPI_iff_codeWord_zero_mem_dsymSpace codeC4_isQuditCode, codeC4_logicalKet_zero,
    dsymSpace_def]
  have hmem : ∀ w : WeightVec 7 20, w ∈ Vset 7 20 →
      dpiVec w ∈ Submodule.span ℂ (dpiVec '' Vset 7 20) :=
    fun w hw => Submodule.subset_span ⟨w, hw, rfl⟩
  have h1 : weightC4_20_0 ∈ Vset 7 20 := mem_Vset_iff.mpr fun i j hi hj => by simp [hi, hj]
  have h2 : weightC4_6_14 ∈ Vset 7 20 := mem_Vset_iff.mpr fun i j hi hj => by
    simp only [weightC4_6_14_apply, hi, hj, ↓reduceIte]; split_ifs <;> decide
  have h3 : weightC4_2_3 ∈ Vset 7 20 := mem_Vset_iff.mpr fun i j hi hj => by simp [hi, hj]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem _ h1))
    (Submodule.smul_mem _ _ (hmem _ h2))) (Submodule.smul_mem _ _ (hmem _ h3))

/-- `codeC4` satisfies the first quadratic form condition `(QF1)`. -/
theorem codeC4_qf1 : QF1 codeC4 := by
  rw [qf1_iff, codeC4_eq_sumCode, inner_mkCodeFromZero_opD_sum, sum_suppC4,
    normSq_coeffC4_20_0, normSq_coeffC4_2_3,
    show ((7 - 2 : ℕ) : ZMod 7) - ((7 - 1 : ℕ) : ZMod 7) = 6 by decide,
    show ((7 - 2 : ℕ) : ZMod 7) + 1 - ((7 - 1 : ℕ) : ZMod 7) = 0 by decide]
  have hsum_b : ∑ a ∈ nzZMod7, (Complex.normSq (coeffC4 (weightC4_6_14_at a)) : ℂ) *
      (((weightC4_6_14_at a).1 6 : ℂ) - ((weightC4_6_14_at a).1 0 : ℂ)) = (-220 / 343 : ℂ) := by
    rw [Finset.sum_congr rfl fun a ha => by rw [normSq_coeffC4_b ha], ← Finset.mul_sum]
    have hZ : (∑ a ∈ nzZMod7, (((weightC4_6_14_at a).1 6 : ℤ) -
        ((weightC4_6_14_at a).1 0 : ℤ))) = -22 := by
      rw [sum_nzZMod7]; decide
    have hC := congrArg (Int.cast (R := ℂ)) hZ
    push_cast at hC
    rw [hC]; norm_num
  rw [hsum_b, show weightC4_20_0.1 6 = 0 by decide, show weightC4_20_0.1 0 = 20 by decide,
    show weightC4_2_3.1 6 = 3 by decide, show weightC4_2_3.1 0 = 2 by decide]
  norm_num

/-- `codeC4` satisfies the second quadratic form condition `(QF2)`. -/
theorem codeC4_qf2 : QF2 codeC4 := by
  rw [qf2_iff, codeC4_eq_sumCode, inner_opD_opD_mkCodeFromZero_sum,
    inner_opD_opD_mkCodeFromZero_sum, sum_suppC4, sum_suppC4,
    normSq_coeffC4_20_0, normSq_coeffC4_2_3,
    show ((7 - 2 : ℕ) : ZMod 7) - 0 = 5 by decide,
    show ((7 - 2 : ℕ) : ZMod 7) + 1 - 0 = 6 by decide,
    show ((7 - 2 : ℕ) : ZMod 7) - ((7 - 1 : ℕ) : ZMod 7) = 6 by decide,
    show ((7 - 2 : ℕ) : ZMod 7) + 1 - ((7 - 1 : ℕ) : ZMod 7) = 0 by decide]
  have hsumL : ∑ a ∈ nzZMod7, (Complex.normSq (coeffC4 (weightC4_6_14_at a)) : ℂ) *
      ((((weightC4_6_14_at a).1 5 : ℂ) - ((weightC4_6_14_at a).1 6 : ℂ)) *
        (((weightC4_6_14_at a).1 5 : ℂ) - ((weightC4_6_14_at a).1 6 : ℂ))) = (80 / 7 : ℂ) := by
    rw [Finset.sum_congr rfl fun a ha => by rw [normSq_coeffC4_b ha], ← Finset.mul_sum]
    have hZ : (∑ a ∈ nzZMod7, ((((weightC4_6_14_at a).1 5 : ℤ) - ((weightC4_6_14_at a).1 6 : ℤ)) *
        (((weightC4_6_14_at a).1 5 : ℤ) - ((weightC4_6_14_at a).1 6 : ℤ)))) = 392 := by
      rw [sum_nzZMod7]; decide
    have hC := congrArg (Int.cast (R := ℂ)) hZ
    push_cast at hC
    rw [hC]; norm_num
  have hsumR : ∑ a ∈ nzZMod7, (Complex.normSq (coeffC4 (weightC4_6_14_at a)) : ℂ) *
      ((((weightC4_6_14_at a).1 6 : ℂ) - ((weightC4_6_14_at a).1 0 : ℂ)) *
        (((weightC4_6_14_at a).1 6 : ℂ) - ((weightC4_6_14_at a).1 0 : ℂ))) = (2440 / 343 : ℂ) := by
    rw [Finset.sum_congr rfl fun a ha => by rw [normSq_coeffC4_b ha], ← Finset.mul_sum]
    have hZ : (∑ a ∈ nzZMod7, ((((weightC4_6_14_at a).1 6 : ℤ) - ((weightC4_6_14_at a).1 0 : ℤ)) *
        (((weightC4_6_14_at a).1 6 : ℤ) - ((weightC4_6_14_at a).1 0 : ℤ)))) = 244 := by
      rw [sum_nzZMod7]; decide
    have hC := congrArg (Int.cast (R := ℂ)) hZ
    push_cast at hC
    rw [hC]; norm_num
  rw [hsumL, hsumR, show weightC4_20_0.1 0 = 20 by decide, show weightC4_20_0.1 5 = 0 by decide,
    show weightC4_20_0.1 6 = 0 by decide, show weightC4_2_3.1 0 = 2 by decide,
    show weightC4_2_3.1 5 = 3 by decide, show weightC4_2_3.1 6 = 3 by decide]
  norm_num

private theorem suppC4_dist_gt_four :
    ∀ u ∈ suppC4, ∀ v ∈ suppC4, u ≠ v → 4 < l1Dist u v := by
  intro u hu v hv huv
  simp only [suppC4, Finset.mem_insert, Finset.mem_image] at hu hv
  rcases hu with rfl | rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | rfl | ⟨b, hb, rfl⟩
  · exact absurd rfl huv
  · have h := l1Dist_ge_coord weightC4_20_0 weightC4_2_3 0
    simp only [weightC4_20_0_apply, weightC4_2_3_apply, ↓reduceIte] at h; omega
  · have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have h := l1Dist_ge_coord weightC4_20_0 (weightC4_6_14_at b) 0
    simp only [weightC4_20_0_apply, weightC4_6_14_at_apply hb0, ↓reduceIte] at h; omega
  · have h := l1Dist_ge_coord weightC4_2_3 weightC4_20_0 0
    simp only [weightC4_20_0_apply, weightC4_2_3_apply, ↓reduceIte] at h; omega
  · exact absurd rfl huv
  · have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have h := l1Dist_ge_coord weightC4_2_3 (weightC4_6_14_at b) b
    simp only [weightC4_2_3_apply, weightC4_6_14_at_apply hb0, hb0, ↓reduceIte] at h; omega
  · have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have h := l1Dist_ge_coord (weightC4_6_14_at a) weightC4_20_0 0
    simp only [weightC4_20_0_apply, weightC4_6_14_at_apply ha0, ↓reduceIte] at h; omega
  · have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have h := l1Dist_ge_coord (weightC4_6_14_at a) weightC4_2_3 a
    simp only [weightC4_2_3_apply, weightC4_6_14_at_apply ha0, ha0, ↓reduceIte] at h; omega
  · have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hab : a ≠ b := fun h => huv (congrArg weightC4_6_14_at h)
    have h := l1Dist_ge_coord (weightC4_6_14_at a) (weightC4_6_14_at b) a
    simp only [weightC4_6_14_at_apply ha0, weightC4_6_14_at_apply hb0, ha0, hab, ↓reduceIte] at h
    omega

/-- `codeC4` satisfies the third quadratic form condition `(QF3)`. -/
theorem codeC4_qf3 : QF3 codeC4 := by
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  rw [qf3_iff, codeC4_eq_sumCode]
  have hL := inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist coprime_20_7 suppC4 coeffC4
    (psi0C4_eq_sum ▸ norm_psi0C4) (psi0C4_eq_sum ▸ opZ_psi0C4) suppC4_dist_gt_four
    .sym .sym h01 h01 0
  have hR := inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist coprime_20_7 suppC4 coeffC4
    (psi0C4_eq_sum ▸ norm_psi0C4) (psi0C4_eq_sum ▸ opZ_psi0C4) suppC4_dist_gt_four
    .sym .sym h01 h01 ((7 - 1 : ℕ) : ZMod 7)
  simp only [flipOp_sym] at hL hR
  rw [hL, hR]
  simp only [inner_opS_opS_symUnitVec_self h01, shiftWeight_apply, sum_suppC4,
    normSq_coeffC4_20_0, normSq_coeffC4_2_3]
  rw [show (0 : ZMod 7) - 0 = 0 by decide, show (1 : ZMod 7) - 0 = 1 by decide,
    show (0 : ZMod 7) - ((7 - 1 : ℕ) : ZMod 7) = 1 by decide,
    show (1 : ZMod 7) - ((7 - 1 : ℕ) : ZMod 7) = 2 by decide]
  have hsumL : ∑ a ∈ nzZMod7, (Complex.normSq (coeffC4 (weightC4_6_14_at a)) : ℂ) *
      ((((weightC4_6_14_at a).1 0 + 1) * (weightC4_6_14_at a).1 1 +
        ((weightC4_6_14_at a).1 1 + 1) * (weightC4_6_14_at a).1 0 : ℕ) : ℂ) =
      (2180 / 343 : ℂ) := by
    rw [Finset.sum_congr rfl fun a ha => by rw [normSq_coeffC4_b ha], ← Finset.mul_sum]
    have hN : (∑ a ∈ nzZMod7, (((weightC4_6_14_at a).1 0 + 1) * (weightC4_6_14_at a).1 1 +
        ((weightC4_6_14_at a).1 1 + 1) * (weightC4_6_14_at a).1 0)) = 218 := by
      rw [sum_nzZMod7]; decide
    rw [← Nat.cast_sum, hN]; norm_num
  have hsumR : ∑ a ∈ nzZMod7, (Complex.normSq (coeffC4 (weightC4_6_14_at a)) : ℂ) *
      ((((weightC4_6_14_at a).1 1 + 1) * (weightC4_6_14_at a).1 2 +
        ((weightC4_6_14_at a).1 2 + 1) * (weightC4_6_14_at a).1 1 : ℕ) : ℂ) =
      (280 / 343 : ℂ) := by
    rw [Finset.sum_congr rfl fun a ha => by rw [normSq_coeffC4_b ha], ← Finset.mul_sum]
    have hN : (∑ a ∈ nzZMod7, (((weightC4_6_14_at a).1 1 + 1) * (weightC4_6_14_at a).1 2 +
        ((weightC4_6_14_at a).1 2 + 1) * (weightC4_6_14_at a).1 1)) = 28 := by
      rw [sum_nzZMod7]; decide
    rw [← Nat.cast_sum, hN]; norm_num
  rw [hsumL, hsumR, show weightC4_20_0.1 0 = 20 by decide, show weightC4_20_0.1 1 = 0 by decide,
    show weightC4_20_0.1 2 = 0 by decide, show weightC4_2_3.1 0 = 2 by decide,
    show weightC4_2_3.1 1 = 3 by decide, show weightC4_2_3.1 2 = 3 by decide]
  norm_num

/-- `codeC4` satisfies reduced Knill–Laflamme condition `(C3)`. -/
theorem codeC4_condC3 : CondC3 codeC4 :=
  dpi_condC3 codeC4_isQuditCode codeC4_isDPI codeC4_qf1

/-- `codeC4` satisfies reduced Knill–Laflamme condition `(C4)`. -/
theorem codeC4_condC4 : CondC4 codeC4 :=
  dpi_condC4 (by omega) codeC4_isQuditCode codeC4_isDPI codeC4_qf2

/-- `codeC4` is not sparse: `(2, 3, 3, 3, 3, 3, 3)` lies in the support and has `ℓ¹`-distance `2`
to its cyclic shift `(3, 2, 3, 3, 3, 3, 3)`. -/
theorem codeC4_not_isSparse : ¬ IsSparse codeC4 := by
  intro hsp
  have hmem : weightC4_2_3 ∈ symSupport (codeC4 (logicalKet 0)) := by
    rw [codeC4_eq_sumCode, mem_symSupport_mkCodeFromZero_iff]
    refine ⟨by simp [suppC4], fun hzero => ?_⟩
    have hns : Complex.normSq (coeffC4 weightC4_2_3) = 0 := by rw [hzero, map_zero]
    rw [normSq_coeffC4_2_3] at hns
    norm_num at hns
  have hdist := ((isSparse_iff codeC4).mp hsp).2 weightC4_2_3 hmem weightC4_2_3 hmem 1
    (Or.inr (by decide))
  have hval : l1Dist weightC4_2_3 (shiftWeight weightC4_2_3 1) = 2 := by
    rw [l1Dist_def, sum_zmod7]; simp only [shiftWeight_apply, weightC4_2_3_apply]; decide
  omega

/-- `codeC4` is not an SDPI code. -/
theorem codeC4_not_isSDPI : ¬ IsSDPI codeC4 :=
  fun h => codeC4_not_isSparse ((isSDPI_iff codeC4).mp h).1

/-- Exact off-diagonal matrix element `⟪|0̄⟩, S̃^{(0,1)} |1̄⟩⟫ = 120 / 49` for `codeC4`. -/
theorem codeC4_inner_opS01_0_1 :
    ⟪codeC4 (logicalKet 0), opS 0 1 (codeC4 (logicalKet 1))⟫_ℂ = (120 / 49 : ℂ) := by
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  rw [codeC4_eq_sumCode, mkCodeFromZero_logicalKet_sum, mkCodeFromZero_logicalKet_sum,
    map_sum, sum_inner]
  have hdist_ne2 : ∀ u ∈ suppC4, ∀ v ∈ suppC4,
      (u ≠ weightC4_2_3 ∨ v ≠ weightC4_2_3) → l1Dist u (shiftWeight v 1) ≠ 2 := by
    intro u hu v hv hne
    simp only [suppC4, Finset.mem_insert, Finset.mem_image] at hu hv
    rcases hu with rfl | rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | rfl | ⟨b, hb, rfl⟩
    · have h := l1Dist_ge_coord weightC4_20_0 (shiftWeight weightC4_20_0 1) 0
      simp only [shiftWeight_apply, weightC4_20_0_apply] at h
      have h01' : (0 : ZMod 7) - 1 ≠ 0 := by decide
      simp only [↓reduceIte, h01'] at h; omega
    · have h := l1Dist_ge_coord weightC4_20_0 (shiftWeight weightC4_2_3 1) 0
      simp only [shiftWeight_apply, weightC4_20_0_apply, weightC4_2_3_apply] at h
      have h01' : (0 : ZMod 7) - 1 ≠ 0 := by decide
      simp only [↓reduceIte, h01'] at h; omega
    · have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      have h := l1Dist_ge_coord weightC4_20_0 (shiftWeight (weightC4_6_14_at b) 1) 0
      simp only [shiftWeight_apply, weightC4_20_0_apply, weightC4_6_14_at_apply hb0] at h
      have h01' : (0 : ZMod 7) - 1 ≠ 0 := by decide
      simp only [↓reduceIte, h01'] at h; split_ifs at h <;> omega
    · have h := l1Dist_ge_coord weightC4_2_3 (shiftWeight weightC4_20_0 1) 1
      simp only [shiftWeight_apply, weightC4_20_0_apply, weightC4_2_3_apply, sub_self,
        h01.symm, ↓reduceIte] at h; omega
    · rcases hne with h | h <;> exact absurd rfl h
    · have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      have h := l1Dist_ge_coord weightC4_2_3 (shiftWeight (weightC4_6_14_at b) 1) (b + 1)
      simp only [shiftWeight_apply, weightC4_2_3_apply, weightC4_6_14_at_apply hb0,
        add_sub_cancel_right, hb0, ↓reduceIte] at h
      split_ifs at h <;> omega
    · have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have h := l1Dist_ge_coord (weightC4_6_14_at a) (shiftWeight weightC4_20_0 1) 1
      simp only [shiftWeight_apply, weightC4_20_0_apply, weightC4_6_14_at_apply ha0, sub_self,
        h01.symm, ↓reduceIte] at h
      split_ifs at h <;> omega
    · have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have h := l1Dist_ge_coord (weightC4_6_14_at a) (shiftWeight weightC4_2_3 1) a
      simp only [shiftWeight_apply, weightC4_2_3_apply, weightC4_6_14_at_apply ha0, ha0,
        ↓reduceIte] at h
      split_ifs at h <;> omega
    · have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      have h := l1Dist_ge_coord (weightC4_6_14_at a) (shiftWeight (weightC4_6_14_at b) 1) 0
      simp only [shiftWeight_apply, weightC4_6_14_at_apply ha0, weightC4_6_14_at_apply hb0] at h
      have h01' : (0 : ZMod 7) - 1 ≠ 0 := by decide
      simp only [↓reduceIte, h01'] at h; split_ifs at h <;> omega
  rw [Finset.sum_eq_single weightC4_2_3]
  · rw [inner_sum, Finset.sum_eq_single weightC4_2_3]
    · simp only [map_smul, inner_smul_left, inner_smul_right, shiftWeight_zero]
      rw [← mul_assoc, Complex.mul_conj, normSq_coeffC4_2_3]
      have hstep := inner_symUnitVec_flipOp_symUnitVec .sym h01 weightC4_2_3
        (shiftWeight weightC4_2_3 1)
      simp only [flipOp_sym] at hstep
      rw [hstep]
      have hq : 0 < (shiftWeight weightC4_2_3 1).1 1 := by rw [shiftWeight_apply]; decide
      have hp : 0 < (shiftWeight weightC4_2_3 1).1 0 := by rw [shiftWeight_apply]; decide
      have hne_q : weightC4_2_3 ≠ stepWeight (shiftWeight weightC4_2_3 1) 0 1 h01 hq := fun h => by
        have := congrArg (fun w : WeightVec 7 20 => w.1 0) h
        simp only [stepWeight_apply, shiftWeight_apply, weightC4_2_3_apply] at this
        revert this; decide
      have heq_p : weightC4_2_3 = stepWeight (shiftWeight weightC4_2_3 1) 1 0 h01.symm hp := by
        ext ξ
        simp only [stepWeight_apply, shiftWeight_apply, weightC4_2_3_apply]
        by_cases hξ1 : ξ = 1
        · subst hξ1; simp [h01.symm]
        · by_cases hξ0 : ξ = 0
          · subst hξ0; simp only [h01, ↓reduceIte]; decide
          · have : ξ - 1 ≠ 0 := fun h => hξ1 (by linear_combination h)
            simp [hξ1, hξ0, this]
      have hval : (((shiftWeight weightC4_2_3 1).1 1 + 1) *
          (shiftWeight weightC4_2_3 1).1 0 : ℕ) = 9 := by
        simp only [shiftWeight_apply, weightC4_2_3_apply]; decide
      simp only [hq, hp, hne_q, ↓reduceDIte, ↓reduceIte, zero_add]
      rw [ite_eq_left_iff.mpr fun h => absurd heq_p h, hval]
      rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · intro v hv hne
      simp only [map_smul, inner_smul_left, inner_smul_right, shiftWeight_zero]
      have hz := inner_symUnitVec_flipOp_eq_zero_of_ne .sym h01
        (hdist_ne2 weightC4_2_3 (by simp [suppC4]) v hv (Or.inr hne))
      simp only [flipOp_sym] at hz
      rw [hz, mul_zero, mul_zero]
    · intro h; exact absurd (by simp [suppC4]) h
  · intro u hu hne
    rw [inner_sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    simp only [map_smul, inner_smul_left, inner_smul_right, shiftWeight_zero]
    have hz := inner_symUnitVec_flipOp_eq_zero_of_ne .sym h01 (hdist_ne2 u hu v hv (Or.inl hne))
    simp only [flipOp_sym] at hz
    rw [hz, mul_zero, mul_zero]
  · intro h; exact absurd (by simp [suppC4]) h

/-- `codeC4` fails reduced Knill–Laflamme condition `(C1)`. -/
theorem codeC4_not_condC1 : ¬ CondC1 codeC4 := by
  intro hc1
  have h := (condC1_iff codeC4).mp hc1 0 1 (by decide) 1 (by omega) (by omega)
  simp only [Nat.cast_one, codeC4_inner_opS01_0_1] at h
  norm_num at h

/-- `codeC4` is not a quantum error-correcting code. -/
theorem codeC4_not_isQECC : ¬ IsQECC codeC4 := by
  intro hq
  have hmem : opS (d := 7) (N := 20) (0 : ZMod 7) (1 : ZMod 7) ∈ errorBasis 7 20 := by
    simpa using opS_mem_errorBasis (d := 7) (N := 20) (p := 0) (q := 1) (by omega) (by omega)
  obtain ⟨c, hc⟩ := (isQECC_iff codeC4).mp hq _ (id_mem_errorBasis 7 20) _ hmem
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have h := hc 0 1
  simp only [LinearMap.id_apply, h01, ↓reduceIte, mul_zero, codeC4_inner_opS01_0_1] at h
  norm_num at h

end Papers.arxiv_2410_02407
