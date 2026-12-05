module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import Papers.arxiv_2403_10626.Basic

import PaperLib.GroupTheory.SpecificGroups.SteinbergThree
import PaperLib.LinearAlgebra.BilinearForm.SymplecticRadicalBasis

/-!
# Existence of Modulo-4 Normal Forms for Even-Diagonal Symmetric Matrices

This module proves that every even-diagonal symmetric `n × n` integer matrix `A` is congruent via
an `n × n` unimodular integer matrix `P` (`det P = 1 ∨ det P = -1`) to a modulo-`4` block-diagonal
normal form `mod4NormalForm r s t p m`.

The proof proceeds by lifting the alternating normal form over `ZMod 2` to `SL(n, ℤ)`, decoupling
and normalizing the `2 × 2` hyperbolic blocks modulo `4` into `[[2, 1], [1, 2]]` and
`[[0, 1], [1, 0]]`, isolating `1 × 1` diagonal blocks `[2]` from the complementary even-entry
symmetric block, and finally halving the remaining zero-diagonal even-off-diagonal block to reduce
it modulo `4` to copies of `[[0, 2], [2, 0]]` and `[0]`.

## Main declarations

- `Papers.«arxiv-2403.10626».exists_det_eq_one_mod2Map_eq`: unimodular integer lift of invertible
  matrices over `ZMod 2`.
- `Papers.«arxiv-2403.10626».exists_congr_mod4_weak_normalForm`: preliminary modulo-`4` block
  decomposition into `[[2, 1], [1, 2]]`, `[[0, 1], [1, 0]]`, `[2]`, and a symmetric matrix `Z` with
  zero diagonal modulo `4` and off-diagonal entries `0` or `2` modulo `4`.
- `Papers.«arxiv-2403.10626».exists_congr_mod4_evenOffDiag_zeroDiag`: modulo-`4` block
  diagonalization of such a matrix `Z` into `[[0, 2], [2, 0]]` and `[0]`.
- `Papers.«arxiv-2403.10626».exists_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».exists_unimodular_congr_mod4NormalForm`: existence of the full
  modulo-`4` normal form for every even-diagonal symmetric integer matrix.

## Source correspondence

- `lem:mod4`: `Papers.«arxiv-2403.10626».exists_congr_mod4_weak_normalForm`
- `lem:mod4-2`: `Papers.«arxiv-2403.10626».exists_congr_mod4_evenOffDiag_zeroDiag` (formalizes the
  congruence on `Z` with explicit block multiplicities `t` and `m`, matching the proof's
  `P^T Z P` conclusion)
- `th:mod4`: `Papers.«arxiv-2403.10626».exists_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».exists_unimodular_congr_mod4NormalForm`
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_10626

/-! ### 1. Lifting Invertible Matrices over `ZMod 2` to `SL(n, ℤ)` -/

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- Every invertible `n × n` matrix over `ZMod 2` lifts under entrywise reduction modulo `2` to an
`n × n` integer matrix of determinant `1`. -/
theorem exists_det_eq_one_mod2Map_eq {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hS₀ : IsUnit S₀.det) :
    ∃ S : Matrix (Fin n) (Fin n) ℤ, S.det = 1 ∧ mod2Map S = S₀ := by
  have hdet : S₀.det = 1 := zmod2_eq_one_of_ne_zero hS₀.ne_zero
  obtain ⟨g, hg⟩ :=
    Matrix.SpecialLinearGroup.map_intCast_zmod_surjective_of_pos n 2 (by decide) ⟨S₀, hdet⟩
  refine ⟨g.1, g.2, ?_⟩
  ext i j
  have hij := congr_fun (congr_fun (congr_arg Subtype.val hg) i) j
  simpa using hij

/-! ### 2. Modular Arithmetic and Congruence Reindexing Helpers -/

private lemma zmod2_eq_zero_of_even {z : ℤ} (hz : Even z) : (z : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hz
  push_cast
  exact CharTwo.add_self_eq_zero (k : ZMod 2)

private lemma two_dvd_of_zmod2_eq_zero {z : ℤ} (hz : (z : ZMod 2) = 0) : 2 ∣ z :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz

private lemma zmod4_eq_zero_or_two_of_zmod2_eq_zero {z : ℤ} (hz : (z : ZMod 2) = 0) :
    (z : ZMod 4) = 0 ∨ (z : ZMod 4) = 2 := by
  have hcast : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (z : ZMod 4) = 0 := by
    rw [map_intCast]
    exact hz
  generalize (z : ZMod 4) = a at hcast ⊢
  fin_cases a
  · exact Or.inl rfl
  · exfalso; revert hcast; decide
  · exact Or.inr rfl
  · exfalso; revert hcast; decide

private lemma zmod4_eq_one_or_three_of_zmod2_eq_one {z : ℤ} (hz : (z : ZMod 2) = 1) :
    (z : ZMod 4) = 1 ∨ (z : ZMod 4) = 3 := by
  have hcast : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (z : ZMod 4) = 1 := by
    rw [map_intCast]
    exact hz
  generalize (z : ZMod 4) = a at hcast ⊢
  fin_cases a
  · exfalso; revert hcast; decide
  · exact Or.inl rfl
  · exfalso; revert hcast; decide
  · exact Or.inr rfl

private lemma two_dvd_of_zmod4_eq_zero_or_two {z : ℤ}
    (hz : (z : ZMod 4) = 0 ∨ (z : ZMod 4) = 2) : 2 ∣ z := by
  have hz2 : (z : ZMod 2) = 0 := by
    rw [← map_intCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) z]
    rcases hz with h | h <;> rw [h] <;> decide
  exact two_dvd_of_zmod2_eq_zero hz2

private lemma eq_two_smul_div_of_mod2Map_eq_zero {m n : ℕ} {C : Matrix (Fin m) (Fin n) ℤ}
    (hC : mod2Map C = 0) : C = (2 : ℤ) • C.map (· / 2) := by
  ext i j
  have hij : (C i j : ZMod 2) = 0 := by
    simpa using congr_fun (congr_fun hC i) j
  have hdvd : 2 ∣ C i j := two_dvd_of_zmod2_eq_zero hij
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  omega

private lemma mod4Map_four_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    mod4Map ((4 : ℤ) • M) = 0 := by
  ext i j
  simp only [mod4Map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat,
    Matrix.zero_apply]
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul]

private lemma mod4Map_two_smul_eq_of_mod2Map_eq {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ} (h : mod2Map A = mod2Map B) :
    mod4Map ((2 : ℤ) • A) = mod4Map ((2 : ℤ) • B) := by
  have hsub : mod2Map (A - B) = 0 := by rw [mod2Map_sub, h, sub_self]
  have hdiv := eq_two_smul_div_of_mod2Map_eq_zero hsub
  have h2 : (2 : ℤ) • A - (2 : ℤ) • B = (4 : ℤ) • (A - B).map (· / 2) := by
    calc
      (2 : ℤ) • A - (2 : ℤ) • B = (2 : ℤ) • (A - B) := (smul_sub (2 : ℤ) A B).symm
      _ = (2 : ℤ) • ((2 : ℤ) • (A - B).map (· / 2)) := by rw [← hdiv]
      _ = (4 : ℤ) • (A - B).map (· / 2) := by rw [smul_smul]; norm_num
  rw [← sub_eq_zero, ← mod4Map_sub, h2, mod4Map_four_smul]

private lemma isCongruentInt_submatrix_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) : IsCongruentInt A (A.submatrix σ σ) := by
  let P : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix σ.symm id
  refine ⟨P, isUnimodular_submatrix_one σ.symm, ?_⟩
  ext i j
  simp [P, Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq, Equiv.eq_symm_apply]

private lemma isMod4Congruent_submatrix_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) : IsMod4Congruent A (A.submatrix σ σ) :=
  (isCongruentInt_submatrix_perm A σ).isMod4Congruent

private lemma isMod4Congruent_submatrix_equiv {m n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} (e : Fin m ≃ Fin n)
    (h : IsMod4Congruent (A.submatrix e e) (B.submatrix e e)) :
    IsMod4Congruent A B := by
  rw [isMod4Congruent_iff_isUnimodular] at h ⊢
  obtain ⟨P, hPu, hcong⟩ := h
  refine ⟨P.submatrix e.symm e.symm, hPu.submatrix e.symm, ?_⟩
  have hmul : (P.submatrix e.symm e.symm)ᵀ * A * P.submatrix e.symm e.symm =
      (Pᵀ * A.submatrix e e * P).submatrix e.symm e.symm := by
    have hA : A = (A.submatrix e e).submatrix e.symm e.symm := by simp
    have hPt : (P.submatrix e.symm e.symm)ᵀ = Pᵀ.submatrix e.symm e.symm := rfl
    rw [hPt]
    conv_lhs => rw [hA]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hmul, mod4Map_submatrix, hcong, ← mod4Map_submatrix]
  simp

private lemma isMod4Congruent_of_equiv {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} (e : α ≃ Fin n)
    {U' : Matrix α α ℤ} (hU' : U'.det = 1 ∨ U'.det = -1)
    (hcong : (U'ᵀ * A.submatrix e e * U').map (Int.cast : ℤ → ZMod 4) =
      (B.submatrix e e).map (Int.cast : ℤ → ZMod 4)) :
    IsMod4Congruent A B := by
  let U : Matrix (Fin n) (Fin n) ℤ := U'.submatrix e.symm e.symm
  have hU_det : U.det = 1 ∨ U.det = -1 := by
    rwa [Matrix.det_submatrix_equiv_self e.symm U']
  refine ⟨U, hU_det, ?_⟩
  have hmul : Uᵀ * A * U = (U'ᵀ * A.submatrix e e * U').submatrix e.symm e.symm := by
    have hA : A = (A.submatrix e e).submatrix e.symm e.symm := by simp
    have hUt : Uᵀ = U'ᵀ.submatrix e.symm e.symm := rfl
    rw [hUt]
    conv_lhs => rw [hA]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hmul, mod4Map_def, mod4Map_def, ← Matrix.submatrix_map, hcong, Matrix.submatrix_map]
  simp

private lemma isMod4Congruent_submatrix_of_equiv {k m n : ℕ}
    {M₁ : Matrix (Fin m) (Fin m) ℤ} {M₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : k = m) (h₂ : k = n) (e : Fin m ≃ Fin n)
    (he : mod4Map M₁ = mod4Map (M₂.submatrix e e)) :
    IsMod4Congruent (M₁.submatrix (finCongr h₁) (finCongr h₁))
      (M₂.submatrix (finCongr h₂) (finCongr h₂)) := by
  subst h₁; subst h₂
  exact (IsMod4Congruent.of_mod4Map_eq he).trans (isMod4Congruent_submatrix_perm M₂ e).symm

private lemma isMod4Congruent_diagJoin_submatrix {a b c : ℕ}
    {A₁ A₂ : Matrix (Fin a) (Fin a) ℤ} {B : Matrix (Fin b) (Fin b) ℤ}
    {C : Matrix (Fin c) (Fin c) ℤ} (h₂ : b = c) (hA : IsMod4Congruent A₁ A₂)
    (hBC : IsMod4Congruent B (C.submatrix (finCongr h₂) (finCongr h₂))) :
    IsMod4Congruent (diagJoin A₁ B)
      ((diagJoin A₂ C).submatrix (finCongr (by omega : a + b = a + c))
        (finCongr (by omega : a + b = a + c))) := by
  subst h₂
  exact hA.diagJoin hBC

private lemma isMod4Congruent_diagJoin_right_submatrix {k a b c : ℕ}
    (A : Matrix (Fin a) (Fin a) ℤ) {B : Matrix (Fin b) (Fin b) ℤ}
    {C : Matrix (Fin c) (Fin c) ℤ} (h₁ : k = a + b) (h₂ : b = c)
    (hBC : IsMod4Congruent B (C.submatrix (finCongr h₂) (finCongr h₂))) :
    IsMod4Congruent ((diagJoin A B).submatrix (finCongr h₁) (finCongr h₁))
      ((diagJoin A C).submatrix (finCongr (by omega : k = a + c))
        (finCongr (by omega : k = a + c))) := by
  subst h₂; subst h₁
  exact (IsMod4Congruent.refl A).diagJoin hBC

private lemma diagJoin_left_submatrix_finCongr {m₁ m₂ n₁ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ) (h₁ : n₁ = m₁) :
    diagJoin (M₁.submatrix (finCongr h₁) (finCongr h₁)) M₂ =
      (diagJoin M₁ M₂).submatrix (finCongr (by omega : n₁ + m₂ = m₁ + m₂))
        (finCongr (by omega : n₁ + m₂ = m₁ + m₂)) := by
  subst h₁; rfl

private lemma submatrix_finCongr_trans {a b c : ℕ} {R : Type*} (M : Matrix (Fin c) (Fin c) R)
    (h₁ : b = c) (h₂ : a = b) :
    (M.submatrix (finCongr h₁) (finCongr h₁)).submatrix (finCongr h₂) (finCongr h₂) =
      M.submatrix (finCongr (h₂.trans h₁)) (finCongr (h₂.trans h₁)) := by
  subst h₁; subst h₂; rfl

private lemma submatrix_finCongr_self {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (h : n = n) :
    M.submatrix (finCongr h) (finCongr h) = M := rfl

/-! ### 3. Alternating Normal Form over `ZMod 2` via `diagJoin` -/

private lemma altNormalForm_zmod2_eq_mod2Map (k d : ℕ) :
    Matrix.altNormalForm (ZMod 2) k d =
      mod2Map (diagJoin (repeatBlock2 k block010Int) (repeatBlock1 d 0)) := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨sj, rfl⟩
  cases si with
  | inl u =>
    cases sj with
    | inl v =>
      simp only [finSumFinEquiv_apply_left]
      rw [Matrix.altNormalForm_apply_charTwo, mod2Map_diagJoin, diagJoin_apply_castAdd_castAdd,
        mod2Map_apply, repeatBlock2_apply]
      simp only [Fin.val_castAdd, block010Int_apply]
      by_cases hdiv : u.val / 2 = v.val / 2
      · by_cases huv : u = v
        · subst huv
          simp
        · have hne_cast : Fin.castAdd d u ≠ Fin.castAdd d v := fun hc ↦
            huv (Fin.ext (by simpa using congr_arg Fin.val hc))
          have hne_mod : (⟨u.val % 2, by omega⟩ : Fin 2) ≠ ⟨v.val % 2, by omega⟩ := fun hc ↦ by
            have hm : u.val % 2 = v.val % 2 := congr_arg Fin.val hc
            exact huv (Fin.ext (by omega))
          have ht : u.val < 2 * k ∧ v.val < 2 * k ∧ u.val / 2 = v.val / 2 ∧
              Fin.castAdd d u ≠ Fin.castAdd d v := ⟨u.isLt, v.isLt, hdiv, hne_cast⟩
          simp [ht, hne_mod]
      · simp [hdiv]
    | inr v =>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      rw [Matrix.altNormalForm_apply_charTwo, mod2Map_diagJoin, diagJoin_apply_castAdd_natAdd]
      simp
  | inr u =>
    cases sj with
    | inl v =>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      rw [Matrix.altNormalForm_apply_charTwo, mod2Map_diagJoin, diagJoin_apply_natAdd_castAdd]
      simp
    | inr v =>
      simp only [finSumFinEquiv_apply_right]
      rw [Matrix.altNormalForm_apply_charTwo, mod2Map_diagJoin, diagJoin_apply_natAdd_natAdd,
        mod2Map_repeatBlock1, Int.cast_zero, repeatBlock1_apply, ite_self]
      simp

private lemma diagJoin_block010_repeatBlock2 (k d : ℕ) :
    diagJoin block010Int (diagJoin (repeatBlock2 k block010Int) (repeatBlock1 d 0)) =
      (diagJoin (repeatBlock2 (k + 1) block010Int) (repeatBlock1 d 0)).submatrix
        (finCongr (by omega : 2 + (2 * k + d) = 2 * (k + 1) + d))
        (finCongr (by omega : 2 + (2 * k + d) = 2 * (k + 1) + d)) := by
  have hrep : diagJoin block010Int (repeatBlock2 k block010Int) =
      (repeatBlock2 (k + 1) block010Int).submatrix
        (finCongr (by omega : 2 + 2 * k = 2 * (k + 1)))
        (finCongr (by omega : 2 + 2 * k = 2 * (k + 1))) := by
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
    rcases finSumFinEquiv.surjective j with ⟨sj, rfl⟩
    cases si with
    | inl u =>
      cases sj with
      | inl v =>
        simp only [finSumFinEquiv_apply_left, diagJoin_apply_castAdd_castAdd, submatrix_apply,
          finCongr_apply, repeatBlock2_apply]
        split_ifs with hdiv
        · congr 1 <;> ext <;> simp <;> omega
        · exfalso; apply hdiv; simp; omega
      | inr v =>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          diagJoin_apply_castAdd_natAdd, submatrix_apply, finCongr_apply, repeatBlock2_apply]
        split_ifs with hdiv
        · exfalso; simp at hdiv; omega
        · rfl
    | inr u =>
      cases sj with
      | inl v =>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          diagJoin_apply_natAdd_castAdd, submatrix_apply, finCongr_apply, repeatBlock2_apply]
        split_ifs with hdiv
        · exfalso; simp at hdiv; omega
        · rfl
      | inr v =>
        simp only [finSumFinEquiv_apply_right, diagJoin_apply_natAdd_natAdd, submatrix_apply,
          finCongr_apply, repeatBlock2_apply, Fin.val_cast, Fin.val_natAdd]
        simp
  have h1 : diagJoin (diagJoin block010Int (repeatBlock2 k block010Int)) (repeatBlock1 d 0) =
      (diagJoin (repeatBlock2 (k + 1) block010Int) (repeatBlock1 d 0)).submatrix
        (finCongr (by omega : (2 + 2 * k) + d = 2 * (k + 1) + d))
        (finCongr (by omega : (2 + 2 * k) + d = 2 * (k + 1) + d)) := by
    rw [hrep]
    exact diagJoin_left_submatrix_finCongr (repeatBlock2 (k + 1) block010Int)
      (repeatBlock1 d 0) (by omega)
  have h2 := congr_arg
    (fun X ↦ X.submatrix (finCongr (Nat.add_assoc 2 (2 * k) d).symm)
      (finCongr (Nat.add_assoc 2 (2 * k) d).symm)) h1
  have hlhs : (diagJoin (diagJoin block010Int (repeatBlock2 k block010Int))
      (repeatBlock1 d 0)).submatrix
        (finCongr (Nat.add_assoc 2 (2 * k) d).symm)
        (finCongr (Nat.add_assoc 2 (2 * k) d).symm) =
      diagJoin block010Int (diagJoin (repeatBlock2 k block010Int) (repeatBlock1 d 0)) := by
    rw [diagJoin_assoc, submatrix_finCongr_trans, submatrix_finCongr_self]
  rw [← hlhs, h2, submatrix_finCongr_trans]

/-! ### 4. Decoupling and Normalizing `2 × 2` Hyperbolic Blocks Modulo `4` -/

private lemma block010Int_mul_self : block010Int * block010Int = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma split_hyperbolic_block_mod4 {m : ℕ} {M : Matrix (Fin (2 + m)) (Fin (2 + m)) ℤ}
    {B₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hM : IsEvenDiagSymm M) (hmod2 : mod2Map M = diagJoin (mod2Map block010Int) B₀) :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℤ) (W : Matrix (Fin m) (Fin m) ℤ),
      IsEvenDiagSymm H ∧ mod2Map H = mod2Map block010Int ∧
      IsEvenDiagSymm W ∧ mod2Map W = B₀ ∧
      IsMod4Congruent M (diagJoin H W) := by
  let e : Fin 2 ⊕ Fin m ≃ Fin (2 + m) := finSumFinEquiv
  let M' : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ := M.submatrix e e
  let H : Matrix (Fin 2) (Fin 2) ℤ := M.submatrix (Fin.castAdd m) (Fin.castAdd m)
  let C : Matrix (Fin 2) (Fin m) ℤ := M.submatrix (Fin.castAdd m) (Fin.natAdd 2)
  let W : Matrix (Fin m) (Fin m) ℤ := M.submatrix (Fin.natAdd 2) (Fin.natAdd 2)
  have hM'_eq : M' = Matrix.fromBlocks H C Cᵀ W := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [M', H, e]
      | inr j => simp [M', C, e]
    | inr i =>
      cases y with
      | inl j =>
        simp only [M', C, e, submatrix_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, fromBlocks_apply₂₁, transpose_apply]
        exact hM.apply (Fin.natAdd 2 i) (Fin.castAdd m j)
      | inr j => simp [M', W, e]
  have hH_symm : IsEvenDiagSymm H := hM.submatrix (Fin.castAdd m)
  have hW_symm : IsEvenDiagSymm W := hM.submatrix (Fin.natAdd 2)
  have hH2 : mod2Map H = mod2Map block010Int := by
    ext i j
    have hij := congr_fun (congr_fun hmod2 (Fin.castAdd m i)) (Fin.castAdd m j)
    simpa [H] using hij
  have hC2 : mod2Map C = 0 := by
    ext i j
    have hij := congr_fun (congr_fun hmod2 (Fin.castAdd m i)) (Fin.natAdd 2 j)
    simpa [C] using hij
  have hW2 : mod2Map W = B₀ := by
    ext i j
    have hij := congr_fun (congr_fun hmod2 (Fin.natAdd 2 i)) (Fin.natAdd 2 j)
    simpa [W] using hij
  let E : Matrix (Fin 2) (Fin 2) ℤ := (H - block010Int).map (· / 2)
  have hH_decomp : H = block010Int + (2 : ℤ) • E := by
    have hsub : mod2Map (H - block010Int) = 0 := by rw [mod2Map_sub, hH2, sub_self]
    have hdiv := eq_two_smul_div_of_mod2Map_eq_zero hsub
    calc
      H = block010Int + (H - block010Int) := (add_sub_cancel block010Int H).symm
      _ = block010Int + (2 : ℤ) • E := by rw [← hdiv]
  let C' : Matrix (Fin 2) (Fin m) ℤ := C.map (· / 2)
  have hC_decomp : C = (2 : ℤ) • C' := eq_two_smul_div_of_mod2Map_eq_zero hC2
  let X : Matrix (Fin 2) (Fin m) ℤ := -(block010Int * C)
  let U' : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ := Matrix.fromBlocks 1 X 0 1
  have hU'_det : U'.det = 1 := by simp [U', Matrix.det_fromBlocks_zero₂₁]
  have hHX : H * X + C = -((4 : ℤ) • (E * (block010Int * C'))) := by
    have hX : X = -((2 : ℤ) • (block010Int * C')) := by
      simp [X, hC_decomp, Matrix.mul_smul]
    have hJ : block010Int * (block010Int * C') = C' := by
      rw [← Matrix.mul_assoc, block010Int_mul_self, Matrix.one_mul]
    rw [hH_decomp, hX, hC_decomp, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJ]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hXH : Xᵀ * H + Cᵀ = -((4 : ℤ) • (E * (block010Int * C'))ᵀ) := by
    calc
      Xᵀ * H + Cᵀ = (H * X + C)ᵀ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, hH_symm.isSymm.eq]
      _ = -((4 : ℤ) • (E * (block010Int * C'))ᵀ) := by
        rw [hHX]; rfl
  have hXC : Xᵀ * C = -((4 : ℤ) • ((block010Int * C')ᵀ * C')) := by
    have hXt : Xᵀ = -((2 : ℤ) • (block010Int * C')ᵀ) := by
      have hX : X = -((2 : ℤ) • (block010Int * C')) := by
        simp [X, hC_decomp, Matrix.mul_smul]
      rw [hX]; rfl
    rw [hXt, hC_decomp, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  have hW_diff : (Xᵀ * H + Cᵀ) * X + (Xᵀ * C + W) =
      W + (4 : ℤ) • (-((E * (block010Int * C'))ᵀ * X) - (block010Int * C')ᵀ * C') := by
    rw [hXH, hXC, Matrix.neg_mul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hcong' : IsMod4Congruent M (diagJoin H W) := by
    refine isMod4Congruent_of_equiv e (Or.inl hU'_det) ?_
    have hdiag : (diagJoin H W).submatrix e e = Matrix.fromBlocks H 0 0 W := by
      ext x y; simp [diagJoin_def, e]
    have hprod : U'ᵀ * (M.submatrix e e) * U' =
        Matrix.fromBlocks H (H * X + C) (Xᵀ * H + Cᵀ) ((Xᵀ * H + Cᵀ) * X + (Xᵀ * C + W)) := by
      change U'ᵀ * M' * U' = _
      rw [hM'_eq]
      simp [U', Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [hdiag, hprod, hW_diff, hHX, hXH]
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => rfl
      | inr j =>
        change mod4Map (-((4 : ℤ) • (E * (block010Int * C')))) i j = 0
        rw [mod4Map_neg, mod4Map_four_smul, neg_zero, Matrix.zero_apply]
    | inr i =>
      cases y with
      | inl j =>
        change mod4Map (-((4 : ℤ) • (E * (block010Int * C'))ᵀ)) i j = 0
        rw [mod4Map_neg, mod4Map_four_smul, neg_zero, Matrix.zero_apply]
      | inr j =>
        change mod4Map (W + (4 : ℤ) • (-((E * (block010Int * C'))ᵀ * X) -
            (block010Int * C')ᵀ * C')) i j = mod4Map W i j
        rw [mod4Map_add, mod4Map_four_smul, add_zero]
  exact ⟨H, W, hH_symm, hH2, hW_symm, hW2, hcong'⟩

private lemma normalize_hyperbolic_block_mod4 {H : Matrix (Fin 2) (Fin 2) ℤ}
    (hH : IsEvenDiagSymm H) (hH2 : mod2Map H = mod2Map block010Int) :
    IsMod4Congruent H block212Int ∨ IsMod4Congruent H block010Int := by
  have h01_mod2 : (H 0 1 : ZMod 2) = 1 := by
    have h := congr_fun (congr_fun hH2 0) 1
    simpa using h
  have h00_mod2 : (H 0 0 : ZMod 2) = 0 := zmod2_eq_zero_of_even (hH.even_diag 0)
  have h11_mod2 : (H 1 1 : ZMod 2) = 0 := zmod2_eq_zero_of_even (hH.even_diag 1)
  suffices hstep : ∀ H₁ : Matrix (Fin 2) (Fin 2) ℤ,
      H₁.IsSymm →
      ((H₁ 0 0 : ZMod 4) = 0 ∨ (H₁ 0 0 : ZMod 4) = 2) →
      ((H₁ 1 1 : ZMod 4) = 0 ∨ (H₁ 1 1 : ZMod 4) = 2) →
      (H₁ 0 1 : ZMod 4) = 1 →
      IsMod4Congruent H₁ block212Int ∨ IsMod4Congruent H₁ block010Int by
    rcases zmod4_eq_one_or_three_of_zmod2_eq_one h01_mod2 with h01 | h01
    · exact hstep H hH.isSymm (zmod4_eq_zero_or_two_of_zmod2_eq_zero h00_mod2)
        (zmod4_eq_zero_or_two_of_zmod2_eq_zero h11_mod2) h01
    · let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]
      have hQ_det : Q.det = -1 := by simp [Q, Matrix.det_fin_two]
      let H₁ : Matrix (Fin 2) (Fin 2) ℤ := Qᵀ * H * Q
      have hcongQ : IsMod4Congruent H H₁ := ⟨Q, Or.inr hQ_det, rfl⟩
      have hH₁_symm : H₁.IsSymm := (hH.congr Q).isSymm
      have hH₁_00 : (H₁ 0 0 : ZMod 4) = (H 0 0 : ZMod 4) := by
        simp [H₁, Q, Matrix.mul_apply, Fin.sum_univ_two]
      have hH₁_11 : (H₁ 1 1 : ZMod 4) = (H 1 1 : ZMod 4) := by
        simp [H₁, Q, Matrix.mul_apply, Fin.sum_univ_two]
      have hH₁_01 : (H₁ 0 1 : ZMod 4) = 1 := by
        have hcalc : (H₁ 0 1 : ZMod 4) = -(H 0 1 : ZMod 4) := by
          simp [H₁, Q, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hcalc, h01]
        decide
      rcases hstep H₁ hH₁_symm
        (hH₁_00 ▸ zmod4_eq_zero_or_two_of_zmod2_eq_zero h00_mod2)
        (hH₁_11 ▸ zmod4_eq_zero_or_two_of_zmod2_eq_zero h11_mod2) hH₁_01 with hc | hc
      · exact Or.inl (hcongQ.trans hc)
      · exact Or.inr (hcongQ.trans hc)
  intro H₁ hSymm₁ h00 h11 h01
  have h10 : (H₁ 1 0 : ZMod 4) = 1 := by rw [hSymm₁.apply 0 1, h01]
  have hB010 : mod4Map block010Int = Matrix.of ![![0, 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rcases h00 with h00 | h00 <;> rcases h11 with h11 | h11
  · refine Or.inr (IsMod4Congruent.of_mod4Map_eq ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]
  · let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![0, 1]]
    have hP_det : P.det = 1 := by simp [P, Matrix.det_fin_two]
    have hP_mod4 : mod4Map P = Matrix.of ![![1, -1], ![0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    refine Or.inr ⟨P, Or.inl hP_det, ?_⟩
    have hH₁_eq : mod4Map H₁ = Matrix.of ![![0, 1], ![1, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]
    rw [mod4Map_mul, mod4Map_mul, mod4Map_transpose, hP_mod4, hH₁_eq, hB010]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, 1]]
    have hP_det : P.det = 1 := by simp [P, Matrix.det_fin_two]
    have hP_mod4 : mod4Map P = Matrix.of ![![1, 0], ![-1, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    refine Or.inr ⟨P, Or.inl hP_det, ?_⟩
    have hH₁_eq : mod4Map H₁ = Matrix.of ![![2, 1], ![1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]
    rw [mod4Map_mul, mod4Map_mul, mod4Map_transpose, hP_mod4, hH₁_eq, hB010]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · refine Or.inl (IsMod4Congruent.of_mod4Map_eq ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]

private lemma split_all_hyperbolic_blocks (k l : ℕ) :
    ∀ {M : Matrix (Fin (2 * k + l)) (Fin (2 * k + l)) ℤ},
      IsEvenDiagSymm M →
      mod2Map M = mod2Map (diagJoin (repeatBlock2 k block010Int) (repeatBlock1 l 0)) →
      ∃ (r s : ℕ) (W : Matrix (Fin l) (Fin l) ℤ) (hrs : 2 * r + 2 * s = 2 * k),
        IsEvenDiagSymm W ∧ mod2Map W = 0 ∧
        IsMod4Congruent M
          ((diagJoin (diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int))
              W).submatrix
            (finCongr (by omega : 2 * k + l = (2 * r + 2 * s) + l))
            (finCongr (by omega : 2 * k + l = (2 * r + 2 * s) + l))) := by
  induction k with
  | zero =>
    intro M hM hM2
    have h0l : 2 * 0 + l = l := Nat.zero_add l
    let W : Matrix (Fin l) (Fin l) ℤ := M.submatrix (finCongr h0l.symm) (finCongr h0l.symm)
    have hW_symm : IsEvenDiagSymm W := hM.submatrix _
    have hW2 : mod2Map W = 0 := by
      ext i j
      have hij := congr_fun (congr_fun hM2 (finCongr h0l.symm i)) (finCongr h0l.symm j)
      have hrhs : finCongr h0l.symm i = Fin.natAdd 0 i := by ext; simp
      have hrhs' : finCongr h0l.symm j = Fin.natAdd 0 j := by ext; simp
      rw [mod2Map_submatrix, submatrix_apply, hij, hrhs, hrhs', mod2Map_diagJoin,
        diagJoin_apply_natAdd_natAdd, mod2Map_repeatBlock1, Int.cast_zero, repeatBlock1_apply,
        ite_self, Matrix.zero_apply]
    refine ⟨0, 0, W, rfl, hW_symm, hW2, IsMod4Congruent.of_mod4Map_eq ?_⟩
    ext i j
    have hi : finCongr (by omega : 2 * 0 + l = (2 * 0 + 2 * 0) + l) i =
        Fin.natAdd (2 * 0 + 2 * 0) (finCongr h0l i) := by ext; simp
    have hj : finCongr (by omega : 2 * 0 + l = (2 * 0 + 2 * 0) + l) j =
        Fin.natAdd (2 * 0 + 2 * 0) (finCongr h0l j) := by ext; simp
    rw [mod4Map_submatrix, submatrix_apply, hi, hj, mod4Map_diagJoin, diagJoin_apply_natAdd_natAdd]
    simp [W]
  | succ k ih =>
    intro M hM hM2
    have hk_eq : 2 + (2 * k + l) = 2 * (k + 1) + l := by omega
    let M₀ : Matrix (Fin (2 + (2 * k + l))) (Fin (2 + (2 * k + l))) ℤ :=
      M.submatrix (finCongr hk_eq) (finCongr hk_eq)
    have hM₀_symm : IsEvenDiagSymm M₀ := hM.submatrix _
    have hM₀_mod2 : mod2Map M₀ =
        diagJoin (mod2Map block010Int)
          (mod2Map (diagJoin (repeatBlock2 k block010Int) (repeatBlock1 l 0))) := by
      have h1 : mod2Map M₀ = (mod2Map M).submatrix (finCongr hk_eq) (finCongr hk_eq) := rfl
      rw [h1, hM2, ← mod2Map_submatrix, ← mod2Map_diagJoin, diagJoin_block010_repeatBlock2]
    obtain ⟨H, M₁, hH_symm, hH2, hM₁_symm, hM₁_mod2, hcong₀⟩ :=
      split_hyperbolic_block_mod4 hM₀_symm hM₀_mod2
    obtain ⟨r, s, W, hrs, hW_symm, hW2, hcong₁⟩ := ih hM₁_symm hM₁_mod2
    rcases normalize_hyperbolic_block_mod4 hH_symm hH2 with hH_norm | hH_norm
    · refine ⟨r + 1, s, W, by omega, hW_symm, hW2, ?_⟩
      let eSum : Fin 2 ⊕ ((Fin (2 * r) ⊕ Fin (2 * s)) ⊕ Fin l) ≃
          ((Fin (2 * r) ⊕ Fin 2) ⊕ Fin (2 * s)) ⊕ Fin l :=
        (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
          ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)))
          (Equiv.refl _))
      let eL : Fin (2 + ((2 * r + 2 * s) + l)) ≃
          Fin 2 ⊕ ((Fin (2 * r) ⊕ Fin (2 * s)) ⊕ Fin l) :=
        finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
          (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))))
      let eR : ((Fin (2 * r) ⊕ Fin 2) ⊕ Fin (2 * s)) ⊕ Fin l ≃
          Fin (((2 * r + 2) + 2 * s) + l) :=
        (Equiv.sumCongr ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
          (Equiv.refl _)).trans finSumFinEquiv
      have hreord := isMod4Congruent_submatrix_of_equiv
        (M₁ := diagJoin block212Int
          (diagJoin (diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int)) W))
        (M₂ := diagJoin (diagJoin (diagJoin (repeatBlock2 r block212Int) block212Int)
          (repeatBlock2 s block010Int)) W)
        (by omega : 2 + (2 * k + l) = 2 + ((2 * r + 2 * s) + l))
        (by omega : 2 + (2 * k + l) = ((2 * r + 2) + 2 * s) + l)
        (eL.trans (eSum.trans eR)) (by
          ext i j
          rcases eL.symm.surjective i with ⟨si, rfl⟩
          rcases eL.symm.surjective j with ⟨sj, rfl⟩
          rcases si with x₁ | ((y₁ | z₁) | w₁) <;> rcases sj with x₂ | ((y₂ | z₂) | w₂) <;>
            simp [eL, eR, eSum, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])
      have hc2 := hcong₀.trans
        ((isMod4Congruent_diagJoin_submatrix (by omega) hH_norm hcong₁).trans hreord)
      refine isMod4Congruent_submatrix_equiv (finCongr hk_eq) ?_
      rw [submatrix_finCongr_trans]
      exact hc2
    · refine ⟨r, s + 1, W, by omega, hW_symm, hW2, ?_⟩
      let eSum : Fin 2 ⊕ ((Fin (2 * r) ⊕ Fin (2 * s)) ⊕ Fin l) ≃
          (Fin (2 * r) ⊕ (Fin (2 * s) ⊕ Fin 2)) ⊕ Fin l :=
        (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
          ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)) (Equiv.refl _))
      let eL : Fin (2 + ((2 * r + 2 * s) + l)) ≃
          Fin 2 ⊕ ((Fin (2 * r) ⊕ Fin (2 * s)) ⊕ Fin l) :=
        finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
          (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))))
      let eR : (Fin (2 * r) ⊕ (Fin (2 * s) ⊕ Fin 2)) ⊕ Fin l ≃
          Fin ((2 * r + (2 * s + 2)) + l) :=
        (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
          (Equiv.refl _)).trans finSumFinEquiv
      have hreord := isMod4Congruent_submatrix_of_equiv
        (M₁ := diagJoin block010Int
          (diagJoin (diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int)) W))
        (M₂ := diagJoin (diagJoin (repeatBlock2 r block212Int)
          (diagJoin (repeatBlock2 s block010Int) block010Int)) W)
        (by omega : 2 + (2 * k + l) = 2 + ((2 * r + 2 * s) + l))
        (by omega : 2 + (2 * k + l) = (2 * r + (2 * s + 2)) + l)
        (eL.trans (eSum.trans eR)) (by
          ext i j
          rcases eL.symm.surjective i with ⟨si, rfl⟩
          rcases eL.symm.surjective j with ⟨sj, rfl⟩
          rcases si with x₁ | ((y₁ | z₁) | w₁) <;> rcases sj with x₂ | ((y₂ | z₂) | w₂) <;>
            simp [eL, eR, eSum, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])
      have hc2 := hcong₀.trans
        ((isMod4Congruent_diagJoin_submatrix (by omega) hH_norm hcong₁).trans hreord)
      refine isMod4Congruent_submatrix_equiv (finCongr hk_eq) ?_
      rw [submatrix_finCongr_trans]
      exact hc2

/-! ### 5. Isolating Diagonal `2`-Blocks from Even-Entry Symmetric Matrices -/

private lemma isolate_diag_two_blocks (l : ℕ) :
    ∀ {W : Matrix (Fin l) (Fin l) ℤ},
      W.IsSymm → mod2Map W = 0 →
      ∃ (p d : ℕ) (Z : Matrix (Fin d) (Fin d) ℤ) (h : p + d = l),
        Z.IsSymm ∧
        (∀ i : Fin d, (Z i i : ZMod 4) = 0) ∧
        (∀ i j : Fin d, i ≠ j → (Z i j : ZMod 4) = 0 ∨ (Z i j : ZMod 4) = 2) ∧
        IsMod4Congruent W
          ((diagJoin (repeatBlock1 p 2) Z).submatrix (finCongr h.symm) (finCongr h.symm)) := by
  induction l with
  | zero =>
    intro W hSymm _
    refine ⟨0, 0, W, rfl, hSymm, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    exact IsMod4Congruent.of_mod4Map_eq (by ext i; exact i.elim0)
  | succ m ih =>
    intro W hSymm hW2
    by_cases hAllZero : ∀ i : Fin (m + 1), (W i i : ZMod 4) = 0
    · refine ⟨0, m + 1, W, Nat.zero_add (m + 1), hSymm, hAllZero, fun i j _ ↦ ?_, ?_⟩
      · have hij : (W i j : ZMod 2) = 0 := by
          simpa using congr_fun (congr_fun hW2 i) j
        exact zmod4_eq_zero_or_two_of_zmod2_eq_zero hij
      · refine IsMod4Congruent.of_mod4Map_eq ?_
        ext i j
        have hi : finCongr (Nat.zero_add (m + 1)).symm i = Fin.natAdd 0 i := by ext; simp
        have hj : finCongr (Nat.zero_add (m + 1)).symm j = Fin.natAdd 0 j := by ext; simp
        rw [mod4Map_submatrix, submatrix_apply, hi, hj, mod4Map_diagJoin,
          diagJoin_apply_natAdd_natAdd]
    · push Not at hAllZero
      obtain ⟨i₀, hi₀⟩ := hAllZero
      have hi₀_2 : (W i₀ i₀ : ZMod 4) = 2 := by
        have h2 : (W i₀ i₀ : ZMod 2) = 0 := by
          simpa using congr_fun (congr_fun hW2 i₀) i₀
        rcases zmod4_eq_zero_or_two_of_zmod2_eq_zero h2 with h0 | h2'
        · exact absurd h0 hi₀
        · exact h2'
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let W₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := W.submatrix σ σ
      have hcong_perm : IsMod4Congruent W W₁ := isMod4Congruent_submatrix_perm W σ
      have hW₁_symm : W₁.IsSymm := hSymm.submatrix σ
      have hW₁_mod2 : mod2Map W₁ = 0 := by rw [mod2Map_submatrix, hW2]; rfl
      have hW₁_00 : (W₁ 0 0 : ZMod 4) = 2 := by simpa [W₁, σ] using hi₀_2
      let h1m : 1 + m = m + 1 := Nat.add_comm 1 m
      let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr h1m)
      let A₀ : Matrix (Fin 1) (Fin 1) ℤ := W₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
      let r : Matrix (Fin 1) (Fin m) ℤ := W₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
      let B : Matrix (Fin m) (Fin m) ℤ := W₁.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
      have hW₁_blocks : W₁.submatrix e e = Matrix.fromBlocks A₀ r rᵀ B := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => rfl
          | inr b => rfl
        | inr a =>
          cases y with
          | inl b => exact hW₁_symm.apply (e (.inl b)) (e (.inr a))
          | inr b => rfl
      have hA₀_00 : (A₀ 0 0 : ZMod 4) = 2 := by
        have he0 : e (.inl 0) = 0 := by ext; simp [e, finSumFinEquiv_apply_left]
        simpa [A₀, he0] using hW₁_00
      have hr2 : mod2Map r = 0 := by
        ext a b
        have hab := congr_fun (congr_fun hW₁_mod2 (e (.inl a))) (e (.inr b))
        simpa [r] using hab
      let r' : Matrix (Fin 1) (Fin m) ℤ := r.map (· / 2)
      have hr_eq : r = (2 : ℤ) • r' := eq_two_smul_div_of_mod2Map_eq_zero hr2
      let U' : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℤ := Matrix.fromBlocks 1 r' 0 1
      have hU'_det : U'.det = 1 := by simp [U', Matrix.det_fromBlocks_zero₂₁]
      let W₂ : Matrix (Fin m) (Fin m) ℤ := (r'ᵀ * A₀ + rᵀ) * r' + (r'ᵀ * r + B)
      have hW₂_symm : W₂.IsSymm := by
        have hM_symm : (U'ᵀ * (W₁.submatrix e e) * U').IsSymm := by
          have hs : (W₁.submatrix e e).IsSymm := hW₁_symm.submatrix e
          simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hs.eq]
        ext i j
        have hij := congr_fun (congr_fun hM_symm (.inr i)) (.inr j)
        simpa [U', hW₁_blocks, W₂, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] using
          hij
      have hW₂_mod2 : mod2Map W₂ = 0 := by
        have hA₀_mod2 : mod2Map A₀ = 0 := by
          ext a b
          have hab := congr_fun (congr_fun hW₁_mod2 (e (.inl a))) (e (.inl b))
          simpa [A₀] using hab
        have hB_mod2 : mod2Map B = 0 := by
          ext a b
          have hab := congr_fun (congr_fun hW₁_mod2 (e (.inr a))) (e (.inr b))
          simpa [B] using hab
        simp [W₂, hA₀_mod2, hr2, hB_mod2]
      have hAr_zero : mod4Map (A₀ * r' + r) = 0 := by
        ext a j
        rw [Subsingleton.elim a 0]
        rw [mod4Map_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, hr_eq,
          Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, hA₀_00]
        have hcalc : (2 : ZMod 4) * (r' 0 j : ZMod 4) + ((2 : ℤ) : ZMod 4) * (r' 0 j : ZMod 4) =
            ((2 + 2 : ZMod 4)) * (r' 0 j : ZMod 4) := by ring
        have h22 : (2 + 2 : ZMod 4) = 0 := by decide
        rw [hcalc, h22, zero_mul, Matrix.zero_apply]
      have hA₀_mod4 : mod4Map A₀ = mod4Map (repeatBlock1 1 2) := by
        ext a b
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
        simpa using hA₀_00
      have hcong_step : IsMod4Congruent W₁
          ((diagJoin (repeatBlock1 1 2) W₂).submatrix (finCongr h1m.symm) (finCongr h1m.symm)) := by
        refine isMod4Congruent_of_equiv e (Or.inl hU'_det) ?_
        have hprod : U'ᵀ * (W₁.submatrix e e) * U' =
            Matrix.fromBlocks A₀ (A₀ * r' + r) (r'ᵀ * A₀ + rᵀ) W₂ := by
          simp [U', hW₁_blocks, W₂, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
        have hcancel : ∀ x : Fin 1 ⊕ Fin m, finCongr h1m.symm (e x) = finSumFinEquiv x :=
          fun x ↦ by ext; simp [e]
        have hrhs : ((diagJoin (repeatBlock1 1 2) W₂).submatrix
            (finCongr h1m.symm) (finCongr h1m.symm)).submatrix e e =
            Matrix.fromBlocks (repeatBlock1 1 2) 0 0 W₂ := by
          ext x y
          simp [diagJoin_def, hcancel]
        have htr_zero : mod4Map (r'ᵀ * A₀ + rᵀ) = 0 := by
          have hA₀_symm : A₀ᵀ = A₀ := (hW₁_symm.submatrix (e ∘ Sum.inl)).eq
          have ht : (A₀ * r' + r)ᵀ = r'ᵀ * A₀ + rᵀ := by
            rw [Matrix.transpose_add, Matrix.transpose_mul, hA₀_symm]
          rw [← ht, mod4Map_transpose, hAr_zero, transpose_zero]
        rw [hprod, hrhs]
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => exact congr_fun (congr_fun hA₀_mod4 a) b
          | inr b => exact congr_fun (congr_fun hAr_zero a) b
        | inr a =>
          cases y with
          | inl b => exact congr_fun (congr_fun htr_zero a) b
          | inr b => rfl
      obtain ⟨p', d, Z, hp'd, hZ_symm, hZ_diag, hZ_off, hcong_ih⟩ := ih hW₂_symm hW₂_mod2
      refine ⟨1 + p', d, Z, by omega, hZ_symm, hZ_diag, hZ_off, ?_⟩
      have hc1 := hcong_step.trans
        (isMod4Congruent_diagJoin_right_submatrix (repeatBlock1 1 2) h1m.symm hp'd.symm hcong_ih)
      have hassoc : (diagJoin (repeatBlock1 1 2) (diagJoin (repeatBlock1 p' 2) Z)).submatrix
          (finCongr (Nat.add_assoc 1 p' d)) (finCongr (Nat.add_assoc 1 p' d)) =
          diagJoin (repeatBlock1 (1 + p') 2) Z := by
        rw [← diagJoin_assoc, diagJoin_repeatBlock1]
      refine hcong_perm.trans (hc1.trans (IsMod4Congruent.of_mod4Map_eq ?_))
      rw [← hassoc, submatrix_finCongr_trans]

/-! ### 6. Main Normal Form Theorems -/

/-- Every even-diagonal symmetric `n × n` integer matrix `A` is congruent via a unimodular integer
matrix `P` (`det P = 1 ∨ det P = -1`) modulo `4` to a block-diagonal matrix built from `r` copies
of `[[2, 1], [1, 2]]`, `s` copies of `[[0, 1], [1, 0]]`, `p` copies of `[2]`, and a symmetric
`d × d` integer matrix `Z` whose diagonal entries are `0` modulo `4` and whose off-diagonal entries
are `0` or `2` modulo `4`. -/
theorem exists_congr_mod4_weak_normalForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    ∃ (r s p d : ℕ) (Z : Matrix (Fin d) (Fin d) ℤ)
      (h : 2 * r + 2 * s + p + d = n) (P : Matrix (Fin n) (Fin n) ℤ),
      (P.det = 1 ∨ P.det = -1) ∧
      Z.IsSymm ∧
      (∀ i : Fin d, (Z i i : ZMod 4) = 0) ∧
      (∀ i j : Fin d, i ≠ j → (Z i j : ZMod 4) = 0 ∨ (Z i j : ZMod 4) = 2) ∧
      mod4Map (Pᵀ * A * P) =
        (mod4Map
          (diagJoin
            (diagJoin
              (diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int))
              (repeatBlock1 p 2))
            Z)).submatrix (finCongr h.symm) (finCongr h.symm) := by
  have hA2_symm : (mod2Map A).IsSymm := by
    rw [Matrix.IsSymm, ← mod2Map_transpose, hA.isSymm.eq]
  have hA2_diag : ∀ i : Fin n, mod2Map A i i = 0 := fun i ↦
    zmod2_eq_zero_of_even (hA.even_diag i)
  obtain ⟨k, l, hkl, S₀, hS₀_det, _, _, hS₀_eq⟩ :=
    Matrix.exists_det_eq_one_transpose_mul_self_eq_altNormalForm_zmod2 hA2_symm hA2_diag
  obtain ⟨S, hS_det, hS_mod2⟩ :=
    exists_det_eq_one_mod2Map_eq (hS₀_det ▸ isUnit_one)
  let A₁ : Matrix (Fin (2 * k + l)) (Fin (2 * k + l)) ℤ :=
    (Sᵀ * A * S).submatrix (finCongr hkl) (finCongr hkl)
  have hA₁_symm : IsEvenDiagSymm A₁ := (hA.congr S).submatrix (finCongr hkl)
  have hA₁_mod2 : mod2Map A₁ =
      mod2Map (diagJoin (repeatBlock2 k block010Int) (repeatBlock1 l 0)) := by
    have h1 : mod2Map (Sᵀ * A * S) =
        (Matrix.altNormalForm (ZMod 2) k l).submatrix (finCongr hkl.symm) (finCongr hkl.symm) := by
      simpa [hS_mod2] using hS₀_eq
    change mod2Map ((Sᵀ * A * S).submatrix (finCongr hkl) (finCongr hkl)) = _
    rw [mod2Map_submatrix, h1, submatrix_finCongr_trans, submatrix_finCongr_self,
      altNormalForm_zmod2_eq_mod2Map]
  obtain ⟨r, s, W, hrs, hW_symm, hW2, hcong_hyp⟩ :=
    split_all_hyperbolic_blocks k l hA₁_symm hA₁_mod2
  obtain ⟨p, d, Z, hpd, hZ_symm, hZ_diag, hZ_off, hcong_W⟩ :=
    isolate_diag_two_blocks l hW_symm.isSymm hW2
  have hdim : 2 * r + 2 * s + p + d = n := by omega
  have hcong_S : IsMod4Congruent A (A₁.submatrix (finCongr hkl.symm) (finCongr hkl.symm)) := by
    refine ⟨S, Or.inl hS_det, ?_⟩
    change mod4Map (Sᵀ * A * S) =
      mod4Map (((Sᵀ * A * S).submatrix (finCongr hkl) (finCongr hkl)).submatrix
        (finCongr hkl.symm) (finCongr hkl.symm))
    rw [submatrix_finCongr_trans, submatrix_finCongr_self]
  let RS : Matrix (Fin (2 * r + 2 * s)) (Fin (2 * r + 2 * s)) ℤ :=
    diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int)
  have hc_A₁ : IsMod4Congruent A₁
      ((diagJoin (diagJoin RS (repeatBlock1 p 2)) Z).submatrix
        (finCongr (by omega : 2 * k + l = (2 * r + 2 * s + p) + d))
        (finCongr (by omega : 2 * k + l = (2 * r + 2 * s + p) + d))) := by
    have hcW := hcong_hyp.trans
      (isMod4Congruent_diagJoin_right_submatrix RS (by omega) hpd.symm hcong_W)
    have hassoc : (diagJoin RS (diagJoin (repeatBlock1 p 2) Z)).submatrix
        (finCongr (Nat.add_assoc (2 * r + 2 * s) p d))
        (finCongr (Nat.add_assoc (2 * r + 2 * s) p d)) =
        diagJoin (diagJoin RS (repeatBlock1 p 2)) Z := by
      rw [← diagJoin_assoc]
    refine hcW.trans (IsMod4Congruent.of_mod4Map_eq ?_)
    rw [← hassoc, submatrix_finCongr_trans]
  have hcong_total : IsMod4Congruent A
      ((diagJoin (diagJoin RS (repeatBlock1 p 2)) Z).submatrix
        (finCongr hdim.symm) (finCongr hdim.symm)) := by
    refine hcong_S.trans ?_
    refine isMod4Congruent_submatrix_equiv (finCongr hkl) ?_
    rw [submatrix_finCongr_trans, submatrix_finCongr_self, submatrix_finCongr_trans]
    exact hc_A₁
  obtain ⟨P, hP_det, hP_eq⟩ := hcong_total
  exact ⟨r, s, p, d, Z, hdim, P, hP_det, hZ_symm, hZ_diag, hZ_off,
    by simpa [RS, mod4Map_submatrix] using hP_eq⟩

private lemma two_smul_block010Int : (2 : ℤ) • block010Int = block020Int := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma two_smul_diagJoin_block010 (t m : ℕ) :
    (2 : ℤ) • diagJoin (repeatBlock2 t block010Int) (repeatBlock1 m 0) =
      diagJoin (repeatBlock2 t block020Int) (repeatBlock1 m 0) := by
  have hmap : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ), (2 : ℤ) • M = M.map (2 * ·) := fun M ↦ by
    ext i j; simp
  rw [hmap, map_diagJoin _ _ (2 * ·) (mul_zero 2), map_repeatBlock2 _ _ (2 * ·) (mul_zero 2),
    map_repeatBlock1 _ _ (2 * ·) (mul_zero 2), mul_zero, ← hmap block010Int, two_smul_block010Int]

/-- Every symmetric `d × d` integer matrix `Z` whose diagonal entries are `0` modulo `4` and whose
off-diagonal entries are `0` or `2` modulo `4` is congruent via a unimodular integer matrix `P`
(`det P = 1 ∨ det P = -1`) modulo `4` to a block-diagonal matrix of `t` copies of
`[[0, 2], [2, 0]]` and `m` copies of `[0]`. -/
theorem exists_congr_mod4_evenOffDiag_zeroDiag {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℤ}
    (hSymm : Z.IsSymm) (hDiag : ∀ i : Fin d, (Z i i : ZMod 4) = 0)
    (hOff : ∀ i j : Fin d, i ≠ j → (Z i j : ZMod 4) = 0 ∨ (Z i j : ZMod 4) = 2) :
    ∃ (t m : ℕ) (h : 2 * t + m = d) (P : Matrix (Fin d) (Fin d) ℤ),
      (P.det = 1 ∨ P.det = -1) ∧
      mod4Map (Pᵀ * Z * P) =
        (mod4Map (diagJoin (repeatBlock2 t block020Int) (repeatBlock1 m 0))).submatrix
          (finCongr h.symm) (finCongr h.symm) := by
  let Z' : Matrix (Fin d) (Fin d) ℤ := Z.map (· / 2)
  have hZ_eq : Z = (2 : ℤ) • Z' := by
    ext i j
    have hij : (Z i j : ZMod 4) = 0 ∨ (Z i j : ZMod 4) = 2 := by
      by_cases h : i = j
      · subst h; exact Or.inl (hDiag i)
      · exact hOff i j h
    have hdvd : 2 ∣ Z i j := two_dvd_of_zmod4_eq_zero_or_two hij
    simp only [Z', Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    omega
  have hZ'_symm : (mod2Map Z').IsSymm := by
    ext i j
    simp [Z', hSymm.apply i j]
  have hZ'_diag : ∀ i : Fin d, mod2Map Z' i i = 0 := fun i ↦ by
    have h4 : 4 ∣ Z i i := (ZMod.intCast_zmod_eq_zero_iff_dvd (Z i i) 4).mp (hDiag i)
    have h2 : 2 ∣ Z i i / 2 := by omega
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Z i i / 2) 2).mpr h2
  obtain ⟨t, m, htm, S₀, hS₀_det, _, _, hS₀_eq⟩ :=
    Matrix.exists_det_eq_one_transpose_mul_self_eq_altNormalForm_zmod2 hZ'_symm hZ'_diag
  obtain ⟨P, hP_det, hP_mod2⟩ :=
    exists_det_eq_one_mod2Map_eq (hS₀_det ▸ isUnit_one)
  have hmod2 : mod2Map (Pᵀ * Z' * P) =
      mod2Map ((diagJoin (repeatBlock2 t block010Int) (repeatBlock1 m 0)).submatrix
        (finCongr htm.symm) (finCongr htm.symm)) := by
    rw [mod2Map_mul, mod2Map_mul, mod2Map_transpose, hP_mod2, hS₀_eq,
      altNormalForm_zmod2_eq_mod2Map, mod2Map_submatrix]
  have hmod4 := mod4Map_two_smul_eq_of_mod2Map_eq hmod2
  have hlhs : Pᵀ * Z * P = (2 : ℤ) • (Pᵀ * Z' * P) := by
    rw [hZ_eq, Matrix.mul_smul, Matrix.smul_mul]
  have hrhs : (2 : ℤ) • ((diagJoin (repeatBlock2 t block010Int) (repeatBlock1 m 0)).submatrix
      (finCongr htm.symm) (finCongr htm.symm)) =
      (diagJoin (repeatBlock2 t block020Int) (repeatBlock1 m 0)).submatrix
        (finCongr htm.symm) (finCongr htm.symm) := by
    change ((2 : ℤ) • diagJoin (repeatBlock2 t block010Int) (repeatBlock1 m 0)).submatrix
      (finCongr htm.symm) (finCongr htm.symm) = _
    rw [two_smul_diagJoin_block010]
  refine ⟨t, m, htm, P, Or.inl hP_det, ?_⟩
  rw [hlhs, hmod4, hrhs, mod4Map_submatrix]

/-- Every even-diagonal symmetric `n × n` integer matrix admits a modulo-`4` normal form
`(r, s, t, p, m)`. -/
theorem exists_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    ∃ r s t p m : ℕ, HasNormalFormMod4 A r s t p m := by
  obtain ⟨r, s, p, d, Z, h₁, P₁, hP₁, hZ_symm, hZ_diag, hZ_off, hcong₁⟩ :=
    exists_congr_mod4_weak_normalForm hA
  obtain ⟨t, m, h₂, P₂, hP₂, hcong₂⟩ :=
    exists_congr_mod4_evenOffDiag_zeroDiag hZ_symm hZ_diag hZ_off
  have hn : 2 * r + 2 * s + 2 * t + p + m = n := by omega
  refine ⟨r, s, t, p, m, hasNormalFormMod4_iff_isMod4Congruent.mpr ⟨hn, ?_⟩⟩
  let RS : Matrix (Fin (2 * r + 2 * s)) (Fin (2 * r + 2 * s)) ℤ :=
    diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int)
  let R2 : Matrix (Fin p) (Fin p) ℤ := repeatBlock1 p 2
  let T2 : Matrix (Fin (2 * t)) (Fin (2 * t)) ℤ := repeatBlock2 t block020Int
  let M0 : Matrix (Fin m) (Fin m) ℤ := repeatBlock1 m 0
  have hcA : IsMod4Congruent A
      ((diagJoin (diagJoin RS R2) Z).submatrix (finCongr h₁.symm) (finCongr h₁.symm)) :=
    ⟨P₁, hP₁, by simpa [RS, R2, mod4Map_submatrix] using hcong₁⟩
  have hcZ : IsMod4Congruent Z
      ((diagJoin T2 M0).submatrix (finCongr h₂.symm) (finCongr h₂.symm)) :=
    ⟨P₂, hP₂, by simpa [T2, M0, mod4Map_submatrix] using hcong₂⟩
  have hcAZ := hcA.trans
    (isMod4Congruent_diagJoin_right_submatrix (diagJoin RS R2) h₁.symm h₂.symm hcZ)
  let eSum : (Fin (2 * r + 2 * s) ⊕ Fin p) ⊕ (Fin (2 * t) ⊕ Fin m) ≃
      ((Fin (2 * r + 2 * s) ⊕ Fin (2 * t)) ⊕ Fin p) ⊕ Fin m :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))
      (Equiv.refl _))
  let eL : Fin ((2 * r + 2 * s + p) + (2 * t + m)) ≃
      (Fin (2 * r + 2 * s) ⊕ Fin p) ⊕ (Fin (2 * t) ⊕ Fin m) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
  let eR : ((Fin (2 * r + 2 * s) ⊕ Fin (2 * t)) ⊕ Fin p) ⊕ Fin m ≃
      Fin (2 * r + 2 * s + 2 * t + p + m) :=
    (Equiv.sumCongr ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
      (Equiv.refl _)).trans finSumFinEquiv
  exact hcAZ.trans (isMod4Congruent_submatrix_of_equiv
    (by omega : n = (2 * r + 2 * s + p) + (2 * t + m)) hn.symm
    (eL.trans (eSum.trans eR)) (by
      rw [mod4NormalFormInt_def]
      ext i j
      rcases eL.symm.surjective i with ⟨si, rfl⟩
      rcases eL.symm.surjective j with ⟨sj, rfl⟩
      rcases si with (x₁ | y₁) | (z₁ | w₁) <;>
        rcases sj with (x₂ | y₂) | (z₂ | w₂) <;>
        simp [RS, R2, T2, M0, eL, eR, eSum, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]))

/-- Unpacked modulo-`4` classification theorem: every even-diagonal symmetric `n × n` integer
matrix `A` is congruent via a unimodular `n × n` integer matrix `P` (`det P = 1 ∨ det P = -1`)
modulo `4` to `mod4NormalForm r s t p m` for some non-negative integers `r, s, t, p, m` satisfying
`2 * r + 2 * s + 2 * t + p + m = n`. -/
theorem exists_unimodular_congr_mod4NormalForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    ∃ (r s t p m : ℕ) (h : 2 * r + 2 * s + 2 * t + p + m = n)
      (P : Matrix (Fin n) (Fin n) ℤ),
      (P.det = 1 ∨ P.det = -1) ∧
      mod4Map (Pᵀ * A * P) =
        (mod4NormalForm r s t p m).submatrix (finCongr h.symm) (finCongr h.symm) := by
  obtain ⟨r, s, t, p, m, P, hP, h, hmap⟩ := exists_hasNormalFormMod4 hA
  exact ⟨r, s, t, p, m, h, P, hP, hmap⟩

end Papers.arxiv_2403_10626
