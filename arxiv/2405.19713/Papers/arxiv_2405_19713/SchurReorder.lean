module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
public import PaperLib.Analysis.Matrix.SchurTriangular

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Unitary Schur Decomposition, Block Partitions, and Eigenvalue Clustering

Formalization of the Schur decomposition, block upper-triangular partition, unitary eigenvalue
reordering, and `δ`-clustering Conditions `(i)–(ii)` of Section 7.2 (`arXiv.tex:1311–1325, 1340`)
of Rongbiao Wang, JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series*
(`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under standard Lean axioms.

## Main declarations

* **Schur decomposition and block structure**: `exists_schur_decomposition`, `blockEntry`,
  `blockEntry_apply`, `IsBlockUpperTriangular`, `isBlockUpperTriangular_iff`,
  `isBlockUpperTriangular_of_isUpperTriangular`.
* **Unitary eigenvalue reordering**: `exists_unitary_isUpperTriangular_diag_perm`,
  `exists_schur_reordered_monotone`.
* **Eigenvalue `δ`-clustering (Conditions (i)–(ii))**: `exists_schur_clustered_partition`,
  `exists_schur_clustered_partition_of_nodup`.

## Source correspondence

Corresponds to Section 7.2 (`arXiv.tex:1311–1325`, Algorithm 6 lines 3–6 at `arXiv.tex:1339–1342`)
of `arXiv.tex`.
-/

public section

namespace Papers.arxiv_2405_19713

open Matrix
open scoped Matrix.Norms.L2Operator

section SchurReorder

/-- Schur unitary triangularization of any complex matrix: `X = Q R Q^*` with `Q` unitary and
`R` upper triangular (`arXiv.tex:1303`). -/
theorem exists_schur_decomposition {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin d) ℂ, ∃ R : Matrix (Fin d) (Fin d) ℂ,
      R.IsUpperTriangular ∧ X = Q * R * Qᴴ := by
  obtain ⟨Q, hQ, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular X
  refine ⟨Q, hQ, star Q * X * Q, htri, ?_⟩
  have hQ1 : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  calc
    X = (Q * Qᴴ) * X * (Q * Qᴴ) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (star Q * X * Q) * Qᴴ := by
        simp only [star_eq_conjTranspose, Matrix.mul_assoc]

/-- The `(i, j)` block entry of `M` with respect to block sizes `s : Fin r → ℕ` summing to `d`. -/
def blockEntry {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin r) : Matrix (Fin (s i)) (Fin (s j)) ℂ :=
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  M.submatrix (fun a ↦ e ⟨i, a⟩) (fun b ↦ e ⟨j, b⟩)

theorem blockEntry_apply {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin r) (a : Fin (s i)) (b : Fin (s j)) :
    blockEntry s hsum M i j a b =
      M ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, a⟩)
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨j, b⟩) := by rfl

/-- Block upper-triangularity with respect to block sizes `s : Fin r → ℕ` summing to `d`. -/
def IsBlockUpperTriangular {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin r, j < i → blockEntry s hsum M i j = 0

theorem isBlockUpperTriangular_iff {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    IsBlockUpperTriangular s hsum M ↔ ∀ i j : Fin r, j < i → blockEntry s hsum M i j = 0 :=
  Iff.rfl

private lemma finSigmaFinEquiv_lt_of_fst_lt {r : ℕ} {s : Fin r → ℕ}
    {i j : Fin r} (hji : j < i) (a : Fin (s i)) (b : Fin (s j)) :
    (finSigmaFinEquiv ⟨j, b⟩ : ℕ) < (finSigmaFinEquiv ⟨i, a⟩ : ℕ) := by
  simp only [finSigmaFinEquiv_apply]
  have hjle : (j : ℕ) + 1 ≤ (i : ℕ) := hji
  have hjlt : (j : ℕ) + 1 ≤ r := Nat.le_trans hjle i.isLt.le
  have h1 : ∑ k : Fin j, s (Fin.castLE j.2.le k) + (b : ℕ) <
      ∑ k : Fin j, s (Fin.castLE j.2.le k) + s j := Nat.add_lt_add_left b.isLt _
  have hsplit : ∑ k : Fin (j + 1), s (Fin.castLE hjlt k) =
      ∑ k : Fin j, s (Fin.castLE j.2.le k) + s j := by
    rw [Fin.sum_univ_castSucc]
    congr 1
  have hle : ∑ k : Fin (j + 1), s (Fin.castLE hjlt k) ≤
      ∑ k : Fin i, s (Fin.castLE i.2.le k) := by
    let f : Fin (j + 1) ↪ Fin i :=
      ⟨Fin.castLE hjle, fun x y hxy ↦ Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    have hmap : ∑ k : Fin (j + 1), s (Fin.castLE hjlt k) =
        ∑ k ∈ Finset.univ.map f, s (Fin.castLE i.2.le k) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  omega

/-- Every upper-triangular matrix is block upper-triangular for any contiguous block partition. -/
theorem isBlockUpperTriangular_of_isUpperTriangular {d r : ℕ} (s : Fin r → ℕ)
    (hsum : ∑ i, s i = d) {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsUpperTriangular) :
    IsBlockUpperTriangular s hsum M := by
  intro i j hji
  ext a b
  rw [blockEntry_apply, Matrix.zero_apply]
  apply hM
  change ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨j, b⟩ : Fin d) <
    (finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, a⟩
  rw [Fin.lt_def]
  simpa using finSigmaFinEquiv_lt_of_fst_lt hji a b

private lemma sum_fin_split_pair {d : ℕ} {α : Type*} [AddCommMonoid α]
    (k₀ k₁ : Fin d) (hne : k₀ ≠ k₁) (f : Fin d → α) :
    ∑ l : Fin d, f l =
      f k₀ + f k₁ + ∑ l ∈ (Finset.univ.erase k₀).erase k₁, f l := by
  have hk₁ : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀),
    ← Finset.add_sum_erase (Finset.univ.erase k₀) f hk₁, add_assoc]

private lemma swap_adjacent_diag_unitary {d : ℕ} (R : Matrix (Fin d) (Fin d) ℂ)
    (hR : R.IsUpperTriangular) (k : ℕ) (hk : k + 1 < d) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      (star U * R * U).IsUpperTriangular ∧
      ∀ i : Fin d, (star U * R * U) i i =
        R (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ i)
          (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ i) := by
  let k₀ : Fin d := ⟨k, by omega⟩
  let k₁ : Fin d := ⟨k + 1, hk⟩
  have hk01 : k₀ ≠ k₁ := fun h ↦ by
    have : k = k + 1 := congrArg Fin.val h
    omega
  have hk01_lt : k₀ < k₁ := by
    rw [Fin.lt_def]
    dsimp only [k₀, k₁]
    omega
  let a : ℂ := R k₀ k₀
  let b : ℂ := R k₁ k₁
  let c : ℂ := R k₀ k₁
  by_cases hab : a = b
  · refine ⟨1, Submonoid.one_mem _, ?_, ?_⟩
    · simpa using hR
    · intro i
      simp only [star_one, Matrix.one_mul, Matrix.mul_one]
      change R i i = R (Equiv.swap k₀ k₁ i) (Equiv.swap k₀ k₁ i)
      by_cases hi0 : i = k₀
      · subst hi0
        rw [Equiv.swap_apply_left]
        exact hab
      · by_cases hi1 : i = k₁
        · subst hi1
          rw [Equiv.swap_apply_right]
          exact hab.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · let x : ℂ := b - a
    have hx : x ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let rSq : ℝ := Complex.normSq x + Complex.normSq c
    have hrSq : 0 < rSq :=
      add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hx) (Complex.normSq_nonneg c)
    let r : ℝ := Real.sqrt rSq
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hrSq
    have hr_ne : r ≠ 0 := hr_pos.ne'
    let rc : ℂ := (r : ℂ)
    have hrc_ne : rc ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have hrc_star : star rc = rc := Complex.conj_ofReal r
    have hrc_sq : rc ^ 2 = (rSq : ℂ) := by
      dsimp only [rc, r]
      rw [← Complex.ofReal_pow, Real.sq_sqrt hrSq.le]
    have hnormSq_x : x * star x = (Complex.normSq x : ℂ) := Complex.mul_conj x
    have hnormSq_c : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    let w00 : ℂ := c / rc
    let w10 : ℂ := x / rc
    let w01 : ℂ := -(star x) / rc
    let w11 : ℂ := (star c) / rc
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun p q ↦
        if p = 0 then (if q = 0 then w00 else w01)
        else (if q = 0 then w10 else w11)
    have hw_00 : star w00 * w00 + star w10 * w10 = 1 := by
      dsimp only [w00, w10]
      rw [star_div₀, star_div₀, hrc_star]
      have hnum : star c * c + star x * x = rc ^ 2 := by
        dsimp only [rSq] at hrc_sq
        rw [mul_comm (star c) c, mul_comm (star x) x, hnormSq_c, hnormSq_x, hrc_sq,
          Complex.ofReal_add]
        ring
      calc
        star c / rc * (c / rc) + star x / rc * (x / rc)
            = (star c * c + star x * x) / rc ^ 2 := by ring
        _ = rc ^ 2 / rc ^ 2 := by rw [hnum]
        _ = 1 := div_self (pow_ne_zero 2 hrc_ne)
    have hw_01 : star w00 * w01 + star w10 * w11 = 0 := by
      dsimp only [w00, w01, w10, w11]
      rw [star_div₀, star_div₀, hrc_star]
      ring
    have hw_10 : star w01 * w00 + star w11 * w10 = 0 := by
      dsimp only [w00, w01, w10, w11]
      rw [star_div₀, star_div₀, star_neg, star_star, star_star, hrc_star]
      ring
    have hw_11 : star w01 * w01 + star w11 * w11 = 1 := by
      dsimp only [w01, w11]
      rw [star_div₀, star_div₀, star_neg, star_star, star_star, hrc_star]
      have hnum : (-x) * (-(star x)) + c * star c = rc ^ 2 := by
        dsimp only [rSq] at hrc_sq
        rw [neg_mul_neg, hnormSq_x, hnormSq_c, hrc_sq, Complex.ofReal_add]
      calc
        (-x) / rc * (-(star x) / rc) + c / rc * (star c / rc)
            = ((-x) * (-(star x)) + c * star c) / rc ^ 2 := by ring
        _ = rc ^ 2 / rc ^ 2 := by rw [hnum]
        _ = 1 := div_self (pow_ne_zero 2 hrc_ne)
    have hW_unitary : star W * W = 1 := by
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, W, Matrix.of_apply,
          Matrix.one_apply, ↓reduceIte, one_ne_zero]
      · exact hw_00
      · exact hw_01
      · exact hw_10
      · exact hw_11
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun p q ↦
        if p = 0 then (if q = 0 then a else c)
        else (if q = 0 then 0 else b)
    have hWMW_00 : (star W * M * W) 0 0 = b := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, W, M, Matrix.of_apply,
        ↓reduceIte, one_ne_zero]
      dsimp only [w00, w10]
      rw [star_div₀, star_div₀, hrc_star]
      have hac : a * c + c * x = b * c := by dsimp only [x]; ring
      have hnum : star c * (a * c + c * x) + star x * (0 * c + b * x) = b * rc ^ 2 := by
        dsimp only [rSq] at hrc_sq
        rw [hac, hrc_sq, Complex.ofReal_add]
        have h1 : star c * (b * c) = b * (c * star c) := by ring
        have h2 : star x * (b * x) = b * (x * star x) := by ring
        have h2' : star x * (0 * c + b * x) = b * (x * star x) := by
          rw [zero_mul, zero_add]; exact h2
        rw [h1, h2', hnormSq_c, hnormSq_x]
        ring
      have hfactor :
          (star c / rc * a + star x / rc * 0) * (c / rc) +
              (star c / rc * c + star x / rc * b) * (x / rc) =
            (star c * (a * c + c * x) + star x * (0 * c + b * x)) / rc ^ 2 := by ring
      rw [hfactor, hnum, mul_div_cancel_right₀ b (pow_ne_zero 2 hrc_ne)]
    have hWMW_10 : (star W * M * W) 1 0 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, W, M, Matrix.of_apply,
        ↓reduceIte, one_ne_zero]
      dsimp only [w00, w01, w10, w11]
      rw [star_div₀, star_div₀, star_neg, star_star, star_star, hrc_star]
      have hac : a * c + c * x = b * c := by dsimp only [x]; ring
      have hfactor :
          (-x / rc * a + c / rc * 0) * (c / rc) +
              (-x / rc * c + c / rc * b) * (x / rc) =
            (-x * (a * c + c * x) + c * (b * x)) / rc ^ 2 := by ring
      rw [hfactor, hac]
      ring
    have hWMW_11 : (star W * M * W) 1 1 = a := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, W, M, Matrix.of_apply,
        ↓reduceIte, one_ne_zero]
      dsimp only [w01, w11]
      rw [star_div₀, star_div₀, star_neg, star_star, star_star, hrc_star]
      have hba : b - x = a := by dsimp only [x]; ring
      have hnum : (-x) * (a * (-(star x)) + c * star c) +
          c * (0 * (-(star x)) + b * star c) = a * rc ^ 2 := by
        dsimp only [rSq] at hrc_sq
        have hstep : (-x) * (a * (-(star x)) + c * star c) +
            c * (0 * (-(star x)) + b * star c) =
            a * (x * star x) + (b - x) * (c * star c) := by ring
        rw [hstep, hba, hnormSq_x, hnormSq_c, hrc_sq, Complex.ofReal_add]
        ring
      have hfactor :
          (-x / rc * a + c / rc * 0) * (-star x / rc) +
              (-x / rc * c + c / rc * b) * (star c / rc) =
            ((-x) * (a * (-(star x)) + c * star c) +
                c * (0 * (-(star x)) + b * star c)) / rc ^ 2 := by ring
      rw [hfactor, hnum, mul_div_cancel_right₀ a (pow_ne_zero 2 hrc_ne)]
    let to2 : Fin d → Option (Fin 2) :=
      fun i ↦ if i = k₀ then some 0 else if i = k₁ then some 1 else none
    let U : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j ↦
        match to2 i, to2 j with
        | some p, some q => W p q
        | none, none => if i = j then 1 else 0
        | _, _ => 0
    have hto2_k0 : to2 k₀ = some 0 := by simp [to2]
    have hto2_k1 : to2 k₁ = some 1 := by simp [to2, hk01.symm]
    have hto2_none : ∀ l : Fin d, l ≠ k₀ → l ≠ k₁ → to2 l = none := by
      intro l hl0 hl1
      simp [to2, hl0, hl1]
    have hto2_eq0 : ∀ i : Fin d, to2 i = some 0 → i = k₀ := by
      intro i hi
      by_cases h0 : i = k₀
      · exact h0
      · by_cases h1 : i = k₁
        · simp [to2, h1, hk01.symm] at hi
        · simp [to2, h0, h1] at hi
    have hto2_eq1 : ∀ i : Fin d, to2 i = some 1 → i = k₁ := by
      intro i hi
      by_cases h0 : i = k₀
      · simp [to2, h0] at hi
      · by_cases h1 : i = k₁
        · exact h1
        · simp [to2, h0, h1] at hi
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      rw [Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
      have hrest : ∑ l ∈ (Finset.univ.erase k₀).erase k₁, (star U) i l * U l j =
          match to2 i, to2 j with
          | none, none => if i = j then 1 else 0
          | _, _ => 0 := by
        cases hti : to2 i with
        | some p =>
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hl1 : l ≠ k₁ := (Finset.mem_erase.mp hl).1
          have hl0 : l ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [Matrix.star_apply, U, hto2_none l hl0 hl1, hti]
        | none =>
          cases htj : to2 j with
          | some q =>
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hl1 : l ≠ k₁ := (Finset.mem_erase.mp hl).1
            have hl0 : l ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            simp [U, hto2_none l hl0 hl1, htj]
          | none =>
            have hi_ne0 : i ≠ k₀ := fun h ↦ by subst h; rw [hto2_k0] at hti; cases hti
            have hi_ne1 : i ≠ k₁ := fun h ↦ by subst h; rw [hto2_k1] at hti; cases hti
            have hi_mem : i ∈ (Finset.univ.erase k₀).erase k₁ :=
              Finset.mem_erase.mpr ⟨hi_ne1, Finset.mem_erase.mpr ⟨hi_ne0, Finset.mem_univ i⟩⟩
            rw [Finset.sum_eq_single i]
            · simp [Matrix.star_apply, U, hti, htj]
            · intro l hl hli
              have hl1 : l ≠ k₁ := (Finset.mem_erase.mp hl).1
              have hl0 : l ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp [Matrix.star_apply, U, hto2_none l hl0 hl1, hti, hli]
            · intro hnot; exact False.elim (hnot hi_mem)
      rw [hrest]
      cases hti : to2 i with
      | some p =>
        cases htj : to2 j with
        | some q =>
          have hpair : (star U) i k₀ * U k₀ j + (star U) i k₁ * U k₁ j = (star W * W) p q := by
            simp [Matrix.star_apply, U, hto2_k0, hto2_k1, hti, htj, Matrix.mul_apply,
              Fin.sum_univ_two]
          rw [hpair, hW_unitary, add_zero]
          fin_cases p <;> fin_cases q
          · have hi0 := hto2_eq0 i hti; have hj0 := hto2_eq0 j htj; subst hi0; subst hj0; simp
          · have hi0 := hto2_eq0 i hti; have hj1 := hto2_eq1 j htj
            subst hi0; subst hj1; simp [hk01]
          · have hi1 := hto2_eq1 i hti; have hj0 := hto2_eq0 j htj
            subst hi1; subst hj0; simp [hk01.symm]
          · have hi1 := hto2_eq1 i hti; have hj1 := hto2_eq1 j htj; subst hi1; subst hj1; simp
        | none =>
          have hij_ne : i ≠ j := fun h ↦ by subst h; rw [hti] at htj; cases htj
          simp [Matrix.star_apply, U, hto2_k0, hto2_k1, hti, htj, hij_ne]
      | none =>
        cases htj : to2 j with
        | some q =>
          have hij_ne : i ≠ j := fun h ↦ by subst h; rw [hti] at htj; cases htj
          simp [Matrix.star_apply, U, hto2_k0, hto2_k1, hti, htj, hij_ne]
        | none =>
          have hUk0 : U k₀ i = 0 := by simp [U, hto2_k0, hti]
          have hUk1 : U k₁ i = 0 := by simp [U, hto2_k1, hti]
          simp only [Matrix.star_apply, hUk0, hUk1, star_zero, zero_mul, add_zero, zero_add]
          rw [Matrix.one_apply]
    have hconj_some : ∀ p q : Fin 2, ∀ i j : Fin d, to2 i = some p → to2 j = some q →
        (star U * R * U) i j = (star W * M * W) p q := by
      intro p q i j hti htj
      have hRU : ∀ l : Fin d, (R * U) l j =
          R l k₀ * W 0 q + R l k₁ * W 1 q := by
        intro l
        rw [Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
        have hr : ∑ m ∈ (Finset.univ.erase k₀).erase k₁, R l m * U m j = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm1 : m ≠ k₁ := (Finset.mem_erase.mp hm).1
          have hm0 : m ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [U, hto2_none m hm0 hm1, htj]
        rw [hr, add_zero]
        simp [U, hto2_k0, hto2_k1, htj]
      rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
      have hl : ∑ l ∈ (Finset.univ.erase k₀).erase k₁, (star U) i l * (R * U) l j = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl1 : l ≠ k₁ := (Finset.mem_erase.mp hl).1
        have hl0 : l ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [Matrix.star_apply, U, hto2_none l hl0 hl1, hti]
      rw [hl, add_zero, hRU k₀, hRU k₁]
      have hR10 : R k₁ k₀ = 0 := hR hk01_lt
      simp only [Matrix.star_apply, U, hto2_k0, hto2_k1, hti, Matrix.mul_apply,
        Fin.sum_univ_two, M, Matrix.of_apply, ↓reduceIte, one_ne_zero, a, b, c, hR10]
      ring
    have hconj_none : ∀ i j : Fin d, to2 i = none → to2 j = none →
        (star U * R * U) i j = R i j := by
      intro i j hti htj
      have hj_ne0 : j ≠ k₀ := fun h ↦ by subst h; rw [hto2_k0] at htj; cases htj
      have hj_ne1 : j ≠ k₁ := fun h ↦ by subst h; rw [hto2_k1] at htj; cases htj
      have hi_ne0 : i ≠ k₀ := fun h ↦ by subst h; rw [hto2_k0] at hti; cases hti
      have hi_ne1 : i ≠ k₁ := fun h ↦ by subst h; rw [hto2_k1] at hti; cases hti
      have hj_mem : j ∈ (Finset.univ.erase k₀).erase k₁ :=
        Finset.mem_erase.mpr ⟨hj_ne1, Finset.mem_erase.mpr ⟨hj_ne0, Finset.mem_univ j⟩⟩
      have hi_mem : i ∈ (Finset.univ.erase k₀).erase k₁ :=
        Finset.mem_erase.mpr ⟨hi_ne1, Finset.mem_erase.mpr ⟨hi_ne0, Finset.mem_univ i⟩⟩
      have hRU : ∀ l : Fin d, (R * U) l j = R l j := by
        intro l
        rw [Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
        have hr : ∑ m ∈ (Finset.univ.erase k₀).erase k₁, R l m * U m j = R l j := by
          rw [Finset.sum_eq_single j]
          · simp [U, htj]
          · intro m hm hmj
            have hm1 : m ≠ k₁ := (Finset.mem_erase.mp hm).1
            have hm0 : m ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [U, hto2_none m hm0 hm1, htj, hmj]
          · intro hnot; exact False.elim (hnot hj_mem)
        rw [hr]
        simp [U, hto2_k0, hto2_k1, htj]
      rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
      have hl : ∑ l ∈ (Finset.univ.erase k₀).erase k₁, (star U) i l * (R * U) l j = R i j := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.star_apply, U, hti, hRU i]
        · intro l hl hli
          have hl1 : l ≠ k₁ := (Finset.mem_erase.mp hl).1
          have hl0 : l ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [Matrix.star_apply, U, hto2_none l hl0 hl1, hti, hli]
        · intro hnot; exact False.elim (hnot hi_mem)
      rw [hl]
      simp [Matrix.star_apply, U, hto2_k0, hto2_k1, hti]
    refine ⟨U, hU_mem, ?_, ?_⟩
    · intro i j hij
      cases hti : to2 i with
      | some p =>
        cases htj : to2 j with
        | some q =>
          rw [hconj_some p q i j hti htj]
          fin_cases p <;> fin_cases q
          · have hi0 := hto2_eq0 i hti; have hj0 := hto2_eq0 j htj
            subst hi0; subst hj0; exact False.elim (lt_irrefl _ hij)
          · have hi0 := hto2_eq0 i hti; have hj1 := hto2_eq1 j htj
            subst hi0; subst hj1; exact False.elim (lt_asymm hij hk01_lt)
          · exact hWMW_10
          · have hi1 := hto2_eq1 i hti; have hj1 := hto2_eq1 j htj
            subst hi1; subst hj1; exact False.elim (lt_irrefl _ hij)
        | none =>
          have hj_ne0 : j ≠ k₀ := fun h ↦ by subst h; rw [hto2_k0] at htj; cases htj
          have hj_ne1 : j ≠ k₁ := fun h ↦ by subst h; rw [hto2_k1] at htj; cases htj
          have hi_le : i.1 ≤ k + 1 := by
            dsimp only [to2] at hti
            split_ifs at hti with h0 h1
            · rw [h0]; dsimp only [k₀]; omega
            · rw [h1]
          have hj_lt_k0 : j < k₀ := by
            rw [Fin.lt_def]
            have hij' : j.1 < i.1 := hij
            have hj0' : j.1 ≠ k := fun h ↦ hj_ne0 (Fin.ext h)
            have hj1' : j.1 ≠ k + 1 := fun h ↦ hj_ne1 (Fin.ext h)
            dsimp only [k₀]; omega
          have hj_lt_k1 : j < k₁ := lt_trans hj_lt_k0 hk01_lt
          have hj_mem : j ∈ (Finset.univ.erase k₀).erase k₁ :=
            Finset.mem_erase.mpr ⟨hj_ne1, Finset.mem_erase.mpr ⟨hj_ne0, Finset.mem_univ j⟩⟩
          have hRU : ∀ l : Fin d, (R * U) l j = R l j := by
            intro l
            rw [Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
            have hr : ∑ m ∈ (Finset.univ.erase k₀).erase k₁, R l m * U m j = R l j := by
              rw [Finset.sum_eq_single j]
              · simp [U, htj]
              · intro m hm hmj
                have hm1 : m ≠ k₁ := (Finset.mem_erase.mp hm).1
                have hm0 : m ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                simp [U, hto2_none m hm0 hm1, htj, hmj]
              · intro hnot; exact False.elim (hnot hj_mem)
            have hUk0 : U k₀ j = 0 := by simp [U, hto2_k0, htj]
            have hUk1 : U k₁ j = 0 := by simp [U, hto2_k1, htj]
            rw [hr, hUk0, hUk1]
            ring
          rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
          have hl : ∑ l ∈ (Finset.univ.erase k₀).erase k₁, (star U) i l * (R * U) l j = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hl1 : l ≠ k₁ := (Finset.mem_erase.mp hl).1
            have hl0 : l ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            simp [Matrix.star_apply, U, hto2_none l hl0 hl1, hti]
          rw [hl, add_zero, hRU k₀, hRU k₁, hR hj_lt_k0, hR hj_lt_k1]
          simp
      | none =>
        cases htj : to2 j with
        | some q =>
          have hi_ne0 : i ≠ k₀ := fun h ↦ by subst h; rw [hto2_k0] at hti; cases hti
          have hi_ne1 : i ≠ k₁ := fun h ↦ by subst h; rw [hto2_k1] at hti; cases hti
          have hj_ge : k ≤ j.1 := by
            dsimp only [to2] at htj
            split_ifs at htj with h0 h1
            · rw [h0]
            · rw [h1]; dsimp only [k₁]; omega
          have hk1_lt_i : k₁ < i := by
            rw [Fin.lt_def]
            have hij' : j.1 < i.1 := hij
            have hi0' : i.1 ≠ k := fun h ↦ hi_ne0 (Fin.ext h)
            have hi1' : i.1 ≠ k + 1 := fun h ↦ hi_ne1 (Fin.ext h)
            dsimp only [k₁]; omega
          have hk0_lt_i : k₀ < i := lt_trans hk01_lt hk1_lt_i
          have hi_mem : i ∈ (Finset.univ.erase k₀).erase k₁ :=
            Finset.mem_erase.mpr ⟨hi_ne1, Finset.mem_erase.mpr ⟨hi_ne0, Finset.mem_univ i⟩⟩
          have hRU : ∀ l : Fin d, (R * U) l j = R l k₀ * W 0 q + R l k₁ * W 1 q := by
            intro l
            rw [Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
            have hr : ∑ m ∈ (Finset.univ.erase k₀).erase k₁, R l m * U m j = 0 := by
              refine Finset.sum_eq_zero fun m hm ↦ ?_
              have hm1 : m ≠ k₁ := (Finset.mem_erase.mp hm).1
              have hm0 : m ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
              simp [U, hto2_none m hm0 hm1, htj]
            have hUk0 : U k₀ j = W 0 q := by simp [U, hto2_k0, htj]
            have hUk1 : U k₁ j = W 1 q := by simp [U, hto2_k1, htj]
            rw [hr, add_zero, hUk0, hUk1]
          rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_split_pair k₀ k₁ hk01]
          have hl : ∑ l ∈ (Finset.univ.erase k₀).erase k₁, (star U) i l * (R * U) l j =
              (R * U) i j := by
            rw [Finset.sum_eq_single i]
            · simp [Matrix.star_apply, U, hti]
            · intro l hl hli
              have hl1 : l ≠ k₁ := (Finset.mem_erase.mp hl).1
              have hl0 : l ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp [Matrix.star_apply, U, hto2_none l hl0 hl1, hti, hli]
            · intro hnot; exact False.elim (hnot hi_mem)
          rw [hl, hRU i, hR hk0_lt_i, hR hk1_lt_i]
          simp [Matrix.star_apply, U, hto2_k0, hto2_k1, hti]
        | none =>
          rw [hconj_none i j hti htj]
          exact hR hij
    · intro i
      change (star U * R * U) i i = R (Equiv.swap k₀ k₁ i) (Equiv.swap k₀ k₁ i)
      by_cases hi0 : i = k₀
      · subst hi0
        rw [hconj_some 0 0 k₀ k₀ hto2_k0 hto2_k0, hWMW_00, Equiv.swap_apply_left]
      · by_cases hi1 : i = k₁
        · subst hi1
          rw [hconj_some 1 1 k₁ k₁ hto2_k1 hto2_k1, hWMW_11, Equiv.swap_apply_right]
        · rw [hconj_none i i (hto2_none i hi0 hi1) (hto2_none i hi0 hi1),
            Equiv.swap_apply_of_ne_of_ne hi0 hi1]


private def permInvCount {d : ℕ} (σ : Fin d ≃ Fin d) : ℕ :=
  (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

private lemma equiv_eq_refl_of_strictMono {d : ℕ} (σ : Fin d ≃ Fin d)
    (hmono : ∀ i j : Fin d, i < j → σ i < σ j) :
    σ = Equiv.refl (Fin d) := by
  ext k
  have hIio : Finset.Iio (σ k) = (Finset.Iio k).map σ.toEmbedding := by
    ext y
    simp only [Finset.mem_Iio, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      by_contra hnot
      have hle : k ≤ σ.symm y := not_lt.mp hnot
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : σ k = y := by rw [heq, σ.apply_symm_apply]
        exact (lt_irrefl y (this ▸ hy)).elim
      · have hlt' := hmono k (σ.symm y) hlt
        rw [σ.apply_symm_apply] at hlt'
        exact (lt_asymm hy hlt').elim
    · rintro ⟨x, hx, rfl⟩
      exact hmono x k hx
  have hcard := congrArg Finset.card hIio
  rw [Fin.card_Iio, Finset.card_map, Fin.card_Iio] at hcard
  exact hcard

private lemma exists_adj_inversion_of_permInvCount_pos {d : ℕ} (σ : Fin d ≃ Fin d)
    (hpos : 0 < permInvCount σ) :
    ∃ k : ℕ, ∃ hk : k + 1 < d, σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩ := by
  by_contra hno
  push Not at hno
  have hadj : ∀ k : ℕ, ∀ hk : k + 1 < d, σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ := by
    intro k hk
    have hle := hno k hk
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hfin := σ.injective heq
    have : k = k + 1 := congrArg Fin.val hfin
    omega
  have hstep : ∀ m : ℕ, ∀ i j : Fin d, i < j → (j : ℕ) - (i : ℕ) ≤ m + 1 → σ i < σ j := by
    intro m
    induction m with
    | zero =>
      intro i j hij hdiff
      have hij' : (i : ℕ) < (j : ℕ) := hij
      have hj_eq : j = ⟨i.1 + 1, by omega⟩ := by ext; dsimp only; omega
      have hi_eq : i = ⟨i.1, i.2⟩ := Fin.eta i i.2
      rw [hi_eq, hj_eq]
      exact hadj i.1 (by omega)
    | succ m ih =>
      intro i j hij hdiff
      have hij' : (i : ℕ) < (j : ℕ) := hij
      by_cases hle : (j : ℕ) - (i : ℕ) ≤ m + 1
      · exact ih i j hij hle
      · let mid : Fin d := ⟨i.1 + 1, by omega⟩
        have h1 : σ i < σ mid := by
          have hi_eq : i = ⟨i.1, i.2⟩ := Fin.eta i i.2
          rw [hi_eq]
          exact hadj i.1 (by omega)
        have h2 : σ mid < σ j := by
          refine ih mid j ?_ ?_
          · rw [Fin.lt_def]; dsimp only [mid]; omega
          · dsimp only [mid]; omega
        exact lt_trans h1 h2
  have hmono : ∀ i j : Fin d, i < j → σ i < σ j :=
    fun i j hij ↦ hstep d i j hij (by omega)
  have hrefl := equiv_eq_refl_of_strictMono σ hmono
  subst hrefl
  have hemp : (Finset.univ.filter fun p : Fin d × Fin d ↦
      p.1 < p.2 ∧ (Equiv.refl (Fin d)) p.2 < (Equiv.refl (Fin d)) p.1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter] at hp
    exact lt_asymm hp.2.1 hp.2.2
  have hzero : permInvCount (Equiv.refl (Fin d)) = 0 := by
    unfold permInvCount
    rw [hemp, Finset.card_empty]
  omega

private lemma permInvCount_swap_lt {d : ℕ} (σ : Fin d ≃ Fin d) (k : ℕ) (hk : k + 1 < d)
    (hinv : σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩) :
    permInvCount ((Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩).trans σ) < permInvCount σ := by
  let k₀ : Fin d := ⟨k, by omega⟩
  let k₁ : Fin d := ⟨k + 1, hk⟩
  let τ : Fin d ≃ Fin d := Equiv.swap k₀ k₁
  let σ' : Fin d ≃ Fin d := τ.trans σ
  have hτ_val : ∀ x : Fin d, (τ x : ℕ) =
      if x.1 = k then k + 1 else if x.1 = k + 1 then k else x.1 := by
    intro x
    by_cases hxk : x.1 = k
    · have hx : x = k₀ := Fin.ext hxk
      subst hx
      simp [τ, k₀, k₁]
    · by_cases hxk1 : x.1 = k + 1
      · have hx : x = k₁ := Fin.ext hxk1
        subst hx
        simp [τ, k₀, k₁]
      · have hne0 : x ≠ k₀ := fun h ↦ hxk (congrArg Fin.val h)
        have hne1 : x ≠ k₁ := fun h ↦ hxk1 (congrArg Fin.val h)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hne0 hne1, hxk, hxk1]
  let S : Finset (Fin d × Fin d) :=
    Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  let S' : Finset (Fin d × Fin d) :=
    Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ σ' p.2 < σ' p.1
  let emb : Fin d × Fin d ↪ Fin d × Fin d :=
    ⟨fun p ↦ (τ p.1, τ p.2), fun p q hpq ↦
      Prod.ext (τ.injective (Prod.mk.inj hpq).1) (τ.injective (Prod.mk.inj hpq).2)⟩
  have hmem0 : (k₀, k₁) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hinv⟩
    rw [Fin.lt_def]
    dsimp only [k₀, k₁]
    omega
  have hsub : S'.map emb ⊆ S.erase (k₀, k₁) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp12, hpσ⟩ := hp
    have hne : p ≠ (k₀, k₁) := by
      intro heq
      subst heq
      have h0 : σ' k₀ = σ k₁ := by simp [σ', τ]
      have h1 : σ' k₁ = σ k₀ := by simp [σ', τ]
      rw [h0, h1] at hpσ
      exact lt_asymm hinv hpσ
    have hτ_ne : emb p ≠ (k₀, k₁) := by
      intro heq
      apply hne
      have h1 : τ p.1 = k₀ := (Prod.mk.inj heq).1
      have h2 : τ p.2 = k₁ := (Prod.mk.inj heq).2
      have hp1 : p.1 = k₁ := by
        have := congrArg τ h1
        simpa [τ] using this
      have hp2 : p.2 = k₀ := by
        have := congrArg τ h2
        simpa [τ] using this
      have hp12' : (p.1 : ℕ) < (p.2 : ℕ) := hp12
      rw [hp1, hp2] at hp12'
      dsimp only [k₀, k₁] at hp12'
      omega
    have hτ_lt : τ p.1 < τ p.2 := by
      rw [Fin.lt_def, hτ_val p.1, hτ_val p.2]
      have hp12' : (p.1 : ℕ) < (p.2 : ℕ) := hp12
      have hnot_pair : ¬ (p.1.1 = k ∧ p.2.1 = k + 1) := by
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      split_ifs <;> omega
    rw [Finset.mem_erase]
    refine ⟨hτ_ne, ?_⟩
    simp only [S, emb, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hτ_lt, hpσ⟩
  calc
    permInvCount σ' = S'.card := rfl
    _ = (S'.map emb).card := (Finset.card_map emb).symm
    _ ≤ (S.erase (k₀, k₁)).card := Finset.card_le_card hsub
    _ < S.card := Finset.card_erase_lt_of_mem hmem0
    _ = permInvCount σ := rfl

/-- Unitary reordering of an upper-triangular matrix `R` realizing any prescribed permutation `σ`
of its diagonal entries while preserving upper-triangularity. -/
theorem exists_unitary_isUpperTriangular_diag_perm {d : ℕ}
    (R : Matrix (Fin d) (Fin d) ℂ) (hR : R.IsUpperTriangular) (σ : Fin d ≃ Fin d) :
    ∃ V ∈ Matrix.unitaryGroup (Fin d) ℂ,
      (star V * R * V).IsUpperTriangular ∧
      ∀ i : Fin d, (star V * R * V) i i = R (σ i) (σ i) := by
  have hmain : ∀ m : ℕ, ∀ σ : Fin d ≃ Fin d, permInvCount σ = m →
      ∃ V ∈ Matrix.unitaryGroup (Fin d) ℂ,
        (star V * R * V).IsUpperTriangular ∧
        ∀ i : Fin d, (star V * R * V) i i = R (σ i) (σ i) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro σ hm
      by_cases hm0 : m = 0
      · have hrefl := equiv_eq_refl_of_strictMono σ (by
          intro i j hij
          by_contra hnot
          have hle : σ j ≤ σ i := not_lt.mp hnot
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact lt_irrefl _ (σ.injective heq ▸ hij)
          · have hmem : (i, j) ∈ Finset.univ.filter
                (fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) := by
              simp [hij, hlt]
            have hpos : 0 < permInvCount σ := Finset.card_pos.mpr ⟨(i, j), hmem⟩
            omega)
        subst hrefl
        refine ⟨1, Submonoid.one_mem _, ?_, ?_⟩
        · simpa using hR
        · intro i; simp
      · have hpos : 0 < permInvCount σ := by omega
        obtain ⟨k, hk, hinv⟩ := exists_adj_inversion_of_permInvCount_pos σ hpos
        let τ : Fin d ≃ Fin d := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
        let σ' : Fin d ≃ Fin d := τ.trans σ
        have hlt : permInvCount σ' < m := hm ▸ permInvCount_swap_lt σ k hk hinv
        obtain ⟨V₁, hV₁, hR₁, hdiag₁⟩ := ih (permInvCount σ') hlt σ' rfl
        obtain ⟨V₂, hV₂, hT, hdiag₂⟩ := swap_adjacent_diag_unitary (star V₁ * R * V₁) hR₁ k hk
        refine ⟨V₁ * V₂, Submonoid.mul_mem _ hV₁ hV₂, ?_, ?_⟩
        · have hconj : star (V₁ * V₂) * R * (V₁ * V₂) =
              star V₂ * (star V₁ * R * V₁) * V₂ := by
            rw [star_mul]
            simp only [Matrix.mul_assoc]
          rw [hconj]
          exact hT
        · intro i
          have hconj : star (V₁ * V₂) * R * (V₁ * V₂) =
              star V₂ * (star V₁ * R * V₁) * V₂ := by
            rw [star_mul]
            simp only [Matrix.mul_assoc]
          rw [hconj, hdiag₂ i, hdiag₁ (τ i)]
          simp [σ', τ]
  exact hmain (permInvCount σ) σ rfl

/-- Monotone unitary Schur reordering: for any real-valued ordering function `score : ℂ → ℝ`
(e.g. `Complex.re` or `norm`), any upper-triangular `R` is unitarily similar to an
upper-triangular `T = V^* R V` with `score (T 0 0) ≤ ... ≤ score (T (d-1) (d-1))`. -/
theorem exists_schur_reordered_monotone {d : ℕ} (R : Matrix (Fin d) (Fin d) ℂ)
    (hR : R.IsUpperTriangular) (score : ℂ → ℝ) :
    ∃ V ∈ Matrix.unitaryGroup (Fin d) ℂ,
      (star V * R * V).IsUpperTriangular ∧
      (∀ i j : Fin d, i ≤ j → score ((star V * R * V) i i) ≤ score ((star V * R * V) j j)) ∧
      (star V * R * V).charpoly = R.charpoly := by
  let f : Fin d → ℝ := fun i ↦ score (R i i)
  let σ : Fin d ≃ Fin d := Tuple.sort f
  obtain ⟨V, hV, hT, hdiag⟩ := exists_unitary_isUpperTriangular_diag_perm R hR σ
  refine ⟨V, hV, hT, ?_, ?_⟩
  · intro i j hij
    rw [hdiag i, hdiag j]
    exact Tuple.monotone_sort f hij
  · let u : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
      ⟨star V, V, Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.mem_unitaryGroup_iff.mp hV⟩
    have hinv : (star V)⁻¹ = V := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.mp hV)
    have hu : u.val * R * u.val⁻¹ = star V * R * V := by
      change star V * R * (star V)⁻¹ = star V * R * V
      rw [hinv]
    rw [← hu]
    exact Matrix.charpoly_units_conj u R

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih

private lemma reflTransGen_of_eqvGen_symm {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ a b, r a b → r b a) {u w : α} (h : Relation.EqvGen r u w) :
    Relation.ReflTransGen r u w := by
  induction h with
  | rel a b hab => exact Relation.ReflTransGen.single hab
  | refl a => exact Relation.ReflTransGen.refl
  | symm a b _ ih => exact reflTransGen_symm hsymm ih
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

private lemma reflTransGen_step_ne {α : Type*} {r : α → α → Prop} {u w : α}
    (h : Relation.ReflTransGen r u w) (hne : u ≠ w) :
    ∃ v : α, v ≠ u ∧ r u v := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail x y hux hxy ih =>
    by_cases hux_eq : u = x
    · subst hux_eq
      exact ⟨y, hne.symm, hxy⟩
    · exact ih hux_eq

private lemma blockEntry_diag_isUpperTriangular {d r : ℕ} (s : Fin r → ℕ)
    (hsum : ∑ i, s i = d) {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) (i : Fin r) :
    (blockEntry s hsum T i i).IsUpperTriangular := by
  intro a b hab
  rw [blockEntry_apply]
  apply hT
  change ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, b⟩ : Fin d) <
    (finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, a⟩
  rw [Fin.lt_def]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  have hab' : (b : ℕ) < (a : ℕ) := hab
  omega

private lemma mem_spectrum_iff_exists_diag_of_isUpperTriangular {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsUpperTriangular) (z : ℂ) :
    z ∈ spectrum ℂ B ↔ ∃ a : Fin m, B a a = z := by
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    Submonoid.one_mem _
  have hB1 : (star (1 : Matrix (Fin m) (Fin m) ℂ) * B * 1).IsUpperTriangular := by
    simpa using hB
  have hroots :=
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular h1 hB1
  simp only [star_one, Matrix.one_mul, Matrix.mul_one] at hroots
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero, hroots, Multiset.mem_map]
  simp

private lemma sigma_equivFin_symm {α : Type*} {r : ℕ}
    (f : Fin r → Finset α) (i i' : Fin r) (hi : i' = i)
    (a : Fin (f i).card) (u : {x // x ∈ f i'})
    (hu : u.1 = ((f i).equivFin.symm a).1) :
    (⟨i', (f i').equivFin u⟩ : Σ j : Fin r, Fin (f j).card) = ⟨i, a⟩ := by
  subst hi
  have hu' : u = (f i').equivFin.symm a := Subtype.ext hu
  rw [hu', Equiv.apply_symm_apply]

private lemma sigma_mk_eq_of_fst_eq {r : ℕ} {s : Fin r → ℕ}
    (p : Σ i : Fin r, Fin (s i)) {i : Fin r} (h : p.1 = i) :
    (⟨i, h ▸ p.2⟩ : Σ j : Fin r, Fin (s j)) = p := by
  rcases p with ⟨fst, snd⟩
  subst h
  rfl

/-- Existence of a `δ`-clustered unitary Schur decomposition `X = Q T Q^*` satisfying
Conditions `(i)` and `(ii)` (`arXiv.tex:1319–1325, 1340`):
- `(i)` eigenvalues of distinct diagonal blocks are separated by strictly more than `δ` (hence
  distinct diagonal blocks have disjoint spectra);
- `(ii)` every block of dimension `> 1` has every diagonal eigenvalue within distance `≤ δ` of
  another diagonal entry in the same block. -/
theorem exists_schur_clustered_partition {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
      (Q : Matrix (Fin d) (Fin d) ℂ) (_ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ)
      (T : Matrix (Fin d) (Fin d) ℂ),
      T.IsUpperTriangular ∧
      X = Q * T * Qᴴ ∧
      (∀ i : Fin r, 1 ≤ s i) ∧
      (∀ i j : Fin r, i ≠ j →
        Disjoint (spectrum ℂ (blockEntry s hsum T i i))
          (spectrum ℂ (blockEntry s hsum T j j))) ∧
      (∀ i j : Fin r, i ≠ j →
        ∀ lam ∈ spectrum ℂ (blockEntry s hsum T i i),
        ∀ mu ∈ spectrum ℂ (blockEntry s hsum T j j), δ < ‖lam - mu‖) ∧
      (∀ i : Fin r, 1 < s i →
        ∀ u : Fin (s i), ∃ v : Fin (s i), v ≠ u ∧
          ‖blockEntry s hsum T i i u u - blockEntry s hsum T i i v v‖ ≤ δ) := by
  classical
  obtain ⟨Q₀, hQ₀, R, hR, hX_eq⟩ := exists_schur_decomposition X
  let baseRel : Fin d → Fin d → Prop := fun u v ↦ ‖R u u - R v v‖ ≤ δ
  have hbase_symm : ∀ u v, baseRel u v → baseRel v u := by
    intro u v huv
    dsimp only [baseRel] at huv ⊢
    rwa [norm_sub_rev]
  let rel : Fin d → Fin d → Prop := Relation.EqvGen baseRel
  let setoid : Setoid (Fin d) := ⟨rel, Relation.EqvGen.is_equivalence baseRel⟩
  let r : ℕ := Fintype.card (Quotient setoid)
  let qEquiv : Fin r ≃ Quotient setoid := (Fintype.equivFin (Quotient setoid)).symm
  let fiber : Fin r → Finset (Fin d) :=
    fun i ↦ Finset.univ.filter fun u : Fin d ↦ Quotient.mk setoid u = qEquiv i
  let s : Fin r → ℕ := fun i ↦ (fiber i).card
  have hs_pos : ∀ i : Fin r, 1 ≤ s i := by
    intro i
    obtain ⟨u, hu⟩ := Quotient.exists_rep (qEquiv i)
    have hmem : u ∈ fiber i := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    exact Finset.card_pos.mpr ⟨u, hmem⟩
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      ∀ j ∈ (Finset.univ : Finset (Fin r)), i ≠ j → Disjoint (fiber i) (fiber j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro u hui huj
    have hi : Quotient.mk setoid u = qEquiv i := (Finset.mem_filter.mp hui).2
    have hj : Quotient.mk setoid u = qEquiv j := (Finset.mem_filter.mp huj).2
    exact hij (qEquiv.injective (hi.symm.trans hj))
  have hunion : Finset.univ.biUnion fiber = (Finset.univ : Finset (Fin d)) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨qEquiv.symm (Quotient.mk setoid u),
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp⟩⟩
  have hsum : ∑ i : Fin r, s i = d := by
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  let e : (Σ i : Fin r, Fin (s i)) ≃ Fin d :=
    { toFun := fun p ↦ ((fiber p.1).equivFin.symm p.2).1
      invFun := fun u ↦
        let i := qEquiv.symm (Quotient.mk setoid u)
        ⟨i, (fiber i).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [i]⟩⟩⟩
      left_inv := fun ⟨i, a⟩ ↦ by
        let uSub := (fiber i).equivFin.symm a
        have hu_mem : uSub.1 ∈ fiber i := uSub.2
        have hq : Quotient.mk setoid uSub.1 = qEquiv i := (Finset.mem_filter.mp hu_mem).2
        let i' := qEquiv.symm (Quotient.mk setoid uSub.1)
        have hi' : i' = i := by simp [i', hq]
        exact sigma_equivFin_symm fiber i i' hi' a
          ⟨uSub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ uSub.1, by simp [i']⟩⟩ rfl
      right_inv := fun u ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply] }
  have he_quot : ∀ i : Fin r, ∀ a : Fin (s i), Quotient.mk setoid (e ⟨i, a⟩) = qEquiv i := by
    intro i a
    exact (Finset.mem_filter.mp ((fiber i).equivFin.symm a).2).2
  let ePart : (Σ i : Fin r, Fin (s i)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hsum)
  let σ : Fin d ≃ Fin d := ePart.symm.trans e
  obtain ⟨V, hV, hT_tri, hdiag⟩ := exists_unitary_isUpperTriangular_diag_perm R hR σ
  let T : Matrix (Fin d) (Fin d) ℂ := star V * R * V
  let Q : Matrix (Fin d) (Fin d) ℂ := Q₀ * V
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin d) ℂ := Submonoid.mul_mem _ hQ₀ hV
  have hX_T : X = Q * T * Qᴴ := by
    have hV1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
    calc
      X = Q₀ * R * Q₀ᴴ := hX_eq
      _ = Q₀ * (V * star V) * R * (V * star V) * star Q₀ := by
          rw [hV1, Matrix.mul_one, Matrix.mul_one, star_eq_conjTranspose]
      _ = (Q₀ * V) * (star V * R * V) * (star V * star Q₀) := by
          simp only [Matrix.mul_assoc]
      _ = Q * T * Qᴴ := by
          rw [← star_mul]
          simp only [Q, T, star_eq_conjTranspose]
  have hblock_diag : ∀ i : Fin r, ∀ a : Fin (s i),
      blockEntry s hsum T i i a a = R (e ⟨i, a⟩) (e ⟨i, a⟩) := by
    intro i a
    rw [blockEntry_apply]
    change T (ePart ⟨i, a⟩) (ePart ⟨i, a⟩) = R (e ⟨i, a⟩) (e ⟨i, a⟩)
    dsimp only [T]
    rw [hdiag (ePart ⟨i, a⟩)]
    simp [σ]
  have hcond1 : ∀ i j : Fin r, i ≠ j →
      ∀ lam ∈ spectrum ℂ (blockEntry s hsum T i i),
      ∀ mu ∈ spectrum ℂ (blockEntry s hsum T j j), δ < ‖lam - mu‖ := by
    intro i j hij lam hlam mu hmu
    obtain ⟨a, ha⟩ :=
      (mem_spectrum_iff_exists_diag_of_isUpperTriangular
        (blockEntry_diag_isUpperTriangular s hsum hT_tri i) lam).mp hlam
    obtain ⟨b, hb⟩ :=
      (mem_spectrum_iff_exists_diag_of_isUpperTriangular
        (blockEntry_diag_isUpperTriangular s hsum hT_tri j) mu).mp hmu
    rw [← ha, ← hb, hblock_diag i a, hblock_diag j b]
    by_contra hle
    have hbase : baseRel (e ⟨i, a⟩) (e ⟨j, b⟩) := not_lt.mp hle
    have hrel_ab : rel (e ⟨i, a⟩) (e ⟨j, b⟩) := Relation.EqvGen.rel _ _ hbase
    have hq_eq : Quotient.mk setoid (e ⟨i, a⟩) = Quotient.mk setoid (e ⟨j, b⟩) :=
      Quotient.sound hrel_ab
    rw [he_quot i a, he_quot j b] at hq_eq
    exact hij (qEquiv.injective hq_eq)
  have hspec_disj : ∀ i j : Fin r, i ≠ j →
      Disjoint (spectrum ℂ (blockEntry s hsum T i i))
        (spectrum ℂ (blockEntry s hsum T j j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro lam hlam hmu
    have hgt := hcond1 i j hij lam hlam lam hmu
    rw [sub_self, norm_zero] at hgt
    exact hgt.not_ge hδ.le
  refine ⟨r, s, hsum, Q, hQ_mem, T, hT_tri, hX_T, hs_pos, hspec_disj, hcond1, ?_⟩
  intro i hsi u
  have hlt_card : 1 < Fintype.card (Fin (s i)) := by simpa using hsi
  obtain ⟨u', hu'_ne⟩ := Fintype.exists_ne_of_one_lt_card hlt_card u
  let x : Fin d := e ⟨i, u⟩
  let w : Fin d := e ⟨i, u'⟩
  have hxw_ne : x ≠ w := by
    intro heq
    have hpair := e.injective heq
    exact hu'_ne (eq_of_heq (Sigma.mk.inj hpair).2.symm)
  have hq_xw : Quotient.mk setoid x = Quotient.mk setoid w := by
    dsimp only [x, w]
    rw [he_quot i u, he_quot i u']
  have hrel_xw : rel x w := Quotient.exact hq_xw
  have hrt : Relation.ReflTransGen baseRel x w := reflTransGen_of_eqvGen_symm hbase_symm hrel_xw
  obtain ⟨y, hyx_ne, hbase_xy⟩ := reflTransGen_step_ne hrt hxw_ne
  have hrel_xy : rel x y := Relation.EqvGen.rel _ _ hbase_xy
  have hq_y : Quotient.mk setoid y = qEquiv i := by
    have h1 : Quotient.mk setoid x = Quotient.mk setoid y := Quotient.sound hrel_xy
    rw [← h1]
    exact he_quot i u
  let p := e.symm y
  have hp_eq : e p = y := e.apply_symm_apply y
  have hp1 : p.1 = i := by
    have hq : Quotient.mk setoid (e p) = qEquiv i := hp_eq.symm ▸ hq_y
    rw [he_quot p.1 p.2] at hq
    exact qEquiv.injective hq
  let v : Fin (s i) := hp1 ▸ p.2
  have hv_eq : e ⟨i, v⟩ = y := by
    have hp_mk : (⟨i, v⟩ : Σ j : Fin r, Fin (s j)) = p := sigma_mk_eq_of_fst_eq p hp1
    rw [hp_mk, hp_eq]
  refine ⟨v, fun hvu ↦ ?_, ?_⟩
  · apply hyx_ne
    rw [← hv_eq, hvu]
  · rw [hblock_diag i u, hblock_diag i v, hv_eq]
    exact hbase_xy

/-- When `X` has simple eigenvalues (`X.charpoly.roots.Nodup`), Condition `(ii)` holds in the
strict set-spectrum form of `arXiv.tex:1322`: if `s i > 1`, then every
`λ ∈ spectrum ℂ (blockEntry s hsum T i i)` has a distinct `μ ∈ spectrum ℂ (blockEntry s hsum T i i)`
(`μ ≠ λ`) with `‖λ - μ‖ ≤ δ`. -/
theorem exists_schur_clustered_partition_of_nodup {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hnodup : X.charpoly.roots.Nodup) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
      (Q : Matrix (Fin d) (Fin d) ℂ) (_ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ)
      (T : Matrix (Fin d) (Fin d) ℂ),
      T.IsUpperTriangular ∧
      X = Q * T * Qᴴ ∧
      (∀ i : Fin r, 1 ≤ s i) ∧
      (∀ i j : Fin r, i ≠ j →
        Disjoint (spectrum ℂ (blockEntry s hsum T i i))
          (spectrum ℂ (blockEntry s hsum T j j))) ∧
      (∀ i j : Fin r, i ≠ j →
        ∀ lam ∈ spectrum ℂ (blockEntry s hsum T i i),
        ∀ mu ∈ spectrum ℂ (blockEntry s hsum T j j), δ < ‖lam - mu‖) ∧
      (∀ i : Fin r, 1 < s i →
        ∀ lam ∈ spectrum ℂ (blockEntry s hsum T i i),
          ∃ mu ∈ spectrum ℂ (blockEntry s hsum T i i), mu ≠ lam ∧ ‖lam - mu‖ ≤ δ) := by
  obtain ⟨r, s, hsum, Q, hQ, T, hT_tri, hX_T, hs_pos, hspec_disj, hcond1, hcond2⟩ :=
    exists_schur_clustered_partition X hδ
  have hT_eq : star Q * X * Q = T := by
    have hQ1 : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
    calc
      star Q * X * Q = star Q * (Q * T * star Q) * Q := by rw [hX_T, star_eq_conjTranspose]
      _ = (star Q * Q) * T * (star Q * Q) := by simp only [Matrix.mul_assoc]
      _ = T := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  have hroots : X.charpoly.roots = Finset.univ.val.map fun k : Fin d ↦ T k k := by
    have hr := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular
      hQ (hT_eq.symm ▸ hT_tri)
    simpa only [hT_eq] using hr
  have hinj_T : ∀ k₁ k₂ : Fin d, T k₁ k₁ = T k₂ k₂ → k₁ = k₂ := by
    have hmap_nodup : (Finset.univ.val.map fun k : Fin d ↦ T k k).Nodup := by
      rwa [← hroots]
    intro k₁ k₂ heq
    exact (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin d)).nodup).mp hmap_nodup
      k₁ (Finset.mem_univ_val k₁) k₂ (Finset.mem_univ_val k₂) heq
  refine ⟨r, s, hsum, Q, hQ, T, hT_tri, hX_T, hs_pos, hspec_disj, hcond1, ?_⟩
  intro i hsi lam hlam
  have hB_tri := blockEntry_diag_isUpperTriangular s hsum hT_tri i
  obtain ⟨u, hu⟩ := (mem_spectrum_iff_exists_diag_of_isUpperTriangular hB_tri lam).mp hlam
  obtain ⟨v, hvu, hdist⟩ := hcond2 i hsi u
  let mu := blockEntry s hsum T i i v v
  have hmu : mu ∈ spectrum ℂ (blockEntry s hsum T i i) :=
    (mem_spectrum_iff_exists_diag_of_isUpperTriangular hB_tri mu).mpr ⟨v, rfl⟩
  refine ⟨mu, hmu, ?_, ?_⟩
  · intro heq
    have hdiag_eq : T ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, v⟩)
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, v⟩) =
        T ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, u⟩)
          ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, u⟩) := by
      simpa only [mu, ← hu, blockEntry_apply] using heq
    have hidx := hinj_T _ _ hdiag_eq
    have hpair := (finSigmaFinEquiv.trans (finCongr hsum)).injective hidx
    exact hvu (eq_of_heq (Sigma.mk.inj hpair).2)
  · simpa only [mu, ← hu] using hdist

end SchurReorder

end Papers.arxiv_2405_19713
