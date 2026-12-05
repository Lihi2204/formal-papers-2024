module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Jain, Shuo Li, "On the Partial Sum
   of Subword-Counting Sequences", arXiv:2411.09819 (v1), https://arxiv.org/abs/2411.09819.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2411_09819.AssociatedMatrix
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eigenvalues of Associated Matrices

This module formalizes Section 4 of `arXiv:2411.09819`: the structure of
eigenvectors for eigenvalues of `M(w, u)` with modulus at least `2` (`\label{eigenval-2}` and
`\label{imp-remark}`), the spectral characterization of cyclic and general signed permutation
matrices (`\label{sign-cyclic-eigenval}` and `\label{sign-perm-eigenval}`), and the resulting
sufficient spectral conditions for *Property Q* and *Property P* (`\label{odd-minus-1s}` and
the repaired form of `\label{imp-suff-cond}`).

## Main declarations

- `Papers.arxiv_2411_09819.eigenval_two_norm_and_parts`,
  `Papers.arxiv_2411_09819.eigenval_two_entries_ne_zero`,
  `Papers.arxiv_2411_09819.eigenval_two_fixed`: parts (a)–(c) of `\label{eigenval-2}`.
- `Papers.arxiv_2411_09819.unitLast_fixed_and_T_false`: Remark `\label{imp-remark}`.
- `Papers.arxiv_2411_09819.signedPermMatrix`,
  `Papers.arxiv_2411_09819.IsSignedPermMatrix`,
  `Papers.arxiv_2411_09819.permCycle`,
  `Papers.arxiv_2411_09819.IsCyclicPerm`,
  `Papers.arxiv_2411_09819.negCountInCycle`: signed permutation matrix and cycle API.
- `Papers.arxiv_2411_09819.cyclicEigenval`,
  `Papers.arxiv_2411_09819.cyclicEigenvec`,
  `Papers.arxiv_2411_09819.cyclicEigenbasis`,
  `Papers.arxiv_2411_09819.cyclicOneEigenvector`,
  `Papers.arxiv_2411_09819.sign_cyclic_eigenvalues_distinct`,
  `Papers.arxiv_2411_09819.sign_cyclic_hasEigenvalue_one_iff`: cyclic signed permutation matrix
  spectrum.
- `Papers.arxiv_2411_09819.sign_perm_eigenval_one_iff`: Theorem `\label{sign-perm-eigenval}`.
- `Papers.arxiv_2411_09819.odd_minus_1s_propertyQ`,
  `Papers.arxiv_2411_09819.odd_minus_1s_propertyP`: Corollary `\label{odd-minus-1s}`.
- `Papers.arxiv_2411_09819.firstOneCountInCycle`,
  `Papers.arxiv_2411_09819.negCountInCycle_MBit_eq`,
  `Papers.arxiv_2411_09819.imp_suff_cond_propertyQ`,
  `Papers.arxiv_2411_09819.imp_suff_cond_propertyP`: repaired Theorem `\label{imp-suff-cond}`.

## Source correspondence

Formalizes lines 681–813 of `subwords-counting.tex` under standard
Lean axioms.

## Formalization Notes

Theorem `\label{imp-suff-cond}` (lines 808–810 of `subwords-counting.tex`) omits the hypothesis
`b = w_1` (that `b` equals the first letter of `w`), and its second sentence ("some cycle of
`S_0(w)|_{O_w}` or `S_1(w)|_{O_w}`") requires `b = w_1` as well, since cycles of `S_b(w)` for
`b ≠ w_1` carry `0` negative signs in `M_b(w, u)` regardless of how many words start with `1`.
Accordingly, `imp_suff_cond_propertyQ` adds `b = w ⟨0, hℓ⟩` and `imp_suff_cond_propertyP` fixes
`b = w ⟨0, _⟩`. A compiling counterexample (`w = 000, u = 001, a = 1, b = 1`) is given in
`Papers.arxiv_2411_09819.SufficientConditions` once Theorem `one-run` is established.
-/

namespace Papers.arxiv_2411_09819

public section

/-! ### Eigenvalues of modulus at least `2` -/

/-- Part (a) of `\label{eigenval-2}`: if `μ` is an eigenvalue of `M(w, u)` with `2 ≤ ‖μ‖` and
eigenvector `v ≠ 0`, then `‖μ‖ = 2` and `v` is an eigenvector of both `M₀(w, u)` and `M₁(w, u)`
with eigenvalue `μ / 2`. -/
theorem eigenval_two_norm_and_parts {ℓ : ℕ} (w u : Fin ℓ → Bool) {μ : ℂ}
    {v : EuclideanSpace ℂ (orbit w u)} (hv : v ≠ 0)
    (heig : (M w u).toEuclideanLin v = μ • v) (hμ : 2 ≤ ‖μ‖) :
    ‖μ‖ = 2 ∧
      (M₀ w u).toEuclideanLin v = (μ / 2) • v ∧
      (M₁ w u).toEuclideanLin v = (μ / 2) • v := by
  let x : EuclideanSpace ℂ (orbit w u) := (M₀ w u).toEuclideanLin v
  let y : EuclideanSpace ℂ (orbit w u) := (M₁ w u).toEuclideanLin v
  have hxy : x + y = μ • v := by
    change (M₀ w u).toEuclideanLin v + (M₁ w u).toEuclideanLin v = μ • v
    rw [← LinearMap.add_apply, ← map_add, ← M_eq, heig]
  have hx : ‖x‖ = ‖v‖ := norm_M₀_toEuclideanLin w u v
  have hy : ‖y‖ = ‖v‖ := norm_M₁_toEuclideanLin w u v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle : ‖μ‖ ≤ 2 := by
    have hmul : ‖μ‖ * ‖v‖ ≤ 2 * ‖v‖ := by
      calc ‖μ‖ * ‖v‖ = ‖μ • v‖ := (norm_smul μ v).symm
        _ = ‖x + y‖ := by rw [hxy]
        _ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
        _ = 2 * ‖v‖ := by rw [hx, hy]; ring
    nlinarith
  have hnorm : ‖μ‖ = 2 := le_antisymm hle hμ
  have hpar := parallelogram_law_with_norm_mul ℂ x y
  rw [show ‖x + y‖ = 2 * ‖v‖ by rw [hxy, norm_smul, hnorm], hx, hy] at hpar
  have hxeq : x = y := sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp (by linarith)))
  have hxpart : x = (μ / 2) • v := by
    have h2 : (2 : ℂ) • x = μ • v := by
      rw [two_smul]
      conv_lhs => rhs; rw [hxeq]
      exact hxy
    calc x = (1 / 2 : ℂ) • ((2 : ℂ) • x) := by rw [smul_smul]; norm_num
      _ = (μ / 2) • v := by rw [h2, smul_smul]; ring_nf
  have hypart : y = (μ / 2) • v := by rw [← hxeq, hxpart]
  exact ⟨hnorm, hxpart, hypart⟩

/-- Any word reachable by `SWord h w` from a member of `orbit w u` remains in `orbit w u`. -/
lemma SWord_mem_orbit_of_mem {ℓ : ℕ} {w u u' : Fin ℓ → Bool} (h : List Bool)
    (hu' : u' ∈ orbit w u) : SWord h w u' ∈ orbit w u := by
  induction h with
  | nil => simpa [SWord_nil] using hu'
  | cons a h ih => rw [SWord_cons]; exact S_mem_orbit a ih

/-- Iterated action of `M₀` and `M₁` on a common eigenvector `v` along a bit word `h`. -/
lemma MBit_word_apply {ℓ : ℕ} (w u : Fin ℓ → Bool) {c : ℂ}
    {v : EuclideanSpace ℂ (orbit w u)}
    (h₀ : (M₀ w u).toEuclideanLin v = c • v)
    (h₁ : (M₁ w u).toEuclideanLin v = c • v)
    (h : List Bool) (u' : orbit w u) :
    c ^ h.length * v u' =
      (if TWord h w u'.1 then (-1 : ℂ) else 1) *
        v ⟨SWord h w u'.1, SWord_mem_orbit_of_mem h u'.2⟩ := by
  induction h with
  | nil => simp [TWord_nil, SWord_nil]
  | cons a h ih =>
    have ha : (MBit a w u).toEuclideanLin v = c • v := by
      cases a
      · simpa [M₀_eq] using h₀
      · simpa [M₁_eq] using h₁
    let x : orbit w u := ⟨SWord h w u'.1, SWord_mem_orbit_of_mem h u'.2⟩
    have hstep : c * v x =
        (if T a w x.1 then (-1 : ℂ) else 1) * v (SPermOrbit a w u x) := by
      have hx := congr_arg (fun f : EuclideanSpace ℂ (orbit w u) ↦ f x) ha
      dsimp only at hx
      rw [PiLp.smul_apply, smul_eq_mul] at hx
      rw [← hx, MBit_toEuclideanLin_apply]
    have hSP : SPermOrbit a w u x =
        ⟨SWord (a :: h) w u'.1, SWord_mem_orbit_of_mem (a :: h) u'.2⟩ := by
      apply Subtype.ext
      dsimp only
      rw [SPermOrbit_apply, SWord_cons]
    calc c ^ (a :: h).length * v u'
        = c * (c ^ h.length * v u') := by rw [List.length_cons, pow_succ']; ring
      _ = (if TWord h w u'.1 then (-1 : ℂ) else 1) * (c * v x) := by rw [ih]; ring
      _ = (if TWord h w u'.1 then (-1 : ℂ) else 1) *
            ((if T a w x.1 then (-1 : ℂ) else 1) * v (SPermOrbit a w u x)) := by rw [hstep]
      _ = (if TWord (a :: h) w u'.1 then (-1 : ℂ) else 1) *
            v ⟨SWord (a :: h) w u'.1, SWord_mem_orbit_of_mem (a :: h) u'.2⟩ := by
          rw [hSP, TWord_cons, ← mul_assoc]
          congr 1
          cases T a w x.1 <;> cases TWord h w u'.1 <;> simp

/-- Part (b) of `\label{eigenval-2}`: if `μ` is an eigenvalue of `M(w, u)` with `2 ≤ ‖μ‖` and
eigenvector `v ≠ 0`, then every entry of `v` is nonzero. -/
theorem eigenval_two_entries_ne_zero {ℓ : ℕ} (w u : Fin ℓ → Bool) {μ : ℂ}
    {v : EuclideanSpace ℂ (orbit w u)} (hv : v ≠ 0)
    (heig : (M w u).toEuclideanLin v = μ • v) (hμ : 2 ≤ ‖μ‖) :
    ∀ u' : orbit w u, v u' ≠ 0 := by
  obtain ⟨hnorm, h₀, h₁⟩ := eigenval_two_norm_and_parts w u hv heig hμ
  let u₀ : orbit w u := ⟨u, self_mem_orbit w u⟩
  have hnorm_eq : ∀ u' : orbit w u, ‖v u'‖ = ‖v u₀‖ := fun u' ↦ by
    rcases mem_orbit.mp u'.2 with ⟨h, hh⟩
    have hword := MBit_word_apply w u h₀ h₁ h u₀
    rw [show (⟨SWord h w u₀.1, SWord_mem_orbit_of_mem h u₀.2⟩ : orbit w u) = u' from
      Subtype.ext hh] at hword
    have hn := congr_arg norm hword
    have hμ2 : ‖μ / 2‖ = 1 := by rw [norm_div, hnorm]; norm_num
    have hsign : ‖if TWord h w u₀.1 then (-1 : ℂ) else 1‖ = 1 := by
      cases TWord h w u₀.1 <;> simp
    rw [norm_mul, norm_pow, hμ2, one_pow, one_mul, norm_mul, hsign, one_mul] at hn
    exact hn.symm
  have hu₀_ne : v u₀ ≠ 0 := fun h0 ↦ hv <| PiLp.ext fun u' ↦ norm_eq_zero.mp <| by
    rw [hnorm_eq u', h0, norm_zero]
  intro u' h0
  exact hu₀_ne <| norm_eq_zero.mp <| by rw [← hnorm_eq u', h0, norm_zero]

/-- Part (c) of `\label{eigenval-2}`: if in addition `S a w u = u` and `T a w u = false` for
some `a : Bool`, then `μ = 2` and `v` is a scalar multiple of a `±1`-valued vector on
`orbit w u`. -/
theorem eigenval_two_fixed {ℓ : ℕ} (w u : Fin ℓ → Bool) {μ : ℂ}
    {v : EuclideanSpace ℂ (orbit w u)} (hv : v ≠ 0)
    (heig : (M w u).toEuclideanLin v = μ • v) (hμ : 2 ≤ ‖μ‖)
    (hfix : ∃ a : Bool, S a w u = u ∧ T a w u = false) :
    μ = 2 ∧
      ∃ (c : ℂ) (x : orbit w u → ℂ),
        (∀ u', x u' = 1 ∨ x u' = -1) ∧ ∀ u', v u' = c * x u' := by
  obtain ⟨_, h₀, h₁⟩ := eigenval_two_norm_and_parts w u hv heig hμ
  have hne := eigenval_two_entries_ne_zero w u hv heig hμ
  rcases hfix with ⟨a, hSa, hTa⟩
  let u₀ : orbit w u := ⟨u, self_mem_orbit w u⟩
  have ha : (MBit a w u).toEuclideanLin v = (μ / 2) • v := by
    cases a
    · simpa [M₀_eq] using h₀
    · simpa [M₁_eq] using h₁
  have hfix_apply : (MBit a w u).toEuclideanLin v u₀ = v u₀ := by
    rw [MBit_toEuclideanLin_apply]
    have hSP : SPermOrbit a w u u₀ = u₀ := Subtype.ext (by rw [SPermOrbit_apply]; exact hSa)
    change (if T a w u then (-1 : ℂ) else 1) * v (SPermOrbit a w u u₀) = v u₀
    rw [hTa, hSP]
    simp
  have hμ2 : μ / 2 = 1 := mul_right_cancel₀ (hne u₀) <| by
    have hx := congr_arg (fun f : EuclideanSpace ℂ (orbit w u) ↦ f u₀) ha
    dsimp only at hx
    rw [PiLp.smul_apply, smul_eq_mul] at hx
    rw [← hx, hfix_apply, one_mul]
  have hμeq : μ = 2 := by linear_combination 2 * hμ2
  subst hμeq
  have h₀' : (M₀ w u).toEuclideanLin v = (1 : ℂ) • v := by
    simpa [show ((2 : ℂ) / 2) = 1 by norm_num] using h₀
  have h₁' : (M₁ w u).toEuclideanLin v = (1 : ℂ) • v := by
    simpa [show ((2 : ℂ) / 2) = 1 by norm_num] using h₁
  refine ⟨rfl, v u₀, fun u' ↦
      if TWord (Classical.choose (mem_orbit.mp u'.2)) w u then (-1 : ℂ) else 1, ?_, ?_⟩
  · intro u'
    by_cases hT : TWord (Classical.choose (mem_orbit.mp u'.2)) w u = true
    · right; simp [hT]
    · left; simp [hT]
  · intro u'
    let h := Classical.choose (mem_orbit.mp u'.2)
    have hh : SWord h w u = u'.1 := Classical.choose_spec (mem_orbit.mp u'.2)
    have hword := MBit_word_apply w u h₀' h₁' h u₀
    rw [show (⟨SWord h w u₀.1, SWord_mem_orbit_of_mem h u₀.2⟩ : orbit w u) = u' from
      Subtype.ext hh, one_pow, one_mul] at hword
    change v u₀ = (if TWord h w u then (-1 : ℂ) else 1) * v u' at hword
    have hsign : (if TWord (Classical.choose (mem_orbit.mp u'.2)) w u then (-1 : ℂ) else 1) =
        if TWord h w u then (-1 : ℂ) else 1 := rfl
    dsimp only
    rw [hsign]
    cases hT : TWord h w u
    · simp only [hT, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hword ⊢
      exact hword.symm
    · simp only [hT, ↓reduceIte, neg_one_mul, mul_neg_one] at hword ⊢
      linear_combination hword

/-- Remark `\label{imp-remark}`: for `ℓ ≥ 2` and `u = 0^{ℓ-1}1`, choosing `a = !(w_{ℓ-1})`
satisfies `S a w unitLast = unitLast` and `T a w unitLast = false`. -/
theorem unitLast_fixed_and_T_false {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (w : Fin ℓ → Bool) :
    S (!(w ⟨ℓ - 1, by omega⟩)) w unitLast = unitLast ∧
      T (!(w ⟨ℓ - 1, by omega⟩)) w unitLast = false := by
  let a := !(w ⟨ℓ - 1, by omega⟩)
  refine ⟨?_, ?_⟩
  · ext i
    by_cases hi : i.val + 1 < ℓ
    · rw [S_apply_lt a w unitLast hi]
      by_cases hilast : i.val + 1 = ℓ - 1
      · rw [show (⟨i.val + 1, hi⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ from Fin.ext hilast]
        rw [show (w ⟨ℓ - 1, by omega⟩ == a) = false by
          dsimp only [a]; cases w ⟨ℓ - 1, by omega⟩ <;> rfl]
        simp
      · rw [unitLast_apply]
        dsimp only
        rw [decide_eq_false (by omega), Bool.and_false, Bool.false_xor]
    · rw [S_apply_last a w unitLast (by omega)]
  · rw [T_eq_of_pos (by omega), unitLast_apply]
    dsimp only
    rw [decide_eq_false (by omega), Bool.and_false]

/-! ### Signed permutation matrices and permutation cycles -/

/-- The signed permutation matrix associated with permutation `σ` and sign bits `ε`: entry
`(-1)^{ε(i)}` at `(i, σ i)` and `0` elsewhere. -/
def signedPermMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (ε : ι → Bool) :
    Matrix ι ι ℂ :=
  fun i j ↦ if σ i = j then (if ε i then (-1 : ℂ) else 1) else 0

lemma signedPermMatrix_apply {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (i j : ι) :
    signedPermMatrix σ ε i j = if σ i = j then (if ε i then (-1 : ℂ) else 1) else 0 := by rfl

@[simp]
lemma signedPermMatrix_apply_self {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (i : ι) :
    signedPermMatrix σ ε i (σ i) = if ε i then (-1 : ℂ) else 1 := by
  simp [signedPermMatrix]

lemma signedPermMatrix_apply_ne {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) {i j : ι} (h : σ i ≠ j) :
    signedPermMatrix σ ε i j = 0 := by
  simp [signedPermMatrix, h]

/-- Predicate asserting that `A` is a signed permutation matrix (`signedPermMatrix σ ε`). -/
def IsSignedPermMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∃ (σ : Equiv.Perm ι) (ε : ι → Bool), A = signedPermMatrix σ ε

lemma isSignedPermMatrix_iff {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    IsSignedPermMatrix A ↔ ∃ (σ : Equiv.Perm ι) (ε : ι → Bool), A = signedPermMatrix σ ε := by
  rfl

/-- Equivalence between `IsSignedPermMatrix` and the Section 4 characterization: entries in
`{0, 1, -1}` with a unique nonzero entry in every row and every column. -/
theorem isSignedPermMatrix_iff_row_col_unique {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    IsSignedPermMatrix A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧
        (∀ i, ∃! j, A i j ≠ 0) ∧
        (∀ j, ∃! i, A i j ≠ 0) := by
  constructor
  · rintro ⟨σ, ε, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨σ i, ?_, fun j hj ↦ ?_⟩,
      fun j ↦ ⟨σ.symm j, ?_, fun i hi ↦ ?_⟩⟩
    · rw [signedPermMatrix_apply]
      split_ifs <;> simp
    · dsimp only
      rw [signedPermMatrix_apply_self]
      cases ε i <;> norm_num
    · by_contra hne; exact hj (signedPermMatrix_apply_ne σ ε (Ne.symm hne))
    · have h : signedPermMatrix σ ε (σ.symm j) j = if ε (σ.symm j) then (-1 : ℂ) else 1 := by
        simpa using signedPermMatrix_apply_self σ ε (σ.symm j)
      dsimp only
      rw [h]; cases ε (σ.symm j) <;> norm_num
    · have heq : σ i = j := by by_contra hne; exact hi (signedPermMatrix_apply_ne σ ε hne)
      rw [← heq, σ.symm_apply_apply]
  · rintro ⟨hent, hrow, hcol⟩
    choose f hf_ne hf_uniq using hrow
    choose g hg_ne hg_uniq using hcol
    have hinj : Function.Injective f := fun i₁ i₂ hfeq ↦
      (hg_uniq (f i₁) i₁ (hf_ne i₁)).trans (hg_uniq (f i₁) i₂ (by rw [hfeq]; exact hf_ne i₂)).symm
    let σ : Equiv.Perm ι := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)
    let ε : ι → Bool := fun i ↦ decide (A i (σ i) = -1)
    refine ⟨σ, ε, ?_⟩
    ext i j
    rw [signedPermMatrix_apply]
    by_cases hij : σ i = j
    · subst hij
      rcases hent i (σ i) with h0 | h1 | hm1
      · exact absurd h0 (hf_ne i)
      · have hdec : ε i = false := by simp [ε, h1]; norm_num
        simp [h1, hdec]
      · have hdec : ε i = true := by simp [ε, hm1]
        simp [hm1, hdec]
    · have hj0 : A i j = 0 := by
        by_contra hne
        exact hij (hf_uniq i j hne).symm
      simp [hij, hj0]

/-- `MBit a w u` equals the signed permutation matrix of `SPermOrbit a w u` and `T a w`. -/
lemma MBit_eq_signedPermMatrix {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    MBit a w u = signedPermMatrix (SPermOrbit a w u) (fun u' ↦ T a w u'.1) := by
  ext u' u''
  rw [MBit_apply, signedPermMatrix_apply]
  have heq : (S a w u'.1 = u''.1) ↔ (SPermOrbit a w u u' = u'') := by
    rw [Subtype.ext_iff, SPermOrbit_apply]
  by_cases h : SPermOrbit a w u u' = u''
  · simp [h, heq.mpr h]
  · have hs : S a w u'.1 ≠ u''.1 := fun hs' ↦ h (heq.mp hs')
    simp [h, hs]

theorem isSignedPermMatrix_MBit {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    IsSignedPermMatrix (MBit a w u) :=
  ⟨SPermOrbit a w u, fun u' ↦ T a w u'.1, MBit_eq_signedPermMatrix a w u⟩

private lemma signedPermMatrix_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (v : EuclideanSpace ℂ ι) (i : ι) :
    (signedPermMatrix σ ε).toEuclideanLin v i =
      (if ε i then (-1 : ℂ) else 1) * v (σ i) := by
  change Matrix.mulVec (signedPermMatrix σ ε) v.ofLp i = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ i)]
  · rw [signedPermMatrix_apply_self]
  · intro j _ hne; rw [signedPermMatrix_apply_ne σ ε hne.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The cycle (orbit) of `i` under a permutation `σ` of a finite type `ι`. -/
noncomputable def permCycle {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) : Finset ι := by
  classical
  exact { j : ι | ∃ n : ℕ, (σ ^ n) i = j }.toFinset

lemma mem_permCycle {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {i j : ι} :
    j ∈ permCycle σ i ↔ ∃ n : ℕ, (σ ^ n) i = j := by
  classical
  simp [permCycle]

@[simp]
lemma self_mem_permCycle {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    i ∈ permCycle σ i :=
  mem_permCycle.mpr ⟨0, by simp⟩

lemma pow_mem_permCycle {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) (n : ℕ) :
    (σ ^ n) i ∈ permCycle σ i :=
  mem_permCycle.mpr ⟨n, rfl⟩

lemma permCycle_nonempty {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    (permCycle σ i).Nonempty :=
  ⟨i, self_mem_permCycle σ i⟩

lemma permCycle_card_pos {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    0 < (permCycle σ i).card :=
  Finset.card_pos.mpr (permCycle_nonempty σ i)

private lemma exists_pos_pow_eq_self {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) (i : ι) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) i = i := by
  let := Fintype.ofFinite ι
  let f : Fin (Fintype.card ι + 1) → ι := fun n ↦ (σ ^ n.val) i
  obtain ⟨a, b, hab, hval⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · refine ⟨b.val - a.val, by omega, (σ ^ a.val).injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    exact hval.symm
  · refine ⟨a.val - b.val, by omega, (σ ^ b.val).injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    exact hval

private noncomputable def cycleOrder {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) (i : ι) : ℕ := by
  classical
  exact Nat.find (exists_pos_pow_eq_self σ i)

private lemma cycleOrder_pos {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) (i : ι) :
    0 < cycleOrder σ i := by
  classical
  exact (Nat.find_spec (exists_pos_pow_eq_self σ i)).1

private lemma pow_cycleOrder {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) (i : ι) :
    (σ ^ cycleOrder σ i) i = i := by
  classical
  exact (Nat.find_spec (exists_pos_pow_eq_self σ i)).2

private lemma pow_mod_cycleOrder {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) (i : ι) (n : ℕ) :
    (σ ^ n) i = (σ ^ (n % cycleOrder σ i)) i := by
  have hmul : ∀ q : ℕ, (σ ^ (cycleOrder σ i * q)) i = i := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_cycleOrder, ih]
  have hdiv : cycleOrder σ i * (n / cycleOrder σ i) + n % cycleOrder σ i = n :=
    Nat.div_add_mod n (cycleOrder σ i)
  conv_lhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]

private lemma permCycle_pow_bij {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    Function.Bijective (fun q : Fin (cycleOrder σ i) ↦
      (⟨(σ ^ q.val) i, pow_mem_permCycle σ i q.val⟩ : permCycle σ i)) := by
  classical
  refine ⟨fun a b hab ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · have hval : (σ ^ a.val) i = (σ ^ b.val) i := congrArg Subtype.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Nat.find_min (exists_pos_pow_eq_self σ i)
        (show b.val - a.val < cycleOrder σ i by omega)
        ⟨by omega, (σ ^ a.val).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]; exact hval.symm⟩
    · exact Nat.find_min (exists_pos_pow_eq_self σ i)
        (show a.val - b.val < cycleOrder σ i by omega)
        ⟨by omega, (σ ^ b.val).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]; exact hval⟩
  · rcases mem_permCycle.mp hj with ⟨n, rfl⟩
    exact ⟨⟨n % cycleOrder σ i, Nat.mod_lt n (cycleOrder_pos σ i)⟩,
      Subtype.ext (pow_mod_cycleOrder σ i n).symm⟩

private lemma cycleOrder_eq_card {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    cycleOrder σ i = (permCycle σ i).card := by
  simpa using Fintype.card_of_bijective (permCycle_pow_bij σ i)

theorem pow_card_permCycle {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    (σ ^ (permCycle σ i).card) i = i := by
  rw [← cycleOrder_eq_card]
  exact pow_cycleOrder σ i

/-- Canonical enumeration `Fin (permCycle σ i).card ≃ permCycle σ i` mapping `q ↦ (σ ^ q) i`. -/
noncomputable def permCycleEquiv {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    Fin (permCycle σ i).card ≃ permCycle σ i :=
  (finCongr (cycleOrder_eq_card σ i).symm).trans
    (Equiv.ofBijective _ (permCycle_pow_bij σ i))

@[simp]
lemma permCycleEquiv_apply_val {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι)
    (q : Fin (permCycle σ i).card) :
    (permCycleEquiv σ i q).1 = (σ ^ q.val) i := by rfl

theorem pow_inj_lt_permCycle_card {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι)
    {a b : ℕ} (ha : a < (permCycle σ i).card) (hb : b < (permCycle σ i).card)
    (heq : (σ ^ a) i = (σ ^ b) i) : a = b := by
  have h : permCycleEquiv σ i ⟨a, ha⟩ = permCycleEquiv σ i ⟨b, hb⟩ :=
    Subtype.ext (by simp only [permCycleEquiv_apply_val]; exact heq)
  exact congrArg Fin.val ((permCycleEquiv σ i).injective h)

theorem pow_ne_self_of_lt_permCycle_card {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι)
    {m : ℕ} (hm0 : 0 < m) (hm : m < (permCycle σ i).card) : (σ ^ m) i ≠ i := by
  intro heq
  have h := pow_inj_lt_permCycle_card σ i hm (permCycle_card_pos σ i) (by simpa using heq)
  omega

theorem permCycle_eq_of_mem {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {i j : ι}
    (hj : j ∈ permCycle σ i) : permCycle σ j = permCycle σ i := by
  rcases mem_permCycle.mp hj with ⟨a, rfl⟩
  have hk : 0 < (permCycle σ i).card := permCycle_card_pos σ i
  ext x
  simp only [mem_permCycle]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b + a, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨n, rfl⟩
    let r := a % (permCycle σ i).card
    have hpow_a : (σ ^ a) i = (σ ^ r) i := by
      simp only [r]
      rw [← cycleOrder_eq_card]
      exact pow_mod_cycleOrder σ i a
    have hr : r < (permCycle σ i).card := Nat.mod_lt a hk
    refine ⟨n + ((permCycle σ i).card - r), ?_⟩
    rw [hpow_a, ← Equiv.Perm.mul_apply, ← pow_add,
      show n + ((permCycle σ i).card - r) + r = n + (permCycle σ i).card by omega,
      pow_add, Equiv.Perm.mul_apply, pow_card_permCycle]

@[simp]
theorem permCycle_apply {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    permCycle σ (σ i) = permCycle σ i :=
  permCycle_eq_of_mem (mem_permCycle.mpr ⟨1, by simp⟩)

@[simp]
theorem apply_mem_permCycle_iff {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i j : ι) :
    σ j ∈ permCycle σ i ↔ j ∈ permCycle σ i := by
  constructor
  · intro h
    have h1 : permCycle σ (σ j) = permCycle σ i := permCycle_eq_of_mem h
    rw [permCycle_apply] at h1
    rw [← h1]
    exact self_mem_permCycle σ j
  · rintro h
    rcases mem_permCycle.mp h with ⟨n, rfl⟩
    exact mem_permCycle.mpr ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

/-- A permutation `σ` is cyclic (`IsCyclicPerm σ`) if `ι` is nonempty and forms a single cycle
under nonnegative powers of `σ`. -/
def IsCyclicPerm {ι : Type*} (σ : Equiv.Perm ι) : Prop :=
  Nonempty ι ∧ ∀ i j : ι, ∃ n : ℕ, (σ ^ n) i = j

lemma isCyclicPerm_iff {ι : Type*} (σ : Equiv.Perm ι) :
    IsCyclicPerm σ ↔ Nonempty ι ∧ ∀ i j : ι, ∃ n : ℕ, (σ ^ n) i = j := by rfl

theorem permCycle_eq_univ_of_isCyclicPerm {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
    (hcyc : IsCyclicPerm σ) (x₀ : ι) : permCycle σ x₀ = Finset.univ := by
  ext j
  simp only [mem_permCycle, Finset.mem_univ, iff_true]
  exact hcyc.2 x₀ j

/-- Cyclic enumeration `Fin (Fintype.card ι) ≃ ι` induced by `x₀ ↦ (σ ^ q) x₀`. -/
noncomputable def cyclicEquiv {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
    (hcyc : IsCyclicPerm σ) (x₀ : ι) : Fin (Fintype.card ι) ≃ ι :=
  have hcard : (permCycle σ x₀).card = Fintype.card ι := by
    rw [permCycle_eq_univ_of_isCyclicPerm hcyc x₀, Finset.card_univ]
  (finCongr hcard.symm).trans
    ((permCycleEquiv σ x₀).trans
      { toFun := Subtype.val
        invFun := fun j ↦ ⟨j, by rw [permCycle_eq_univ_of_isCyclicPerm hcyc x₀]; simp⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

@[simp]
lemma cyclicEquiv_apply {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
    (hcyc : IsCyclicPerm σ) (x₀ : ι) (q : Fin (Fintype.card ι)) :
    cyclicEquiv hcyc x₀ q = (σ ^ q.val) x₀ := by
  rfl

lemma cyclicEquiv_apply_last {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
    (hcyc : IsCyclicPerm σ) (x₀ : ι) (q : Fin (Fintype.card ι))
    (hq : q.val + 1 = Fintype.card ι) :
    σ (cyclicEquiv hcyc x₀ q) = x₀ := by
  rw [cyclicEquiv_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hq]
  have hpow := pow_card_permCycle σ x₀
  rwa [permCycle_eq_univ_of_isCyclicPerm hcyc x₀, Finset.card_univ] at hpow

/-- Number of `-1` entries (indices with `ε j = true`) in the cycle of `σ` containing `i`. -/
noncomputable def negCountInCycle {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (i : ι) : ℕ :=
  ((permCycle σ i).filter (fun j ↦ ε j = true)).card

lemma negCountInCycle_def {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (i : ι) :
    negCountInCycle σ ε i = ((permCycle σ i).filter (fun j ↦ ε j = true)).card := by rfl

lemma negCountInCycle_eq_of_isCyclicPerm {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
    (hcyc : IsCyclicPerm σ) (ε : ι → Bool) (i : ι) :
    negCountInCycle σ ε i = (Finset.univ.filter (fun j ↦ ε j = true)).card := by
  rw [negCountInCycle_def, permCycle_eq_univ_of_isCyclicPerm hcyc i]

/-! ### Cyclic signed permutation matrices -/

/-- Explicit eigenvalues `ζ_p = exp(i π (2p + |R|) / k)` of a `k × k` cyclic signed permutation
matrix with `|R|` rows having `-1`. -/
noncomputable def cyclicEigenval {ι : Type*} [Fintype ι]
    (ε : ι → Bool) (p : Fin (Fintype.card ι)) : ℂ :=
  (Complex.exp (Real.pi * Complex.I / (Fintype.card ι : ℂ))) ^
    (2 * p.val + (Finset.univ.filter (fun j : ι ↦ ε j = true)).card)

lemma cyclicEigenval_def {ι : Type*} [Fintype ι]
    (ε : ι → Bool) (p : Fin (Fintype.card ι)) :
    cyclicEigenval ε p =
      (Complex.exp (Real.pi * Complex.I / (Fintype.card ι : ℂ))) ^
        (2 * p.val + (Finset.univ.filter (fun j : ι ↦ ε j = true)).card) := by rfl

private noncomputable def cyclicRootVec {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) (z : ℂ) :
    EuclideanSpace ℂ ι :=
  let q := fun j : ι ↦ ((cyclicEquiv hcyc x₀).symm j).val
  (EuclideanSpace.equiv ι ℂ).symm fun j ↦
    (-1 : ℂ) ^ ((Finset.range (Fintype.card ι)).filter
      (fun r ↦ q j ≤ r ∧ ε ((σ ^ r) x₀) = true)).card * z ^ q j

private lemma cyclicRootVec_pow_apply {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) (z : ℂ)
    {q : ℕ} (hq : q < Fintype.card ι) :
    cyclicRootVec σ ε hcyc x₀ z ((σ ^ q) x₀) =
      (-1 : ℂ) ^ ((Finset.range (Fintype.card ι)).filter
        (fun r ↦ q ≤ r ∧ ε ((σ ^ r) x₀) = true)).card * z ^ q := by
  have hsym : ((cyclicEquiv hcyc x₀).symm ((σ ^ q) x₀)) = ⟨q, hq⟩ := by
    apply (cyclicEquiv hcyc x₀).injective
    rw [Equiv.apply_symm_apply, cyclicEquiv_apply]
  change (-1 : ℂ) ^ ((Finset.range (Fintype.card ι)).filter
      (fun r ↦ ((cyclicEquiv hcyc x₀).symm ((σ ^ q) x₀)).val ≤ r ∧
        ε ((σ ^ r) x₀) = true)).card *
      z ^ ((cyclicEquiv hcyc x₀).symm ((σ ^ q) x₀)).val = _
  rw [hsym]

private lemma filter_range_card_succ {k : ℕ} (P : ℕ → Bool) {q : ℕ} (hq : q < k) :
    ((Finset.range k).filter (fun r ↦ q ≤ r ∧ P r = true)).card =
      ((Finset.range k).filter (fun r ↦ q + 1 ≤ r ∧ P r = true)).card +
        if P q = true then 1 else 0 := by
  let s₁ := (Finset.range k).filter (fun r ↦ q ≤ r ∧ P r = true)
  let s₂ := (Finset.range k).filter (fun r ↦ q + 1 ≤ r ∧ P r = true)
  by_cases hPq : P q = true
  · have hEq : s₁ = insert q s₂ := by
      ext r
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hrk, hqr, hPr⟩
        rcases eq_or_lt_of_le hqr with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hrk, hlt, hPr⟩
      · rintro (rfl | ⟨hrk, hqr, hPr⟩)
        · exact ⟨hq, le_rfl, hPq⟩
        · exact ⟨hrk, by omega, hPr⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hPq h]
    change s₁.card = s₂.card + 1
    rw [hEq, Finset.card_insert_of_notMem (by simp [s₂]), add_comm]
  · have hEq : s₁ = s₂ := by
      ext r
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hrk, hqr, hPr⟩
        rcases eq_or_lt_of_le hqr with rfl | hlt
        · exact absurd hPr hPq
        · exact ⟨hrk, hlt, hPr⟩
      · rintro ⟨hrk, hqr, hPr⟩; exact ⟨hrk, by omega, hPr⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPq, add_zero]
    exact congrArg Finset.card hEq

private lemma filter_range_card_last {k : ℕ} (P : ℕ → Bool) {q : ℕ} (hq : q + 1 = k) :
    ((Finset.range k).filter (fun r ↦ q ≤ r ∧ P r = true)).card =
      if P q = true then 1 else 0 := by
  let s := (Finset.range k).filter (fun r ↦ q ≤ r ∧ P r = true)
  by_cases hPq : P q = true
  · have hEq : s = {q} := by
      ext r
      simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hrk, hqr, _⟩ ↦ by omega, by rintro rfl; exact ⟨by omega, le_rfl, hPq⟩⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hPq h]
    change s.card = 1
    rw [hEq, Finset.card_singleton]
  · have hEq : s = ∅ := by
      ext r
      simp only [s, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hrk, hqr, hPr⟩
      have hrq : r = q := by omega
      subst hrq
      exact hPq hPr
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPq]
    change s.card = 0
    rw [hEq, Finset.card_empty]

private lemma filter_range_card_zero {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
    (hcyc : IsCyclicPerm σ) (ε : ι → Bool) (x₀ : ι) :
    ((Finset.range (Fintype.card ι)).filter
      (fun r ↦ 0 ≤ r ∧ ε ((σ ^ r) x₀) = true)).card =
      (Finset.univ.filter (fun y : ι ↦ ε y = true)).card := by
  refine Finset.card_bij (fun r _ ↦ (σ ^ r) x₀) ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have hlt₁ : r₁ < Fintype.card ι := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hlt₂ : r₂ < Fintype.card ι := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have h12 : cyclicEquiv hcyc x₀ ⟨r₁, hlt₁⟩ = cyclicEquiv hcyc x₀ ⟨r₂, hlt₂⟩ := by
      simpa [cyclicEquiv_apply] using heq
    exact congrArg Fin.val ((cyclicEquiv hcyc x₀).injective h12)
  · intro y hy
    let q := (cyclicEquiv hcyc x₀).symm y
    have happ : (σ ^ q.val) x₀ = y := by
      have h := (cyclicEquiv hcyc x₀).apply_symm_apply y
      rwa [cyclicEquiv_apply] at h
    exact ⟨q.val, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr q.isLt, Nat.zero_le _, by
        rw [happ]; exact (Finset.mem_filter.mp hy).2⟩, happ⟩

private lemma cyclicRootVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) (z : ℂ)
    (hz : z ^ Fintype.card ι = (-1 : ℂ) ^ (Finset.univ.filter (fun y : ι ↦ ε y = true)).card) :
    (signedPermMatrix σ ε).toEuclideanLin (cyclicRootVec σ ε hcyc x₀ z) =
      z • cyclicRootVec σ ε hcyc x₀ z := by
  have : Nonempty ι := hcyc.1
  let k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  apply PiLp.ext
  intro j
  obtain ⟨q, rfl⟩ := (cyclicEquiv hcyc x₀).surjective j
  rw [PiLp.smul_apply, smul_eq_mul, signedPermMatrix_toEuclideanLin_apply,
    cyclicEquiv_apply, cyclicRootVec_pow_apply σ ε hcyc x₀ z q.isLt]
  by_cases hq : q.val + 1 < k
  · have hσ : σ ((σ ^ q.val) x₀) = (σ ^ (q.val + 1)) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
    rw [hσ, cyclicRootVec_pow_apply σ ε hcyc x₀ z hq,
      filter_range_card_succ (fun r ↦ ε ((σ ^ r) x₀)) q.isLt, pow_add, pow_succ']
    cases hε : ε ((σ ^ q.val) x₀) <;> simp <;> ring
  · have hqlast : q.val + 1 = k := by omega
    have hσ : σ ((σ ^ q.val) x₀) = (σ ^ 0) x₀ := by
      rw [pow_zero]; exact cyclicEquiv_apply_last hcyc x₀ q hqlast
    rw [hσ, cyclicRootVec_pow_apply σ ε hcyc x₀ z hk,
      filter_range_card_zero hcyc ε x₀, filter_range_card_last (fun r ↦ ε ((σ ^ r) x₀)) hqlast]
    have hzk : z * z ^ q.val = (-1 : ℂ) ^ (Finset.univ.filter (fun y : ι ↦ ε y = true)).card := by
      rw [← pow_succ', hqlast]; exact hz
    calc (if ε ((σ ^ q.val) x₀) then (-1 : ℂ) else 1) *
          ((-1 : ℂ) ^ (Finset.univ.filter (fun y : ι ↦ ε y = true)).card * z ^ 0)
        = (if ε ((σ ^ q.val) x₀) then (-1 : ℂ) else 1) * (z * z ^ q.val) := by
            rw [pow_zero, mul_one, hzk]
      _ = z * ((-1 : ℂ) ^ (if ε ((σ ^ q.val) x₀) = true then 1 else 0) * z ^ q.val) := by
            cases hε : ε ((σ ^ q.val) x₀) <;> simp

/-- Explicit eigenvector `v_p` corresponding to `cyclicEigenval ε p` with base point `x₀`. -/
noncomputable def cyclicEigenvec {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) : EuclideanSpace ℂ ι :=
  cyclicRootVec σ ε hcyc x₀ (cyclicEigenval ε p)

lemma cyclicEigenvec_pow_apply {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) {q : ℕ} (hq : q < Fintype.card ι) :
    cyclicEigenvec σ ε hcyc x₀ p ((σ ^ q) x₀) =
      (-1 : ℂ) ^ ((Finset.range (Fintype.card ι)).filter
        (fun r ↦ q ≤ r ∧ ε ((σ ^ r) x₀) = true)).card *
        (cyclicEigenval ε p) ^ q :=
  cyclicRootVec_pow_apply σ ε hcyc x₀ (cyclicEigenval ε p) hq

lemma cyclicEigenvec_norm_entry {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) (j : ι) :
    ‖cyclicEigenvec σ ε hcyc x₀ p j‖ = 1 := by
  let q := (cyclicEquiv hcyc x₀).symm j
  rw [congr_arg (cyclicEigenvec σ ε hcyc x₀ p) ((cyclicEquiv hcyc x₀).apply_symm_apply j).symm,
    cyclicEquiv_apply, cyclicEigenvec_pow_apply σ ε hcyc x₀ p q.isLt, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, norm_pow, cyclicEigenval_def, norm_pow]
  have hexp : ‖Complex.exp (Real.pi * Complex.I / (Fintype.card ι : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I / (Fintype.card ι : ℂ) =
      ((Real.pi / (Fintype.card ι : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, one_pow, one_pow]

lemma cyclicEigenvec_entry_ne_zero {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) (j : ι) :
    cyclicEigenvec σ ε hcyc x₀ p j ≠ 0 := fun h0 ↦ by
  have hn := cyclicEigenvec_norm_entry σ ε hcyc x₀ p j
  rw [h0, norm_zero] at hn
  norm_num at hn

lemma cyclicEigenvec_ne_zero {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) :
    cyclicEigenvec σ ε hcyc x₀ p ≠ 0 := fun h0 ↦
  cyclicEigenvec_entry_ne_zero σ ε hcyc x₀ p x₀
    (congr_arg (fun v : EuclideanSpace ℂ ι ↦ v x₀) h0)

theorem cyclicEigenval_pow_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (ε : ι → Bool) (p : Fin (Fintype.card ι)) :
    (cyclicEigenval ε p) ^ Fintype.card ι =
      (-1 : ℂ) ^ (Finset.univ.filter (fun j : ι ↦ ε j = true)).card := by
  let k := Fintype.card ι
  let r := (Finset.univ.filter (fun j : ι ↦ ε j = true)).card
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h1 : (Complex.exp (Real.pi * Complex.I / (k : ℂ))) ^ k = -1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (k : ℂ) * (Real.pi * Complex.I / (k : ℂ)) = Real.pi * Complex.I := by
      field_simp [hkC]
    rw [hmul, Complex.exp_pi_mul_I]
  have h2 : (Complex.exp (Real.pi * Complex.I / (k : ℂ))) ^ (2 * k) = 1 := by
    rw [pow_mul', h1, neg_one_sq]
  rw [cyclicEigenval_def, ← pow_mul]
  change (Complex.exp (Real.pi * Complex.I / (k : ℂ))) ^ ((2 * p.val + r) * k) = (-1 : ℂ) ^ r
  rw [add_mul, pow_add, show 2 * p.val * k = (2 * k) * p.val by ring, pow_mul, h2, one_pow,
    one_mul, mul_comm r k, pow_mul, h1]

theorem cyclicEigenvec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) :
    (signedPermMatrix σ ε).toEuclideanLin (cyclicEigenvec σ ε hcyc x₀ p) =
      cyclicEigenval ε p • cyclicEigenvec σ ε hcyc x₀ p := by
  have : Nonempty ι := hcyc.1
  exact cyclicRootVec_eigenvector σ ε hcyc x₀ (cyclicEigenval ε p) (cyclicEigenval_pow_card ε p)

private lemma int_sub_eq_mul_of_lt {k a b : ℕ} {n : ℤ} (ha : a < k) (hb : b < k)
    (h : (a : ℤ) - (b : ℤ) = n * (k : ℤ)) : a = b := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have : n * (k : ℤ) ≤ (-1 : ℤ) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · omega
  · have : (1 : ℤ) * (k : ℤ) ≤ n * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem cyclicEigenval_injective {ι : Type*} [Fintype ι] (ε : ι → Bool) :
    Function.Injective (cyclicEigenval ε) := by
  intro p p' hpp'
  by_cases hk0 : Fintype.card ι = 0
  · exact Fin.elim0 (hk0 ▸ p)
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hk0)
  let k := Fintype.card ι
  let r := (Finset.univ.filter (fun j : ι ↦ ε j = true)).card
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [cyclicEigenval_def, cyclicEigenval_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    Complex.exp_eq_exp_iff_exists_int] at hpp'
  obtain ⟨n, hn⟩ := hpp'
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero
  have hC : ((2 * p.val + r : ℕ) : ℂ) = ((2 * p'.val + r : ℕ) : ℂ) + 2 * (n : ℂ) * (k : ℂ) := by
    apply mul_right_cancel₀ hpiI
    apply mul_right_cancel₀ (inv_ne_zero hkC)
    calc ((2 * p.val + r : ℕ) : ℂ) * (Real.pi * Complex.I) * (k : ℂ)⁻¹
        = ((2 * p.val + r : ℕ) : ℂ) * (Real.pi * Complex.I / (k : ℂ)) := by ring
      _ = ((2 * p'.val + r : ℕ) : ℂ) * (Real.pi * Complex.I / (k : ℂ)) +
            (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = (((2 * p'.val + r : ℕ) : ℂ) + 2 * (n : ℂ) * (k : ℂ)) *
            (Real.pi * Complex.I) * (k : ℂ)⁻¹ := by
          field_simp [hkC]
  have hZ : (2 * (p.val : ℤ) + (r : ℤ)) = (2 * (p'.val : ℤ) + (r : ℤ)) + 2 * (n * (k : ℤ)) := by
    have hZ' : (2 * (p.val : ℤ) + (r : ℤ)) = (2 * (p'.val : ℤ) + (r : ℤ)) + 2 * n * (k : ℤ) := by
      exact_mod_cast hC
    linarith
  have hsub : (p.val : ℤ) - (p'.val : ℤ) = n * (k : ℤ) := by linarith
  exact Fin.ext (int_sub_eq_mul_of_lt p.isLt p'.isLt hsub)

theorem cyclicEigenvec_orthogonal {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    {p p' : Fin (Fintype.card ι)} (hpp' : p ≠ p') :
    inner ℂ (cyclicEigenvec σ ε hcyc x₀ p) (cyclicEigenvec σ ε hcyc x₀ p') = 0 := by
  have : Nonempty ι := hcyc.1
  let k := Fintype.card ι
  let rCard := (Finset.univ.filter (fun y : ι ↦ ε y = true)).card
  let η := Complex.exp (2 * Real.pi * Complex.I * ((p'.val : ℂ) - (p.val : ℂ)) / (k : ℂ))
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hη_pow : η ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I * ((p'.val : ℂ) - (p.val : ℂ)) / (k : ℂ)) =
        (((p'.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hk0]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hη_ne : η ≠ 1 := fun h1 ↦ by
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hC : ((p'.val : ℂ) - (p.val : ℂ)) = (n : ℂ) * (k : ℂ) := by
      apply mul_right_cancel₀ h2piI
      apply mul_right_cancel₀ (inv_ne_zero hk0)
      calc ((p'.val : ℂ) - (p.val : ℂ)) * (2 * Real.pi * Complex.I) * (k : ℂ)⁻¹
          = 2 * Real.pi * Complex.I * ((p'.val : ℂ) - (p.val : ℂ)) / (k : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = ((n : ℂ) * (k : ℂ)) * (2 * Real.pi * Complex.I) * (k : ℂ)⁻¹ := by
            field_simp [hk0]
    have hZ : (p'.val : ℤ) - (p.val : ℤ) = n * (k : ℤ) := by exact_mod_cast hC
    exact hpp' (Fin.ext (int_sub_eq_mul_of_lt p'.isLt p.isLt hZ).symm)
  rw [PiLp.inner_apply, ← Equiv.sum_comp (cyclicEquiv hcyc x₀)]
  have hreidx :
      ∑ q : Fin k, inner ℂ (cyclicEigenvec σ ε hcyc x₀ p (cyclicEquiv hcyc x₀ q))
          (cyclicEigenvec σ ε hcyc x₀ p' (cyclicEquiv hcyc x₀ q)) =
        ∑ q : Fin k, η ^ q.val := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [cyclicEquiv_apply, RCLike.inner_apply',
      cyclicEigenvec_pow_apply σ ε hcyc x₀ p q.isLt,
      cyclicEigenvec_pow_apply σ ε hcyc x₀ p' q.isLt,
      cyclicEigenval_def, cyclicEigenval_def]
    let cCnt := ((Finset.range k).filter
      (fun r ↦ q.val ≤ r ∧ ε ((σ ^ r) x₀) = true)).card
    have hneg1 : starRingEnd ℂ ((-1 : ℂ) ^ cCnt) = (-1 : ℂ) ^ cCnt := by
      rw [map_pow, map_neg, map_one]
    have hneg2 : ((-1 : ℂ) ^ cCnt) * ((-1 : ℂ) ^ cCnt) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hexp_star :
        starRingEnd ℂ (((Complex.exp (Real.pi * Complex.I / (k : ℂ))) ^
          (2 * p.val + rCard)) ^ q.val) =
          Complex.exp (-((q.val : ℂ) * ((2 * p.val + rCard : ℕ) : ℂ) *
            (Real.pi * Complex.I / (k : ℂ)))) := by
      rw [← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [map_mul, hneg1, hexp_star, ← pow_mul, ← Complex.exp_nat_mul]
    calc ((-1 : ℂ) ^ cCnt * Complex.exp (-((q.val : ℂ) * ((2 * p.val + rCard : ℕ) : ℂ) *
            (Real.pi * Complex.I / (k : ℂ))))) *
          ((-1 : ℂ) ^ cCnt * Complex.exp ((((2 * p'.val + rCard) * q.val : ℕ) : ℂ) *
            (Real.pi * Complex.I / (k : ℂ))))
        = (((-1 : ℂ) ^ cCnt) * ((-1 : ℂ) ^ cCnt)) *
            (Complex.exp (-((q.val : ℂ) * ((2 * p.val + rCard : ℕ) : ℂ) *
              (Real.pi * Complex.I / (k : ℂ)))) *
             Complex.exp ((((2 * p'.val + rCard) * q.val : ℕ) : ℂ) *
              (Real.pi * Complex.I / (k : ℂ)))) := by ring
      _ = η ^ q.val := by
          rw [hneg2, one_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
          congr 1
          push_cast; ring
  rw [hreidx, Fin.sum_univ_eq_sum_range (fun n ↦ η ^ n) k, geom_sum_eq hη_ne, hη_pow, sub_self,
    zero_div]

private lemma norm_cyclicEigenvec {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) :
    ‖cyclicEigenvec σ ε hcyc x₀ p‖ = √(Fintype.card ι : ℝ) := by
  have hsq : ‖cyclicEigenvec σ ε hcyc x₀ p‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [cyclicEigenvec_norm_entry, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Orthonormal eigenbasis of `EuclideanSpace ℂ ι` for the cyclic signed permutation matrix
`signedPermMatrix σ ε`. -/
noncomputable def cyclicEigenbasis {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) :
    OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) :=
  let e : Fin (Fintype.card ι) → EuclideanSpace ℂ ι := fun p ↦
    ((1 / √(Fintype.card ι : ℝ) : ℝ) : ℂ) • cyclicEigenvec σ ε hcyc x₀ p
  have hk : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by
    have : Nonempty ι := hcyc.1
    exact Fintype.card_pos)
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro p p'
    by_cases hpp' : p = p'
    · subst hpp'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, norm_cyclicEigenvec σ ε hcyc x₀ p]
      simp only [Complex.coe_algebraMap, Complex.conj_ofReal]
      have hsq : √(Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hk.le
      have hne : (√(Fintype.card ι : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
      push_cast
      rw [← Complex.ofReal_pow, hsq]
      field_simp [hne]
      norm_cast
      exact hsq.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpp', inner_smul_left, inner_smul_right,
        cyclicEigenvec_orthogonal σ ε hcyc x₀ hpp', mul_zero, mul_zero]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    have hcard : Fintype.card (Fin (Fintype.card ι)) = Module.finrank ℂ (EuclideanSpace ℂ ι) := by
      rw [Fintype.card_fin, finrank_euclideanSpace]
    exact le_of_eq
      (LinearIndependent.span_eq_top_of_card_eq_finrank' hon.linearIndependent hcard).symm
  OrthonormalBasis.mk hon hspan

lemma cyclicEigenbasis_apply_eq_smul {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) :
    cyclicEigenbasis σ ε hcyc x₀ p =
      ((1 / √(Fintype.card ι : ℝ) : ℝ) : ℂ) • cyclicEigenvec σ ε hcyc x₀ p := by
  dsimp only [cyclicEigenbasis]
  rw [OrthonormalBasis.coe_mk]

lemma cyclicEigenbasis_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (p : Fin (Fintype.card ι)) :
    (signedPermMatrix σ ε).toEuclideanLin (cyclicEigenbasis σ ε hcyc x₀ p) =
      cyclicEigenval ε p • cyclicEigenbasis σ ε hcyc x₀ p := by
  rw [cyclicEigenbasis_apply_eq_smul, map_smul, cyclicEigenvec_eigenvector, smul_smul,
    smul_smul, mul_comm]

theorem sign_cyclic_hasEigenvalue_cyclicEigenval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ)
    (p : Fin (Fintype.card ι)) :
    Module.End.HasEigenvalue (signedPermMatrix σ ε).toEuclideanLin (cyclicEigenval ε p) :=
  let x₀ : ι := Classical.choice hcyc.1
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rw [Module.End.mem_eigenspace_iff]; exact cyclicEigenbasis_eigenvector σ ε hcyc x₀ p,
      (cyclicEigenbasis σ ε hcyc x₀).orthonormal.ne_zero p⟩

theorem sign_cyclic_eigenvalue_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (μ : ℂ) :
    Module.End.HasEigenvalue (signedPermMatrix σ ε).toEuclideanLin μ ↔
      ∃ p : Fin (Fintype.card ι), μ = cyclicEigenval ε p := by
  constructor
  · intro hμ
    rcases hμ.exists_hasEigenvector with ⟨w, hw⟩
    let x₀ : ι := Classical.choice hcyc.1
    let b := cyclicEigenbasis σ ε hcyc x₀
    have hw_rep : w = ∑ q, inner ℂ (b q) w • b q := (b.sum_repr' w).symm
    have hnonzero : ∃ p, inner ℂ (b p) w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw.2 <| hw_rep.trans <| Finset.sum_eq_zero fun q _ ↦ by rw [hall q, zero_smul]
    obtain ⟨p, hp⟩ := hnonzero
    have hleft : inner ℂ (b p) ((signedPermMatrix σ ε).toEuclideanLin w) =
        inner ℂ (b p) w * cyclicEigenval ε p := by
      conv_lhs => rhs; rw [hw_rep]
      rw [map_sum, inner_sum]
      refine (Finset.sum_eq_single p (fun q _ hqp ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · rw [map_smul, cyclicEigenbasis_eigenvector σ ε hcyc x₀, smul_smul, inner_smul_right,
          orthonormal_iff_ite.mp b.orthonormal p q,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hqp.symm), mul_zero]
      · rw [map_smul, cyclicEigenbasis_eigenvector σ ε hcyc x₀, smul_smul, inner_smul_right,
          orthonormal_iff_ite.mp b.orthonormal p p,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    have hright : inner ℂ (b p) (μ • w) = inner ℂ (b p) w * μ := by
      rw [inner_smul_right, mul_comm]
    exact ⟨p, mul_left_cancel₀ hp <| by rw [← hright, ← hw.apply_eq_smul, hleft]⟩
  · rintro ⟨p, rfl⟩
    exact sign_cyclic_hasEigenvalue_cyclicEigenval σ ε hcyc p

/-- Exact spectral characterization of a cyclic signed permutation matrix: it has `|ι|` distinct
eigenvalues consisting precisely of the
values `cyclicEigenval ε p`. -/
theorem sign_cyclic_eigenvalues_distinct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) :
    (∃ s : Finset ℂ, s.card = Fintype.card ι ∧
        ∀ μ ∈ s, Module.End.HasEigenvalue (signedPermMatrix σ ε).toEuclideanLin μ) ∧
      (∀ μ, Module.End.HasEigenvalue (signedPermMatrix σ ε).toEuclideanLin μ ↔
        ∃ p : Fin (Fintype.card ι), μ = cyclicEigenval ε p) := by
  refine ⟨⟨Finset.univ.image (cyclicEigenval ε), ?_, ?_⟩,
    fun μ ↦ sign_cyclic_eigenvalue_iff σ ε hcyc μ⟩
  · rw [Finset.card_image_of_injective _ (cyclicEigenval_injective ε), Finset.card_univ,
      Fintype.card_fin]
  · intro μ hμ
    rcases Finset.mem_image.mp hμ with ⟨p, _, rfl⟩
    exact sign_cyclic_hasEigenvalue_cyclicEigenval σ ε hcyc p

theorem sign_cyclic_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) :
    (signedPermMatrix σ ε).charpoly =
      ∏ p : Fin (Fintype.card ι), (Polynomial.X - Polynomial.C (cyclicEigenval ε p)) := by
  let x₀ : ι := Classical.choice hcyc.1
  let b := cyclicEigenbasis σ ε hcyc x₀
  have h1 : (signedPermMatrix σ ε).charpoly =
      (signedPermMatrix σ ε).toEuclideanLin.charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.charpoly_toLin (signedPermMatrix σ ε)
      (EuclideanSpace.basisFun ι ℂ).toBasis).symm
  have h2 : (signedPermMatrix σ ε).toEuclideanLin.charpoly =
      (LinearMap.toMatrix b.toBasis b.toBasis (signedPermMatrix σ ε).toEuclideanLin).charpoly :=
    (LinearMap.charpoly_toMatrix _ b.toBasis).symm
  have hmat :
      LinearMap.toMatrix b.toBasis b.toBasis (signedPermMatrix σ ε).toEuclideanLin =
        Matrix.diagonal (cyclicEigenval ε) := by
    ext i j
    have heig : (signedPermMatrix σ ε).toEuclideanLin (b.toBasis j) =
        cyclicEigenval ε j • b.toBasis j := by
      rw [OrthonormalBasis.coe_toBasis]
      exact cyclicEigenbasis_eigenvector σ ε hcyc x₀ j
    rw [LinearMap.toMatrix_apply, heig, map_smul, Finsupp.smul_apply, smul_eq_mul,
      b.toBasis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [h1, h2, hmat, Matrix.charpoly_diagonal]

theorem sign_cyclic_charpoly_separable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) :
    (signedPermMatrix σ ε).charpoly.Separable := by
  rw [sign_cyclic_charpoly_eq σ ε hcyc, Polynomial.separable_prod_X_sub_C_iff]
  exact cyclicEigenval_injective ε

/-- Explicit `1`-eigenvector of a cyclic signed permutation matrix when the number of `-1` rows
is even (`\label{sign-cyclic-eigenval}` and Section 6 `\label{one-run}`). -/
noncomputable def cyclicOneEigenvector {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) :
    EuclideanSpace ℂ ι :=
  cyclicRootVec σ ε hcyc x₀ 1

lemma cyclicOneEigenvector_pow_apply {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    {q : ℕ} (hq : q < Fintype.card ι) :
    cyclicOneEigenvector σ ε hcyc x₀ ((σ ^ q) x₀) =
      (-1 : ℂ) ^ ((Finset.range (Fintype.card ι)).filter
        (fun r ↦ q ≤ r ∧ ε ((σ ^ r) x₀) = true)).card := by
  rw [cyclicOneEigenvector, cyclicRootVec_pow_apply σ ε hcyc x₀ 1 hq, one_pow, mul_one]

lemma cyclicOneEigenvector_entry_pm_one {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) (j : ι) :
    cyclicOneEigenvector σ ε hcyc x₀ j = 1 ∨
      cyclicOneEigenvector σ ε hcyc x₀ j = -1 := by
  let q := (cyclicEquiv hcyc x₀).symm j
  rw [congr_arg (cyclicOneEigenvector σ ε hcyc x₀) ((cyclicEquiv hcyc x₀).apply_symm_apply j).symm,
    cyclicEquiv_apply, cyclicOneEigenvector_pow_apply σ ε hcyc x₀ q.isLt]
  exact neg_one_pow_eq_or ℂ _

lemma cyclicOneEigenvector_entry_ne_zero {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) (j : ι) :
    cyclicOneEigenvector σ ε hcyc x₀ j ≠ 0 := by
  rcases cyclicOneEigenvector_entry_pm_one σ ε hcyc x₀ j with h | h <;> rw [h] <;> norm_num

lemma cyclicOneEigenvector_ne_zero {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι) :
    cyclicOneEigenvector σ ε hcyc x₀ ≠ 0 := fun h0 ↦
  cyclicOneEigenvector_entry_ne_zero σ ε hcyc x₀ x₀
    (congr_arg (fun v : EuclideanSpace ℂ ι ↦ v x₀) h0)

theorem cyclicOneEigenvector_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    (heven : Even (Finset.univ.filter (fun j : ι ↦ ε j = true)).card) :
    (signedPermMatrix σ ε).toEuclideanLin (cyclicOneEigenvector σ ε hcyc x₀) =
      cyclicOneEigenvector σ ε hcyc x₀ := by
  rw [cyclicOneEigenvector]
  conv_rhs => rw [← one_smul ℂ (cyclicRootVec σ ε hcyc x₀ 1)]
  exact cyclicRootVec_eigenvector σ ε hcyc x₀ 1 (by rw [one_pow, heven.neg_one_pow])

lemma cyclicEigenvec_eq_cyclicOneEigenvector {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) (x₀ : ι)
    {p : Fin (Fintype.card ι)} (hp : cyclicEigenval ε p = 1) :
    cyclicEigenvec σ ε hcyc x₀ p = cyclicOneEigenvector σ ε hcyc x₀ := by
  rw [cyclicEigenvec, hp, cyclicOneEigenvector]

/-- Second part of `\label{sign-cyclic-eigenval}`: a cyclic signed permutation matrix has
eigenvalue `1` if and only if it has an even number of `-1` entries. -/
theorem sign_cyclic_hasEigenvalue_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (hcyc : IsCyclicPerm σ) :
    Module.End.HasEigenvalue (signedPermMatrix σ ε).toEuclideanLin 1 ↔
      Even (Finset.univ.filter (fun j : ι ↦ ε j = true)).card := by
  have : Nonempty ι := hcyc.1
  constructor
  · intro h1
    rw [sign_cyclic_eigenvalue_iff σ ε hcyc 1] at h1
    rcases h1 with ⟨p, hp⟩
    have hpow := cyclicEigenval_pow_card ε p
    rw [← hp, one_pow] at hpow
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hpow
    norm_num at hpow
  · intro heven
    let x₀ : ι := Classical.choice hcyc.1
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, one_smul]
          exact cyclicOneEigenvector_eigenvector σ ε hcyc x₀ heven,
        cyclicOneEigenvector_ne_zero σ ε hcyc x₀⟩

/-! ### General signed permutation matrices -/

private noncomputable def restrictPermToCycle {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (i : ι) : Equiv.Perm (permCycle σ i) :=
  { toFun := fun x ↦ ⟨σ x.1, (apply_mem_permCycle_iff σ i x.1).mpr x.2⟩
    invFun := fun x ↦ ⟨σ.symm x.1,
      (apply_mem_permCycle_iff σ i (σ.symm x.1)).mp (by simp [x.2])⟩
    left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }

private lemma isCyclicPerm_restrictPermToCycle {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (i : ι) : IsCyclicPerm (restrictPermToCycle σ i) := by
  refine ⟨⟨⟨i, self_mem_permCycle σ i⟩⟩, fun x y ↦ ?_⟩
  have hpow : ∀ (z : permCycle σ i) (n : ℕ),
      ((restrictPermToCycle σ i ^ n) z).1 = (σ ^ n) z.1 := fun z n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change σ ((restrictPermToCycle σ i ^ n) z).1 = σ ((σ ^ n) z.1)
      rw [ih]
  rcases mem_permCycle.mp (by rw [permCycle_eq_of_mem x.2]; exact y.2) with ⟨n, hn⟩
  exact ⟨n, Subtype.ext (by rw [hpow, hn])⟩

private lemma negCountInCycle_restrictPerm {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (i : ι) :
    (Finset.univ.filter (fun x : permCycle σ i ↦ ε x.1 = true)).card =
      negCountInCycle σ ε i := by
  rw [negCountInCycle_def]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ heq
    exact Subtype.ext heq
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz1, hz2⟩
    exact ⟨⟨z, hz1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩, rfl⟩

private noncomputable def cycleOneVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (C : Finset ι) (j : ι) : ℂ := by
  classical
  exact if hC : ∃ i : ι, C = permCycle σ i then
    if hj : j ∈ C then
      let i₀ := Classical.choose hC
      have hi₀ : C = permCycle σ i₀ := Classical.choose_spec hC
      cyclicOneEigenvector (restrictPermToCycle σ i₀) (fun x ↦ ε x.1)
        (isCyclicPerm_restrictPermToCycle σ i₀) ⟨i₀, self_mem_permCycle σ i₀⟩ ⟨j, hi₀ ▸ hj⟩
    else 0
  else 0

private lemma cycleOneVec_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) (heven : ∀ i : ι, Even (negCountInCycle σ ε i))
    (i : ι) {j : ι} (hj : j ∈ permCycle σ i) :
    cycleOneVec σ ε (permCycle σ i) j ≠ 0 ∧
      (if ε j then (-1 : ℂ) else 1) * cycleOneVec σ ε (permCycle σ i) (σ j) =
        cycleOneVec σ ε (permCycle σ i) j := by
  classical
  have hC : ∃ i' : ι, permCycle σ i = permCycle σ i' := ⟨i, rfl⟩
  let i₀ := Classical.choose hC
  have hi₀ : permCycle σ i = permCycle σ i₀ := Classical.choose_spec hC
  let σC := restrictPermToCycle σ i₀
  let εC : permCycle σ i₀ → Bool := fun x ↦ ε x.1
  let hcyc := isCyclicPerm_restrictPermToCycle σ i₀
  let x₀ : permCycle σ i₀ := ⟨i₀, self_mem_permCycle σ i₀⟩
  let v := cyclicOneEigenvector σC εC hcyc x₀
  have hσj : σ j ∈ permCycle σ i := (apply_mem_permCycle_iff σ i j).mpr hj
  have hvj : cycleOneVec σ ε (permCycle σ i) j = v ⟨j, hi₀ ▸ hj⟩ := by
    simp only [cycleOneVec, hC, ↓reduceDIte, hj]; rfl
  have hvσj : cycleOneVec σ ε (permCycle σ i) (σ j) = v ⟨σ j, hi₀ ▸ hσj⟩ := by
    simp only [cycleOneVec, hC, ↓reduceDIte, hσj]; rfl
  have hevenC : Even (Finset.univ.filter (fun x : permCycle σ i₀ ↦ εC x = true)).card := by
    rw [negCountInCycle_restrictPerm]; exact heven i₀
  refine ⟨?_, ?_⟩
  · rw [hvj]; exact cyclicOneEigenvector_entry_ne_zero σC εC hcyc x₀ ⟨j, hi₀ ▸ hj⟩
  · rw [hvj, hvσj]
    have heig := congr_arg (fun w : EuclideanSpace ℂ (permCycle σ i₀) ↦ w ⟨j, hi₀ ▸ hj⟩)
      (cyclicOneEigenvector_eigenvector σC εC hcyc x₀ hevenC)
    change (signedPermMatrix σC εC).toEuclideanLin v ⟨j, hi₀ ▸ hj⟩ = v ⟨j, hi₀ ▸ hj⟩ at heig
    rwa [signedPermMatrix_toEuclideanLin_apply] at heig

/-- Theorem `\label{sign-perm-eigenval}`: a signed permutation matrix has a `1`-eigenvector with
all entries nonzero if and only if every cycle of `σ` contains an even number of `-1` entries. -/
theorem sign_perm_eigenval_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → Bool) :
    (∃ v : EuclideanSpace ℂ ι, (∀ i, v i ≠ 0) ∧
        (signedPermMatrix σ ε).toEuclideanLin v = v) ↔
      ∀ i : ι, Even (negCountInCycle σ ε i) := by
  constructor
  · rintro ⟨v, hne, heig⟩ i
    let σC := restrictPermToCycle σ i
    let εC : permCycle σ i → Bool := fun x ↦ ε x.1
    let vC : EuclideanSpace ℂ (permCycle σ i) :=
      (EuclideanSpace.equiv (permCycle σ i) ℂ).symm fun x ↦ v x.1
    have hvC_ne : vC ≠ 0 := fun h0 ↦ hne i <|
      congr_arg (fun w : EuclideanSpace ℂ (permCycle σ i) ↦ w ⟨i, self_mem_permCycle σ i⟩) h0
    have hvC_eig : (signedPermMatrix σC εC).toEuclideanLin vC = (1 : ℂ) • vC := by
      rw [one_smul]
      apply PiLp.ext
      intro x
      rw [signedPermMatrix_toEuclideanLin_apply]
      have hfull := congr_arg (fun w : EuclideanSpace ℂ ι ↦ w x.1) heig
      rwa [signedPermMatrix_toEuclideanLin_apply] at hfull
    have h1 : Module.End.HasEigenvalue (signedPermMatrix σC εC).toEuclideanLin 1 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨by rw [Module.End.mem_eigenspace_iff]; exact hvC_eig, hvC_ne⟩
    rw [sign_cyclic_hasEigenvalue_one_iff σC εC (isCyclicPerm_restrictPermToCycle σ i),
      negCountInCycle_restrictPerm] at h1
    exact h1
  · intro heven
    let v : EuclideanSpace ℂ ι :=
      (EuclideanSpace.equiv ι ℂ).symm fun j ↦ cycleOneVec σ ε (permCycle σ j) j
    refine ⟨v, fun j ↦ (cycleOneVec_spec σ ε heven j (self_mem_permCycle σ j)).1, ?_⟩
    apply PiLp.ext
    intro j
    rw [signedPermMatrix_toEuclideanLin_apply]
    change (if ε j then (-1 : ℂ) else 1) *
        cycleOneVec σ ε (permCycle σ (σ j)) (σ j) =
      cycleOneVec σ ε (permCycle σ j) j
    rw [permCycle_apply]
    exact (cycleOneVec_spec σ ε heven j (self_mem_permCycle σ j)).2

/-! ### Sufficient conditions for *Properties P* and *Q* -/

/-- Spectral consequence of `\label{odd-minus-1s}`: under the hypotheses of Corollary
`\label{odd-minus-1s}`, every eigenvalue `μ` of `M(w, u)` satisfies `‖μ‖ < 2`. -/
theorem odd_minus_1s_eigenvalues_lt_two {ℓ : ℕ} (w u : Fin ℓ → Bool) (a b : Bool)
    (hS : S a w u = u) (hT : T a w u = false)
    (hodd : ∃ u' : orbit w u,
      Odd (negCountInCycle (SPermOrbit b w u) (fun x ↦ T b w x.1) u')) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (M w u).toEuclideanLin μ → ‖μ‖ < 2 := by
  intro μ hμ
  by_contra hge
  push Not at hge
  rcases hμ.exists_hasEigenvector with ⟨v, hv⟩
  have hμ2 : μ = 2 :=
    (eigenval_two_fixed w u hv.2 hv.apply_eq_smul hge ⟨a, hS, hT⟩).1
  have hparts := eigenval_two_norm_and_parts w u hv.2 hv.apply_eq_smul hge
  have hne := eigenval_two_entries_ne_zero w u hv.2 hv.apply_eq_smul hge
  have hb_eig : (MBit b w u).toEuclideanLin v = v := by
    have hsmul : (μ / 2) • v = v := by rw [hμ2]; simp
    cases b
    · rw [← M₀_eq, hparts.2.1, hsmul]
    · rw [← M₁_eq, hparts.2.2, hsmul]
  rw [MBit_eq_signedPermMatrix] at hb_eig
  have heven : ∀ x : orbit w u,
      Even (negCountInCycle (SPermOrbit b w u) (fun y ↦ T b w y.1) x) :=
    (sign_perm_eigenval_one_iff (SPermOrbit b w u) (fun y ↦ T b w y.1)).mp ⟨v, hne, hb_eig⟩
  rcases hodd with ⟨u', hu'⟩
  exact Nat.not_even_iff_odd.mpr hu' (heven u')

/-- Corollary `\label{odd-minus-1s}` (part 1): if `S a w u = u`, `T a w u = false`, and some cycle
of `SPermOrbit b w u` has an odd number of `-1`'s in `M_b(w, u)`, then `(w, u)` satisfies
*Property Q*. -/
theorem odd_minus_1s_propertyQ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) (a b : Bool)
    (hS : S a w u = u) (hT : T a w u = false)
    (hodd : ∃ u' : orbit w u,
      Odd (negCountInCycle (SPermOrbit b w u) (fun x ↦ T b w x.1) u')) :
    PropertyQ w u :=
  (eval_growth hℓ w u (odd_minus_1s_eigenvalues_lt_two w u a b hS hT hodd)).1

/-- Corollary `\label{odd-minus-1s}` (part 2): for `ℓ ≥ 2`, if some cycle of `M₀(w)` or `M₁(w)`
has an odd number of `-1`'s, then `w` satisfies *Property P*. -/
theorem odd_minus_1s_propertyP {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (w : Fin ℓ → Bool)
    (hodd : ∃ (b : Bool) (u' : orbit w unitLast),
      Odd (negCountInCycle (SPermOrbit b w unitLast) (fun x ↦ T b w x.1) u')) :
    PropertyP (List.ofFn w) := by
  rcases hodd with ⟨b, u', hu'⟩
  obtain ⟨hS, hT⟩ := unitLast_fixed_and_T_false hℓ w
  exact propertyP_of_propertyQ_unitLast (by omega) w
    (odd_minus_1s_propertyQ (by omega) w unitLast (!(w ⟨ℓ - 1, by omega⟩)) b hS hT ⟨u', hu'⟩)

/-- Number of words starting with `1` (`true`) in the cycle of `SPermOrbit b w u` containing
`u'`. -/
noncomputable def firstOneCountInCycle {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Bool) (w u : Fin ℓ → Bool)
    (u' : orbit w u) : ℕ :=
  ((permCycle (SPermOrbit b w u) u').filter (fun x ↦ x.1 ⟨0, hℓ⟩ = true)).card

lemma firstOneCountInCycle_def {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Bool) (w u : Fin ℓ → Bool)
    (u' : orbit w u) :
    firstOneCountInCycle hℓ b w u u' =
      ((permCycle (SPermOrbit b w u) u').filter (fun x ↦ x.1 ⟨0, hℓ⟩ = true)).card := by rfl

/-- Exact relation between the `-1` count in a cycle of `M_b(w, u)` and `firstOneCountInCycle`:
it equals `firstOneCountInCycle` when `b = w_1`, and `0` when `b ≠ w_1`. -/
theorem negCountInCycle_MBit_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Bool) (w u : Fin ℓ → Bool)
    (u' : orbit w u) :
    negCountInCycle (SPermOrbit b w u) (fun x ↦ T b w x.1) u' =
      if b = w ⟨0, hℓ⟩ then firstOneCountInCycle hℓ b w u u' else 0 := by
  rw [negCountInCycle_def]
  by_cases hb : b = w ⟨0, hℓ⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, firstOneCountInCycle_def]
    congr 1
    refine Finset.filter_congr fun x _ ↦ ?_
    rw [T_eq_of_pos (by omega), hb]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
    have hempty :
        (permCycle (SPermOrbit b w u) u').filter (fun x ↦ T b w x.1 = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [T_eq_of_pos (by omega)]
      simp [beq_false_of_ne (Ne.symm hb)]
    rw [hempty, Finset.card_empty]

lemma negCountInCycle_MBit_eq_of_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {b : Bool} {w : Fin ℓ → Bool}
    (hb : b = w ⟨0, hℓ⟩) (u : Fin ℓ → Bool) (u' : orbit w u) :
    negCountInCycle (SPermOrbit b w u) (fun x ↦ T b w x.1) u' =
      firstOneCountInCycle hℓ b w u u' := by
  rw [negCountInCycle_MBit_eq hℓ b w u u', ite_eq_left_iff.mpr fun h ↦ absurd hb h]

lemma negCountInCycle_MBit_eq_of_ne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {b : Bool} {w : Fin ℓ → Bool}
    (hb : b ≠ w ⟨0, hℓ⟩) (u : Fin ℓ → Bool) (u' : orbit w u) :
    negCountInCycle (SPermOrbit b w u) (fun x ↦ T b w x.1) u' = 0 := by
  rw [negCountInCycle_MBit_eq hℓ b w u u', ite_eq_right_iff.mpr fun h ↦ absurd h hb]

/-- Repaired Theorem `\label{imp-suff-cond}` (part 1): if `b = w ⟨0, hℓ⟩`, `S a w u = u`,
`T a w u = false`, and some cycle of `S_b(w)|_{O_w(u)}` contains an odd number of words starting
with `1`, then `(w, u)` satisfies *Property Q*. -/
theorem imp_suff_cond_propertyQ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) (a b : Bool)
    (hb : b = w ⟨0, hℓ⟩) (hS : S a w u = u) (hT : T a w u = false)
    (hodd : ∃ u' : orbit w u, Odd (firstOneCountInCycle hℓ b w u u')) :
    PropertyQ w u := by
  rcases hodd with ⟨u', hu'⟩
  rw [← negCountInCycle_MBit_eq_of_eq hℓ hb u u'] at hu'
  exact odd_minus_1s_propertyQ hℓ w u a b hS hT ⟨u', hu'⟩

/-- Repaired Theorem `\label{imp-suff-cond}` (part 2): for `ℓ ≥ 2`, if some cycle of
`S_{w_1}(w)|_{O_w}` contains an odd number of words starting with `1`, then `w` satisfies
*Property P*. -/
theorem imp_suff_cond_propertyP {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (w : Fin ℓ → Bool)
    (hodd : ∃ u' : orbit w unitLast,
      Odd (firstOneCountInCycle (by omega) (w ⟨0, by omega⟩) w unitLast u')) :
    PropertyP (List.ofFn w) := by
  rcases hodd with ⟨u', hu'⟩
  rw [← negCountInCycle_MBit_eq_of_eq (by omega) rfl unitLast u'] at hu'
  exact odd_minus_1s_propertyP hℓ w ⟨w ⟨0, by omega⟩, u', hu'⟩

end

end Papers.arxiv_2411_09819
