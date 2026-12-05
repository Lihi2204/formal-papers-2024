module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2408_02428.FixedPatternAction

/-!
# Linear Preservers of Sign-Regular Matrices with a Fixed Sign Pattern (Theorem C)

Complete classification of linear maps `L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ`
(`2 ≤ m`, `2 ≤ n`) preserving the class of sign-regular or strictly sign-regular matrices with a
given sign pattern `ε : ℕ → ℤˣ`:

* Square case (`2 ≤ n`, `2 ≤ r`): corner normalization via simultaneous two-sided exchange
  `bothExchangeLin n n` and transposition `castTransposeLin rfl`, base case `n = 2` via the
  `L(J)` / `L⁻¹(J)` rank-`1` factorization, and induction `n → n + 1` via `restrictLeading 1 1`
  and `isCompOf_srPatternPreserverGen_single_action_square`.
* Rectangular case (`2 ≤ n < m`, `2 ≤ r`): diagonal-corner normalization via `bothExchangeLin m n`,
  exclusion of swapped anti-diagonal corners via `pattern_srPreserver_not_transposed_corners`, base
  case `3 × 2`, row induction `m × 2` via `restrictLeading 1 0`, and column induction `m × n`
  (`n < m`) via `restrictLeading 0 1` and `isCompOf_srPatternPreserverGen_single_action_ne`.
* Wide rectangular case (`2 ≤ m < n`): transpose conjugation via
  `isCompOf_srPatternPreserverGen_conj_transpose`.
* Unified Theorem C (`theorem_C_tfae`, `theorem_C_strict_tfae`), intermediate-order coincidences
  (`theorem_C_order_k_iff`, `theorem_C_strict_order_k_iff`), Berman–Hershkowitz–Johnson (1985)
  totally nonnegative and totally positive linear preserver corollaries (`ε = 1`), and concrete
  non-vacuity witnesses on `3 × 2` and `3 × 3`.

## Main declarations

* `preserves_isSignRegularOfOrderWith_of_two_le`
* `preserves_isSignRegularOfOrderWith_iff`
* `preserves_isSignRegularWith_iff`
* `preserves_isStrictlySignRegularOfOrderWith_iff`
* `preserves_isStrictlySignRegularWith_iff`
* `theorem_C_tfae`
* `theorem_C_strict_tfae`
* `theorem_C_order_k_iff`
* `theorem_C_strict_order_k_iff`
* `preserves_totallyNonnegative_square_iff`
* `preserves_totallyPositive_square_iff`
* `preserves_totallyNonnegRect_iff`
* `preserves_totallyPositive_iff`
* `exists_nontrivial_fixedPattern_preserver_rect`
* `exists_nontrivial_fixedPattern_preserver_square`

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Theorem C -> `theorem_C_tfae`, `theorem_C_strict_tfae`,
    `preserves_isSignRegularWith_iff`, `preserves_isStrictlySignRegularWith_iff`
  - Remark 1.3 and Section 3 strict remark -> `preserves_isSignRegularOfOrderWith_iff`,
    `preserves_isStrictlySignRegularOfOrderWith_iff`, `theorem_C_order_k_iff`,
    `theorem_C_strict_order_k_iff`
  - Berman–Hershkowitz–Johnson (1985) TP/TN special case (`m = n`, `ε = 1`) ->
    `preserves_totallyNonnegative_square_iff`, `preserves_totallyPositive_square_iff`,
    `preserves_totallyNonnegRect_iff`, `preserves_totallyPositive_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Involution and fixing-permutation helpers -/

section Helpers

private lemma isCompOf_of_left_comp_involution {m n : ℕ}
    {g L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hg : IsCompOf (srPatternPreserverGen m n) g) (hgg : g.comp g = LinearMap.id)
    (hcomp : IsCompOf (srPatternPreserverGen m n) (g.comp L)) :
    IsCompOf (srPatternPreserverGen m n) L := by
  have hEq : g.comp (g.comp L) = L := by
    rw [← LinearMap.comp_assoc, hgg, LinearMap.id_comp]
  exact hEq ▸ hg.comp hcomp

private lemma image_comp_eq_of_mem_patternGen {m n r : ℕ} (ε : ℕ → ℤˣ)
    {g L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hg : g ∈ srPatternPreserverGen m n)
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    (g.comp L) '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} := by
  rw [LinearMap.coe_comp, Set.image_comp, hL]
  exact isCompOf_srPatternPreserverGen_image_isSignRegularOfOrderWith ε (IsCompOf.single hg)

private lemma isCompOf_of_fixing_perm {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {w : Fin m × Fin n → ℝ} (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1)
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    IsCompOf (srPatternPreserverGen m n) L := by
  obtain ⟨e, heL, hesymm⟩ := exists_linearEquiv_of_image_eq_of_exists_single_mem
    (exists_single_mem_isSignRegularOfOrderWith m n r ε) hL
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ :=
    exists_diagEquivLin_of_fixing_perm hm hn hr ε heL hL hesymm hw hact
  exact IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)

private lemma single_pos_eq_of_smul_single_eq {m n : ℕ} {a b : ℝ} (ha : 0 < a)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : a • Matrix.single i₁ j₁ (1 : ℝ) = b • Matrix.single i₂ j₂ (1 : ℝ)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hval := congrFun (congrFun h i₁) j₁
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
    mul_one] at hval
  by_contra hne
  have hne' : ¬(i₂ = i₁ ∧ j₂ = j₁) := fun ⟨h1, h2⟩ ↦ hne ⟨h1.symm, h2.symm⟩
  simp only [hne', ↓reduceIte, mul_zero] at hval
  exact ha.ne' hval

end Helpers

/-! ### 2. Square case (`2 ≤ n`, `2 ≤ r`) -/

section SquareCase

private lemma isCompOf_square_of_corners_fixed {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (ε : ℕ → ℤˣ)
    (ih : ∀ m : ℕ, 2 ≤ m → m < n →
      ∀ M : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ,
        M '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} →
        IsCompOf (srPatternPreserverGen m m) M)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hll : σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0l : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hl0 : σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)) :
    IsCompOf (srPatternPreserverGen n n) L := by
  obtain ⟨π₁, π₂, hσ, hπ₁0, hπ₁l, hπ₂0, hπ₂l⟩ :=
    pattern_srPreserver_prod_perm hn hn hr ε hL hw hact h00 hll h0l hl0
  have hσ_id : ∀ i j, σ (i, j) = (i, j) := by
    by_cases hn2 : n = 2
    · subst hn2
      intro i j
      rw [hσ]
      have h1 : π₁ i = i := by fin_cases i <;> assumption
      have h2 : π₂ j = j := by fin_cases j <;> assumption
      exact Prod.ext h1 h2
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk : 2 ≤ k := by omega
      have hlead₁ : ∀ i : Fin k, (π₁ (Fin.castAdd 1 i)).1 < k := fun i ↦ by
        have hne : π₁ (Fin.castAdd 1 i) ≠ ⟨k, by omega⟩ := fun heq ↦ by
          have h1 := π₁.injective (heq.trans (by simpa using hπ₁l.symm))
          have hv := congrArg Fin.val h1; simp at hv; omega
        have hlt := (π₁ (Fin.castAdd 1 i)).2
        have hv : (π₁ (Fin.castAdd 1 i)).1 ≠ k := fun h ↦ hne (Fin.ext h)
        omega
      have hlead₂ : ∀ j : Fin k, (π₂ (Fin.castAdd 1 j)).1 < k := fun j ↦ by
        have hne : π₂ (Fin.castAdd 1 j) ≠ ⟨k, by omega⟩ := fun heq ↦ by
          have h1 := π₂.injective (heq.trans (by simpa using hπ₂l.symm))
          have hv := congrArg Fin.val h1; simp at hv; omega
        have hlt := (π₂ (Fin.castAdd 1 j)).2
        have hv : (π₂ (Fin.castAdd 1 j)).1 ≠ k := fun h ↦ hne (Fin.ext h)
        omega
      have hlead : ∀ (i j : Fin k),
          (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).1.1 < k ∧
            (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).2.1 < k := fun i j ↦ by
        rw [hσ]; exact ⟨hlead₁ i, hlead₂ j⟩
      have hsub_sr := image_restrictLeading_isSignRegularOfOrderWith 1 1 r ε hw hact hlead hL
      have hsub_comp := ih k hk (by omega) (restrictLeading 1 1 L) hsub_sr
      obtain ⟨rev, tr, c, _, hsub_act⟩ :=
        isCompOf_srPatternPreserverGen_single_action_square hsub_comp
      have hmatch : ∀ (i j : Fin k),
          (⟨(π₁ (Fin.castAdd 1 i)).1, hlead₁ i⟩ : Fin k) =
            (if rev then Fin.rev (if tr then j else i) else (if tr then j else i)) ∧
          (⟨(π₂ (Fin.castAdd 1 j)).1, hlead₂ j⟩ : Fin k) =
            (if rev then Fin.rev (if tr then i else j) else (if tr then i else j)) := by
        intro i j
        have heq := (restrictLeading_single 1 1 hact hlead i j).symm.trans (hsub_act i j)
        have hpos := single_pos_eq_of_smul_single_eq (hw _) heq
        cases tr <;> simpa [hσ] using hpos
      have hπ0v : (π₁ 0).1 = 0 := congrArg Fin.val hπ₁0
      have hrev_false : rev = false := by
        by_contra hrev
        have hrev_t : rev = true := by cases rev <;> simp_all
        have h0 := (hmatch ⟨0, by omega⟩ ⟨0, by omega⟩).1
        have hv : (π₁ 0).1 = k - 1 := by
          simpa [hrev_t, Fin.rev] using congrArg Fin.val h0
        rw [hπ0v] at hv; omega
      have htr_false : tr = false := by
        by_contra htr
        have htr_t : tr = true := by cases tr <;> simp_all
        have h01 := (hmatch ⟨0, by omega⟩ ⟨1, by omega⟩).1
        have hv : (π₁ 0).1 = 1 := by
          simpa [hrev_false, htr_t] using congrArg Fin.val h01
        rw [hπ0v] at hv; omega
      have hπ₁_id : ∀ i : Fin (k + 1), π₁ i = i := fun i ↦ by
        by_cases hi : i.1 < k
        · have hm := (hmatch ⟨i.1, hi⟩ ⟨0, by omega⟩).1
          simp only [hrev_false, htr_false, Bool.false_eq_true, ↓reduceIte] at hm
          exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val hm)
        · have hi2 := i.2
          have hieq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]; simpa using hπ₁l
      have hπ₂_id : ∀ j : Fin (k + 1), π₂ j = j := fun j ↦ by
        by_cases hj : j.1 < k
        · have hm := (hmatch ⟨0, by omega⟩ ⟨j.1, hj⟩).2
          simp only [hrev_false, htr_false, Bool.false_eq_true, ↓reduceIte] at hm
          exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val hm)
        · have hj2 := j.2
          have hjeq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]; simpa using hπ₂l
      intro i j
      rw [hσ, hπ₁_id i, hπ₂_id j]
  have hact_id : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1 := fun i j ↦ by
    rw [hact i j, hσ_id i j]
  exact isCompOf_of_fixing_perm hn hn hr ε hw hact_id hL

private lemma preserves_isSignRegularOfOrderWith_square {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    IsCompOf (srPatternPreserverGen n n) L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
      isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrderWith
        (by omega) (by omega) (by omega) ε hL
    have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
    have hrevl : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    have hstep_transp :
        ∀ {L' : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
          {σ' : Equiv.Perm (Fin n × Fin n)},
          (∀ i j, L' (Matrix.single i j 1) =
            w (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 1) →
          L' '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} →
          σ' (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) →
          σ' (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) →
          IsCompOf (srPatternPreserverGen n n) L' := by
      intro L' σ' hact' hL' h00' hll'
      rcases (pattern_srPreserver_corner_combos hn hn hr ε hL' hw hact').2 with
        ⟨h0l', hl0'⟩ | ⟨h0l', hl0'⟩
      · exact isCompOf_square_of_corners_fixed hn hr ε
          (fun m hm hmn M hM ↦ ih m hmn hm hM) hw hact' hL' h00' hll' h0l' hl0'
      · refine isCompOf_of_left_comp_involution (g := castTransposeLin rfl)
          (IsCompOf.single (by simp)) (castTransposeLin_comp_self rfl) ?_
        let eT := Equiv.prodComm (Fin n) (Fin n)
        have hactT : ∀ i j, ((castTransposeLin rfl).comp L') (Matrix.single i j 1) =
            w (i, j) • Matrix.single ((σ'.trans eT) (i, j)).1 ((σ'.trans eT) (i, j)).2 1 := by
          intro i j; rw [LinearMap.comp_apply, hact' i j]
          ext a b; simp [eT, Matrix.single_apply, and_comm]
        exact isCompOf_square_of_corners_fixed hn hr ε
          (fun m hm hmn M hM ↦ ih m hmn hm hM) hw hactT
          (image_comp_eq_of_mem_patternGen ε (by simp) hL')
          (by simp [eT, h00']) (by simp [eT, hll']) (by simp [eT, h0l']) (by simp [eT, hl0'])
    rcases (pattern_srPreserver_corner_combos hn hn hr ε hL hw hact).1 with
      ⟨h00, hll⟩ | ⟨h00, hll⟩
    · exact hstep_transp hact hL h00 hll
    · refine isCompOf_of_left_comp_involution (g := bothExchangeLin n n)
        (IsCompOf.single (by simp)) (bothExchangeLin_comp_self n n) ?_
      let eB : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr Fin.revPerm Fin.revPerm
      have hactB : ∀ i j, ((bothExchangeLin n n).comp L) (Matrix.single i j 1) =
          w (i, j) • Matrix.single ((σ.trans eB) (i, j)).1 ((σ.trans eB) (i, j)).2 1 := by
        intro i j; rw [LinearMap.comp_apply, hact i j]
        ext a b; simp [eB, Matrix.single_apply, Fin.rev_eq_iff]
      exact hstep_transp hactB (image_comp_eq_of_mem_patternGen ε (by simp) hL)
        (by simp [eB, h00, hrevl]) (by simp [eB, hll, hrev0])

end SquareCase

/-! ### 3. Rectangular case (`2 ≤ n < m` and `2 ≤ m < n`) -/

section RectangularCase

private lemma reduce_rect_to_corners_fixed {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hfixed : ∀ (L' : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
      (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → ℝ),
      (∀ p, 0 < w p) →
      (∀ i j, L' (Matrix.single i j 1) =
        w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) →
      L' '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} →
      σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) →
      σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) →
      σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) →
      σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) →
      IsCompOf (srPatternPreserverGen m n) L') :
    IsCompOf (srPatternPreserverGen m n) L := by
  have hm : 2 ≤ m := by omega
  obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
    isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrderWith
      (by omega) (by omega) (by omega) ε hL
  have hrev0m : Fin.rev (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp)
  have hrevlm : Fin.rev (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hrev0n : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have hrevln : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hdiag_fixed :
      ∀ {L' : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
        {σ' : Equiv.Perm (Fin m × Fin n)},
        (∀ i j, L' (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 1) →
        L' '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} →
        σ' (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) →
        σ' (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) →
        IsCompOf (srPatternPreserverGen m n) L' := by
    intro L' σ' hact' hL' h00' hmn'
    rcases (pattern_srPreserver_corner_combos hm hn hr ε hL' hw hact').2 with
      ⟨h0n', hm0'⟩ | ⟨h0n', hm0'⟩
    · exact hfixed L' σ' w hw hact' hL' h00' hmn' h0n' hm0'
    · exact absurd (pattern_srPreserver_not_transposed_corners hn hnm hr ε hL' hw hact'
        h00' hm0') id
  rcases (pattern_srPreserver_corner_combos hm hn hr ε hL hw hact).1 with
    ⟨h00, hmn⟩ | ⟨h00, hmn⟩
  · exact hdiag_fixed hact hL h00 hmn
  · refine isCompOf_of_left_comp_involution (g := bothExchangeLin m n)
      (IsCompOf.single (by simp)) (bothExchangeLin_comp_self m n) ?_
    let eB : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongr Fin.revPerm Fin.revPerm
    have hactB : ∀ i j, ((bothExchangeLin m n).comp L) (Matrix.single i j 1) =
        w (i, j) • Matrix.single ((σ.trans eB) (i, j)).1 ((σ.trans eB) (i, j)).2 1 := by
      intro i j; rw [LinearMap.comp_apply, hact i j]
      ext a b; simp [eB, Matrix.single_apply, Fin.rev_eq_iff]
    exact hdiag_fixed hactB (image_comp_eq_of_mem_patternGen ε (by simp) hL)
      (by simp [eB, h00, hrevlm, hrevln]) (by simp [eB, hmn, hrev0m, hrev0n])

private lemma preserves_isSignRegularOfOrderWith_rect_two_cols {m r : ℕ} (hm : 3 ≤ m)
    (hr : 2 ≤ r) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin 2) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    IsCompOf (srPatternPreserverGen m 2) L := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine reduce_rect_to_corners_fixed (le_refl 2) (by omega) hr ε hL ?_
    intro L' σ w hw hact hL' h00 hmn h0n hm0
    obtain ⟨π₁, π₂, hσ, hπ₁0, hπ₁l, hπ₂0, hπ₂l⟩ :=
      pattern_srPreserver_prod_perm (by omega) (by omega) hr ε hL' hw hact h00 hmn h0n hm0
    have hπ₁_id : ∀ i : Fin 3, π₁ i = i := fun i ↦ by
      fin_cases i
      · exact hπ₁0
      · have hne0 : (π₁ 1).1 ≠ 0 := fun hv ↦ by
          have h1 := congrArg Fin.val (π₁.injective ((Fin.ext hv).trans hπ₁0.symm))
          simp at h1
        have hne2 : (π₁ 1).1 ≠ 2 := fun hv ↦ by
          have h1 := congrArg Fin.val (π₁.injective ((Fin.ext hv).trans hπ₁l.symm))
          simp at h1
        have hlt := (π₁ 1).2
        exact Fin.ext (by dsimp; omega)
      · exact hπ₁l
    have hπ₂_id : ∀ j : Fin 2, π₂ j = j := fun j ↦ by
      fin_cases j
      · exact hπ₂0
      · exact hπ₂l
    have hact_id : ∀ i j, L' (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1 :=
      fun i j ↦ by rw [hact i j, hσ, hπ₁_id i, hπ₂_id j]
    exact isCompOf_of_fixing_perm (by omega) (by omega) hr ε hw hact_id hL'
  | succ k hk ih =>
    refine reduce_rect_to_corners_fixed (le_refl 2) (by omega) hr ε hL ?_
    intro L' σ w hw hact hL' h00 hmn h0n hm0
    obtain ⟨π₁, π₂, hσ, hπ₁0, hπ₁l, hπ₂0, hπ₂l⟩ :=
      pattern_srPreserver_prod_perm (by omega) (by omega) hr ε hL' hw hact h00 hmn h0n hm0
    have hlead₁ : ∀ i : Fin k, (π₁ (Fin.castAdd 1 i)).1 < k := fun i ↦ by
      have hne : π₁ (Fin.castAdd 1 i) ≠ ⟨k, by omega⟩ := fun heq ↦ by
        have h1 := π₁.injective (heq.trans (by simpa using hπ₁l.symm))
        have hv := congrArg Fin.val h1; simp at hv; omega
      have hlt := (π₁ (Fin.castAdd 1 i)).2
      have hv : (π₁ (Fin.castAdd 1 i)).1 ≠ k := fun h ↦ hne (Fin.ext h)
      omega
    have hlead : ∀ (i : Fin k) (j : Fin 2),
        (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).1.1 < k ∧
          (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).2.1 < 2 := fun i j ↦ by
      rw [hσ]; exact ⟨hlead₁ i, (π₂ _).2⟩
    have hsub_sr := image_restrictLeading_isSignRegularOfOrderWith 1 0 r ε hw hact hlead hL'
    have hsub_comp := ih hsub_sr
    obtain ⟨rev, c, _, hsub_act⟩ :=
      isCompOf_srPatternPreserverGen_single_action_ne (by omega) hsub_comp
    have hmatch : ∀ (i : Fin k) (j : Fin 2),
        (⟨(π₁ (Fin.castAdd 1 i)).1, hlead₁ i⟩ : Fin k) = (if rev then Fin.rev i else i) ∧
        (⟨(π₂ (Fin.castAdd 0 j)).1, (π₂ _).2⟩ : Fin 2) = (if rev then Fin.rev j else j) := by
      intro i j
      have heq := (restrictLeading_single 1 0 hact hlead i j).symm.trans (hsub_act i j)
      simpa [hσ] using single_pos_eq_of_smul_single_eq (hw _) heq
    have hπ0v : (π₁ 0).1 = 0 := congrArg Fin.val hπ₁0
    have hrev_false : rev = false := by
      by_contra hrev
      have hrev_t : rev = true := by cases rev <;> simp_all
      have h0 := (hmatch ⟨0, by omega⟩ ⟨0, by omega⟩).1
      have hv : (π₁ 0).1 = k - 1 := by
        simpa [hrev_t, Fin.rev] using congrArg Fin.val h0
      rw [hπ0v] at hv; omega
    have hπ₁_id : ∀ i : Fin (k + 1), π₁ i = i := fun i ↦ by
      by_cases hi : i.1 < k
      · have hm := (hmatch ⟨i.1, hi⟩ ⟨0, by omega⟩).1
        simp only [hrev_false, Bool.false_eq_true, ↓reduceIte] at hm
        exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val hm)
      · have hi2 := i.2
        have hieq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hieq]; simpa using hπ₁l
    have hπ₂_id : ∀ j : Fin 2, π₂ j = j := fun j ↦ by
      fin_cases j
      · exact hπ₂0
      · exact hπ₂l
    have hact_id : ∀ i j, L' (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1 :=
      fun i j ↦ by rw [hact i j, hσ, hπ₁_id i, hπ₂_id j]
    exact isCompOf_of_fixing_perm (by omega) (by omega) hr ε hw hact_id hL'

private lemma preserves_isSignRegularOfOrderWith_rect_lt {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    IsCompOf (srPatternPreserverGen m n) L := by
  induction n, hn using Nat.le_induction with
  | base => exact preserves_isSignRegularOfOrderWith_rect_two_cols (by omega) hr ε hL
  | succ k hk ih =>
    refine reduce_rect_to_corners_fixed (by omega) hnm hr ε hL ?_
    intro L' σ w hw hact hL' h00 hmn h0n hm0
    obtain ⟨π₁, π₂, hσ, hπ₁0, _, hπ₂0, hπ₂l⟩ :=
      pattern_srPreserver_prod_perm (by omega) (by omega) hr ε hL' hw hact h00 hmn h0n hm0
    have hlead₂ : ∀ j : Fin k, (π₂ (Fin.castAdd 1 j)).1 < k := fun j ↦ by
      have hne : π₂ (Fin.castAdd 1 j) ≠ ⟨k, by omega⟩ := fun heq ↦ by
        have h1 := π₂.injective (heq.trans (by simpa using hπ₂l.symm))
        have hv := congrArg Fin.val h1; simp at hv; omega
      have hlt := (π₂ (Fin.castAdd 1 j)).2
      have hv : (π₂ (Fin.castAdd 1 j)).1 ≠ k := fun h ↦ hne (Fin.ext h)
      omega
    have hlead : ∀ (i : Fin m) (j : Fin k),
        (σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).1.1 < m ∧
          (σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).2.1 < k := fun i j ↦ by
      rw [hσ]; exact ⟨(π₁ _).2, hlead₂ j⟩
    have hsub_sr := image_restrictLeading_isSignRegularOfOrderWith 0 1 r ε hw hact hlead hL'
    have hsub_comp := ih (by omega) hsub_sr
    obtain ⟨rev, c, _, hsub_act⟩ :=
      isCompOf_srPatternPreserverGen_single_action_ne (by omega) hsub_comp
    have hmatch : ∀ (i : Fin m) (j : Fin k),
        (⟨(π₁ (Fin.castAdd 0 i)).1, (π₁ _).2⟩ : Fin m) = (if rev then Fin.rev i else i) ∧
        (⟨(π₂ (Fin.castAdd 1 j)).1, hlead₂ j⟩ : Fin k) = (if rev then Fin.rev j else j) := by
      intro i j
      have heq := (restrictLeading_single 0 1 hact hlead i j).symm.trans (hsub_act i j)
      simpa [hσ] using single_pos_eq_of_smul_single_eq (hw _) heq
    have hπ0v : (π₁ ⟨0, by omega⟩).1 = 0 := congrArg Fin.val hπ₁0
    have hrev_false : rev = false := by
      by_contra hrev
      have hrev_t : rev = true := by cases rev <;> simp_all
      have h0 := (hmatch ⟨0, by omega⟩ ⟨0, by omega⟩).1
      have hv : (π₁ ⟨0, by omega⟩).1 = m - 1 := by
        simpa [hrev_t, Fin.rev, Fin.castAdd] using congrArg Fin.val h0
      rw [hπ0v] at hv; omega
    have hπ₁_id : ∀ i : Fin m, π₁ i = i := fun i ↦ by
      have hm := (hmatch i ⟨0, by omega⟩).1
      simp only [hrev_false, Bool.false_eq_true, ↓reduceIte] at hm
      exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val hm)
    have hπ₂_id : ∀ j : Fin (k + 1), π₂ j = j := fun j ↦ by
      by_cases hj : j.1 < k
      · have hm := (hmatch ⟨0, by omega⟩ ⟨j.1, hj⟩).2
        simp only [hrev_false, Bool.false_eq_true, ↓reduceIte] at hm
        exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val hm)
      · have hj2 := j.2
        have hjeq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]; simpa using hπ₂l
    have hact_id : ∀ i j, L' (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1 :=
      fun i j ↦ by rw [hact i j, hσ, hπ₁_id i, hπ₂_id j]
    exact isCompOf_of_fixing_perm (by omega) (by omega) hr ε hw hact_id hL'

private lemma preserves_isSignRegularOfOrderWith_rect_gt {m n r : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hr : 2 ≤ r) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    IsCompOf (srPatternPreserverGen m n) L := by
  let eT := Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ
  let L' : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    eT.toLinearMap.comp (L.comp eT.symm.toLinearMap)
  have hL' : L' '' {A | A.IsSignRegularOfOrderWith r ε} =
      {A | A.IsSignRegularOfOrderWith r ε} := by
    ext B
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hA_t : (eT.symm A).IsSignRegularOfOrderWith r ε :=
        (Matrix.isSignRegularOfOrderWith_transpose_iff r ε A).mpr hA
      have hLA : (L (eT.symm A)).IsSignRegularOfOrderWith r ε := by
        have hmem : L (eT.symm A) ∈ {C | C.IsSignRegularOfOrderWith r ε} := by
          rw [← hL]; exact ⟨eT.symm A, hA_t, rfl⟩
        exact hmem
      exact (Matrix.isSignRegularOfOrderWith_transpose_iff r ε (L (eT.symm A))).mpr hLA
    · intro hB
      have hmem : eT.symm B ∈ {C | C.IsSignRegularOfOrderWith r ε} :=
        (Matrix.isSignRegularOfOrderWith_transpose_iff r ε B).mpr hB
      rw [← hL] at hmem
      obtain ⟨C, hC, hLC⟩ := hmem
      refine ⟨eT C, (Matrix.isSignRegularOfOrderWith_transpose_iff r ε C).mpr hC, ?_⟩
      change eT (L (eT.symm (eT C))) = B
      rw [eT.symm_apply_apply, hLC, eT.apply_symm_apply]
  have hcomp' : IsCompOf (srPatternPreserverGen n m) L' :=
    preserves_isSignRegularOfOrderWith_rect_lt hm hmn hr ε hL'
  have hconj := isCompOf_srPatternPreserverGen_conj_transpose hcomp'
  have hEq :
      (Matrix.transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).toLinearMap.comp
        (L'.comp (Matrix.transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap) = L := by
    ext A i j
    simp [L', eT, Matrix.transposeLinearEquiv]
  exact hEq ▸ hconj

end RectangularCase

/-! ### 4. Unified Theorem C, intermediate orders, strict preservers, and BHJ TP/TN corollaries -/

section MainTheorems

/-- Every linear preserver of `m × n` sign-regular matrices of order `r` with fixed sign pattern `ε`
(`2 ≤ m`, `2 ≤ n`, `2 ≤ r`) is a composition of elementary generators in
`srPatternPreserverGen m n`. -/
theorem preserves_isSignRegularOfOrderWith_of_two_le {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hr : 2 ≤ r) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    IsCompOf (srPatternPreserverGen m n) L := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact preserves_isSignRegularOfOrderWith_rect_gt hm hmn hr ε hL
  · exact preserves_isSignRegularOfOrderWith_square hm hr ε hL
  · exact preserves_isSignRegularOfOrderWith_rect_lt hn hnm hr ε hL

/-- Characterization of linear preservers of `m × n` order-`r` sign-regular matrices with a fixed
sign pattern `ε` (`2 ≤ m`, `2 ≤ n`, `2 ≤ r`). -/
theorem preserves_isSignRegularOfOrderWith_iff {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} ↔
      IsCompOf (srPatternPreserverGen m n) L :=
  ⟨preserves_isSignRegularOfOrderWith_of_two_le hm hn hr ε,
   isCompOf_srPatternPreserverGen_image_isSignRegularOfOrderWith ε⟩

/-- Characterization of linear preservers of `m × n` sign-regular matrices with a fixed sign
pattern `ε` (`2 ≤ m`, `2 ≤ n`). -/
theorem preserves_isSignRegularWith_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε} ↔
      IsCompOf (srPatternPreserverGen m n) L := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      {A | A.IsSignRegularOfOrderWith (min m n) ε} := by ext A; simp
  rw [heq]
  exact preserves_isSignRegularOfOrderWith_iff hm hn (le_min hm hn) ε L

/-- Characterization of linear preservers of `m × n` order-`r` strictly sign-regular matrices with
a fixed sign pattern `ε` (`2 ≤ m`, `2 ≤ n`, `2 ≤ r`). -/
theorem preserves_isStrictlySignRegularOfOrderWith_iff {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hr : 2 ≤ r) (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsStrictlySignRegularOfOrderWith r ε} =
        {A | A.IsStrictlySignRegularOfOrderWith r ε} ↔
      IsCompOf (srPatternPreserverGen m n) L :=
  ⟨fun hL ↦ preserves_isSignRegularOfOrderWith_of_two_le hm hn hr ε
      (image_isSignRegularOfOrderWith_eq_of_strict ε hL),
   isCompOf_srPatternPreserverGen_image_isStrictlySignRegularOfOrderWith ε⟩

/-- Characterization of linear preservers of `m × n` strictly sign-regular matrices with a fixed
sign pattern `ε` (`2 ≤ m`, `2 ≤ n`). -/
theorem preserves_isStrictlySignRegularWith_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsStrictlySignRegularWith ε} = {A | A.IsStrictlySignRegularWith ε} ↔
      IsCompOf (srPatternPreserverGen m n) L :=
  ⟨fun hL ↦ (preserves_isSignRegularWith_iff hm hn ε L).mp
      (image_isSignRegularWith_eq_of_strict ε hL),
   isCompOf_srPatternPreserverGen_image_isStrictlySignRegularWith ε⟩

/-- Theorem C: for `2 ≤ m`, `2 ≤ n`, and any sign pattern `ε : ℕ → ℤˣ`, a linear
operator `L` maps `SR(ε)` onto itself iff it maps `SR_2(ε)` onto itself iff it is a composition of
positive diagonal equivalences, simultaneous two-sided exchange, and (when `m = n`)
transposition. -/
theorem theorem_C_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    [ L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε},
      L '' {A | A.IsSignRegularOfOrderWith 2 ε} = {A | A.IsSignRegularOfOrderWith 2 ε},
      IsCompOf (srPatternPreserverGen m n) L ].TFAE := by
  tfae_have 1 ↔ 3 := preserves_isSignRegularWith_iff hm hn ε L
  tfae_have 2 ↔ 3 := preserves_isSignRegularOfOrderWith_iff hm hn (le_refl 2) ε L
  tfae_finish

/-- Strict counterpart of Theorem C: for `2 ≤ m`, `2 ≤ n`, and any sign pattern
`ε : ℕ → ℤˣ`, a linear operator `L` maps `SSR(ε)` onto itself iff it maps `SSR_2(ε)` onto itself
iff it is a composition from `srPatternPreserverGen m n`. -/
theorem theorem_C_strict_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    [ L '' {A | A.IsStrictlySignRegularWith ε} = {A | A.IsStrictlySignRegularWith ε},
      L '' {A | A.IsStrictlySignRegularOfOrderWith 2 ε} =
        {A | A.IsStrictlySignRegularOfOrderWith 2 ε},
      IsCompOf (srPatternPreserverGen m n) L ].TFAE := by
  tfae_have 1 ↔ 3 := preserves_isStrictlySignRegularWith_iff hm hn ε L
  tfae_have 2 ↔ 3 := preserves_isStrictlySignRegularOfOrderWith_iff hm hn (le_refl 2) ε L
  tfae_finish

/-- Intermediate-order coincidence for fixed-sign-pattern sign-regularity preservers: for
`2 ≤ m`, `2 ≤ n`, and `2 ≤ k`, `L` preserves `SR_k(ε)` iff `L` preserves `SR(ε)`. -/
theorem theorem_C_order_k_iff {m n k : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k) (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularOfOrderWith k ε} = {A | A.IsSignRegularOfOrderWith k ε} ↔
      L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε} :=
  (preserves_isSignRegularOfOrderWith_iff hm hn hk ε L).trans
    (preserves_isSignRegularWith_iff hm hn ε L).symm

/-- Intermediate-order coincidence for fixed-sign-pattern strict sign-regularity preservers: for
`2 ≤ m`, `2 ≤ n`, and `2 ≤ k`, `L` preserves `SSR_k(ε)` iff `L` preserves `SSR(ε)`. -/
theorem theorem_C_strict_order_k_iff {m n k : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (ε : ℕ → ℤˣ) (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsStrictlySignRegularOfOrderWith k ε} =
        {A | A.IsStrictlySignRegularOfOrderWith k ε} ↔
      L '' {A | A.IsStrictlySignRegularWith ε} = {A | A.IsStrictlySignRegularWith ε} :=
  (preserves_isStrictlySignRegularOfOrderWith_iff hm hn hk ε L).trans
    (preserves_isStrictlySignRegularWith_iff hm hn ε L).symm

/-- Berman–Hershkowitz–Johnson (1985) characterization of linear preservers of square `n × n`
totally nonnegative matrices (`2 ≤ n`), obtained as the `m = n`, `ε = 1` specialization of
Theorem C. -/
theorem preserves_totallyNonnegative_square_iff {n : ℕ} (hn : 2 ≤ n)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    L '' {A | A.IsTotallyNonneg} = {A | A.IsTotallyNonneg} ↔
      IsCompOf (srPatternPreserverGen n n) L := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsTotallyNonneg} =
      {A | A.IsSignRegularWith 1} := by
    ext A
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.isSignRegularWith_one_iff_isTotallyNonnegRect,
      Matrix.isTotallyNonnegRect_iff_isTotallyNonneg]
  rw [heq]
  exact preserves_isSignRegularWith_iff hn hn 1 L

/-- Berman–Hershkowitz–Johnson (1985) characterization of linear preservers of square `n × n`
totally positive matrices (`2 ≤ n`), obtained as the `m = n`, `ε = 1` specialization of the strict
part of Theorem C. -/
theorem preserves_totallyPositive_square_iff {n : ℕ} (hn : 2 ≤ n)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    L '' {A | A.IsTotallyPositive} = {A | A.IsTotallyPositive} ↔
      IsCompOf (srPatternPreserverGen n n) L := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsTotallyPositive} =
      {A | A.IsStrictlySignRegularWith 1} := by
    ext A
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive]
  rw [heq]
  exact preserves_isStrictlySignRegularWith_iff hn hn 1 L

/-- Characterization of linear preservers of rectangular `m × n` totally nonnegative matrices
(`2 ≤ m`, `2 ≤ n`), obtained as the `ε = 1` specialization of Theorem C. -/
theorem preserves_totallyNonnegRect_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsTotallyNonnegRect} = {A | A.IsTotallyNonnegRect} ↔
      IsCompOf (srPatternPreserverGen m n) L := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegRect} =
      {A | A.IsSignRegularWith 1} := by
    ext A
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.isSignRegularWith_one_iff_isTotallyNonnegRect]
  rw [heq]
  exact preserves_isSignRegularWith_iff hm hn 1 L

/-- Characterization of linear preservers of rectangular `m × n` totally positive matrices
(`2 ≤ m`, `2 ≤ n`), obtained as the `ε = 1` specialization of the strict part of Theorem C. -/
theorem preserves_totallyPositive_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsTotallyPositive} = {A | A.IsTotallyPositive} ↔
      IsCompOf (srPatternPreserverGen m n) L := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyPositive} =
      {A | A.IsStrictlySignRegularWith 1} := by
    ext A
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive]
  rw [heq]
  exact preserves_isStrictlySignRegularWith_iff hm hn 1 L

end MainTheorems

/-! ### 5. Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness on `3 × 2`: there exists a nontrivial linear preserver of `SR(ε)` and
`SSR(ε)` (for every sign pattern `ε`) that is neither the identity nor a diagonal equivalence. -/
theorem exists_nontrivial_fixedPattern_preserver_rect :
    ∃ L : Matrix (Fin 3) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 2) ℝ,
      (∀ ε, L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε}) ∧
      (∀ ε, L '' {A | A.IsStrictlySignRegularWith ε} = {A | A.IsStrictlySignRegularWith ε}) ∧
      L ≠ LinearMap.id ∧
      (∀ d₁ d₂, L ≠ diagEquivLin d₁ d₂) := by
  let d₁ : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let d₂ : Fin 2 → ℝ := fun j ↦ (j.1 : ℝ) + 1
  have hd₁ : ∀ i, 0 < d₁ i := fun i ↦ by dsimp [d₁]; positivity
  have hd₂ : ∀ j, 0 < d₂ j := fun j ↦ by dsimp [d₂]; positivity
  let L := (diagEquivLin d₁ d₂).comp (bothExchangeLin 3 2)
  have hcomp : IsCompOf (srPatternPreserverGen 3 2) L :=
    (IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)).comp (IsCompOf.single (by simp))
  refine ⟨L,
    fun ε ↦ (preserves_isSignRegularWith_iff (by omega) (by omega) ε L).mpr hcomp,
    fun ε ↦ (preserves_isStrictlySignRegularWith_iff (by omega) (by omega) ε L).mpr hcomp,
    ?_, ?_⟩
  · intro hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 1
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h
  · intro c₁ c₂ hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 1
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h

/-- Non-vacuity witness on `3 × 3`: there exists a nontrivial linear preserver of `SR(ε)`, `SSR(ε)`
(for every sign pattern `ε`), `IsTotallyNonneg`, and `IsTotallyPositive` combining positive
diagonal scaling, transposition, and simultaneous two-sided exchange, distinct from every single
generator family. -/
theorem exists_nontrivial_fixedPattern_preserver_square :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ,
      (∀ ε, L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε}) ∧
      (∀ ε, L '' {A | A.IsStrictlySignRegularWith ε} = {A | A.IsStrictlySignRegularWith ε}) ∧
      L '' {A | A.IsTotallyNonneg} = {A | A.IsTotallyNonneg} ∧
      L '' {A | A.IsTotallyPositive} = {A | A.IsTotallyPositive} ∧
      L ≠ LinearMap.id ∧
      (∀ d₁ d₂, L ≠ diagEquivLin d₁ d₂) ∧
      L ≠ bothExchangeLin 3 3 ∧
      L ≠ castTransposeLin rfl := by
  let d₁ : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let d₂ : Fin 3 → ℝ := fun j ↦ (j.1 : ℝ) + 1
  have hd₁ : ∀ i, 0 < d₁ i := fun i ↦ by dsimp [d₁]; positivity
  have hd₂ : ∀ j, 0 < d₂ j := fun j ↦ by dsimp [d₂]; positivity
  let L := (diagEquivLin d₁ d₂).comp ((castTransposeLin rfl).comp (bothExchangeLin 3 3))
  have hcomp : IsCompOf (srPatternPreserverGen 3 3) L :=
    (IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)).comp
      ((IsCompOf.single (by simp)).comp (IsCompOf.single (by simp)))
  refine ⟨L,
    fun ε ↦ (preserves_isSignRegularWith_iff (by omega) (by omega) ε L).mpr hcomp,
    fun ε ↦ (preserves_isStrictlySignRegularWith_iff (by omega) (by omega) ε L).mpr hcomp,
    (preserves_totallyNonnegative_square_iff (by omega) L).mpr hcomp,
    (preserves_totallyPositive_square_iff (by omega) L).mpr hcomp,
    ?_, ?_, ?_, ?_⟩
  · intro hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 2
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h
  · intro c₁ c₂ hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 2
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h
  · intro hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 1 1)) hEq) 1) 2
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h
  · intro hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 2
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h

end NonVacuityWitnesses

end Papers.arxiv_2408_02428
