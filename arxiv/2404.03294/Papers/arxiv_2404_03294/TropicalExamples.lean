module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Otero Sánchez, Daniel Camazón, Juan
   Antonio López Ramos, "On the solutions of linear systems over additively idempotent
   semirings", arXiv:2404.03294 (v1), https://arxiv.org/abs/2404.03294. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.TypeTags
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Lemmas
public import Papers.arxiv_2404_03294.TropicalSystems

/-!
# Tropical Semiring Examples and Worked Linear Systems

This module formalizes all concrete examples from Section 3 of *On the solutions of linear systems
over additively idempotent semirings* (`arXiv:2404.03294v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Example 3.3 (`Fuzzy.tex:242–244`)**: `(ℕ, max, ·)` (`MaxTropical (Additive ℕ)`) and
  `(ℕ+, max, ·)` (`MaxTropical (Additive ℕ+)`) as generalized tropical semirings, and
  `(ℝ, max, +)`, `(ℤ, max, +)`, `(ℚ, max, +)` as generalized tropical semirings whose
  multiplicative parts are groups.
- **Example 3.10 (`Fuzzy.tex:323–325`)**: `(ℕ+, max, ·)` (`MaxTropical (Additive ℕ+)`) has
  cancellative multiplication and embeds into `(ℚ_{>0}, max, ·)`
  (`MaxTropical (Additive { q : ℚ // 0 < q })`) via an injective `(+, ·)`-preserving map.
- **Example 3.17 (`Fuzzy.tex:485–570`)**: Complete solution set and maximal solution
  `(7, 3, 2, 7, 6)` for the `4 × 5` linear system over `(ℤ, max, +)`.
- **Example 3.18 (`Fuzzy.tex:572–653`)**: Complete solution set and maximal solution
  `(-63, -25, 30, 4, 74)` for the `4 × 5` linear system over `(ℤ, max, +)`.

## Main declarations

- `nat_max_mul_generalizedTropical`, `pnat_max_mul_generalizedTropical`,
  `int_max_add_generalizedTropical_group`, `rat_max_add_generalizedTropical_group`,
  `real_max_add_generalizedTropical_group`.
- `pnatMaxTropical_isCancelMul`, `pnatToPosRatMaxTropical`,
  `pnatMaxTropical_embed_posRatMaxTropical`.
- `estructuraMat`, `estructuraRHS`, `estructuraMaxSol`, `estructuraQuotMat_eq`,
  `estructuraMaxSol_eq`, `estructura_all_solutions_iff`, `estructura_maximal_solution`.
- `oliaMat`, `oliaRHS`, `oliaMaxSol`, `oliaQuotMat_eq`, `oliaMaxSol_eq`,
  `olia_all_solutions_iff`, `olia_maximal_solution`.

## Source correspondence

- Source file: `Fuzzy.tex` (Section 3, lines 242–244, 323–325,
  485–653).
-/

public section

namespace Papers.arxiv_2404_03294

open scoped Matrix

/-! ### Examples 3.3 and 3.10: Standard Tropical Semirings and `(ℕ+, max, ·) ↪ (ℚ_{>0}, max, ·)` -/

section StandardTropicalExamples

/-- **Example 3.3 (`Fuzzy.tex:242–244`)**: `(ℕ, max, ·)` (`MaxTropical (Additive ℕ)`) is a
generalized tropical semiring. -/
theorem nat_max_mul_generalizedTropical :
    IsGeneralizedTropical (MaxTropical (Additive ℕ)) :=
  inferInstance

/-- **Example 3.3 (`Fuzzy.tex:242–244`)**: `(ℕ+, max, ·)` (`MaxTropical (Additive ℕ+)`) is a
generalized tropical semiring. -/
theorem pnat_max_mul_generalizedTropical :
    IsGeneralizedTropical (MaxTropical (Additive ℕ+)) :=
  inferInstance

/-- **Example 3.3 (`Fuzzy.tex:242–244`)**: `(ℤ, max, +)` (`MaxTropical ℤ`) is a generalized
tropical semiring whose multiplicative part is a group. -/
theorem int_max_add_generalizedTropical_group :
    IsGeneralizedTropical (MaxTropical ℤ) ∧ Nonempty (Group (MaxTropical ℤ)) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- **Example 3.3 (`Fuzzy.tex:242–244`)**: `(ℚ, max, +)` (`MaxTropical ℚ`) is a generalized
tropical semiring whose multiplicative part is a group. -/
theorem rat_max_add_generalizedTropical_group :
    IsGeneralizedTropical (MaxTropical ℚ) ∧ Nonempty (Group (MaxTropical ℚ)) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- **Example 3.3 (`Fuzzy.tex:242–244`)**: `(ℝ, max, +)` (`MaxTropical ℝ`) is a generalized
tropical semiring whose multiplicative part is a group. -/
theorem real_max_add_generalizedTropical_group :
    IsGeneralizedTropical (MaxTropical ℝ) ∧ Nonempty (Group (MaxTropical ℝ)) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- **Example 3.10 (`Fuzzy.tex:323–325`)**: multiplication in `(ℕ+, max, ·)` is cancellative. -/
theorem pnatMaxTropical_isCancelMul : IsCancelMul (MaxTropical (Additive ℕ+)) where
  mul_left_cancel a b c h := by
    have h1 : (MaxTropical.untrop a).toMul * (MaxTropical.untrop b).toMul =
        (MaxTropical.untrop a).toMul * (MaxTropical.untrop c).toMul := by
      simpa only [Function.comp_apply, MaxTropical.untrop_mul, toMul_add] using
        congrArg (Additive.toMul ∘ MaxTropical.untrop) h
    exact MaxTropical.untrop_injective (Additive.toMul.injective (mul_left_cancel h1))
  mul_right_cancel a b c h := by
    have h1 : (MaxTropical.untrop b).toMul * (MaxTropical.untrop a).toMul =
        (MaxTropical.untrop c).toMul * (MaxTropical.untrop a).toMul := by
      simpa only [Function.comp_apply, MaxTropical.untrop_mul, toMul_add] using
        congrArg (Additive.toMul ∘ MaxTropical.untrop) h
    exact MaxTropical.untrop_injective (Additive.toMul.injective (mul_right_cancel h1))

/-- Canonical embedding of `(ℕ+, max, ·)` into `(ℚ_{>0}, max, ·)`
(`MaxTropical (Additive { q : ℚ // 0 < q })`). -/
@[expose] def pnatToPosRatMaxTropical (n : MaxTropical (Additive ℕ+)) :
    MaxTropical (Additive { q : ℚ // 0 < q }) :=
  MaxTropical.trop (Additive.ofMul
    ⟨((MaxTropical.untrop n).toMul : ℚ), Nat.cast_pos.mpr (MaxTropical.untrop n).toMul.pos⟩)

/-- Definitional unfolding of `pnatToPosRatMaxTropical`. -/
theorem pnatToPosRatMaxTropical_def (n : MaxTropical (Additive ℕ+)) :
    pnatToPosRatMaxTropical n =
      MaxTropical.trop (Additive.ofMul
        ⟨((MaxTropical.untrop n).toMul : ℚ), Nat.cast_pos.mpr (MaxTropical.untrop n).toMul.pos⟩) :=
  rfl

/-- **Example 3.10 (`Fuzzy.tex:323–325`)**: `pnatToPosRatMaxTropical` embeds `(ℕ+, max, ·)`
injectively and `(+, ·)`-homomorphically into `(ℚ_{>0}, max, ·)`, which is a generalized tropical
semiring whose multiplicative part is a group. -/
theorem pnatMaxTropical_embed_posRatMaxTropical :
    IsGeneralizedTropical (MaxTropical (Additive { q : ℚ // 0 < q })) ∧
      Nonempty (Group (MaxTropical (Additive { q : ℚ // 0 < q }))) ∧
      Function.Injective pnatToPosRatMaxTropical ∧
      (∀ a b, pnatToPosRatMaxTropical (a + b) =
        pnatToPosRatMaxTropical a + pnatToPosRatMaxTropical b) ∧
      (∀ a b, pnatToPosRatMaxTropical (a * b) =
        pnatToPosRatMaxTropical a * pnatToPosRatMaxTropical b) := by
  refine ⟨inferInstance, ⟨inferInstance⟩, ?_, ?_, ?_⟩
  · intro a b h
    have h1 : (((MaxTropical.untrop a).toMul : ℕ) : ℚ) = ((MaxTropical.untrop b).toMul : ℕ) := by
      simpa only [pnatToPosRatMaxTropical_def, MaxTropical.untrop_trop,
        EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] using congrArg MaxTropical.untrop h
    exact MaxTropical.untrop_injective
      (Additive.toMul.injective (Subtype.ext (Nat.cast_injective h1)))
  · intro a b
    apply MaxTropical.untrop_injective
    simp only [pnatToPosRatMaxTropical_def, MaxTropical.untrop_add, MaxTropical.untrop_trop]
    ext
    change (((MaxTropical.untrop a).toMul ⊔ (MaxTropical.untrop b).toMul : ℕ+) : ℚ) =
      max (((MaxTropical.untrop a).toMul : ℕ+) : ℚ) (((MaxTropical.untrop b).toMul : ℕ+) : ℚ)
    exact_mod_cast (Monotone.map_sup (fun _ _ h ↦ h) _ _)
  · intro a b
    apply MaxTropical.untrop_injective
    simp only [pnatToPosRatMaxTropical_def, MaxTropical.untrop_mul, MaxTropical.untrop_trop]
    ext
    simp only [toMul_add, PNat.mul_coe, Nat.cast_mul]
    rfl

end StandardTropicalExamples

/-! ### Example 3.17 (`Fuzzy.tex:485–570`): `4 × 5` System over `(ℤ, max, +)` -/

section ExampleEstructura

/-- Coefficient matrix `A` of Example 3.17 (`Fuzzy.tex:489–494`) over `(ℤ, max, +)`. -/
def estructuraMat : Matrix (Fin 4) (Fin 5) (MaxTropical ℤ) :=
  Matrix.of
    ![![MaxTropical.trop (-4), MaxTropical.trop 7, MaxTropical.trop 12,
        MaxTropical.trop (-3), MaxTropical.trop 0],
      ![MaxTropical.trop 3, MaxTropical.trop 2, MaxTropical.trop 8,
        MaxTropical.trop 3, MaxTropical.trop (-1)],
      ![MaxTropical.trop (-9), MaxTropical.trop 1, MaxTropical.trop 6,
        MaxTropical.trop 0, MaxTropical.trop 2],
      ![MaxTropical.trop 2, MaxTropical.trop 8, MaxTropical.trop (-5),
        MaxTropical.trop 1, MaxTropical.trop (-3)]]

/-- Right-hand side vector `Y = (14, 10, 8, 11)` of Example 3.17 (`Fuzzy.tex:503–508`). -/
def estructuraRHS : Fin 4 → MaxTropical ℤ :=
  ![MaxTropical.trop 14, MaxTropical.trop 10, MaxTropical.trop 8, MaxTropical.trop 11]

/-- Maximal solution `(7, 3, 2, 7, 6)` of Example 3.17 (`Fuzzy.tex:568`). -/
def estructuraMaxSol : Fin 5 → MaxTropical ℤ :=
  ![MaxTropical.trop 7, MaxTropical.trop 3, MaxTropical.trop 2,
    MaxTropical.trop 7, MaxTropical.trop 6]

/-- Verification of the quotient matrix `(y_j - a_{j,i})_{j,i}` for Example 3.17
(`Fuzzy.tex:516–523`). -/
theorem estructuraQuotMat_eq :
    tropQuotMatrix estructuraMat.transpose estructuraRHS =
      (Matrix.of
        ![![MaxTropical.trop 18, MaxTropical.trop 7, MaxTropical.trop 2,
            MaxTropical.trop 17, MaxTropical.trop 14],
          ![MaxTropical.trop 7, MaxTropical.trop 8, MaxTropical.trop 2,
            MaxTropical.trop 7, MaxTropical.trop 11],
          ![MaxTropical.trop 17, MaxTropical.trop 7, MaxTropical.trop 2,
            MaxTropical.trop 8, MaxTropical.trop 6],
          ![MaxTropical.trop 9, MaxTropical.trop 3, MaxTropical.trop 16,
            MaxTropical.trop 10, MaxTropical.trop 14]]).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma untrop_inf'_addLinearOrder {κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (f : κ → MaxTropical ℤ) :
    MaxTropical.untrop
        (@Finset.inf' (MaxTropical ℤ) κ
          (@LinearOrder.toLattice (MaxTropical ℤ)
            (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf s hs f) =
      s.inf' hs (fun j ↦ MaxTropical.untrop (f j)) := by
  classical
  let _ := addLinearOrder (MaxTropical ℤ)
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]
  | @cons a t ha ht ih =>
    have hcons1 :
        @Finset.inf' (MaxTropical ℤ) κ
          (@LinearOrder.toLattice (MaxTropical ℤ)
            (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf (Finset.cons a t ha)
          (Finset.cons_nonempty ha) f =
        (@LinearOrder.toLattice (MaxTropical ℤ)
          (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf.inf (f a)
          (@Finset.inf' (MaxTropical ℤ) κ
            (@LinearOrder.toLattice (MaxTropical ℤ)
              (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf t ht f) :=
      (Finset.inf'_congr (s := Finset.cons a t ha) (t := insert a t)
        (Finset.cons_nonempty ha) (Finset.cons_eq_insert a t ha) (fun _ _ ↦ rfl)).trans
        (Finset.inf'_insert (s := t) (b := a) ht f)
    have hcons2 :
        (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun j ↦ MaxTropical.untrop (f j)) =
          MaxTropical.untrop (f a) ⊓ t.inf' ht (fun j ↦ MaxTropical.untrop (f j)) :=
      (Finset.inf'_congr (s := Finset.cons a t ha) (t := insert a t)
        (Finset.cons_nonempty ha) (Finset.cons_eq_insert a t ha) (fun _ _ ↦ rfl)).trans
        (Finset.inf'_insert (s := t) (b := a) ht (fun j ↦ MaxTropical.untrop (f j)))
    rw [hcons1, hcons2]
    have hle_iff : ∀ x y : MaxTropical ℤ,
        (addLinearOrder (MaxTropical ℤ)).le x y ↔
          MaxTropical.untrop x ≤ MaxTropical.untrop y := fun x y ↦ by
      rw [addLinearOrder_le, addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff]
    by_cases h : (addLinearOrder (MaxTropical ℤ)).le (f a)
        (@Finset.inf' (MaxTropical ℤ) κ
          (@LinearOrder.toLattice (MaxTropical ℤ)
            (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf t ht f)
    · have h1 : (@LinearOrder.toLattice (MaxTropical ℤ)
          (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf.inf (f a)
          (@Finset.inf' (MaxTropical ℤ) κ
            (@LinearOrder.toLattice (MaxTropical ℤ)
              (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf t ht f) = f a :=
        inf_of_le_left h
      have h2 : MaxTropical.untrop (f a) ≤ t.inf' ht (fun j ↦ MaxTropical.untrop (f j)) := by
        rw [← ih]
        exact (hle_iff _ _).mp h
      rw [h1, inf_of_le_left h2]
    · have hgt : (addLinearOrder (MaxTropical ℤ)).le
          (@Finset.inf' (MaxTropical ℤ) κ
            (@LinearOrder.toLattice (MaxTropical ℤ)
              (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf t ht f) (f a) :=
        ((addLinearOrder (MaxTropical ℤ)).le_total _ _).resolve_left h
      have h1 : (@LinearOrder.toLattice (MaxTropical ℤ)
          (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf.inf (f a)
          (@Finset.inf' (MaxTropical ℤ) κ
            (@LinearOrder.toLattice (MaxTropical ℤ)
              (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf t ht f) =
          @Finset.inf' (MaxTropical ℤ) κ
            (@LinearOrder.toLattice (MaxTropical ℤ)
              (addLinearOrder (MaxTropical ℤ))).toSemilatticeInf t ht f :=
        inf_of_le_right hgt
      have h2 : t.inf' ht (fun j ↦ MaxTropical.untrop (f j)) ≤ MaxTropical.untrop (f a) := by
        rw [← ih]
        exact (hle_iff _ _).mp hgt
      rw [h1, ih, inf_of_le_right h2]

/-- Verification that `tropMaxColVec estructuraMat estructuraRHS = (7, 3, 2, 7, 6)`
(`Fuzzy.tex:528–538`). -/
theorem estructuraMaxSol_eq :
    tropMaxColVec estructuraMat estructuraRHS = estructuraMaxSol := by
  ext i
  have h0123 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  fin_cases i <;>
    (rw [tropMaxColVec_apply]
     apply MaxTropical.untrop_injective
     rw [untrop_inf'_addLinearOrder,
       Finset.inf'_congr (s := Finset.univ) (t := {0, 1, 2, 3}) Finset.univ_nonempty h0123
         (fun _ _ ↦ rfl)]
     simp [estructuraMat, estructuraRHS, estructuraMaxSol])

/-- **Complete solution set of Example 3.17 (`Fuzzy.tex:556–568`)**:
`X : Fin 5 → MaxTropical ℤ` solves `aiMulVec estructuraMat X = estructuraRHS` if and only if
`X 0 ≤ 7 ∧ X 1 = 3 ∧ X 2 = 2 ∧ X 3 ≤ 7 ∧ X 4 ≤ 6`. -/
theorem estructura_all_solutions_iff (X : Fin 5 → MaxTropical ℤ) :
    let _ := groupAddIdempSemiring (MaxTropical ℤ)
    @aiMulVec (Fin 4) (Fin 5) (MaxTropical ℤ) (groupAddIdempSemiring (MaxTropical ℤ)) _ _
        estructuraMat X = estructuraRHS ↔
      MaxTropical.untrop (X 0) ≤ 7 ∧ MaxTropical.untrop (X 1) = 3 ∧
        MaxTropical.untrop (X 2) = 2 ∧ MaxTropical.untrop (X 3) ≤ 7 ∧
        MaxTropical.untrop (X 4) ≤ 6 := by
  intro _
  rw [cor_char_sol_mulVec, estructuraMaxSol_eq]
  constructor
  · rintro ⟨hle, hex⟩
    have h0 : MaxTropical.untrop (X 0) ≤ 7 := by
      have := addLE_maxTropical_iff.mp (hle 0)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [estructuraMaxSol] using this
    have h1_le : MaxTropical.untrop (X 1) ≤ 3 := by
      have := addLE_maxTropical_iff.mp (hle 1)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [estructuraMaxSol] using this
    have h2_le : MaxTropical.untrop (X 2) ≤ 2 := by
      have := addLE_maxTropical_iff.mp (hle 2)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [estructuraMaxSol] using this
    have h3 : MaxTropical.untrop (X 3) ≤ 7 := by
      have := addLE_maxTropical_iff.mp (hle 3)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [estructuraMaxSol] using this
    have h4 : MaxTropical.untrop (X 4) ≤ 6 := by
      have := addLE_maxTropical_iff.mp (hle 4)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [estructuraMaxSol] using this
    obtain ⟨h_eq0, hX0, hY0⟩ := hex 0
    have hh0 : h_eq0 = 2 := by
      have hY0' := congrArg MaxTropical.untrop hY0
      fin_cases h_eq0 <;> simp [estructuraMaxSol, estructuraMat, estructuraRHS] at hY0' ⊢
    have h2_eq : MaxTropical.untrop (X 2) = 2 := by
      subst hh0
      simpa [estructuraMaxSol] using congrArg MaxTropical.untrop hX0
    obtain ⟨h_eq3, hX3, hY3⟩ := hex 3
    have hh3 : h_eq3 = 1 := by
      have hY3' := congrArg MaxTropical.untrop hY3
      fin_cases h_eq3 <;> simp [estructuraMaxSol, estructuraMat, estructuraRHS] at hY3' ⊢
    have h1_eq : MaxTropical.untrop (X 1) = 3 := by
      subst hh3
      simpa [estructuraMaxSol] using congrArg MaxTropical.untrop hX3
    exact ⟨h0, h1_eq, h2_eq, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff] <;>
        simp [estructuraMaxSol, h0, h1, h2, h3, h4]
    · fin_cases j
      · exact ⟨2, MaxTropical.untrop_injective (by simp [estructuraMaxSol, h2]),
          by decide⟩
      · exact ⟨2, MaxTropical.untrop_injective (by simp [estructuraMaxSol, h2]),
          by decide⟩
      · exact ⟨2, MaxTropical.untrop_injective (by simp [estructuraMaxSol, h2]),
          by decide⟩
      · exact ⟨1, MaxTropical.untrop_injective (by simp [estructuraMaxSol, h1]),
          by decide⟩

/-- `estructuraMaxSol = (7, 3, 2, 7, 6)` is a solution of Example 3.17 (`Fuzzy.tex:568`). -/
theorem estructura_maximal_solution :
    let _ := groupAddIdempSemiring (MaxTropical ℤ)
    @aiMulVec (Fin 4) (Fin 5) (MaxTropical ℤ) (groupAddIdempSemiring (MaxTropical ℤ)) _ _
        estructuraMat estructuraMaxSol = estructuraRHS := by
  intro _
  exact (estructura_all_solutions_iff estructuraMaxSol).mpr (by simp [estructuraMaxSol])

end ExampleEstructura

/-! ### Example 3.18 (`Fuzzy.tex:572–653`): `4 × 5` System over `(ℤ, max, +)` -/

section ExampleOlia

/-- Coefficient matrix `A` of Example 3.18 (`Fuzzy.tex:575–580`) over `(ℤ, max, +)`. -/
def oliaMat : Matrix (Fin 4) (Fin 5) (MaxTropical ℤ) :=
  Matrix.of
    ![![MaxTropical.trop 165, MaxTropical.trop 57, MaxTropical.trop 72,
        MaxTropical.trop (-7), MaxTropical.trop 0],
      ![MaxTropical.trop 141, MaxTropical.trop 64, MaxTropical.trop 48,
        MaxTropical.trop 3, MaxTropical.trop (-1)],
      ![MaxTropical.trop 137, MaxTropical.trop 101, MaxTropical.trop 46,
        MaxTropical.trop 0, MaxTropical.trop 2],
      ![MaxTropical.trop (-243), MaxTropical.trop 98, MaxTropical.trop (-206),
        MaxTropical.trop 156, MaxTropical.trop (-5)]]

/-- Right-hand side vector `Y = (102, 78, 76, 160)` of Example 3.18 (`Fuzzy.tex:589–594`). -/
def oliaRHS : Fin 4 → MaxTropical ℤ :=
  ![MaxTropical.trop 102, MaxTropical.trop 78, MaxTropical.trop 76, MaxTropical.trop 160]

/-- Maximal solution `(-63, -25, 30, 4, 74)` of Example 3.18 (`Fuzzy.tex:651`). -/
def oliaMaxSol : Fin 5 → MaxTropical ℤ :=
  ![MaxTropical.trop (-63), MaxTropical.trop (-25), MaxTropical.trop 30,
    MaxTropical.trop 4, MaxTropical.trop 74]

/-- Verification of the quotient matrix `(y_j - a_{j,i})_{j,i}` for Example 3.18
(`Fuzzy.tex:600–607`). -/
theorem oliaQuotMat_eq :
    tropQuotMatrix oliaMat.transpose oliaRHS =
      (Matrix.of
        ![![MaxTropical.trop (-63), MaxTropical.trop 45, MaxTropical.trop 30,
            MaxTropical.trop 109, MaxTropical.trop 102],
          ![MaxTropical.trop (-63), MaxTropical.trop 14, MaxTropical.trop 30,
            MaxTropical.trop 75, MaxTropical.trop 79],
          ![MaxTropical.trop (-61), MaxTropical.trop (-25), MaxTropical.trop 30,
            MaxTropical.trop 76, MaxTropical.trop 74],
          ![MaxTropical.trop 403, MaxTropical.trop 62, MaxTropical.trop 366,
            MaxTropical.trop 4, MaxTropical.trop 165]]).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Verification that `tropMaxColVec oliaMat oliaRHS = (-63, -25, 30, 4, 74)`
(`Fuzzy.tex:612–622`). -/
theorem oliaMaxSol_eq :
    tropMaxColVec oliaMat oliaRHS = oliaMaxSol := by
  ext i
  have h0123 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  fin_cases i <;>
    (rw [tropMaxColVec_apply]
     apply MaxTropical.untrop_injective
     rw [untrop_inf'_addLinearOrder,
       Finset.inf'_congr (s := Finset.univ) (t := {0, 1, 2, 3}) Finset.univ_nonempty h0123
         (fun _ _ ↦ rfl)]
     simp [oliaMat, oliaRHS, oliaMaxSol])

/-- **Complete solution set of Example 3.18 (`Fuzzy.tex:641–651`)**:
`X : Fin 5 → MaxTropical ℤ` solves `aiMulVec oliaMat X = oliaRHS` if and only if
`X 0 ≤ -63`, `X 1 ≤ -25`, `X 2 ≤ 30`, `X 3 = 4`, `X 4 ≤ 74`, and either
`(X 0 = -63 ∧ (X 1 = -25 ∨ X 4 = 74))` or `X 2 = 30` (in particular covering all four families
with `X 2 = 30` listed in `Fuzzy.tex:642–645`). -/
theorem olia_all_solutions_iff (X : Fin 5 → MaxTropical ℤ) :
    let _ := groupAddIdempSemiring (MaxTropical ℤ)
    @aiMulVec (Fin 4) (Fin 5) (MaxTropical ℤ) (groupAddIdempSemiring (MaxTropical ℤ)) _ _
        oliaMat X = oliaRHS ↔
      MaxTropical.untrop (X 0) ≤ -63 ∧ MaxTropical.untrop (X 1) ≤ -25 ∧
        MaxTropical.untrop (X 2) ≤ 30 ∧ MaxTropical.untrop (X 3) = 4 ∧
        MaxTropical.untrop (X 4) ≤ 74 ∧
        ((MaxTropical.untrop (X 0) = -63 ∧
            (MaxTropical.untrop (X 1) = -25 ∨ MaxTropical.untrop (X 4) = 74)) ∨
          MaxTropical.untrop (X 2) = 30) := by
  intro _
  rw [cor_char_sol_mulVec, oliaMaxSol_eq]
  constructor
  · rintro ⟨hle, hex⟩
    have h0 : MaxTropical.untrop (X 0) ≤ -63 := by
      have := addLE_maxTropical_iff.mp (hle 0)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [oliaMaxSol] using this
    have h1 : MaxTropical.untrop (X 1) ≤ -25 := by
      have := addLE_maxTropical_iff.mp (hle 1)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [oliaMaxSol] using this
    have h2 : MaxTropical.untrop (X 2) ≤ 30 := by
      have := addLE_maxTropical_iff.mp (hle 2)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [oliaMaxSol] using this
    have h3_le : MaxTropical.untrop (X 3) ≤ 4 := by
      have := addLE_maxTropical_iff.mp (hle 3)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [oliaMaxSol] using this
    have h4 : MaxTropical.untrop (X 4) ≤ 74 := by
      have := addLE_maxTropical_iff.mp (hle 4)
      rw [← MaxTropical.untrop_le_iff] at this
      simpa [oliaMaxSol] using this
    obtain ⟨h_eq0, hX0, hY0⟩ := hex 0
    have h0_or_2 : MaxTropical.untrop (X 0) = -63 ∨ MaxTropical.untrop (X 2) = 30 := by
      have hY0' := congrArg MaxTropical.untrop hY0
      fin_cases h_eq0 <;> simp [oliaMaxSol, oliaMat, oliaRHS] at hY0'
      · exact Or.inl (by simpa [oliaMaxSol] using congrArg MaxTropical.untrop hX0)
      · exact Or.inr (by simpa [oliaMaxSol] using congrArg MaxTropical.untrop hX0)
    obtain ⟨h_eq2, hX2, hY2⟩ := hex 2
    have h1_or_2_or_4 : MaxTropical.untrop (X 1) = -25 ∨ MaxTropical.untrop (X 2) = 30 ∨
        MaxTropical.untrop (X 4) = 74 := by
      have hY2' := congrArg MaxTropical.untrop hY2
      fin_cases h_eq2 <;> simp [oliaMaxSol, oliaMat, oliaRHS] at hY2'
      · exact Or.inl (by simpa [oliaMaxSol] using congrArg MaxTropical.untrop hX2)
      · exact Or.inr (Or.inl (by simpa [oliaMaxSol] using congrArg MaxTropical.untrop hX2))
      · exact Or.inr (Or.inr (by simpa [oliaMaxSol] using congrArg MaxTropical.untrop hX2))
    obtain ⟨h_eq3, hX3, hY3⟩ := hex 3
    have hh3 : h_eq3 = 3 := by
      have hY3' := congrArg MaxTropical.untrop hY3
      fin_cases h_eq3 <;> simp [oliaMaxSol, oliaMat, oliaRHS] at hY3' ⊢
    have h3_eq : MaxTropical.untrop (X 3) = 4 := by
      subst hh3
      simpa [oliaMaxSol] using congrArg MaxTropical.untrop hX3
    have hbranch : (MaxTropical.untrop (X 0) = -63 ∧
          (MaxTropical.untrop (X 1) = -25 ∨ MaxTropical.untrop (X 4) = 74)) ∨
        MaxTropical.untrop (X 2) = 30 := by
      rcases h0_or_2 with h0e | h2e
      · rcases h1_or_2_or_4 with h1e | h2e | h4e
        · exact Or.inl ⟨h0e, Or.inl h1e⟩
        · exact Or.inr h2e
        · exact Or.inl ⟨h0e, Or.inr h4e⟩
      · exact Or.inr h2e
    exact ⟨h0, h1, h2, h3_eq, h4, hbranch⟩
  · rintro ⟨h0, h1, h2, h3, h4, hbranch⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff] <;>
        simp [oliaMaxSol, h0, h1, h2, h3, h4]
    · rcases hbranch with ⟨h0e, h1_or_4⟩ | h2e
      · fin_cases j
        · exact ⟨0, MaxTropical.untrop_injective (by simp [oliaMaxSol, h0e]), by decide⟩
        · exact ⟨0, MaxTropical.untrop_injective (by simp [oliaMaxSol, h0e]), by decide⟩
        · rcases h1_or_4 with h1e | h4e
          · exact ⟨1, MaxTropical.untrop_injective (by simp [oliaMaxSol, h1e]), by decide⟩
          · exact ⟨4, MaxTropical.untrop_injective (by simp [oliaMaxSol, h4e]), by decide⟩
        · exact ⟨3, MaxTropical.untrop_injective (by simp [oliaMaxSol, h3]), by decide⟩
      · fin_cases j
        · exact ⟨2, MaxTropical.untrop_injective (by simp [oliaMaxSol, h2e]), by decide⟩
        · exact ⟨2, MaxTropical.untrop_injective (by simp [oliaMaxSol, h2e]), by decide⟩
        · exact ⟨2, MaxTropical.untrop_injective (by simp [oliaMaxSol, h2e]), by decide⟩
        · exact ⟨3, MaxTropical.untrop_injective (by simp [oliaMaxSol, h3]), by decide⟩

/-- `oliaMaxSol = (-63, -25, 30, 4, 74)` is a solution of Example 3.18 (`Fuzzy.tex:651`). -/
theorem olia_maximal_solution :
    let _ := groupAddIdempSemiring (MaxTropical ℤ)
    @aiMulVec (Fin 4) (Fin 5) (MaxTropical ℤ) (groupAddIdempSemiring (MaxTropical ℤ)) _ _
        oliaMat oliaMaxSol = oliaRHS := by
  intro _
  exact (olia_all_solutions_iff oliaMaxSol).mpr (by simp [oliaMaxSol])

end ExampleOlia

end Papers.arxiv_2404_03294
