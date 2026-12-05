module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18955.Algorithm

/-!
# Vector Combinators and Constant-Time Evaluation Primitives in `Arith`

This module defines the tuple representations (`Q3`, `EuclidArgs`, `TermQ3`) and constant-time
(`O(1)` arithmetic operation) `Arith` subroutines for three-dimensional rational vector operations,
positive/signed remainders (`remPairProg`, `sremPairProg`), Cauchy-bound updates
(`cauchyPairProg`), and Todd constant-term evaluation (`evalSimpleToddProg`).

## Main declarations

- `Papers.arxiv_2406_18955.Q3`, `Papers.arxiv_2406_18955.EuclidArgs`,
  `Papers.arxiv_2406_18955.TermQ3`: concrete product types for vectors, Euclid recursion states,
  and simple rational terms inside `Arith`.
- `Papers.arxiv_2406_18955.toFin3`: coercion from `Q3` to `Fin 3 → ℚ`.
- `Papers.arxiv_2406_18955.letP`, `Papers.arxiv_2406_18955.binP`: let-binding and binary
  combinators for `Arith`.
- `Papers.arxiv_2406_18955.q3AddProg`, `Papers.arxiv_2406_18955.q3SubProg`,
  `Papers.arxiv_2406_18955.q3NegProg`, `Papers.arxiv_2406_18955.q3SmulProg`,
  `Papers.arxiv_2406_18955.q3ZSmulProg`: `O(1)` 3-vector arithmetic in `Arith`.
- `Papers.arxiv_2406_18955.remPairProg`, `Papers.arxiv_2406_18955.sremPairProg`: `O(1)`
  implementations of `rem*` and `srem*`.
- `Papers.arxiv_2406_18955.cauchyPairProg`, `Papers.arxiv_2406_18955.evalSimpleToddProg`:
  `O(1)` Cauchy step pair and Todd evaluation.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.4 (`rem*`, `srem*`): `remPairProg`, `sremPairProg`.
  - Section 3.5: `evalSimpleToddProg`.
  - Section 4 (Theorem 4.1 `O(1)` ring-operation step primitives): `cauchyPairProg`,
    `evalSimpleToddProg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_18955

section VectorAndCombinatorPrimitives

/-- Tuple representation `ℚ × ℚ × ℚ` of `Fin 3 → ℚ` inside `Arith`. -/
abbrev Q3 : Type := ℚ × ℚ × ℚ

/-- Flattened product representation of the arguments `(a, α, γ, β, m₁, m₂, c, r₁, r₂)` to
`euclidTerms` inside `Arith`. -/
abbrev EuclidArgs : Type := ℤ × Q3 × Q3 × Q3 × Q3 × Q3 × ℤ × ℤ × ℤ

/-- Tuple representation `(m₁, m₂, ω, θ)` of `SimpleRatTerm` inside `Arith`. -/
abbrev TermQ3 : Type := Q3 × Q3 × Q3 × Q3

/-- Converts a 3-tuple `v : Q3` into a function `Fin 3 → ℚ`. -/
def toFin3 (v : Q3) : Fin 3 → ℚ := ![v.1, v.2.1, v.2.2]

/-- Definitional expansion of `toFin3`. -/
theorem toFin3_def (v : Q3) : toFin3 v = ![v.1, v.2.1, v.2.2] := by
  dsimp only [toFin3]

@[simp]
theorem toFin3_zero : toFin3 (0, 0, 0) = 0 := by
  ext i; fin_cases i <;> rfl

theorem toFin3_basisVec0 : toFin3 (1, 0, 0) = basisVec 0 := by
  ext i; fin_cases i <;> simp [toFin3, basisVec_apply]

theorem toFin3_basisVec1 : toFin3 (0, 1, 0) = basisVec 1 := by
  ext i; fin_cases i <;> simp [toFin3, basisVec_apply]

theorem toFin3_basisVec2 : toFin3 (0, 0, 1) = basisVec 2 := by
  ext i; fin_cases i <;> simp [toFin3, basisVec_apply]

theorem toFin3_add (x y : Q3) :
    toFin3 (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) = toFin3 x + toFin3 y := by
  ext i; fin_cases i <;> rfl

theorem toFin3_sub (x y : Q3) :
    toFin3 (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2) = toFin3 x - toFin3 y := by
  ext i; fin_cases i <;> rfl

theorem toFin3_neg (x : Q3) :
    toFin3 (0 - x.1, 0 - x.2.1, 0 - x.2.2) = -toFin3 x := by
  ext i; fin_cases i <;> simp [toFin3]

theorem toFin3_smul (c : ℚ) (x : Q3) :
    toFin3 (c * x.1, c * x.2.1, c * x.2.2) = c • toFin3 x := by
  ext i; fin_cases i <;> rfl

theorem toFin3_zsmul (k : ℤ) (x : Q3) :
    toFin3 ((k : ℚ) * x.1, (k : ℚ) * x.2.1, (k : ℚ) * x.2.2) = k • toFin3 x := by
  ext i; fin_cases i <;> simp [toFin3]

private lemma dot_eq_dotWith (x y : Q3) :
    x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 = dotWith ℚ (toFin3 x) (toFin3 y) := by
  rw [dotWith_apply, Fin.sum_univ_three]
  dsimp [toFin3]
  ring

/-- Sequential let-binding combinator for `Arith`: evaluates `p` on `x` and feeds `(y, x)` to `q`.
-/
def letP {α β γ : Type} (p : Arith α β) (q : Arith (β × α) γ) : Arith α γ :=
  .comp q (.pair p .id)

theorem computesIn_letP {α β γ : Type} {p : Arith α β} {q : Arith (β × α) γ}
    {x : α} {y : β} {z : γ} {b₁ b₂ : ℕ}
    (hp : Arith.ComputesIn p x y b₁) (hq : Arith.ComputesIn q (y, x) z b₂) :
    Arith.ComputesIn (letP p q) x z (b₁ + b₂) :=
  Arith.computesIn_comp (Arith.computesIn_pair hp Arith.computesIn_id) hq

/-- Binary operator combinator for `Arith`. -/
def binP {α β₁ β₂ γ : Type} (op : Arith (β₁ × β₂) γ)
    (f : Arith α β₁) (g : Arith α β₂) : Arith α γ :=
  .comp op (.pair f g)

theorem computesIn_binP {α β₁ β₂ γ : Type} {op : Arith (β₁ × β₂) γ}
    {f : Arith α β₁} {g : Arith α β₂} {x : α} {y₁ : β₁} {y₂ : β₂} {z : γ} {bf bg bop : ℕ}
    (hf : Arith.ComputesIn f x y₁ bf) (hg : Arith.ComputesIn g x y₂ bg)
    (hop : Arith.ComputesIn op (y₁, y₂) z bop) :
    Arith.ComputesIn (binP op f g) x z (bf + bg + bop) :=
  Arith.computesIn_comp (Arith.computesIn_pair hf hg) hop

private def qMaxProg : Arith (ℚ × ℚ) ℚ :=
  .cond .ratLe .snd .fst

private lemma qMaxProg_computesIn (x y : ℚ) :
    Arith.ComputesIn qMaxProg (x, y) (max x y) 1 := by
  have hc : Arith.ComputesIn .ratLe (x, y) (decide (x ≤ y)) 1 := Arith.computesIn_ratLe
  by_cases h : x ≤ y
  · rw [max_eq_right h]
    exact Arith.computesIn_of_eq
      (Arith.computesIn_cond_true (by simpa [h] using hc) Arith.computesIn_snd)
      le_rfl
  · rw [max_eq_left (le_of_not_ge h)]
    exact Arith.computesIn_of_eq
      (Arith.computesIn_cond_false (by simpa [h] using hc) Arith.computesIn_fst)
      le_rfl

private def q3_0 {α : Type} (f : Arith α Q3) : Arith α ℚ := .comp .fst f
private def q3_1 {α : Type} (f : Arith α Q3) : Arith α ℚ := .comp (.comp .fst .snd) f
private def q3_2 {α : Type} (f : Arith α Q3) : Arith α ℚ := .comp (.comp .snd .snd) f

private lemma computesIn_q3_0 {α : Type} {f : Arith α Q3} {x : α} {y : Q3} {b : ℕ}
    (hf : Arith.ComputesIn f x y b) : Arith.ComputesIn (q3_0 f) x y.1 b :=
  Arith.computesIn_comp hf Arith.computesIn_fst

private lemma computesIn_q3_1 {α : Type} {f : Arith α Q3} {x : α} {y : Q3} {b : ℕ}
    (hf : Arith.ComputesIn f x y b) : Arith.ComputesIn (q3_1 f) x y.2.1 b :=
  Arith.computesIn_comp hf (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst)

private lemma computesIn_q3_2 {α : Type} {f : Arith α Q3} {x : α} {y : Q3} {b : ℕ}
    (hf : Arith.ComputesIn f x y b) : Arith.ComputesIn (q3_2 f) x y.2.2 b :=
  Arith.computesIn_comp hf (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)

/-- Componentwise addition on `Q3` in 3 `Arith` operations. -/
def q3AddProg : Arith (Q3 × Q3) Q3 :=
  .pair (binP .ratAdd (q3_0 .fst) (q3_0 .snd))
    (.pair (binP .ratAdd (q3_1 .fst) (q3_1 .snd)) (binP .ratAdd (q3_2 .fst) (q3_2 .snd)))

theorem q3AddProg_computesIn (x y : Q3) :
    Arith.ComputesIn q3AddProg (x, y) (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) 3 :=
  Arith.computesIn_pair
    (computesIn_binP (computesIn_q3_0 Arith.computesIn_fst)
      (computesIn_q3_0 Arith.computesIn_snd) Arith.computesIn_ratAdd)
    (Arith.computesIn_pair
      (computesIn_binP (computesIn_q3_1 Arith.computesIn_fst)
        (computesIn_q3_1 Arith.computesIn_snd) Arith.computesIn_ratAdd)
      (computesIn_binP (computesIn_q3_2 Arith.computesIn_fst)
        (computesIn_q3_2 Arith.computesIn_snd) Arith.computesIn_ratAdd))

/-- Componentwise subtraction on `Q3` in 3 `Arith` operations. -/
def q3SubProg : Arith (Q3 × Q3) Q3 :=
  .pair (binP .ratSub (q3_0 .fst) (q3_0 .snd))
    (.pair (binP .ratSub (q3_1 .fst) (q3_1 .snd)) (binP .ratSub (q3_2 .fst) (q3_2 .snd)))

theorem q3SubProg_computesIn (x y : Q3) :
    Arith.ComputesIn q3SubProg (x, y) (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2) 3 :=
  Arith.computesIn_pair
    (computesIn_binP (computesIn_q3_0 Arith.computesIn_fst)
      (computesIn_q3_0 Arith.computesIn_snd) Arith.computesIn_ratSub)
    (Arith.computesIn_pair
      (computesIn_binP (computesIn_q3_1 Arith.computesIn_fst)
        (computesIn_q3_1 Arith.computesIn_snd) Arith.computesIn_ratSub)
      (computesIn_binP (computesIn_q3_2 Arith.computesIn_fst)
        (computesIn_q3_2 Arith.computesIn_snd) Arith.computesIn_ratSub))

/-- Componentwise negation on `Q3` in 3 `Arith` operations. -/
def q3NegProg : Arith Q3 Q3 :=
  .pair (binP .ratSub (.const 0) (q3_0 .id))
    (.pair (binP .ratSub (.const 0) (q3_1 .id)) (binP .ratSub (.const 0) (q3_2 .id)))

theorem q3NegProg_computesIn (x : Q3) :
    Arith.ComputesIn q3NegProg x (0 - x.1, 0 - x.2.1, 0 - x.2.2) 3 :=
  Arith.computesIn_pair
    (computesIn_binP (Arith.computesIn_const 0)
      (computesIn_q3_0 Arith.computesIn_id) Arith.computesIn_ratSub)
    (Arith.computesIn_pair
      (computesIn_binP (Arith.computesIn_const 0)
        (computesIn_q3_1 Arith.computesIn_id) Arith.computesIn_ratSub)
      (computesIn_binP (Arith.computesIn_const 0)
        (computesIn_q3_2 Arith.computesIn_id) Arith.computesIn_ratSub))

/-- Rational scalar multiplication on `Q3` in 3 `Arith` operations. -/
def q3SmulProg : Arith (ℚ × Q3) Q3 :=
  .pair (binP .ratMul .fst (q3_0 .snd))
    (.pair (binP .ratMul .fst (q3_1 .snd)) (binP .ratMul .fst (q3_2 .snd)))

theorem q3SmulProg_computesIn (c : ℚ) (x : Q3) :
    Arith.ComputesIn q3SmulProg (c, x) (c * x.1, c * x.2.1, c * x.2.2) 3 :=
  Arith.computesIn_pair
    (computesIn_binP Arith.computesIn_fst
      (computesIn_q3_0 Arith.computesIn_snd) Arith.computesIn_ratMul)
    (Arith.computesIn_pair
      (computesIn_binP Arith.computesIn_fst
        (computesIn_q3_1 Arith.computesIn_snd) Arith.computesIn_ratMul)
      (computesIn_binP Arith.computesIn_fst
        (computesIn_q3_2 Arith.computesIn_snd) Arith.computesIn_ratMul))

/-- Integer scalar multiplication on `Q3` in 3 `Arith` operations. -/
def q3ZSmulProg : Arith (ℤ × Q3) Q3 :=
  .comp q3SmulProg (.pair (.comp .intCast .fst) .snd)

theorem q3ZSmulProg_computesIn (k : ℤ) (x : Q3) :
    Arith.ComputesIn q3ZSmulProg (k, x) ((k : ℚ) * x.1, (k : ℚ) * x.2.1, (k : ℚ) * x.2.2) 3 :=
  Arith.computesIn_of_eq (Arith.computesIn_comp
    (Arith.computesIn_pair (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_intCast)
      Arith.computesIn_snd)
    (q3SmulProg_computesIn (k : ℚ) x)) (by norm_num)

private def q3DotProg : Arith (Q3 × Q3) ℚ :=
  binP .ratAdd
    (binP .ratAdd
      (binP .ratMul (q3_0 .fst) (q3_0 .snd))
      (binP .ratMul (q3_1 .fst) (q3_1 .snd)))
    (binP .ratMul (q3_2 .fst) (q3_2 .snd))

private lemma q3DotProg_computesIn (x y : Q3) :
    Arith.ComputesIn q3DotProg (x, y) (dotWith ℚ (toFin3 x) (toFin3 y)) 5 := by
  rw [← dot_eq_dotWith]
  exact computesIn_binP
    (computesIn_binP
      (computesIn_binP (computesIn_q3_0 Arith.computesIn_fst)
        (computesIn_q3_0 Arith.computesIn_snd) Arith.computesIn_ratMul)
      (computesIn_binP (computesIn_q3_1 Arith.computesIn_fst)
        (computesIn_q3_1 Arith.computesIn_snd) Arith.computesIn_ratMul)
      Arith.computesIn_ratAdd)
    (computesIn_binP (computesIn_q3_2 Arith.computesIn_fst)
      (computesIn_q3_2 Arith.computesIn_snd) Arith.computesIn_ratMul)
    Arith.computesIn_ratAdd

end VectorAndCombinatorPrimitives

section ModularAndEvaluationPrograms

/-- Computes `(remQuo a r, remExp a r)` from `(r, a)` in 4 `Arith` operations. -/
def remPairProg : Arith (ℤ × ℤ) (ℤ × ℤ) :=
  letP (binP .intSub .fst (.constInt 1))
    (.pair
      (binP .intEDiv .fst (.comp .snd .snd))
      (binP .intAdd (binP .intEMod .fst (.comp .snd .snd)) (.constInt 1)))

theorem remPairProg_computesIn (r : ℤ) (a : ℕ) :
    Arith.ComputesIn remPairProg (r, (a : ℤ)) (remQuo a r, remExp a r) 4 := by
  rw [remQuo_def, remExp_def]
  exact Arith.computesIn_of_eq
    (computesIn_letP
      (computesIn_binP Arith.computesIn_fst (Arith.computesIn_constInt 1) Arith.computesIn_intSub)
      (Arith.computesIn_pair
        (computesIn_binP Arith.computesIn_fst
          (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
          Arith.computesIn_intEDiv)
        (computesIn_binP
          (computesIn_binP Arith.computesIn_fst
            (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
            Arith.computesIn_intEMod)
          (Arith.computesIn_constInt 1) Arith.computesIn_intAdd)))
    (by norm_num)

/-- Computes `(sremQuo a r, sremExp a r)` from `(r, a)` in 6 `Arith` operations. -/
def sremPairProg : Arith (ℤ × ℤ) (ℤ × ℤ) :=
  letP (.pair .intEDiv .intEMod)
    (.cond (binP .intLe (binP .intMul (.constInt 2) (.comp .snd .fst)) (.comp .snd .snd))
      .fst
      (.pair (binP .intAdd (.comp .fst .fst) (.constInt 1))
        (binP .intSub (.comp .snd .fst) (.comp .snd .snd))))

theorem sremPairProg_computesIn (r : ℤ) (a : ℕ) :
    Arith.ComputesIn sremPairProg (r, (a : ℤ)) (sremQuo a r, sremExp a r) 6 := by
  rw [sremQuo_def, sremExp_def]
  have hpre :
      Arith.ComputesIn (.pair .intEDiv .intEMod) (r, (a : ℤ)) (r / (a : ℤ), r % (a : ℤ)) 2 :=
    Arith.computesIn_pair Arith.computesIn_intEDiv Arith.computesIn_intEMod
  have hcond : Arith.ComputesIn
      (binP .intLe (binP .intMul (.constInt 2) (.comp .snd .fst)) (.comp .snd .snd))
      ((r / (a : ℤ), r % (a : ℤ)), (r, (a : ℤ)))
      (decide (2 * (r % (a : ℤ)) ≤ (a : ℤ))) 2 :=
    computesIn_binP
      (computesIn_binP (Arith.computesIn_constInt 2)
        (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd) Arith.computesIn_intMul)
      (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
      Arith.computesIn_intLe
  by_cases hle : 2 * (r % (a : ℤ)) ≤ (a : ℤ)
  · simp only [hle, ↓reduceIte]
    exact Arith.computesIn_of_eq (computesIn_letP hpre
      (Arith.computesIn_cond_true (by simpa [hle] using hcond) Arith.computesIn_fst)) (by norm_num)
  · simp only [hle, ↓reduceIte]
    exact Arith.computesIn_of_eq (computesIn_letP hpre
      (Arith.computesIn_cond_false (by simpa [hle] using hcond)
        (Arith.computesIn_pair
          (computesIn_binP (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst)
            (Arith.computesIn_constInt 1) Arith.computesIn_intAdd)
          (computesIn_binP (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd)
            (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
            Arith.computesIn_intSub)))) (by norm_num)

private def cauchyStepProg : Arith (ℚ × Q3) ℚ :=
  let v₀ := q3_0 .snd
  let v₁ := q3_1 .snd
  let v₂ := q3_2 .snd
  .cond (binP .ratEq v₂ (.const 0))
    (.cond (binP .ratEq v₁ (.const 0))
      .fst
      (binP qMaxProg .fst
        (binP .ratAdd (.const 1) (.comp .ratAbs (binP .ratDiv v₀ v₁)))))
    (binP qMaxProg .fst
      (binP .ratAdd
        (binP .ratAdd (.const 2) (.comp .ratAbs (binP .ratDiv v₀ v₂)))
        (.comp .ratAbs (binP .ratDiv v₁ v₂))))

private lemma cauchyStepProg_computesIn (M : ℚ) (v : Q3) :
    Arith.ComputesIn cauchyStepProg (M, v) (cauchyStep M (toFin3 v)) 8 := by
  rw [cauchyStep_def]
  have hv0 : Arith.ComputesIn (q3_0 .snd : Arith (ℚ × Q3) ℚ) (M, v) v.1 0 :=
    computesIn_q3_0 Arith.computesIn_snd
  have hv1 : Arith.ComputesIn (q3_1 .snd : Arith (ℚ × Q3) ℚ) (M, v) v.2.1 0 :=
    computesIn_q3_1 Arith.computesIn_snd
  have hv2 : Arith.ComputesIn (q3_2 .snd : Arith (ℚ × Q3) ℚ) (M, v) v.2.2 0 :=
    computesIn_q3_2 Arith.computesIn_snd
  have hc2 : Arith.ComputesIn (binP .ratEq (q3_2 .snd) (.const 0) : Arith (ℚ × Q3) Bool)
      (M, v) (decide (v.2.2 = 0)) 1 :=
    computesIn_binP hv2 (Arith.computesIn_const 0) Arith.computesIn_ratEq
  have hc1 : Arith.ComputesIn (binP .ratEq (q3_1 .snd) (.const 0) : Arith (ℚ × Q3) Bool)
      (M, v) (decide (v.2.1 = 0)) 1 :=
    computesIn_binP hv1 (Arith.computesIn_const 0) Arith.computesIn_ratEq
  by_cases h2 : v.2.2 = 0
  · have h2f : toFin3 v 2 = 0 := h2
    rw [ite_eq_right (not_not.mpr h2f)]
    by_cases h1 : v.2.1 = 0
    · have h1f : toFin3 v 1 = 0 := h1
      rw [ite_eq_right (not_not.mpr h1f)]
      exact Arith.computesIn_of_eq
        (Arith.computesIn_cond_true (by simpa [h2] using hc2)
          (Arith.computesIn_cond_true (by simpa [h1] using hc1) Arith.computesIn_fst))
        (by norm_num)
    · have h1f : toFin3 v 1 ≠ 0 := h1
      rw [ite_eq_left h1f]
      exact Arith.computesIn_of_eq
        (Arith.computesIn_cond_true (by simpa [h2] using hc2)
          (Arith.computesIn_cond_false (by simpa [h1] using hc1)
            (computesIn_binP Arith.computesIn_fst
              (computesIn_binP (Arith.computesIn_const 1)
                (Arith.computesIn_comp (computesIn_binP hv0 hv1 Arith.computesIn_ratDiv)
                  Arith.computesIn_ratAbs)
                Arith.computesIn_ratAdd)
              (qMaxProg_computesIn _ _))))
        (by norm_num)
  · have h2f : toFin3 v 2 ≠ 0 := h2
    rw [ite_eq_left h2f]
    exact Arith.computesIn_of_eq
      (Arith.computesIn_cond_false (by simpa [h2] using hc2)
        (computesIn_binP Arith.computesIn_fst
          (computesIn_binP
            (computesIn_binP (Arith.computesIn_const 2)
              (Arith.computesIn_comp (computesIn_binP hv0 hv2 Arith.computesIn_ratDiv)
                Arith.computesIn_ratAbs)
              Arith.computesIn_ratAdd)
            (Arith.computesIn_comp (computesIn_binP hv1 hv2 Arith.computesIn_ratDiv)
              Arith.computesIn_ratAbs)
            Arith.computesIn_ratAdd)
          (qMaxProg_computesIn _ _)))
      (by norm_num)

/-- Applies `cauchyStep` successively to the two denominator vectors `(ω, θ)` in 16 ops. -/
def cauchyPairProg : Arith (ℚ × Q3 × Q3) ℚ :=
  .comp cauchyStepProg
    (.pair (.comp cauchyStepProg (.pair .fst (.comp .fst .snd))) (.comp .snd .snd))

theorem cauchyPairProg_computesIn (M : ℚ) (ω θ : Q3) :
    Arith.ComputesIn cauchyPairProg (M, (ω, θ))
      (cauchyStep (cauchyStep M (toFin3 ω)) (toFin3 θ)) 16 :=
  Arith.computesIn_of_eq (Arith.computesIn_comp
    (Arith.computesIn_pair
      (Arith.computesIn_comp
        (Arith.computesIn_pair Arith.computesIn_fst
          (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst))
        (cauchyStepProg_computesIn M ω))
      (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd))
    (cauchyStepProg_computesIn _ θ)) (by norm_num)

/-- Computes `evalSimpleTodd ℚ μ t` in 28 `Arith` operations. -/
def evalSimpleToddProg : Arith (Q3 × TermQ3) ℚ :=
  let μ := .fst
  let m₁ := .comp .fst .snd
  let m₂ := .comp .fst (.comp .snd .snd)
  let ω := .comp .fst (.comp .snd (.comp .snd .snd))
  let θ := .comp .snd (.comp .snd (.comp .snd .snd))
  let hs : Arith (Q3 × TermQ3) (ℚ × ℚ × ℚ × ℚ) :=
    .pair (binP q3DotProg μ ω)
      (.pair (binP q3DotProg μ θ) (.pair (binP q3DotProg μ m₁) (binP q3DotProg μ m₂)))
  let h₁ : Arith ((ℚ × ℚ × ℚ × ℚ) × (Q3 × TermQ3)) ℚ := .comp .fst .fst
  let h₂ : Arith ((ℚ × ℚ × ℚ × ℚ) × (Q3 × TermQ3)) ℚ := .comp .fst (.comp .snd .fst)
  let h₃ : Arith ((ℚ × ℚ × ℚ × ℚ) × (Q3 × TermQ3)) ℚ := .comp .fst (.comp .snd (.comp .snd .fst))
  let h₄ : Arith ((ℚ × ℚ × ℚ × ℚ) × (Q3 × TermQ3)) ℚ := .comp .snd (.comp .snd (.comp .snd .fst))
  letP hs
    (binP .ratDiv
      (binP .ratMul
        (binP .ratSub h₄ h₃)
        (binP .ratSub (binP .ratSub (binP .ratAdd h₁ h₂) h₃) h₄))
      (binP .ratMul (binP .ratMul (.const 2) h₁) h₂))

theorem evalSimpleToddProg_computesIn (μ m₁ m₂ ω θ : Q3) :
    Arith.ComputesIn evalSimpleToddProg (μ, (m₁, m₂, ω, θ))
      (evalSimpleTodd ℚ (toFin3 μ) ⟨toFin3 m₁, toFin3 m₂, toFin3 ω, toFin3 θ⟩) 28 := by
  rw [evalSimpleTodd_def]
  have hm1 : Arith.ComputesIn (.comp .fst .snd : Arith (Q3 × TermQ3) Q3)
      (μ, (m₁, m₂, ω, θ)) m₁ 0 :=
    Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst
  have hm2 : Arith.ComputesIn (.comp .fst (.comp .snd .snd) : Arith (Q3 × TermQ3) Q3)
      (μ, (m₁, m₂, ω, θ)) m₂ 0 :=
    Arith.computesIn_comp
      (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd) Arith.computesIn_fst
  have hω : Arith.ComputesIn
      (.comp .fst (.comp .snd (.comp .snd .snd)) : Arith (Q3 × TermQ3) Q3)
      (μ, (m₁, m₂, ω, θ)) ω 0 :=
    Arith.computesIn_comp
      (Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
        Arith.computesIn_snd)
      Arith.computesIn_fst
  have hθ : Arith.ComputesIn
      (.comp .snd (.comp .snd (.comp .snd .snd)) : Arith (Q3 × TermQ3) Q3)
      (μ, (m₁, m₂, ω, θ)) θ 0 :=
    Arith.computesIn_comp
      (Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
        Arith.computesIn_snd)
      Arith.computesIn_snd
  have hhs : Arith.ComputesIn _ (μ, (m₁, m₂, ω, θ))
      (dotWith ℚ (toFin3 μ) (toFin3 ω), dotWith ℚ (toFin3 μ) (toFin3 θ),
        dotWith ℚ (toFin3 μ) (toFin3 m₁), dotWith ℚ (toFin3 μ) (toFin3 m₂)) 20 :=
    Arith.computesIn_of_eq (Arith.computesIn_pair
      (computesIn_binP Arith.computesIn_fst hω (q3DotProg_computesIn μ ω))
      (Arith.computesIn_pair
        (computesIn_binP Arith.computesIn_fst hθ (q3DotProg_computesIn μ θ))
        (Arith.computesIn_pair
          (computesIn_binP Arith.computesIn_fst hm1 (q3DotProg_computesIn μ m₁))
          (computesIn_binP Arith.computesIn_fst hm2 (q3DotProg_computesIn μ m₂))))) (by norm_num)
  let ctx := ((dotWith ℚ (toFin3 μ) (toFin3 ω), dotWith ℚ (toFin3 μ) (toFin3 θ),
    dotWith ℚ (toFin3 μ) (toFin3 m₁), dotWith ℚ (toFin3 μ) (toFin3 m₂)), (μ, (m₁, m₂, ω, θ)))
  have h1 : Arith.ComputesIn (.comp .fst .fst) ctx (dotWith ℚ (toFin3 μ) (toFin3 ω)) 0 :=
    Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst
  have h2 : Arith.ComputesIn (.comp .fst (.comp .snd .fst)) ctx
      (dotWith ℚ (toFin3 μ) (toFin3 θ)) 0 :=
    Arith.computesIn_comp
      (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd) Arith.computesIn_fst
  have h3 : Arith.ComputesIn (.comp .fst (.comp .snd (.comp .snd .fst))) ctx
      (dotWith ℚ (toFin3 μ) (toFin3 m₁)) 0 :=
    Arith.computesIn_comp
      (Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd)
        Arith.computesIn_snd)
      Arith.computesIn_fst
  have h4 : Arith.ComputesIn (.comp .snd (.comp .snd (.comp .snd .fst))) ctx
      (dotWith ℚ (toFin3 μ) (toFin3 m₂)) 0 :=
    Arith.computesIn_comp
      (Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd)
        Arith.computesIn_snd)
      Arith.computesIn_snd
  have hbody : Arith.ComputesIn _ ctx
      ((dotWith ℚ (toFin3 μ) (toFin3 m₂) - dotWith ℚ (toFin3 μ) (toFin3 m₁)) *
          (dotWith ℚ (toFin3 μ) (toFin3 ω) + dotWith ℚ (toFin3 μ) (toFin3 θ) -
            dotWith ℚ (toFin3 μ) (toFin3 m₁) - dotWith ℚ (toFin3 μ) (toFin3 m₂)) /
        (2 * dotWith ℚ (toFin3 μ) (toFin3 ω) * dotWith ℚ (toFin3 μ) (toFin3 θ))) 8 :=
    computesIn_binP
      (computesIn_binP (computesIn_binP h4 h3 Arith.computesIn_ratSub)
        (computesIn_binP (computesIn_binP (computesIn_binP h1 h2 Arith.computesIn_ratAdd)
          h3 Arith.computesIn_ratSub) h4 Arith.computesIn_ratSub)
        Arith.computesIn_ratMul)
      (computesIn_binP (computesIn_binP (Arith.computesIn_const 2) h1 Arith.computesIn_ratMul)
        h2 Arith.computesIn_ratMul)
      Arith.computesIn_ratDiv
  exact Arith.computesIn_of_eq (computesIn_letP hhs hbody) (by norm_num)

end ModularAndEvaluationPrograms

end Papers.arxiv_2406_18955
