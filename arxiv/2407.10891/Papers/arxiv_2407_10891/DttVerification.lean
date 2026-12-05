module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.DttCalculus

/-!
# Verification of Permutahedral Coherence Formulas (`Xn 0` through `Xn 4`)

Verifies that the Displayed Type Theory (dTT) calculus and iterative simplex-extraction algorithm
formalized in `DttCalculus` reproduce character-for-character the permutahedral coherence types
`(Perm X μ)_0` through `(Perm X μ)_4` stated in Part II of Kolomatskaia, *You Wouldn't
Permutahedron* (`arXiv:2407.10891`), together with the symbol-batch generator, nested `PathP`/`Path`
tower shape, normal-form certificates, and unary-parametricity display computation rules.

## Main declarations

* `alphaGenIter`, `alphaBatch_zero` .. `alphaBatch_four`: exact verification of the first five
  simplex-variable symbol batches (`A`, `B`/`AB`, `C`..`ABC`, `D`..`ABCD`, `E`..`ABCDE`).
* `expectedPermExpr0` .. `expectedPermExpr4`: verbatim AST encodings of the Part II formulas for
  `(Perm X μ)_0` through `(Perm X μ)_4`.
* `xnRel_zero` .. `xnRel_four`: kernel-verified proofs (via `xnFuel_sound` and definitional
  equality) that `XnRel k expectedPermExpr_k` holds for `k = 0..4`.
* `pathTowerDepth`, `HasPermPathTowerShape`: structural verification that `(Perm X μ)_k` has the
  nested `PathP (λ i₁. ⋯ Path X _ _ ⋯)` shape of depth `k` and is in normal form.
* `display_lam`, `display_app`, `display_path`, `display_pathP_line`, `display_line`,
  `display_iApp`, `display_comp`: verification of all display computation rules.

## Source correspondence

* Interlude and Part II (`main.tex`, lines 614, 688–753): `expectedPermExpr0` ..
  `expectedPermExpr4`, `xnRel_zero` .. `xnRel_four`, `pathTowerDepth`, `HasPermPathTowerShape`.
* Appendix (`main.tex`, lines 796–798, 859–877, 906–907, 986, 1197–1211): `alphaBatch_zero` ..
  `alphaBatch_four`, `display_lam` .. `display_comp`, `decalage_nil`, `decalage_cons`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public section

/-! ### Exact alpha-batch verification -/

/-- State of the reversed-character symbol generator after `k` calls to `updateAlpha`,
starting from `[]` with `a = 0`. -/
@[expose] def alphaGenIter : ℕ → List (List Char)
  | 0 => []
  | k + 1 => updateAlpha k (alphaGenIter k)

/-- The `k`-th batch of simplex variable symbols produced by `extractAlpha`. -/
@[expose] def alphaBatch (k : ℕ) : List DttExpr :=
  extractAlpha k (alphaGenIter k)

/-- After `k` updates, the generator list has length `2^k - 1`. -/
theorem length_alphaGenIter (k : ℕ) : (alphaGenIter k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [alphaGenIter, length_updateAlpha, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

/-- The `k`-th symbol batch has length `2^k`. -/
theorem length_alphaBatch (k : ℕ) : (alphaBatch k).length = 2 ^ k := by
  simp only [alphaBatch, length_extractAlpha, length_alphaGenIter]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

/-- Batch 0 consists of the singleton symbol `A`. -/
theorem alphaBatch_zero : alphaBatch 0 = [.sym "A"] := rfl

/-- Batch 1 consists of the symbols `B, AB`. -/
theorem alphaBatch_one : alphaBatch 1 = [.sym "B", .sym "AB"] := rfl

/-- Batch 2 consists of the symbols `C, AC, BC, ABC`. -/
theorem alphaBatch_two :
    alphaBatch 2 = [.sym "C", .sym "AC", .sym "BC", .sym "ABC"] := rfl

/-- Batch 3 consists of the 8 symbols `D, AD, BD, ABD, CD, ACD, BCD, ABCD`. -/
theorem alphaBatch_three :
    alphaBatch 3 =
      [.sym "D", .sym "AD", .sym "BD", .sym "ABD",
       .sym "CD", .sym "ACD", .sym "BCD", .sym "ABCD"] := rfl

/-- Batch 4 consists of the 16 symbols `E` through `ABCDE`. -/
theorem alphaBatch_four :
    alphaBatch 4 =
      [.sym "E", .sym "AE", .sym "BE", .sym "ABE",
       .sym "CE", .sym "ACE", .sym "BCE", .sym "ABCE",
       .sym "DE", .sym "ADE", .sym "BDE", .sym "ABDE",
       .sym "CDE", .sym "ACDE", .sym "BCDE", .sym "ABCDE"] := rfl

/-- Dropping the top-dimensional symbol `ABCDE` from batch 4 leaves the 15 boundary
arguments of `(Perm X μ)_4`. -/
theorem alphaBatch_four_dropLast :
    (alphaBatch 4).dropLast =
      [.sym "E", .sym "AE", .sym "BE", .sym "ABE",
       .sym "CE", .sym "ACE", .sym "BCE", .sym "ABCE",
       .sym "DE", .sym "ADE", .sym "BDE", .sym "ABDE",
       .sym "CDE", .sym "ACDE", .sym "BCDE"] := rfl

/-! ### Readable AST builders and verbatim Part II specifications -/

/-- Binary composition application `μ a b`. -/
@[expose] def mkMul (a b : DttExpr) : DttExpr :=
  .app (.app (.sym "μ") a) b

/-- Single interval application `f i` for a symbol `f` and interval variable de Bruijn index `i`. -/
@[expose] def mkIApp1 (name : String) (i : ℕ) : DttExpr :=
  .iApp (.sym name) (.iVar i)

/-- Double interval application `f i j` for a symbol `f` and interval variable indices `i, j`. -/
@[expose] def mkIApp2 (name : String) (i j : ℕ) : DttExpr :=
  .iApp (.iApp (.sym name) (.iVar i)) (.iVar j)

/-- Triple interval application `f i j k` for a symbol `f` and interval variable indices
`i, j, k`. -/
@[expose] def mkIApp3 (name : String) (i j k : ℕ) : DttExpr :=
  .iApp (.iApp (.iApp (.sym name) (.iVar i)) (.iVar j)) (.iVar k)

/-- Verbatim AST for `(Perm X μ)_0 := X`. -/
@[expose] def expectedPermExpr0 : DttExpr :=
  .sym "X"

/-- Verbatim AST for `(Perm X μ)_1 A B := Path X (μ A B) (μ B A)`. -/
@[expose] def expectedPermExpr1 : DttExpr :=
  .path (.sym "X")
    (mkMul (.sym "A") (.sym "B"))
    (mkMul (.sym "B") (.sym "A"))

/-- Verbatim AST for `(Perm X μ)_2 A B AB C AC BC` (the 3-permutahedron hexagon coherence). -/
@[expose] def expectedPermExpr2 : DttExpr :=
  .pathP
    (.line
      (.path (.sym "X")
        (mkMul (.sym "A") (mkIApp1 "BC" 0))
        (mkMul (mkIApp1 "BC" 0) (.sym "A"))))
    (.comp
      (.line (mkMul (mkIApp1 "AB" 0) (.sym "C")))
      (.line (mkMul (.sym "B") (mkIApp1 "AC" 0))))
    (.comp
      (.line (mkMul (mkIApp1 "AC" 0) (.sym "B")))
      (.line (mkMul (.sym "C") (mkIApp1 "AB" 0))))

/-- Verbatim AST for `(Perm X μ)_3` (the 4-permutahedron coherence). -/
@[expose] def expectedPermExpr3 : DttExpr :=
  .pathP
    (.line
      (.pathP
        (.line
          (.path (.sym "X")
            (mkMul (.sym "A") (mkIApp2 "BCD" 1 0))
            (mkMul (mkIApp2 "BCD" 1 0) (.sym "A"))))
        (.comp
          (.line (mkMul (mkIApp1 "AB" 0) (mkIApp1 "CD" 1)))
          (.line (mkMul (.sym "B") (mkIApp2 "ACD" 1 0))))
        (.comp
          (.line (mkMul (mkIApp2 "ACD" 1 0) (.sym "B")))
          (.line (mkMul (mkIApp1 "CD" 1) (mkIApp1 "AB" 0))))))
    (.comp
      (.line
        (.comp
          (.line (mkMul (mkIApp2 "ABC" 1 0) (.sym "D")))
          (.line (mkMul (mkIApp1 "BC" 1) (mkIApp1 "AD" 0)))))
      (.line
        (.comp
          (.line (mkMul (mkIApp1 "AC" 0) (mkIApp1 "BD" 1)))
          (.line (mkMul (.sym "C") (mkIApp2 "ABD" 1 0))))))
    (.comp
      (.line
        (.comp
          (.line (mkMul (mkIApp2 "ABD" 1 0) (.sym "C")))
          (.line (mkMul (mkIApp1 "BD" 1) (mkIApp1 "AC" 0)))))
      (.line
        (.comp
          (.line (mkMul (mkIApp1 "AD" 0) (mkIApp1 "BC" 1)))
          (.line (mkMul (.sym "D") (mkIApp2 "ABC" 1 0))))))

/-- Line family component of `(Perm X μ)_4` over the outermost interval variable `i`. -/
@[expose] def expectedPermExpr4Line : DttExpr :=
  .line
    (.pathP
      (.line
        (.pathP
          (.line
            (.path (.sym "X")
              (mkMul (.sym "A") (mkIApp3 "BCDE" 2 1 0))
              (mkMul (mkIApp3 "BCDE" 2 1 0) (.sym "A"))))
          (.comp
            (.line (mkMul (mkIApp1 "AB" 0) (mkIApp2 "CDE" 2 1)))
            (.line (mkMul (.sym "B") (mkIApp3 "ACDE" 2 1 0))))
          (.comp
            (.line (mkMul (mkIApp3 "ACDE" 2 1 0) (.sym "B")))
            (.line (mkMul (mkIApp2 "CDE" 2 1) (mkIApp1 "AB" 0))))))
      (.comp
        (.line
          (.comp
            (.line (mkMul (mkIApp2 "ABC" 1 0) (mkIApp1 "DE" 2)))
            (.line (mkMul (mkIApp1 "BC" 1) (mkIApp2 "ADE" 2 0)))))
        (.line
          (.comp
            (.line (mkMul (mkIApp1 "AC" 0) (mkIApp2 "BDE" 2 1)))
            (.line (mkMul (.sym "C") (mkIApp3 "ABDE" 2 1 0))))))
      (.comp
        (.line
          (.comp
            (.line (mkMul (mkIApp3 "ABDE" 2 1 0) (.sym "C")))
            (.line (mkMul (mkIApp2 "BDE" 2 1) (mkIApp1 "AC" 0)))))
        (.line
          (.comp
            (.line (mkMul (mkIApp2 "ADE" 2 0) (mkIApp1 "BC" 1)))
            (.line (mkMul (mkIApp1 "DE" 2) (mkIApp2 "ABC" 1 0)))))))

/-- Left endpoint of `(Perm X μ)_4`. -/
@[expose] def expectedPermExpr4Lhs : DttExpr :=
  .comp
    (.line
      (.comp
        (.line
          (.comp
            (.line (mkMul (mkIApp3 "ABCD" 2 1 0) (.sym "E")))
            (.line (mkMul (mkIApp2 "BCD" 2 1) (mkIApp1 "AE" 0)))))
        (.line
          (.comp
            (.line (mkMul (mkIApp2 "ACD" 2 0) (mkIApp1 "BE" 1)))
            (.line (mkMul (mkIApp1 "CD" 2) (mkIApp2 "ABE" 1 0)))))))
    (.line
      (.comp
        (.line
          (.comp
            (.line (mkMul (mkIApp2 "ABD" 1 0) (mkIApp1 "CE" 2)))
            (.line (mkMul (mkIApp1 "BD" 1) (mkIApp2 "ACE" 2 0)))))
        (.line
          (.comp
            (.line (mkMul (mkIApp1 "AD" 0) (mkIApp2 "BCE" 2 1)))
            (.line (mkMul (.sym "D") (mkIApp3 "ABCE" 2 1 0)))))))

/-- Right endpoint of `(Perm X μ)_4`. -/
@[expose] def expectedPermExpr4Rhs : DttExpr :=
  .comp
    (.line
      (.comp
        (.line
          (.comp
            (.line (mkMul (mkIApp3 "ABCE" 2 1 0) (.sym "D")))
            (.line (mkMul (mkIApp2 "BCE" 2 1) (mkIApp1 "AD" 0)))))
        (.line
          (.comp
            (.line (mkMul (mkIApp2 "ACE" 2 0) (mkIApp1 "BD" 1)))
            (.line (mkMul (mkIApp1 "CE" 2) (mkIApp2 "ABD" 1 0)))))))
    (.line
      (.comp
        (.line
          (.comp
            (.line (mkMul (mkIApp2 "ABE" 1 0) (mkIApp1 "CD" 2)))
            (.line (mkMul (mkIApp1 "BE" 1) (mkIApp2 "ACD" 2 0)))))
        (.line
          (.comp
            (.line (mkMul (mkIApp1 "AE" 0) (mkIApp2 "BCD" 2 1)))
            (.line (mkMul (.sym "E") (mkIApp3 "ABCD" 2 1 0)))))))

/-- Verbatim AST for `(Perm X μ)_4` (the 5-permutahedron coherence). -/
@[expose] def expectedPermExpr4 : DttExpr :=
  .pathP expectedPermExpr4Line expectedPermExpr4Lhs expectedPermExpr4Rhs

/-! ### Kernel-verified exact agreement theorems (`Xn 0` through `Xn 4`) -/

/-- Exact agreement between `XnRel 0` and `(Perm X μ)_0`. -/
theorem xnRel_zero : XnRel 0 expectedPermExpr0 :=
  xnFuel_sound (fuel := 1) rfl

/-- Exact agreement between `XnRel 1` and `(Perm X μ)_1`. -/
theorem xnRel_one : XnRel 1 expectedPermExpr1 :=
  xnFuel_sound (fuel := 1) rfl

/-- Exact agreement between `XnRel 2` and `(Perm X μ)_2`. -/
theorem xnRel_two : XnRel 2 expectedPermExpr2 :=
  xnFuel_sound (fuel := 1) rfl

/-- Exact agreement between `XnRel 3` and `(Perm X μ)_3`. -/
theorem xnRel_three : XnRel 3 expectedPermExpr3 :=
  xnFuel_sound (fuel := 1) rfl

/-- Exact agreement between `XnRel 4` and `(Perm X μ)_4`. -/
theorem xnRel_four : XnRel 4 expectedPermExpr4 :=
  xnFuel_sound (fuel := 1) rfl

/-- Uniqueness of the `0`-simplex formula under `XnRel`. -/
theorem xnRel_zero_eq {v : DttExpr} (h : XnRel 0 v) : v = expectedPermExpr0 :=
  h.deterministic xnRel_zero

/-- Uniqueness of the `1`-simplex formula under `XnRel`. -/
theorem xnRel_one_eq {v : DttExpr} (h : XnRel 1 v) : v = expectedPermExpr1 :=
  h.deterministic xnRel_one

/-- Uniqueness of the `2`-simplex formula under `XnRel`. -/
theorem xnRel_two_eq {v : DttExpr} (h : XnRel 2 v) : v = expectedPermExpr2 :=
  h.deterministic xnRel_two

/-- Uniqueness of the `3`-simplex formula under `XnRel`. -/
theorem xnRel_three_eq {v : DttExpr} (h : XnRel 3 v) : v = expectedPermExpr3 :=
  h.deterministic xnRel_three

/-- Uniqueness of the `4`-simplex formula under `XnRel`. -/
theorem xnRel_four_eq {v : DttExpr} (h : XnRel 4 v) : v = expectedPermExpr4 :=
  h.deterministic xnRel_four

/-! ### Structural path-tower shape and normal-form verification -/

/-- Depth of a nested `PathP (Line ...)` tower terminating in a `Path` node:
`0` for base expressions such as `sym "X"`, `1` for `Path`, and `k + 1` for
`PathP (Line body) _ _` where `body` has tower depth `k`. -/
@[expose] def pathTowerDepth : DttExpr → ℕ
  | .path _ _ _ => 1
  | .pathP (.line body) _ _ => pathTowerDepth body + 1
  | _ => 0

/-- Exact permutahedral `n`-path-tower shape over a base space `base`:
depth `0` is `base`, depth `1` is `Path base _ _`, and depth `n + 2` is
`PathP (Line body) _ _` where `body` has shape `n + 1` over `base`. -/
def HasPermPathTowerShape (base : DttExpr) : ℕ → DttExpr → Prop
  | 0, e => e = base
  | 1, e => ∃ lhs rhs, e = .path base lhs rhs
  | n + 2, e => ∃ body lhs rhs, e = .pathP (.line body) lhs rhs ∧
      HasPermPathTowerShape base (n + 1) body

@[simp] theorem hasPermPathTowerShape_zero_iff (base e : DttExpr) :
    HasPermPathTowerShape base 0 e ↔ e = base := Iff.rfl

@[simp] theorem hasPermPathTowerShape_one_iff (base e : DttExpr) :
    HasPermPathTowerShape base 1 e ↔ ∃ lhs rhs, e = .path base lhs rhs := Iff.rfl

@[simp] theorem hasPermPathTowerShape_add_two_iff (base : DttExpr) (n : ℕ) (e : DttExpr) :
    HasPermPathTowerShape base (n + 2) e ↔
      ∃ body lhs rhs, e = .pathP (.line body) lhs rhs ∧
        HasPermPathTowerShape base (n + 1) body := Iff.rfl

/-- Any expression having permutahedral path-tower shape of depth `n` over a symbol base
has `pathTowerDepth e = n`. -/
theorem pathTowerDepth_of_hasPermPathTowerShape (s : String) :
    ∀ (n : ℕ) {e : DttExpr}, HasPermPathTowerShape (.sym s) n e → pathTowerDepth e = n
  | 0, _, h => by rw [hasPermPathTowerShape_zero_iff] at h; subst h; rfl
  | 1, _, h => by
      rw [hasPermPathTowerShape_one_iff] at h
      rcases h with ⟨_, _, rfl⟩
      rfl
  | n + 2, _, h => by
      rw [hasPermPathTowerShape_add_two_iff] at h
      rcases h with ⟨body, _, _, rfl, hbody⟩
      simp only [pathTowerDepth, pathTowerDepth_of_hasPermPathTowerShape s (n + 1) hbody]

/-- `(Perm X μ)_0` has path-tower depth `0`. -/
theorem pathTowerDepth_zero : pathTowerDepth expectedPermExpr0 = 0 := rfl

/-- `(Perm X μ)_1` has path-tower depth `1`. -/
theorem pathTowerDepth_one : pathTowerDepth expectedPermExpr1 = 1 := rfl

/-- `(Perm X μ)_2` has path-tower depth `2`. -/
theorem pathTowerDepth_two : pathTowerDepth expectedPermExpr2 = 2 := rfl

/-- `(Perm X μ)_3` has path-tower depth `3`. -/
theorem pathTowerDepth_three : pathTowerDepth expectedPermExpr3 = 3 := rfl

/-- `(Perm X μ)_4` has path-tower depth `4`. -/
theorem pathTowerDepth_four : pathTowerDepth expectedPermExpr4 = 4 := rfl

/-- `(Perm X μ)_0` has permutahedral path-tower shape of depth `0` over `X`. -/
theorem hasPermPathTowerShape_zero : HasPermPathTowerShape (.sym "X") 0 expectedPermExpr0 := by
  simp [expectedPermExpr0]

/-- `(Perm X μ)_1` has permutahedral path-tower shape of depth `1` over `X`. -/
theorem hasPermPathTowerShape_one : HasPermPathTowerShape (.sym "X") 1 expectedPermExpr1 :=
  ⟨_, _, rfl⟩

/-- `(Perm X μ)_2` has permutahedral path-tower shape of depth `2` over `X`. -/
theorem hasPermPathTowerShape_two : HasPermPathTowerShape (.sym "X") 2 expectedPermExpr2 :=
  ⟨_, _, _, rfl, _, _, rfl⟩

/-- `(Perm X μ)_3` has permutahedral path-tower shape of depth `3` over `X`. -/
theorem hasPermPathTowerShape_three : HasPermPathTowerShape (.sym "X") 3 expectedPermExpr3 :=
  ⟨_, _, _, rfl, _, _, _, rfl, _, _, rfl⟩

/-- `(Perm X μ)_4` has permutahedral path-tower shape of depth `4` over `X`. -/
theorem hasPermPathTowerShape_four : HasPermPathTowerShape (.sym "X") 4 expectedPermExpr4 :=
  ⟨_, _, _, rfl, _, _, _, rfl, _, _, _, rfl, _, _, rfl⟩

/-- `(Perm X μ)_0` is in β-normal form. -/
theorem isNormal_expectedPermExpr0 : IsNormal expectedPermExpr0 :=
  xnRel_zero.isNormal

/-- `(Perm X μ)_1` is in β-normal form. -/
theorem isNormal_expectedPermExpr1 : IsNormal expectedPermExpr1 :=
  xnRel_one.isNormal

/-- `(Perm X μ)_2` is in β-normal form. -/
theorem isNormal_expectedPermExpr2 : IsNormal expectedPermExpr2 :=
  xnRel_two.isNormal

/-- `(Perm X μ)_3` is in β-normal form. -/
theorem isNormal_expectedPermExpr3 : IsNormal expectedPermExpr3 :=
  xnRel_three.isNormal

/-- `(Perm X μ)_4` is in β-normal form. -/
theorem isNormal_expectedPermExpr4 : IsNormal expectedPermExpr4 :=
  xnRel_four.isNormal

/-! ### Unary parametricity / display computation rule verification -/

/-- Display of a `xVar` meta-variable selects its twinned level `2 * n + 1`. -/
@[simp] theorem display_xVar (n : ℕ) : display (.xVar n) = .xVar (2 * n + 1) := rfl

/-- Display of a `muVar` meta-variable selects its twinned level `2 * n + 1`. -/
@[simp] theorem display_muVar (n : ℕ) : display (.muVar n) = .muVar (2 * n + 1) := rfl

/-- Display of an `alphaVar` meta-variable selects its twinned level `2 * n + 1`. -/
@[simp] theorem display_alphaVar (n : ℕ) : display (.alphaVar n) = .alphaVar (2 * n + 1) := rfl

/-- Display of a regular context variable selects the twinned de Bruijn index `2 * n`. -/
@[simp] theorem display_gammaVar (n : ℕ) : display (.gammaVar n) = .gammaVar (2 * n) := rfl

/-- Display is inert on interval variables `iVar`. -/
@[simp] theorem display_iVar (n : ℕ) : display (.iVar n) = .iVar n := rfl

/-- Display computation rule for λ-abstraction:
`⟦λ a. t⟧^d ≡ ⟦λ a. λ a'. ⟦t⟧^d⟧`. -/
@[simp] theorem display_lam (t : DttExpr) :
    display (.lam t) = .lam (.lam (display t)) := rfl

/-- Display computation rule for regular application:
`⟦f a⟧^d ≡ ⟦f^d (a [ev]) a^d⟧`. -/
@[simp] theorem display_app (t s : DttExpr) :
    display (.app t s) =
      .app (.app (display t) (evens s (fun n => 2 * n + 1))) (display s) := rfl

/-- Display computation rule for non-dependent `Path`:
`⟦Path X a b⟧^d ≡ ⟦λ α. PathP (λ i. X^d (α i)) a^d b^d⟧` with weakening under both
the new `lam` and `line` binders. -/
@[simp] theorem display_path (X e1 e2 : DttExpr) :
    display (.path X e1 e2) =
      .lam (.pathP
        (.line (.app (rename (display X) (· + 1) (· + 1)) (.iApp (.gammaVar 0) (.iVar 0))))
        (rename (display e1) (· + 1) id)
        (rename (display e2) (· + 1) id)) := rfl

/-- Display computation rule for dependent `PathP (Line X) a b`:
`⟦PathP (λ i. X) a b⟧^d ≡ ⟦λ α. PathP (λ i. X^d (α i)) a^d b^d⟧` weakening only the
regular context under the new `lam` binder. -/
@[simp] theorem display_pathP_line (X e1 e2 : DttExpr) :
    display (.pathP (.line X) e1 e2) =
      .lam (.pathP
        (.line (.app (rename (display X) (· + 1) id) (.iApp (.gammaVar 0) (.iVar 0))))
        (rename (display e1) (· + 1) id)
        (rename (display e2) (· + 1) id)) := rfl

/-- Display computation rule for `PathP f e1 e2` when `f` is not syntactically a `Line`
abstraction: `f` is η-expanded over the interval variable before taking display. -/
theorem display_pathP_eta {f : DttExpr} (hf : ∀ X, f ≠ .line X) (e1 e2 : DttExpr) :
    display (.pathP f e1 e2) =
      .lam (.pathP
        (.line (.app
          (.iApp (rename (display f) (· + 1) (· + 1)) (.iVar 0))
          (.iApp (.gammaVar 0) (.iVar 0))))
        (rename (display e1) (· + 1) id)
        (rename (display e2) (· + 1) id)) := by
  cases f with
  | line X => exact absurd rfl (hf X)
  | sym _ | xVar _ | muVar _ | alphaVar _ | gammaVar _ | iVar _
  | lam _ | app _ _ | iApp _ _ | path _ _ _ | pathP _ _ _ | comp _ _ => rfl

/-- Display computation rule for interval abstraction `Line`:
`⟦λ i. t⟧^d ≡ ⟦λ i. t^d⟧`. -/
@[simp] theorem display_line (t : DttExpr) :
    display (.line t) = .line (display t) := rfl

/-- Display computation rule for interval application `iApp`:
`⟦α i⟧^d ≡ ⟦α^d i⟧`. -/
@[simp] theorem display_iApp (t i : DttExpr) :
    display (.iApp t i) = .iApp (display t) i := rfl

/-- Display computation rule for path composition `Comp`:
`⟦α · β⟧^d ≡ ⟦α^d · β^d⟧`. -/
@[simp] theorem display_comp (p1 p2 : DttExpr) :
    display (.comp p1 p2) = .comp (display p1) (display p2) := rfl

/-- Décalage of the empty partial substitution is empty. -/
@[simp] theorem decalage_nil : decalage [] = [] := rfl

/-- Décalage of a cons partial substitution `[t, σ]^D ≡ [t[ev], t^d, σ^D]`. -/
@[simp] theorem decalage_cons (t : DttExpr) (σ : List DttExpr) :
    decalage (t :: σ) = evens t (fun n => 2 * n + 1) :: display t :: decalage σ := rfl

end

end Papers.arxiv_2407_10891
